#!/usr/bin/env python3
"""Patch Antigravity eligibility gates and manage login profiles."""
from __future__ import annotations

import argparse
import array
import base64
import contextlib
from dataclasses import dataclass
import datetime
import errno
import functools
import glob
import hashlib
import json
import math
import mmap
import os
import plistlib
import re
import shlex
import shutil
import sqlite3
import struct
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from typing import Any, Callable, Iterator, Sequence
from xml.parsers.expat import ExpatError

try:
    import winreg
except ImportError:
    winreg = None

# =============================================================================
# Constants & Console Output
# =============================================================================

BAK = ".agybak"
MAC_SIGNATURE_BAK = ".agysignbak"
MAC_DISABLE_LIBRARY_VALIDATION = "com.apple.security.cs.disable-library-validation"
HOMEBREW_WRAPPER_STATUS = "Homebrew wrapper"
SHELL_WRAPPER_STATUS = "shell wrapper"
PATCH_STATUS_NOTE = (
    "Patch status reflects local file signatures only; "
    "app startup, account access and quotas are not checked."
)
TARGETS = ("cli", "manager", "ide", "extension")

_IO_CHUNK_SIZE = 1024 * 1024
_WIN_ERROR_SHARING_VIOLATION = 32
_WIN_ERROR_LOCK_VIOLATION = 33

# Binary executable format constants (PE, ELF, Mach-O)
_PE_SCN_MEM_EXECUTE = 0x20000000
_ELF_PT_LOAD = 1
_ELF_PF_X = 1
_MACHO_LC_SEGMENT_64 = 0x19
_MACHO_S_ATTR_PURE_INSTRUCTIONS = 0x80000000
_MACHO_S_ATTR_SOME_INSTRUCTIONS = 0x00000400

_MACHO_64_MAGICS = (b"\xcf\xfa\xed\xfe", b"\xfe\xed\xfa\xcf")
_MACHO_32_MAGICS = (b"\xce\xfa\xed\xfe", b"\xfe\xed\xfa\xce")
_MACHO_FAT_HEADERS: dict[bytes, tuple[str, bool]] = {
    b"\xca\xfe\xba\xbe": (">", False),
    b"\xbe\xba\xfe\xca": ("<", False),
    b"\xca\xfe\xba\xbf": (">", True),
    b"\xbf\xba\xfe\xca": ("<", True),
}
_MACHO_EXECUTABLE_MAGICS = _MACHO_64_MAGICS + tuple(_MACHO_FAT_HEADERS)
_MACHO_ALL_MAGICS = _MACHO_64_MAGICS + _MACHO_32_MAGICS + tuple(_MACHO_FAT_HEADERS)

_MACHINE_ARCH_MAP: dict[int, str] = {
    0x8664: "x64",        # PE IMAGE_FILE_MACHINE_AMD64
    0xAA64: "arm64",      # PE IMAGE_FILE_MACHINE_ARM64
    0x3E: "x64",          # ELF EM_X86_64
    0xB7: "arm64",        # ELF EM_AARCH64
    0x01000007: "x64",    # Mach-O CPU_TYPE_X86_64
    0x0100000C: "arm64",  # Mach-O CPU_TYPE_ARM64
}

RangeList = tuple[tuple[int, int], ...]
StatusResult = tuple[str, None]
StatusFunc = Callable[[str], StatusResult]


def _say(tag: str, message: str) -> None:
    print(f"  [{tag}] {message}")


def ok(message: str) -> None:
    _say("ok", message)


def info(message: str) -> None:
    _say("..", message)


def warn(message: str) -> None:
    _say("!!", message)


def _patch_success(app: str, change: str, offset: int) -> None:
    ok(f"{app} patched ({change} @ file 0x{offset:x})")


def _bin(name: str) -> str:
    return name + (".exe" if os.name == "nt" else "")


def _fsync_file(file_obj: Any) -> None:
    file_obj.flush()
    os.fsync(file_obj.fileno())


# =============================================================================
# File Safety, Backups & Atomic Replacement
# =============================================================================

def _mac_write_permission_hint(path: str, error: OSError) -> bool:
    if (
        sys.platform == "darwin"
        and error.errno == errno.EPERM
        and _mac_app_bundle(path)
    ):
        warn("macOS blocked modification of an app bundle; App Management permission may be required")
        info(
            "open System Settings > Privacy & Security > App Management and enable the app running "
            "this command (your terminal app, or your editor when using its integrated terminal)"
        )
        info("quit and reopen that terminal/editor, then retry; sudo does not grant macOS privacy permissions")
        return True
    return False


def is_locked(path: str, app: str | None = None) -> bool:
    """Check write access, optionally reporting why the file cannot be opened."""
    try:
        with open(path, "r+b"):
            return False
    except OSError as exc:
        # macOS can deny opening a signed executable for in-place writes even
        # when its owner can replace it. Probe the directory without touching it.
        if sys.platform == "darwin" and exc.errno == errno.EPERM:
            actual = os.path.realpath(path)
            target_dir = os.path.dirname(actual)
            try:
                fd, probe = tempfile.mkstemp(prefix=".agy-write-", dir=target_dir)
                os.close(fd)
                os.unlink(probe)
                return False
            except OSError as probe_error:
                if app:
                    warn(f"cannot create a temporary replacement in {target_dir}: {probe_error}")
        if app:
            winerror = getattr(exc, "winerror", None)
            if exc.errno == errno.ETXTBSY or winerror in (
                _WIN_ERROR_SHARING_VIOLATION,
                _WIN_ERROR_LOCK_VIOLATION,
            ):
                warn(f"{os.path.basename(path)} is in use — close {app} and its background processes first")
            elif exc.errno in (errno.EACCES, errno.EPERM):
                if not _mac_write_permission_hint(path, exc):
                    warn(f"permission denied writing {path} — use an account with write access to the installation")
                    info("check file permissions and directory permissions for the backup")
            else:
                warn(f"cannot open {path} for writing")
            warn(f"system error: {exc}")
        return True


def _files_equal(first: str, second: str) -> bool:
    """Compare two files byte-for-byte, ignoring mtime/size shortcuts."""
    with open(first, "rb") as file_a, open(second, "rb") as file_b:
        while True:
            chunk = file_a.read(_IO_CHUNK_SIZE)
            if chunk != file_b.read(_IO_CHUNK_SIZE):
                return False
            if not chunk:
                return True


def _binary_gates() -> tuple[AnyGate, ...]:
    return (CLI_GATE, MANAGER_GATE, EXTENSION_GATE)


def _has_any_binary_patch(path: str) -> bool:
    return any(gate_status(path, gate)[0] == "patched" for gate in _binary_gates())


def _binary_backup_matches(path: str, bak: str) -> bool:
    """Recognize a pristine backup plus only our known binary replacements."""
    replacements_by_span: dict[tuple[int, int], bytes] = {}
    try:
        ranges, arch = executable_info(bak)
        current_ranges, current_arch = executable_info(path)
        if arch != current_arch or os.path.getsize(path) != os.path.getsize(bak):
            return False
        with mapped(bak) as saved, mapped(path) as current:
            for gate in _binary_gates():
                try:
                    state, offset, matched_gate = gate.resolve(saved, ranges, arch)
                except SignatureNotFound:
                    continue
                if state != "unpatched":
                    return False
                current_state, current_offset, current_gate = gate.resolve(
                    current, current_ranges, current_arch
                )
                if current_offset != offset or current_gate != matched_gate:
                    return False
                if current_state == "patched":
                    span = (offset, offset + len(matched_gate.fix))
                    previous = replacements_by_span.get(span)
                    if previous is not None and previous != matched_gate.fix:
                        return False
                    replacements_by_span[span] = matched_gate.fix
        if not replacements_by_span:
            return False
        ordered = sorted(replacements_by_span.items())
        for (_, prev_end), ((next_start, _), _) in zip(
            (span for span, _ in ordered), ordered[1:]
        ):
            if next_start < prev_end:
                return False
        replacements = [(start, fix) for (start, _), fix in ordered]
        pos = 0
        with open(bak, "rb") as saved_file, open(path, "rb") as current_file:
            while chunk := saved_file.read(_IO_CHUNK_SIZE):
                expected = bytearray(chunk)
                chunk_end = pos + len(chunk)
                for offset, fix in replacements:
                    start = max(offset, pos)
                    end = min(offset + len(fix), chunk_end)
                    if start < end:
                        expected[start - pos:end - pos] = fix[start - offset:end - offset]
                if current_file.read(len(chunk)) != expected:
                    return False
                pos = chunk_end
        return True
    except (LookupError, OSError, ValueError):
        return False


def make_backup(path: str, binary: bool = False) -> str:
    """Create or refresh a verified clean backup alongside the target file."""
    bak = path + BAK
    if os.path.exists(bak):
        if _files_equal(path, bak):
            if not binary or not _has_any_binary_patch(bak):
                return bak
            raise OSError(
                "backup already contains a binary patch; "
                "restore a pristine original before applying another target"
            )
        if binary and _binary_backup_matches(path, bak):
            return bak
    if binary and _has_any_binary_patch(path):
        raise OSError(
            "cannot verify a pristine backup for the existing binary patch; "
            "restore the original before applying another target"
        )
    if os.path.exists(bak):
        info(f"backup is stale (app updated) — refreshing {os.path.basename(path)}{BAK}")
    else:
        info(f"backup -> {os.path.basename(path)}{BAK}")
    shutil.copy2(path, bak)
    if not _files_equal(path, bak):
        raise OSError("backup verification failed")
    return bak


@contextlib.contextmanager
def _mac_staged_binary(path: str) -> Iterator[str]:
    """Create a private sibling inode; leave the installed binary untouched."""
    fd, staged = tempfile.mkstemp(prefix=".agy-write-", dir=os.path.dirname(path))
    os.close(fd)
    try:
        yield staged
    finally:
        if os.path.exists(staged):
            os.unlink(staged)


def _copy_binary(src: str, dst: str) -> None:
    if sys.platform != "darwin":
        shutil.copy2(src, dst)
        return
    dst = os.path.realpath(dst)
    with _mac_staged_binary(dst) as staged:
        shutil.copy2(src, staged)
        if not _files_equal(src, staged):
            raise OSError("replacement copy verification failed")
        with open(staged, "r+b") as staged_file:
            _fsync_file(staged_file)
        os.replace(staged, dst)


def restore_file(path: str, status: StatusFunc | None = None) -> bool:
    if sys.platform == "darwin":
        path = os.path.realpath(path)
    backup_path = path + BAK
    if not os.path.exists(backup_path):
        warn(f"no backup for {os.path.basename(path)} (nothing to restore)")
        return False
    if sys.platform == "darwin":
        app = _mac_app_bundle(path)
        if app and os.path.basename(path) == "language_server" and _mac_is_isolated_profile(app):
            try:
                _desktop_namespace_credentials(backup_path, os.path.dirname(app), check_only=True)
            except (OSError, ValueError, LookupError) as exc:
                warn(f"backup would break profile credential isolation — refusing to restore: {exc}")
                return False
    if is_locked(path, "the app"):
        return False
    if status:
        try:
            if status(backup_path)[0] != "unpatched":
                warn("backup is not a recognized clean build — refusing to restore")
                return False
        except Exception as exc:
            warn(f"couldn't validate backup: {exc}")
            return False
    _copy_binary(backup_path, path)
    if status and status(path)[0] != "unpatched":
        warn("restore verification failed")
        return False
    ok(f"restored {os.path.basename(path)}")
    return True


def rmtree_quiet(path: str) -> None:
    try:
        if os.path.isdir(path):
            shutil.rmtree(path, ignore_errors=True)
    except OSError:
        pass


@contextlib.contextmanager
def mapped(path: str) -> Iterator[bytes | mmap.mmap]:
    """Yield scan data without mapping signed file pages on macOS."""
    with open(path, "rb") as file_obj:
        with _scan_data(file_obj) as data:
            yield data


@contextlib.contextmanager
def _scan_data(file_obj: Any) -> Iterator[bytes | mmap.mmap]:
    # Reading a modified signed Mach-O through mmap can cause an uncatchable
    # CODESIGNING SIGKILL on macOS, including during post-write verification.
    if sys.platform == "darwin":
        file_obj.seek(0)
        yield file_obj.read()
        return
    if os.fstat(file_obj.fileno()).st_size == 0:
        yield b""
        return
    mm = mmap.mmap(file_obj.fileno(), 0, access=mmap.ACCESS_READ)
    try:
        yield mm
    finally:
        mm.close()


# =============================================================================
# Executable Format Parsers (PE / ELF / Mach-O)
# =============================================================================

def _read_exact(file_obj: Any, offset: int, size: int) -> bytes:
    file_obj.seek(offset)
    data = file_obj.read(size)
    if len(data) != size:
        raise ValueError("truncated executable header")
    return data


def _normalized_ranges(ranges: Sequence[tuple[int, int]], file_size: int) -> RangeList:
    clamped = [
        (max(0, start), min(file_size, end))
        for start, end in ranges
        if max(0, start) < min(file_size, end)
    ]
    merged: list[tuple[int, int]] = []
    for start, end in sorted(clamped):
        if merged and start <= merged[-1][1]:
            merged[-1] = (merged[-1][0], max(merged[-1][1], end))
        else:
            merged.append((start, end))
    return tuple(merged)


def _machine_arch(machine: int) -> str | None:
    return _MACHINE_ARCH_MAP.get(machine)


def _pe_executable_info(file_obj: Any, file_size: int) -> tuple[RangeList, str | None]:
    pe_offset = struct.unpack("<I", _read_exact(file_obj, 0x3C, 4))[0]
    if _read_exact(file_obj, pe_offset, 4) != b"PE\0\0":
        raise ValueError("invalid PE signature")
    coff = _read_exact(file_obj, pe_offset + 4, 20)
    arch = _machine_arch(struct.unpack_from("<H", coff, 0)[0])
    section_count = struct.unpack_from("<H", coff, 2)[0]
    optional_size = struct.unpack_from("<H", coff, 16)[0]
    section_table = pe_offset + 24 + optional_size
    ranges: list[tuple[int, int]] = []
    for index in range(section_count):
        section = _read_exact(file_obj, section_table + index * 40, 40)
        raw_size, raw_offset = struct.unpack_from("<II", section, 16)
        characteristics = struct.unpack_from("<I", section, 36)[0]
        if characteristics & _PE_SCN_MEM_EXECUTE:
            ranges.append((raw_offset, raw_offset + raw_size))
    return _normalized_ranges(ranges, file_size), arch


def _elf_executable_info(file_obj: Any, file_size: int) -> tuple[RangeList, str | None]:
    ident = _read_exact(file_obj, 0, 16)
    elf_class, data_order = ident[4], ident[5]
    endian = "<" if data_order == 1 else ">" if data_order == 2 else None
    if endian is None:
        raise ValueError("unknown ELF byte order")
    machine = struct.unpack(endian + "H", _read_exact(file_obj, 18, 2))[0]
    if elf_class == 2:
        header = _read_exact(file_obj, 0, 64)
        phoff = struct.unpack_from(endian + "Q", header, 32)[0]
        phentsize, phnum = struct.unpack_from(endian + "HH", header, 54)
        layout = (0, 4, 8, 32, "I", "I", "Q", "Q")
    elif elf_class == 1:
        header = _read_exact(file_obj, 0, 52)
        phoff = struct.unpack_from(endian + "I", header, 28)[0]
        phentsize, phnum = struct.unpack_from(endian + "HH", header, 42)
        layout = (0, 24, 4, 16, "I", "I", "I", "I")
    else:
        raise ValueError("unknown ELF class")
    type_off, flags_off, file_off, size_off, type_fmt, flags_fmt, off_fmt, size_fmt = layout
    ranges: list[tuple[int, int]] = []
    for index in range(phnum):
        entry = _read_exact(file_obj, phoff + index * phentsize, phentsize)
        p_type = struct.unpack_from(endian + type_fmt, entry, type_off)[0]
        flags = struct.unpack_from(endian + flags_fmt, entry, flags_off)[0]
        offset = struct.unpack_from(endian + off_fmt, entry, file_off)[0]
        size = struct.unpack_from(endian + size_fmt, entry, size_off)[0]
        if p_type == _ELF_PT_LOAD and flags & _ELF_PF_X:
            ranges.append((offset, offset + size))
    return _normalized_ranges(ranges, file_size), _machine_arch(machine)


def _macho_slice_info(
    file_obj: Any, file_size: int, base: int, slice_size: int
) -> tuple[RangeList, str | None]:
    magic = _read_exact(file_obj, base, 4)
    if magic == _MACHO_64_MAGICS[0]:
        endian = "<"
    elif magic == _MACHO_64_MAGICS[1]:
        endian = ">"
    else:
        raise ValueError("unsupported Mach-O slice")
    header = _read_exact(file_obj, base, 32)
    arch = _machine_arch(struct.unpack_from(endian + "I", header, 4)[0])
    command_count = struct.unpack_from(endian + "I", header, 16)[0]
    pos = base + 32
    ranges: list[tuple[int, int]] = []
    for _ in range(command_count):
        command_header = _read_exact(file_obj, pos, 8)
        command, command_size = struct.unpack(endian + "II", command_header)
        if command_size < 8 or pos + command_size > base + slice_size:
            raise ValueError("invalid Mach-O load command")
        if command == _MACHO_LC_SEGMENT_64:
            segment = _read_exact(file_obj, pos, command_size)
            section_count = struct.unpack_from(endian + "I", segment, 64)[0]
            if 72 + section_count * 80 > command_size:
                raise ValueError("invalid Mach-O section table")
            section_pos = 72
            for _ in range(section_count):
                section = segment[section_pos:section_pos + 80]
                section_name = section[:16].split(b"\0", 1)[0]
                segment_name = section[16:32].split(b"\0", 1)[0]
                size = struct.unpack_from(endian + "Q", section, 40)[0]
                offset = struct.unpack_from(endian + "I", section, 48)[0]
                flags = struct.unpack_from(endian + "I", section, 64)[0]
                is_code = (
                    (segment_name, section_name) == (b"__TEXT", b"__text")
                    or bool(flags & (_MACHO_S_ATTR_PURE_INSTRUCTIONS | _MACHO_S_ATTR_SOME_INSTRUCTIONS))
                )
                if is_code:
                    ranges.append((base + offset, base + offset + size))
                section_pos += 80
        pos += command_size
    return _normalized_ranges(ranges, file_size), arch


def _macho_executable_info(file_obj: Any, file_size: int) -> tuple[RangeList, str | None]:
    magic = _read_exact(file_obj, 0, 4)
    if magic in _MACHO_64_MAGICS:
        return _macho_slice_info(file_obj, file_size, 0, file_size)
    fat = _MACHO_FAT_HEADERS.get(magic)
    if not fat:
        raise ValueError("unsupported Mach-O header")
    endian, is_64 = fat
    count = struct.unpack(endian + "I", _read_exact(file_obj, 4, 4))[0]
    entry_size = 32 if is_64 else 20
    ranges: list[tuple[int, int]] = []
    arches: list[str | None] = []
    for index in range(count):
        entry = _read_exact(file_obj, 8 + index * entry_size, entry_size)
        offset_fmt = endian + ("QQ" if is_64 else "II")
        offset, size = struct.unpack_from(offset_fmt, entry, 8)
        slice_ranges, arch = _macho_slice_info(file_obj, file_size, offset, size)
        ranges.extend(slice_ranges)
        arches.append(arch)
    known_arch = (
        arches[0]
        if arches and arches[0] and all(a == arches[0] for a in arches)
        else None
    )
    return _normalized_ranges(ranges, file_size), known_arch


def executable_info(path: str) -> tuple[RangeList, str | None]:
    """Return executable file ranges and architecture for PE, ELF, or Mach-O."""
    with open(path, "rb") as file_obj:
        file_size = os.fstat(file_obj.fileno()).st_size
        magic = _read_exact(file_obj, 0, min(4, file_size))
        if magic[:2] == b"MZ":
            ranges, arch = _pe_executable_info(file_obj, file_size)
        elif magic == b"\x7fELF":
            ranges, arch = _elf_executable_info(file_obj, file_size)
        elif magic in _MACHO_EXECUTABLE_MAGICS:
            ranges, arch = _macho_executable_info(file_obj, file_size)
        elif magic[:2] == b"#!":
            raise ValueError("file is a script wrapper, not a binary executable")
        else:
            raise ValueError("unsupported executable format (expected PE, ELF, or Mach-O)")
    if not ranges:
        raise ValueError("no executable code ranges found")
    return ranges, arch


def executable_ranges(path: str) -> RangeList:
    """Return executable file ranges for PE, ELF, or Mach-O."""
    return executable_info(path)[0]


_ELF_SHT_NOBITS = 8
_ELF_SHF_EXECINSTR = 4
_ELF_R_X86_64_RELATIVE = 8
_ELF_R_AARCH64_RELATIVE = 1027
_GO_PCLNTAB_MAGICS = (
    b"\xf1\xff\xff\xff\x00\x00",  # Go 1.20+
    b"\xf0\xff\xff\xff\x00\x00",  # Go 1.18-1.19
)
_GO_PCLNTAB_SECTIONS = (".gopclntab", "__gopclntab", ".gopclnt")
_GO_MODULE_SECTIONS = (".go.module", "__go_module", ".noptrdata", "__noptrdata", ".data", "__data")


@dataclass(frozen=True)
class _BinarySection:
    name: str
    va: int
    file_offset: int
    size: int
    executable: bool


@dataclass(frozen=True)
class _BinarySegment:
    va: int
    file_offset: int
    file_size: int
    executable: bool


@dataclass(frozen=True)
class _BinaryImage:
    fmt: str
    arch: str | None
    exec_ranges: RangeList
    segments: tuple[_BinarySegment, ...]
    sections: tuple[_BinarySection, ...]
    text_vmaddr: int | None = None

    def va_to_file(self, va: int, size: int = 1) -> int | None:
        if size <= 0:
            return None
        hits = {
            seg.file_offset + (va - seg.va)
            for seg in self.segments
            if seg.va <= va and va + size <= seg.va + seg.file_size
        }
        return next(iter(hits)) if len(hits) == 1 else None

    def file_to_va(self, file_offset: int, size: int = 1) -> int | None:
        if size <= 0:
            return None
        hits = {
            seg.va + (file_offset - seg.file_offset)
            for seg in self.segments
            if seg.file_offset <= file_offset and file_offset + size <= seg.file_offset + seg.file_size
        }
        return next(iter(hits)) if len(hits) == 1 else None

    def in_exec_ranges(
        self, file_offset: int, size: int = 1, ranges: RangeList | None = None
    ) -> bool:
        if file_offset < 0 or size <= 0:
            return False
        end = file_offset + size
        for start, stop in ranges if ranges is not None else self.exec_ranges:
            if start <= file_offset and end <= stop:
                return True
        return False

    def section(self, *names: str) -> _BinarySection | None:
        for name in names:
            for sec in self.sections:
                if sec.name == name:
                    return sec
        return None


def _parse_pe_image(data: bytes | mmap.mmap) -> _BinaryImage:
    file_size = len(data)
    if file_size < 0x40:
        raise ValueError("truncated PE header")
    pe_offset = struct.unpack_from("<I", data, 0x3C)[0]
    if pe_offset + 24 > file_size or data[pe_offset:pe_offset + 4] != b"PE\0\0":
        raise ValueError("invalid PE signature")
    machine, section_count, _, ptr_symtab, num_syms, optional_size, _ = struct.unpack_from(
        "<HHIIIHH", data, pe_offset + 4
    )
    arch = _machine_arch(machine)
    image_base = 0
    if optional_size >= 32 and pe_offset + 24 + optional_size <= file_size:
        opt_magic = struct.unpack_from("<H", data, pe_offset + 24)[0]
        if opt_magic == 0x20B:
            image_base = struct.unpack_from("<Q", data, pe_offset + 48)[0]
    strtab_off = ptr_symtab + num_syms * 18 if ptr_symtab and num_syms else 0
    section_table = pe_offset + 24 + optional_size
    if section_table + section_count * 40 > file_size:
        raise ValueError("truncated PE section table")
    exec_ranges: list[tuple[int, int]] = []
    segments: list[_BinarySegment] = []
    sections: list[_BinarySection] = []
    for index in range(section_count):
        off = section_table + index * 40
        raw_name = bytes(data[off:off + 8]).split(b"\0", 1)[0]
        if raw_name.startswith(b"/") and strtab_off and raw_name[1:].isdigit():
            name_pos = strtab_off + int(raw_name[1:])
            if name_pos < file_size:
                name_end = data.find(b"\0", name_pos)
                if name_end != -1:
                    raw_name = bytes(data[name_pos:name_end])
        name = raw_name.decode("utf-8", "replace")
        virtual_size, virtual_addr, raw_size, raw_offset = struct.unpack_from("<4I", data, off + 8)
        characteristics = struct.unpack_from("<I", data, off + 36)[0]
        is_exec = bool(characteristics & _PE_SCN_MEM_EXECUTE)
        if is_exec:
            exec_ranges.append((raw_offset, raw_offset + raw_size))
        if raw_size > 0 and raw_offset < file_size:
            mapped_size = min(raw_size, file_size - raw_offset)
            if virtual_size:
                mapped_size = min(mapped_size, virtual_size)
            if mapped_size > 0:
                va = image_base + virtual_addr
                sections.append(_BinarySection(name, va, raw_offset, mapped_size, is_exec))
                segments.append(_BinarySegment(va, raw_offset, mapped_size, is_exec))
    return _BinaryImage(
        fmt="pe",
        arch=arch,
        exec_ranges=_normalized_ranges(exec_ranges, file_size),
        segments=tuple(segments),
        sections=tuple(sections),
    )


def _parse_elf_image(data: bytes | mmap.mmap) -> _BinaryImage:
    file_size = len(data)
    if file_size < 64 or data[:4] != b"\x7fELF":
        raise ValueError("invalid ELF header")
    elf_class, data_order = data[4], data[5]
    if elf_class != 2 or data_order != 1:
        raise ValueError("unsupported ELF class or byte order")
    machine = struct.unpack_from("<H", data, 18)[0]
    arch = _machine_arch(machine)
    phoff, shoff = struct.unpack_from("<QQ", data, 32)
    phentsize, phnum, shentsize, shnum, shstrndx = struct.unpack_from("<5H", data, 54)
    exec_ranges: list[tuple[int, int]] = []
    segments: list[_BinarySegment] = []
    if phoff and phnum and phoff + phnum * phentsize <= file_size:
        for index in range(phnum):
            entry_off = phoff + index * phentsize
            p_type, p_flags, p_offset, p_vaddr, _, p_filesz = struct.unpack_from(
                "<IIQQQQ", data, entry_off
            )
            if p_type == _ELF_PT_LOAD:
                is_exec = bool(p_flags & _ELF_PF_X)
                if is_exec:
                    exec_ranges.append((p_offset, p_offset + p_filesz))
                if p_filesz > 0 and p_offset < file_size:
                    segments.append(
                        _BinarySegment(
                            p_vaddr,
                            p_offset,
                            min(p_filesz, file_size - p_offset),
                            is_exec,
                        )
                    )
    sections: list[_BinarySection] = []
    if (
        shoff
        and shnum
        and shentsize >= 64
        and shstrndx < shnum
        and shoff + shnum * shentsize <= file_size
    ):
        str_sh = shoff + shstrndx * shentsize
        shstr_off, shstr_size = struct.unpack_from("<QQ", data, str_sh + 24)
        shstr_end = min(file_size, shstr_off + shstr_size)
        for index in range(shnum):
            sh = shoff + index * shentsize
            sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size = struct.unpack_from(
                "<IIQQQQ", data, sh
            )
            if sh_type == _ELF_SHT_NOBITS or sh_size == 0 or sh_offset >= file_size:
                continue
            name = ""
            if shstr_off + sh_name < shstr_end:
                end = data.find(b"\0", shstr_off + sh_name, shstr_end)
                if end != -1:
                    name = bytes(data[shstr_off + sh_name:end]).decode("utf-8", "replace")
            sections.append(
                _BinarySection(
                    name=name,
                    va=sh_addr,
                    file_offset=sh_offset,
                    size=min(sh_size, file_size - sh_offset),
                    executable=bool(sh_flags & _ELF_SHF_EXECINSTR),
                )
            )
    return _BinaryImage(
        fmt="elf",
        arch=arch,
        exec_ranges=_normalized_ranges(exec_ranges, file_size),
        segments=tuple(segments),
        sections=tuple(sections),
    )


def _parse_macho_slice_image(
    data: bytes | mmap.mmap, base: int, slice_size: int
) -> _BinaryImage:
    file_size = len(data)
    if base + 32 > file_size or data[base:base + 4] != _MACHO_64_MAGICS[0]:
        raise ValueError("unsupported Mach-O slice")
    cputype = struct.unpack_from("<I", data, base + 4)[0]
    arch = _machine_arch(cputype)
    command_count = struct.unpack_from("<I", data, base + 16)[0]
    pos = base + 32
    limit = min(file_size, base + slice_size)
    exec_ranges: list[tuple[int, int]] = []
    segments: list[_BinarySegment] = []
    sections: list[_BinarySection] = []
    text_vmaddr: int | None = None
    for _ in range(command_count):
        if pos + 8 > limit:
            raise ValueError("invalid Mach-O load command")
        command, command_size = struct.unpack_from("<II", data, pos)
        if command_size < 8 or pos + command_size > limit:
            raise ValueError("invalid Mach-O load command")
        if command == _MACHO_LC_SEGMENT_64 and command_size >= 72:
            segname = bytes(data[pos + 8:pos + 24]).split(b"\0", 1)[0].decode("utf-8", "replace")
            vmaddr, _, fileoff, filesize, _, initprot, section_count = struct.unpack_from(
                "<QQQQIII", data, pos + 24
            )
            if segname == "__TEXT":
                text_vmaddr = vmaddr
            if filesize > 0 and base + fileoff < limit:
                segments.append(
                    _BinarySegment(
                        va=vmaddr,
                        file_offset=base + fileoff,
                        file_size=min(filesize, limit - (base + fileoff)),
                        executable=bool(initprot & 4),
                    )
                )
            if 72 + section_count * 80 > command_size:
                raise ValueError("invalid Mach-O section table")
            sec_pos = pos + 72
            for _ in range(section_count):
                sectname = bytes(data[sec_pos:sec_pos + 16]).split(b"\0", 1)[0].decode(
                    "utf-8", "replace"
                )
                s_segname = bytes(data[sec_pos + 16:sec_pos + 32]).split(b"\0", 1)[0].decode(
                    "utf-8", "replace"
                )
                s_addr, s_size = struct.unpack_from("<QQ", data, sec_pos + 32)
                s_offset = struct.unpack_from("<I", data, sec_pos + 48)[0]
                s_flags = struct.unpack_from("<I", data, sec_pos + 64)[0]
                is_code = (s_segname, sectname) == ("__TEXT", "__text") or bool(
                    s_flags & (_MACHO_S_ATTR_PURE_INSTRUCTIONS | _MACHO_S_ATTR_SOME_INSTRUCTIONS)
                )
                if is_code and s_size > 0:
                    exec_ranges.append((base + s_offset, base + s_offset + s_size))
                if s_size > 0 and base + s_offset < limit:
                    sections.append(
                        _BinarySection(
                            name=sectname,
                            va=s_addr,
                            file_offset=base + s_offset,
                            size=min(s_size, limit - (base + s_offset)),
                            executable=is_code,
                        )
                    )
                sec_pos += 80
        pos += command_size
    return _BinaryImage(
        fmt="macho",
        arch=arch,
        exec_ranges=_normalized_ranges(exec_ranges, file_size),
        segments=tuple(segments),
        sections=tuple(sections),
        text_vmaddr=text_vmaddr,
    )


def _parse_binary_image(data: bytes | mmap.mmap) -> _BinaryImage:
    if len(data) < 4:
        raise ValueError("truncated executable header")
    magic = bytes(data[:4])
    if magic[:2] == b"MZ":
        return _parse_pe_image(data)
    if magic == b"\x7fELF":
        return _parse_elf_image(data)
    if magic == _MACHO_64_MAGICS[0]:
        return _parse_macho_slice_image(data, 0, len(data))
    fat = _MACHO_FAT_HEADERS.get(magic)
    if fat:
        endian, is_64 = fat
        if len(data) < 8:
            raise ValueError("truncated Mach-O fat header")
        count = struct.unpack_from(endian + "I", data, 4)[0]
        entry_size = 32 if is_64 else 20
        if count == 0 or 8 + count * entry_size > len(data):
            raise ValueError("invalid Mach-O fat header")
        if count == 1:
            offset, size = struct.unpack_from(endian + ("QQ" if is_64 else "II"), data, 16)
            if offset + size > len(data):
                raise ValueError("Mach-O fat slice exceeds file size")
            return _parse_macho_slice_image(data, offset, size)
        raise ValueError("multi-architecture universal Mach-O binaries are not supported")
    raise ValueError("unsupported executable format (expected PE, ELF, or Mach-O)")


# =============================================================================
# Installation Discovery
# =============================================================================

@functools.lru_cache(maxsize=1)
def _reg_install_dirs() -> list[str]:
    dirs: list[str] = []
    if not winreg:
        return dirs
    registry_paths = (
        (winreg.HKEY_CURRENT_USER, r"Software\Microsoft\Windows\CurrentVersion\Uninstall"),
        (winreg.HKEY_LOCAL_MACHINE, r"Software\Microsoft\Windows\CurrentVersion\Uninstall"),
        (winreg.HKEY_LOCAL_MACHINE, r"Software\WOW6432Node\Microsoft\Windows\CurrentVersion\Uninstall"),
    )
    for hive, subkey_path in registry_paths:
        try:
            with winreg.OpenKey(hive, subkey_path) as key:
                try:
                    count = winreg.QueryInfoKey(key)[0]
                except OSError:
                    count = 0
                for index in range(count):
                    try:
                        with winreg.OpenKey(key, winreg.EnumKey(key, index)) as subkey:
                            display_name = str(winreg.QueryValueEx(subkey, "DisplayName")[0]).lower()
                            if "antigravity" in display_name:
                                install_location = winreg.QueryValueEx(subkey, "InstallLocation")[0]
                                if install_location:
                                    dirs.append(install_location)
                    except OSError:
                        continue
        except OSError:
            continue
    return dirs


@functools.lru_cache(maxsize=1)
def _roots() -> list[str]:
    candidates: list[str] = []
    env_vars = (
        "LOCALAPPDATA",
        "ProgramW6432",
        "PROGRAMFILES",
        "PROGRAMFILES(X86)",
        "ProgramData",
        "APPDATA",
    )
    for var in env_vars:
        base = os.environ.get(var)
        if base:
            candidates.extend((base, os.path.join(base, "Programs")))
    userprofile = os.environ.get("USERPROFILE", "")
    candidates.extend((
        os.path.join(userprofile, "scoop", "apps"),
        os.path.join(os.environ.get("SCOOP", ""), "apps"),
    ))
    candidates.extend(_reg_install_dirs())

    seen: set[str] = set()
    roots: list[str] = []
    for candidate in candidates:
        if candidate and os.path.isdir(candidate):
            key = os.path.normcase(os.path.realpath(candidate))
            if key not in seen:
                seen.add(key)
                roots.append(candidate)
    return roots


def _dedup_newest(paths: Sequence[str]) -> list[str]:
    existing = sorted(
        {path for path in paths if os.path.exists(path)},
        key=lambda path: os.path.getmtime(path),
        reverse=True,
    )
    seen: set[str] = set()
    deduped: list[str] = []
    for path in existing:
        key = os.path.normcase(os.path.realpath(path))
        if key not in seen:
            seen.add(key)
            deduped.append(path)
    return deduped


def _find_marker_in_roots(roots: Sequence[str], rel: str) -> list[str]:
    hits: list[str] = []
    for root in roots:
        hits.extend(glob.glob(os.path.join(root, "*ntigravity*", rel)))
        hits.extend(glob.glob(os.path.join(root, "*ntigravity*", "*", rel)))
        direct = os.path.join(root, rel)
        if os.path.isfile(direct):
            hits.append(direct)
    return _dedup_newest(hits)


def find_marker(rel: str) -> list[str]:
    """Find a marker below known Windows install roots."""
    return _find_marker_in_roots(_roots(), rel)


def _posix_install_roots(*launchers: str) -> list[str]:
    home = os.path.expanduser("~")
    roots = [
        "/opt",
        "/usr/share",
        "/usr/lib",
        "/usr/local/share",
        "/usr/local/lib",
        "/Applications",
        os.path.join(home, ".local", "share"),
        os.path.join(home, "Applications"),
        os.path.join(home, "Downloads"),
        home,
    ]
    for launcher in launchers:
        found = shutil.which(launcher)
        if found:
            roots.append(os.path.dirname(os.path.realpath(found)))
    return roots


def _posix_find(rel: str, *launchers: str) -> list[str]:
    """Find a marker below known POSIX install roots."""
    return _find_marker_in_roots(_posix_install_roots(*launchers), rel)

# =============================================================================
# Binary Gates, Shell Wrappers & Patching Engine
# =============================================================================

# Binary gates use re.S so wildcards match every displacement byte, including 0x0a.
class SignatureNotFound(LookupError):
    """Raised when no matching original or patched signature exists."""


class SignatureAmbiguous(LookupError):
    """Raised when multiple or mixed signatures prevent safe patching."""


AcceptFunc = Callable[[bytes | mmap.mmap, re.Match[bytes], int, int], bool]


def _unique_match(
    pattern: re.Pattern[bytes],
    data: bytes | mmap.mmap,
    ranges: RangeList,
    label: str,
    accept: AcceptFunc | None = None,
) -> re.Match[bytes] | None:
    found: re.Match[bytes] | None = None
    for start, end in ranges:
        pos = start
        while pos < end:
            match = pattern.search(data, pos, end)
            if not match:
                break
            next_pos = max(match.end(), match.start() + 1)
            if accept is not None and not accept(data, match, start, end):
                pos = next_pos
                continue
            if found is not None:
                raise SignatureAmbiguous(f"{label} signature is not unique — refusing to guess")
            found = match
            pos = next_pos
    return found


class Gate:
    """Single architecture-specific binary signature and byte replacement."""

    def __init__(
        self,
        sig: bytes,
        patched: bytes,
        fix: bytes,
        offset: int = 0,
        desc: str = "",
        arch: str | None = None,
        accept: AcceptFunc | None = None,
    ) -> None:
        self.sig = re.compile(sig, re.S)
        self.patched = re.compile(patched, re.S)
        self.fix = fix
        self.offset = offset
        self.desc = desc
        self.arch = arch
        self.accept = accept

    def find(
        self, data: bytes | mmap.mmap, ranges: RangeList | None = None
    ) -> tuple[str, int]:
        """Return state and write offset for one unambiguous signature."""
        search_ranges = ranges or ((0, len(data)),)
        original = _unique_match(self.sig, data, search_ranges, "unpatched gate", self.accept)
        patched = _unique_match(self.patched, data, search_ranges, "patched gate", self.accept)
        if original and patched:
            raise SignatureAmbiguous("both patched and unpatched gate signatures are present")
        if patched:
            return ("patched", patched.start() + self.offset)
        if original:
            return ("unpatched", original.start() + self.offset)
        raise SignatureNotFound("gate signature not found (unsupported version?)")

    def resolve(
        self,
        data: bytes | mmap.mmap,
        ranges: RangeList | None = None,
        arch: str | None = None,
    ) -> tuple[str, int, Gate]:
        kind, offset = self.find(data, ranges)
        return kind, offset, self


class MultiGate:
    """Select one architecture-specific gate."""

    def __init__(self, *gates: Gate, desc: str = "") -> None:
        self.gates = gates
        self.desc = desc

    def resolve(
        self,
        data: bytes | mmap.mmap,
        ranges: RangeList | None = None,
        arch: str | None = None,
    ) -> tuple[str, int, Gate]:
        matches: list[tuple[str, int, Gate]] = []
        eligible = [
            gate
            for gate in self.gates
            if arch is None or gate.arch is None or gate.arch == arch
        ]
        for gate in eligible:
            try:
                matches.append(gate.resolve(data, ranges, arch))
            except SignatureNotFound:
                pass
        if len(matches) > 1:
            raise SignatureAmbiguous("multiple architecture gate signatures matched")
        if matches:
            return matches[0]
        raise SignatureNotFound("no architecture gate signature matched (unsupported version?)")


@dataclass(frozen=True)
class ResolvedPatch:
    """Concrete patch bytes and metadata resolved dynamically for a binary."""

    fix: bytes
    desc: str
    arch: str | None = None


@dataclass(frozen=True)
class _GoFunc:
    name: str
    va: int
    file_offset: int
    size: int


@dataclass(frozen=True)
class _GoPclntab:
    pcln_foff: int
    pcln_va: int | None
    nfunc: int
    text_start: int
    funcname_base: int
    funcname_end: int
    ftab_base: int
    max_entryoff: int

    def find_functions(
        self,
        data: bytes | mmap.mmap,
        image: _BinaryImage,
        needles: Sequence[bytes],
    ) -> list[_GoFunc]:
        fntab = bytes(data[self.funcname_base:self.funcname_end])
        target_noffs: dict[int, str] = {}
        for needle in needles:
            pos = 0
            while True:
                pos = fntab.find(needle, pos)
                if pos == -1:
                    break
                start = fntab.rfind(b"\0", 0, pos) + 1
                end = fntab.find(b"\0", pos)
                if end == -1:
                    end = len(fntab)
                if start not in target_noffs:
                    target_noffs[start] = fntab[start:end].decode("utf-8", "replace")
                pos = end + 1
        if not target_noffs:
            return []

        ftab_size = (self.nfunc + 1) * 8
        ftab_bytes = bytes(data[self.ftab_base:self.ftab_base + ftab_size])
        ftab_arr = array.array("I")
        ftab_arr.frombytes(ftab_bytes)
        if sys.byteorder != "little":
            ftab_arr.byteswap()
        if ftab_arr.itemsize != 4 or len(ftab_arr) < (self.nfunc + 1) * 2:
            raise ValueError("invalid Go ftab array")

        unpack_i32 = struct.Struct("<i").unpack_from
        file_len = len(data)
        found: list[_GoFunc] = []
        for i in range(self.nfunc):
            funcoff = ftab_arr[i * 2 + 1]
            name_pos = self.ftab_base + funcoff + 4
            if name_pos + 4 > file_len:
                continue
            noff = unpack_i32(data, name_pos)[0]
            name = target_noffs.get(noff)
            if name is None:
                continue
            entryoff = ftab_arr[i * 2]
            next_entryoff = ftab_arr[(i + 1) * 2]
            size = next_entryoff - entryoff
            if size <= 0:
                continue
            va = self.text_start + entryoff
            foff = image.va_to_file(va, size)
            if foff is None:
                continue
            found.append(_GoFunc(name=name, va=va, file_offset=foff, size=size))
        return found


def _elf_relocations_for_range(
    data: bytes | mmap.mmap, image: _BinaryImage, va_start: int, va_end: int
) -> dict[int, int]:
    rela = image.section(".rela.dyn")
    if rela is None or rela.size < 24:
        return {}
    entry_count = rela.size // 24
    base = rela.file_offset
    valid_types = (_ELF_R_X86_64_RELATIVE, _ELF_R_AARCH64_RELATIVE)

    # Fast path: .rela.dyn is normally sorted by r_offset.
    lo, hi = 0, entry_count
    while lo < hi:
        mid = (lo + hi) // 2
        r_offset = struct.unpack_from("<Q", data, base + mid * 24)[0]
        if r_offset < va_start:
            lo = mid + 1
        else:
            hi = mid
    relocs: dict[int, int] = {}
    index = lo
    while index < entry_count:
        r_offset, r_info, r_addend = struct.unpack_from("<QQq", data, base + index * 24)
        if r_offset >= va_end:
            break
        if (r_info & 0xFFFFFFFF) in valid_types:
            relocs[r_offset] = r_addend
        index += 1

    if va_start in relocs:
        return relocs

    # Fallback if .rela.dyn is not sorted by r_offset.
    first_off = struct.unpack_from("<Q", data, base)[0]
    last_off = struct.unpack_from("<Q", data, base + (entry_count - 1) * 24)[0]
    needle = struct.pack("<Q", va_start)
    if first_off > last_off or data.find(needle, base, base + entry_count * 24) != -1:
        relocs.clear()
        for off in range(base, base + entry_count * 24, 24):
            r_offset, r_info, r_addend = struct.unpack_from("<QQq", data, off)
            if va_start <= r_offset < va_end and (r_info & 0xFFFFFFFF) in valid_types:
                relocs[r_offset] = r_addend
    return relocs


def _parse_pcheader_at(
    data: bytes | mmap.mmap, offset: int, arch: str | None
) -> tuple[int, int, int, int, int, int, int] | None:
    """Validate a Go 1.18+ pcHeader at offset; return header fields or None."""
    file_len = len(data)
    if offset < 0 or offset + 72 > file_len:
        return None
    if bytes(data[offset:offset + 6]) not in _GO_PCLNTAB_MAGICS:
        return None
    min_lc, ptr_size = data[offset + 6], data[offset + 7]
    if ptr_size != 8 or min_lc not in (1, 2, 4):
        return None
    if arch == "x64" and min_lc != 1:
        return None
    if arch == "arm64" and min_lc != 4:
        return None
    nfunc, _nfiles, text_start, fn_off, cu_off, file_off, pc_off, pcln_off = struct.unpack_from(
        "<8Q", data, offset + 8
    )
    if not 0 < nfunc < 10_000_000:
        return None
    if fn_off < 72 or pcln_off < 72:
        return None
    ftab_base = offset + pcln_off
    ftab_end = ftab_base + (nfunc + 1) * 8
    if ftab_end > file_len or offset + fn_off >= file_len:
        return None
    first_entryoff = struct.unpack_from("<I", data, ftab_base)[0]
    max_entryoff = struct.unpack_from("<I", data, ftab_base + nfunc * 8)[0]
    if max_entryoff == 0 or first_entryoff >= max_entryoff or max_entryoff > file_len:
        return None
    greater_offs = [off for off in (cu_off, file_off, pc_off, pcln_off) if off > fn_off]
    fn_end = min(file_len, offset + min(greater_offs)) if greater_offs else file_len
    if fn_end <= offset + fn_off:
        return None
    return (nfunc, text_start, offset + fn_off, fn_end, ftab_base, max_entryoff, pcln_off)


def _find_pclntab_offset(
    data: bytes | mmap.mmap, image: _BinaryImage, exec_ranges: RangeList
) -> tuple[int, tuple[int, int, int, int, int, int, int]]:
    # 1. Named pclntab section fast path.
    sec = image.section(*_GO_PCLNTAB_SECTIONS)
    if sec is not None:
        parsed = _parse_pcheader_at(data, sec.file_offset, image.arch)
        if parsed is not None:
            return sec.file_offset, parsed

    # 2. ELF .go.module slot 0 points directly to pcHeader.
    if image.fmt == "elf":
        go_mod = image.section(".go.module")
        if go_mod is not None and go_mod.size >= 8:
            relocs = _elf_relocations_for_range(data, image, go_mod.va, go_mod.va + 8)
            pcln_va = relocs.get(go_mod.va, struct.unpack_from("<Q", data, go_mod.file_offset)[0])
            pcln_foff = image.va_to_file(pcln_va, 72) if pcln_va else None
            if pcln_foff is not None:
                parsed = _parse_pcheader_at(data, pcln_foff, image.arch)
                if parsed is not None:
                    return pcln_foff, parsed

    # 3. Fallback scan across non-executable sections (or non-exec file gaps).
    scan_ranges: list[tuple[int, int]] = []
    for section in image.sections:
        if not section.executable and section.size >= 72:
            scan_ranges.append((section.file_offset, section.file_offset + section.size))
    if not scan_ranges:
        pos = 0
        for start, stop in exec_ranges:
            if pos < start:
                scan_ranges.append((pos, start))
            pos = max(pos, stop)
        if pos < len(data):
            scan_ranges.append((pos, len(data)))

    hits: list[tuple[int, tuple[int, int, int, int, int, int, int]]] = []
    seen_offsets: set[int] = set()
    for start, stop in _normalized_ranges(scan_ranges, len(data)):
        for magic in _GO_PCLNTAB_MAGICS:
            pos = start
            while pos < stop:
                idx = data.find(magic, pos, stop)
                if idx == -1:
                    break
                if idx not in seen_offsets:
                    parsed = _parse_pcheader_at(data, idx, image.arch)
                    if parsed is not None:
                        seen_offsets.add(idx)
                        hits.append((idx, parsed))
                pos = idx + 1
    if len(hits) > 1:
        raise SignatureAmbiguous("multiple Go pclntab headers found — refusing to guess")
    if not hits:
        raise SignatureNotFound("Go pclntab not found (unsupported binary?)")
    return hits[0]


def _resolve_text_start_from_moduledata(
    data: bytes | mmap.mmap,
    image: _BinaryImage,
    exec_ranges: RangeList,
    pcln_va: int,
    max_entryoff: int,
    valid_text_start: Callable[[int], bool],
) -> int | None:
    def _find_minpc_in_slots(slots: Sequence[int]) -> int | None:
        candidates = {
            slots[i]
            for i in range(len(slots) - 1)
            if slots[i + 1] - slots[i] == max_entryoff and valid_text_start(slots[i])
        }
        return next(iter(candidates)) if len(candidates) == 1 else None

    if image.fmt == "elf":
        go_mod = image.section(".go.module")
        if go_mod is not None and go_mod.size >= 16:
            count = min(go_mod.size // 8, 96)
            relocs = _elf_relocations_for_range(
                data, image, go_mod.va, go_mod.va + count * 8
            )
            slots = [
                relocs.get(
                    go_mod.va + i * 8,
                    struct.unpack_from("<Q", data, go_mod.file_offset + i * 8)[0],
                )
                for i in range(count)
            ]
            if slots and slots[0] == pcln_va:
                found = _find_minpc_in_slots(slots)
                if found is not None:
                    return found

    # Search data sections for moduledata starting with pcHeader == pcln_va
    # (supports direct pointers in PE/ELF/Mach-O and dyld chained rebase pointers on Mach-O).
    decoders: list[Callable[[int], int | None]] = [lambda raw: raw]
    if image.fmt == "macho":
        decoders.append(
            lambda raw: None
            if (raw >> 63)
            else ((raw & 0xFFFFFFFFF) | (((raw >> 36) & 0xFF) << 56))
        )
        if image.text_vmaddr is not None:
            base_vm = image.text_vmaddr
            decoders.append(
                lambda raw, b=base_vm: None if (raw >> 63) else (b + (raw & 0xFFFFFFFFF))
            )

    candidate_sections = [
        sec for sec in image.sections if not sec.executable and sec.name in _GO_MODULE_SECTIONS
    ]
    if not candidate_sections:
        candidate_sections = [sec for sec in image.sections if not sec.executable]

    candidates: set[int] = set()
    pcln_direct = struct.pack("<Q", pcln_va)
    pcln_low32 = struct.pack("<I", pcln_va & 0xFFFFFFFF)
    pcln_off32 = (
        struct.pack("<I", (pcln_va - image.text_vmaddr) & 0xFFFFFFFF)
        if image.fmt == "macho" and image.text_vmaddr is not None and pcln_va >= image.text_vmaddr
        else None
    )

    for sec in candidate_sections:
        sec_start = sec.file_offset
        sec_end = sec_start + sec.size
        needles = [pcln_direct]
        if image.fmt == "macho":
            needles.append(pcln_low32)
            if pcln_off32 is not None and pcln_off32 != pcln_low32:
                needles.append(pcln_off32)
        seen_pos: set[int] = set()
        for needle in needles:
            pos = sec_start
            while pos + 8 <= sec_end:
                hit = data.find(needle, pos, sec_end)
                if hit == -1:
                    break
                pos = hit + 1
                if (hit - sec_start) % 8 != 0 or hit in seen_pos or hit + 16 > sec_end:
                    continue
                seen_pos.add(hit)
                raw0 = struct.unpack_from("<Q", data, hit)[0]
                slot_count = min((sec_end - hit) // 8, 64)
                raw_slots = struct.unpack_from(f"<{slot_count}Q", data, hit)
                for decode in decoders:
                    if decode(raw0) != pcln_va:
                        continue
                    decoded = [decode(v) for v in raw_slots]
                    for i in range(len(decoded) - 1):
                        a, b = decoded[i], decoded[i + 1]
                        if (
                            a is not None
                            and b is not None
                            and b - a == max_entryoff
                            and valid_text_start(a)
                        ):
                            candidates.add(a)
    return next(iter(candidates)) if len(candidates) == 1 else None


def _resolve_text_start_by_anchor(
    data: bytes | mmap.mmap,
    image: _BinaryImage,
    exec_ranges: RangeList,
    nfunc: int,
    fn_base: int,
    fn_end: int,
    ftab_base: int,
    valid_text_start: Callable[[int], bool],
) -> int | None:
    """Recover textStart via GetHasValidAuth + sampled Go stack-split prologues."""
    fntab = bytes(data[fn_base:fn_end])
    needle = b"(*AuthResult).GetHasValidAuth"
    getter_noffs: set[int] = set()
    pos = 0
    while True:
        pos = fntab.find(needle, pos)
        if pos == -1:
            break
        start = fntab.rfind(b"\0", 0, pos) + 1
        end = fntab.find(b"\0", pos)
        if end == -1:
            end = len(fntab)
        if re.search(
            r"(?:^|[/.])\(\*AuthResult\)\.GetHasValidAuth$",
            fntab[start:end].decode("utf-8", "replace"),
        ):
            getter_noffs.add(start)
        pos = end + 1
    if len(getter_noffs) != 1:
        return None
    getter_noff = next(iter(getter_noffs))

    ftab_bytes = bytes(data[ftab_base:ftab_base + (nfunc + 1) * 8])
    ftab_arr = array.array("I")
    ftab_arr.frombytes(ftab_bytes)
    if sys.byteorder != "little":
        ftab_arr.byteswap()
    unpack_i32 = struct.Struct("<i").unpack_from
    anchor_entryoffs: list[int] = []
    large_entryoffs: list[int] = []
    for i in range(nfunc):
        funcoff = ftab_arr[i * 2 + 1]
        entryoff = ftab_arr[i * 2]
        size = ftab_arr[(i + 1) * 2] - entryoff
        if size >= 128:
            large_entryoffs.append(entryoff)
        if (
            ftab_base + funcoff + 8 <= len(data)
            and unpack_i32(data, ftab_base + funcoff + 4)[0] == getter_noff
        ):
            anchor_entryoffs.append(entryoff)
    if len(anchor_entryoffs) != 1 or not large_entryoffs:
        return None
    anchor_eoff = anchor_entryoffs[0]

    step = max(1, len(large_entryoffs) // 64)
    sampled = large_entryoffs[::step][:64]
    validated: set[int] = set()
    if image.arch == "x64":
        pattern = re.compile(
            rb"\x48\x85\xc0(?:\x74.|\x0f\x84....)(?:\x0f\xb6|\x8a)(?:\x00|\x40.|\x80....)\xc3",
            re.S,
        )
        candidate_foffs: list[int] = [
            match.start()
            for r_start, r_end in exec_ranges
            for match in pattern.finditer(data, r_start, r_end)
        ]
    elif image.arch == "arm64":
        candidate_foffs = []
        ret_insn = b"\xc0\x03\x5f\xd6"
        for r_start, r_end in exec_ranges:
            pos = r_start
            while pos < r_end:
                hit = data.find(ret_insn, pos, r_end)
                if hit == -1:
                    break
                pos = hit + 1
                start_off = hit - 8
                if start_off < r_start or start_off % 4 != 0:
                    continue
                i0, i1 = struct.unpack_from("<II", data, start_off)
                if (i0 & 0xFF00001F) == 0xB4000000 and (i1 & 0xFFC003FF) == 0x39400000:
                    candidate_foffs.append(start_off)
    else:
        return None

    for hit_foff in candidate_foffs:
        hit_va = image.file_to_va(hit_foff, 12)
        if hit_va is None:
            continue
        cand = hit_va - anchor_eoff
        if not valid_text_start(cand):
            continue
        ok_prologues = 0
        for eoff in sampled:
            foff = image.va_to_file(cand + eoff, 4)
            if foff is None or not image.in_exec_ranges(foff, 4, exec_ranges):
                ok_prologues = -1
                break
            if image.arch == "x64":
                if bytes(data[foff:foff + 3]) == b"\x49\x3b\x66":
                    ok_prologues += 1
            else:
                insn = struct.unpack_from("<I", data, foff)[0]
                if (insn & 0xFFC003FF) == 0xF9400390:
                    ok_prologues += 1
        if ok_prologues >= max(1, (len(sampled) * 3) // 5):
            validated.add(cand)
    return next(iter(validated)) if len(validated) == 1 else None


def _parse_go_pclntab(
    data: bytes | mmap.mmap, image: _BinaryImage, exec_ranges: RangeList
) -> _GoPclntab:
    pcln_foff, (nfunc, header_text_start, fn_base, fn_end, ftab_base, max_entryoff, _) = (
        _find_pclntab_offset(data, image, exec_ranges)
    )
    pcln_va = image.file_to_va(pcln_foff, 72)

    def valid_text_start(va: int) -> bool:
        foff = image.va_to_file(va, max_entryoff)
        return foff is not None and image.in_exec_ranges(foff, max_entryoff, exec_ranges)

    text_start: int | None = None
    if header_text_start and valid_text_start(header_text_start):
        text_start = header_text_start
    elif image.fmt == "elf" and pcln_va is not None:
        relocs = _elf_relocations_for_range(data, image, pcln_va + 24, pcln_va + 32)
        rel_text = relocs.get(pcln_va + 24)
        if rel_text is not None and valid_text_start(rel_text):
            text_start = rel_text

    if text_start is None and pcln_va is not None:
        text_start = _resolve_text_start_from_moduledata(
            data, image, exec_ranges, pcln_va, max_entryoff, valid_text_start
        )
    if text_start is None:
        text_start = _resolve_text_start_by_anchor(
            data, image, exec_ranges, nfunc, fn_base, fn_end, ftab_base, valid_text_start
        )
    if text_start is None:
        raise SignatureNotFound("could not resolve Go textStart from pclntab")

    return _GoPclntab(
        pcln_foff=pcln_foff,
        pcln_va=pcln_va,
        nfunc=nfunc,
        text_start=text_start,
        funcname_base=fn_base,
        funcname_end=fn_end,
        ftab_base=ftab_base,
        max_entryoff=max_entryoff,
    )


# -----------------------------------------------------------------------------
# Architecture Instruction Helpers & Semantic Go Gate Resolvers
# -----------------------------------------------------------------------------

def _sign_extend(value: int, bits: int) -> int:
    sign = 1 << (bits - 1)
    return (value & (sign - 1)) - (value & sign)


_X64_LEGACY_PREFIXES = frozenset(
    (0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65, 0x66, 0x67, 0xF0, 0xF2, 0xF3)
)
_X64_0F_NO_MODRM = frozenset(
    (0x05, 0x07, 0x0B, 0x31, 0x77, 0xA0, 0xA1, 0xA2, 0xA8, 0xA9, *range(0xC8, 0xD0))
)
_X64_0F_MODRM_IMM8 = frozenset(
    (0x70, 0x71, 0x72, 0x73, 0xA4, 0xAC, 0xBA, 0xC2, 0xC4, 0xC5, 0xC6)
)
_X64_0F_MODRM = frozenset((
    *range(0x10, 0x20),
    *range(0x28, 0x30),
    *range(0x40, 0x70),
    0x74, 0x75, 0x76, 0x7C, 0x7D, 0x7E, 0x7F,
    *range(0x90, 0xA0),
    0xA3, 0xA5, 0xAB, 0xAD, 0xAE, 0xAF,
    *range(0xB0, 0xC2),
    0xC3, 0xC7,
    *range(0xD0, 0x100),
))
_X64_1B_NO_OPERAND = frozenset((
    *range(0x50, 0x60),
    *range(0x90, 0x9A),
    *range(0x9B, 0xA0),
    0xA4, 0xA5, 0xA6, 0xA7, 0xAA, 0xAB, 0xAC, 0xAD, 0xAE, 0xAF,
    0xC3, 0xC9, 0xCC, 0xF5,
    *range(0xF8, 0xFE),
))
_X64_1B_MODRM = frozenset((
    0x63, 0x84, 0x85, 0x86, 0x87, 0x88, 0x89, 0x8A, 0x8B, 0x8D, 0x8F,
    0xD0, 0xD1, 0xD2, 0xD3, 0xFE, 0xFF,
))
_X64_1B_IMM8 = frozenset((
    0x6A, 0xA8, 0xCD, 0xE0, 0xE1, 0xE2, 0xE3, 0xEB,
    *range(0x70, 0x80),
    *range(0xB0, 0xB8),
))


def _x64_modrm_len(buf: bytes, pos: int, end: int) -> tuple[int, int] | None:
    if pos >= end:
        return None
    modrm = buf[pos]
    mod = modrm >> 6
    reg_op = (modrm >> 3) & 7
    rm = modrm & 7
    size = 1
    if mod != 3:
        if rm == 4:
            if pos + 1 >= end:
                return None
            sib = buf[pos + 1]
            size += 1
            if mod == 0 and (sib & 7) == 5:
                size += 4
        if mod == 0 and rm == 5:
            size += 4
        elif mod == 1:
            size += 1
        elif mod == 2:
            size += 4
    if pos + size > end:
        return None
    return size, reg_op


def _x64_insn_len(buf: bytes, pos: int) -> int | None:
    """Return length of the x86-64 instruction at pos, or None to fail closed."""
    end = len(buf)
    cur = pos
    has_66 = has_67 = has_simd = False
    while cur < end and buf[cur] in _X64_LEGACY_PREFIXES:
        b = buf[cur]
        if b == 0x66:
            has_66 = True
        elif b == 0x67:
            has_67 = True
        elif b in (0xF2, 0xF3):
            has_simd = True
        cur += 1
    if cur >= end:
        return None
    op = buf[cur]

    # VEX 2-byte / 3-byte prefixes (never valid after 66/F2/F3/67 or REX).
    if op == 0xC5:
        if has_66 or has_67 or has_simd or cur + 3 > end:
            return None
        op2 = buf[cur + 2]
        cur += 3
        if op2 == 0x77:
            return cur - pos
        modrm = _x64_modrm_len(buf, cur, end)
        if modrm is None:
            return None
        cur += modrm[0] + (1 if op2 in _X64_0F_MODRM_IMM8 else 0)
        return cur - pos if cur <= end else None
    if op == 0xC4:
        if has_66 or has_67 or has_simd or cur + 4 > end:
            return None
        mm = buf[cur + 1] & 0x1F
        op2 = buf[cur + 3]
        cur += 4
        if mm == 1 and op2 == 0x77:
            return cur - pos
        if mm not in (1, 2, 3):
            return None
        modrm = _x64_modrm_len(buf, cur, end)
        if modrm is None:
            return None
        imm = 1 if (mm == 3 or (mm == 1 and op2 in _X64_0F_MODRM_IMM8)) else 0
        cur += modrm[0] + imm
        return cur - pos if cur <= end else None

    rex_w = False
    if 0x40 <= op <= 0x4F:
        rex_w = bool(op & 0x08)
        cur += 1
        if cur >= end:
            return None
        op = buf[cur]
    cur += 1
    imm_word = 2 if (has_66 and not rex_w) else 4

    def _modrm_extra(imm: int = 0) -> int | None:
        if has_67:
            return None
        modrm = _x64_modrm_len(buf, cur, end)
        if modrm is None or cur + modrm[0] + imm > end:
            return None
        return cur + modrm[0] + imm - pos

    if op == 0x0F:
        if cur >= end:
            return None
        op2 = buf[cur]
        cur += 1
        if op2 == 0x38:
            if cur >= end:
                return None
            cur += 1
            return _modrm_extra(0)
        if op2 == 0x3A:
            if cur >= end:
                return None
            cur += 1
            return _modrm_extra(1)
        if op2 in _X64_0F_NO_MODRM:
            return cur - pos
        if 0x80 <= op2 <= 0x8F:
            return (cur + 4 - pos) if cur + 4 <= end else None
        if op2 in _X64_0F_MODRM_IMM8:
            return _modrm_extra(1)
        if op2 in _X64_0F_MODRM:
            return _modrm_extra(0)
        return None

    if op < 0x40:
        low = op & 7
        if low <= 3:
            return _modrm_extra(0)
        if low == 4:
            return (cur + 1 - pos) if cur + 1 <= end else None
        if low == 5:
            return (cur + imm_word - pos) if cur + imm_word <= end else None
        return None
    if op in _X64_1B_NO_OPERAND:
        return cur - pos
    if op in _X64_1B_MODRM:
        return _modrm_extra(0)
    if op in _X64_1B_IMM8:
        return (cur + 1 - pos) if cur + 1 <= end else None
    if op in (0x68, 0xA9):
        return (cur + imm_word - pos) if cur + imm_word <= end else None
    if op in (0xE8, 0xE9):
        return (cur + 4 - pos) if cur + 4 <= end else None
    if op == 0xC2:
        return (cur + 2 - pos) if cur + 2 <= end else None
    if op == 0xC8:
        return (cur + 3 - pos) if cur + 3 <= end else None
    if 0xA0 <= op <= 0xA3:
        sz = 4 if has_67 else 8
        return (cur + sz - pos) if cur + sz <= end else None
    if 0xB8 <= op <= 0xBF:
        sz = 8 if rex_w else (2 if has_66 else 4)
        return (cur + sz - pos) if cur + sz <= end else None
    if op in (0x6B, 0x80, 0x83, 0xC0, 0xC1, 0xC6):
        return _modrm_extra(1)
    if op in (0x69, 0x81, 0xC7):
        return _modrm_extra(imm_word)
    if op in (0xF6, 0xF7):
        if has_67:
            return None
        modrm = _x64_modrm_len(buf, cur, end)
        if modrm is None:
            return None
        extra = (1 if op == 0xF6 else imm_word) if modrm[1] in (0, 1) else 0
        return (cur + modrm[0] + extra - pos) if cur + modrm[0] + extra <= end else None
    return None


def _x64_decode_boundaries(body: bytes) -> tuple[list[int], set[int]]:
    """Decode every instruction boundary in an x64 Go function; fail closed on unknown opcodes."""
    boundaries: list[int] = []
    pos = 0
    end = len(body)
    while pos < end:
        length = _x64_insn_len(body, pos)
        if length is None or length <= 0:
            raise SignatureNotFound(f"could not decode x64 instruction at +0x{pos:x}")
        boundaries.append(pos)
        pos += length
    return boundaries, set(boundaries)


def _x64_is_control_flow(body: bytes, pos: int) -> bool:
    cur = pos
    end = len(body)
    while cur < end and body[cur] in _X64_LEGACY_PREFIXES:
        cur += 1
    if cur < end and 0x40 <= body[cur] <= 0x4F:
        cur += 1
    if cur >= end:
        return True
    op = body[cur]
    if 0x70 <= op <= 0x7F or op in (0xC2, 0xC3, 0xCA, 0xCB, 0xCC, 0xE0, 0xE1, 0xE2, 0xE3, 0xE8, 0xE9, 0xEB):
        return True
    if op == 0x0F and cur + 1 < end and (0x80 <= body[cur + 1] <= 0x8F or body[cur + 1] == 0x0B):
        return True
    if op == 0xFF and cur + 1 < end and ((body[cur + 1] >> 3) & 7) in (2, 3, 4, 5):
        return True
    return False


def _decode_has_valid_auth_offset(
    data: bytes | mmap.mmap, image: _BinaryImage, pclntab: _GoPclntab
) -> int:
    """Extract AuthResult.HasValidAuth byte offset from GetHasValidAuth; fail closed if absent."""
    getters = [
        fn
        for fn in pclntab.find_functions(data, image, (b"(*AuthResult).GetHasValidAuth",))
        if re.search(r"(?:^|[/.])\(\*AuthResult\)\.GetHasValidAuth$", fn.name)
    ]
    if not getters:
        raise SignatureNotFound("AuthResult.GetHasValidAuth symbol not found")
    offsets: set[int] = set()
    for fn in getters:
        body = bytes(data[fn.file_offset:fn.file_offset + fn.size])
        if image.arch == "x64":
            boundaries, boundary_set = _x64_decode_boundaries(body)
            found_off: int | None = None
            for pos in boundaries:
                if body[pos:pos + 3] != b"\x48\x85\xc0":
                    continue
                je = _x64_decode_jcc(body, pos + 3, 0x74, 0x84)
                if je is None or je[1] not in boundary_set:
                    continue
                load_pos = pos + 3 + je[0]
                if load_pos not in boundary_set:
                    continue
                if body[load_pos:load_pos + 2] == b"\x0f\xb6":
                    op_pos = load_pos + 2
                elif load_pos < len(body) and body[load_pos] == 0x8A:
                    op_pos = load_pos + 1
                else:
                    continue
                if op_pos >= len(body):
                    continue
                modrm = body[op_pos]
                if modrm == 0x00 and op_pos + 1 < len(body) and body[op_pos + 1] == 0xC3:
                    off = 0
                elif modrm == 0x40 and op_pos + 2 < len(body) and body[op_pos + 2] == 0xC3:
                    off = struct.unpack_from("<b", body, op_pos + 1)[0]
                elif modrm == 0x80 and op_pos + 5 < len(body) and body[op_pos + 5] == 0xC3:
                    off = struct.unpack_from("<i", body, op_pos + 1)[0]
                else:
                    continue
                if not 0 <= off <= 0x400:
                    continue
                if found_off is not None and found_off != off:
                    raise SignatureAmbiguous("ambiguous AuthResult.GetHasValidAuth offset")
                found_off = off
            if found_off is None:
                raise SignatureNotFound("could not decode AuthResult.GetHasValidAuth (x64)")
            offsets.add(found_off)
        elif image.arch == "arm64":
            found_off = None
            for pos in range(0, len(body) - 11, 4):
                i0, i1, i2 = struct.unpack_from("<III", body, pos)
                if (
                    (i0 & 0xFF00001F) == 0xB4000000
                    and (i1 & 0xFFC003FF) == 0x39400000
                    and i2 == 0xD65F03C0
                ):
                    off = (i1 >> 10) & 0xFFF
                    if found_off is not None and found_off != off:
                        raise SignatureAmbiguous("ambiguous AuthResult.GetHasValidAuth offset")
                    found_off = off
            if found_off is None or not 0 <= found_off <= 0x400:
                raise SignatureNotFound("could not decode AuthResult.GetHasValidAuth (arm64)")
            offsets.add(found_off)
    if len(offsets) != 1:
        raise SignatureAmbiguous("conflicting AuthResult.GetHasValidAuth offsets")
    return next(iter(offsets))


_X64_NEAR_JE_PATCH = b"\x66\x90\x66\x90\x66\x90"


def _x64_skip_nops(
    body: bytes, pos: int, allow_single_90: bool = True, stop_at_near_patch: bool = False
) -> int:
    end = len(body)
    while pos < end:
        if stop_at_near_patch and body[pos:pos + 6] == _X64_NEAR_JE_PATCH:
            break
        b0 = body[pos]
        if b0 == 0x90 and allow_single_90:
            pos += 1
        elif pos + 2 <= end and body[pos:pos + 2] == b"\x66\x90":
            pos += 2
        elif pos + 3 <= end and body[pos:pos + 3] == b"\x0f\x1f\x00":
            pos += 3
        elif pos + 4 <= end and body[pos:pos + 4] == b"\x0f\x1f\x40\x00":
            pos += 4
        elif pos + 5 <= end and body[pos:pos + 5] == b"\x0f\x1f\x44\x00\x00":
            pos += 5
        elif pos + 6 <= end and body[pos:pos + 6] == b"\x66\x0f\x1f\x44\x00\x00":
            pos += 6
        elif pos + 7 <= end and body[pos:pos + 7] == b"\x0f\x1f\x80\x00\x00\x00\x00":
            pos += 7
        elif pos + 8 <= end and body[pos:pos + 8] == b"\x0f\x1f\x84\x00\x00\x00\x00\x00":
            pos += 8
        elif pos + 9 <= end and body[pos:pos + 9] == b"\x66\x0f\x1f\x84\x00\x00\x00\x00\x00":
            pos += 9
        else:
            break
    return pos


def _x64_encode_test_self(reg: int) -> bytes:
    rex = 0x48 if reg < 8 else 0x4D
    low = reg & 7
    return bytes((rex, 0x85, 0xC0 | (low << 3) | low))


def _x64_decode_test_self(body: bytes, pos: int) -> int | None:
    """Decode `test reg, reg` (64-bit, reg != rsp) -> reg."""
    if pos + 3 <= len(body) and body[pos] in (0x48, 0x4D) and body[pos + 1] == 0x85:
        modrm = body[pos + 2]
        if (modrm & 0xC0) == 0xC0:
            r1 = (modrm >> 3) & 7
            r2 = modrm & 7
            if r1 == r2:
                reg = r2 + (8 if body[pos] == 0x4D else 0)
                if reg != 4:
                    return reg
    return None


def _x64_decode_jcc(body: bytes, pos: int, short_op: int, near_op: int) -> tuple[int, int] | None:
    """Decode short/near conditional jump; return (length, target_rel)."""
    end = len(body)
    if pos + 2 <= end and body[pos] == short_op:
        rel = struct.unpack_from("<b", body, pos + 1)[0]
        return 2, pos + 2 + rel
    if pos + 6 <= end and body[pos] == 0x0F and body[pos + 1] == near_op:
        rel = struct.unpack_from("<i", body, pos + 2)[0]
        return 6, pos + 6 + rel
    return None


def _x64_decode_mem_byte_imm(
    body: bytes,
    pos: int,
    opcode: int,
    reg_op: int,
    field_offset: int,
    imm_val: int,
) -> tuple[int, int, int, bytes, bytes] | None:
    """Decode `[REX.B?] op [reg+disp], imm8` at an instruction boundary."""
    end = len(body)
    cur = pos
    with_rex_b = cur < end and body[cur] == 0x41
    if with_rex_b:
        cur += 1
    if cur + 2 > end or body[cur] != opcode:
        return None
    modrm = body[cur + 1]
    if ((modrm >> 3) & 7) != reg_op:
        return None
    mod = (modrm >> 6) & 3
    rm = modrm & 7
    if mod == 3 or (mod == 0 and rm == 5):
        return None
    reg = rm + (8 if with_rex_b else 0)
    if reg == 4:  # Never rsp.
        return None
    cur += 2
    sib = b""
    if rm == 4:
        if cur >= end or body[cur] != 0x24:
            return None
        sib = b"\x24"
        cur += 1
    if mod == 0:
        disp = 0
        disp_bytes = b""
    elif mod == 1:
        if cur >= end:
            return None
        disp = struct.unpack_from("<b", body, cur)[0]
        disp_bytes = body[cur:cur + 1]
        cur += 1
    else:
        if cur + 4 > end:
            return None
        disp = struct.unpack_from("<i", body, cur)[0]
        disp_bytes = body[cur:cur + 4]
        cur += 4
    if disp != field_offset or cur >= end or body[cur] != imm_val:
        return None
    cur += 1
    return reg, cur - pos, mod, sib, disp_bytes


def _x64_encode_mov_byte_1(reg: int, mod: int, sib: bytes, disp_bytes: bytes) -> bytes:
    rex = b"\x41" if reg >= 8 else b""
    modrm = (mod << 6) | (reg & 7)
    return rex + bytes((0xC6, modrm)) + sib + disp_bytes + b"\x01"


def _x64_canonical_cmp_len(reg: int, field_offset: int) -> int:
    prefix = (1 if reg >= 8 else 0) + (1 if reg == 12 else 0)
    if field_offset == 0 and (reg & 7) != 5:
        return prefix + 3
    if 0 <= field_offset <= 127:
        return prefix + 4
    return prefix + 7


def _x64_has_struct_store(
    body: bytes,
    boundaries: Sequence[int],
    start_pos: int,
    end_pos: int,
    base_reg: int,
    field_offset: int,
    max_insns: int | None = None,
) -> bool:
    """Verify the skipped validator body writes a struct field into [base_reg + disp]."""
    seen = 0
    for pos in boundaries:
        if pos < start_pos:
            continue
        if pos >= end_pos:
            break
        if max_insns is not None and seen >= max_insns:
            break
        seen += 1
        b0 = body[pos]
        if b0 in (0xC3, 0xC9):  # ret / leave ends the token-attachment block.
            break
        cur = pos
        rex = 0
        if 0x40 <= b0 <= 0x4F:
            rex = b0
            cur += 1
        if cur + 2 > end_pos or body[cur] != 0x89:
            continue
        modrm = body[cur + 1]
        mod = (modrm >> 6) & 3
        rm = modrm & 7
        if mod not in (1, 2):
            continue
        reg = rm + (8 if (rex & 0x01) else 0)
        if reg != base_reg:
            continue
        disp_pos = cur + 2
        if rm == 4:
            if disp_pos >= end_pos or body[disp_pos] != 0x24:
                continue
            disp_pos += 1
        if mod == 1 and disp_pos < end_pos:
            disp = struct.unpack_from("<b", body, disp_pos)[0]
        elif mod == 2 and disp_pos + 4 <= end_pos:
            disp = struct.unpack_from("<i", body, disp_pos)[0]
        else:
            continue
        if disp >= 0x10 and disp != field_offset:
            return True
    return False


def _arm64_has_struct_store(
    body: bytes,
    start_pos: int,
    end_pos: int,
    x_base: int,
    field_offset: int,
    max_insns: int = 12,
) -> bool:
    """Verify the skipped ARM64 validator body stores a struct field via [x_base, #off]."""
    limit = min(end_pos, start_pos + max_insns * 4)
    for pos in range(start_pos, limit - 3, 4):
        insn = struct.unpack_from("<I", body, pos)[0]
        if insn == 0xD65F03C0:  # ret
            break
        # str xRt, [x_base, #uimm*8]
        if (insn & 0xFFC00000) == 0xF9000000 and ((insn >> 5) & 0x1F) == x_base:
            off = ((insn >> 10) & 0xFFF) * 8
            if off >= 0x10 and off != field_offset:
                return True
        # stp xRt1, xRt2, [x_base, #simm7*8]
        if (insn & 0xFFC00000) == 0xA9000000 and ((insn >> 5) & 0x1F) == x_base:
            off = _sign_extend((insn >> 15) & 0x7F, 7) * 8
            if off >= 0x10 and off != field_offset:
                return True
    return False


def _x64_find_direct_calls(
    body: bytes, func_va: int, target_va: int, boundaries: Sequence[int]
) -> list[int]:
    hits: list[int] = []
    limit = len(body) - 5
    for pos in boundaries:
        if pos <= limit and body[pos] == 0xE8:
            rel = struct.unpack_from("<i", body, pos + 1)[0]
            if func_va + pos + 5 + rel == target_va:
                hits.append(pos)
    return hits


def _arm64_decode_ldrb_uimm(insn: int, field_offset: int) -> tuple[int, int] | None:
    """Decode `ldrb wT, [xB, #field_offset]` -> (xB, wT)."""
    if (insn & 0xFFC00000) != 0x39400000:
        return None
    if ((insn >> 10) & 0xFFF) != field_offset:
        return None
    base = (insn >> 5) & 0x1F
    rt = insn & 0x1F
    if base == 31 or rt == 31:
        return None
    return base, rt


def _arm64_decode_strb_uimm(insn: int, field_offset: int) -> tuple[int, int] | None:
    """Decode `strb wT, [xB, #field_offset]` -> (xB, wT)."""
    if (insn & 0xFFC00000) != 0x39000000:
        return None
    if ((insn >> 10) & 0xFFF) != field_offset:
        return None
    base = (insn >> 5) & 0x1F
    rt = insn & 0x1F
    if base == 31 or rt == 31:
        return None
    return base, rt


def _arm64_decode_mov_w_1(insn: int) -> int | None:
    """Decode `mov wT, #1` -> wT."""
    if (insn & 0xFFFFFFE0) != 0x52800020:
        return None
    rt = insn & 0x1F
    return None if rt == 31 else rt


def _arm64_decode_tbz_or_cbz(insn: int, pc: int, want_nz: bool) -> tuple[int, int] | None:
    """Decode `tbz/tbnz wT, #0, rel` or `cbz/cbnz wT, rel` -> (wT, target_rel)."""
    tb_op = 0x37000000 if want_nz else 0x36000000
    cb_op = 0x35000000 if want_nz else 0x34000000
    if (insn & 0xFFF80000) == tb_op:
        rt = insn & 0x1F
        if rt == 31:
            return None
        disp = _sign_extend((insn >> 5) & 0x3FFF, 14) * 4
        return rt, pc + disp
    if (insn & 0xFF000000) == cb_op:
        rt = insn & 0x1F
        if rt == 31:
            return None
        disp = _sign_extend((insn >> 5) & 0x7FFFF, 19) * 4
        return rt, pc + disp
    return None


def _arm64_is_branch_insn(insn: int) -> bool:
    return (insn & 0x1C000000) == 0x14000000


def _arm64_find_direct_calls(body: bytes, func_va: int, target_va: int) -> list[int]:
    hits: list[int] = []
    for pos in range(0, len(body) - 3, 4):
        insn = struct.unpack_from("<I", body, pos)[0]
        if (insn & 0xFC000000) == 0x94000000:
            disp = _sign_extend(insn & 0x03FFFFFF, 26) * 4
            if func_va + pos + disp == target_va:
                hits.append(pos)
    return hits


def _resolve_validator_gate(
    data: bytes | mmap.mmap,
    image: _BinaryImage,
    pclntab: _GoPclntab,
    exec_ranges: RangeList,
    desc_base: str,
) -> tuple[str, int, ResolvedPatch]:
    """Locate the HasValidAuth gate inside authclient.(*PersonalAuthValidator).Validate."""
    funcs = pclntab.find_functions(
        data,
        image,
        (
            b"(*PersonalAuthValidator).Validate",
            b".ValidateAndOnboardAccount",
        ),
    )
    validators = [
        fn
        for fn in funcs
        if re.search(r"(?:^|[/.])\(\*PersonalAuthValidator\)\.Validate$", fn.name)
    ]
    if not validators:
        raise SignatureNotFound("PersonalAuthValidator.Validate symbol not found")
    if len(validators) > 1:
        raise SignatureAmbiguous("multiple PersonalAuthValidator.Validate symbols found")
    fn = validators[0]
    field_offset = _decode_has_valid_auth_offset(data, image, pclntab)
    body = bytes(data[fn.file_offset:fn.file_offset + fn.size])

    x64_bounds: list[int] = []
    x64_bound_set: set[int] = set()
    if image.arch == "x64":
        x64_bounds, x64_bound_set = _x64_decode_boundaries(body)

    # Narrow scan window to after ValidateAndOnboardAccount if called directly.
    pkg_prefix = fn.name.rsplit(".", 2)[0]
    onboard_funcs = [
        cand
        for cand in funcs
        if cand.name == f"{pkg_prefix}.ValidateAndOnboardAccount"
        or re.search(r"(?:^|[/.])authclient\.ValidateAndOnboardAccount$", cand.name)
    ]
    scan_start = 0
    if len(onboard_funcs) == 1:
        onboard = onboard_funcs[0]
        calls = (
            _x64_find_direct_calls(body, fn.va, onboard.va, x64_bounds)
            if image.arch == "x64"
            else _arm64_find_direct_calls(body, fn.va, onboard.va)
            if image.arch == "arm64"
            else []
        )
        if len(calls) == 1:
            scan_start = calls[0] + (5 if image.arch == "x64" else 4)

    unpatched: list[tuple[int, bytes]] = []
    patched: list[tuple[int, bytes]] = []

    if image.arch == "x64":
        end = len(body)
        skip_until = scan_start
        for p in x64_bounds:
            if p < skip_until:
                continue
            # Unpatched: cmp byte ptr [reg + OFF], 0 ; [multi-byte nops] ; je target.
            dec = _x64_decode_mem_byte_imm(body, p, 0x80, 7, field_offset, 0)
            if dec is not None:
                reg, cmp_len, mod, sib, disp_bytes = dec
                jcc_pos = _x64_skip_nops(
                    body, p + cmp_len, allow_single_90=False, stop_at_near_patch=True
                )
                if jcc_pos in x64_bound_set:
                    jcc = _x64_decode_jcc(body, jcc_pos, 0x74, 0x84)
                    if jcc is not None:
                        je_len, target_rel = jcc
                        je_end = jcc_pos + je_len
                        if (
                            je_end + 4 <= target_rel < end
                            and target_rel in x64_bound_set
                            and _x64_has_struct_store(
                                body, x64_bounds, je_end, target_rel, reg, field_offset
                            )
                        ):
                            mid = body[p + cmp_len:jcc_pos]
                            tail = _X64_NEAR_JE_PATCH if je_len == 6 else b"\x90\x90"
                            fix = _x64_encode_mov_byte_1(reg, mod, sib, disp_bytes) + mid + tail
                            unpatched.append((p, fix))
                            skip_until = je_end
                            continue

            # Patched: mov byte ptr [reg + OFF], 1 ; [multi-byte nops] ; (nop*2 | data16-nop*3).
            dec = _x64_decode_mem_byte_imm(body, p, 0xC6, 0, field_offset, 1)
            if dec is not None:
                reg, mov_len, mod, sib, disp_bytes = dec
                nop_pos = _x64_skip_nops(
                    body, p + mov_len, allow_single_90=False, stop_at_near_patch=True
                )
                if nop_pos in x64_bound_set:
                    if body[nop_pos:nop_pos + 6] == _X64_NEAR_JE_PATCH:
                        tail = _X64_NEAR_JE_PATCH
                    elif body[nop_pos:nop_pos + 2] == b"\x90\x90":
                        tail = b"\x90\x90"
                    else:
                        continue
                    nop_end = nop_pos + len(tail)
                    if not _x64_has_struct_store(
                        body, x64_bounds, nop_end, end, reg, field_offset, max_insns=16
                    ):
                        continue
                    mid = body[p + mov_len:nop_pos]
                    fix = _x64_encode_mov_byte_1(reg, mod, sib, disp_bytes) + mid + tail
                    patched.append((p, fix))
                    skip_until = nop_end
    elif image.arch == "arm64":
        p = scan_start - (scan_start % 4)
        end = len(body) - (len(body) % 4)
        while p + 8 <= end:
            i0, i1 = struct.unpack_from("<II", body, p)
            # Unpatched: ldrb wT, [xB, #OFF] ; tbz/cbz wT, target (xB != wT, followed by struct store).
            ldrb = _arm64_decode_ldrb_uimm(i0, field_offset)
            if ldrb is not None:
                x_base, w_val = ldrb
                if x_base != w_val:
                    br = _arm64_decode_tbz_or_cbz(i1, p + 4, want_nz=False)
                    if (
                        br is not None
                        and br[0] == w_val
                        and p + 8 < br[1] < end
                        and _arm64_has_struct_store(body, p + 8, br[1], x_base, field_offset)
                    ):
                        fix = struct.pack(
                            "<II",
                            0x52800020 | w_val,
                            0x39000000 | (field_offset << 10) | (x_base << 5) | w_val,
                        )
                        unpatched.append((p, fix))
                        p += 8
                        continue

            # Patched: mov wT, #1 ; strb wT, [xB, #OFF] (xB != wT, followed by struct store).
            mov_t = _arm64_decode_mov_w_1(i0)
            strb = _arm64_decode_strb_uimm(i1, field_offset)
            if (
                mov_t is not None
                and strb is not None
                and strb[1] == mov_t
                and strb[0] != mov_t
                and _arm64_has_struct_store(body, p + 8, end, strb[0], field_offset)
            ):
                patched.append((p, body[p:p + 8]))
                p += 8
                continue
            p += 4
    else:
        raise SignatureNotFound("unsupported architecture for PersonalAuthValidator gate")

    if unpatched and patched:
        raise SignatureAmbiguous("both patched and unpatched validator gates are present")
    if len(unpatched) > 1 or len(patched) > 1:
        raise SignatureAmbiguous("validator gate match is not unique — refusing to guess")
    if not unpatched and not patched:
        raise SignatureNotFound("validator gate not found inside PersonalAuthValidator.Validate")

    state = "patched" if patched else "unpatched"
    rel_off, fix = patched[0] if patched else unpatched[0]
    file_offset = fn.file_offset + rel_off
    if not image.in_exec_ranges(file_offset, len(fix), exec_ranges):
        raise SignatureNotFound("resolved validator gate lies outside executable ranges")
    desc = f"{desc_base} ({image.arch})" if image.arch == "arm64" else desc_base
    return state, file_offset, ResolvedPatch(fix=fix, desc=desc, arch=image.arch)


def _resolve_cli_gate(
    data: bytes | mmap.mmap,
    image: _BinaryImage,
    pclntab: _GoPclntab,
    exec_ranges: RangeList,
    desc_base: str,
) -> tuple[str, int, ResolvedPatch]:
    """Locate the CLI eligibility gate guarding IneligibilityFromResult in handleAuthResult*."""
    funcs = pclntab.find_functions(
        data,
        image,
        (
            b".IneligibilityFromResult",
            b".handleAuthResult",
        ),
    )
    inelig_funcs = [
        fn for fn in funcs if re.search(r"(?:^|[/.])IneligibilityFromResult$", fn.name)
    ]
    if not inelig_funcs:
        raise SignatureNotFound("IneligibilityFromResult symbol not found")
    if len(inelig_funcs) > 1:
        raise SignatureAmbiguous("multiple IneligibilityFromResult symbols found")
    inelig = inelig_funcs[0]

    handlers = [
        fn
        for fn in funcs
        if re.search(r"(?:^|[/.])handleAuthResult(?:\.func\d+)*$", fn.name)
    ]
    if not handlers:
        raise SignatureNotFound("handleAuthResult symbol not found")

    field_offset = _decode_has_valid_auth_offset(data, image, pclntab)
    unpatched: list[tuple[int, bytes]] = []
    patched: list[tuple[int, bytes]] = []

    for fn in handlers:
        body = bytes(data[fn.file_offset:fn.file_offset + fn.size])
        if image.arch == "x64":
            boundaries, boundary_set = _x64_decode_boundaries(body)
            calls = _x64_find_direct_calls(body, fn.va, inelig.va, boundaries)
            for call_pos in calls:
                win_start = max(0, call_pos - 48)
                for p in boundaries:
                    if p < win_start:
                        continue
                    if p >= call_pos:
                        break
                    reg = _x64_decode_test_self(body, p)
                    if reg is None:
                        continue
                    je_pos = p + 3
                    if je_pos not in boundary_set:
                        continue
                    je = _x64_decode_jcc(body, je_pos, 0x74, 0x84)
                    if je is None:
                        continue
                    je_len, target1 = je
                    if not (call_pos < target1 < len(body)) or target1 not in boundary_set:
                        continue
                    cur = _x64_skip_nops(body, je_pos + je_len)
                    if cur not in boundary_set:
                        continue

                    # Unpatched: cmp byte ptr [reg + OFF], 0 ; [nops] ; jne target1.
                    canonical_len = _x64_canonical_cmp_len(reg, field_offset)
                    cmp_dec = _x64_decode_mem_byte_imm(body, cur, 0x80, 7, field_offset, 0)
                    if cmp_dec is not None and cmp_dec[0] == reg and cmp_dec[1] == canonical_len:
                        jne_pos = _x64_skip_nops(body, cur + canonical_len)
                        if jne_pos in boundary_set:
                            jne = _x64_decode_jcc(body, jne_pos, 0x75, 0x85)
                            if jne is not None:
                                jne_len, target2 = jne
                                after_jne = jne_pos + jne_len
                                gap = call_pos - after_jne
                                if (
                                    target2 == target1
                                    and 0 <= gap <= 24
                                    and not any(
                                        _x64_is_control_flow(body, gp)
                                        for gp in boundaries
                                        if after_jne <= gp < call_pos
                                    )
                                ):
                                    fix = _x64_encode_test_self(reg) + (b"\x90" * (canonical_len - 3))
                                    unpatched.append((fn.file_offset + cur, fix))
                                    continue

                    # Patched: test reg, reg ; nop*(canonical_len-3) ; [nops] ; jne target1.
                    test_bytes = _x64_encode_test_self(reg)
                    pad_len = canonical_len - 3
                    if (
                        body[cur:cur + 3] == test_bytes
                        and body[cur + 3:cur + 3 + pad_len] == b"\x90" * pad_len
                    ):
                        jne_pos = _x64_skip_nops(body, cur + canonical_len)
                        if jne_pos in boundary_set:
                            jne = _x64_decode_jcc(body, jne_pos, 0x75, 0x85)
                            if jne is not None:
                                jne_len, target2 = jne
                                after_jne = jne_pos + jne_len
                                gap = call_pos - after_jne
                                if (
                                    target2 == target1
                                    and 0 <= gap <= 24
                                    and not any(
                                        _x64_is_control_flow(body, gp)
                                        for gp in boundaries
                                        if after_jne <= gp < call_pos
                                    )
                                ):
                                    fix = test_bytes + (b"\x90" * pad_len)
                                    patched.append((fn.file_offset + cur, fix))
        elif image.arch == "arm64":
            calls = _arm64_find_direct_calls(body, fn.va, inelig.va)
            end = len(body) - (len(body) % 4)
            for call_pos in calls:
                win_start = max(0, call_pos - 40)
                win_start -= win_start % 4
                for p in range(win_start, call_pos, 4):
                    i0 = struct.unpack_from("<I", body, p)[0]
                    if (i0 & 0xFF000000) != 0xB4000000:
                        continue
                    x_base = i0 & 0x1F
                    target1 = p + _sign_extend((i0 >> 5) & 0x7FFFF, 19) * 4
                    if x_base == 31 or not (call_pos < target1 < end):
                        continue
                    after_nil = p + 4

                    # Allow 0..2 non-branch instructions between cbz and ldrb/mov.
                    for skip in range(3):
                        patch_pos = after_nil + skip * 4
                        if patch_pos + 8 > call_pos:
                            break
                        if skip > 0 and _arm64_is_branch_insn(
                            struct.unpack_from("<I", body, patch_pos - 4)[0]
                        ):
                            break
                        insn = struct.unpack_from("<I", body, patch_pos)[0]
                        ldrb = _arm64_decode_ldrb_uimm(insn, field_offset)
                        mov_t = _arm64_decode_mov_w_1(insn)
                        if ldrb is not None and ldrb[0] == x_base and ldrb[1] != x_base:
                            is_patched = False
                            w_val = ldrb[1]
                        elif mov_t is not None and mov_t != x_base:
                            is_patched = True
                            w_val = mov_t
                        else:
                            continue

                        br_insn = struct.unpack_from("<I", body, patch_pos + 4)[0]
                        br = _arm64_decode_tbz_or_cbz(br_insn, patch_pos + 4, want_nz=True)
                        if br is None or br[0] != w_val or br[1] != target1:
                            continue
                        after_br = patch_pos + 8
                        gap_insns = (call_pos - after_br) // 4
                        if not 0 <= gap_insns <= 4:
                            continue
                        if any(
                            _arm64_is_branch_insn(struct.unpack_from("<I", body, off)[0])
                            for off in range(after_br, call_pos, 4)
                        ):
                            continue
                        fix = struct.pack("<I", 0x52800020 | w_val)
                        entry = (fn.file_offset + patch_pos, fix)
                        if is_patched:
                            patched.append(entry)
                        else:
                            unpatched.append(entry)
        else:
            raise SignatureNotFound("unsupported architecture for CLI eligibility gate")

    # Deduplicate identical sites in case an overlapping scan window matched twice.
    unpatched = list(dict.fromkeys(unpatched))
    patched = list(dict.fromkeys(patched))
    if unpatched and patched:
        raise SignatureAmbiguous("both patched and unpatched CLI gates are present")
    if len(unpatched) > 1 or len(patched) > 1:
        raise SignatureAmbiguous("CLI gate match is not unique — refusing to guess")
    if not unpatched and not patched:
        raise SignatureNotFound("CLI eligibility gate not found in handleAuthResult")

    state = "patched" if patched else "unpatched"
    file_offset, fix = patched[0] if patched else unpatched[0]
    if not image.in_exec_ranges(file_offset, len(fix), exec_ranges):
        raise SignatureNotFound("resolved CLI gate lies outside executable ranges")
    return state, file_offset, ResolvedPatch(fix=fix, desc=f"{desc_base} ({image.arch})", arch=image.arch)


class GoSymbolGate:
    """Resolve an eligibility gate dynamically via Go pclntab symbols and instruction decoding."""

    def __init__(self, kind: str, desc: str = "") -> None:
        if kind not in ("cli", "validator"):
            raise ValueError(f"unsupported Go symbol gate kind: {kind}")
        self.kind = kind
        self.desc = desc

    def resolve(
        self,
        data: bytes | mmap.mmap,
        ranges: RangeList | None = None,
        arch: str | None = None,
    ) -> tuple[str, int, ResolvedPatch]:
        try:
            image = _parse_binary_image(data)
        except ValueError as exc:
            raise SignatureNotFound(str(exc)) from exc
        if image.arch not in ("x64", "arm64"):
            raise SignatureNotFound("unsupported or multi-architecture executable")
        if arch is not None and image.arch != arch:
            raise SignatureNotFound(f"architecture mismatch: expected {arch}, got {image.arch}")
        exec_ranges = ranges if ranges is not None else image.exec_ranges
        if not exec_ranges:
            raise SignatureNotFound("no executable ranges found")
        pclntab = _parse_go_pclntab(data, image, exec_ranges)
        if self.kind == "cli":
            return _resolve_cli_gate(data, image, pclntab, exec_ranges, self.desc)
        return _resolve_validator_gate(data, image, pclntab, exec_ranges, self.desc)


AnyGate = Gate | MultiGate | GoSymbolGate
MatchedGate = Gate | ResolvedPatch


_WRAPPER_MAX_BYTES = 16384
_SHELL_ENV_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_]*=[A-Za-z0-9_./:-]*")
_LINUX_SHEBANGS = (
    ["/bin/sh"],
    ["/bin/bash"],
    ["/usr/bin/sh"],
    ["/usr/bin/bash"],
    ["/usr/bin/env", "sh"],
    ["/usr/bin/env", "bash"],
)


def _is_homebrew_command_wrapper(resolved_path: str) -> bool:
    return os.path.basename(os.path.dirname(resolved_path)) == ".homebrew-command-wrappers"


def _is_elf_file(path: str) -> bool:
    try:
        if not os.path.isfile(path):
            return False
        with open(path, "rb") as file_obj:
            return file_obj.read(4) == b"\x7fELF"
    except OSError:
        return False


def _is_shell_wrapper(resolved_path: str) -> bool:
    try:
        if not os.path.isfile(resolved_path):
            return False
        with open(resolved_path, "rb") as file_obj:
            return file_obj.read(2) == b"#!"
    except OSError:
        return False


def _wrapper_status(path: str) -> str | None:
    real = os.path.realpath(path)
    if sys.platform == "darwin" and _is_homebrew_command_wrapper(real):
        return HOMEBREW_WRAPPER_STATUS
    if sys.platform.startswith("linux") and _is_shell_wrapper(real):
        return SHELL_WRAPPER_STATUS
    return None


def _read_wrapper_lines(wrapper: str) -> list[str] | None:
    with open(wrapper, encoding="utf-8") as file_obj:
        source = file_obj.read(_WRAPPER_MAX_BYTES + 1)
    if len(source) > _WRAPPER_MAX_BYTES:
        return None
    return source.splitlines()


def _extract_exec_target(command: list[str]) -> str | None:
    tokens = list(command)
    while tokens and _SHELL_ENV_RE.fullmatch(tokens[0]):
        tokens.pop(0)
    if len(tokens) != 3 or tokens[0] != "exec" or tokens[2] != "$@":
        return None
    target = tokens[1]
    if not target or not os.path.isabs(target) or any(ch in target for ch in "$`\\\r\n"):
        return None
    return target


def _linux_cli_binary_path(path: str) -> str:
    """Read a static Linux shell launcher's literal ELF exec target without executing it."""
    wrapper = os.path.realpath(path)
    if not _is_shell_wrapper(wrapper):
        return path
    try:
        lines = _read_wrapper_lines(wrapper)
        if not lines or len(lines) < 2 or not lines[0].startswith("#!"):
            return path
        if lines[0][2:].strip().split() not in _LINUX_SHEBANGS:
            return path
        target: str | None = None
        for line in lines[1:]:
            stripped = line.strip()
            if not stripped or stripped.startswith("#"):
                continue
            if target is not None:
                return path
            command = shlex.split(stripped)
            if (
                command[0] == "export"
                and len(command) >= 2
                and all(_SHELL_ENV_RE.fullmatch(tok) for tok in command[1:])
            ):
                continue
            if len(command) == 1 and _SHELL_ENV_RE.fullmatch(command[0]):
                continue
            target = _extract_exec_target(command)
            if target is None:
                return path
        if target is None:
            return path
        resolved_target = os.path.realpath(target)
        if resolved_target != wrapper and _is_elf_file(resolved_target):
            return resolved_target
    except (OSError, UnicodeError, ValueError):
        pass
    return path


def _cli_binary_path(path: str) -> str:
    """Read a recognized static shell wrapper's literal exec target without executing it."""
    if sys.platform.startswith("linux"):
        return _linux_cli_binary_path(path)
    if sys.platform != "darwin":
        return path
    wrapper = os.path.realpath(path)
    if not _is_homebrew_command_wrapper(wrapper):
        return path
    try:
        lines = _read_wrapper_lines(wrapper)
        if not lines or len(lines) != 2 or lines[0] not in ("#!/bin/bash", "#!/bin/sh"):
            return path
        target = _extract_exec_target(shlex.split(lines[1]))
        if target is None:
            return path
        resolved_target = os.path.realpath(target)
        # The CLI cask installs its binary beside .homebrew-command-wrappers.
        expected_dir = os.path.dirname(os.path.dirname(wrapper))
        if os.path.dirname(resolved_target) == expected_dir and os.path.isfile(resolved_target):
            return resolved_target
    except (OSError, UnicodeError, ValueError):
        pass
    return path


def gate_status(path: str, gate: AnyGate) -> StatusResult:
    try:
        wrapper_status = _wrapper_status(path)
        if wrapper_status:
            return (wrapper_status, None)
        ranges, arch = executable_info(path)
        with mapped(path) as data:
            return (gate.resolve(data, ranges, arch)[0], None)
    except (LookupError, OSError, ValueError):
        return ("unknown", None)


def gate_patch(path: str, gate: AnyGate, app: str, fname: str = "") -> bool:
    del fname  # Kept in signature for caller/test compatibility.
    if sys.platform == "darwin":
        path = os.path.realpath(path)
    wrapper_status = _wrapper_status(path)
    if wrapper_status == HOMEBREW_WRAPPER_STATUS:
        warn(f"{path} is a Homebrew command wrapper. Binary patching stopped.")
        return False
    if wrapper_status == SHELL_WRAPPER_STATUS:
        warn(f"{path} is a shell wrapper script. Binary patching stopped.")
        info("specify the actual binary with --path-cli (or the matching --path-* option)")
        return False
    if is_locked(path, app):
        return False
    try:
        ranges, arch = executable_info(path)
        with mapped(path) as data:
            kind, offset, matched_gate = gate.resolve(data, ranges, arch)
    except (LookupError, OSError, ValueError) as exc:
        warn(str(exc))
        return False
    if kind == "patched":
        ok(f"{app} already patched")
        return True
    bak = make_backup(path, binary=True)
    try:
        # A CLI and extension can share agy. Preserve the pristine disk backup;
        # use a separate snapshot to rescan and roll back this operation only.
        with tempfile.TemporaryDirectory(prefix="agy-patch-") as temp:
            before = os.path.join(temp, "before")
            shutil.copy2(path, before)
            if not _files_equal(path, before):
                raise OSError("patch snapshot verification failed")
            if not _files_equal(before, bak) and not _binary_backup_matches(before, bak):
                raise OSError("target changed after backup")
            return _gate_write(path, gate, offset, matched_gate, before, app)
    except Exception as exc:
        warn(f"{app} patch failed: {exc}")
        return False


def _gate_write(
    path: str,
    gate: AnyGate,
    offset: int,
    matched_gate: MatchedGate,
    before: str,
    app: str,
) -> bool:
    write_started = False
    try:
        if not _files_equal(path, before):
            raise OSError("target changed after backup")
        staging = (
            _mac_staged_binary(path)
            if sys.platform == "darwin"
            else contextlib.nullcontext(path)
        )
        with staging as writable:
            if writable != path:
                shutil.copy2(path, writable)
                if not _files_equal(writable, before):
                    raise OSError("target changed while staging patch")
            ranges, arch = executable_info(writable)
            with open(writable, "r+b") as file_obj:
                with _scan_data(file_obj) as data:
                    current_kind, current_off, current_gate = gate.resolve(data, ranges, arch)
                if (
                    current_kind != "unpatched"
                    or current_off != offset
                    or current_gate != matched_gate
                ):
                    raise OSError("target changed before patch write")
                file_obj.seek(offset)
                if writable == path:
                    write_started = True
                file_obj.write(matched_gate.fix)
                _fsync_file(file_obj)
            if writable != path:
                with mapped(writable) as data:
                    if gate.resolve(data, ranges, arch) != ("patched", offset, matched_gate):
                        raise OSError("staged signature verification failed")
                ranges, arch = executable_info(path)
                with mapped(path) as data:
                    current = gate.resolve(data, ranges, arch)
                if current != ("unpatched", offset, matched_gate) or not _files_equal(path, before):
                    raise OSError("target changed before patch replacement")
                os.replace(writable, path)
                write_started = True
        ranges, arch = executable_info(path)
        with mapped(path) as data:
            final_kind, final_off, final_gate = gate.resolve(data, ranges, arch)
        if final_kind != "patched" or final_off != offset or final_gate != matched_gate:
            raise OSError("post-write signature verification failed")
    except Exception as exc:
        try:
            if write_started:
                _copy_binary(before, path)
            rolled_back = _files_equal(path, before)
        except Exception:
            rolled_back = False
        warn(f"{app} patch failed: {exc}")
        if isinstance(exc, OSError):
            _mac_write_permission_hint(path, exc)
        warn(
            "state before this patch restored"
            if rolled_back
            else f"automatic rollback failed — restore {os.path.basename(path) + BAK} manually"
        )
        return False
    _patch_success(app, matched_gate.desc, offset)
    return True


# =============================================================================
# Target Gate Definitions & Default Discovery
# =============================================================================

# CLI eligibility screen: located via Go pclntab in handleAuthResult* guarding
# IneligibilityFromResult, using AuthResult.GetHasValidAuth for field offset discovery.
CLI_GATE = GoSymbolGate("cli", desc="eligibility screen off")


def cli_default_paths() -> list[str]:
    candidates: list[str] = []
    from_path = shutil.which("agy")
    if from_path:
        base, ext = os.path.splitext(from_path)
        from_path = base + ext.lower()
        candidates.append(from_path)
    if os.name == "nt":
        for root in _roots():
            candidates.extend(glob.glob(os.path.join(root, "agy", "bin", "agy.exe")))
            candidates.extend(glob.glob(os.path.join(root, "agy", "*", "bin", "agy.exe")))
            candidates.extend(glob.glob(os.path.join(root, "agy*", "agy.exe")))
    else:
        home = os.path.expanduser("~")
        dirs = [
            os.path.join(home, ".local", "bin"),
            os.path.join(home, "bin"),
            "/usr/local/bin",
            "/usr/bin",
            "/opt/homebrew/bin",
        ]
        if sys.platform.startswith("linux"):
            dirs.append("/usr/lib/antigravity-cli")
        candidates.extend(os.path.join(directory, "agy") for directory in dirs)
    paths = _dedup_newest(candidates)
    if from_path and os.path.exists(from_path):
        # Match the shell's PATH selection even when another installation is newer.
        key = os.path.normcase(os.path.realpath(from_path))
        paths = [from_path] + [
            path for path in paths if os.path.normcase(os.path.realpath(path)) != key
        ]
    return paths


# Manager & Extension auth validator: located via Go pclntab in
# authclient.(*PersonalAuthValidator).Validate across x64 and arm64 builds.
MANAGER_GATE = GoSymbolGate("validator", desc="hasValidAuth=true")
EXTENSION_GATE = GoSymbolGate("validator", desc="hub hasValidAuth=true")


def extension_default_paths() -> list[str]:
    return _dedup_newest([os.path.join(os.path.expanduser("~"), ".gemini", "bin", _bin("agy"))])


def manager_default_bins() -> list[str]:
    if os.name == "nt":
        return find_marker(os.path.join("resources", "bin", "language_server.exe"))
    rel = (
        os.path.join("Contents", "Resources", "bin", "language_server")
        if sys.platform == "darwin"
        else os.path.join("resources", "bin", "language_server")
    )
    return _posix_find(rel, "antigravity")


# IDE: replace this.<minified chain>.isGoogleInternal with true after resetIsTierGCPTos().
IDE_RE = re.compile(
    rb"(resetIsTierGCPTos\(\)\s*,\s*)this(?:\.[A-Za-z_$0-9]+)+\??\.isGoogleInternal"
)
IDE_DONE = b"resetIsTierGCPTos(),true"
IDE_DONE_RE = re.compile(rb"resetIsTierGCPTos\(\)\s*,\s*true\b")


def ide_default_mains() -> list[str]:
    if os.name == "nt":
        return find_marker(os.path.join("resources", "app", "out", "main.js"))
    rel = (
        os.path.join("Contents", "Resources", "app", "out", "main.js")
        if sys.platform == "darwin"
        else os.path.join("resources", "app", "out", "main.js")
    )
    return _posix_find(rel, "antigravity-ide", "antigravity")


def _ide_gate_state(data: bytes | mmap.mmap) -> str:
    ranges = ((0, len(data)),)
    original = _unique_match(IDE_RE, data, ranges, "unpatched IDE gate")
    patched = _unique_match(IDE_DONE_RE, data, ranges, "patched IDE gate")
    if original and patched:
        raise SignatureAmbiguous("both patched and unpatched IDE gates are present")
    if original:
        return "unpatched"
    if patched:
        return "patched"
    raise SignatureNotFound("IDE auth-gate pattern not found (unsupported version?)")


def ide_status(path: str) -> StatusResult:
    try:
        with mapped(path) as data:
            return (_ide_gate_state(data), None)
    except (LookupError, OSError, ValueError):
        return ("unknown", None)


def _ide_cache_dirs() -> list[str]:
    """Return JavaScript cache directories invalidated by the patch."""
    home = os.path.expanduser("~")
    if os.name == "nt":
        bases = [
            os.path.expandvars(path)
            for path in (
                r"%USERPROFILE%\scoop\persist\antigravity-ide\data\user-data",
                r"%APPDATA%\Antigravity IDE",
            )
        ]
    elif sys.platform == "darwin":
        bases = [os.path.join(home, "Library", "Application Support", "Antigravity IDE")]
    else:
        cfg = os.environ.get("XDG_CONFIG_HOME") or os.path.join(home, ".config")
        bases = [os.path.join(cfg, "Antigravity IDE")]
    dirs: list[str] = []
    for base in bases:
        dirs.extend((
            os.path.join(base, "CachedData"),
            os.path.join(base, "Code Cache", "js"),
        ))
    return dirs


def ide_patch(path: str) -> bool:
    if is_locked(path, "Antigravity IDE"):
        return False
    with open(path, "rb") as file_obj:
        data = file_obj.read()
    try:
        kind = _ide_gate_state(data)
    except LookupError as exc:
        warn(str(exc))
        return False
    if kind == "patched":
        ok("IDE already patched")
        return True
    match = IDE_RE.search(data)
    assert match is not None
    offset = match.end(1)
    bak = make_backup(path)
    try:
        with open(path, "rb") as file_obj:
            current = file_obj.read()
        if current != data or _ide_gate_state(current) != "unpatched":
            raise OSError("target changed before patch write")
        patched, count = IDE_RE.subn(rb"\1true", current, count=1)
        if count != 1:
            raise OSError(f"expected one IDE gate replacement, got {count}")
        with open(path, "wb") as file_obj:
            file_obj.write(patched)
            _fsync_file(file_obj)
        with mapped(path) as verified:
            if _ide_gate_state(verified) != "patched":
                raise OSError("post-write IDE signature verification failed")
    except Exception as exc:
        try:
            shutil.copy2(bak, path)
            rolled_back = _files_equal(path, bak)
        except Exception:
            rolled_back = False
        warn(f"IDE patch failed: {exc}")
        warn(
            "original restored from backup"
            if rolled_back
            else f"automatic rollback failed — restore {os.path.basename(bak)} manually"
        )
        return False
    for cache_dir in _ide_cache_dirs():
        rmtree_quiet(cache_dir)
    _patch_success("IDE", "isGoogleInternal=true", offset)
    return True

# =============================================================================
# Windows Accounts & Credential Storage
# =============================================================================

# Live logins remain opaque: CLI + Manager + Extension use Credential Manager; IDE uses state.vscdb.
ACCT_PREFIX = "agy-manager:account:"
CRED_TARGET = "gemini:antigravity"
CRED_USER = "antigravity"
IDE_KEYS = (
    "antigravityUnifiedStateSync.oauthToken",
    "antigravityUnifiedStateSync.userStatus",
    "antigravityUnifiedStateSync.profileUrl",
    "antigravityUnifiedStateSync.modelCredits",
)
_IDE_OAUTH_KEY = IDE_KEYS[0]
_CRED_TYPE_GENERIC = 1
_CRED_PERSIST_LOCAL_MACHINE = 2
# Windows Credential Manager blobs are limited to about 2560 bytes.
_CRED_CHUNK_SIZE = 2000


@functools.lru_cache(maxsize=1)
def _advapi() -> tuple[Any, Any, Any, Any, Any]:
    """Bind the Windows Credential Manager API from advapi32."""
    import ctypes
    from ctypes import wintypes

    class CREDENTIAL(ctypes.Structure):
        _fields_ = [
            ("Flags", wintypes.DWORD),
            ("Type", wintypes.DWORD),
            ("TargetName", wintypes.LPWSTR),
            ("Comment", wintypes.LPWSTR),
            ("LastWritten", wintypes.FILETIME),
            ("CredentialBlobSize", wintypes.DWORD),
            ("CredentialBlob", ctypes.POINTER(ctypes.c_char)),
            ("Persist", wintypes.DWORD),
            ("AttributeCount", wintypes.DWORD),
            ("Attributes", ctypes.c_void_p),
            ("TargetAlias", wintypes.LPWSTR),
            ("UserName", wintypes.LPWSTR),
        ]

    advapi = ctypes.WinDLL("advapi32", use_last_error=True)
    pcred = ctypes.POINTER(CREDENTIAL)
    advapi.CredReadW.argtypes = [
        wintypes.LPCWSTR,
        wintypes.DWORD,
        wintypes.DWORD,
        ctypes.POINTER(pcred),
    ]
    advapi.CredWriteW.argtypes = [pcred, wintypes.DWORD]
    advapi.CredDeleteW.argtypes = [wintypes.LPCWSTR, wintypes.DWORD, wintypes.DWORD]
    advapi.CredEnumerateW.argtypes = [
        wintypes.LPCWSTR,
        wintypes.DWORD,
        ctypes.POINTER(wintypes.DWORD),
        ctypes.POINTER(ctypes.POINTER(pcred)),
    ]
    advapi.CredFree.argtypes = [ctypes.c_void_p]
    advapi.CredFree.restype = None
    for func in (advapi.CredReadW, advapi.CredWriteW, advapi.CredDeleteW, advapi.CredEnumerateW):
        func.restype = wintypes.BOOL
    return ctypes, wintypes, advapi, CREDENTIAL, pcred


def cred_read(target: str) -> bytes | None:
    ctypes, _, advapi, _, pcred = _advapi()
    ptr = pcred()
    if not advapi.CredReadW(target, _CRED_TYPE_GENERIC, 0, ctypes.byref(ptr)):
        return None
    try:
        return ctypes.string_at(ptr.contents.CredentialBlob, ptr.contents.CredentialBlobSize)
    finally:
        advapi.CredFree(ptr)


def cred_write(target: str, blob: bytes, user: str) -> None:
    ctypes, _, advapi, credential_cls, _ = _advapi()
    buf = ctypes.create_string_buffer(blob, len(blob))
    credential = credential_cls()
    credential.Type = _CRED_TYPE_GENERIC
    credential.TargetName = target
    credential.UserName = user
    credential.CredentialBlobSize = len(blob)
    credential.CredentialBlob = ctypes.cast(buf, ctypes.POINTER(ctypes.c_char))
    credential.Persist = _CRED_PERSIST_LOCAL_MACHINE
    if not advapi.CredWriteW(ctypes.byref(credential), 0):
        raise OSError(f"CredWrite failed (err {ctypes.get_last_error()})")


def cred_delete(target: str) -> bool:
    _, _, advapi, _, _ = _advapi()
    return bool(advapi.CredDeleteW(target, _CRED_TYPE_GENERIC, 0))


def cred_enum(prefix: str) -> list[str]:
    ctypes, wintypes, advapi, _, pcred = _advapi()
    count = wintypes.DWORD()
    array = ctypes.POINTER(pcred)()
    if not advapi.CredEnumerateW(prefix + "*", 0, ctypes.byref(count), ctypes.byref(array)):
        return []
    try:
        return [array[i].contents.TargetName for i in range(count.value)]
    finally:
        advapi.CredFree(array)


def _ide_state_db() -> str | None:
    """Return the newest IDE state database."""
    candidates: list[str] = []
    for base in (
        r"%USERPROFILE%\scoop\persist\antigravity-ide\data\user-data",
        r"%APPDATA%\Antigravity IDE",
    ):
        candidate = os.path.join(os.path.expandvars(base), "User", "globalStorage", "state.vscdb")
        if os.path.isfile(candidate):
            candidates.append(candidate)
    return max(candidates, key=os.path.getmtime) if candidates else None


def ide_read(db: str | None = None) -> dict[str, Any]:
    db_path = db or _ide_state_db()
    if not db_path:
        return {}
    with contextlib.closing(sqlite3.connect(f"file:{db_path}?mode=ro", uri=True)) as conn:
        placeholders = ",".join("?" for _ in IDE_KEYS)
        rows = conn.execute(
            f"select key,value from ItemTable where key in ({placeholders})",
            IDE_KEYS,
        )
        return dict(rows)


def ide_write(values: dict[str, Any], db: str | None = None) -> None:
    db_path = db or _ide_state_db()
    if not db_path:
        raise OSError("IDE state.vscdb not found")
    with contextlib.closing(sqlite3.connect(db_path, timeout=2)) as conn:
        cursor = conn.cursor()
        for key in IDE_KEYS:
            if key in values:
                cursor.execute(
                    "insert into ItemTable(key,value) values(?,?) "
                    "on conflict(key) do update set value=excluded.value",
                    (key, values[key]),
                )
            else:
                cursor.execute("delete from ItemTable where key=?", (key,))
        conn.commit()


# Preserve SQLite value types in JSON.
def _enc(value: Any) -> dict[str, Any]:
    if isinstance(value, (bytes, bytearray)):
        return {"b": base64.b64encode(value).decode()}
    return {"s": value}


def _dec(encoded: dict[str, Any]) -> Any:
    return base64.b64decode(encoded["b"]) if "b" in encoded else encoded["s"]


def _snapshot(target_type: str, ide_db: str | None = None) -> dict[str, Any]:
    saved_at = time.strftime("%Y-%m-%d %H:%M:%S")
    if target_type == "cli-manager":
        cred = cred_read(CRED_TARGET)
        return {
            "version": 1,
            "type": "cli-manager",
            "saved_at": saved_at,
            "cred": base64.b64encode(cred).decode() if cred else None,
        }
    if target_type == "ide":
        return {
            "version": 1,
            "type": "ide",
            "saved_at": saved_at,
            "ide": {key: _enc(value) for key, value in ide_read(ide_db).items()},
        }
    raise ValueError(f"unknown target type {target_type}")


def _apply(target_type: str, bundle: dict[str, Any]) -> None:
    if target_type == "cli-manager":
        if bundle.get("cred"):
            cred_write(CRED_TARGET, base64.b64decode(bundle["cred"]), CRED_USER)
    elif target_type == "ide":
        ide_values = {key: _dec(val) for key, val in (bundle.get("ide") or {}).items()}
        if ide_values:
            db = _ide_state_db()
            if db:
                ide_write(ide_values, db)
            else:
                info("IDE database not found — skipping IDE token restoration")


def _ide_refresh_token(oauth_token_val: str | bytes | None) -> str | None:
    if not oauth_token_val:
        return None
    try:
        decoded = base64.b64decode(oauth_token_val)
    except Exception:
        return None
    tokens: set[bytes] = set()
    for match in re.finditer(rb"(?<![a-zA-Z0-9_-])[a-zA-Z0-9_-]{32,}(?![a-zA-Z0-9_-])", decoded):
        encoded = match.group(0)
        try:
            raw = base64.urlsafe_b64decode(encoded + b"=" * (-len(encoded) % 4))
        except Exception:
            continue
        tokens.update(tok.group(0) for tok in re.finditer(rb"1//[a-zA-Z0-9_-]+", raw))
    if len(tokens) != 1:
        return None
    return next(iter(tokens)).decode("utf-8")


def _refresh_token(target_type: str, bundle: dict[str, Any]) -> str | None:
    """Extract the refresh token used to identify a saved profile."""
    if target_type == "cli-manager":
        encoded = bundle.get("cred")
        if not encoded:
            return None
        try:
            return json.loads(base64.b64decode(encoded)).get("token", {}).get("refresh_token")
        except Exception:
            return None
    if target_type == "ide":
        ide_data = bundle.get("ide") or {}
        token_val = ide_data.get(_IDE_OAUTH_KEY)
        if not token_val:
            return None
        try:
            return _ide_refresh_token(_dec(token_val))
        except Exception:
            return None
    return None


def _acct_prefix(target_type: str) -> str:
    return f"{ACCT_PREFIX}{target_type}:"


def profile_names(target_type: str) -> list[str]:
    prefix = _acct_prefix(target_type)
    return sorted({target[len(prefix):].rsplit("/", 1)[0] for target in cred_enum(prefix)})


def profile_load(target_type: str, name: str) -> dict[str, Any] | None:
    prefix = _acct_prefix(target_type)
    chunks: list[bytes] = []
    index = 0
    while True:
        raw = cred_read(f"{prefix}{name}/{index}")
        if raw is None:
            break
        chunks.append(raw)
        index += 1
    return json.loads(b"".join(chunks)) if chunks else None


def profile_bundles(target_type: str) -> dict[str, dict[str, Any] | None]:
    """Load every saved profile once for one account operation or UI render."""
    return {name: profile_load(target_type, name) for name in profile_names(target_type)}


def _profile_delete(target_type: str, name: str) -> int:
    prefix = _acct_prefix(target_type)
    index = 0
    deleted = 0
    while cred_delete(f"{prefix}{name}/{index}"):
        deleted += 1
        index += 1
    return deleted


def profile_save(target_type: str, name: str, bundle: dict[str, Any]) -> None:
    prefix = _acct_prefix(target_type)
    _profile_delete(target_type, name)
    data = json.dumps(bundle).encode("utf-8")
    parts = [
        data[offset:offset + _CRED_CHUNK_SIZE]
        for offset in range(0, len(data), _CRED_CHUNK_SIZE)
    ] or [b""]
    for index, part in enumerate(parts):
        cred_write(f"{prefix}{name}/{index}", part, name)


def current_account(
    target_type: str, profiles: dict[str, dict[str, Any] | None] | None = None
) -> str | None:
    """Match the live refresh token to a saved profile."""
    if target_type == "cli-manager":
        live = cred_read(CRED_TARGET)
        if not live:
            return None
        try:
            refresh_token = json.loads(live).get("token", {}).get("refresh_token")
        except Exception:
            return None
    elif target_type == "ide":
        db = _ide_state_db()
        if not db:
            return None
        live_oauth = ide_read(db).get(_IDE_OAUTH_KEY)
        if not live_oauth:
            return None
        refresh_token = _ide_refresh_token(live_oauth)
    else:
        return None

    if not refresh_token:
        return None
    loaded = profile_bundles(target_type) if profiles is None else profiles
    for name, bundle in loaded.items():
        if bundle and _refresh_token(target_type, bundle) == refresh_token:
            return name
    return None


def _accounts_busy(target_type: str) -> list[str]:
    """Return apps that may cache or lock the active login."""
    busy: list[str] = []
    if target_type == "cli-manager":
        for target, label in (("manager", "Manager"), ("cli", "CLI")):
            path = resolve(target, None)
            if path and is_locked(path):
                busy.append(label)
    elif target_type == "ide":
        db = _ide_state_db()
        if db:
            try:
                with contextlib.closing(sqlite3.connect(db, timeout=0.3)) as conn:
                    conn.execute("BEGIN IMMEDIATE")
                    conn.rollback()
            except sqlite3.OperationalError:
                busy.append("IDE")
    return busy


def _sync_current_profile(target_type: str, current: str | None, note: str) -> None:
    if not current:
        return
    try:
        profile_save(target_type, current, _snapshot(target_type))
        info(f"synced '{current}' {note}")
    except Exception as exc:
        warn(f"couldn't sync '{current}': {exc}")


def acct_list(target_type: str) -> int:
    profiles = profile_bundles(target_type)
    if not profiles:
        info(f"no saved accounts yet - use 'accounts {target_type} save <name>'")
        return 0
    current = current_account(target_type, profiles)
    for name, bundle in profiles.items():
        saved_at = (bundle or {}).get("saved_at", "?")
        marker = "* " if name == current else "  "
        ok(f"{marker}{name}   (saved {saved_at})")
    if current is None:
        info("the current live login is not saved as any profile")
    return 0


def acct_current(target_type: str) -> int:
    current = current_account(target_type)
    if current:
        ok(f"active account: {current}")
    else:
        info("current login is not saved as a profile")
    return 0


def acct_save(target_type: str, name: str) -> int:
    if "/" in name:
        warn("account name can't contain '/'")
        return 1
    if target_type == "cli-manager":
        snap = _snapshot(target_type)
        if not snap["cred"]:
            warn("no active login found to save - log in to Antigravity first")
            return 1
    elif target_type == "ide":
        db = _ide_state_db()
        if not db:
            warn("IDE database not found")
            return 1
        snap = _snapshot(target_type, db)
        if not any(snap["ide"].values()):
            warn("no active login found to save - log in to Antigravity IDE first")
            return 1
    else:
        raise ValueError(f"unknown target type {target_type}")
    profile_save(target_type, name, snap)
    ok(f"saved current login as '{name}'")
    return 0


def acct_use(target_type: str, name: str) -> int:
    profiles = profile_bundles(target_type)
    target = profiles.get(name)
    if target is None:
        warn(f"no saved account '{name}' (see 'accounts {target_type} list')")
        return 1
    busy = _accounts_busy(target_type)
    if busy:
        warn(f"close {', '.join(busy)} first - the token is cached in memory while running")
        return 1
    current = current_account(target_type, profiles)
    if current and current != name:
        _sync_current_profile(target_type, current, "before switching")
    try:
        _apply(target_type, target)
    except sqlite3.OperationalError:
        warn("IDE database is locked - close Antigravity IDE and retry")
        return 1
    ok(f"switched to '{name}' - (re)start Antigravity to use it")
    return 0


def acct_rm(target_type: str, name: str) -> int:
    if _profile_delete(target_type, name):
        ok(f"removed account '{name}'")
        return 0
    warn(f"no saved account '{name}'")
    return 1


def acct_rename(target_type: str, old_name: str, new_name: str) -> int:
    if "/" in new_name:
        warn("new name can't contain '/'")
        return 1
    profiles = profile_bundles(target_type)
    target = profiles.get(old_name)
    if target is None:
        warn(f"no saved account '{old_name}'")
        return 1
    if new_name in profiles:
        warn(f"account '{new_name}' already exists")
        return 1
    profile_save(target_type, new_name, target)
    _profile_delete(target_type, old_name)
    ok(f"renamed account '{old_name}' to '{new_name}'")
    return 0


def acct_logout(target_type: str) -> int:
    """Clear the live login locally without revoking its refresh token."""
    busy = _accounts_busy(target_type)
    if busy:
        warn(f"close {', '.join(busy)} first - the token is cached in memory while running")
        return 1
    _sync_current_profile(target_type, current_account(target_type), "first")

    if target_type == "cli-manager":
        cred_delete(CRED_TARGET)
        ok(
            "live CLI + Manager + Extension login cleared locally (NOT revoked) - "
            "launch Antigravity, sign into the next account, then `accounts cli-manager save <name>`"
        )
    elif target_type == "ide":
        try:
            db = _ide_state_db()
            if db:
                ide_write({}, db)
        except sqlite3.OperationalError:
            warn("IDE database is locked - close Antigravity IDE and retry")
            return 1
        ok(
            "live IDE login cleared locally (NOT revoked) - "
            "launch Antigravity IDE, sign into the next account, then `accounts ide save <name>`"
        )
    return 0


# =============================================================================
# Quota & Usage Client
# =============================================================================

# CLI 1.5.28 and Manager 2.39.0: CodeAssistClient.fetchRetrieveUserQuotaSummary
# marshals RetrieveUserQuotaSummaryRequest as JSON and POSTs to daily-cloudcode-pa.
# The backend gates the Gemini Models summary group on the aidev_client + cl User-Agent tokens.
# Public installed-app OAuth configuration also used by IDE getOAuth2Config;
# these identify Google's shipped client, not private account credentials.
_USAGE_URL = "https://daily-cloudcode-pa.googleapis.com/v1internal:retrieveUserQuotaSummary"
_USAGE_USER_AGENT = "antigravity (aidev_client; cl=999999999)"
_USAGE_OAUTH_URL = "https://oauth2.googleapis.com/token"
_USAGE_OAUTH_ID = "1071006060591-tmhssin2h21lcre235vtolojh4g403ep.apps.googleusercontent.com"
_USAGE_OAUTH_SECRET = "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"
_USAGE_TIMEOUT = 15
_USAGE_MAX_RESPONSE = 1024 * 1024


class UsageError(Exception):
    """Only fixed, credential-free messages may cross the usage boundary."""


class _UsageHTTPError(UsageError):
    def __init__(self, status: int) -> None:
        self.status = status
        super().__init__(f"usage service returned HTTP {status}")


class _UsageNoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(
        self, req: Any, fp: Any, code: int, msg: str, headers: Any, newurl: str
    ) -> None:
        # Do not forward OAuth credentials or bearer headers to a redirected host.
        del req, fp, code, msg, headers, newurl
        return None


def _usage_post(
    url: str, data: dict[str, Any] | bytes, token: str | None = None
) -> dict[str, Any]:
    headers = {"Content-Type": "application/json", "User-Agent": _USAGE_USER_AGENT}
    if isinstance(data, dict):
        payload = json.dumps(data).encode("utf-8")
    else:
        payload = data
        headers["Content-Type"] = "application/x-www-form-urlencoded"
    if token:
        headers["Authorization"] = "Bearer " + token
    try:
        request = urllib.request.Request(url, data=payload, headers=headers)
        opener = urllib.request.build_opener(_UsageNoRedirect())
        with opener.open(request, timeout=_USAGE_TIMEOUT) as response:
            raw = response.read(_USAGE_MAX_RESPONSE + 1)
        if len(raw) > _USAGE_MAX_RESPONSE:
            raise UsageError("usage response is too large")
        result = json.loads(raw)
        if not isinstance(result, dict):
            raise UsageError("unsupported usage response")
        return result
    except urllib.error.HTTPError as exc:
        status = exc.code
        exc.close()
        raise _UsageHTTPError(status) from None
    except (OSError, ValueError, urllib.error.URLError):
        # Exception text and response bodies can contain tokens; never expose them.
        raise UsageError("could not read usage service (network or response error)") from None


def _usage_timestamp(value: Any) -> float | None:
    if not isinstance(value, str):
        return None
    try:
        dt = datetime.datetime.fromisoformat(value.replace("Z", "+00:00"))
        return dt.timestamp() if dt.tzinfo is not None else None
    except (ValueError, OverflowError, OSError):
        return None


def _usage_token(value: Any) -> str | None:
    if isinstance(value, str) and value and all(32 < ord(ch) < 127 for ch in value):
        return value
    return None


def _usage_refresh(refresh_token: str | None) -> str:
    if not refresh_token:
        raise UsageError("no usable OAuth token; sign in and save this profile again")
    payload = urllib.parse.urlencode({
        "client_id": _USAGE_OAUTH_ID,
        "client_secret": _USAGE_OAUTH_SECRET,
        "grant_type": "refresh_token",
        "refresh_token": refresh_token,
    }).encode("ascii")
    try:
        result = _usage_post(_USAGE_OAUTH_URL, payload)
    except _UsageHTTPError as exc:
        if exc.status in (400, 401, 403):
            raise UsageError("OAuth refresh rejected; sign in and save this profile again") from None
        raise UsageError(f"OAuth service returned HTTP {exc.status}") from None
    access = _usage_token(result.get("access_token"))
    if not access:
        raise UsageError("OAuth service did not return a usable access token")
    return access


def _usage_auth(target_type: str, bundle: dict[str, Any]) -> tuple[str | None, str | None, float | None]:
    """Read saved credentials in memory; never install or rewrite the live login."""
    access: str | None = None
    refresh: str | None = None
    expiry: float | None = None
    try:
        if target_type == "cli-manager":
            credentials = json.loads(base64.b64decode(bundle.get("cred") or "", validate=True))
            token = credentials.get("token", {})
            access = _usage_token(token.get("access_token"))
            refresh = _usage_token(token.get("refresh_token"))
            expiry = _usage_timestamp(token.get("expiry"))
        elif target_type == "ide":
            refresh = _usage_token(_refresh_token(target_type, bundle))
        else:
            raise UsageError("unsupported account type")
    except (ValueError, TypeError, AttributeError):
        raise UsageError(
            "saved OAuth data is unreadable; sign in and save this profile again"
        ) from None
    return access, refresh, expiry


def _parse_usage(response: Any) -> list[dict[str, Any]]:
    """Parse QuotaSummary groups from aicode quota_status.proto or legacy quota_summary.proto."""
    if not isinstance(response, dict):
        raise UsageError("unsupported quota summary response")
    body = (
        response["quotaSummary"]
        if isinstance(response.get("quotaSummary"), dict)
        else response.get("response", response)
    )
    if not isinstance(body, dict) or not isinstance(body.get("groups"), list):
        raise UsageError("quota summary unavailable in this response")
    groups: list[dict[str, Any]] = []
    for index, group in enumerate(body["groups"], 1):
        if not isinstance(group, dict) or not isinstance(group.get("buckets", []), list):
            continue
        raw_label = group.get("displayName")
        label = raw_label if isinstance(raw_label, str) and raw_label.strip() else f"Quota group {index}"
        label = "".join(ch if ch.isprintable() else " " for ch in label)[:80]
        windows: dict[str, dict[str, Any] | None] = {"5h": None, "weekly": None}
        seen: set[str] = set()
        for bucket in group.get("buckets", []):
            if not isinstance(bucket, dict):
                continue
            window = bucket.get("refreshWindowLabel")
            if window is None:
                window = bucket.get("window")
            if not isinstance(window, str) or window not in windows:
                continue
            if window in seen:
                windows[window] = None  # Ambiguous: don't silently pick one bucket.
                continue
            seen.add(window)
            fraction = bucket.get("remainingFraction")
            if (
                isinstance(fraction, bool)
                or not isinstance(fraction, (int, float))
                or not 0 <= fraction <= 1
                or not math.isfinite(fraction)
            ):
                fraction = None
            windows[window] = {
                "fraction": fraction,
                "reset": _usage_timestamp(bucket.get("resetTime")),
                "disabled": bucket.get("disabled") is True,
            }
        groups.append({"name": label, "windows": windows})
    return groups


def _profile_usage(target_type: str, bundle: dict[str, Any]) -> list[dict[str, Any]]:
    access, refresh, expiry = _usage_auth(target_type, bundle)
    refreshed = False
    if not access or (expiry is not None and expiry <= time.time() + 30):
        access = _usage_refresh(refresh)
        refreshed = True
    try:
        response = _usage_post(_USAGE_URL, {}, access)
    except _UsageHTTPError as exc:
        if exc.status != 401 or refreshed or not refresh:
            raise
        response = _usage_post(_USAGE_URL, {}, _usage_refresh(refresh))
    return _parse_usage(response)


def _usage_fingerprint(bundle: dict[str, Any]) -> bytes:
    data = {key: value for key, value in bundle.items() if key != "saved_at"}
    return hashlib.sha256(json.dumps(data, sort_keys=True).encode("utf-8")).digest()


def _usage_live_bundle(target_type: str) -> dict[str, Any] | None:
    if target_type == "ide":
        db = _ide_state_db()
        if not db:
            return None
        bundle = _snapshot(target_type, db)
        oauth = bundle["ide"].get(_IDE_OAUTH_KEY)
        return bundle if oauth and _dec(oauth) else None
    bundle = _snapshot(target_type)
    return bundle if bundle.get("cred") else None


def _usage_profiles(
    target_type: str,
    profiles: dict[str, dict[str, Any] | None] | None = None,
) -> tuple[dict[str | None, dict[str, Any] | None], str | None]:
    """Read the live login once; None is a collision-free key for an unsaved login."""
    resolved: dict[str | None, dict[str, Any] | None] = dict(
        profile_bundles(target_type) if profiles is None else profiles
    )
    live = _usage_live_bundle(target_type)
    if live is None:
        return resolved, None
    refresh = _usage_token(_refresh_token(target_type, live))
    try:
        access = _usage_auth(target_type, live)[0] if not refresh else None
    except UsageError:
        access = None
    for name, bundle in resolved.items():
        if not bundle:
            continue
        if refresh and _refresh_token(target_type, bundle) == refresh:
            return resolved, name
        if access:
            try:
                if _usage_auth(target_type, bundle)[0] == access:
                    return resolved, name
            except UsageError:
                pass
    return {None: live, **resolved}, None


def _check_usage(
    target_type: str,
    profiles: dict[str, dict[str, Any] | None] | None = None,
) -> dict[str | None, dict[str, Any]]:
    resolved, current = _usage_profiles(target_type, profiles)
    results = _collect_usage(target_type, resolved)
    for name, result in results.items():
        result["active"] = name == current
    return results


def _usage_account_label(name: str | None) -> str:
    return "Current · unsaved" if name is None else name


def _collect_usage(
    target_type: str, profiles: dict[str | None, dict[str, Any] | None]
) -> dict[str | None, dict[str, Any]]:
    def fetch(item: tuple[str | None, dict[str, Any] | None]) -> tuple[str | None, dict[str, Any]]:
        name, bundle = item
        safe_bundle = bundle or {}
        result: dict[str, Any] = {
            "groups": [],
            "error": None,
            "checked_at": time.time(),
            "fingerprint": _usage_fingerprint(safe_bundle),
        }
        try:
            result["groups"] = _profile_usage(target_type, safe_bundle)
        except UsageError as exc:
            result["error"] = str(exc)
        except Exception:
            result["error"] = "could not check this profile"
        result["checked_at"] = time.time()
        return name, result

    # Only in-memory results for this check; no credential or quota cache on disk.
    with ThreadPoolExecutor(max_workers=4) as pool:
        return dict(pool.map(fetch, profiles.items()))


def _usage_cells(
    bucket: dict[str, Any] | None, now: float, compact: bool = False
) -> tuple[str, str]:
    if bucket is None:
        return "no data", "not reported"
    fraction = bucket["fraction"]
    if bucket["disabled"]:
        quota = "unavailable"
    elif fraction is None:
        quota = "no data"
    elif fraction == 0:
        quota = "0% [RATE-LIMITED]"
    else:
        quota = f"{fraction * 100:.1f}%"

    reset = bucket["reset"]
    if reset is None:
        return quota, "not reported"
    seconds = max(0, math.ceil(reset - now))
    minutes = math.ceil(seconds / 60)
    days, hours = divmod(minutes // 60, 24)
    if days:
        timer = f"{days}d {hours}h"
    elif hours:
        timer = f"{hours}h {minutes % 60}m"
    elif minutes:
        timer = f"{minutes}m"
    else:
        timer = "reset due; refresh to confirm"
    try:
        dt = datetime.datetime.fromtimestamp(reset, datetime.timezone.utc).astimezone()
    except (ValueError, OverflowError, OSError):
        return quota, "not reported"
    if compact:
        return quota.replace("[RATE-LIMITED]", "(limited)"), f"{timer}\n{dt:%m-%d %H:%M}"
    local = dt.strftime("%Y-%m-%d %H:%M %z")
    return quota, f"{timer} ({local})"


def acct_usage(target_type: str, name: str | None = None) -> int:
    # A named check reads only that profile; an all-account check loads each once.
    if name is None:
        profiles, current = _usage_profiles(target_type)
    else:
        loaded = profile_load(target_type, name)
        if loaded is None:
            warn(f"no saved account '{name}' (see 'accounts {target_type} list')")
            return 1
        profiles = {name: loaded}
        current = current_account(target_type, {name: loaded})
    if not profiles:
        info("no active login or saved accounts - log in to Antigravity first")
        return 0
    results = _collect_usage(target_type, profiles)
    now = time.time()
    for account, result in results.items():
        marker = "* " if account == current else "  "
        info(f"{marker}{_usage_account_label(account)}")
        if result["error"]:
            warn(result["error"])
            continue
        if not result["groups"]:
            info("no quota data returned")
        for group in result["groups"]:
            info(group["name"])
            for window, label in (("5h", "5-Hour"), ("weekly", "Weekly")):
                quota, reset = _usage_cells(group["windows"][window], now)
                info(f"  {label}: {quota} remaining; reset: {reset}")
    return int(any(result["error"] for result in results.values()))


def _startup_usage() -> dict[str, Any]:
    if os.name != "nt":
        return {}
    results: dict[str, Any] = {"_errors": []}
    for target_type in ("cli-manager", "ide"):
        try:
            results[target_type] = _check_usage(target_type)
        except Exception:
            # Credential Manager failure must not prevent patching or reveal a blob.
            results[target_type] = {}
            results["_errors"].append(
                f"could not read {target_type} accounts for startup quota check"
            )
    return results


# =============================================================================
# macOS Isolated Desktop Profiles (ASAR & Credential Namespacing)
# =============================================================================

_DESKTOP_PROFILE_NAME_RE = re.compile(r"[a-z0-9][a-z0-9_-]{0,47}")
_DESKTOP_PROFILE_ID_PREFIX = "com.parsa.agy-profile."
_DESKTOP_SUPPORTED_VERSION = "2.19.1"
_DESKTOP_TOKEN_FALLBACK = b"jetski-standalone-oauth-token"
_ASAR_MAX_HEADER_SIZE = 32 * 1024 * 1024
_ASAR_BLOCK_SIZE = 4 * 1024 * 1024


def _desktop_profiles_root() -> str:
    return os.path.expanduser("~/Library/Application Support/agy-manager/profiles")


# Manager 2.19.1 macOS arm64: adrp/add x3 load the fallback filename;
# mov x4,#29 supplies its length before filepath.Join. Use a 28-byte private
# filename instead. The ADRP displacement varies with the executable layout.
DESKTOP_TOKEN_GATE_ARM64 = Gate(
    rb"[\x03\x23\x43\x63\x83\xa3\xc3\xe3]..[\x90\xb0\xd0\xf0]\x63\xc8\x3d\x91"
    rb"\xa4\x03\x80\xd2\xe3\x93\x06\xa9\xe0\x23\x01\x91\xe1\x07\x40\xb2"
    rb"\xe2\x03\x01\xaa...[\x94-\x97]\xe1\x83\x03\xa9",
    rb"[\x03\x23\x43\x63\x83\xa3\xc3\xe3]..[\x90\xb0\xd0\xf0]\x63\xc8\x3d\x91"
    rb"\x84\x03\x80\xd2\xe3\x93\x06\xa9\xe0\x23\x01\x91\xe1\x07\x40\xb2"
    rb"\xe2\x03\x01\xaa...[\x94-\x97]\xe1\x83\x03\xa9",
    b"\x84\x03\x80\xd2",
    offset=8,
    desc="private fallback credential filename",
    arch="arm64",
)


def _desktop_token_name(profile: str) -> bytes:
    digest = hashlib.sha256(os.path.realpath(profile).encode()).hexdigest()[:16]
    return f"agy-profile-{digest}".encode("ascii")


def _desktop_token_location(
    data: bytes | mmap.mmap, ranges: RangeList, arch: str | None
) -> tuple[str, int, int]:
    if arch != "arm64" or data[:4] != _MACHO_64_MAGICS[0]:
        raise ValueError(
            f"credential-isolated profiles currently require verified macOS ARM64 {_DESKTOP_SUPPORTED_VERSION}"
        )
    state, write_offset, _ = DESKTOP_TOKEN_GATE_ARM64.resolve(data, ranges, arch)
    instruction_offset = write_offset - 8
    segments: list[tuple[int, int, int]] = []
    pos = 32
    command_count = struct.unpack_from("<I", data, 16)[0]
    for _ in range(command_count):
        command, size = struct.unpack_from("<II", data, pos)
        if command == _MACHO_LC_SEGMENT_64:
            vm, _, file_offset, file_size = struct.unpack_from("<QQQQ", data, pos + 24)
            segments.append((vm, file_offset, file_size))
        pos += size
    instruction_addresses = [
        vm + instruction_offset - off
        for vm, off, size in segments
        if off <= instruction_offset < off + size
    ]
    if len(instruction_addresses) != 1:
        raise ValueError("ambiguous credential constructor address")
    adrp, add = struct.unpack_from("<II", data, instruction_offset)
    displacement = ((adrp >> 5) & 0x7FFFF) << 2 | ((adrp >> 29) & 3)
    if displacement & (1 << 20):
        displacement -= 1 << 21
    address = (instruction_addresses[0] & ~0xFFF) + (displacement << 12) + ((add >> 10) & 0xFFF)
    token_len = len(_DESKTOP_TOKEN_FALLBACK)
    locations = [
        off + address - vm
        for vm, off, size in segments
        if vm <= address and address + token_len <= vm + size
    ]
    if len(locations) != 1:
        raise ValueError("ambiguous credential filename address")
    return state, write_offset, locations[0]


def _desktop_namespace_credentials(path: str, profile: str, check_only: bool = False) -> None:
    ranges, arch = executable_info(path)
    token_len = len(_DESKTOP_TOKEN_FALLBACK)
    with mapped(path) as data:
        state, write_offset, name_offset = _desktop_token_location(data, ranges, arch)
        current = data[name_offset:name_offset + token_len]
    private = _desktop_token_name(profile) + b"\0"
    if state == "patched":
        if current != private:
            raise ValueError("credential namespace belongs to a different profile")
        return
    if current != _DESKTOP_TOKEN_FALLBACK:
        raise ValueError("unsupported credential fallback filename")
    if check_only:
        raise ValueError(
            "profile needs credential isolation repair — close its window, "
            "then run accounts manager repair <name>"
        )
    with _mac_staged_binary(path) as backup, _mac_staged_binary(path) as staged:
        shutil.copy2(path, backup)
        if not _files_equal(path, backup):
            raise OSError("credential isolation backup verification failed")
        shutil.copy2(backup, staged)
        with open(staged, "r+b") as file_obj:
            data = file_obj.read()
            if (
                _desktop_token_location(data, ranges, arch) != (state, write_offset, name_offset)
                or data[name_offset:name_offset + token_len] != current
            ):
                raise OSError("credential constructor changed before write")
            file_obj.seek(name_offset)
            file_obj.write(private)
            file_obj.seek(write_offset)
            file_obj.write(DESKTOP_TOKEN_GATE_ARM64.fix)
            _fsync_file(file_obj)
        _desktop_namespace_credentials(staged, profile, check_only=True)
        # Rescan the installed copy before replacing it; the source is read-only.
        with mapped(path) as data:
            if (
                _desktop_token_location(data, ranges, arch) != (state, write_offset, name_offset)
                or data[name_offset:name_offset + token_len] != current
                or not _files_equal(path, backup)
            ):
                raise OSError("credential constructor changed before replacement")
        os.replace(staged, path)
        try:
            _desktop_namespace_credentials(path, profile, check_only=True)
        except Exception:
            _copy_binary(backup, path)
            if not _files_equal(backup, path):
                raise OSError("credential namespace rollback verification failed")
            raise


def _desktop_profile_path(name: str) -> str:
    if not _DESKTOP_PROFILE_NAME_RE.fullmatch(name):
        raise ValueError("profile names must use 1–48 lowercase letters, digits, underscores or hyphens")
    root = _desktop_profiles_root()
    path = os.path.join(root, name)
    if os.path.realpath(path) != os.path.join(os.path.realpath(root), name):
        raise ValueError("profile directory must not be a symlink")
    return path


def _desktop_profile_namespace_credentials(app: str, profile: str) -> None:
    server = os.path.join(app, "Contents", "Resources", "bin", "language_server")
    for path in (server, server + BAK):
        if path == server or os.path.lexists(path):
            if os.path.islink(path):
                raise ValueError("profile backend and backup must not be symlinks")
            _desktop_namespace_credentials(path, profile)


def _asar_read(path: str) -> tuple[dict[str, Any], bytes]:
    with open(path, "rb") as file_obj:
        prefix = file_obj.read(16)
        if len(prefix) != 16:
            raise ValueError("truncated ASAR header")
        size, header_size, payload_size, json_size = struct.unpack("<4I", prefix)
        if (
            size != 4
            or header_size != payload_size + 4
            or not 0 < json_size <= payload_size - 4 <= _ASAR_MAX_HEADER_SIZE
        ):
            raise ValueError("unsupported ASAR header")
        header = json.loads(file_obj.read(json_size))
        file_obj.seek(8 + header_size)
        return header, file_obj.read()


def _asar_entry(header: dict[str, Any], name: str) -> dict[str, Any]:
    item = header
    for part in name.split("/"):
        item = item["files"][part]
    if "offset" not in item or item.get("unpacked") or "link" in item:
        raise ValueError(f"unsupported ASAR entry: {name}")
    return item


def _asar_content(header: dict[str, Any], payload: bytes, name: str) -> str:
    item = _asar_entry(header, name)
    offset, size = int(item["offset"]), item["size"]
    if offset < 0 or size < 0 or offset + size > len(payload):
        raise ValueError("ASAR entry outside payload")
    data = payload[offset:offset + size]
    integrity = item.get("integrity")
    if integrity and (
        integrity.get("algorithm") != "SHA256"
        or hashlib.sha256(data).hexdigest() != integrity.get("hash")
    ):
        raise ValueError(f"ASAR integrity verification failed: {name}")
    return data.decode("utf-8")


def _asar_write(
    path: str, header: dict[str, Any], payload: bytes, replacements: dict[str, str]
) -> str:
    for name, content in replacements.items():
        item = _asar_entry(header, name)
        data = content.encode("utf-8")
        item.update(offset=str(len(payload)), size=len(data))
        item["integrity"] = {
            "algorithm": "SHA256",
            "hash": hashlib.sha256(data).hexdigest(),
            "blockSize": _ASAR_BLOCK_SIZE,
            "blocks": [
                hashlib.sha256(data[i:i + _ASAR_BLOCK_SIZE]).hexdigest()
                for i in range(0, len(data), _ASAR_BLOCK_SIZE)
            ],
        }
        payload += data
    raw = json.dumps(header, separators=(",", ":"), ensure_ascii=False).encode("utf-8")
    padded = raw + b"\0" * (-len(raw) % 4)
    pickle = struct.pack("<II", len(padded) + 4, len(raw)) + padded
    with open(path, "wb") as file_obj:
        file_obj.write(struct.pack("<II", 4, len(pickle)) + pickle + payload)
        _fsync_file(file_obj)
    return hashlib.sha256(raw).hexdigest()


def _desktop_profile_scripts(
    archive: str, name: str
) -> tuple[dict[str, Any], bytes, dict[str, str]]:
    header, payload = _asar_read(archive)
    target_scripts = ("dist/main.js", "dist/paths.js", "dist/languageServer.js", "dist/updater.js")
    scripts = {entry: _asar_content(header, payload, entry) for entry in target_scripts}

    if scripts["dist/main.js"].count("electron_1.app.requestSingleInstanceLock()") != 1:
        raise ValueError("unsupported desktop instance-lock layout")
    bootstrap = (
        '"use strict";\n'
        'const agyProfileRoot = require("path").resolve(process.resourcesPath, "../../..");\n'
        "process.umask(0o077);\n"
        'const agyProfileApp = require("electron").app;\n'
        f"agyProfileApp.setName({json.dumps('Antigravity Profile ' + name)});\n"
        'for (const [key, dir] of [["userData", "user-data"], ["logs", "logs"]]) {\n'
        '  const target = require("path").join(agyProfileRoot, dir);\n'
        '  require("fs").mkdirSync(target, {recursive: true, mode: 0o700});\n'
        "  agyProfileApp.setPath(key, target);\n"
        "}\n"
    )
    scripts["dist/main.js"] = bootstrap + scripts["dist/main.js"]

    paths_src = scripts["dist/paths.js"]
    homedir_anchor = "path_1.default.join(os_1.default.homedir(), '.gemini',"
    if paths_src.count(homedir_anchor) != 5:
        raise ValueError("unsupported desktop storage layout")
    scripts["dist/paths.js"] = (
        'const agyGeminiRoot = require("path").resolve(process.resourcesPath, "../../../gemini");\n'
        + paths_src.replace(homedir_anchor, "path_1.default.join(agyGeminiRoot,")
    )

    server_src = scripts["dist/languageServer.js"]
    bridge_anchor = "        // Point the LS at the main process' host bridge server."
    env_anchor = "        env['AGY_BROWSER_ACTIVE_PORT_FILE'] = (0, paths_1.getActivePortFilePath)();"
    if server_src.count(bridge_anchor) != 1 or server_src.count(env_anchor) != 1:
        raise ValueError("unsupported desktop language-server launch layout")
    server_src = server_src.replace(
        bridge_anchor,
        '        const agyRoot = require("path").resolve(process.resourcesPath, "../../..");\n'
        '        args.push("--gemini_dir", require("path").join(agyRoot, "gemini"),\n'
        '                  "--local_chrome_user_data_dir", require("path").join(agyRoot, "browser"));\n'
        + bridge_anchor,
    )
    # Set this after shellEnvSync: an inherited shell environment must never
    # restore shared Keychain access. The backend's SSH detector uses file tokens.
    env_injection = (
        env_anchor
        + '\n        for (const key of ["JETSKI_OAUTH_TOKEN", "JETSKI_TEST_GAIA_TOKEN", '
        '"GEMINI_API_KEY", "GOOGLE_API_KEY", "GOOGLE_APPLICATION_CREDENTIALS"]) delete env[key];'
        + '\n        env["SSH_CONNECTION"] = "127.0.0.1 1234 127.0.0.1 22";'
    )
    scripts["dist/languageServer.js"] = server_src.replace(env_anchor, env_injection)

    updater_src = scripts["dist/updater.js"]
    disabled_functions = (
        "initAutoUpdater",
        "checkForUpdates",
        "quitAndInstall",
        "applyHostUpdate",
        "setAutoUpdateChecking",
    )
    for func_name in disabled_functions:
        pattern = rf"(\bfunction {func_name}\([^)]*\)\s*\{{)"
        if len(re.findall(pattern, updater_src)) != 1:
            raise ValueError("unsupported desktop updater layout")
        updater_src = re.sub(
            pattern,
            r"\1\n    return; // Profile copies must retain isolation changes.\n",
            updater_src,
        )
    scripts["dist/updater.js"] = updater_src
    return header, payload, scripts


def _desktop_profile_sign(app: str) -> None:
    # Profile copies are self-contained. Re-sign nested code inside out as the
    # installed source may already have modified framework signatures.
    bundles: list[str] = []
    for base, dirs, _ in os.walk(app, followlinks=False):
        for name in dirs:
            path = os.path.join(base, name)
            if not os.path.islink(path) and name.endswith((".app", ".framework")):
                bundles.append(path)

    mains = {os.path.realpath(_mac_bundle_main(app))}
    for bundle in bundles:
        main_bin = (
            _mac_bundle_main(bundle)
            if bundle.endswith(".app")
            else os.path.join(bundle, os.path.basename(bundle)[:-len(".framework")])
        )
        mains.add(os.path.realpath(main_bin))

    backend_backup = os.path.join(app, "Contents", "Resources", "bin", "language_server") + BAK
    for base, dirs, files in os.walk(app, followlinks=False):
        dirs.sort()
        for name in sorted(files):
            path = os.path.join(base, name)
            if (
                os.path.islink(path)
                or (name.endswith(BAK) and path != backend_backup)
                or os.path.realpath(path) in mains
            ):
                continue
            with open(path, "rb") as file_obj:
                magic = file_obj.read(4)
            if magic in _MACHO_ALL_MAGICS:
                _mac_codesign(path)

    for bundle in sorted(bundles, key=lambda path: path.count(os.sep), reverse=True):
        if bundle.endswith(".app"):
            with open(os.path.join(bundle, "Contents", "Info.plist"), "rb") as file_obj:
                identifier = plistlib.load(file_obj)["CFBundleIdentifier"]
            # Ad-hoc helper signatures have no Team ID and must be able to
            # load the copied Electron framework and execute Chromium's JIT.
            entitlements = {
                **_mac_entitlements(bundle),
                MAC_DISABLE_LIBRARY_VALIDATION: True,
                "com.apple.security.cs.allow-jit": True,
            }
            _mac_codesign(bundle, bundle=True, identifier=identifier, entitlements=entitlements)
        else:
            _mac_codesign(bundle, bundle=True)

    entitlements = _mac_library_validation_entitlements(app, True)
    with open(os.path.join(app, "Contents", "Info.plist"), "rb") as file_obj:
        identifier = plistlib.load(file_obj)["CFBundleIdentifier"]
    _mac_codesign(app, bundle=True, entitlements=entitlements, identifier=identifier)


def _desktop_rewrite_bundle_plists(
    copied_app: str, plist: dict[str, Any], name: str, asar_digest: str
) -> None:
    identity = _DESKTOP_PROFILE_ID_PREFIX + name
    original_identity = plist["CFBundleIdentifier"]
    # Electron resolves bundled helper executables using CFBundleName.
    # Keep that vendor name; only the displayed name identifies the profile.
    plist.update(
        CFBundleIdentifier=identity,
        CFBundleDisplayName="Antigravity Profile " + name,
        CFBundleURLTypes=[
            {"CFBundleURLName": identity, "CFBundleURLSchemes": ["antigravity-profile-" + name]}
        ],
    )
    plist["ElectronAsarIntegrity"] = {
        "Resources/app.asar": {"algorithm": "SHA256", "hash": asar_digest}
    }
    plist.pop("ElectronTeamID", None)
    with open(os.path.join(copied_app, "Contents", "Info.plist"), "wb") as file_obj:
        plistlib.dump(plist, file_obj)

    for base, dirs, _ in os.walk(copied_app, followlinks=False):
        for entry in dirs:
            helper = os.path.join(base, entry)
            if not entry.endswith(".app") or os.path.islink(helper):
                continue
            helper_info = os.path.join(helper, "Contents", "Info.plist")
            with open(helper_info, "rb") as file_obj:
                helper_plist = plistlib.load(file_obj)
            old_id = helper_plist["CFBundleIdentifier"]
            if not old_id.startswith(original_identity + "."):
                raise ValueError("unsupported desktop helper bundle identifier")
            helper_plist["CFBundleIdentifier"] = identity + old_id[len(original_identity):]
            helper_plist.pop("ElectronTeamID", None)
            with open(helper_info, "wb") as file_obj:
                plistlib.dump(helper_plist, file_obj)


def desktop_profile_create(name: str, overrides: dict[str, str | None] | None = None) -> int:
    profile = _desktop_profile_path(name)
    if os.path.lexists(profile):
        raise ValueError("profile already exists; use open to launch it")
    source = resolve("manager", (overrides or {}).get("manager"))
    app = _mac_app_bundle(source) if source else None
    if not app:
        raise ValueError("Antigravity desktop app not found (use --path-manager)")
    with open(os.path.join(app, "Contents", "Info.plist"), "rb") as file_obj:
        plist = plistlib.load(file_obj)
    if plist.get("CFBundleShortVersionString") != _DESKTOP_SUPPORTED_VERSION:
        raise ValueError(
            f"isolated desktop profiles currently support verified Antigravity {_DESKTOP_SUPPORTED_VERSION} only"
        )
    archive = os.path.join(app, "Contents", "Resources", "app.asar")
    header, payload, scripts = _desktop_profile_scripts(archive, name)
    root = _desktop_profiles_root()
    os.makedirs(root, mode=0o700, exist_ok=True)
    temp = tempfile.mkdtemp(prefix=".creating-", dir=root)
    try:
        copied = os.path.join(temp, "Antigravity.app")
        info("creating isolated app copy (about 650 MB per profile)")
        shutil.copytree(app, copied, symlinks=True)
        _desktop_profile_namespace_credentials(copied, profile)
        digest = _asar_write(
            os.path.join(copied, "Contents", "Resources", "app.asar"),
            header,
            payload,
            scripts,
        )
        _desktop_rewrite_bundle_plists(copied, plist, name, digest)
        _desktop_profile_sign(copied)
        for directory in ("gemini", "user-data", "logs", "browser"):
            os.mkdir(os.path.join(temp, directory), 0o700)
        # Exclusive publication protects a concurrently created profile.
        os.mkdir(profile, 0o700)
        try:
            for entry in sorted(os.listdir(temp), key=lambda item: item == "Antigravity.app"):
                os.rename(os.path.join(temp, entry), os.path.join(profile, entry))
        except Exception:
            shutil.rmtree(profile)
            raise
        ok(f"created desktop profile '{name}' — open it and sign in separately")
        return 0
    finally:
        shutil.rmtree(temp, ignore_errors=True)


def desktop_profile_open(name: str) -> int:
    profile = _desktop_profile_path(name)
    app = os.path.join(profile, "Antigravity.app")
    if not os.path.isdir(app):
        raise ValueError("profile not found; create it first")
    _desktop_namespace_credentials(
        os.path.join(app, "Contents", "Resources", "bin", "language_server"),
        profile,
        check_only=True,
    )
    executable = _mac_bundle_main(app)
    # Direct execution preserves launch environment and lets each profile's
    # own Electron lock focus only its existing window on repeated launches.
    env = os.environ.copy()
    for key in ("DEV_URL", "ELECTRON_RUN_AS_NODE", "ELECTRON_OZONE_PLATFORM_HINT"):
        env.pop(key, None)
    child = subprocess.Popen(
        [executable],
        env=env,
        stdin=subprocess.DEVNULL,
        stdout=subprocess.DEVNULL,
        stderr=subprocess.DEVNULL,
        start_new_session=True,
        umask=0o077,
    )
    try:
        code = child.wait(timeout=2)
    except subprocess.TimeoutExpired:
        code = 0
    if code:
        warn(f"desktop profile failed to start (exit {code}); check its private logs")
        return 1
    ok(f"opened desktop profile '{name}'")
    return 0


def desktop_profile_repair(name: str) -> int:
    profile = _desktop_profile_path(name)
    app = os.path.join(profile, "Antigravity.app")
    if os.path.realpath(app) != os.path.join(os.path.realpath(profile), "Antigravity.app"):
        raise ValueError("profile app must not be a symlink")
    _mac_bundle_main(app)  # Validate the bundle executable before mutating.
    result = subprocess.run(["/bin/ps", "-axo", "command="], capture_output=True, text=True, check=True)
    if any(line.strip().startswith(app + os.sep) for line in result.stdout.splitlines()):
        raise ValueError(
            "close this extra profile by quitting its app (⌘Q); it is still running in the "
            "background — closing windows is not enough; keep your main app open"
        )
    with tempfile.TemporaryDirectory(prefix=".repair-", dir=profile) as temp:
        copied = os.path.join(temp, "Antigravity.app")
        shutil.copytree(app, copied, symlinks=True)
        _desktop_profile_namespace_credentials(copied, profile)
        _desktop_profile_sign(copied)
        # Keep the original outside automatic cleanup until rollback succeeds.
        recovery = tempfile.mkdtemp(prefix=".recovery-", dir=profile)
        saved = os.path.join(recovery, "Antigravity.app")
        try:
            os.rename(app, saved)
        except Exception:
            shutil.rmtree(recovery)
            raise
        try:
            os.rename(copied, app)
            _desktop_namespace_credentials(
                os.path.join(app, "Contents", "Resources", "bin", "language_server"),
                profile,
                check_only=True,
            )
        except Exception as failure:
            try:
                if os.path.exists(app):
                    shutil.rmtree(app)
                os.rename(saved, app)
            except Exception as rollback:
                raise OSError(
                    f"repair failed ({failure}); rollback failed ({rollback}); "
                    f"original app retained at {saved}"
                ) from rollback
            shutil.rmtree(recovery)
            raise
        shutil.rmtree(recovery)
    ok(f"repaired credential isolation for '{name}' — reopen it and sign into the other account")
    return 0


def run_desktop_accounts(
    argv: list[str], overrides: dict[str, str | None] | None = None
) -> int:
    if os.geteuid() == 0:
        warn("run desktop profiles without sudo, from your normal macOS account")
        return 2
    try:
        if argv == ["list"]:
            root = _desktop_profiles_root()
            names = (
                sorted(
                    name
                    for name in os.listdir(root)
                    if _DESKTOP_PROFILE_NAME_RE.fullmatch(name)
                    and os.path.isdir(os.path.join(_desktop_profile_path(name), "Antigravity.app"))
                )
                if os.path.isdir(root)
                else []
            )
            for name in names:
                info(name)
            if not names:
                info("no desktop profiles yet — use accounts manager create <name>")
            return 0
        if len(argv) == 2 and argv[0] in ("create", "open", "repair"):
            action, profile_name = argv
            if action == "create":
                return desktop_profile_create(profile_name, overrides)
            if action == "repair":
                return desktop_profile_repair(profile_name)
            return desktop_profile_open(profile_name)
        warn("usage: accounts manager <list|create <name>|open <name>|repair <name>> (macOS)")
        return 2
    except (OSError, ValueError, LookupError, subprocess.SubprocessError) as exc:
        warn(f"desktop profile error: {exc}")
        return 1


def _warn_usage(usage_line: str) -> int:
    warn(f"usage: {usage_line}")
    return 1


def run_accounts(argv: list[str], overrides: dict[str, str | None] | None = None) -> int:
    if sys.platform == "darwin" and argv and argv[0] == "manager":
        return run_desktop_accounts(argv[1:], overrides)
    if os.name != "nt":
        warn("account management is Windows-only")
        return 2
    usage_summary = (
        "accounts <cli-manager|ide> <list|save|use|rename|current|logout|rm|usage> [name1] [name2]"
    )
    if not argv:
        return _warn_usage(usage_summary)

    target_type = argv[0].lower()
    if target_type not in ("cli-manager", "ide"):
        warn(f"unknown account target '{target_type}' (choose: cli-manager | ide)")
        return _warn_usage(usage_summary)

    sub = (argv[1] if len(argv) > 1 else "list").lower()
    arg = argv[2] if len(argv) > 2 else None
    try:
        if sub == "usage":
            if len(argv) > 3:
                return _warn_usage(f"accounts {target_type} usage [name]")
            return acct_usage(target_type, arg)
        if sub in ("list", "ls"):
            return acct_list(target_type)
        if sub in ("current", "who"):
            return acct_current(target_type)
        if sub == "save":
            return acct_save(target_type, arg) if arg else _warn_usage(f"accounts {target_type} {sub} <name>")
        if sub in ("use", "switch"):
            return acct_use(target_type, arg) if arg else _warn_usage(f"accounts {target_type} {sub} <name>")
        if sub in ("rm", "remove", "del"):
            return acct_rm(target_type, arg) if arg else _warn_usage(f"accounts {target_type} {sub} <name>")
        if sub in ("rename", "mv"):
            arg2 = argv[3] if len(argv) > 3 else None
            if not (arg and arg2):
                return _warn_usage(f"accounts {target_type} {sub} <old_name> <new_name>")
            return acct_rename(target_type, arg, arg2)
        if sub in ("logout", "signout", "clear"):
            return acct_logout(target_type)
    except Exception as exc:
        warn("could not check account usage" if sub == "usage" else f"accounts error: {exc}")
        return 1
    warn(f"unknown accounts subcommand '{sub}' (list | current | save | use | rename | logout | rm | usage)")
    return 2

# =============================================================================
# Target Registry & macOS Code Signing
# =============================================================================

SPEC: dict[str, dict[str, Any]] = {
    "cli": {
        "name": "Antigravity CLI",
        "find": cli_default_paths,
        "status": functools.partial(gate_status, gate=CLI_GATE),
        "patch": functools.partial(gate_patch, gate=CLI_GATE, app="CLI", fname=_bin("agy")),
    },
    "manager": {
        "name": "Antigravity Manager",
        "find": manager_default_bins,
        "status": functools.partial(gate_status, gate=MANAGER_GATE),
        "patch": functools.partial(
            gate_patch, gate=MANAGER_GATE, app="Manager", fname=_bin("language_server")
        ),
    },
    "ide": {
        "name": "Antigravity IDE",
        "find": ide_default_mains,
        "status": ide_status,
        "patch": ide_patch,
    },
    "extension": {
        "name": "Antigravity IDE Extension",
        "find": extension_default_paths,
        "status": functools.partial(gate_status, gate=EXTENSION_GATE),
        "patch": functools.partial(
            gate_patch, gate=EXTENSION_GATE, app="IDE Extension", fname=_bin("agy")
        ),
    },
}

_CS_RUNTIME = 0x10000
_CS_REQUIRE_LV = 0x2000
_MAC_QUARANTINE_ATTR = "com.apple.quarantine"


def _mac_app_bundle(path: str) -> str | None:
    """Return the enclosing .app bundle, if path is inside one."""
    current = os.path.realpath(path)
    if not os.path.isdir(current):
        current = os.path.dirname(current)
    while True:
        if current.endswith(".app") and os.path.isdir(os.path.join(current, "Contents")):
            return current
        parent = os.path.dirname(current)
        if parent == current:
            return None
        current = parent


def _mac_bundle_main(app: str) -> str:
    info_path = os.path.join(app, "Contents", "Info.plist")
    with open(info_path, "rb") as file_obj:
        executable = plistlib.load(file_obj).get("CFBundleExecutable")
    if not isinstance(executable, str) or not executable or os.path.basename(executable) != executable:
        raise ValueError("invalid CFBundleExecutable in macOS app bundle")
    path = os.path.join(app, "Contents", "MacOS", executable)
    if not os.path.isfile(path):
        raise FileNotFoundError(f"app bundle executable not found: {path}")
    return path


def _mac_entry_kind(path: str) -> str:
    if os.path.islink(path):
        return "symlink"
    if os.path.isdir(path):
        return "dir"
    if os.path.isfile(path):
        return "file"
    return "missing"


def _mac_entry_digest(path: str) -> str:
    digest = hashlib.sha256()

    def add(current: str, rel: str) -> None:
        kind = _mac_entry_kind(current)
        digest.update(kind.encode() + b"\0" + rel.encode("utf-8", "surrogateescape") + b"\0")
        if kind == "symlink":
            digest.update(os.readlink(current).encode("utf-8", "surrogateescape"))
        elif kind == "file":
            digest.update(str(os.stat(current, follow_symlinks=False).st_mode & 0o7777).encode())
            with open(current, "rb") as file_obj:
                for chunk in iter(lambda: file_obj.read(_IO_CHUNK_SIZE), b""):
                    digest.update(chunk)
        elif kind == "dir":
            for name in sorted(os.listdir(current)):
                child_rel = f"{rel}/{name}" if rel else name
                add(os.path.join(current, name), child_rel)

    add(path, "")
    return digest.hexdigest()


def _mac_remove_entry(path: str) -> None:
    if os.path.islink(path) or os.path.isfile(path):
        os.unlink(path)
    elif os.path.isdir(path):
        shutil.rmtree(path)


def _mac_copy_entry(src: str, dst: str) -> None:
    os.makedirs(os.path.dirname(dst), exist_ok=True)
    kind = _mac_entry_kind(src)
    if kind == "symlink":
        os.symlink(os.readlink(src), dst)
    elif kind == "dir":
        shutil.copytree(src, dst, symlinks=True, copy_function=shutil.copy2)
    elif kind == "file":
        shutil.copy2(src, dst)


def _mac_signature_relpaths(app: str) -> tuple[str, str, str]:
    main_rel = os.path.relpath(_mac_bundle_main(app), app)
    return (
        main_rel,
        os.path.join("Contents", "_CodeSignature"),
        os.path.join("Contents", "CodeResources"),
    )


def _mac_write_signature_snapshot(app: str, snapshot: str) -> None:
    app = os.path.abspath(app)
    payload = os.path.join(snapshot, "payload")
    os.makedirs(payload, exist_ok=True)
    items: list[dict[str, str]] = []
    for rel in _mac_signature_relpaths(app):
        src = os.path.join(app, rel)
        kind = _mac_entry_kind(src)
        if kind != "missing":
            _mac_copy_entry(src, os.path.join(payload, rel))
        items.append({
            "path": rel.replace(os.sep, "/"),
            "kind": kind,
            "digest": _mac_entry_digest(src),
        })
    manifest = {"version": 1, "app": app, "items": items}
    with open(os.path.join(snapshot, "manifest.json"), "w", encoding="utf-8") as file_obj:
        json.dump(manifest, file_obj, sort_keys=True)
        _fsync_file(file_obj)
    _mac_validate_signature_snapshot(snapshot, app)


def _mac_load_signature_snapshot(snapshot: str, app: str) -> dict[str, Any]:
    with open(os.path.join(snapshot, "manifest.json"), encoding="utf-8") as file_obj:
        manifest = json.load(file_obj)
    app = os.path.abspath(app)
    if manifest.get("version") != 1 or os.path.abspath(manifest.get("app", "")) != app:
        raise OSError("macOS signature backup belongs to a different app bundle")
    items = manifest.get("items")
    if not isinstance(items, list) or not items:
        raise OSError("invalid macOS signature backup manifest")
    for item in items:
        rel = item.get("path", "").replace("/", os.sep)
        dst = os.path.abspath(os.path.join(app, rel))
        if (
            not rel
            or os.path.isabs(rel)
            or os.path.normcase(os.path.commonpath((app, dst))) != os.path.normcase(app)
        ):
            raise OSError("unsafe path in macOS signature backup")
    return manifest


def _mac_validate_signature_snapshot(snapshot: str, app: str) -> dict[str, Any]:
    manifest = _mac_load_signature_snapshot(snapshot, app)
    for item in manifest["items"]:
        rel = item["path"].replace("/", os.sep)
        saved = os.path.join(snapshot, "payload", rel)
        if _mac_entry_kind(saved) != item["kind"]:
            raise OSError("macOS signature backup type verification failed")
        if _mac_entry_digest(saved) != item["digest"]:
            raise OSError("macOS signature backup content verification failed")
    return manifest


def _mac_restore_signature_snapshot(snapshot: str, app: str) -> None:
    manifest = _mac_validate_signature_snapshot(snapshot, app)
    app = os.path.abspath(app)
    for item in manifest["items"]:
        rel = item["path"].replace("/", os.sep)
        dst = os.path.join(app, rel)
        _mac_remove_entry(dst)
        if item["kind"] != "missing":
            _mac_copy_entry(os.path.join(snapshot, "payload", rel), dst)
            if _mac_entry_digest(dst) != item["digest"]:
                raise OSError("restored macOS signature state failed verification")


def _mac_bundle_patch_states(app: str) -> dict[str, tuple[str, str]]:
    candidates = {
        "manager": os.path.join(app, "Contents", "Resources", "bin", "language_server"),
        "ide": os.path.join(app, "Contents", "Resources", "app", "out", "main.js"),
    }
    states: dict[str, tuple[str, str]] = {}
    for target, path in candidates.items():
        if os.path.isfile(path):
            try:
                states[target] = (SPEC[target]["status"](path)[0], path)
            except Exception:
                states[target] = ("unknown", path)
    return states


def _mac_prepare_signature_backup(app: str) -> str:
    backup = app + MAC_SIGNATURE_BAK
    states = _mac_bundle_patch_states(app)
    clean = bool(states) and all(state == "unpatched" for state, _ in states.values())
    if sys.platform == "darwin":
        verify = _mac_command(
            ["/usr/bin/codesign", "--verify", "--deep", "--strict", "--verbose=2", app],
            check=False,
        )
        display = _mac_command(["/usr/bin/codesign", "-d", "--verbose=2", app], check=False)
        details = (display.stdout + display.stderr).lower()
        clean = verify.returncode == 0 and "signature=adhoc" not in details
    if os.path.isdir(backup) and not clean:
        _mac_validate_signature_snapshot(backup, app)
        return backup

    parent = os.path.dirname(app)
    temp: str | None = tempfile.mkdtemp(prefix=os.path.basename(app) + MAC_SIGNATURE_BAK + ".", dir=parent)
    old: str | None = None
    try:
        _mac_write_signature_snapshot(app, temp)
        if os.path.lexists(backup):
            old = backup + f".old-{os.getpid()}-{time.time_ns()}"
            os.replace(backup, old)
        try:
            os.replace(temp, backup)
            temp = None
        except Exception:
            if old is not None:
                os.replace(old, backup)
                old = None
            raise
        if old is not None:
            _mac_remove_entry(old)
        info(f"macOS signature backup -> {os.path.basename(backup)}")
        return backup
    finally:
        if temp and os.path.isdir(temp):
            shutil.rmtree(temp, ignore_errors=True)


def _mac_command(args: list[str], check: bool = True) -> subprocess.CompletedProcess[str]:
    result = subprocess.run(
        args,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    if check and result.returncode:
        detail = (result.stderr or result.stdout).strip().splitlines()
        raise OSError(detail[-1] if detail else f"command failed ({result.returncode}): {args[0]}")
    return result


def _mac_entitlements(path: str) -> dict[str, Any]:
    result = _mac_command(["/usr/bin/codesign", "-d", "--entitlements", "-", "--xml", path])
    if not result.stdout.strip():
        return {}
    try:
        entitlements = plistlib.loads(result.stdout.encode("utf-8"))
    except (ValueError, ExpatError):
        raise OSError("cannot parse macOS signing entitlements") from None
    if not isinstance(entitlements, dict):
        raise OSError("macOS signing entitlements must be a dictionary")
    return entitlements


def _mac_library_validation_entitlements(
    app: str, allow_disable: bool = False
) -> dict[str, Any] | None:
    """Plan an explicit Electron signing exception before any patch writes."""
    framework = os.path.join(app, "Contents", "Frameworks", "Electron Framework.framework")
    if not os.path.isdir(framework):
        return None
    _mac_bundle_main(app)  # Validate the executable covered by the bundle signature.
    display = _mac_command(["/usr/bin/codesign", "-d", "--verbose=4", app])
    details = display.stdout + display.stderr
    flags = re.search(r"\bflags=0x([0-9a-fA-F]+)\b", details)
    if not flags:
        raise OSError("cannot determine Electron code-signing flags before patching")
    # CS_RUNTIME enables Library Validation; CS_REQUIRE_LV requests it explicitly.
    if not int(flags[1], 16) & (_CS_RUNTIME | _CS_REQUIRE_LV):
        return None
    entitlements = _mac_entitlements(app)
    exception = entitlements.get(MAC_DISABLE_LIBRARY_VALIDATION, False)
    if not isinstance(exception, bool):
        raise OSError("invalid Electron disable-library-validation entitlement")
    if exception:
        return None
    framework_display = _mac_command(["/usr/bin/codesign", "-d", "--verbose=4", framework])
    framework_details = framework_display.stdout + framework_display.stderr
    team = re.search(r"^TeamIdentifier=(.*)$", framework_details, re.M)
    if not team:
        raise OSError("cannot determine Electron Framework Team ID before patching")
    if not allow_disable:
        raise OSError(
            "Electron Library Validation would reject bundled frameworks after ad-hoc signing "
            f"(Electron Framework Team ID: {team[1].strip()}; ad-hoc Team ID: none). "
            "No patch was applied. To permit other/unsigned libraries in this app's main executable, "
            "rerun patch with --macos-disable-library-validation"
        )
    return {**entitlements, MAC_DISABLE_LIBRARY_VALIDATION: True}


def _mac_codesign(
    path: str,
    bundle: bool = False,
    entitlements: dict[str, Any] | None = None,
    identifier: str | None = None,
) -> None:
    display = _mac_command(["/usr/bin/codesign", "-d", "--verbose=2", path], check=False)
    if entitlements is not None and display.returncode:
        raise OSError(
            "cannot preserve Electron signing metadata before applying the Library Validation exception"
        )
    args = ["/usr/bin/codesign", "--force", "--sign", "-"]
    if identifier is not None:
        args.extend(("--identifier", identifier))
    if display.returncode == 0:
        metadata = (
            "identifier,flags,runtime"
            if entitlements is not None
            else "identifier,entitlements,flags,runtime"
        )
        if identifier is not None:
            metadata = metadata.replace("identifier,", "")
        args.append("--preserve-metadata=" + metadata)
    with tempfile.TemporaryDirectory(prefix="agy-macos-entitlements-") as temp:
        if entitlements is not None:
            if not bundle:
                raise ValueError(
                    "Library Validation exceptions are limited to the app bundle's main executable"
                )
            plist_path = os.path.join(temp, "entitlements.plist")
            with open(plist_path, "wb") as file_obj:
                plistlib.dump(entitlements, file_obj)
            args.extend(("--entitlements", plist_path))
            warn(
                f"disabling Library Validation for {os.path.basename(path)} main executable only; "
                "this permits libraries with other or no signatures"
            )
        _mac_command(args + [path])
        _mac_codesign_verify(path, bundle=bundle)
        if entitlements is not None and _mac_entitlements(path) != entitlements:
            raise OSError("signed macOS entitlements do not match the requested entitlements")


def _mac_sign_transaction(
    entries: dict[str, str], bundle_entitlements: dict[str, dict[str, Any]] | None = None
) -> None:
    binaries: list[str] = []
    bundles: list[str] = []
    for target, path in entries.items():
        actual = os.path.realpath(path)
        if target in ("cli", "manager", "extension") and actual not in binaries:
            binaries.append(actual)
        app = _mac_app_bundle(path)
        if app and app not in bundles:
            bundles.append(app)
    if not binaries and not bundles:
        return

    with tempfile.TemporaryDirectory(prefix="agy-macos-sign-") as temp:
        binary_copies: list[tuple[str, str]] = []
        bundle_copies: list[tuple[str, str]] = []
        for index, path in enumerate(binaries):
            saved = os.path.join(temp, f"binary-{index}")
            shutil.copy2(path, saved)
            if not _files_equal(path, saved):
                raise OSError("temporary macOS signing backup verification failed")
            binary_copies.append((path, saved))
        for index, app in enumerate(bundles):
            saved = os.path.join(temp, f"bundle-{index}")
            os.makedirs(saved)
            _mac_write_signature_snapshot(app, saved)
            bundle_copies.append((app, saved))
        try:
            for path in binaries:
                _mac_codesign(path)
            for app in bundles:
                entitlements = (bundle_entitlements or {}).get(app)
                if entitlements is None:
                    _mac_codesign(app, bundle=True)
                else:
                    _mac_codesign(app, bundle=True, entitlements=entitlements)
            for path in binaries:
                ok(f"ad-hoc signed {os.path.basename(path)}")
            for app in bundles:
                ok(f"ad-hoc signed {os.path.basename(app)}")
        except Exception:
            restore_errors: list[str] = []
            for path, saved in binary_copies:
                try:
                    _copy_binary(saved, path)
                except Exception as exc:
                    restore_errors.append(str(exc))
            for app, saved in bundle_copies:
                try:
                    _mac_restore_signature_snapshot(saved, app)
                except Exception as exc:
                    restore_errors.append(str(exc))
            if restore_errors:
                raise OSError(
                    "macOS signing failed and its temporary state could not be restored: "
                    + "; ".join(restore_errors)
                )
            raise


def _mac_restore_bundle_signature(app: str) -> None:
    backup = app + MAC_SIGNATURE_BAK
    if not os.path.isdir(backup):
        raise OSError(f"macOS signature backup not found: {backup}")
    with tempfile.TemporaryDirectory(prefix="agy-macos-restore-") as temp:
        _mac_write_signature_snapshot(app, temp)
        try:
            _mac_restore_signature_snapshot(backup, app)
            _mac_codesign_verify(app, bundle=True)
        except Exception:
            _mac_restore_signature_snapshot(temp, app)
            raise


def _mac_codesign_verify(path: str, bundle: bool = False) -> None:
    args = ["/usr/bin/codesign", "--verify"]
    if bundle:
        args.append("--deep")
    args.extend(("--strict", "--verbose=2", path))
    _mac_command(args)


def _mac_xattr(
    action: str,
    path: str,
    attribute: str | None = None,
    value: bytes | None = None,
) -> Any:
    """Use Python xattr APIs when available, otherwise fall back to /usr/bin/xattr."""
    native = getattr(os, action + "xattr", None)
    if native is not None:
        args: list[Any] = [path]
        if attribute is not None:
            args.append(attribute)
        if value is not None:
            args.append(value)
        return native(*args, follow_symlinks=False)
    # Hex transport preserves arbitrary bytes for rollback; -s never follows links.
    cmd = ["/usr/bin/xattr", "-s"]
    if action == "get":
        assert attribute is not None
        cmd.extend(("-p", "-x", attribute))
    elif action == "remove":
        assert attribute is not None
        cmd.extend(("-d", attribute))
    elif action == "set":
        assert attribute is not None and value is not None
        cmd.extend(("-w", "-x", attribute, value.hex()))
    elif action != "list":
        raise ValueError("unsupported xattr operation")
    result = _mac_command(cmd + [os.path.abspath(path)])
    if action == "list":
        return result.stdout.splitlines()
    if action == "get":
        return bytes.fromhex(result.stdout)
    return None


def _mac_remove_quarantine(entries: dict[str, str]) -> None:
    roots: list[str] = []
    for path in entries.values():
        root = _mac_app_bundle(path) or os.path.realpath(path)
        if root not in roots:
            roots.append(root)
    found: list[tuple[str, str, bytes]] = []
    counts = {root: 0 for root in roots}

    def walk_error(error: OSError) -> None:
        raise error

    for root in roots:
        candidates = [root]
        if root.endswith(".app"):
            for base, dirs, files in os.walk(root, onerror=walk_error, followlinks=False):
                candidates.extend(
                    os.path.join(base, name)
                    for name in dirs + files
                    if not os.path.islink(os.path.join(base, name))
                )
        for path in candidates:
            attrs = _mac_xattr("list", path)
            if _MAC_QUARANTINE_ATTR in attrs:
                found.append((root, path, _mac_xattr("get", path, _MAC_QUARANTINE_ATTR)))

    removed: list[tuple[str, bytes]] = []
    try:
        for root, path, value in found:
            _mac_xattr("remove", path, _MAC_QUARANTINE_ATTR)
            removed.append((path, value))
            counts[root] += 1
    except Exception:
        restore_errors: list[str] = []
        for path, value in reversed(removed):
            try:
                _mac_xattr("set", path, _MAC_QUARANTINE_ATTR, value)
            except Exception as exc:
                restore_errors.append(str(exc))
        if restore_errors:
            raise OSError(
                "quarantine removal failed and could not be rolled back: "
                + "; ".join(restore_errors)
            )
        raise
    for root, count in counts.items():
        if count:
            ok(f"quarantine removed from {os.path.basename(root)} ({count} item(s))")

# =============================================================================
# Target Driver & Concurrent Scanning
# =============================================================================

def resolve(target: str, override: str | None) -> str | None:
    candidates = [override] if override else SPEC[target]["find"]()
    for path in candidates:
        if path and os.path.exists(path):
            return _cli_binary_path(path) if target == "cli" else path
    return None


def _mac_prepare_apps(
    paths: dict[str, str | None],
    signing_entitlements: dict[str, dict[str, Any]] | None = None,
    disable_library_validation: bool = False,
) -> dict[str, str]:
    failures: dict[str, str] = {}
    seen: set[str] = set()
    for path in paths.values():
        if not path:
            continue
        app = _mac_app_bundle(path)
        if not app or app in seen:
            continue
        seen.add(app)
        try:
            entitlements = None
            if signing_entitlements is not None:
                entitlements = _mac_library_validation_entitlements(app, disable_library_validation)
            _mac_prepare_signature_backup(app)
            if entitlements is not None:
                signing_entitlements[app] = entitlements
        except Exception as exc:
            failures[app] = str(exc)
    return failures


def _mac_run_patch(
    targets: Sequence[str],
    overrides: dict[str, str | None],
    disable_library_validation: bool = False,
) -> int:
    rc = 0
    paths = {target: resolve(target, overrides.get(target)) for target in targets}
    signing_entitlements: dict[str, dict[str, Any]] = {}
    app_failures = _mac_prepare_apps(paths, signing_entitlements, disable_library_validation)
    successful: dict[str, str] = {}
    changed: list[tuple[str, str]] = []

    for target in targets:
        spec = SPEC[target]
        path = paths[target]
        print(f"\n=== {spec['name']} ({target}) ===")
        if not path:
            warn(f"not found (use --path-{target} to point at it)")
            continue
        print(f"  target: {path}")
        app = _mac_app_bundle(path)
        if app in app_failures:
            warn(f"macOS signing preparation failed: {app_failures[app]}")
            rc = 1
            continue
        try:
            before = spec["status"](path)[0]
            if not spec["patch"](path):
                rc = 1
                continue
            successful[target] = path
            if before == "unpatched" and spec["status"](path)[0] == "patched":
                changed.append((target, path))
        except Exception as exc:
            warn(f"error: {exc}")
            rc = 1

    if successful:
        try:
            if signing_entitlements:
                _mac_sign_transaction(successful, bundle_entitlements=signing_entitlements)
            else:
                _mac_sign_transaction(successful)
        except Exception as exc:
            warn(f"macOS code signing failed: {exc}")
            for target, path in reversed(changed):
                if not restore_file(path, SPEC[target]["status"]):
                    warn(f"automatic rollback failed for {path}")
            return 1
        try:
            _mac_remove_quarantine(successful)
        except Exception as exc:
            warn(f"couldn't remove macOS quarantine: {exc}")
            rc = 1
    return rc


def _mac_is_isolated_profile(app: str) -> bool:
    with open(os.path.join(app, "Contents", "Info.plist"), "rb") as file_obj:
        bundle_id = plistlib.load(file_obj).get("CFBundleIdentifier", "")
    return isinstance(bundle_id, str) and bundle_id.startswith(_DESKTOP_PROFILE_ID_PREFIX)


def _mac_rollback_profile_restore(
    app: str, restored_paths: Sequence[str], previous: dict[str, str]
) -> None:
    # Signing restores its signature snapshots on failure. Put the original
    # binaries back too so their seal matches, keeping the profile runnable.
    for path in reversed(restored_paths):
        try:
            _copy_binary(previous[path], path)
        except Exception as rollback:
            warn(f"profile restore rollback failed: {rollback}")
            recovery = tempfile.mkdtemp(prefix=".restore-recovery-", dir=os.path.dirname(app))
            saved = os.path.join(recovery, os.path.basename(path))
            os.replace(previous[path], saved)
            warn(f"original profile binary retained at {saved}")


def _mac_run_restore(targets: Sequence[str], overrides: dict[str, str | None]) -> int:
    with tempfile.TemporaryDirectory(prefix="agy-profile-restore-") as temp:
        return _mac_run_restore_impl(targets, overrides, temp)


def _mac_run_restore_impl(
    targets: Sequence[str], overrides: dict[str, str | None], temp: str
) -> int:
    rc = 0
    paths = {target: resolve(target, overrides.get(target)) for target in targets}
    app_failures = _mac_prepare_apps(paths)
    profiles: dict[str, bool] = {}
    for path in paths.values():
        app = _mac_app_bundle(path) if path else None
        if app and app not in app_failures and app not in profiles:
            try:
                profiles[app] = _mac_is_isolated_profile(app)
            except Exception as exc:
                app_failures[app] = str(exc)

    restored: dict[str, dict[str, str]] = {}
    previous: dict[str, str] = {}
    touched_apps: list[str] = []

    for target in targets:
        spec = SPEC[target]
        path = paths[target]
        print(f"\n=== {spec['name']} ({target}) ===")
        if not path:
            warn(f"not found (use --path-{target} to point at it)")
            continue
        print(f"  target: {path}")
        app = _mac_app_bundle(path)
        if app in app_failures:
            warn(f"macOS signature backup failed: {app_failures[app]}")
            rc = 1
            continue
        try:
            if spec["status"](path)[0] == "patched":
                if app and profiles.get(app):
                    saved = os.path.join(temp, str(len(previous)))
                    _copy_binary(path, saved)
                    previous[path] = saved
                if not restore_file(path, spec["status"]):
                    rc = 1
                    continue
                if app and app not in touched_apps:
                    touched_apps.append(app)
                if app:
                    restored.setdefault(app, {})[target] = path
            else:
                warn("not patched — skipping restore (backup may be a different build)")
        except Exception as exc:
            warn(f"error: {exc}")
            rc = 1

    for app in touched_apps:
        states = _mac_bundle_patch_states(app)
        remaining = {
            target: path
            for target, (state_val, path) in states.items()
            if state_val == "patched"
        }
        try:
            if profiles.get(app):
                # A copied profile has its own locally signed backend, ASAR
                # and helpers. Its pre-restore seal describes patched bytes;
                # sign the restored files and reseal, even on partial restore.
                _mac_sign_transaction({**remaining, **restored[app]})
            elif remaining:
                _mac_sign_transaction(remaining)
            else:
                _mac_restore_bundle_signature(app)
                ok(f"original signature restored for {os.path.basename(app)}")
        except Exception as exc:
            warn(f"macOS signature restore failed: {exc}")
            rc = 1
            if profiles.get(app):
                _mac_rollback_profile_restore(app, list(restored[app].values()), previous)
    return rc


def run(
    action: str,
    targets: Sequence[str],
    overrides: dict[str, str | None],
    macos_disable_library_validation: bool = False,
) -> int:
    if sys.platform == "darwin" and action == "patch":
        if macos_disable_library_validation:
            return _mac_run_patch(targets, overrides, disable_library_validation=True)
        return _mac_run_patch(targets, overrides)
    if sys.platform == "darwin" and action == "restore":
        return _mac_run_restore(targets, overrides)
    if action == "status":
        info(PATCH_STATUS_NOTE)
    rc = 0
    for target in targets:
        spec = SPEC[target]
        path = resolve(target, overrides.get(target))
        print(f"\n=== {spec['name']} ({target}) ===")
        if not path:
            warn(f"not found (use --path-{target} to point at it)")
            continue
        print(f"  target: {path}")
        try:
            if action == "status":
                status_label, _ = spec["status"](path)
                ok(f"status: {status_label}")
            elif action == "patch":
                if not spec["patch"](path):
                    rc = 1
            elif action == "restore":
                if spec["status"](path)[0] == "patched":
                    if not restore_file(path, spec["status"]):
                        rc = 1
                else:
                    warn("not patched — skipping restore (backup may be a different build)")
        except Exception as exc:
            warn(f"error: {exc}")
            rc = 1
    return rc


def _status_of(target: str, path: str | None) -> str:
    if not path:
        return "not found"
    try:
        return SPEC[target]["status"](path)[0]
    except Exception:
        return "error"


def state(target: str, overrides: dict[str, str | None] | None = None) -> tuple[str | None, str]:
    path = resolve(target, (overrides or {}).get(target))
    return path, _status_of(target, path)


def scan(overrides: dict[str, str | None]) -> tuple[dict[str, str | None], dict[str, str]]:
    """Resolve and scan all targets concurrently."""
    _reg_install_dirs.cache_clear()
    _roots.cache_clear()
    _roots()

    def scan_one(target: str) -> tuple[str, str | None, str]:
        path = resolve(target, overrides.get(target))
        return target, path, _status_of(target, path)

    paths: dict[str, str | None] = {}
    status: dict[str, str] = {}
    with ThreadPoolExecutor(max_workers=len(TARGETS)) as executor:
        for target, path, status_label in executor.map(scan_one, TARGETS):
            paths[target] = path
            status[target] = status_label
    return paths, status


# =============================================================================
# Interactive Terminal UI (Optional rich / questionary / prompt_toolkit)
# =============================================================================

_STYLE = {
    "patched": "bold green",
    "unpatched": "yellow",
    "unknown": "magenta",
    "not found": "dim",
    "error": "bold red",
    HOMEBREW_WRAPPER_STATUS: "yellow",
    SHELL_WRAPPER_STATUS: "yellow",
}
_ICON = {
    "patched": "✓",
    "unpatched": "●",
    "unknown": "?",
    "not found": "·",
    "error": "!",
    HOMEBREW_WRAPPER_STATUS: "!",
    SHELL_WRAPPER_STATUS: "!",
}
_WIN_STD_OUTPUT_HANDLE = -11
_WIN_ENABLE_VIRTUAL_TERMINAL_PROCESSING = 0x0004


def _render(console: Any, paths: dict[str, str | None], status: dict[str, str]) -> None:
    from rich.panel import Panel
    from rich.table import Table

    cur_cli_manager: str | None = None
    cur_ide: str | None = None
    if os.name == "nt":
        try:
            cur_cli_manager = current_account("cli-manager")
            cur_ide = current_account("ide")
        except Exception:
            pass

    table = Table(box=None, expand=True, pad_edge=False)
    table.add_column("App", style="bold cyan", no_wrap=True)
    table.add_column("Status", no_wrap=True)
    table.add_column("Account", style="bold green", no_wrap=True)
    table.add_column("Location", style="dim", no_wrap=True, overflow="ellipsis", ratio=1)

    for target in ("cli", "manager", "extension", "ide"):
        path = paths[target]
        status_label = status[target]
        account = cur_cli_manager if target in ("cli", "manager", "extension") else cur_ide
        account_text = account if account else "[white dim]—[/]"
        table.add_row(
            SPEC[target]["name"],
            f"[{_STYLE[status_label]}]{_ICON[status_label]} {status_label}[/]",
            account_text,
            path or "—",
        )

    console.print(
        Panel(
            table,
            title="[bold white]agy-manager[/] · Antigravity environment manager",
            subtitle="[dim]↑↓ move · enter select · space toggle[/]",
            border_style="cyan",
        )
    )
    console.print(PATCH_STATUS_NOTE, style="dim", markup=False)
    if os.name != "nt":
        console.print("Quota monitoring is available on Windows only.", style="dim")


def _render_usage(
    console: Any,
    results: dict[str | None, dict[str, Any]],
    label: str,
    cur: str | None = None,
) -> None:
    from rich.panel import Panel
    from rich.table import Table
    from rich.text import Text

    if not results:
        return
    now = time.time()
    group_names = list(
        dict.fromkeys(
            group["name"] for result in results.values() for group in result["groups"]
        )
    )
    table = Table(box=None, expand=True, pad_edge=False)
    table.add_column("Account", style="bold white", ratio=1)
    for index, name in enumerate(group_names):
        color = "bright_cyan" if index % 2 == 0 else "bright_magenta"
        table.add_column(Text(f"{name}\n5h / weekly", style=f"bold {color}"), ratio=2)
    if not group_names:
        table.add_column("Quota status", ratio=2)
    table.add_column("Checked", width=8)

    for account, result in results.items():
        cells: list[Any] = []
        for name in group_names:
            matches = [group for group in result["groups"] if group["name"] == name]
            group = matches[0] if len(matches) == 1 else None
            cell = Text()
            for idx, window in enumerate(("5h", "weekly")):
                if idx:
                    cell.append(" / ")
                bucket = group["windows"][window] if group is not None else None
                quota = _usage_cells(bucket, now, compact=True)[0]
                fraction = (
                    bucket["fraction"]
                    if bucket is not None and not bucket["disabled"]
                    else None
                )
                if fraction is None:
                    style = "white"
                elif fraction == 0:
                    style = "bold red"
                elif fraction <= 0.2:
                    style = "bold yellow"
                else:
                    style = "bold green"
                cell.append(quota, style=style)
            cells.append(cell)
        if result["error"] or not result["groups"]:
            message = result["error"] or "No quota data"
            cells = [Text(message, style="red" if result["error"] else "yellow")]
            cells.extend(Text("—") for _ in range(max(0, len(group_names) - 1)))
        account_text = Text(_usage_account_label(account), style="bold white")
        if result.get("active", account == cur):
            account_text.append(" ●", style="bold green")
        checked = time.strftime("%H:%M:%S", time.localtime(result["checked_at"]))
        table.add_row(account_text, *cells, checked)

    title = Text()
    title.append("Quotas", style="bold white")
    title.append(f" · {label}", style="cyan")
    console.print(
        Panel(
            table,
            title=title,
            title_align="left",
            border_style="cyan",
            subtitle=Text("Remaining: 5h / weekly", style="white"),
        )
    )


def _reconcile_usage_cache(
    usage: dict[str | None, dict[str, Any]],
    quota_profiles: dict[str | None, dict[str, Any] | None],
    current: str | None,
) -> None:
    """Keep cached quota entries only when profile content fingerprints still match."""
    snapshots = {result["fingerprint"]: result for result in usage.values()}
    if current in quota_profiles and current not in usage:
        fingerprint = _usage_fingerprint(quota_profiles[current] or {})
        if fingerprint in snapshots:
            usage[current] = dict(snapshots[fingerprint])
    for name in list(usage):
        if (
            name not in quota_profiles
            or usage[name]["fingerprint"] != _usage_fingerprint(quota_profiles[name] or {})
        ):
            del usage[name]
        else:
            usage[name]["active"] = name == current


def _select_account_name(
    console: Any,
    qs: Any,
    prompt: str,
    names: list[str],
    empty_message: str,
) -> str | None:
    import questionary

    if not names:
        console.print(f"[yellow]{empty_message}[/]")
        return None
    choices = [questionary.Choice(name, name) for name in names] + [
        questionary.Choice("Back", "back")
    ]
    selected = _tui_ask(console, questionary.select(prompt, style=qs, choices=choices))
    return None if not selected or selected == "back" else selected


def _accounts_submenu(
    console: Any,
    qs: Any,
    target_type: str,
    usage: dict[str | None, dict[str, Any]] | None = None,
) -> None:
    import questionary
    from rich.panel import Panel
    from rich.table import Table

    label = "CLI + Manager + Extension" if target_type == "cli-manager" else "IDE"
    usage_cache = {} if usage is None else usage

    def load_profiles() -> tuple[
        dict[str, dict[str, Any] | None],
        dict[str | None, dict[str, Any] | None],
        str | None,
    ]:
        profiles = profile_bundles(target_type)
        quota_profiles, current = _usage_profiles(target_type, profiles)
        return profiles, quota_profiles, current

    while True:
        _clear_tui(console)
        try:
            profiles, quota_profiles, current = _tui_run(console, "Loading accounts…", load_profiles)
            names = list(profiles)
        except Exception as exc:
            console.print(f"[bold red]accounts error:[/] {exc}")
            _tui_ask(console, questionary.press_any_key_to_continue("Enter to continue…", style=qs))
            return

        table = Table(box=None, expand=True, pad_edge=False)
        table.add_column("Account", style="bold cyan")
        table.add_column("", style="bold green", no_wrap=True)
        if names:
            for name in names:
                table.add_row(name, "● active" if name == current else "")
        else:
            table.add_row("[dim]— none saved —[/]", "")
        console.print(
            Panel(table, title=f"[bold white]accounts ({label})[/] · switch login", border_style="cyan")
        )
        if None in quota_profiles:
            console.print(
                "Current login is unsaved; its quotas are available below or via Check usage / quota."
            )

        _reconcile_usage_cache(usage_cache, quota_profiles, current)
        _render_usage(console, usage_cache, label, current)

        action = _tui_ask(
            console,
            questionary.select(
                "Accounts:",
                style=qs,
                qmark="»",
                choices=[
                    questionary.Choice("Check usage / quota", "usage"),
                    questionary.Choice("Save current login as…", "save"),
                    questionary.Choice("Switch to…", "use"),
                    questionary.Choice("Rename…", "rename"),
                    questionary.Choice("Sign out locally", "logout"),
                    questionary.Choice("Remove…", "rm"),
                    questionary.Choice("Back", "back"),
                ],
            ),
        )
        if action in (None, "back"):
            return
        _clear_tui(console)
        console.rule(f"[bold cyan]{action}[/]")

        if action == "usage":
            refreshed = _tui_run(
                console, "Refreshing account quotas…", _collect_usage, target_type, quota_profiles
            )
            for name, result in refreshed.items():
                result["active"] = name == current
            usage_cache.clear()
            usage_cache.update(refreshed)
            _render_usage(console, usage_cache, label, current)
            if not quota_profiles:
                console.print("[yellow]No active login or saved accounts.[/]")
        elif action == "save":
            name = _tui_ask(console, questionary.text("Name for this account:", style=qs))
            if name and name.strip():
                _tui_run(console, "Saving account…", acct_save, target_type, name.strip())
        elif action == "logout":
            _tui_run(console, "Signing out…", acct_logout, target_type)
        elif action == "use":
            selected = _select_account_name(console, qs, "Switch to:", names, "Nothing saved yet.")
            if selected:
                _tui_run(console, "Switching account…", acct_use, target_type, selected)
        elif action == "rename":
            old_name = _select_account_name(
                console, qs, "Select account to rename:", names, "Nothing saved yet."
            )
            if old_name:
                new_name = _tui_ask(console, questionary.text(f"New name for '{old_name}':", style=qs))
                if new_name and new_name.strip():
                    _tui_run(
                        console, "Renaming account…", acct_rename, target_type, old_name, new_name.strip()
                    )
        elif action == "rm":
            selected = _select_account_name(console, qs, "Remove:", names, "Nothing to remove.")
            if selected:
                _tui_run(console, "Removing account…", acct_rm, target_type, selected)
        _tui_ask(console, questionary.press_any_key_to_continue("Enter to continue…", style=qs))


def _accounts_menu(
    console: Any,
    qs: Any,
    usage: dict[str, Any] | None = None,
    overrides: dict[str, str | None] | None = None,
) -> None:
    import questionary

    if sys.platform == "darwin":
        while True:
            _clear_tui(console)
            action = _tui_ask(
                console,
                questionary.select(
                    "Desktop account profiles:",
                    style=qs,
                    choices=[
                        questionary.Choice("List profiles", "list"),
                        questionary.Choice("Create isolated profile", "create"),
                        questionary.Choice("Open profile", "open"),
                        questionary.Choice("Repair profile login isolation", "repair"),
                        questionary.Choice("Back", "back"),
                    ],
                ),
            )
            if action in (None, "back"):
                return
            args = [action]
            if action != "list":
                name = _tui_ask(
                    console,
                    questionary.text("Profile name (lowercase letters, digits, - or _):", style=qs),
                )
                if not name:
                    continue
                args.append(name.strip())
            _tui_run(console, "Updating desktop profile…", run_desktop_accounts, args, overrides)
            _tui_ask(console, questionary.press_any_key_to_continue("Enter to continue…", style=qs))
    if os.name != "nt":
        console.print("[yellow]Account management is Windows-only.[/]")
        _tui_ask(console, questionary.press_any_key_to_continue("Enter to continue…", style=qs))
        return
    usage_by_target = {} if usage is None else usage
    while True:
        _clear_tui(console)
        action = _tui_ask(
            console,
            questionary.select(
                "Manage accounts for:",
                style=qs,
                qmark="»",
                choices=[
                    questionary.Choice("CLI + Manager + Extension", "cli-manager"),
                    questionary.Choice("IDE", "ide"),
                    questionary.Choice("Back", "back"),
                ],
            ),
        )
        if action in (None, "back"):
            return
        _accounts_submenu(console, qs, action, usage_by_target.setdefault(action, {}))


class _TuiSessionOutput:
    """The interactive session owns the alternate screen, not each question."""

    def __init__(self, output: Any) -> None:
        self.output = output

    def __getattr__(self, name: str) -> Any:
        return getattr(self.output, name)

    def enter_alternate_screen(self) -> None:
        pass

    def quit_alternate_screen(self) -> None:
        pass


class _TuiDisplay:
    """Retain Rich renderables while prompt_toolkit owns the alternate screen."""

    def __init__(self, console: Any, output: Any = None) -> None:
        import threading

        self.console = console
        self.output = output
        self.items: list[tuple[tuple[Any, ...], dict[str, Any]]] = []
        self._cache: tuple[int, Any] | None = None
        self.follow_tail = False
        self._revision = 0
        self._lock = threading.RLock()

    def print(self, *objects: Any, **kwargs: Any) -> None:
        with self._lock:
            self.items.append((objects, kwargs))
            self._revision += 1
            self._cache = None

    def rule(self, title: str = "", **kwargs: Any) -> None:
        from rich.rule import Rule

        self.print(Rule(title, **kwargs))

    def invalidate_cache(self) -> None:
        with self._lock:
            self._cache = None

    def clear(self) -> None:
        with self._lock:
            self.items.clear()
            self._revision += 1
            self._cache = None
            self.follow_tail = False

    def formatted(self, width: int) -> Any:
        import io
        from prompt_toolkit.formatted_text import ANSI, to_formatted_text
        from rich.console import Console

        with self._lock:
            if self._cache is not None and self._cache[0] == width:
                return self._cache[1]
            items, revision = list(self.items), self._revision
        buffer = io.StringIO()
        # Set both dimensions: Rich otherwise ignores an explicit width
        # when the parent process declares TERM=dumb.
        renderer = Console(
            file=buffer,
            width=max(1, width),
            height=self.console.height,
            force_terminal=True,
            color_system="truecolor",
            legacy_windows=False,
        )
        for objects, kwargs in items:
            renderer.print(*objects, **kwargs)
        text = to_formatted_text(ANSI(buffer.getvalue().rstrip("\n")))
        with self._lock:
            if self._revision == revision:
                self._cache = width, text
        return text


class _TuiAskSession:
    """Embed a Rich header and async loading spinner around a questionary prompt."""

    def __init__(
        self,
        console: _TuiDisplay,
        question: Any,
        operations: dict[str, tuple[str, Callable[[], Any]]],
    ) -> None:
        self.console = console
        self.question = question
        self.operations = operations
        self.app = question.application
        if console.output is not None:
            self.app.output = self.app.renderer.output = console.output
        self.menu = self.app.layout.container
        self.focus = self.app.layout.current_control
        self.scroll: int | None = None
        self.loading: dict[str, Any] = {}
        self._exit_question = self.app.exit

    def _header_text(self) -> Any:
        return self.console.formatted(self.app.output.get_size().columns)

    def _menu_height(self) -> int:
        if self.loading:
            return 1
        size = self.app.output.get_size()
        return min(size.rows, self.menu.preferred_height(size.columns, size.rows).preferred)

    def _header_metrics(self) -> tuple[int, int, int]:
        from prompt_toolkit.formatted_text import fragment_list_to_text

        text = fragment_list_to_text(self._header_text())
        lines = text.count("\n") + 1 if text else 0
        available = max(0, self.app.output.get_size().rows - self._menu_height())
        hint = int(lines > available and available > 1)
        return lines, min(lines, available - hint), hint

    def _scroll_position(self) -> int:
        lines, height, _ = self._header_metrics()
        limit = max(0, lines - height)
        if self.scroll is not None:
            return min(limit, max(0, self.scroll))
        return limit if self.console.follow_tail else 0

    def _build_key_bindings(self) -> Any:
        from prompt_toolkit.filters import Condition
        from prompt_toolkit.key_binding import KeyBindings

        bindings = KeyBindings()

        @bindings.add("c-c", eager=True)
        def cancel(event: Any) -> None:
            event.app.exit(exception=KeyboardInterrupt)

        @bindings.add("<any>", filter=Condition(lambda: bool(self.loading)))
        def ignore_while_loading(event: Any) -> None:
            del event

        @bindings.add("pageup")
        @bindings.add("pagedown")
        def scroll_header(event: Any) -> None:
            step = max(1, self._header_metrics()[1] - 1)
            delta = -step if event.key_sequence[0].key == "pageup" else step
            self.scroll = self._scroll_position() + delta

        return bindings

    async def _animate(self) -> None:
        import asyncio

        while self.loading:
            self.loading["display"].invalidate_cache()
            self.app.invalidate()
            await asyncio.sleep(0.08)

    async def _run_operation(self, answer: Any, callback: Callable[[], Any]) -> None:
        import asyncio

        try:
            await self.app.loop.run_in_executor(None, callback)
        except asyncio.CancelledError:
            raise
        except BaseException as error:
            self._exit_question(exception=error)
        else:
            if self.loading.get("cancelled"):
                self._exit_question(exception=KeyboardInterrupt)
            else:
                self._exit_question(result=answer)
        finally:
            self.loading.clear()
            self.app.layout.focus(self.focus)

    def _exit_or_run(
        self,
        indicator: Any,
        result: Any = None,
        exception: Any = None,
        style: str = "",
    ) -> None:
        is_interrupt = exception is KeyboardInterrupt or isinstance(exception, KeyboardInterrupt)
        if self.loading and is_interrupt:
            # Finish writes and their verification/rollback before closing UI.
            self.loading["cancelled"] = True
            return
        # Keep this application and its alternate screen alive until the
        # operation finishes, including the existing tables and resize handling.
        if self.operations and exception is None and result in self.operations:
            if not self.loading:
                from rich.spinner import Spinner

                message, callback = self.operations[result]
                spinner = _TuiDisplay(self.console.console)
                spinner.print(Spinner("dots", text=message, style="cyan"))
                self.loading["display"] = spinner
                self.app.layout.focus(indicator)
                self.app.create_background_task(self._animate())
                self.app.create_background_task(self._run_operation(result, callback))
            return
        self._exit_question(result=result, exception=exception, style=style)

    def run(self) -> Any:
        from prompt_toolkit.data_structures import Point
        from prompt_toolkit.filters import Condition
        from prompt_toolkit.key_binding import ConditionalKeyBindings, merge_key_bindings
        from prompt_toolkit.layout import ConditionalContainer, HSplit, Layout, Window
        from prompt_toolkit.layout.controls import FormattedTextControl
        from prompt_toolkit.layout.dimension import Dimension

        header = FormattedTextControl(
            self._header_text,
            show_cursor=False,
            get_cursor_position=lambda: Point(0, self._scroll_position()),
        )
        indicator = FormattedTextControl(
            lambda: (
                self.loading["display"].formatted(self.app.output.get_size().columns)
                if self.loading
                else []
            ),
            focusable=True,
            show_cursor=False,
        )

        self.app.layout = Layout(
            HSplit([
                Window(
                    header,
                    height=lambda: Dimension.exact(self._header_metrics()[1]),
                    get_vertical_scroll=lambda _: self._scroll_position(),
                    always_hide_cursor=True,
                ),
                Window(
                    FormattedTextControl(
                        "PgUp/PgDn: scroll tables and results",
                        style="class:instruction",
                    ),
                    height=lambda: Dimension.exact(self._header_metrics()[2]),
                ),
                ConditionalContainer(
                    HSplit([self.menu], height=lambda: Dimension.exact(self._menu_height())),
                    filter=Condition(lambda: not self.loading),
                ),
                ConditionalContainer(
                    Window(indicator, height=1, always_hide_cursor=True),
                    filter=Condition(lambda: bool(self.loading)),
                ),
                Window(),
            ]),
            focused_element=self.focus,
        )
        self.app.full_screen = self.app.renderer.full_screen = True
        self.app.key_bindings = merge_key_bindings([
            ConditionalKeyBindings(
                self.app.key_bindings,
                filter=Condition(lambda: not self.loading),
            ),
            self._build_key_bindings(),
        ])
        self.app.min_redraw_interval = 0.03
        self.app.terminal_size_polling_interval = 0.1
        self.app.exit = functools.partial(self._exit_or_run, indicator)
        try:
            return self.question.unsafe_ask()
        except KeyboardInterrupt:
            return None


def _tui_ask(
    console: Any,
    question: Any,
    operations: dict[str, tuple[str, Callable[[], Any]]] | None = None,
) -> Any:
    ops = operations or {}
    if not isinstance(console, _TuiDisplay):
        answer = question.ask()
        if ops and answer in ops:
            message, callback = ops[answer]
            with console.status(message):
                callback()
        return answer
    return _TuiAskSession(console, question, ops).run()


@contextlib.contextmanager
def _tui_output(console: Any) -> Iterator[None]:
    """Keep scriptable commands' ordinary print output in the menu screen."""
    if not isinstance(console, _TuiDisplay):
        yield
        return
    import io
    from rich.text import Text

    class LogStream(io.StringIO):
        pending = ""

        def write(self, value: str) -> int:
            count = super().write(value)
            self.pending += value
            if "\n" in self.pending:
                lines, self.pending = self.pending.rsplit("\n", 1)
                # Older Rich decoders discard line breaks in from_ansi().
                for line in lines.split("\n"):
                    console.print(Text.from_ansi(line))
                console.follow_tail = True
            return count

        def flush(self) -> None:
            if self.pending:
                console.print(Text.from_ansi(self.pending), end="")
                console.follow_tail = True
                self.pending = ""

    buffer = LogStream()
    try:
        with contextlib.redirect_stdout(buffer):
            yield
    finally:
        buffer.flush()


def _tui_run(console: Any, message: str, callback: Callable[..., Any], *args: Any, **kwargs: Any) -> Any:
    """Run any operation inside the same UI, retaining live output and resize."""
    if not isinstance(console, _TuiDisplay):
        with console.status(message):
            return callback(*args, **kwargs)
    import questionary

    results: list[Any] = []

    def operation() -> None:
        with _tui_output(console):
            results.append(callback(*args, **kwargs))

    question = questionary.press_any_key_to_continue(message)
    question.application.pre_run_callables.append(
        lambda: question.application.exit(result="operation")
    )
    if _tui_ask(console, question, {"operation": (message, operation)}) is None:
        raise KeyboardInterrupt
    return results[0]


@contextlib.contextmanager
def _tui_console() -> Iterator[_TuiDisplay]:
    """Keep menu output out of shell history and restore Windows console flags."""
    from prompt_toolkit.application import get_app_session
    from rich.console import Console

    restore: tuple[Any, Any, int] | None = None
    if os.name == "nt" and sys.stdout.isatty():
        import ctypes
        from ctypes import wintypes

        kernel = ctypes.WinDLL("kernel32", use_last_error=True)
        kernel.GetStdHandle.argtypes = [wintypes.DWORD]
        kernel.GetStdHandle.restype = wintypes.HANDLE
        kernel.GetConsoleMode.argtypes = [wintypes.HANDLE, ctypes.POINTER(wintypes.DWORD)]
        kernel.GetConsoleMode.restype = wintypes.BOOL
        kernel.SetConsoleMode.argtypes = [wintypes.HANDLE, wintypes.DWORD]
        kernel.SetConsoleMode.restype = wintypes.BOOL
        handle = kernel.GetStdHandle(_WIN_STD_OUTPUT_HANDLE)
        mode = wintypes.DWORD()
        # Rich otherwise selects its legacy renderer, which ignores screen erase.
        if kernel.GetConsoleMode(handle, ctypes.byref(mode)):
            if kernel.SetConsoleMode(handle, mode.value | _WIN_ENABLE_VIRTUAL_TERMINAL_PROCESSING):
                restore = kernel, handle, mode.value
    try:
        console = Console()
        output = get_app_session().output
        output.enter_alternate_screen()
        try:
            output.flush()
            yield _TuiDisplay(console, _TuiSessionOutput(output))
        finally:
            output.quit_alternate_screen()
            output.show_cursor()
            output.flush()
    finally:
        if restore is not None:
            kernel, handle, saved_mode = restore
            kernel.SetConsoleMode(handle, saved_mode)


def _clear_tui(console: Any) -> None:
    if isinstance(console, _TuiDisplay):
        console.clear()
        return
    if os.name == "nt" and console.legacy_windows is True:
        # Classic consoles without VT still need an actual Win32 screen erase.
        from prompt_toolkit.shortcuts import clear

        clear()
    else:
        console.clear()


def interactive(
    overrides: dict[str, str | None], macos_disable_library_validation: bool = False
) -> int:
    with _tui_console() as console:
        return _interactive(console, overrides, macos_disable_library_validation)


def _interactive(
    console: Any,
    overrides: dict[str, str | None],
    macos_disable_library_validation: bool = False,
) -> int:
    import questionary

    qs = questionary.Style([
        ("qmark", "fg:#00afff bold"),
        ("pointer", "fg:#00afff bold"),
        ("highlighted", "fg:#00afff bold"),
        ("selected", "fg:#00ff87 bold"),
        ("answer", "fg:#00ff87 bold"),
    ])
    paths, status = _tui_run(console, "Scanning installed apps…", scan, overrides)
    usage: dict[str, Any] = (
        _tui_run(console, "Refreshing account quotas…", _startup_usage)
        if os.name == "nt"
        else {}
    )

    def refresh_status() -> None:
        nonlocal paths, status
        paths, status = scan(overrides)

    def refresh_quotas() -> None:
        refreshed = _startup_usage()
        usage.clear()
        usage.update(refreshed)

    choices = [
        questionary.Choice("Patch app(s)", "patch"),
        questionary.Choice("Restore app(s) from backup", "restore"),
        questionary.Choice("Manage accounts", "accounts"),
    ]
    operations: dict[str, tuple[str, Callable[[], Any]]] = {
        "refresh": ("Refreshing app status…", refresh_status),
    }
    if os.name == "nt":
        choices.append(questionary.Choice("Refresh quotas", "refresh-quotas"))
        operations["refresh-quotas"] = ("Refreshing account quotas…", refresh_quotas)
    choices.extend([
        questionary.Choice("Refresh status", "refresh"),
        questionary.Choice("Quit", "quit"),
    ])

    while True:
        _clear_tui(console)
        _render(console, paths, status)
        for target_type, label in (("cli-manager", "CLI + Manager + Extension"), ("ide", "IDE")):
            _render_usage(console, usage.get(target_type, {}), label)
        for error in usage.get("_errors", []):
            console.print(error, style="yellow", markup=False)

        action = _tui_ask(
            console,
            questionary.select("What do you want to do?", style=qs, qmark="»", choices=choices),
            operations=operations,
        )
        if action in (None, "quit"):
            return 0
        if action in ("refresh", "refresh-quotas"):
            continue
        if action == "accounts":
            _accounts_menu(console, qs, usage, overrides=overrides)
            continue

        _clear_tui(console)
        console.rule(f"[bold cyan]{action}[/]")
        opts = []
        for target in TARGETS:
            path = paths[target]
            status_label = status[target]
            if not path:
                continue
            if action == "patch" and status_label in (
                "patched",
                HOMEBREW_WRAPPER_STATUS,
                SHELL_WRAPPER_STATUS,
            ):
                continue
            if action == "restore" and status_label != "patched":
                continue
            opts.append(questionary.Choice(f"{SPEC[target]['name']}  · {status_label}", value=target))

        if not opts:
            if action == "patch" and HOMEBREW_WRAPPER_STATUS in status.values():
                console.print(
                    "[yellow]Cannot locate the executable behind the Homebrew wrapper. "
                    "Use --path-cli with the real Antigravity CLI binary.[/]"
                )
            elif action == "patch" and SHELL_WRAPPER_STATUS in status.values():
                console.print(
                    "[yellow]Cannot locate the executable behind the shell wrapper. "
                    "Use --path-cli with the real Antigravity CLI binary.[/]"
                )
            else:
                console.print(f"[yellow]Nothing to {action}.[/]")
            _tui_ask(console, questionary.press_any_key_to_continue("Enter to continue…", style=qs))
            continue

        selected = _tui_ask(
            console,
            questionary.checkbox(f"Select app(s) to {action}:", choices=opts, style=qs),
        )
        if not selected:
            continue

        def apply_action() -> None:
            run(
                action,
                selected,
                overrides,
                macos_disable_library_validation=macos_disable_library_validation,
            )
            # Restoring a shared agy also changes the other target's status.
            for target in TARGETS:
                status[target] = _status_of(target, paths[target])

        progress = "Patching app(s)…" if action == "patch" else "Restoring app(s)…"
        _tui_run(console, progress, apply_action)
        console.rule(style="dim")
        _tui_ask(
            console,
            questionary.press_any_key_to_continue("Enter to return to the menu…", style=qs),
        )


# =============================================================================
# CLI Entrypoint
# =============================================================================

def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description=(
            "Manage the Antigravity environment (patch location gates and manage profiles). "
            "Run with no arguments for the interactive menu."
        )
    )
    parser.add_argument(
        "action",
        choices=("menu", "status", "patch", "restore", "accounts"),
        nargs="?",
        help=(
            "menu (default) | status | patch | restore | "
            "accounts manager <list|create|open|repair> [name] (macOS) | "
            "accounts <cli-manager|ide> <list|save|use|rename|current|logout|rm|usage> [name1] [name2]"
        ),
    )
    parser.add_argument(
        "targets",
        nargs="*",
        default=[],
        metavar="{" + ",".join(TARGETS) + "}",
        help="which apps to act on (default: all)",
    )
    for target in TARGETS:
        parser.add_argument(f"--path-{target}", help=f"explicit path for {target}")
    parser.add_argument(
        "--macos-disable-library-validation",
        action="store_true",
        help=(
            "allow an Electron app's main executable to load other/unsigned libraries "
            "after ad-hoc signing (macOS patch/menu only)"
        ),
    )
    args = parser.parse_args(argv)

    if args.macos_disable_library_validation and (
        sys.platform != "darwin" or args.action not in (None, "menu", "patch")
    ):
        parser.error("--macos-disable-library-validation is only available for patch/menu on macOS")

    overrides = {target: getattr(args, f"path_{target}") for target in TARGETS}
    if args.action == "accounts":
        return run_accounts(args.targets, overrides)

    invalid_targets = [target for target in args.targets if target not in TARGETS]
    if invalid_targets:
        parser.error(
            f"invalid target(s): {', '.join(invalid_targets)} "
            f"(choose from: {', '.join(TARGETS)})"
        )

    if args.action in (None, "menu"):
        try:
            import questionary  # noqa: F401
            import rich  # noqa: F401
            from prompt_toolkit import VERSION as toolkit_version

            if tuple(map(int, toolkit_version[:3])) < (3, 0, 34):
                raise ImportError("interactive menu requires prompt-toolkit >= 3.0.34")
            if not (sys.stdin.isatty() and sys.stdout.isatty()):
                raise RuntimeError("not a terminal")
            return interactive(
                overrides,
                macos_disable_library_validation=args.macos_disable_library_validation,
            )
        except KeyboardInterrupt:
            print()
            return 0
        except ImportError:
            warn('interactive menu needs:  pip install rich questionary "prompt-toolkit>=3.0.34,<4"')
            if args.action == "menu":
                return 2
        except Exception:
            if args.action == "menu":
                warn("interactive menu needs a real terminal")
                return 2
        print("agy-manager - status")
        return run("status", list(TARGETS), overrides)

    targets = args.targets if args.targets else list(TARGETS)
    print(f"agy-manager - {args.action}")
    return run(
        args.action,
        targets,
        overrides,
        macos_disable_library_validation=args.macos_disable_library_validation,
    )


if __name__ == "__main__":
    raise SystemExit(main())
