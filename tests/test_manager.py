import base64
import contextlib
import errno
import io
import json
import os
import plistlib
import sqlite3
import struct
import tempfile
import unittest
from unittest import mock

import manager


def _write(path, data):
    with open(path, "wb") as f:
        f.write(data)


def _try_symlink(source, target, target_is_directory=False):
    try:
        os.symlink(source, target, target_is_directory=target_is_directory)
    except OSError as e:
        if getattr(e, "winerror", None) == 1314 or e.errno in (errno.EPERM, errno.EACCES, errno.ENOSYS, errno.ENOTSUP):
            return False
        raise
    return True


def _minimal_pe(code=b"", data=b"", machine=0x8664):
    # One executable and one data section.
    image = bytearray(0x400)
    image[:2] = b"MZ"
    struct.pack_into("<I", image, 0x3C, 0x80)
    image[0x80:0x84] = b"PE\0\0"
    struct.pack_into("<H", image, 0x84, machine)
    struct.pack_into("<H", image, 0x86, 2)
    struct.pack_into("<H", image, 0x94, 0)
    section_table = 0x98
    image[section_table:section_table + 8] = b".text\0\0\0"
    struct.pack_into("<II", image, section_table + 16, max(0x40, len(code)), 0x200)
    struct.pack_into("<I", image, section_table + 36, 0x60000020)
    second = section_table + 40
    image[second:second + 8] = b".data\0\0\0"
    struct.pack_into("<II", image, second + 16, 0x40, 0x280)
    struct.pack_into("<I", image, second + 36, 0xC0000040)
    image[0x200:0x200 + len(code)] = code
    image[0x280:0x280 + len(data)] = data
    return bytes(image)


def _minimal_elf(code=b"", machine=0x3E):
    # One executable and one read-only segment.
    code_size = max(0x20, len(code))
    data_offset = 0x100 + code_size
    image = bytearray(max(0x200, data_offset + 0x20))
    image[:6] = b"\x7fELF\x02\x01"
    struct.pack_into("<H", image, 18, machine)
    struct.pack_into("<Q", image, 32, 64)
    struct.pack_into("<HH", image, 54, 56, 2)
    struct.pack_into("<II", image, 64, 1, 5)
    struct.pack_into("<Q", image, 72, 0x100)
    struct.pack_into("<Q", image, 96, code_size)
    second = 64 + 56
    struct.pack_into("<II", image, second, 1, 4)
    struct.pack_into("<Q", image, second + 8, data_offset)
    struct.pack_into("<Q", image, second + 32, 0x20)
    image[0x100:0x100 + len(code)] = code
    return bytes(image)


def _minimal_macho(cputype=0x01000007, code=b""):
    # One __TEXT,__text section.
    code_size = max(0x20, len(code))
    image = bytearray(max(0x300, 0x200 + code_size))
    image[:4] = b"\xcf\xfa\xed\xfe"
    struct.pack_into("<I", image, 4, cputype)
    struct.pack_into("<I", image, 16, 1)
    struct.pack_into("<I", image, 20, 152)
    command = 32
    struct.pack_into("<II", image, command, 0x19, 152)
    struct.pack_into("<I", image, command + 64, 1)
    section = command + 72
    image[section:section + 16] = b"__text" + b"\0" * 10
    image[section + 16:section + 32] = b"__TEXT" + b"\0" * 10
    struct.pack_into("<Q", image, section + 40, code_size)
    struct.pack_into("<I", image, section + 48, 0x200)
    struct.pack_into("<I", image, section + 64, 0x80000400)
    image[0x200:0x200 + len(code)] = code
    return bytes(image)


def _minimal_fat_macho(cputypes=(0x01000007,)):
    image = bytearray(0x100 + len(cputypes) * 0x400)
    image[:4] = b"\xca\xfe\xba\xbe"
    struct.pack_into(">I", image, 4, len(cputypes))
    for i, cputype in enumerate(cputypes):
        thin = _minimal_macho(cputype)
        offset = 0x100 + i * 0x400
        struct.pack_into(">IIIII", image, 8 + i * 20, cputype, 3, offset, len(thin), 8)
        image[offset:offset + len(thin)] = thin
    return bytes(image)


def _mac_app(tmp, electron=False):
    tmp = os.path.realpath(tmp)
    app = os.path.join(tmp, "Antigravity.app")
    contents = os.path.join(app, "Contents")
    main = os.path.join(contents, "MacOS", "Antigravity")
    signature = os.path.join(contents, "_CodeSignature", "CodeResources")
    language_server = os.path.join(contents, "Resources", "bin", "language_server")
    main_js = os.path.join(contents, "Resources", "app", "out", "main.js")
    for path in (main, signature, language_server, main_js):
        os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(os.path.join(contents, "Info.plist"), "wb") as f:
        plistlib.dump({"CFBundleExecutable": "Antigravity"}, f)
    _write(main, b"vendor-main-signature")
    _write(signature, b"vendor-resource-envelope")
    _write(language_server, _minimal_macho())
    _write(main_js, b"original-js")
    if electron:
        framework = os.path.join(contents, "Frameworks", "Electron Framework.framework", "Electron Framework")
        os.makedirs(os.path.dirname(framework))
        _write(framework, b"vendor-framework-signature")
    return app, main, signature, language_server, main_js


def _build_go_pclntab(funcs, text_start, arch="x64"):
    """Build a valid Go 1.20+ pcHeader + funcnametab + ftab for [(name, entryoff, size), ...]."""
    min_lc = 1 if arch == "x64" else 4
    fntab = bytearray()
    name_offs = []
    for name, _, _ in funcs:
        name_offs.append(len(fntab))
        fntab.extend(name.encode("utf-8") + b"\0")
    fn_off = 72
    cu_off = fn_off + len(fntab)
    pcln_off = (cu_off + 7) & ~7
    nfunc = len(funcs)
    ftab = bytearray()
    func_structs = bytearray()
    func_base = (nfunc + 1) * 8
    for idx, (_, entryoff, _) in enumerate(funcs):
        funcoff = func_base + idx * 8
        ftab.extend(struct.pack("<II", entryoff, funcoff))
        func_structs.extend(struct.pack("<Ii", entryoff, name_offs[idx]))
    max_entryoff = funcs[-1][1] + funcs[-1][2]
    ftab.extend(struct.pack("<II", max_entryoff, 0))
    header = (
        b"\xf1\xff\xff\xff\x00\x00"
        + bytes((min_lc, 8))
        + struct.pack("<8Q", nfunc, 0, text_start, fn_off, cu_off, cu_off, cu_off, pcln_off)
    )
    return bytes(header + fntab + b"\0" * (pcln_off - cu_off) + ftab + func_structs), max_entryoff


def _assemble_go_funcs(specs, arch="x64"):
    """Lay out functions sequentially at 16-byte alignment; callbacks receive {name: entryoff}."""
    pad_unit = b"\xcc" if arch == "x64" else struct.pack("<I", 0xD503201F)
    offsets = {}
    cursor = 0
    sizes = []
    for name, body in specs:
        offsets[name] = cursor
        raw = body(offsets, cursor) if callable(body) else body
        size = max(16, (len(raw) + 15) & ~15)
        sizes.append(size)
        cursor += size
    code = bytearray()
    meta = []
    for (name, body), size in zip(specs, sizes):
        entryoff = offsets[name]
        raw = body(offsets, entryoff) if callable(body) else body
        rem = size - len(raw)
        padding = pad_unit * (rem // len(pad_unit)) + b"\x00" * (rem % len(pad_unit))
        code.extend(raw + padding)
        meta.append((name, entryoff, size))
    return bytes(code), meta


def _minimal_go_binary(fmt, arch, func_specs, text_start_mode="header", extra_text_prefix=b""):
    """Build a minimal valid PE, ELF, or Mach-O Go binary with pclntab metadata."""
    code_body, meta = _assemble_go_funcs(func_specs, arch=arch)
    prefix_len = (len(extra_text_prefix) + 15) & ~15
    code = extra_text_prefix + b"\0" * (prefix_len - len(extra_text_prefix)) + code_body

    if fmt == "pe":
        machine = 0x8664 if arch == "x64" else 0xAA64
        image_base = 0x140000000
        text_rva, text_foff = 0x1000, 0x200
        text_va = image_base + text_rva + prefix_len
        pcln_bytes, max_eoff = _build_go_pclntab(
            meta, text_va if text_start_mode == "header" else 0, arch=arch
        )
        text_raw = (len(code) + 0x1FF) & ~0x1FF
        pcln_foff = text_foff + text_raw
        pcln_rva = text_rva + ((text_raw + 0xFFF) & ~0xFFF)
        pcln_raw = (len(pcln_bytes) + 0x1FF) & ~0x1FF
        mod_bytes = (
            struct.pack("<4Q", image_base + pcln_rva, 0, text_va, text_va + max_eoff)
            if text_start_mode == "moduledata"
            else b""
        )
        mod_foff = pcln_foff + pcln_raw
        mod_rva = pcln_rva + ((pcln_raw + 0xFFF) & ~0xFFF)
        mod_raw = (len(mod_bytes) + 0x1FF) & ~0x1FF if mod_bytes else 0
        sections = [
            (b".text\0\0\0", len(code), text_rva, text_raw, text_foff, 0x60000020),
            (b".rdata\0\0", len(pcln_bytes), pcln_rva, pcln_raw, pcln_foff, 0x40000040),
        ]
        if mod_bytes:
            sections.append((b".noptrda", len(mod_bytes), mod_rva, mod_raw, mod_foff, 0xC0000040))
        total = max(0x400, mod_foff + mod_raw) + 0x20
        image = bytearray(total)
        image[:2] = b"MZ"
        struct.pack_into("<I", image, 0x3C, 0x80)
        image[0x80:0x84] = b"PE\0\0"
        opt_size = 0x70
        struct.pack_into("<HHIIIHH", image, 0x84, machine, len(sections), 0, 0, 0, opt_size, 0)
        struct.pack_into("<H", image, 0x98, 0x20B)
        struct.pack_into("<Q", image, 0x98 + 24, image_base)
        sec_table = 0x98 + opt_size
        for i, (name, vsz, rva, rsz, roff, chars) in enumerate(sections):
            off = sec_table + i * 40
            image[off:off + 8] = name
            struct.pack_into("<4I", image, off + 8, vsz, rva, rsz, roff)
            struct.pack_into("<I", image, off + 36, chars)
        image[text_foff:text_foff + len(code)] = code
        image[pcln_foff:pcln_foff + len(pcln_bytes)] = pcln_bytes
        if mod_bytes:
            image[mod_foff:mod_foff + len(mod_bytes)] = mod_bytes
        return bytearray(image)

    if fmt == "elf":
        machine = 0x3E if arch == "x64" else 0xB7
        rel_type = 8 if arch == "x64" else 1027
        text_foff = 0x1000
        text_va = 0x1000 + prefix_len
        pcln_bytes, max_eoff = _build_go_pclntab(
            meta, text_va if text_start_mode == "header" else 0, arch=arch
        )
        pcln_foff = (text_foff + len(code) + 0xFFF) & ~0xFFF
        pcln_va = pcln_foff
        mod_foff = (pcln_foff + len(pcln_bytes) + 0xFFF) & ~0xFFF
        mod_va = mod_foff
        mod_size = 0x40
        rela_foff = mod_foff + mod_size
        rela_va = rela_foff
        rela_bytes = bytearray()
        mod_bytes = bytearray(mod_size)
        if text_start_mode == "pie_rela":
            for slot_off, target in ((0, pcln_va), (0x10, text_va), (0x18, text_va + max_eoff)):
                rela_bytes.extend(struct.pack("<QQq", mod_va + slot_off, rel_type, target))
        elif text_start_mode == "moduledata":
            struct.pack_into("<Q", mod_bytes, 0, pcln_va)
            struct.pack_into("<QQ", mod_bytes, 0x10, text_va, text_va + max_eoff)
        shstr_foff = (rela_foff + len(rela_bytes) + 15) & ~15
        sec_defs = [
            ("", 0, 0, 0, 0, 0),
            (".text", 1, 6, 0x1000, text_foff, len(code)),
            (".lrodata", 1, 2, pcln_va, pcln_foff, len(pcln_bytes)),
            (".go.module", 1, 3, mod_va, mod_foff, mod_size),
        ]
        if rela_bytes:
            sec_defs.append((".rela.dyn", 4, 2, rela_va, rela_foff, len(rela_bytes)))
        shstr = bytearray(b"\0")
        name_map = {"": 0}
        for sname, *_ in sec_defs[1:]:
            name_map[sname] = len(shstr)
            shstr.extend(sname.encode() + b"\0")
        shstr_idx = len(sec_defs)
        name_map[".shstrtab"] = len(shstr)
        shstr.extend(b".shstrtab\0")
        sec_defs.append((".shstrtab", 3, 0, 0, shstr_foff, len(shstr)))
        shoff = (shstr_foff + len(shstr) + 15) & ~15
        total = shoff + len(sec_defs) * 64 + 0x20
        image = bytearray(total)
        image[:6] = b"\x7fELF\x02\x01"
        struct.pack_into("<H", image, 18, machine)
        ph_count = 2
        struct.pack_into("<QQ", image, 32, 64, shoff)
        struct.pack_into("<5H", image, 54, 56, ph_count, 64, len(sec_defs), shstr_idx)
        # PT_LOAD 0: executable .text
        struct.pack_into("<IIQQQQQQ", image, 64, 1, 5, text_foff, 0x1000, 0x1000, len(code), len(code), 0x1000)
        # PT_LOAD 1: data/rodata covering pclntab + .go.module + .rela.dyn
        data_sz = shstr_foff - pcln_foff
        struct.pack_into("<IIQQQQQQ", image, 64 + 56, 1, 6, pcln_foff, pcln_va, pcln_va, data_sz, data_sz, 0x1000)
        image[text_foff:text_foff + len(code)] = code
        image[pcln_foff:pcln_foff + len(pcln_bytes)] = pcln_bytes
        image[mod_foff:mod_foff + len(mod_bytes)] = mod_bytes
        if rela_bytes:
            image[rela_foff:rela_foff + len(rela_bytes)] = rela_bytes
        image[shstr_foff:shstr_foff + len(shstr)] = shstr
        for i, (sname, stype, sflags, sva, sfoff, ssz) in enumerate(sec_defs):
            struct.pack_into("<IIQQQQ", image, shoff + i * 64, name_map[sname], stype, sflags, sva, sfoff, ssz)
        return bytearray(image)

    if fmt == "macho":
        cputype = 0x01000007 if arch == "x64" else 0x0100000C
        base_vm = 0x100000000
        text_foff = 0x400
        text_va = base_vm + text_foff + prefix_len
        pcln_bytes, max_eoff = _build_go_pclntab(
            meta, text_va if text_start_mode == "header" else 0, arch=arch
        )
        pcln_foff = (text_foff + len(code) + 0xFF) & ~0xFF
        pcln_va = base_vm + pcln_foff
        mod_foff = (pcln_foff + len(pcln_bytes) + 0xFF) & ~0xFF
        mod_va = base_vm + mod_foff
        mod_bytes = bytearray(0x40)
        if text_start_mode == "chained":
            # DYLD_CHAINED_PTR_64_OFFSET: bind=0, next=1, target = offset from __TEXT vmaddr
            def _chained_off(va):
                return ((va - base_vm) & 0xFFFFFFFFF) | (1 << 51)
            struct.pack_into(
                "<4Q",
                mod_bytes,
                0,
                _chained_off(pcln_va),
                0,
                _chained_off(text_va),
                _chained_off(text_va + max_eoff),
            )
        elif text_start_mode == "moduledata":
            struct.pack_into("<4Q", mod_bytes, 0, pcln_va, 0, text_va, text_va + max_eoff)
        total = max(0x1000, mod_foff + len(mod_bytes) + 0x20)
        image = bytearray(total)
        image[:4] = b"\xcf\xfa\xed\xfe"
        nsects = 3 if text_start_mode != "anchor" else 2
        cmd_size = 72 + nsects * 80
        struct.pack_into("<I", image, 4, cputype)
        struct.pack_into("<II", image, 16, 1, cmd_size)
        pos = 32
        struct.pack_into("<II", image, pos, 0x19, cmd_size)
        image[pos + 8:pos + 14] = b"__TEXT"
        struct.pack_into("<QQQQIII", image, pos + 24, base_vm, total, 0, total, 7, 5, nsects)
        sec_specs = [
            (b"__text", b"__TEXT", base_vm + text_foff, len(code), text_foff, 0x80000400),
            (b"__gopclntab", b"__TEXT", pcln_va, len(pcln_bytes), pcln_foff, 0),
        ]
        if nsects == 3:
            sec_specs.append((b"__go_module", b"__DATA", mod_va, len(mod_bytes), mod_foff, 0))
        for i, (sname, segname, sva, ssz, sfoff, sflags) in enumerate(sec_specs):
            spos = pos + 72 + i * 80
            image[spos:spos + len(sname)] = sname
            image[spos + 16:spos + 16 + len(segname)] = segname
            struct.pack_into("<QQ", image, spos + 32, sva, ssz)
            struct.pack_into("<I", image, spos + 48, sfoff)
            struct.pack_into("<I", image, spos + 64, sflags)
        image[text_foff:text_foff + len(code)] = code
        image[pcln_foff:pcln_foff + len(pcln_bytes)] = pcln_bytes
        if nsects == 3:
            image[mod_foff:mod_foff + len(mod_bytes)] = mod_bytes
        return bytearray(image)
    raise ValueError(fmt)


def _x64_getter(field_offset=8):
    if field_offset == 0:
        return b"\x48\x85\xc0\x74\x04\x0f\xb6\x00\xc3\x31\xc0\xc3"
    if field_offset <= 127:
        return b"\x48\x85\xc0\x74\x05\x0f\xb6\x40" + bytes((field_offset,)) + b"\xc3\x31\xc0\xc3"
    return b"\x48\x85\xc0\x74\x08\x0f\xb6\x80" + struct.pack("<i", field_offset) + b"\xc3\x31\xc0\xc3"


def _arm64_getter(field_offset=8):
    return struct.pack("<IIII", 0xB4000040, 0x39400000 | (field_offset << 10), 0xD65F03C0, 0xD65F03C0)


def _x64_cli_handler(reg=1, field_offset=8, extra_gap=b"\x48\x89\xc8", mid_nop=b""):
    def build(offsets, entryoff):
        inelig_off = offsets["google3/third_party/jetski/cli/backend/backend.IneligibilityFromResult"]
        low = reg & 7
        nil_chk = bytes((0x48 if reg < 8 else 0x4D, 0x85, 0xC0 | (low << 3) | low))
        rex_b = b"\x41" if reg >= 8 else b""
        sib = b"\x24" if low == 4 else b""
        if field_offset == 0 and low != 5:
            cmp_insn = rex_b + bytes((0x80, 0x38 | low)) + sib + b"\x00"
        elif field_offset <= 127:
            cmp_insn = rex_b + bytes((0x80, 0x78 | low)) + sib + bytes((field_offset, 0))
        else:
            cmp_insn = rex_b + bytes((0x80, 0xB8 | low)) + sib + struct.pack("<i", field_offset) + b"\x00"
        body_after_call = b"\x48\x8b\x0c\x24\x48\x89\x8c\x24\xa8\x00\x00\x00"
        prologue = b"\x49\x3b\x66\x10\x90\x90"
        tail_from_jne = len(extra_gap) + 5 + len(body_after_call)
        je_rel = len(cmp_insn) + len(mid_nop) + 6 + tail_from_jne
        jne_rel = tail_from_jne
        prefix = (
            prologue
            + nil_chk
            + b"\x0f\x84" + struct.pack("<i", je_rel)
            + cmp_insn
            + mid_nop
            + b"\x0f\x85" + struct.pack("<i", jne_rel)
            + extra_gap
        )
        call_pos = entryoff + len(prefix)
        call_rel = inelig_off - (call_pos + 5)
        return prefix + b"\xe8" + struct.pack("<i", call_rel) + body_after_call + b"\xc9\xc3"
    return build


def _arm64_cli_handler(x_base=0, w_val=2, field_offset=8, use_cbnz=False, gap_insns=()):
    def build(offsets, entryoff):
        inelig_off = offsets["google3/third_party/jetski/cli/backend/backend.IneligibilityFromResult"]
        insns = [0xF9400B90, 0xB50000E1]  # Go stack-split prologue + cbnz x1
        body_insns = [0xF90053E0, 0xF9002FE1]
        nil_idx = len(insns)
        br_idx = nil_idx + 2
        bl_idx = br_idx + 1 + len(gap_insns)
        target_idx = bl_idx + 1 + len(body_insns)
        insns.append(0xB4000000 | (((target_idx - nil_idx) & 0x7FFFF) << 5) | x_base)
        insns.append(0x39400000 | (field_offset << 10) | (x_base << 5) | w_val)
        if use_cbnz:
            insns.append(0x35000000 | (((target_idx - br_idx) & 0x7FFFF) << 5) | w_val)
        else:
            insns.append(0x37000000 | (((target_idx - br_idx) & 0x3FFF) << 5) | w_val)
        insns.extend(gap_insns)
        bl_rel = (inelig_off - (entryoff + bl_idx * 4)) // 4
        insns.append(0x94000000 | (bl_rel & 0x03FFFFFF))
        insns.extend(body_insns)
        insns.append(0xD65F03C0)
        return struct.pack(f"<{len(insns)}I", *insns)
    return build


def _x64_validator(
    reg=0, field_offset=8, near_je=False, mid_nop=b"", post_je_nop=b"", stack_slot=0x90, prefix_41=False
):
    def build(offsets, entryoff):
        onboard = offsets.get("google3/third_party/jetski/language_server/auth_client/authclient.ValidateAndOnboardAccount")
        prologue = b"\x49\x3b\x66\x10" + b"\x90" * 16
        # Include an unrelated cmp before ValidateAndOnboardAccount to verify call narrowing.
        if onboard is not None:
            pre = prologue + b"\x80\x7b\x08\x00\x74\x04\x90\x90\x90\x90"
            call_rel = onboard - (entryoff + len(pre) + 5)
            pre += b"\xe8" + struct.pack("<i", call_rel)
        else:
            pre = prologue
        if prefix_41:
            pre += b"\x48\x83\xc1\x41"  # Ends with 0x41 before non-REX cmp [rax+8], 0
        else:
            pre += b"\x48\x8b\x44\x24\x40"  # Ends with 0x40 (real agy 1.5.30 bytes)
        low = reg & 7
        rex_b = b"\x41" if reg >= 8 else b""
        sib = b"\x24" if low == 4 else b""
        if field_offset == 0 and low != 5:
            cmp_insn = rex_b + bytes((0x80, 0x38 | low)) + sib + b"\x00"
        elif field_offset <= 127:
            cmp_insn = rex_b + bytes((0x80, 0x78 | low)) + sib + bytes((field_offset, 0))
        else:
            cmp_insn = rex_b + bytes((0x80, 0xB8 | low)) + sib + struct.pack("<i", field_offset) + b"\x00"
        store_rex = 0x49 if reg >= 8 else 0x48
        store_sib = b"\x24" if low == 4 else b""
        store = (
            post_je_nop
            + b"\x48\x8b\x94\x24" + struct.pack("<i", stack_slot)
            + bytes((store_rex, 0x89, 0x50 | low)) + store_sib + b"\x60"
        )
        je_insn = (b"\x0f\x84" + struct.pack("<i", len(store))) if near_je else bytes((0x74, len(store)))
        return pre + cmp_insn + mid_nop + je_insn + store + b"\xc9\xc3"
    return build


def _arm64_validator(x_base=0, w_val=3, field_offset=8, use_cbz=False):
    def build(offsets, entryoff):
        onboard = offsets.get("google3/third_party/jetski/language_server/auth_client/authclient.ValidateAndOnboardAccount")
        insns = [0xF9400B90, 0xD503201F]
        if onboard is not None:
            bl_rel = (onboard - (entryoff + len(insns) * 4)) // 4
            insns.append(0x94000000 | (bl_rel & 0x03FFFFFF))
        insns.append(0x39400000 | (field_offset << 10) | (x_base << 5) | w_val)
        if use_cbz:
            insns.append(0x34000060 | w_val)  # cbz w_val, +3 insns
        else:
            insns.append(0x36000060 | w_val)  # tbz w_val, #0, +3 insns
        # stp x3, x4, [x_base, #0x60] (token attachment into AuthResult struct)
        insns.extend([0xA94813E3, 0xA9061003 | (x_base << 5), 0xD65F03C0])
        return struct.pack(f"<{len(insns)}I", *insns)
    return build


def _shared_go_specs(arch="x64", field_offset=8):
    getter = _x64_getter(field_offset) if arch == "x64" else _arm64_getter(field_offset)
    stub = b"\x49\x3b\x66\x10\xc3" if arch == "x64" else struct.pack("<II", 0xF9400B90, 0xD65F03C0)
    cli_fn = _x64_cli_handler(field_offset=field_offset) if arch == "x64" else _arm64_cli_handler(field_offset=field_offset)
    val_fn = _x64_validator(field_offset=field_offset) if arch == "x64" else _arm64_validator(field_offset=field_offset)
    # Include an unrelated caller of IneligibilityFromResult to verify scoping to handleAuthResult*.
    return [
        ("google3/third_party/jetski/language_server_pb/language_server_go_proto.(*AuthResult).GetHasValidAuth", getter),
        ("google3/third_party/jetski/language_server/auth_client/authclient.ValidateAndOnboardAccount", stub),
        ("google3/third_party/jetski/language_server/auth_client/authclient.(*PersonalAuthValidator).Validate", val_fn),
        ("google3/third_party/jetski/cli/backend/backend.IneligibilityFromResult", stub),
        ("google3/third_party/jetski/cli/backend/backend.(*ServerBackend).checkConsumerPlanEligibility", cli_fn),
        ("google3/third_party/jetski/cli/backend/backend.(*ServerBackend).handleAuthResult.func1", cli_fn),
        ("runtime.largePaddingFunc", (b"\x49\x3b\x66\x10" + b"\x90" * 140) if arch == "x64" else struct.pack("<36I", 0xF9400B90, *([0xD503201F] * 35))),
    ]


# Independent real-build byte sequences captured from official Antigravity releases.
REAL_GET_HAS_VALID_AUTH_X64 = bytes.fromhex("4885c074050fb64008c331c0c3")
REAL_GET_HAS_VALID_AUTH_ARM64 = bytes.fromhex("400000b400204039c0035fd6c0035fd6")
REAL_MANAGER_1_5_30_X64 = bytes.fromhex(
    # Linux x64 language_server & agy 1.5.30 PersonalAuthValidator.Validate ([rsp+0x90] disp32)
    "488b442440807808007414488b94249000000048895060488b4c2448c9c3"
)
REAL_MANAGER_2_38_X64 = bytes.fromhex(
    # Windows x64 Manager 2.38.0 ([rsp+0x78] disp8)
    "807808007409488b54247848895060c9c3"
)
REAL_EXTENSION_1_5_28_X64 = bytes.fromhex(
    # Windows x64 Extension 1.14.0 / agy 1.5.28 ([rsp+0x70] disp8)
    "807808007409488b54247048895060c9c3"
)
REAL_MANAGER_ARM64 = bytes.fromhex(
    # Windows ARM64 Manager 2.38.0 & macOS ARM64 Extension 1.5.28
    "0320403963000036e31348a9031006a9c0035fd6"
)


class SignatureAndFormatTests(unittest.TestCase):
    def test_go_symbol_gates_across_formats_arches_and_compiler_variations(self):
        # Independent real-build machine-code fixtures (no production encoder reuse).
        stub_x64 = b"\x49\x3b\x66\x10\xc3"
        stub_arm = struct.pack("<II", 0xF9400B90, 0xD65F03C0)
        real_val_cases = (
            ("x64_mgr_latest_rsp90", "elf", "x64", REAL_GET_HAS_VALID_AUTH_X64, REAL_MANAGER_1_5_30_X64, b"\xc6\x40\x08\x01\x90\x90"),
            ("x64_mgr_2.38_rsp78", "pe", "x64", REAL_GET_HAS_VALID_AUTH_X64, REAL_MANAGER_2_38_X64, b"\xc6\x40\x08\x01\x90\x90"),
            ("x64_ext_1.5.28_rsp70", "pe", "x64", REAL_GET_HAS_VALID_AUTH_X64, REAL_EXTENSION_1_5_28_X64, b"\xc6\x40\x08\x01\x90\x90"),
            ("arm64_mgr_ext", "macho", "arm64", REAL_GET_HAS_VALID_AUTH_ARM64, REAL_MANAGER_ARM64, bytes.fromhex("2300805203200039")),
        )
        for label, fmt, arch, getter_bytes, val_bytes, expected_fix in real_val_cases:
            with self.subTest(real_validator=label):
                raw = _minimal_go_binary(fmt, arch, [
                    ("google3/third_party/jetski/language_server_pb/language_server_go_proto.(*AuthResult).GetHasValidAuth", getter_bytes),
                    ("google3/third_party/jetski/language_server/auth_client/authclient.(*PersonalAuthValidator).Validate", val_bytes),
                ])
                for gate in (manager.MANAGER_GATE, manager.EXTENSION_GATE):
                    state, off, match = gate.resolve(raw, arch=arch)
                    self.assertEqual((state, match.fix), ("unpatched", expected_fix))
                    patched = bytearray(raw)
                    patched[off:off + len(match.fix)] = match.fix
                    self.assertEqual(gate.resolve(patched, arch=arch), ("patched", off, match))

        # Cross-format + textStart recovery matrix (PE header, ELF PIE .rela.dyn, Mach-O header/chained/anchor).
        format_cases = (
            ("pe", "x64", "header"),
            ("pe", "arm64", "header"),
            ("elf", "x64", "pie_rela"),
            ("elf", "arm64", "pie_rela"),
            ("macho", "arm64", "header"),
            ("macho", "arm64", "chained"),
            ("macho", "x64", "anchor"),
            ("macho", "arm64", "anchor"),
        )
        for fmt, arch, mode in format_cases:
            with self.subTest(fmt=fmt, arch=arch, mode=mode):
                raw = _minimal_go_binary(fmt, arch, _shared_go_specs(arch), text_start_mode=mode)
                for gate in (manager.CLI_GATE, manager.MANAGER_GATE, manager.EXTENSION_GATE):
                    state, off, match = gate.resolve(raw, arch=arch)
                    self.assertEqual(state, "unpatched")
                    patched = bytearray(raw)
                    patched[off:off + len(match.fix)] = match.fix
                    self.assertEqual(gate.resolve(patched, arch=arch), ("patched", off, match))

        # Compiler variation resilience: different registers, shifted field offsets, alignment NOPs, near/short jumps.
        cli_x64_variants = (
            ("rax_1.2", _x64_cli_handler(reg=0, extra_gap=b""), 8, b"\x48\x85\xc0\x90"),
            ("rcx_1.5", _x64_cli_handler(reg=1, extra_gap=b"\x48\x89\xc8"), 8, b"\x48\x85\xc9\x90"),
            ("r8_rex", _x64_cli_handler(reg=8, extra_gap=b"\x4c\x89\xc0"), 8, b"\x4d\x85\xc0\x90\x90"),
            ("r12_sib", _x64_cli_handler(reg=12, extra_gap=b"\x4c\x89\xe0"), 8, b"\x4d\x85\xe4\x90\x90\x90"),
            ("jcc_nop", _x64_cli_handler(reg=1, mid_nop=b"\x0f\x1f\x40\x00"), 8, b"\x48\x85\xc9\x90"),
            ("trailing_single_nops", _x64_cli_handler(reg=1, mid_nop=b"\x90" * 3), 8, b"\x48\x85\xc9\x90"),
            ("shifted_field_0x18", _x64_cli_handler(reg=3, field_offset=0x18), 0x18, b"\x48\x85\xdb\x90"),
            ("shifted_field_0x120", _x64_cli_handler(reg=1, field_offset=0x120), 0x120, b"\x48\x85\xc9\x90\x90\x90\x90"),
        )
        for label, handler_fn, field_off, expected_fix in cli_x64_variants:
            with self.subTest(cli_x64=label):
                raw = _minimal_go_binary("elf", "x64", [
                    ("google3/third_party/jetski/language_server_pb/language_server_go_proto.(*AuthResult).GetHasValidAuth", _x64_getter(field_off)),
                    ("google3/third_party/jetski/cli/backend/backend.IneligibilityFromResult", stub_x64),
                    ("google3/third_party/jetski/cli/backend/backend.(*ServerBackend).handleAuthResult", handler_fn),
                ], text_start_mode="pie_rela")
                state, off, match = manager.CLI_GATE.resolve(raw, arch="x64")
                self.assertEqual((state, match.fix), ("unpatched", expected_fix))
                patched = bytearray(raw)
                patched[off:off + len(match.fix)] = match.fix
                self.assertEqual(manager.CLI_GATE.resolve(patched, arch="x64"), ("patched", off, match))

        val_x64_variants = (
            ("rax_short_stack90", _x64_validator(reg=0, stack_slot=0x90), 8, b"\xc6\x40\x08\x01\x90\x90"),
            ("rax_short_post_nops", _x64_validator(reg=0, post_je_nop=b"\x90" * 4), 8, b"\xc6\x40\x08\x01\x90\x90"),
            ("rcx_near_je", _x64_validator(reg=1, near_je=True), 8, b"\xc6\x41\x08\x01\x66\x90\x66\x90\x66\x90"),
            ("r8_rex", _x64_validator(reg=8), 8, b"\x41\xc6\x40\x08\x01\x90\x90"),
            ("prefix_41_boundary", _x64_validator(reg=0, prefix_41=True), 8, b"\xc6\x40\x08\x01\x90\x90"),
            ("jcc_mid_nop", _x64_validator(reg=0, mid_nop=b"\x0f\x1f\x40\x00"), 8, b"\xc6\x40\x08\x01\x0f\x1f\x40\x00\x90\x90"),
            ("shifted_0x18", _x64_validator(reg=0, field_offset=0x18), 0x18, b"\xc6\x40\x18\x01\x90\x90"),
        )
        for label, val_fn, field_off, expected_fix in val_x64_variants:
            with self.subTest(val_x64=label):
                raw = _minimal_go_binary("pe", "x64", [
                    ("google3/third_party/jetski/language_server_pb/language_server_go_proto.(*AuthResult).GetHasValidAuth", _x64_getter(field_off)),
                    ("google3/third_party/jetski/language_server/auth_client/authclient.ValidateAndOnboardAccount", stub_x64),
                    ("google3/third_party/jetski/language_server/auth_client/authclient.(*PersonalAuthValidator).Validate", val_fn),
                ])
                state, off, match = manager.MANAGER_GATE.resolve(raw, arch="x64")
                self.assertEqual((state, match.fix), ("unpatched", expected_fix))
                patched = bytearray(raw)
                patched[off:off + len(match.fix)] = match.fix
                self.assertEqual(manager.MANAGER_GATE.resolve(patched, arch="x64"), ("patched", off, match))

        arm64_variants = (
            ("cli_w1_tbnz", manager.CLI_GATE, _arm64_cli_handler(x_base=0, w_val=1), 8, struct.pack("<I", 0x52800021)),
            ("cli_x8_w5_cbnz_gap", manager.CLI_GATE, _arm64_cli_handler(x_base=8, w_val=5, use_cbnz=True, gap_insns=(0xAA0803E0,)), 8, struct.pack("<I", 0x52800025)),
            ("cli_shifted_0x18", manager.CLI_GATE, _arm64_cli_handler(x_base=2, w_val=4, field_offset=0x18), 0x18, struct.pack("<I", 0x52800024)),
            ("val_w3_tbz", manager.MANAGER_GATE, _arm64_validator(x_base=0, w_val=3), 8, struct.pack("<II", 0x52800023, 0x39002003)),
            ("val_x2_w9_cbz_0x18", manager.MANAGER_GATE, _arm64_validator(x_base=2, w_val=9, field_offset=0x18, use_cbz=True), 0x18, struct.pack("<II", 0x52800029, 0x39006049)),
        )
        for label, gate, fn_body, field_off, expected_fix in arm64_variants:
            with self.subTest(arm64=label):
                specs = [
                    ("google3/third_party/jetski/language_server_pb/language_server_go_proto.(*AuthResult).GetHasValidAuth", _arm64_getter(field_off)),
                ]
                if gate is manager.CLI_GATE:
                    specs += [
                        ("google3/third_party/jetski/cli/backend/backend.IneligibilityFromResult", stub_arm),
                        ("google3/third_party/jetski/cli/backend/backend.(*ServerBackend).handleAuthResult.func1", fn_body),
                    ]
                else:
                    specs += [
                        ("google3/third_party/jetski/language_server/auth_client/authclient.ValidateAndOnboardAccount", stub_arm),
                        ("google3/third_party/jetski/language_server/auth_client/authclient.(*PersonalAuthValidator).Validate", fn_body),
                    ]
                raw = _minimal_go_binary("macho", "arm64", specs)
                state, off, match = gate.resolve(raw, arch="arm64")
                self.assertEqual((state, match.fix), ("unpatched", expected_fix))
                patched = bytearray(raw)
                patched[off:off + len(match.fix)] = match.fix
                self.assertEqual(gate.resolve(patched, arch="arm64"), ("patched", off, match))

        # Desktop token gate regression preserved
        token = bytes.fromhex("c39400d0 63c83d91 a40380d2 e39306a9 e0230191 e10740b2 e20301aa 4791ac97 e18303a9")
        tgate = manager.DESKTOP_TOKEN_GATE_ARM64
        self.assertEqual(tgate.find(token)[0], "unpatched")
        self.assertEqual(tgate.find(token[:8] + tgate.fix + token[12:])[0], "patched")
        with self.assertRaises(manager.SignatureAmbiguous):
            tgate.find(token + token)

        # Safety rejections:
        # 1) Immediate operand bytes inside movabs rdx, imm64 must NOT match as cmp+je.
        movabs_trap = bytes.fromhex("48ba807808007406909090909090c3")
        raw_trap = _minimal_go_binary("elf", "x64", [
            ("google3/third_party/jetski/language_server_pb/language_server_go_proto.(*AuthResult).GetHasValidAuth", REAL_GET_HAS_VALID_AUTH_X64),
            ("google3/third_party/jetski/language_server/auth_client/authclient.(*PersonalAuthValidator).Validate", movabs_trap),
        ])
        with self.assertRaises(manager.SignatureNotFound):
            manager.MANAGER_GATE.resolve(raw_trap, arch="x64")

        # 2) Unrecognized x64 opcode inside target function fails closed.
        raw_unknown_op = _minimal_go_binary("elf", "x64", [
            ("google3/third_party/jetski/language_server_pb/language_server_go_proto.(*AuthResult).GetHasValidAuth", REAL_GET_HAS_VALID_AUTH_X64),
            ("google3/third_party/jetski/language_server/auth_client/authclient.(*PersonalAuthValidator).Validate", b"\x06" + REAL_MANAGER_1_5_30_X64),
        ])
        with self.assertRaises(manager.SignatureNotFound):
            manager.MANAGER_GATE.resolve(raw_unknown_op, arch="x64")

        # 3) Missing AuthResult.GetHasValidAuth fails closed instead of guessing offset 8.
        raw_no_getter = _minimal_go_binary("pe", "x64", [
            ("google3/third_party/jetski/language_server/auth_client/authclient.(*PersonalAuthValidator).Validate", REAL_MANAGER_2_38_X64),
        ])
        with self.assertRaises(manager.SignatureNotFound):
            manager.MANAGER_GATE.resolve(raw_no_getter, arch="x64")

        # 4) ARM64 aliased base/destination register (ldrb w0,[x0,#8]) must be rejected for Validator & CLI.
        aliased_val = struct.pack("<5I", 0x39402000, 0x36000060, 0xA94813E3, 0xA9061003, 0xD65F03C0)
        raw_aliased_val = _minimal_go_binary("macho", "arm64", [
            ("google3/third_party/jetski/language_server_pb/language_server_go_proto.(*AuthResult).GetHasValidAuth", REAL_GET_HAS_VALID_AUTH_ARM64),
            ("google3/third_party/jetski/language_server/auth_client/authclient.(*PersonalAuthValidator).Validate", aliased_val),
        ])
        with self.assertRaises(manager.SignatureNotFound):
            manager.MANAGER_GATE.resolve(raw_aliased_val, arch="arm64")

        raw_aliased_cli = _minimal_go_binary("macho", "arm64", [
            ("google3/third_party/jetski/language_server_pb/language_server_go_proto.(*AuthResult).GetHasValidAuth", REAL_GET_HAS_VALID_AUTH_ARM64),
            ("google3/third_party/jetski/cli/backend/backend.IneligibilityFromResult", stub_arm),
            ("google3/third_party/jetski/cli/backend/backend.(*ServerBackend).handleAuthResult.func1", _arm64_cli_handler(x_base=0, w_val=0)),
        ])
        with self.assertRaises(manager.SignatureNotFound):
            manager.CLI_GATE.resolve(raw_aliased_cli, arch="arm64")

        # 5) Unrelated boolean checks in Validate without struct-field attachment must be rejected.
        unrelated_x64 = bytes.fromhex("807b08007405b807000000c3")  # cmp byte [rbx+8],0 ; je +5 ; mov eax,7 ; ret
        raw_unrelated_x64 = _minimal_go_binary("elf", "x64", [
            ("google3/third_party/jetski/language_server_pb/language_server_go_proto.(*AuthResult).GetHasValidAuth", REAL_GET_HAS_VALID_AUTH_X64),
            ("google3/third_party/jetski/language_server/auth_client/authclient.(*PersonalAuthValidator).Validate", unrelated_x64),
        ])
        with self.assertRaises(manager.SignatureNotFound):
            manager.MANAGER_GATE.resolve(raw_unrelated_x64, arch="x64")

        unrelated_arm64 = struct.pack("<4I", 0x39402023, 0x36000043, 0x528000E0, 0xD65F03C0)  # ldrb w3,[x1,#8]; tbz w3; mov w0,#7; ret
        raw_unrelated_arm64 = _minimal_go_binary("macho", "arm64", [
            ("google3/third_party/jetski/language_server_pb/language_server_go_proto.(*AuthResult).GetHasValidAuth", REAL_GET_HAS_VALID_AUTH_ARM64),
            ("google3/third_party/jetski/language_server/auth_client/authclient.(*PersonalAuthValidator).Validate", unrelated_arm64),
        ])
        with self.assertRaises(manager.SignatureNotFound):
            manager.MANAGER_GATE.resolve(raw_unrelated_arm64, arch="arm64")

        # 6) Mismatched ARM64 branch register, mismatched x64 CLI jump targets, and missing pclntab.
        bad_arm64_val = struct.pack("<5I", 0x39402003, 0x36000064, 0xA94813E3, 0xA9061003, 0xD65F03C0)  # ldrb w3 vs tbz w4
        raw_bad = _minimal_go_binary("macho", "arm64", [
            ("google3/third_party/jetski/language_server_pb/language_server_go_proto.(*AuthResult).GetHasValidAuth", REAL_GET_HAS_VALID_AUTH_ARM64),
            ("google3/third_party/jetski/language_server/auth_client/authclient.(*PersonalAuthValidator).Validate", bad_arm64_val),
        ])
        with self.assertRaises(manager.SignatureNotFound):
            manager.MANAGER_GATE.resolve(raw_bad, arch="arm64")

        def bad_cli_targets(offsets, entryoff):
            inelig = offsets["google3/third_party/jetski/cli/backend/backend.IneligibilityFromResult"]
            prefix = b"\x48\x85\xc9\x0f\x84" + struct.pack("<i", 20) + b"\x80\x79\x08\x00\x0f\x85" + struct.pack("<i", 8)
            call_rel = inelig - (entryoff + len(prefix) + 5)
            return prefix + b"\xe8" + struct.pack("<i", call_rel) + b"\x90" * 16 + b"\xc3"
        raw_bad_cli = _minimal_go_binary("elf", "x64", [
            ("google3/third_party/jetski/language_server_pb/language_server_go_proto.(*AuthResult).GetHasValidAuth", REAL_GET_HAS_VALID_AUTH_X64),
            ("google3/third_party/jetski/cli/backend/backend.IneligibilityFromResult", stub_x64),
            ("google3/third_party/jetski/cli/backend/backend.(*ServerBackend).handleAuthResult.func1", bad_cli_targets),
        ])
        with self.assertRaises(manager.SignatureNotFound):
            manager.CLI_GATE.resolve(raw_bad_cli, arch="x64")

        with self.assertRaises(manager.SignatureNotFound):
            manager.CLI_GATE.resolve(_minimal_elf(code=b"\x90" * 32), arch="x64")

    def test_gate_uniqueness_and_architecture_routing(self):
        gate = manager.Gate(b"ORIG", b"DONE", b"DONE")
        with self.assertRaises(manager.SignatureNotFound):
            gate.find(b"OTHER")
        for data in (b"ORIG--ORIG", b"DONE--DONE", b"ORIG--DONE"):
            with self.subTest(data=data), self.assertRaises(manager.SignatureAmbiguous):
                gate.find(data)
        x64 = manager.Gate(b"X64", b"X64P", b"X64P", arch="x64")
        arm64 = manager.Gate(b"ARM", b"ARMP", b"ARMP", arch="arm64")
        multi = manager.MultiGate(x64, arm64)
        self.assertEqual(multi.resolve(b"X64--ARM", arch="x64"), ("unpatched", 0, x64))
        self.assertEqual(multi.resolve(b"X64--ARM", arch="arm64"), ("unpatched", 5, arm64))
        with self.assertRaises(manager.SignatureAmbiguous):
            multi.resolve(b"X64--ARM")

    def test_executable_ranges_architectures_and_format_diagnostics(self):
        fixtures = (
            (_minimal_pe(), "x64", ((0x200, 0x240),)),
            (_minimal_pe(machine=0xAA64), "arm64", ((0x200, 0x240),)),
            (_minimal_elf(), "x64", ((0x100, 0x120),)),
            (_minimal_elf(machine=0xB7), "arm64", ((0x100, 0x120),)),
            (_minimal_macho(), "x64", ((0x200, 0x220),)),
            (_minimal_macho(cputype=0x0100000C), "arm64", ((0x200, 0x220),)),
            (_minimal_fat_macho(), "x64", ((0x300, 0x320),)),
            (_minimal_fat_macho((0x01000007, 0x0100000C)), None, ((0x300, 0x320), (0x700, 0x720))),
        )
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "fixture")
            for payload, arch, ranges in fixtures:
                with self.subTest(arch=arch, magic=payload[:4]):
                    _write(path, payload)
                    self.assertEqual(manager.executable_info(path), (ranges, arch))
            for payload, expected in (
                (b'#!/bin/sh\nexec /usr/lib/antigravity-cli/agy "$@"\n', "script wrapper"),
                (b"plain text file", "unsupported executable format"),
                (b"", "unsupported executable format"),
            ):
                with self.subTest(invalid=expected, magic=payload[:4]):
                    _write(path, payload)
                    with self.assertRaises(ValueError) as cm:
                        manager.executable_info(path)
                    self.assertIn(expected, str(cm.exception))
                    self.assertNotIn("unsupported Mach-O header", str(cm.exception))

    def test_gate_status_scans_only_executable_ranges_for_detected_arch(self):
        gate = manager.Gate(b"ORIG", b"DONE", b"DONE")
        multi = manager.MultiGate(manager.Gate(b"X64", b"X64P", b"X64P", arch="x64"),
                                  manager.Gate(b"ARM", b"ARMP", b"ARMP", arch="arm64"))
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "fixture.exe")
            _write(path, _minimal_pe(code=b"safe", data=b"ORIG"))
            self.assertEqual(manager.gate_status(path, gate)[0], "unknown")
            _write(path, _minimal_pe(code=b"ORIG", data=b"ORIG"))
            self.assertEqual(manager.gate_status(path, gate)[0], "unpatched")
            for machine in (0x8664, 0xAA64):
                _write(path, _minimal_pe(code=b"X64--ARM", machine=machine))
                self.assertEqual(manager.gate_status(path, multi)[0], "unpatched")


class CliAndWrapperTests(unittest.TestCase):
    def test_cli_and_extension_discovery_priorities(self):
        for platform in ("posix", "nt"):
            with self.subTest(platform=platform), tempfile.TemporaryDirectory() as home:
                name = "agy.exe" if platform == "nt" else "agy"
                preferred = os.path.join(home, "path", name)
                older = os.path.join(home, "agy", "bin", name) if platform == "nt" else os.path.join(home, ".local", "bin", name)
                newer = os.path.join(home, "agy-new", name) if platform == "nt" else os.path.join(home, "bin", name)
                ext = os.path.join(home, ".gemini", "bin", name)
                for ts, path in enumerate((preferred, older, newer, ext), start=1):
                    os.makedirs(os.path.dirname(path), exist_ok=True)
                    _write(path, b"fixture")
                    os.utime(path, (ts, ts))
                existing = {preferred, older, newer, ext}
                for entry, expected in ((preferred, [preferred, newer, older]),
                                        (None, [newer, older]),
                                        (os.path.join(home, "missing", name), [newer, older])):
                    with (self.subTest(entry=entry),
                          mock.patch.object(manager.os, "name", platform),
                          mock.patch.object(manager.os.path, "expanduser", return_value=home),
                          mock.patch.object(manager.os.path, "exists", side_effect=lambda p: p in existing),
                          mock.patch.object(manager, "_roots", return_value=[home]),
                          mock.patch.object(manager.shutil, "which", return_value=entry) as which):
                        self.assertEqual(manager.cli_default_paths(), expected)
                        self.assertEqual(manager.resolve("cli", None), expected[0])
                        self.assertEqual(manager.resolve("cli", older), older)
                        which.reset_mock()
                        self.assertEqual(manager.resolve("extension", None), ext)
                        which.assert_not_called()

    def test_shell_wrappers_resolve_safely_and_block_unrecognized(self):
        with (tempfile.TemporaryDirectory(prefix="agy wrap ") as tmp,
              mock.patch.object(manager.subprocess, "run", side_effect=AssertionError("wrapper executed"))):
            # macOS Homebrew wrapper resolution & blocking
            brew_wrapper = os.path.join(tmp, ".homebrew-command-wrappers", "agy")
            brew_bin = os.path.join(tmp, "antigravity")
            brew_outside = os.path.join(tmp, "outside", "antigravity")
            os.makedirs(os.path.dirname(brew_wrapper))
            os.makedirs(os.path.dirname(brew_outside))
            _write(brew_bin, _minimal_macho())
            _write(brew_outside, _minimal_macho())
            brew_entry = os.path.join(tmp, "agy")
            if not _try_symlink(brew_wrapper, brew_entry):
                brew_entry = brew_wrapper
            brew_shell = brew_bin.replace(os.sep, "/")
            with mock.patch.object(manager.sys, "platform", "darwin"):
                for prefix in ('AGY_CLI_DISABLE_AUTO_UPDATE="true" ', ""):
                    src = f'#!/bin/bash\n{prefix}exec "{brew_shell}"  "$@"\n'.encode()
                    _write(brew_wrapper, src)
                    self.assertEqual(manager.resolve("cli", brew_entry), os.path.realpath(brew_bin))
                    with open(brew_wrapper, "rb") as f:
                        self.assertEqual(f.read(), src)
                for bad in (f'exec "{brew_shell}.missing" "$@"', f'exec "{brew_outside.replace(os.sep, "/")}" "$@"',
                            f'exec "{brew_shell}" "$@"; exit 0', 'exec "$(touch sentinel)" "$@"', 'exit 0'):
                    _write(brew_wrapper, f"#!/bin/bash\n{bad}\n".encode())
                    self.assertEqual(manager.resolve("cli", brew_wrapper), brew_wrapper)
                    self.assertEqual(manager.gate_status(brew_wrapper, manager.CLI_GATE)[0],
                                     manager.HOMEBREW_WRAPPER_STATUS)

            # Linux distro shell wrapper (CachyOS-style) resolution, patch/restore & blocking
            lin_wrapper = os.path.join(tmp, "usr_bin", "agy")
            lin_bin = os.path.join(tmp, "usr_lib", "antigravity-cli", "agy")
            lin_script = os.path.join(tmp, "usr_lib", "other.sh")
            os.makedirs(os.path.dirname(lin_wrapper))
            os.makedirs(os.path.dirname(lin_bin))
            orig_elf = _minimal_go_binary("elf", "x64", _shared_go_specs("x64"), text_start_mode="pie_rela")
            _write(lin_bin, orig_elf)
            _write(lin_script, b"#!/bin/sh\nexit 0\n")
            lin_shell = lin_bin.replace(os.sep, "/")
            lin_cli = dict(manager.SPEC["cli"], find=lambda: [lin_wrapper])
            with mock.patch.object(manager.sys, "platform", "linux"):
                for script in (
                    f'#!/bin/sh\nexport AGY_CLI_DISABLE_AUTO_UPDATE=1\nexec "{lin_shell}" "$@"\n',
                    f'#!/bin/bash\n# launcher\nAGY_CLI_DISABLE_AUTO_UPDATE="true" exec "{lin_shell}" "$@"\n',
                ):
                    src = script.encode()
                    _write(lin_wrapper, src)
                    with mock.patch.dict(manager.SPEC, {"cli": lin_cli}), contextlib.redirect_stdout(io.StringIO()):
                        self.assertEqual(manager.state("cli"), (os.path.realpath(lin_bin), "unpatched"))
                        self.assertEqual(manager.run("patch", ["cli"], {}), 0)
                        self.assertEqual(manager.state("cli"), (os.path.realpath(lin_bin), "patched"))
                        self.assertEqual(manager.run("restore", ["cli"], {}), 0)
                        self.assertEqual(manager.state("cli"), (os.path.realpath(lin_bin), "unpatched"))
                    with open(lin_wrapper, "rb") as f:
                        self.assertEqual(f.read(), src)
                    with open(lin_bin, "rb") as f:
                        self.assertEqual(f.read(), orig_elf)
                for bad in (f'exec "{lin_shell}.missing" "$@"', f'exec "{lin_script.replace(os.sep, "/")}" "$@"',
                            f'exec "{brew_shell}" "$@"', f'exec "{lin_shell}" "$@"\nexit 0',
                            'export X=$(id)\nexec "' + lin_shell + '" "$@"', 'exec "$AGY_BINARY" "$@"', 'exit 0'):
                    _write(lin_wrapper, f"#!/bin/sh\n{bad}\n".encode())
                    self.assertEqual(manager.resolve("cli", lin_wrapper), lin_wrapper)
                    self.assertEqual(manager.gate_status(lin_wrapper, manager.CLI_GATE)[0],
                                     manager.SHELL_WRAPPER_STATUS)

            # Both platforms block read-only unrecognized wrappers before write probe, backup, or signing
            cases = (
                ("darwin", brew_wrapper, brew_entry, manager.HOMEBREW_WRAPPER_STATUS, "is a Homebrew command wrapper"),
                ("linux", lin_wrapper, lin_wrapper, manager.SHELL_WRAPPER_STATUS, "is a shell wrapper script"),
            )
            for plat, wrapper, entry, status_text, warning_text in cases:
                with self.subTest(blocked_platform=plat):
                    original = b"#!/bin/sh\nexit 0\n"
                    _write(wrapper, original)
                    os.chmod(wrapper, 0o555)
                    try:
                        cli = dict(manager.SPEC["cli"], find=lambda e=entry: [e])
                        with (mock.patch.object(manager.sys, "platform", plat),
                              mock.patch.dict(manager.SPEC, {"cli": cli}),
                              mock.patch.object(manager, "is_locked") as probe,
                              mock.patch.object(manager, "make_backup") as backup,
                              mock.patch.object(manager, "_mac_sign_transaction") as sign,
                              contextlib.redirect_stdout(io.StringIO()) as out):
                            self.assertEqual(manager.state("cli"), (entry, status_text))
                            self.assertEqual(manager.run("status", ["cli"], {}), 0)
                            self.assertEqual(manager.run("patch", ["cli"], {}), 1)
                        self.assertIn(f"status: {status_text}", out.getvalue())
                        self.assertIn(warning_text, out.getvalue())
                        probe.assert_not_called(); backup.assert_not_called(); sign.assert_not_called()
                        with open(wrapper, "rb") as f:
                            self.assertEqual(f.read(), original)
                    finally:
                        os.chmod(wrapper, 0o644)


class TransactionAndBackupTests(unittest.TestCase):
    @staticmethod
    def _shared_binary(arch="x64"):
        fmt = "macho" if arch == "arm64" else "pe"
        return _minimal_go_binary(fmt, arch, _shared_go_specs(arch))

    def test_binary_and_ide_patch_verify_rollback_and_restore(self):
        gate = manager.Gate(b"ORIG", b"DONE", b"DONE")
        status = lambda p: manager.gate_status(p, gate)
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            path = os.path.join(tmp, "fixture.exe")
            original = _minimal_pe(code=b"ORIG")
            _write(path, original)
            self.assertTrue(manager.gate_patch(path, gate, "Fixture", "fixture.exe"))
            self.assertEqual(status(path)[0], "patched")
            self.assertTrue(manager.gate_patch(path, gate, "Fixture", "fixture.exe"))
            self.assertTrue(manager.restore_file(path, status))
            with open(path, "rb") as f:
                self.assertEqual(f.read(), original)

            # Restore refuses unrecognized backup
            live = _minimal_pe(code=b"DONE")
            _write(path, live)
            _write(path + manager.BAK, _minimal_pe(code=b"OTHER"))
            self.assertFalse(manager.restore_file(path, status))
            with open(path, "rb") as f:
                self.assertEqual(f.read(), live)

            # Failed post-write verification rolls back on every platform (without mmap on darwin)
            bad_gate = manager.Gate(b"ORIG", b"DONE", b"FAIL")
            for plat in ("win32", "linux", "darwin"):
                mapping = (mock.patch.object(manager.mmap, "mmap", side_effect=AssertionError("unsafe mmap"))
                           if plat == "darwin" else contextlib.nullcontext())
                with self.subTest(rollback=plat), mock.patch.object(manager.sys, "platform", plat), mapping:
                    p2 = os.path.join(tmp, f"rb_{plat}.exe")
                    _write(p2, original)
                    self.assertFalse(manager.gate_patch(p2, bad_gate, "Fixture", "fixture.exe"))
                    with open(p2, "rb") as f:
                        self.assertEqual(f.read(), original)

            # IDE patch, idempotency, restore, resilient syntax variants, and ambiguity checks
            for ide_src in (
                b"before;resetIsTierGCPTos(),this.account.isGoogleInternal;after",
                b"before;resetIsTierGCPTos(), this._svc.product?.isGoogleInternal;after",
            ):
                ide_path = os.path.join(tmp, "main.js")
                _write(ide_path, ide_src)
                with mock.patch.object(manager, "_ide_cache_dirs", return_value=[]):
                    self.assertTrue(manager.ide_patch(ide_path))
                    self.assertEqual(manager.ide_status(ide_path)[0], "patched")
                    self.assertTrue(manager.ide_patch(ide_path))
                    self.assertTrue(manager.restore_file(ide_path, manager.ide_status))
                with open(ide_path, "rb") as f:
                    self.assertEqual(f.read(), ide_src)
            orig_ide = b"resetIsTierGCPTos(),this.a.isGoogleInternal"
            for bad_ide in (orig_ide + b";" + orig_ide, orig_ide + b";" + manager.IDE_DONE):
                with self.assertRaises(manager.SignatureAmbiguous):
                    manager._ide_gate_state(bad_ide)

    def test_shared_cli_extension_pristine_backup_lifecycle(self):
        for arch in ("x64", "arm64"):
            for order in (("cli", "extension"), ("extension", "cli")):
                with (self.subTest(arch=arch, order=order), tempfile.TemporaryDirectory() as tmp,
                      contextlib.redirect_stdout(io.StringIO())):
                    path = os.path.join(tmp, "agy.exe")
                    original = self._shared_binary(arch)
                    _write(path, original)
                    args = ["--path-cli", path, "--path-extension", path]
                    self.assertEqual(manager.main(["patch", *order, *args]), 0)
                    for target in order:
                        self.assertEqual(manager.SPEC[target]["status"](path)[0], "patched")
                    with open(path + manager.BAK, "rb") as f:
                        self.assertEqual(f.read(), original)
                    self.assertEqual(manager.main(["restore", order[0], *args]), 0)
                    for target in order:
                        self.assertEqual(manager.SPEC[target]["status"](path)[0], "unpatched")
                    with open(path, "rb") as f:
                        self.assertEqual(f.read(), original)

        # Updated unpatched binary refreshes stale backup even with identical size/mtime
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            path = os.path.join(tmp, "agy.exe")
            original = self._shared_binary("x64")
            updated = original[:-1] + b"X"
            _write(path + manager.BAK, original)
            _write(path, updated)
            for fn in (path, path + manager.BAK):
                os.utime(fn, (1_000_000_000, 1_000_000_000))
            self.assertEqual(manager.run("patch", ["extension"], {"extension": path}), 0)
            with open(path + manager.BAK, "rb") as f:
                self.assertEqual(f.read(), updated)

            # Failed second gate rolls back to first-gate state and preserves pristine backup
            orig_resolve = manager.CLI_GATE.resolve
            def bad_cli_resolve(data, ranges=None, arch=None):
                state, off, match = orig_resolve(data, ranges, arch)
                if state == "unpatched":
                    return state, off, manager.ResolvedPatch(b"\x90" * len(match.fix), match.desc, match.arch)
                return state, off, match
            with mock.patch.object(manager.CLI_GATE, "resolve", side_effect=bad_cli_resolve):
                with open(path, "rb") as f:
                    after_ext = f.read()
                self.assertEqual(manager.run("patch", ["cli"], {"cli": path}), 1)
                with open(path, "rb") as f:
                    self.assertEqual(f.read(), after_ext)
                with open(path + manager.BAK, "rb") as f:
                    self.assertEqual(f.read(), updated)

    def test_shared_binary_rejects_invalid_backup_tampered_target_and_bad_arm64(self):
        # Missing, mismatched, or already-patched backup refused on second gate
        for kind in ("missing", "mismatched", "already_patched"):
            with (self.subTest(backup=kind), tempfile.TemporaryDirectory() as tmp,
                  contextlib.redirect_stdout(io.StringIO())):
                path = os.path.join(tmp, "agy.exe")
                original = self._shared_binary("x64")
                _write(path, original)
                overrides = {"cli": path, "extension": path}
                self.assertEqual(manager.run("patch", ["cli"], overrides), 0)
                if kind == "missing":
                    os.unlink(path + manager.BAK)
                elif kind == "mismatched":
                    with open(path, "r+b") as f:
                        f.seek(-1, os.SEEK_END); f.write(b"X")
                with open(path, "rb") as f:
                    before = f.read()
                if kind == "already_patched":
                    _write(path + manager.BAK, before)
                self.assertEqual(manager.run("patch", ["extension"], overrides), 1)
                with open(path, "rb") as f:
                    self.assertEqual(f.read(), before)

        # Target mutated after backup is rejected before write
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            path = os.path.join(tmp, "agy.exe")
            original = self._shared_binary("x64")
            _write(path, original)
            real_backup = manager.make_backup
            def tamper(*args, **kwargs):
                bak = real_backup(*args, **kwargs)
                with open(path, "r+b") as f:
                    f.seek(-1, os.SEEK_END); f.write(b"X")
                return bak
            with mock.patch.object(manager, "make_backup", side_effect=tamper):
                self.assertEqual(manager.run("patch", ["extension"], {"extension": path}), 1)
            with open(path + manager.BAK, "rb") as f:
                self.assertEqual(f.read(), original)

        # Unsupported or ambiguous ARM64 extension refused before write or backup
        val_single = struct.pack("<5I", 0x39402003, 0x36000063, 0xA94813E3, 0xA9061003, 0xD65F03C0)
        val_patched = struct.pack("<5I", 0x52800023, 0x39002003, 0xA94813E3, 0xA9061003, 0xD65F03C0)
        arm_getter = ("google3/third_party/jetski/language_server_pb/language_server_go_proto.(*AuthResult).GetHasValidAuth", REAL_GET_HAS_VALID_AUTH_ARM64)
        bad_binaries = (
            ("wrong_arch", _minimal_macho(cputype=0x0100000C, code=b"\x00" * 32)),
            ("dup_unpatched", _minimal_go_binary("macho", "arm64", [
                arm_getter,
                ("google3/third_party/jetski/language_server/auth_client/authclient.(*PersonalAuthValidator).Validate", val_single + val_single),
            ])),
            ("mixed_state", _minimal_go_binary("macho", "arm64", [
                arm_getter,
                ("google3/third_party/jetski/language_server/auth_client/authclient.(*PersonalAuthValidator).Validate", val_single + val_patched),
            ])),
        )
        for label, original in bad_binaries:
            with (self.subTest(arm64_bad=label), tempfile.TemporaryDirectory() as tmp,
                  contextlib.redirect_stdout(io.StringIO())):
                path = os.path.join(tmp, "agy")
                _write(path, original)
                self.assertEqual(manager.main(["patch", "extension", "--path-extension", path]), 1)
                self.assertFalse(os.path.exists(path + manager.BAK))
                with open(path, "rb") as f:
                    self.assertEqual(f.read(), original)

    def test_write_access_errors_and_macos_app_management_hint(self):
        sharing = PermissionError(errno.EACCES, "sharing violation")
        sharing.winerror = 32
        gate = manager.Gate(rb"ORIG", rb"DONE", b"DONE")
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "language_server")
            original = _minimal_pe(code=b"ORIG")
            _write(path, original)
            for err, msg, in_use in (
                (PermissionError(errno.EACCES, "Permission denied"), "permission denied", False),
                (OSError(errno.ETXTBSY, "Text file busy"), "is in use", True),
                (OSError(errno.EROFS, "Read-only file system"), "cannot open", False),
                (sharing, "is in use", True),
            ):
                with (self.subTest(err=msg), contextlib.redirect_stdout(io.StringIO()) as out,
                      mock.patch("builtins.open", side_effect=err),
                      mock.patch.object(manager, "make_backup") as backup):
                    self.assertFalse(manager.gate_patch(path, gate, "Manager", "language_server"))
                backup.assert_not_called()
                self.assertIn(msg, out.getvalue())
                self.assertEqual("close Manager" in out.getvalue(), in_use)

        with (mock.patch.object(manager.sys, "platform", "darwin"),
              mock.patch.object(manager.os, "geteuid", return_value=0, create=True),
              mock.patch.object(manager, "_mac_app_bundle", return_value="/Applications/Fixture.app"),
              mock.patch("builtins.open", side_effect=PermissionError(errno.EPERM, "Operation not permitted")),
              mock.patch.object(manager.tempfile, "mkstemp", side_effect=PermissionError(errno.EPERM, "dir denied")),
              mock.patch.object(manager, "make_backup") as backup,
              contextlib.redirect_stdout(io.StringIO()) as out):
            self.assertFalse(manager.gate_patch("/Applications/Fixture.app/Contents/MacOS/fixture", gate, "Fixture", "f"))
        backup.assert_not_called()
        self.assertIn("Privacy & Security > App Management", out.getvalue())
        self.assertIn("sudo does not grant", out.getvalue())

    def test_macos_signed_inode_replacement_and_failure_preservation(self):
        gate = manager.Gate(rb"ORIG", rb"DONE", b"DONE", arch="arm64")
        status = lambda p: manager.gate_status(p, gate)
        real_open = open
        with (tempfile.TemporaryDirectory() as tmp,
              mock.patch.object(manager.sys, "platform", "darwin"),
              mock.patch.object(manager.mmap, "mmap", side_effect=AssertionError("unsafe mmap")),
              contextlib.redirect_stdout(io.StringIO())):
            path = os.path.realpath(os.path.join(tmp, "language_server"))
            original = _minimal_macho(0x0100000C, code=b"ORIG")
            _write(path, original)
            os.chmod(path, 0o755)
            link = os.path.join(tmp, "linked-server")
            linked = _try_symlink(path, link)
            target = link if linked else path

            def deny_write(fn, mode="r", *args, **kwargs):
                if os.path.realpath(fn) == path and any(c in mode for c in "+wa"):
                    raise PermissionError(errno.EPERM, "Operation not permitted", path)
                return real_open(fn, mode, *args, **kwargs)

            inode = os.stat(path).st_ino
            with mock.patch("builtins.open", side_effect=deny_write):
                self.assertTrue(manager.gate_patch(target, gate, "Fixture", "language_server"))
                self.assertEqual(status(target)[0], "patched")
                self.assertNotEqual(os.stat(path).st_ino, inode)
                self.assertTrue(manager.restore_file(target, status))
                self.assertEqual(status(target)[0], "unpatched")
            if linked:
                self.assertTrue(os.path.islink(link))
            with open(path, "rb") as f:
                self.assertEqual(f.read(), original)

            # Staging/replace failure preserves original inode and leaves no temp files
            inode2 = os.stat(path).st_ino
            with mock.patch.object(manager.os, "replace", side_effect=PermissionError(errno.EPERM, "denied")):
                self.assertFalse(manager.gate_patch(path, gate, "Fixture", "language_server"))
            self.assertEqual(os.stat(path).st_ino, inode2)
            self.assertFalse(any(n.startswith(".agy-write-") for n in os.listdir(tmp)))


class MacCodeSigningTests(unittest.TestCase):
    def test_electron_library_validation_guard_and_opt_in_rollback(self):
        # Preflight failures leave app completely untouched
        for failure in ("conflict", "entitlements", "flags", "team", "read"):
            with self.subTest(preflight=failure), tempfile.TemporaryDirectory() as tmp:
                app, main, signature, _, main_js = _mac_app(tmp, electron=True)
                _write(main_js, b"resetIsTierGCPTos(),this.account.isGoogleInternal")
                originals = {p: manager._mac_entry_digest(p) for p in (main, signature, main_js)}

                def cmd(args, check=True, fail=failure):
                    if fail == "read":
                        raise OSError("read failure")
                    if "--entitlements" in args:
                        xml = "<plist>" if fail == "entitlements" else plistlib.dumps({}).decode()
                        return manager.subprocess.CompletedProcess(args, 0, xml, "")
                    details = "" if fail == "team" else "TeamIdentifier=GOOGLE\n"
                    if fail != "flags":
                        details += "CodeDirectory flags=0x10000(runtime)\n"
                    return manager.subprocess.CompletedProcess(args, 0, "", details)

                with (mock.patch.object(manager, "_mac_command", side_effect=cmd),
                      mock.patch.object(manager, "_mac_sign_transaction") as sign,
                      contextlib.redirect_stdout(io.StringIO()) as out):
                    self.assertEqual(manager._mac_run_patch(["ide"], {"ide": main_js}), 1)
                sign.assert_not_called()
                for p, digest in originals.items():
                    self.assertEqual(manager._mac_entry_digest(p), digest)
                if failure == "conflict":
                    self.assertIn("--macos-disable-library-validation", out.getvalue())

        # Opt-in signing preserves entitlements, never uses --deep, restores, and rolls back on failure
        for failure in (None, "sign", "verify", "entitlements"):
            with self.subTest(opt_in=failure), tempfile.TemporaryDirectory() as tmp:
                app, main, signature, _, main_js = _mac_app(tmp, electron=True)
                _write(main_js, b"resetIsTierGCPTos(),this.account.isGoogleInternal")
                originals = {p: manager._mac_entry_digest(p) for p in (main, signature, main_js)}
                orig_ent = {"com.apple.security.cs.allow-jit": True}
                expected_ent = {**orig_ent, manager.MAC_DISABLE_LIBRARY_VALIDATION: True}

                def cmd2(args, check=True, fail=failure):
                    with open(main, "rb") as f:
                        signed = f.read() != b"vendor-main-signature"
                    if "--sign" in args:
                        self.assertNotIn("--deep", args)
                        self.assertIn("--preserve-metadata=identifier,flags,runtime", args)
                        with open(args[args.index("--entitlements") + 1], "rb") as f:
                            self.assertEqual(plistlib.load(f), expected_ent)
                        _write(main, b"ad-hoc-main"); _write(signature, b"ad-hoc-sig")
                        if fail == "sign":
                            raise OSError("sign failure")
                    elif "--verify" in args and signed and fail == "verify":
                        raise OSError("verify failure")
                    elif "--entitlements" in args:
                        ent = expected_ent if signed and fail != "entitlements" else orig_ent
                        return manager.subprocess.CompletedProcess(args, 0, plistlib.dumps(ent).decode(), "")
                    details = "CodeDirectory flags=0x10000(runtime)\n"
                    details += "Signature=adhoc\nTeamIdentifier=not set\n" if signed else "TeamIdentifier=GOOGLE\n"
                    return manager.subprocess.CompletedProcess(args, 0, "", details)

                with (mock.patch.object(manager.sys, "platform", "darwin"),
                      mock.patch.object(manager, "_mac_command", side_effect=cmd2),
                      mock.patch.object(manager, "_mac_remove_quarantine"),
                      contextlib.redirect_stdout(io.StringIO())):
                    rc = manager.main(["--macos-disable-library-validation", "--path-ide", main_js, "patch", "ide"])
                    self.assertEqual(rc, 0 if failure is None else 1)
                    if failure is None:
                        self.assertEqual(manager.ide_status(main_js)[0], "patched")
                        self.assertEqual(manager.main(["--path-ide", main_js, "restore", "ide"]), 0)
                for p, digest in originals.items():
                    self.assertEqual(manager._mac_entry_digest(p), digest)

    def test_macos_signing_order_restore_and_failure_rollback(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            tmp = os.path.realpath(tmp)
            app, main, signature, language_server, main_js = _mac_app(tmp)
            agy = os.path.join(tmp, "agy")
            ext = os.path.join(tmp, "hub-agy")
            _write(agy, _minimal_macho(code=b"ORIG"))
            _write(ext, _minimal_macho())

            # Inside-out order: binaries first, shared bundle once
            calls = []
            with mock.patch.object(manager, "_mac_codesign", side_effect=lambda p, bundle=False: calls.append((p, bundle))):
                manager._mac_sign_transaction({"cli": agy, "manager": language_server, "ide": main_js, "extension": ext})
            self.assertEqual(calls, [(agy, False), (language_server, False), (ext, False), (app, True)])

            # Signing failure restores every modified signature file
            def fail_bundle(path, bundle=False):
                if bundle:
                    _write(main, b"bad-main"); _write(signature, b"bad-sig")
                    raise OSError("sign failure")
                _write(path, b"bad-bin")
            with mock.patch.object(manager, "_mac_codesign", side_effect=fail_bundle), self.assertRaises(OSError):
                manager._mac_sign_transaction({"manager": language_server})
            with open(main, "rb") as f:
                self.assertEqual(f.read(), b"vendor-main-signature")
            with open(signature, "rb") as f:
                self.assertEqual(f.read(), b"vendor-resource-envelope")

            # Restore returns persistent vendor bundle signature
            backup = app + manager.MAC_SIGNATURE_BAK
            os.makedirs(backup)
            manager._mac_write_signature_snapshot(app, backup)
            _write(main, b"ad-hoc-main"); _write(signature, b"ad-hoc-sig")
            with mock.patch.object(manager, "_mac_codesign_verify") as verify:
                manager._mac_restore_bundle_signature(app)
            verify.assert_called_once_with(app, bundle=True)
            with open(main, "rb") as f:
                self.assertEqual(f.read(), b"vendor-main-signature")

            # Patch signing failure rolls back newly patched binary gate
            gate = manager.Gate(b"ORIG", b"DONE", b"DONE")
            spec = {"name": "CLI", "find": lambda: [],
                    "status": lambda p: manager.gate_status(p, gate),
                    "patch": lambda p: manager.gate_patch(p, gate, "CLI", "agy")}
            orig_agy = _minimal_macho(code=b"ORIG")
            _write(agy, orig_agy)
            with (mock.patch.dict(manager.SPEC, {"cli": spec}),
                  mock.patch.object(manager, "_mac_sign_transaction", side_effect=OSError("sign failed"))):
                self.assertEqual(manager._mac_run_patch(["cli"], {"cli": agy}), 1)
            with open(agy, "rb") as f:
                self.assertEqual(f.read(), orig_agy)

        # macOS flow dispatched only on darwin
        for plat, called in (("linux", False), ("darwin", True)):
            with mock.patch.object(manager.sys, "platform", plat), mock.patch.object(manager, "_mac_run_patch", return_value=0) as mp:
                manager.run("patch", [], {})
                self.assertEqual(mp.called, called)

    def test_macos_quarantine_removal_and_rollback(self):
        attr = "com.apple.quarantine"
        with tempfile.TemporaryDirectory() as tmp, contextlib.redirect_stdout(io.StringIO()):
            app, main, _, _, main_js = _mac_app(tmp)
            values = {app: b"root-val", main: b"nested-val"}
            removed = []
            with (mock.patch.object(manager.os, "listxattr", side_effect=lambda p, **k: [attr] if p in values else [], create=True),
                  mock.patch.object(manager.os, "getxattr", side_effect=lambda p, n, **k: values[p], create=True),
                  mock.patch.object(manager.os, "removexattr", side_effect=lambda p, n, **k: removed.append(p), create=True),
                  mock.patch.object(manager.os, "setxattr", create=True)):
                manager._mac_remove_quarantine({"ide": main_js})
            self.assertCountEqual(removed, [app, main])

            # Failure midway restores previously removed attributes
            paths = [os.path.realpath(os.path.join(tmp, n)) for n in ("one", "two")]
            for p in paths:
                _write(p, b"fixture")
            def op(action, path, attribute=None, data=None):
                if action == "list": return [attr]
                if action == "get": return b"\x00\xffval"
                if action == "remove" and path == paths[1]: raise OSError("denied")
            with mock.patch.object(manager, "_mac_xattr", side_effect=op) as xattr, self.assertRaises(OSError):
                manager._mac_remove_quarantine({"cli": paths[0], "manager": paths[1]})
            self.assertEqual(xattr.call_args_list[-1], mock.call("set", paths[0], attr, b"\x00\xffval"))


class DesktopProfileTests(unittest.TestCase):
    @staticmethod
    def token_binary():
        # Real ARM64 2.19.1 constructor bytes with ADRP relocated for this minimal fixture.
        code = bytes.fromhex("03000090 63c83d91 a40380d2 e39306a9 e0230191 e10740b2 e20301aa 4791ac97 e18303a9")
        image = bytearray(_minimal_macho(0x0100000C, code=code))
        image.extend(b"\0" * (0x1000 - len(image)))
        struct.pack_into("<QQQQ", image, 32 + 24, 0, len(image), 0, len(image))
        struct.pack_into("<Q", image, 32 + 72 + 40, len(code))
        image[0xf72:0xf72 + 29] = b"jetski-standalone-oauth-token"
        return image

    @classmethod
    def fixture(cls, tmp):
        app, _, _, server, _ = _mac_app(tmp)
        _write(server, cls.token_binary())
        info = os.path.join(app, "Contents", "Info.plist")
        with open(info, "rb") as f:
            plist = plistlib.load(f)
        plist.update(CFBundleShortVersionString="2.19.1", CFBundleIdentifier="com.google.antigravity",
                     CFBundleName="Antigravity")
        with open(info, "wb") as f:
            plistlib.dump(plist, f)
        header = {"files": {"dist": {"files": {}}}}
        scripts = {
            "dist/main.js": "const lock = electron_1.app.requestSingleInstanceLock();",
            "dist/paths.js": "\n".join("path_1.default.join(os_1.default.homedir(), '.gemini', 'fixture');" for _ in range(5)),
            "dist/languageServer.js": "        // Point the LS at the main process' host bridge server.\n"
                                      "        env['AGY_BROWSER_ACTIVE_PORT_FILE'] = (0, paths_1.getActivePortFilePath)();",
            "dist/updater.js": "\n".join(f"function {n}() {{}}" for n in
                ("initAutoUpdater", "checkForUpdates", "quitAndInstall", "applyHostUpdate", "setAutoUpdateChecking")),
        }
        for name in scripts:
            header["files"]["dist"]["files"][name.split("/")[1]] = {"offset": "0", "size": 0}
        archive = os.path.join(app, "Contents", "Resources", "app.asar")
        manager._asar_write(archive, header, b"", scripts)
        return app, server, archive

    def test_profile_create_open_and_storage_isolation(self):
        with (tempfile.TemporaryDirectory() as tmp,
              contextlib.redirect_stdout(io.StringIO()),
              mock.patch.object(manager, "_desktop_profiles_root", return_value=os.path.join(tmp, "profiles")),
              mock.patch.object(manager, "_desktop_profile_sign") as sign):
            _, server, archive = self.fixture(tmp)
            with open(archive, "rb") as f:
                orig_asar = f.read()
            self.assertEqual(manager.desktop_profile_create("work", {"manager": server}), 0)
            profile = manager._desktop_profile_path("work")
            copied_app = os.path.join(profile, "Antigravity.app")
            with open(os.path.join(copied_app, "Contents", "Info.plist"), "rb") as f:
                plist = plistlib.load(f)
            self.assertEqual(plist["CFBundleIdentifier"], "com.parsa.agy-profile.work")
            header, payload = manager._asar_read(os.path.join(copied_app, "Contents", "Resources", "app.asar"))
            self.assertNotIn("os_1.default.homedir()", manager._asar_content(header, payload, "dist/paths.js"))
            self.assertIn('"--gemini_dir"', manager._asar_content(header, payload, "dist/languageServer.js"))
            sign.assert_called_once()
            with open(archive, "rb") as f:
                self.assertEqual(f.read(), orig_asar)

            with mock.patch.object(manager.subprocess, "Popen") as launch:
                launch.return_value.wait.return_value = 0
                self.assertEqual(manager.desktop_profile_open("work"), 0)
                self.assertEqual(os.path.realpath(launch.call_args.args[0][0]), manager._mac_bundle_main(copied_app))
                self.assertEqual(launch.call_args.kwargs["umask"], 0o077)
                # Legacy un-namespaced profile is refused before launching
                _write(os.path.join(copied_app, "Contents", "Resources", "bin", "language_server"), self.token_binary())
                launch.reset_mock()
                with self.assertRaisesRegex(ValueError, "repair"):
                    manager.desktop_profile_open("work")
                launch.assert_not_called()

    def test_profile_validation_and_safety_guards(self):
        with (tempfile.TemporaryDirectory() as tmp,
              mock.patch.object(manager, "_desktop_profiles_root", return_value=os.path.join(tmp, "profiles"))):
            # Invalid names and symlink escapes
            for bad_name in ("../escape", "", "Work", "/abs", "has space", "a" * 49):
                with self.subTest(bad_name=bad_name), self.assertRaises(ValueError):
                    manager._desktop_profile_path(bad_name)
            os.makedirs(manager._desktop_profiles_root())
            if _try_symlink(tmp, os.path.join(manager._desktop_profiles_root(), "work"), target_is_directory=True):
                with self.assertRaises(ValueError):
                    manager._desktop_profile_path("work")

        with (tempfile.TemporaryDirectory() as tmp,
              contextlib.redirect_stdout(io.StringIO()),
              mock.patch.object(manager, "_desktop_profiles_root", return_value=os.path.join(tmp, "profiles"))):
            _, server, archive = self.fixture(tmp)
            # Failed signing never publishes profile
            with mock.patch.object(manager, "_desktop_profile_sign", side_effect=OSError("sign failed")):
                with self.assertRaises(OSError):
                    manager.desktop_profile_create("work", {"manager": server})
            self.assertEqual(os.listdir(manager._desktop_profiles_root()), [])

            # Corrupted or unsupported ASAR rejected before copying
            header, payload = manager._asar_read(archive)
            damaged = bytearray(payload); damaged[0] ^= 1
            with self.assertRaises(ValueError):
                manager._asar_content(header, damaged, "dist/main.js")
            manager._asar_write(archive, header, payload, {"dist/main.js": "unsupported"})
            with mock.patch.object(manager.shutil, "copytree") as copy, self.assertRaises(ValueError):
                manager.desktop_profile_create("work", {"manager": server})
            copy.assert_not_called()

        # Root refused
        with contextlib.redirect_stdout(io.StringIO()), mock.patch.object(manager.os, "geteuid", return_value=0, create=True):
            self.assertEqual(manager.run_desktop_accounts(["list"]), 2)

    def test_profile_credential_namespacing_and_safe_failures(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = os.path.join(tmp, "server")
            _write(path, self.token_binary())
            profile = os.path.join(tmp, "work")
            manager._desktop_namespace_credentials(path, profile)
            manager._desktop_namespace_credentials(path, profile, check_only=True)
            with open(path, "rb") as f:
                self.assertEqual(f.read()[0xf72:0xf72 + 29], manager._desktop_token_name(profile) + b"\0")
            with self.assertRaises(ValueError):
                manager._desktop_namespace_credentials(path, os.path.join(tmp, "other"), check_only=True)

            for change in ("missing", "duplicate", "wrong_literal", "nonexecutable"):
                with self.subTest(change=change):
                    data = self.token_binary()
                    if change == "missing": data[0x200] = 0
                    elif change == "duplicate":
                        data[0x224:0x248] = data[0x200:0x224]
                        struct.pack_into("<Q", data, 32 + 72 + 40, 72)
                    elif change == "wrong_literal": data[0xf72] = 0
                    else: struct.pack_into("<Q", data, 32 + 72 + 40, 0)
                    p2 = os.path.join(tmp, f"bad_{change}")
                    _write(p2, data)
                    with self.assertRaises((ValueError, manager.SignatureNotFound, manager.SignatureAmbiguous)):
                        manager._desktop_namespace_credentials(p2, tmp)
                    with open(p2, "rb") as f:
                        self.assertEqual(f.read(), data)

    def test_profile_repair_and_restore_rollback(self):
        with (tempfile.TemporaryDirectory() as tmp,
              mock.patch.object(manager.sys, "platform", "darwin"),
              mock.patch.object(manager, "_desktop_profiles_root", return_value=os.path.join(tmp, "profiles")),
              mock.patch.object(manager, "_desktop_profile_sign"),
              mock.patch.object(manager, "_mac_prepare_signature_backup"),
              contextlib.redirect_stdout(io.StringIO())):
            _, server, _ = self.fixture(tmp)
            # Combine the real ARM64 fallback-token constructor with a minimal Go pclntab
            # containing PersonalAuthValidator.Validate so both Manager and profile isolation work.
            token_code = bytes.fromhex("03000090 63c83d91 a40380d2 e39306a9 e0230191 e10740b2 e20301aa 4791ac97 e18303a9")
            original = _minimal_go_binary(
                "macho",
                "arm64",
                [
                    ("google3/third_party/jetski/language_server_pb/language_server_go_proto.(*AuthResult).GetHasValidAuth", REAL_GET_HAS_VALID_AUTH_ARM64),
                    ("google3/third_party/jetski/language_server/auth_client/authclient.(*PersonalAuthValidator).Validate", _arm64_validator()),
                ],
                extra_text_prefix=token_code,
            )
            # Place fallback literal at offset 0xf72 within __TEXT (matches adrp+add 0x000+0xf72).
            if len(original) < 0x1000:
                original.extend(b"\0" * (0x1000 - len(original)))
                struct.pack_into("<QQQQ", original, 32 + 24, 0x100000000, len(original), 0, len(original))
            original[0xf72:0xf72 + 29] = b"jetski-standalone-oauth-token"
            val_state, val_off, val_match = manager.MANAGER_GATE.resolve(original, arch="arm64")
            self.assertEqual(val_state, "unpatched")
            patched = bytearray(original)
            patched[val_off:val_off + len(val_match.fix)] = val_match.fix
            _write(server, patched)
            _write(server + manager.BAK, original)
            self.assertEqual(manager.desktop_profile_create("work", {"manager": server}), 0)

            profile = manager._desktop_profile_path("work")
            copied = os.path.join(profile, "Antigravity.app", "Contents", "Resources", "bin", "language_server")
            with open(copied, "rb") as f:
                before = f.read()

            # Restore signing failure rolls back binary; retry succeeds & keeps credential isolation
            with mock.patch.object(manager, "_mac_sign_transaction", side_effect=OSError("sign failed")):
                self.assertEqual(manager.run("restore", ["manager"], {"manager": copied}), 1)
            with open(copied, "rb") as f:
                self.assertEqual(f.read(), before)
            with (mock.patch.object(manager, "_mac_sign_transaction") as sign,
                  mock.patch.object(manager, "_mac_restore_bundle_signature") as vendor_restore):
                self.assertEqual(manager.run("restore", ["manager"], {"manager": copied}), 0)
                sign.assert_called_once_with({"manager": copied})
                vendor_restore.assert_not_called()
            self.assertEqual(manager.gate_status(copied, manager.MANAGER_GATE)[0], "unpatched")
            manager._desktop_namespace_credentials(copied, profile, check_only=True)

            # Unsafe external backup is refused on restore
            _write(copied + manager.BAK, original)
            self.assertFalse(manager.restore_file(copied))

            # Repair preserves user-data, namespaces backup, and rolls back on sign failure
            data = os.path.join(profile, "user-data"); os.makedirs(data, exist_ok=True)
            marker = os.path.join(data, "history"); _write(marker, b"private-history")
            with (mock.patch.object(manager.subprocess, "run", return_value=mock.Mock(stdout="")),
                  mock.patch.object(manager, "_desktop_profile_sign", side_effect=OSError("sign failed"))):
                with self.assertRaises(OSError):
                    manager.desktop_profile_repair("work")
            with open(marker, "rb") as f:
                self.assertEqual(f.read(), b"private-history")
            with mock.patch.object(manager.subprocess, "run", return_value=mock.Mock(stdout="")):
                self.assertEqual(manager.desktop_profile_repair("work"), 0)
            manager._desktop_namespace_credentials(copied + manager.BAK, profile, check_only=True)


class AccountAndUsageTests(unittest.TestCase):
    @staticmethod
    def _bundle(**fields):
        token = {"access_token": "fixture-access", "refresh_token": "fixture-refresh",
                 "expiry": "2030-01-01T00:00:00Z"}
        token.update(fields)
        return {"cred": base64.b64encode(json.dumps({"token": token}).encode()).decode()}

    @staticmethod
    def _ide_oauth(*payloads):
        encoded = [base64.urlsafe_b64encode(p).rstrip(b"=") for p in payloads]
        return base64.b64encode(b"\x00" + b"\x00".join(encoded) + b"\x00").decode()

    @staticmethod
    def _aicode_summary():
        return {"quotaSummary": {"groups": [
            {"displayName": "Gemini Models", "buckets": [
                {"bucketId": "gemini-weekly", "refreshWindowLabel": "weekly", "remainingFraction": .9, "resetTime": "2026-10-08T20:42:48Z"},
                {"bucketId": "gemini-5h", "refreshWindowLabel": "5h", "remainingFraction": .75, "resetTime": "2026-10-05T14:39:31Z"}]},
            {"displayName": "Claude and GPT models", "buckets": [
                {"bucketId": "3p-weekly", "refreshWindowLabel": "weekly", "remainingFraction": 1, "resetTime": "2026-10-12T10:54:57Z"},
                {"bucketId": "3p-5h", "refreshWindowLabel": "5h", "remainingFraction": 0, "resetTime": "2026-10-05T15:54:57Z"}]}]}}

    @staticmethod
    def _summary():
        return {"groups": [
            {"displayName": "Gemini Models", "buckets": [
                {"bucketId": "g-w", "window": "weekly", "remainingFraction": .9, "resetTime": "2026-10-08T20:42:48Z"},
                {"bucketId": "g-5", "window": "5h", "remainingFraction": .75, "resetTime": "2026-10-05T14:39:31Z"}]},
            {"displayName": "3P", "buckets": [
                {"bucketId": "3-w", "window": "weekly", "remainingFraction": 1, "resetTime": "2026-10-12T10:54:57Z"},
                {"bucketId": "3-5", "window": "5h", "remainingFraction": 0, "resetTime": "2026-10-05T15:54:57Z"}]}]}

    def test_account_reads_and_ide_refresh_token(self):
        bundles = {"first": self._bundle(refresh_token="one"), "second": self._bundle(refresh_token="two")}
        live = json.dumps({"token": {"refresh_token": "one"}}).encode()
        with (mock.patch.object(manager, "profile_names", return_value=list(bundles)),
              mock.patch.object(manager, "profile_load", side_effect=lambda _, n: bundles[n]) as load,
              mock.patch.object(manager, "cred_read", return_value=live),
              contextlib.redirect_stdout(io.StringIO())):
            self.assertEqual(manager.acct_list("cli-manager"), 0)
        self.assertEqual(load.call_count, 2)

        with tempfile.TemporaryDirectory() as tmp:
            db = os.path.join(tmp, "state.vscdb")
            con = sqlite3.connect(db)
            try:
                con.execute("create table ItemTable(key text primary key, value)")
                con.execute("insert into ItemTable values(?,?)", (manager.IDE_KEYS[0], "token"))
                con.execute("insert into ItemTable values(?,?)", ("unrelated", "ignored"))
                con.commit()
            finally:
                con.close()
            self.assertEqual(manager.ide_read(db), {manager.IDE_KEYS[0]: "token"})

        self.assertEqual(manager._ide_refresh_token(self._ide_oauth(b"w:1//fixture-refresh-token_123\xff")),
                         "1//fixture-refresh-token_123")
        self.assertIsNone(manager._ide_refresh_token(
            self._ide_oauth(b"a:1//fixture-refresh-token_one\xff", b"b:1//fixture-refresh-token_two\xff")))

    def test_quota_schema_deduplication_and_platform_guard(self):
        for resp in (self._aicode_summary(), self._summary(), {"response": self._summary()}):
            groups = manager._parse_usage(resp)
            self.assertEqual([g["windows"][w]["fraction"] for g in groups for w in ("5h", "weekly")], [.75, .9, 0, 1])
        for bad_val in (None, True, "0.5", float("nan"), -.1, 1.1):
            group = manager._parse_usage({"groups": [{"buckets": [{"window": "5h", "remainingFraction": bad_val}]}]})[0]
            self.assertEqual(manager._usage_cells(group["windows"]["5h"], 0), ("no data", "not reported"))
        for bad_resp in ({}, {"groups": None}, []):
            with self.assertRaises(manager.UsageError):
                manager._parse_usage(bad_resp)

        cli = self._bundle()
        raw_cli = base64.b64decode(cli["cred"])
        with (mock.patch.object(manager, "profile_bundles", return_value={"personal": cli}) as load,
              mock.patch.object(manager, "cred_read", return_value=raw_cli),
              mock.patch.object(manager, "_profile_usage", return_value=[]) as fetch):
            res = manager._check_usage("cli-manager")
        self.assertEqual(set(res), {"personal"})
        self.assertTrue(res["personal"]["active"])
        fetch.assert_called_once(); load.assert_called_once_with("cli-manager")

        with mock.patch.object(manager.os, "name", "posix"), mock.patch.object(manager, "profile_bundles") as load:
            self.assertEqual(manager._startup_usage(), {})
            load.assert_not_called()

    def test_oauth_refresh_and_safe_failures(self):
        ide = {"ide": {manager.IDE_KEYS[0]: manager._enc(self._ide_oauth(b"w:1//fixture-refresh_123\xff"))}}
        refreshed = {"access_token": "fixture-new-access"}
        cases = (
            ("expired CLI", "cli-manager", self._bundle(expiry="2000-01-01T00:00:00Z"), [refreshed, self._summary()], False),
            ("saved IDE", "ide", ide, [refreshed, self._summary()], False),
            ("401 retry", "cli-manager", self._bundle(), [manager._UsageHTTPError(401), refreshed, self._summary()], False),
            ("403 fail", "cli-manager", self._bundle(), [manager._UsageHTTPError(403)], True),
            ("401 repeated", "cli-manager", self._bundle(), [manager._UsageHTTPError(401), refreshed, manager._UsageHTTPError(401)], True),
        )
        with (mock.patch.object(manager, "cred_write", side_effect=AssertionError("unexpected write")),
              mock.patch.object(manager, "profile_save", side_effect=AssertionError("unexpected save")),
              mock.patch.object(manager, "ide_write", side_effect=AssertionError("unexpected write"))):
            for name, target, bundle, responses, failed in cases:
                with self.subTest(case=name), mock.patch.object(manager, "_usage_post", side_effect=responses) as post:
                    before = json.dumps(bundle)
                    if failed:
                        with self.assertRaises(manager.UsageError):
                            manager._profile_usage(target, bundle)
                    else:
                        self.assertEqual(len(manager._profile_usage(target, bundle)), 2)
                        self.assertEqual(post.call_args, mock.call(manager._USAGE_URL, {}, "fixture-new-access"))
                    self.assertEqual(json.dumps(bundle), before)
            for bad in ({}, {"cred": "bad!"}, self._bundle(access_token="bad\nheader", refresh_token=None)):
                with mock.patch.object(manager, "_usage_post") as post, self.assertRaises(manager.UsageError):
                    manager._profile_usage("cli-manager", bad)
                    post.assert_not_called()

    def test_http_transport_and_secret_redaction(self):
        opener = mock.MagicMock()
        opener.open.return_value.__enter__.return_value.read.return_value = b'{"groups":[]}'
        with mock.patch.object(manager.urllib.request, "build_opener", return_value=opener) as build:
            self.assertEqual(manager._usage_post(manager._USAGE_URL, {}, "fixture-access"), {"groups": []})
            req = opener.open.call_args.args[0]
            self.assertEqual((req.get_method(), req.get_header("Authorization")), ("POST", "Bearer fixture-access"))
            self.assertIn("aidev_client", req.get_header("User-agent"))
            self.assertIsInstance(build.call_args.args[0], manager._UsageNoRedirect)
        self.assertIsNone(manager._UsageNoRedirect().redirect_request(None, None, 302, "", {}, "https://example.com"))

        marker = "fixture-private-marker"
        for resp in (manager.urllib.error.URLError(marker),
                     manager.urllib.error.HTTPError(manager._USAGE_URL, 401, marker, {}, io.BytesIO(marker.encode())),
                     b"not JSON", b"x" * (manager._USAGE_MAX_RESPONSE + 1)):
            op = mock.MagicMock()
            if isinstance(resp, Exception): op.open.side_effect = resp
            else: op.open.return_value.__enter__.return_value.read.return_value = resp
            with mock.patch.object(manager.urllib.request, "build_opener", return_value=op):
                with self.assertRaises(manager.UsageError) as caught:
                    manager._usage_post(manager._USAGE_URL, {}, marker)
                self.assertNotIn(marker, str(caught.exception))

        out = io.StringIO()
        good = self._bundle()
        with (mock.patch.object(manager, "profile_names", return_value=["good"]),
              mock.patch.object(manager, "profile_load", return_value=good),
              mock.patch.object(manager, "_usage_live_bundle", return_value=None),
              mock.patch.object(manager, "current_account", return_value=None),
              mock.patch.object(manager, "_profile_usage", return_value=manager._parse_usage(self._summary())),
              contextlib.redirect_stdout(out)):
            self.assertEqual(manager.acct_usage("cli-manager", None), 0)
        self.assertIn("75.0%", out.getvalue())
        for secret in ("fixture-access", "fixture-refresh"):
            self.assertNotIn(secret, out.getvalue())


if __name__ == "__main__":
    unittest.main()
