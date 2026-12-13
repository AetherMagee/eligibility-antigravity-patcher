# AGENTS.md

## Project overview

This repository contains a cross-platform Antigravity patcher and account manager.

- `manager.py` is the application and must remain usable as a standalone Python script.
- Core patching and scriptable CLI commands use only the Python standard library when invoked directly (`python manager.py <command>`).
- `rich` and `questionary` are optional at runtime (used only by the interactive menu) and are declared in `pyproject.toml` so `uv run python manager.py` launches the TUI out of the box.
- `tests/test_manager.py` contains the regression and transaction tests.

## Required validation

After changing Python code, run:

```powershell
python -m py_compile manager.py tests\test_manager.py
python -m unittest discover -s tests -v
git diff --check
```

Do not consider a patching change complete until the entire test suite passes.

Keep the test suite minimal: add a separate test only for a distinct behavior or
regression. Extend existing table-driven tests with `subTest` for related cases
instead of duplicating setup and assertions. Avoid tests for cosmetic TUI changes
or checks that merely mirror implementation details; preserve shared safety and
transaction coverage.

## Binary patch safety

- Preserve the safe-failure behavior: unsupported, missing, duplicate, mixed, or ambiguous signatures must not modify a target.
- Search binary signatures only inside executable PE, ELF, or Mach-O ranges.
- Preserve architecture-aware routing. Every architecture-specific `Gate` must declare `arch="x64"` or `arch="arm64"`.
- Preserve backup verification, the pre-write rescan, post-write verification, rollback, and `fsync` behavior.
- Never replace uniqueness checks with a first-match-wins implementation.
- Never use a fixed file offset as the primary way to locate a gate.
- Test both `unpatched` and `patched` recognition for every supported signature.

## Symbol-guided patching (`GoSymbolGate`)

- Go binary targets (`cli`, `manager`, `extension`) locate gates dynamically via Go `pclntab` symbols (`handleAuthResult*` + `IneligibilityFromResult`, `(*PersonalAuthValidator).Validate`, and `(*AuthResult).GetHasValidAuth`) and instruction-level decoding rather than brittle version-pinned regexes.
- Keep instruction decoding pure Python stdlib, architecture-aware (`x64` and `arm64`), and format-aware (`PE`, `ELF`, `Mach-O`).
- Any static `Gate` (such as `DESKTOP_TOKEN_GATE_ARM64`) must keep inline raw-bytes regexes and test both `unpatched` and `patched` recognition.
- Verify both `unpatched` and `patched` recognition, register/field-offset synthesis, and safety rejections (mismatched registers/targets, duplicates, mixed states, missing `pclntab`).

## Testing new application builds

- Never patch a user-supplied archive or disk image directly.
- Extract only the required files into a uniquely named temporary directory.
- Confirm the executable format, architecture, executable ranges, signature count, state, and file offset.
- Perform patch/status/restore testing only on temporary extracted copies.
- Verify that restore returns the temporary file to the recognized `unpatched` state.
- Remove temporary extraction files after validation.

## Account-management changes

- Treat credential blobs, OAuth tokens, refresh tokens, and profile contents as secrets. Do not print them in tests, diagnostics, or responses.
- Use mocks or temporary SQLite databases for account tests.
- Avoid repeated Credential Manager and SQLite reads within a single operation, but do not introduce persistent caches that can hide external login changes.

## Scope and style

- Keep unrelated user changes intact.
- Prefer focused edits over broad rewrites.
- Preserve cross-platform behavior on Windows, Linux, Intel macOS, and Apple Silicon.
- Do not add a required runtime dependency without explicit approval.
- Keep command-line behavior and exit codes backward compatible unless the task explicitly changes them.
