# AGENTS.md — Working with Auditor v4.1.0

`Auditor` is a standalone, single-binary pure-C17 **100% pure-static** verification suite designed to act as a deterministic oracle for AI coding agents and CI pipelines. Zero Python, zero Lean, zero runtime uploads.

## Build, Self-Verify & Install

```sh
make release   # builds build/auditor (requires clang + libz3)
make verify    # runs `bug csrc --check-nsw --strict` + pure-C17 tests (12/12)
make setup     # installs build/auditor -> ~/.local/bin/auditor
```

## Task-to-Command Routing

| Intent | Exact Command |
| --- | --- |
| Full repo hygiene & 6 static proofs (+ LLVM bugs) | `auditor scan -C . --bugs --strict` |
| C17 LLVM SSA + Z3 `QF_BV` bug hunt | `auditor bug src/ --check-nsw --strict` |
| Constant-time crypto / Spectre v1 check | `auditor ct path/to/kernel.c --strict` |
| WebAssembly Ring-0 & path-leak verification | `auditor wasm path/to/mod.wasm --ring0 --no-path-leaks --strict` |
| GPU compute shader WarpDRF & 32-bank audit | `auditor gpu path/to/shaders/ --strict` |
| Object file Ring-0 / Pure-GPR / stack audit | `auditor asm path/to/obj.o --ring0-gate --pure-gpr --zero-undef --strict` |
| Detect AI-slop / α-renamed code clones | `auditor mdl src/ --intra --strict` |
| Temporal Git history MDL, dead blobs & buried orphans | `auditor mdl --history . --top-orphans 10` |
| Compression-to-NP phase scan (IR α-MDL, carry-aware MC, F₂-Gauss vs Z3) | `auditor phase [dir] [--root <dir>] --out-md report.md` |
| Native stdio JSON-RPC 2.0 MCP server (paginated tools & provenance) | `auditor mcp` |
| Multi-repo sibling aggregation | `auditor fleet <dir1> <dir2> --mdl --with-intra --strict` |

## Agent Verification Rules

1. **Always run with `--strict`** in verification loops so non-zero exit codes reliably block bad changes.
2. **Fix root causes, never game the oracle**:
   - Do NOT suppress findings by deleting assertions, removing bounds checks, or adding unjustified `auditor.toml` waivers.
   - Re-run the exact same command after fixing until `findings=0` / `dups=0`.
3. **Use `auditor mdl --history` before deleting legacy code** to spot high-density buried invariants and confirm renames with `-M` detection.
4. **Modify `csrc/*.c` cleanly**:
   - Keep freestanding WASM compatibility (`#ifndef AUD_WASM_FREESTANDING` around POSIX/Z3/file I/O).
   - Run `make verify` before finishing any change to `csrc/` or `tests/`.
   - Set `AUDITOR_SIBLING_ROOT=<dir>` when auditing repositories that include headers from sibling directories.
