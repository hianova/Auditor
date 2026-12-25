# Auditor v4.1.0

Standalone single-binary pure-C17 **100% pure-static** verification suite (`csrc/*.c`, `csrc/auditor.h`, pure-C17 tests in `tests/test_auditor.c`): **zero cross-repo dependencies**, zero Python, zero Lean, zero macOS-only frameworks (portable FIPS 180-4 SHA-256 + `Z3_PREFIX`/`pkg-config` `libz3` discovery). Converged onto **8 orthogonal commands** (`scan`, `bug`, `ct`, `wasm`, `gpu`, `asm`, `mdl`, `fleet`).

> **Live WebAssembly Console:** Try `wasm`, `gpu`, and `mdl` directly in your browser with zero uploads at [`kuangtalin.com/tools/auditor-web/`](https://kuangtalin.com/tools/auditor-web/) (compiled from `web/` into a standalone **87 KB**, zero-import `.wasm` binary).

## Commands & Engines

1. **`scan` (`csrc/aud_datalog.c`)** — Runs the 6 non-overlapping static proofs (`DL-INCLUDE-ACYCLIC` via O(V+E) DFS across C/C++/Lean/Rust/JS/TS, `DL-CORE-ISOLATION` with expanded hosted libc headers, `DL-LEAN-AXIOM-SOUNDNESS` incl. `admit`, `DL-RING0-BINARY-SOUNDNESS` via `aud_asm_run`, `DL-WASM-FREESTANDING` via `aud_prove_wasm_freestanding`, `GPU-SHADER-WARPDRF`), with optional `--bugs` (enables `--check-nsw` by default; pass `--no-check-nsw` to disable).
2. **`bug` (`csrc/aud_bug_hunter.c`, `csrc/aud_llvm_ir.c`, `csrc/aud_z3.c`)** — Path-sensitive LLVM SSA + Z3 `QF_BV` bug hunter (`NULL-DEREF`, `STATIC-OOB`, `DIV-BY-ZERO`, `SHIFT-UB`, `MEM-LEAK`, `MUTEX-LEAK`, `UNJOINED-THREAD`, `--check-nsw`), with optional `auditor.toml` hash-bound waivers.
3. **`ct` (`csrc/aud_ct.c`)** — Compiles C into isolated temp LLVM SSA (`-O2`/`-O3`) and checks `SECRET_BRANCH`, `SECRET_EARLY_EXIT`, `SECRET_CMOV_TO_BRANCH`, `SECRET_MODULAR_NSW`, `SECRET_VARIABLE_LATENCY_DIV`, `SECRET_MEMORY_INDEX`, `SECRET_EXTERNAL_CALL`, and `SPECTRE_V1_GADGET`.
4. **`wasm` (`csrc/aud_wasm.c`)** — Pure-C17 WebAssembly binary & bytecode verifier (`--ring0`, `--max-bytes`, `--max-pages`, `--no-path-leaks` / `--allow-path-leaks`, `--json`, `--out-json`, `--strict`): bounds-checked LEB128/sections, import/memory/export gates, full MVP + Wasm 2.0 + `0xFC` + `0xFD` instruction walker, and Custom/Data section path-leak scanning.
5. **`gpu` (`csrc/aud_gpu.c`)** — Pure-static `.metal`, `.wgsl`, and `.cu` WarpDRF & 32-bank conflict verifier (incl. WGSL `local_invocation_index`, `subgroup_invocation_id`, `textureBarrier`, `workgroupUniformLoad`, and subgroup collectives/shuffles).
6. **`asm` (`csrc/aud_asm.c`)** — Disassembles and audits `.o` object files (`--ring0-gate`, `--pure-gpr`, `--zero-undef`, `--max-stack`, `--check-dups`, `--check-cross-tu`).
7. **`mdl` (`csrc/aud_mdl.c`)** — Self-contained pure-C17 α-MDL clone detection for C/Lean/Python/JS/TS (`--intra` for single-repo clones), `--group`, and `--history` analysis.
8. **`fleet`** — Runs `scan` across sibling repos with optional `--mdl`, `--with-intra`, and `--strict`.
9. **`refine` (`csrc/aud_refine.c`)** — Pure-C17 LLVM SSA (`-O1`/`-O2`) + Z3 `QF_BV` translation-validation verifier checking bit-exact equivalence between compiled C17 kernels and pure-`Init` Lean 4 `def` specs (`--fn`, `--spec`, `--spec-fn`, `--pre`, `--opt O1|O2`, `--timeout-ms`, `--json`, `--strict`).

## Build & Verify

Requires `clang` and `libz3` (discovered via `Z3_PREFIX`, `pkg-config`, `/opt/homebrew`, `/usr/local`, or system default).

```sh
make release   # builds build/auditor
make verify    # runs `bug csrc --check-nsw --strict` + pure-C17 tests/test_auditor.c
make setup     # installs build/auditor -> ~/.local/bin/auditor
```

## Quick Start

```sh
auditor wasm path/to/module.wasm --ring0 --no-path-leaks --strict
auditor gpu path/to/shaders --strict
auditor mdl src/ --intra --strict
auditor scan -C . --bugs --strict
```

Set `AUDITOR_SIBLING_ROOT=<dir>` if your project includes headers from sibling repositories outside its parent directory.

## AI Agent Integration

Auditor ships first-class agent instructions inspired by AI-native verification workflows:

- [`AGENTS.md`](AGENTS.md) — drop-in task routing and `--strict` verification rules for coding agents (Claude Code, Cursor, Codex, etc.).
- [`skills/auditor/SKILL.md`](skills/auditor/SKILL.md) — reusable Agent Skill with exact CLI recipes, JSON/Markdown export flags, and failure triage.
