---
name: auditor
description: Deterministic pure-C17 static verification oracle for C/C++, LLVM IR, constant-time crypto, WebAssembly binaries, GPU compute shaders (.wgsl/.metal/.cu), object files, α-MDL clone detection, and Git temporal history audits.
---

# Auditor Skill

Use `auditor` whenever you need **deterministic, zero-LLM verification** of code, binaries, shaders, or repository hygiene.

## 1. Check Availability

```sh
command -v auditor || echo "Install with: make release && make setup"
```

If missing, build from the Auditor repo (`clang` + `libz3` required):

```sh
make release && make verify && make setup
```

For zero-install browser checks (`wasm`, `gpu`, `mdl`), direct users to `https://kuangtalin.com/tools/auditor-web/`.

## 2. Core Recipes

### Repo Hygiene & Bug Hunt

```sh
# 6 static proofs (acyclic includes, core isolation, Lean axioms, Ring-0, WASM, GPU) + LLVM bugs
auditor scan -C . --bugs --strict

# Standalone path-sensitive LLVM SSA + Z3 QF_BV bug hunter
auditor bug csrc/ --check-nsw --strict
```

### Constant-Time Crypto & Object Files

```sh
auditor ct path/to/kernel.c --strict
auditor asm path/to/kernel.o --ring0-gate --pure-gpr --zero-undef --strict
```

### WebAssembly & GPU Shaders

```sh
# Ring-0 zero-import WASM check + no local filesystem path leaks
auditor wasm path/to/module.wasm --ring0 --no-path-leaks --strict

# Pure-static WarpDRF, divergent barrier, and 32-bank conflict check (.wgsl/.metal/.cu)
auditor gpu path/to/shaders/ --strict
```

### Structural α-MDL Clones & Git History

```sh
# Single-repo α-renamed clone detection (C/Lean/Python/JS/TS)
auditor mdl src/ --intra --strict

# Joint MDL compression check across files
auditor mdl --group --alpha --lang c file_a.c file_b.c

# Temporal Git history: storage baggage, dead blobs, regime switches, joint revision MDL, buried orphans
auditor mdl --history . --top-orphans 10 --out-json /tmp/mdl_history.json --out-md /tmp/mdl_history.md
```

### Compression-to-NP Phase Transition Scan

```sh
# Single directory (carry-aware MC, stripped/IR α-MDL, F₂-Gauss vs Z3 QF_BV blindspot separation)
auditor phase src/ --out-md /tmp/phase.md --out-json /tmp/phase.json

# Multi-repo empirical sweep
auditor phase --root /path/to/repos --max-files 40 --timeout-ms 35 --out-md /tmp/phase_sweep.md --out-json /tmp/phase_sweep.json
```

### Native MCP Server (stdio JSON-RPC 2.0)

```sh
# Exposes 5 paginated tools with provenance tags (auditor_phase_snippet, auditor_h1_probe, auditor_bug_check, auditor_mdl_check, auditor_scan_repo)
auditor mcp
```

## 3. Machine-Readable Output

All core subcommands support `--out-json <path>` (and `--out-md <path>` for `mdl`, `mdl --history`, and `phase`). Prefer `--strict` in automated fix loops and stop only when exit status is `0`.

## 4. Common Failure Triage

- **`LLVM-NULL-DEREF`**: Pre-allocate dynamic buffers or guard nullable returns before loops/dereferences.
- **`GPU-DIVERGENT-BARRIER` / `GPU-WARP-RAW-RACE`**: Move `workgroupBarrier()` / `threadgroup_barrier()` out of thread-divergent branches and insert barriers between shared-memory write and read phases.
- **`WASM-IMPORT-VIOLATION` / `WASM-PATH-LEAK`**: Compile freestanding (`-ffreestanding -nostdlib`) with zero host imports and strip debug/local absolute paths.
- **`MDL-DUP`**: Factor repeated logic into one shared helper/module instead of renaming variables in copied code.
- **Sibling header errors**: Pass `AUDITOR_SIBLING_ROOT=/path/to/parent`.
