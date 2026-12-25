#include "auditor.h"
#include <dirent.h>
#include <errno.h>
#include <sys/stat.h>
#include <unistd.h>

static const char *flag_val(int *idx, int argc, char **argv, const char *flag) {
    const char *a = argv[*idx];
    size_t fl = strlen(flag);
    if (strcmp(a, flag) == 0) {
        if (*idx + 1 < argc) return argv[++(*idx)];
        fprintf(stderr, "error: missing argument for %s\n", flag);
        exit(2);
    }
    if (strncmp(a, flag, fl) == 0 && a[fl] == '=') return a + fl + 1;
    return NULL;
}

static void write_json_out(const char *path, const AudJson *j) {
    char *s = aud_json_dump(j, true, false);
    if (!s) return;
    aud_write_file(path, s, strlen(s));
    free(s);
}

static char *resolve_repo_arg(const char *chdir_arg, const char *repo_arg) {
    const char *raw = (repo_arg && *repo_arg) ? repo_arg : ((chdir_arg && *chdir_arg) ? chdir_arg : ".");
    char *exp = aud_expand_user(raw);
    char *rp = aud_realpath(exp);
    free(exp);
    return rp ? rp : aud_xstrdup(raw);
}

static void print_usage(void) {
    printf("Auditor v%s (C17, 100%% Pure-Static) -- Ring-0 ASM, LLVM SSA Bug/CT, GPU WarpDRF, a-MDL & Repo Hygiene\n\n"
           "Usage: auditor <COMMAND>\n\n"
           "Commands:\n"
           "  scan     6-rule static hygiene audit (`-C <dir>`, `--bugs` (NSW on by default, `--no-check-nsw`), `--exposed-only`, `--strict`)\n"
           "  bug      Compile C/C++ into temp LLVM SSA (-O1) and hunt NULL/OOB/Div0/Shift/UAF/Leaks + `--check-nsw`\n"
           "  ct       Compile C into temp LLVM SSA (-O2/-O3) and audit constant-time, Spectre-v1 & SECRET_MODULAR_NSW\n"
           "  wasm     Pure-C17 WebAssembly binary & bytecode verifier (`--ring0`, `--max-bytes`, `--max-pages`, `--no-path-leaks`)\n"
           "  lean     Lean 4 hygiene & pure-Init verifier (`--pure-init`, `--no-olean`, `--forbid <csv>`, `--deny-pattern <pat>`)\n"
           "  refine   LLVM SSA (-O1/-O2) <-> pure-Init Lean 4 Z3 QF_BV equivalence verifier (`--fn`, `--spec`, `--pre`, `--strict`)\n"
           "  gpu      Pure-static GPU compute shader WarpDRF & 32-bank conflict audit (.metal / .wgsl / .cu)\n"
           "  asm      Disassemble & audit .o objects (Pure-GPR, zero-undef, max-stack, dups, `--ring0-gate`, `--check-cross-tu`)\n"
           "  mdl      Structural a-MDL cross/intra-repo clone (`--intra`), ecosystem compression, `--group` & `--history` audit\n"
           "  fleet    Cross-repo `scan` aggregation with optional `--mdl`, `--with-intra`, `--strict`\n"
           "  phase    Compression-to-NP phase scan (a-MDL rho_alpha, LLVM IR mu/betti1, bounded Z3 conflicts, Spearman r_s)\n"
           "  mcp      Native pure-C17 stdio JSON-RPC 2.0 MCP server with paginated tools & provenance\n",
           AUD_VERSION);
}

static AudJson *build_scan_json(const char *repo_path, const AudFactBase *fb,
                                const AudProverResult *pr, const AudJson *bug_j) {
    AudJson *root = aud_jobj();
    aud_jobj_set(root, "repo_name", aud_jstr(aud_basename(repo_path)));
    aud_jobj_set(root, "pure_static", aud_jbool(true));
    aud_jobj_set(root, "executed_target_code", aud_jbool(false));
    aud_jobj_set(root, "fact_counts", aud_fact_counts_json(fb));
    aud_jobj_set(root, "prover", aud_prover_to_json(pr));
    aud_jobj_set(root, "bug_hunter", bug_j ? aud_jclone(bug_j) : aud_jnull());
    return root;
}

static char *render_scan_md(const char *repo_path, const AudProverResult *pr, const AudJson *bug_j) {
    AudStr sb;
    aud_sb_init(&sb);
    aud_sb_printf(&sb, "# Auditor Report -- `%s`\n\n", aud_basename(repo_path));
    aud_sb_printf(&sb, "- **Proved**: `%zu` | **Violated**: `%zu` | **N/A**: `%zu`\n",
                  pr->proved, pr->violated, pr->not_applicable);
    if (bug_j) {
        AudJson *fnds = aud_jobj_get(bug_j, "findings");
        aud_sb_printf(&sb, "- **LLVM SSA**: compiled=`%lld`, functions=`%lld`, findings=`%zu`\n",
                      (long long)aud_jobj_int(bug_j, "files_compiled", 0),
                      (long long)aud_jobj_int(bug_j, "functions_analyzed", 0),
                      fnds ? fnds->u.arr.len : 0);
    }
    aud_sb_puts(&sb, "\n| Proof ID | Axis | Engine | Status | Statement |\n| :--- | :---: | :--- | :---: | :--- |\n");
    for (size_t i = 0; i < pr->nproofs; i++) {
        aud_sb_printf(&sb, "| `%s` | %s | `%s` | **%s** | %s |\n",
                      pr->proofs[i].proof_id, pr->proofs[i].axis,
                      pr->proofs[i].engine, pr->proofs[i].status, pr->proofs[i].statement);
    }
    return aud_sb_take(&sb);
}

static int cmd_scan(int argc, char **argv) {
    const char *chdir_arg = NULL;
    const char *repo_arg = NULL;
    const char *threat_model = NULL;
    const char *out_json = NULL;
    const char *out_md = NULL;
    bool bugs = false, check_nsw = true, exposed_only = false, inc_untr = false, strict = false;

    for (size_t ui = 2u; ui < (size_t)argc; ui++) {
        int i = (int)ui;
        const char *v;
        if (strcmp(argv[ui], "--bugs") == 0) bugs = true;
        else if (strcmp(argv[ui], "--check-nsw") == 0) check_nsw = true;
        else if (strcmp(argv[ui], "--no-check-nsw") == 0) check_nsw = false;
        else if (strcmp(argv[ui], "--exposed-only") == 0) exposed_only = true;
        else if (strcmp(argv[ui], "--include-untracked") == 0) inc_untr = true;
        else if (strcmp(argv[ui], "--strict") == 0) strict = true;
        else if ((v = flag_val(&i, argc, argv, "-C")) != NULL) { chdir_arg = v; ui = (size_t)i; }
        else if ((v = flag_val(&i, argc, argv, "--chdir")) != NULL) { chdir_arg = v; ui = (size_t)i; }
        else if ((v = flag_val(&i, argc, argv, "--repo")) != NULL) { repo_arg = v; ui = (size_t)i; }
        else if ((v = flag_val(&i, argc, argv, "--threat-model")) != NULL) { threat_model = v; ui = (size_t)i; }
        else if ((v = flag_val(&i, argc, argv, "--out-json")) != NULL) { out_json = v; ui = (size_t)i; }
        else if ((v = flag_val(&i, argc, argv, "--out-md")) != NULL) { out_md = v; ui = (size_t)i; }
        else if (argv[ui][0] != '-') chdir_arg = argv[ui];
        else { fprintf(stderr, "error: unknown option %s\n", argv[ui]); return 2; }
    }

    char *repo = resolve_repo_arg(chdir_arg, repo_arg);
    double t0 = aud_now_ms();
    AudFactBase *fb = aud_extract_repo_facts(repo, true, inc_untr);
    AudProverResult *pr = aud_run_static_proofs(fb);

    AudJson *bug_j = NULL;
    if (bugs) {
        AudBugOpts bopts = {
            .check_nsw = check_nsw,
            .exposed_only = exposed_only,
            .include_cpp = true,
            .include_tests = false,
            .max_files = 0,
            .extra_includes = NULL,
            .extra_defines = NULL,
            .subpaths = NULL,
            .threat_model_path = threat_model
        };
        bug_j = aud_hunt_bugs(repo, &bopts);
    }

    if (out_json && *out_json) {
        AudJson *sj = build_scan_json(repo, fb, pr, bug_j);
        write_json_out(out_json, sj);
        aud_jfree(sj);
    }
    if (out_md && *out_md) {
        char *md = render_scan_md(repo, pr, bug_j);
        aud_write_file(out_md, md, strlen(md));
        free(md);
    }

    size_t bug_cnt = 0;
    if (bug_j) {
        AudJson *fnds = aud_jobj_get(bug_j, "findings");
        if (fnds && fnds->kind == AUD_JSON_ARR) bug_cnt = fnds->u.arr.len;
    }

    printf("[AUDITOR v%s] %s proved=%zu violated=%zu na=%zu bugs=%zu (%.1f ms)\n",
           AUD_VERSION, aud_basename(repo), pr->proved, pr->violated, pr->not_applicable,
           bug_cnt, aud_now_ms() - t0);
    for (size_t i = 0; i < pr->nproofs; i++) {
        if (strcmp(pr->proofs[i].status, "VIOLATION") == 0) {
            printf("  [VIOLATION] %s: %s\n", pr->proofs[i].proof_id, pr->proofs[i].statement);
            for (size_t vi = 0; vi < pr->proofs[i].violations.len && vi < 5; vi++) {
                printf("    - %s\n", pr->proofs[i].violations.items[vi]);
            }
        }
    }

    bool fail = strict && (pr->violated > 0 || bug_cnt > 0);
    aud_jfree(bug_j);
    aud_prover_result_free(pr);
    aud_fact_base_free(fb);
    free(repo);
    return fail ? 1 : 0;
}

static int cmd_bug(int argc, char **argv) {
    const char *target = ".", *threat_model = NULL, *out_json = NULL;
    bool check_nsw = false, exposed_only = false, strict = false;
    bool include_cpp = true, include_tests = true;
    size_t max_files = 0;
    AudStrVec incs, defs;
    aud_sv_init(&incs); aud_sv_init(&defs);

    for (int i = 2; i < argc; i++) {
        const char *v;
        if (strcmp(argv[i], "--check-nsw") == 0) check_nsw = true;
        else if (strcmp(argv[i], "--exposed-only") == 0) exposed_only = true;
        else if (strcmp(argv[i], "--strict") == 0) strict = true;
        else if (strcmp(argv[i], "--no-cpp") == 0) include_cpp = false;
        else if (strcmp(argv[i], "--cpp") == 0) include_cpp = true;
        else if (strcmp(argv[i], "--include-tests") == 0) include_tests = true;
        else if (strcmp(argv[i], "--exclude-tests") == 0) include_tests = false;
        else if ((v = flag_val(&i, argc, argv, "-I")) != NULL) aud_sv_push(&incs, v);
        else if (strncmp(argv[i], "-I", 2) == 0 && argv[i][2]) aud_sv_push(&incs, argv[i] + 2);
        else if ((v = flag_val(&i, argc, argv, "--include")) != NULL) aud_sv_push(&incs, v);
        else if ((v = flag_val(&i, argc, argv, "-D")) != NULL) aud_sv_push(&defs, v);
        else if (strncmp(argv[i], "-D", 2) == 0 && argv[i][2]) aud_sv_push(&defs, argv[i] + 2);
        else if ((v = flag_val(&i, argc, argv, "--define")) != NULL) aud_sv_push(&defs, v);
        else if ((v = flag_val(&i, argc, argv, "--max-files")) != NULL) max_files = (size_t)atol(v);
        else if ((v = flag_val(&i, argc, argv, "--threat-model")) != NULL) threat_model = v;
        else if ((v = flag_val(&i, argc, argv, "--out-json")) != NULL) out_json = v;
        else if (argv[i][0] != '-') target = argv[i];
        else { fprintf(stderr, "error: unknown option %s\n", argv[i]); aud_sv_free(&incs); aud_sv_free(&defs); return 2; }
    }

    AudBugOpts opts = {
        .check_nsw = check_nsw,
        .exposed_only = exposed_only,
        .include_cpp = include_cpp,
        .include_tests = include_tests,
        .max_files = max_files,
        .extra_includes = &incs,
        .extra_defines = &defs,
        .subpaths = NULL,
        .threat_model_path = threat_model
    };
    AudJson *res = aud_hunt_bugs(target, &opts);
    if (!res) { aud_sv_free(&incs); aud_sv_free(&defs); return 1; }
    if (out_json && *out_json) write_json_out(out_json, res);

    AudJson *fnds = aud_jobj_get(res, "findings");
    AudJson *stale = aud_jobj_get(res, "stale_suppressions");
    AudJson *inval = aud_jobj_get(res, "invalid_suppressions");
    size_t nf = fnds ? fnds->u.arr.len : 0;
    size_t nst = stale ? stale->u.arr.len : 0;
    size_t ninv = inval ? inval->u.arr.len : 0;
    int64_t ncomp = aud_jobj_int(res, "files_compiled", 0);
    int64_t nskip = aud_jobj_int(res, "files_skipped", 0);

    printf("[AUDITOR-BUG v%s] compiled=%lld skipped=%lld functions=%lld z3_refuted=%lld findings=%zu\n",
           AUD_VERSION,
           (long long)ncomp,
           (long long)nskip,
           (long long)aud_jobj_int(res, "functions_analyzed", 0),
           (long long)aud_jobj_int(res, "z3_refuted_count", 0), nf);
    for (size_t i = 0; i < nf && i < 20; i++) {
        AudJson *f = fnds->u.arr.items[i];
        printf("  [%s] %s:%lld (%s): %s\n",
               aud_jobj_str(f, "bug_id", ""),
               aud_jobj_str(f, "file", ""),
               (long long)aud_jobj_int(f, "line", 0),
               aud_jobj_str(f, "func", ""),
               aud_jobj_str(f, "message", ""));
    }

    aud_jfree(res);
    aud_sv_free(&incs);
    aud_sv_free(&defs);
    return (strict && (nf > 0 || nst > 0 || ninv > 0 || ncomp == 0 || nskip > 0)) ? 1 : 0;
}

static int cmd_ct(int argc, char **argv) {
    const char *target = ".", *out_json = NULL, *opt_flag = "-O2";
    bool strict = false;
    AudStrVec incs, fns;
    aud_sv_init(&incs); aud_sv_init(&fns);

    for (int i = 2; i < argc; i++) {
        const char *v;
        if (strcmp(argv[i], "--strict") == 0) strict = true;
        else if (strcmp(argv[i], "--o3") == 0) opt_flag = "-O3";
        else if ((v = flag_val(&i, argc, argv, "--opt")) != NULL) opt_flag = v;
        else if ((v = flag_val(&i, argc, argv, "-I")) != NULL) aud_sv_push(&incs, v);
        else if ((v = flag_val(&i, argc, argv, "--include")) != NULL) aud_sv_push(&incs, v);
        else if ((v = flag_val(&i, argc, argv, "--fns")) != NULL ||
                 (v = flag_val(&i, argc, argv, "--fn")) != NULL) {
            char *copy = aud_xstrdup(v), *save = NULL;
            for (char *t = strtok_r(copy, ",", &save); t; t = strtok_r(NULL, ",", &save)) aud_sv_push(&fns, t);
            free(copy);
        }
        else if ((v = flag_val(&i, argc, argv, "--out-json")) != NULL) out_json = v;
        else if (argv[i][0] != '-') target = argv[i];
        else { fprintf(stderr, "error: unknown option %s\n", argv[i]); aud_sv_free(&incs); aud_sv_free(&fns); return 2; }
    }

    AudJson *res = aud_ct_run_opt(target, &incs, fns.len ? &fns : NULL, opt_flag);
    if (!res) { aud_sv_free(&incs); aud_sv_free(&fns); return 1; }
    if (out_json && *out_json) write_json_out(out_json, res);

    AudJson *viols = aud_jobj_get(res, "violations");
    size_t nv = viols ? viols->u.arr.len : 0;
    printf("[AUDITOR-CT v%s] compiled=%lld functions=%lld verified=%lld violations=%zu\n",
           AUD_VERSION,
           (long long)aud_jobj_int(res, "files_compiled", 0),
           (long long)aud_jobj_int(res, "functions_analyzed", 0),
           (long long)aud_jobj_int(res, "verified_functions", 0), nv);
    for (size_t i = 0; i < nv && i < 20; i++) {
        AudJson *vo = viols->u.arr.items[i];
        printf("  [%s] %s (%s): %s\n",
               aud_jobj_str(vo, "kind", ""),
               aud_jobj_str(vo, "file", ""),
               aud_jobj_str(vo, "function", ""),
               aud_jobj_str(vo, "instruction", ""));
    }

    aud_jfree(res); aud_sv_free(&incs); aud_sv_free(&fns);
    return (strict && nv > 0) ? 1 : 0;
}

static void print_wasm_usage(void) {
    printf("Usage: auditor wasm <path...> [--ring0] [--max-bytes <N>] [--max-pages <N>] [--allow-path-leaks | --no-path-leaks] [--json] [--out-json <path>] [--strict]\n");
}

static bool parse_u64_arg(const char *v, uint64_t *out) {
    if (!v || !*v || v[0] < '0' || v[0] > '9') return false;
    errno = 0;
    char *end = NULL;
    unsigned long long val = strtoull(v, &end, 10);
    if (errno == ERANGE || !end || *end != '\0') return false;
    *out = (uint64_t)val;
    return true;
}

static int cmd_wasm(int argc, char **argv) {
    AudStrVec paths;
    aud_sv_init(&paths);
    AudWasmOpts opts = {
        .ring0 = false,
        .no_path_leaks = true,
        .max_bytes = 0u,
        .max_pages = 0u,
    };
    bool json_stdout = false, strict = false;
    const char *out_json = NULL;

    for (int i = 2; i < argc; i++) {
        const char *v;
        if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
            print_wasm_usage();
            aud_sv_free(&paths);
            return 0;
        } else if (strcmp(argv[i], "--ring0") == 0) {
            opts.ring0 = true;
        } else if (strcmp(argv[i], "--allow-path-leaks") == 0) {
            opts.no_path_leaks = false;
        } else if (strcmp(argv[i], "--no-path-leaks") == 0) {
            opts.no_path_leaks = true;
        } else if ((v = flag_val(&i, argc, argv, "--max-bytes")) != NULL) {
            uint64_t lim = 0u;
            if (!parse_u64_arg(v, &lim)) {
                fprintf(stderr, "error: invalid --max-bytes value `%s`\n", v);
                aud_sv_free(&paths);
                return 2;
            }
            opts.max_bytes = lim;
        } else if ((v = flag_val(&i, argc, argv, "--max-pages")) != NULL) {
            uint64_t lim = 0u;
            if (!parse_u64_arg(v, &lim) || lim > UINT32_MAX) {
                fprintf(stderr, "error: invalid --max-pages value `%s`\n", v);
                aud_sv_free(&paths);
                return 2;
            }
            opts.max_pages = (uint32_t)lim;
        } else if (strcmp(argv[i], "--json") == 0) {
            json_stdout = true;
        } else if (strcmp(argv[i], "--strict") == 0) {
            strict = true;
        } else if ((v = flag_val(&i, argc, argv, "--out-json")) != NULL) {
            out_json = v;
        } else if (argv[i][0] != '-') {
            aud_sv_push(&paths, argv[i]);
        } else {
            fprintf(stderr, "error: unknown option %s\n", argv[i]);
            aud_sv_free(&paths);
            return 2;
        }
    }

    if (paths.len == 0) {
        fprintf(stderr, "error: wasm requires at least one <path...>\n");
        print_wasm_usage();
        aud_sv_free(&paths);
        return 2;
    }

    AudJson *res = aud_wasm_run(&paths, &opts);
    aud_sv_free(&paths);
    if (!res) return 1;
    if (out_json && *out_json) write_json_out(out_json, res);

    bool ok = aud_jobj_bool(res, "ok", false);
    if (json_stdout) {
        char *s = aud_json_dump(res, true, false);
        printf("%s\n", s ? s : "{}");
        free(s);
    } else {
        AudJson *viols = aud_jobj_get(res, "violations");
        size_t nv = (viols && viols->kind == AUD_JSON_ARR) ? viols->u.arr.len : 0;
        printf("[AUDITOR-WASM v%s] files=%lld ok=%s violations=%zu\n",
               AUD_VERSION,
               (long long)aud_jobj_int(res, "files_audited", 0),
               ok ? "true" : "false",
               nv);
        AudJson *files = aud_jobj_get(res, "files");
        if (files && files->kind == AUD_JSON_ARR) {
            for (size_t i = 0; i < files->u.arr.len; i++) {
                AudJson *f = files->u.arr.items[i];
                if (!f || f->kind != AUD_JSON_OBJ) continue;
                bool fok = aud_jobj_bool(f, "ok", false);
                printf("  [%s] %s size=%lldB imp=%lld exp=%lld pages=%lld/%lld f=%lld simd=%lld ci=%lld grow=%lld leaks=%lld\n",
                       fok ? "OK" : "FAIL",
                       aud_jobj_str(f, "path", ""),
                       (long long)aud_jobj_int(f, "size_bytes", 0),
                       (long long)aud_jobj_int(f, "import_count", 0),
                       (long long)aud_jobj_int(f, "export_count", 0),
                       (long long)aud_jobj_int(f, "initial_pages", 0),
                       (long long)aud_jobj_int(f, "max_pages", 0),
                       (long long)aud_jobj_int(f, "float_ops", 0),
                       (long long)aud_jobj_int(f, "simd_ops", 0),
                       (long long)aud_jobj_int(f, "call_indirect_ops", 0),
                       (long long)aud_jobj_int(f, "memory_grow_ops", 0),
                       (long long)aud_jobj_int(f, "path_leaks", 0));
            }
        }
        if (viols && viols->kind == AUD_JSON_ARR) {
            for (size_t i = 0; i < viols->u.arr.len && i < 50; i++) {
                AudJson *it = viols->u.arr.items[i];
                if (it && it->kind == AUD_JSON_STR && it->u.sval) {
                    printf("  [VIOLATION] %s\n", it->u.sval);
                }
            }
        }
    }

    aud_jfree(res);
    return (strict && !ok) ? 1 : 0;
}

static int cmd_gpu(int argc, char **argv) {
    const char *target = ".", *out_json = NULL, *out_md = NULL;
    bool strict = false;
    for (int i = 2; i < argc; i++) {
        const char *v;
        if (strcmp(argv[i], "--strict") == 0) strict = true;
        else if ((v = flag_val(&i, argc, argv, "--out-json")) != NULL) out_json = v;
        else if ((v = flag_val(&i, argc, argv, "--out-md")) != NULL) out_md = v;
        else if (argv[i][0] != '-') target = argv[i];
        else { fprintf(stderr, "error: unknown option %s\n", argv[i]); return 2; }
    }
    AudJson *res = aud_gpu_run(target);
    if (!res) return 1;
    if (out_json && *out_json) write_json_out(out_json, res);
    if (out_md && *out_md) {
        AudStr sb; aud_sb_init(&sb);
        aud_sb_printf(&sb, "# GPU Shader Audit\n- files=%lld kernels=%lld vetos=%lld warns=%lld\n",
                      (long long)aud_jobj_int(res, "files_scanned", 0),
                      (long long)aud_jobj_int(res, "kernels_analyzed", 0),
                      (long long)aud_jobj_int(res, "total_vetos", 0),
                      (long long)aud_jobj_int(res, "total_warns", 0));
        aud_write_file(out_md, sb.data, sb.len);
        aud_sb_free(&sb);
    }
    int64_t vetos = aud_jobj_int(res, "total_vetos", 0);
    printf("[AUDITOR-GPU v%s] files=%lld kernels=%lld vetos=%lld warns=%lld max_bank_conflict=%lld\n",
           AUD_VERSION,
           (long long)aud_jobj_int(res, "files_scanned", 0),
           (long long)aud_jobj_int(res, "kernels_analyzed", 0),
           (long long)vetos,
           (long long)aud_jobj_int(res, "total_warns", 0),
           (long long)aud_jobj_int(res, "max_bank_conflict", 0));
    aud_jfree(res);
    return (strict && vetos > 0) ? 1 : 0;
}

static void print_asm_usage(void) {
    printf("Usage: auditor asm <path...> [--pure-gpr] [--zero-undef] [--max-stack <bytes>] [--check-dups] [--check-convergence] [--check-cross-tu] [--min-func-insns <N>] [--min-span <N>] [--ring0-gate] [--flow-core <dir>] [--json] [--out-json <path>] [--strict]\n");
}

static bool parse_pos_u64_arg(const char *v, uint64_t *out) {
    if (!v || !*v || v[0] < '0' || v[0] > '9') return false;
    errno = 0;
    char *end = NULL;
    unsigned long long val = strtoull(v, &end, 10);
    if (errno == ERANGE || !end || *end != '\0' || val == 0ULL) return false;
    *out = (uint64_t)val;
    return true;
}

static int cmd_asm(int argc, char **argv) {
    AudStrVec paths;
    aud_sv_init(&paths);
    AudAsmOpts opts = {0};
    bool json_stdout = false, strict = false;
    const char *out_json = NULL;

    for (int i = 2; i < argc; i++) {
        const char *v;
        if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
            print_asm_usage();
            aud_sv_free(&paths);
            return 0;
        } else if (strcmp(argv[i], "--pure-gpr") == 0) {
            opts.pure_gpr = true;
        } else if (strcmp(argv[i], "--zero-undef") == 0) {
            opts.zero_undef = true;
        } else if (strcmp(argv[i], "--check-dups") == 0) {
            opts.check_dups = true;
        } else if (strcmp(argv[i], "--check-convergence") == 0) {
            opts.check_convergence = true;
        } else if (strcmp(argv[i], "--check-cross-tu") == 0) {
            opts.check_cross_tu = true;
        } else if ((v = flag_val(&i, argc, argv, "--min-func-insns")) != NULL) {
            uint64_t lim = 0;
            if (!parse_pos_u64_arg(v, &lim)) {
                fprintf(stderr, "error: invalid --min-func-insns value `%s`\n", v);
                aud_sv_free(&paths);
                return 2;
            }
            opts.min_func_insns = lim;
        } else if ((v = flag_val(&i, argc, argv, "--min-span")) != NULL) {
            uint64_t lim = 0;
            if (!parse_pos_u64_arg(v, &lim)) {
                fprintf(stderr, "error: invalid --min-span value `%s`\n", v);
                aud_sv_free(&paths);
                return 2;
            }
            opts.min_span_insns = lim;
        } else if (strcmp(argv[i], "--ring0-gate") == 0) {
            opts.pure_gpr = true;
            opts.zero_undef = true;
            opts.check_dups = true;
            opts.check_convergence = true;
            if (!opts.has_max_stack) {
                opts.has_max_stack = true;
                opts.max_stack_bytes = 8192u;
            }
        } else if ((v = flag_val(&i, argc, argv, "--flow-core")) != NULL) {
            opts.flow_core_dir = v;
        } else if (strcmp(argv[i], "--json") == 0) {
            json_stdout = true;
        } else if (strcmp(argv[i], "--strict") == 0) {
            strict = true;
        } else if ((v = flag_val(&i, argc, argv, "--max-stack")) != NULL) {
            if (!*v || *v == '-') {
                fprintf(stderr, "error: invalid --max-stack value `%s`\n", v);
                aud_sv_free(&paths);
                return 2;
            }
            char *end = NULL;
            unsigned long long lim = strtoull(v, &end, 10);
            if (!end || *end != '\0') {
                fprintf(stderr, "error: invalid --max-stack value `%s`\n", v);
                aud_sv_free(&paths);
                return 2;
            }
            opts.has_max_stack = true;
            opts.max_stack_bytes = (uint64_t)lim;
        } else if ((v = flag_val(&i, argc, argv, "--out-json")) != NULL) {
            out_json = v;
        } else if (argv[i][0] != '-') {
            aud_sv_push(&paths, argv[i]);
        } else {
            fprintf(stderr, "error: unknown option %s\n", argv[i]);
            aud_sv_free(&paths);
            return 2;
        }
    }

    if (paths.len == 0) {
        fprintf(stderr, "error: asm requires at least one <path...>\n");
        print_asm_usage();
        aud_sv_free(&paths);
        return 2;
    }

    AudJson *res = aud_asm_run(&paths, &opts);
    aud_sv_free(&paths);
    if (!res) return 1;
    if (out_json && *out_json) write_json_out(out_json, res);

    bool ok = aud_jobj_bool(res, "ok", false);
    if (json_stdout) {
        char *s = aud_json_dump(res, true, false);
        printf("%s\n", s ? s : "{}");
        free(s);
    } else {
        printf("[AUDITOR-ASM v%s] files=%lld functions=%lld instructions=%lld distinct=%lld "
               "back_br=%lld csel=%lld max_stack=%lld undef=%lld fp_simd=%lld div=%lld "
               "indirect_br=%lld dups=%lld iso_clusters=%lld conv_cand=%lld novel=%lld "
               "func_iso=%lld inline_iso=%lld ok=%s\n",
               AUD_VERSION,
               (long long)aud_jobj_int(res, "files_analyzed", 0),
               (long long)aud_jobj_int(res, "functions", 0),
               (long long)aud_jobj_int(res, "instructions", 0),
               (long long)aud_jobj_int(res, "distinct_mnemonics", 0),
               (long long)aud_jobj_int(res, "backward_branches", 0),
               (long long)aud_jobj_int(res, "csel_count", 0),
               (long long)aud_jobj_int(res, "max_stack_bytes", 0),
               (long long)aud_jobj_int(res, "undef_count", 0),
               (long long)aud_jobj_int(res, "fp_simd_count", 0),
               (long long)aud_jobj_int(res, "div_count", 0),
               (long long)aud_jobj_int(res, "indirect_br_count", 0),
               (long long)aud_jobj_int(res, "duplicate_count", 0),
               (long long)aud_jobj_int(res, "isomorphic_cluster_count", 0),
               (long long)aud_jobj_int(res, "flow_core_candidate_count", 0),
               (long long)aud_jobj_int(res, "novel_primitive_count", 0),
               (long long)aud_jobj_int(res, "func_iso_cluster_count", 0),
               (long long)aud_jobj_int(res, "inline_iso_span_count", 0),
               ok ? "true" : "false");
        AudJson *viols = aud_jobj_get(res, "violations");
        size_t nv = (viols && viols->kind == AUD_JSON_ARR) ? viols->u.arr.len : 0;
        for (size_t i = 0; i < nv && i < 20; i++) {
            AudJson *item = viols->u.arr.items[i];
            if (item && item->kind == AUD_JSON_STR) {
                printf("  [VIOLATION] %s\n", item->u.sval);
            }
        }
        AudJson *dups = aud_jobj_get(res, "duplicates");
        size_t nd = (dups && dups->kind == AUD_JSON_ARR) ? dups->u.arr.len : 0;
        for (size_t i = 0; i < nd && i < 20; i++) {
            AudJson *dg = dups->u.arr.items[i];
            printf("  [DUP] %s count=%lld size_mismatch=%s sha256_mismatch=%s\n",
                   aud_jobj_str(dg, "basename", ""),
                   (long long)aud_jobj_int(dg, "count", 0),
                   aud_jobj_bool(dg, "size_mismatch", false) ? "true" : "false",
                   aud_jobj_bool(dg, "sha256_mismatch", false) ? "true" : "false");
        }
    }

    int64_t files_analyzed = aud_jobj_int(res, "files_analyzed", 0);
    aud_jfree(res);
    if (files_analyzed == 0) return 1;
    return (strict && !ok) ? 1 : 0;
}

typedef struct {
    const AudStrVec *paths;
    AudFactBase **fbs;
    AudProverResult **prs;
} FleetParCtx;

static void fleet_worker(size_t idx, void *arg) {
    FleetParCtx *c = (FleetParCtx *)arg;
    c->fbs[idx] = aud_extract_repo_facts(c->paths->items[idx], true, false);
    c->prs[idx] = aud_run_static_proofs(c->fbs[idx]);
}

static char *render_mdl_md(const AudJson *mdl_j) {
    AudStr sb;
    aud_sb_init(&sb);
    AudJson *sum = aud_jobj_get(mdl_j, "global_mdl_summary");
    aud_sb_printf(&sb, "# Auditor MDL Report\n\n");
    if (sum) {
        AudJson *bpt = aud_jobj_get(sum, "compressed_bytes_per_lean_theorem");
        aud_sb_printf(&sb,
                      "- **Logic Files**: `%lld` | **Logic LOC**: `%lld`\n"
                      "- **Raw Bytes**: `%lld` | **Fast-MDL Bytes**: `%lld`\n"
                      "- **Lean Theorems**: `%lld` | **Bytes / Lean Thm**: `%.2f`\n"
                      "- **Cross-Repo Duplicate Logic Pairs**: `%lld`\n",
                      (long long)aud_jobj_int(sum, "total_logic_files", 0),
                      (long long)aud_jobj_int(sum, "total_logic_loc", 0),
                      (long long)aud_jobj_int(sum, "total_raw_bytes", 0),
                      (long long)aud_jobj_int(sum, "total_fast_mdl_bytes", 0),
                      (long long)aud_jobj_int(sum, "total_lean_theorems", 0),
                      (bpt && bpt->kind == AUD_JSON_DBL) ? bpt->u.dval : 0.0,
                      (long long)aud_jobj_int(mdl_j, "duplicate_pairs", 0));
    }
    return aud_sb_take(&sb);
}

static double jnum(const AudJson *obj, const char *key, double def) {
    AudJson *v = aud_jobj_get(obj, key);
    if (!v) return def;
    if (v->kind == AUD_JSON_DBL) return v->u.dval;
    if (v->kind == AUD_JSON_INT) return (double)v->u.ival;
    return def;
}

static char *render_mdl_history_md(const AudJson *hj) {
    AudStr sb;
    aud_sb_init(&sb);
    AudJson *st = aud_jobj_get(hj, "storage");
    AudJson *ce = aud_jobj_get(hj, "commit_entropy");
    aud_sb_printf(&sb, "# Auditor Temporal MDL History Report (%s)\n\n",
                  aud_jobj_str(hj, "repo", ""));
    aud_sb_printf(&sb, "## 1. Storage Baggage\n"
                       "- **HEAD Tracked**: `%lld` bytes (`%lld` files)\n"
                       "- **Git Object Disk**: `%lld` bytes (amp `%.2fx`)\n"
                       "- **Dead Blobs**: `%lld` / `%lld` (`%.1f%%`, `%lld` bytes)\n\n",
                  (long long)aud_jobj_int(hj, "head_tracked_bytes", 0),
                  (long long)(st ? aud_jobj_int(st, "head_files", 0) : 0),
                  (long long)aud_jobj_int(hj, "git_object_bytes", 0),
                  jnum(hj, "storage_amplification", 0.0),
                  (long long)(st ? aud_jobj_int(st, "dead_blobs", 0) : 0),
                  (long long)(st ? aud_jobj_int(st, "unique_reachable_blobs", 0) : 0),
                  (st ? jnum(st, "dead_blob_fraction", 0.0) * 100.0 : 0.0),
                  (long long)(st ? aud_jobj_int(st, "dead_blob_bytes", 0) : 0));
    if (ce) {
        aud_sb_printf(&sb, "## 2. Commit Entropy & Regime Switches\n"
                           "- **Transitions**: `%lld` (`struct=%lld`, `cosmetic=%lld`, `mean_raw_ncd=%.4f`, `mean_alpha_ncd=%.4f`)\n\n",
                      (long long)aud_jobj_int(ce, "evaluated_transitions", 0),
                      (long long)aud_jobj_int(ce, "structural_count", 0),
                      (long long)aud_jobj_int(ce, "cosmetic_noise_count", 0),
                      jnum(ce, "mean_raw_ncd", 0.0),
                      jnum(ce, "mean_alpha_ncd", 0.0));
    }
    AudJson *rs = aud_jobj_get(hj, "regime_switches");
    if (rs && rs->kind == AUD_JSON_ARR && rs->u.arr.len > 0) {
        aud_sb_printf(&sb, "| Commit | Path | raw_ncd | alpha_ncd | alpha_lba | Class |\n"
                           "| --- | --- | ---: | ---: | ---: | --- |\n");
        for (size_t i = 0; i < rs->u.arr.len; i++) {
            AudJson *r = rs->u.arr.items[i];
            aud_sb_printf(&sb, "| `%s` | `%s` | `%.4f` | `%.4f` | `%.1fB` | `%s` |\n",
                          aud_jobj_str(r, "commit", ""),
                          aud_jobj_str(r, "path", ""),
                          jnum(r, "raw_ncd", 0.0),
                          jnum(r, "alpha_ncd", 0.0),
                          jnum(r, "alpha_lba_bytes", 0.0),
                          aud_jobj_str(r, "class", ""));
        }
        aud_sb_printf(&sb, "\n");
    }
    AudJson *mg = aud_jobj_get(hj, "multi_revision_joint_mdl");
    if (mg && mg->kind == AUD_JSON_ARR && mg->u.arr.len > 0) {
        aud_sb_printf(&sb, "## 3. Cross-Revision Joint Alpha-MDL\n\n"
                           "| Path | Revs | Indep | Joint | Savings | Redundancy |\n"
                           "| --- | ---: | ---: | ---: | ---: | ---: |\n");
        for (size_t i = 0; i < mg->u.arr.len; i++) {
            AudJson *g = mg->u.arr.items[i];
            aud_sb_printf(&sb, "| `%s` | `%lld` | `%.1fB` | `%.1fB` | `%+.1fB` | `%.1f%%` |\n",
                          aud_jobj_str(g, "path", ""),
                          (long long)aud_jobj_int(g, "revisions", 0),
                          jnum(g, "sum_indep_bytes", 0.0),
                          jnum(g, "seq_joint_bytes", 0.0),
                          jnum(g, "joint_savings_bytes", 0.0),
                          jnum(g, "redundancy_pct", 0.0));
        }
        aud_sb_printf(&sb, "\n");
    }
    AudJson *bo = aud_jobj_get(hj, "buried_orphans");
    if (bo && bo->kind == AUD_JSON_ARR && bo->u.arr.len > 0) {
        aud_sb_printf(&sb, "## 4. Buried High-Density Orphaned Invariants\n\n"
                           "| Score | Invs | Novelty | Last Commit | Path |\n"
                           "| ---: | ---: | ---: | --- | --- |\n");
        for (size_t i = 0; i < bo->u.arr.len; i++) {
            AudJson *o = bo->u.arr.items[i];
            aud_sb_printf(&sb, "| `%.1f` | `%.1f` | `%.3f` | `%s` | `%s` |\n",
                          jnum(o, "special_density_score", 0.0),
                          jnum(o, "weighted_invariants", 0.0),
                          jnum(o, "novelty_vs_head", 0.0),
                          aud_jobj_str(o, "last_commit", ""),
                          aud_jobj_str(o, "path", ""));
        }
    }
    return aud_sb_take(&sb);
}

static int cmd_mdl(int argc, char **argv) {
    bool is_group = false, is_history = false, alpha = false, intra = false, strict = false;
    const char *lang = "raw", *shared_p = NULL, *out_json = NULL, *out_md = NULL, *hist_repo = NULL;
    size_t top_pairs = 20, max_ncd_eval = 80, max_commits = 40, top_orphans = 10;
    AudStrVec inputs;
    aud_sv_init(&inputs);

    for (int i = 2; i < argc; i++) {
        const char *v;
        if (strcmp(argv[i], "--group") == 0) is_group = true;
        else if (strcmp(argv[i], "--history") == 0) is_history = true;
        else if (strcmp(argv[i], "--alpha") == 0) alpha = true;
        else if (strcmp(argv[i], "--intra") == 0) intra = true;
        else if (strcmp(argv[i], "--strict") == 0) strict = true;
        else if (strcmp(argv[i], "--roots") == 0) continue;
        else if ((v = flag_val(&i, argc, argv, "--lang")) != NULL) lang = v;
        else if ((v = flag_val(&i, argc, argv, "--shared")) != NULL) shared_p = v;
        else if ((v = flag_val(&i, argc, argv, "--out-json")) != NULL) out_json = v;
        else if ((v = flag_val(&i, argc, argv, "--out-md")) != NULL) out_md = v;
        else if ((v = flag_val(&i, argc, argv, "--repo")) != NULL) hist_repo = v;
        else if ((v = flag_val(&i, argc, argv, "--top-pairs")) != NULL) top_pairs = (size_t)atol(v);
        else if ((v = flag_val(&i, argc, argv, "--max-ncd-eval")) != NULL) max_ncd_eval = (size_t)atol(v);
        else if ((v = flag_val(&i, argc, argv, "--max-commits")) != NULL) max_commits = (size_t)atol(v);
        else if ((v = flag_val(&i, argc, argv, "--top-orphans")) != NULL) top_orphans = (size_t)atol(v);
        else if (argv[i][0] != '-') aud_sv_push(&inputs, argv[i]);
        else { fprintf(stderr, "error: unknown option %s\n", argv[i]); aud_sv_free(&inputs); return 2; }
    }

    int exit_code = 0;
    if (is_group) {
        AudMdlGroupOpts opts = { .files = &inputs, .shared_path = shared_p, .lang = lang, .alpha = alpha };
        AudJson *res = aud_mdl_group_run(&opts);
        if (out_json && *out_json) write_json_out(out_json, res);
        bool ok = aud_jobj_bool(res, "ok", false);
        if (!ok) {
            fprintf(stderr, "[AUDITOR-MDL-GROUP] error: %s\n", aud_jobj_str(res, "error", "failed"));
            exit_code = 1;
        } else {
            AudJson *ind = aud_jobj_get(res, "sum_indep_bytes");
            AudJson *seq = aud_jobj_get(res, "seq_joint_bytes");
            AudJson *sav = aud_jobj_get(res, "joint_savings_bytes");
            AudJson *red = aud_jobj_get(res, "redundancy_pct");
            printf("[AUDITOR-MDL-GROUP v%s] files=%lld indep=%.1fB joint=%.1fB savings=%+.1fB (%.1f%%)\n",
                   AUD_VERSION, (long long)aud_jobj_int(res, "count", 0),
                   (ind && ind->kind == AUD_JSON_DBL) ? ind->u.dval : 0.0,
                   (seq && seq->kind == AUD_JSON_DBL) ? seq->u.dval : 0.0,
                   (sav && sav->kind == AUD_JSON_DBL) ? sav->u.dval : 0.0,
                   (red && red->kind == AUD_JSON_DBL) ? red->u.dval : 0.0);
        }
        aud_jfree(res);
        aud_sv_free(&inputs);
        return exit_code;
    }

    if (is_history) {
        const char *rp = hist_repo ? hist_repo : (inputs.len > 0 ? inputs.items[0] : ".");
        AudMdlHistoryOpts opts = { .repo_path = rp, .max_commits = max_commits, .top_orphans = top_orphans };
        AudJson *res = aud_mdl_history_run(&opts);
        if (out_json && *out_json) write_json_out(out_json, res);
        if (out_md && *out_md) {
            char *md = render_mdl_history_md(res);
            aud_write_file(out_md, md, strlen(md));
            free(md);
        }
        AudJson *st = aud_jobj_get(res, "storage");
        AudJson *ce = aud_jobj_get(res, "commit_entropy");
        printf("[AUDITOR-MDL-HISTORY v%s] repo=%s head=%lldB git=%lldB amp=%.2fx dead_blobs=%lld (%.1f%%) commits=%lld (struct=%lld cosmetic=%lld mean_aNCD=%.3f) buried_orphans=%lld\n",
               AUD_VERSION, aud_jobj_str(res, "repo", ""),
               (long long)aud_jobj_int(res, "head_tracked_bytes", 0),
               (long long)aud_jobj_int(res, "git_object_bytes", 0),
               jnum(res, "storage_amplification", 0.0),
               (long long)(st ? aud_jobj_int(st, "dead_blobs", 0) : 0),
               (st ? jnum(st, "dead_blob_fraction", 0.0) * 100.0 : 0.0),
               (long long)aud_jobj_int(res, "commits_analyzed", 0),
               (long long)aud_jobj_int(res, "structural_commits", 0),
               (long long)aud_jobj_int(res, "cosmetic_commits", 0),
               (ce ? jnum(ce, "mean_alpha_ncd", 0.0) : 0.0),
               (long long)aud_jobj_int(res, "orphan_count", 0));

        AudJson *rs = aud_jobj_get(res, "regime_switches");
        if (rs && rs->kind == AUD_JSON_ARR) {
            size_t lim = (rs->u.arr.len < 3u) ? rs->u.arr.len : 3u;
            for (size_t i = 0; i < lim; i++) {
                AudJson *r = rs->u.arr.items[i];
                printf("  [REGIME-SWITCH] %s %s raw_ncd=%.3f alpha_ncd=%.3f alpha_lba=%.1fB (%s)\n",
                       aud_jobj_str(r, "commit", ""), aud_jobj_str(r, "path", ""),
                       jnum(r, "raw_ncd", 0.0), jnum(r, "alpha_ncd", 0.0),
                       jnum(r, "alpha_lba_bytes", 0.0), aud_jobj_str(r, "class", ""));
            }
        }
        AudJson *mg = aud_jobj_get(res, "multi_revision_joint_mdl");
        if (mg && mg->kind == AUD_JSON_ARR) {
            size_t lim = (mg->u.arr.len < 3u) ? mg->u.arr.len : 3u;
            for (size_t i = 0; i < lim; i++) {
                AudJson *g = mg->u.arr.items[i];
                printf("  [REV-MDL-GROUP] %s revs=%lld indep=%.1fB joint=%.1fB savings=%+.1fB (%.1f%%)\n",
                       aud_jobj_str(g, "path", ""),
                       (long long)aud_jobj_int(g, "revisions", 0),
                       jnum(g, "sum_indep_bytes", 0.0), jnum(g, "seq_joint_bytes", 0.0),
                       jnum(g, "joint_savings_bytes", 0.0), jnum(g, "redundancy_pct", 0.0));
            }
        }
        AudJson *bo = aud_jobj_get(res, "buried_orphans");
        if (bo && bo->kind == AUD_JSON_ARR) {
            size_t lim = (bo->u.arr.len < 5u) ? bo->u.arr.len : 5u;
            for (size_t i = 0; i < lim; i++) {
                AudJson *o = bo->u.arr.items[i];
                printf("  [BURIED-ORPHAN] score=%.1f invs=%.1f novelty=%.3f %s %s\n",
                       jnum(o, "special_density_score", 0.0),
                       jnum(o, "weighted_invariants", 0.0),
                       jnum(o, "novelty_vs_head", 0.0),
                       aud_jobj_str(o, "last_commit", ""),
                       aud_jobj_str(o, "path", ""));
            }
        }
        aud_jfree(res);
        aud_sv_free(&inputs);
        return 0;
    }

    if (inputs.len == 0) aud_sv_push(&inputs, ".");
    AudMdlOpts opts = { .roots = &inputs, .top_pairs = top_pairs, .max_ncd_eval = max_ncd_eval, .strict = strict };
    AudJson *res = aud_mdl_run_ex(&opts, intra);
    if (out_json && *out_json) write_json_out(out_json, res);
    if (out_md && *out_md) {
        char *md = render_mdl_md(res);
        aud_write_file(out_md, md, strlen(md));
        free(md);
    }

    AudJson *sum = aud_jobj_get(res, "global_mdl_summary");
    AudJson *bpt = sum ? aud_jobj_get(sum, "compressed_bytes_per_lean_theorem") : NULL;
    AudJson *elp = aud_jobj_get(res, "elapsed_ms");
    int64_t dup_cnt = aud_jobj_int(res, "duplicate_pairs", 0);
    printf("[AUDITOR-MDL v%s] indexed=%lld logic_files=%lld logic_loc=%lld raw=%lldB fast_mdl=%lldB lean_thms=%lld B/thm=%.2f dups=%lld (%.1f ms)\n",
           AUD_VERSION,
           (long long)aud_jobj_int(res, "files_indexed", 0),
           (long long)(sum ? aud_jobj_int(sum, "total_logic_files", 0) : 0),
           (long long)(sum ? aud_jobj_int(sum, "total_logic_loc", 0) : 0),
           (long long)(sum ? aud_jobj_int(sum, "total_raw_bytes", 0) : 0),
           (long long)(sum ? aud_jobj_int(sum, "total_fast_mdl_bytes", 0) : 0),
           (long long)(sum ? aud_jobj_int(sum, "total_lean_theorems", 0) : 0),
           (bpt && bpt->kind == AUD_JSON_DBL) ? bpt->u.dval : 0.0,
           (long long)dup_cnt,
           (elp && elp->kind == AUD_JSON_DBL) ? elp->u.dval : 0.0);

    AudJson *clusters = aud_jobj_get(res, "logic_clusters");
    if (clusters && clusters->kind == AUD_JSON_ARR) {
        for (size_t ci = 0; ci < clusters->u.arr.len; ci++) {
            AudJson *c = clusters->u.arr.items[ci];
            AudJson *dm = aud_jobj_get(c, "delta_mdl_bytes");
            printf("  [CLONE-CLUSTER] [%s] deltaMDL=%+.1fB\n",
                   aud_jobj_str(c, "lang", ""),
                   (dm && dm->kind == AUD_JSON_DBL) ? dm->u.dval : 0.0);
        }
    }
    AudJson *pairs = aud_jobj_get(res, "pairs");
    if (pairs && pairs->kind == AUD_JSON_ARR) {
        for (size_t pi = 0; pi < pairs->u.arr.len; pi++) {
            AudJson *p = pairs->u.arr.items[pi];
            if (!aud_jobj_bool(p, "is_duplicate", false) && pi >= 5) break;
            AudJson *ancd = aud_jobj_get(p, "alpha_ncd");
            AudJson *mib = aud_jobj_get(p, "mi_bytes");
            printf("  %s %s <-> %s | alphaNCD=%.3f MI=%.1fB\n",
                   aud_jobj_bool(p, "is_duplicate", false) ? "[DUP]" : "[PAIR]",
                   aud_jobj_str(p, "a", ""), aud_jobj_str(p, "b", ""),
                   (ancd && ancd->kind == AUD_JSON_DBL) ? ancd->u.dval : 0.0,
                   (mib && mib->kind == AUD_JSON_DBL) ? mib->u.dval : 0.0);
        }
    }
    if (strict && dup_cnt > 0) exit_code = 1;
    aud_jfree(res);
    aud_sv_free(&inputs);
    return exit_code;
}

static int cmd_fleet(int argc, char **argv) {
    const char *root = NULL, *out_json = NULL, *out_md = NULL;
    bool with_mdl = false, with_intra = false, strict = false;
    AudStrVec repos;
    aud_sv_init(&repos);
    for (size_t ui = 2; ui < (size_t)argc; ui++) {
        int i = (int)ui;
        const char *v;
        if (strcmp(argv[ui], "--repos") == 0) {
            while (ui + 1 < (size_t)argc && argv[ui + 1][0] != '-') aud_sv_push(&repos, argv[++ui]);
        }
        else if (strcmp(argv[ui], "--mdl") == 0) with_mdl = true;
        else if (strcmp(argv[ui], "--with-intra") == 0) { with_intra = true; with_mdl = true; }
        else if (strcmp(argv[ui], "--strict") == 0) strict = true;
        else if ((v = flag_val(&i, argc, argv, "--root")) != NULL) { root = v; ui = (size_t)i; }
        else if ((v = flag_val(&i, argc, argv, "--out-json")) != NULL) { out_json = v; ui = (size_t)i; }
        else if ((v = flag_val(&i, argc, argv, "--out-md")) != NULL) { out_md = v; ui = (size_t)i; }
        else { fprintf(stderr, "error: unknown option %s\n", argv[ui]); aud_sv_free(&repos); return 2; }
    }

    AudStrVec abs_repos;
    aud_sv_init(&abs_repos);
    if (repos.len > 0) {
        for (size_t i = 0; i < repos.len; i++) {
            char *rp = aud_realpath(repos.items[i]);
            if (rp && aud_is_dir(rp)) aud_sv_push_owned(&abs_repos, rp);
            else free(rp);
        }
    } else {
        const char *rdir = (root && *root) ? root : "..";
        char *rabs = aud_realpath(rdir);
        DIR *d = opendir(rabs ? rabs : rdir);
        if (d) {
            AudStrVec names;
            aud_sv_init(&names);
            struct dirent *de;
            while ((de = readdir(d)) != NULL) {
                if (de->d_name[0] == '.') continue;
                char *sub = aud_path_join(rabs ? rabs : rdir, de->d_name);
                if (aud_is_dir(sub)) aud_sv_push_owned(&names, sub);
                else free(sub);
            }
            closedir(d);
            aud_sv_sort(&names);
            for (size_t i = 0; i < names.len; i++) aud_sv_push(&abs_repos, names.items[i]);
            aud_sv_free(&names);
        }
        free(rabs);
    }

    size_t n = abs_repos.len;
    AudFactBase **fbs = aud_xcalloc(n ? n : 1, sizeof(AudFactBase *));
    AudProverResult **prs = aud_xcalloc(n ? n : 1, sizeof(AudProverResult *));
    FleetParCtx fctx = { .paths = &abs_repos, .fbs = fbs, .prs = prs };
    if (n > 0) aud_parallel_for(n, fleet_worker, &fctx, 4);

    AudJson *rarr = aud_jarr();
    size_t total_v = 0;
    for (size_t i = 0; i < n; i++) {
        AudJson *rj = aud_jobj();
        aud_jobj_set(rj, "repo_name", aud_jstr(aud_basename(abs_repos.items[i])));
        aud_jobj_set(rj, "fact_counts", aud_fact_counts_json(fbs[i]));
        aud_jobj_set(rj, "prover", aud_prover_to_json(prs[i]));
        aud_jarr_push(rarr, rj);
        total_v += prs[i]->violated;
    }

    AudJson *fleet_j = aud_jobj();
    aud_jobj_set(fleet_j, "repos", rarr);

    AudJson *mdl_j = NULL;
    if (with_mdl) {
        AudMdlOpts mopts = { .roots = &abs_repos, .top_pairs = 20, .max_ncd_eval = with_intra ? 256 : 80, .strict = false };
        mdl_j = aud_mdl_run_ex(&mopts, with_intra);
        aud_jobj_set(fleet_j, "mdl", mdl_j);
    }

    if (out_json && *out_json) write_json_out(out_json, fleet_j);
    if (out_md && *out_md) {
        AudStr sb; aud_sb_init(&sb);
        aud_sb_printf(&sb, "# Fleet Audit Summary (%zu repos, %zu violations)\n", n, total_v);
        aud_write_file(out_md, sb.data, sb.len);
        aud_sb_free(&sb);
    }

    int64_t dup_cnt = mdl_j ? aud_jobj_int(mdl_j, "duplicate_pairs", 0) : 0;
    printf("[AUDITOR-FLEET v%s] repos=%zu violations=%zu\n", AUD_VERSION, n, total_v);
    if (mdl_j) {
        AudJson *msum = aud_jobj_get(mdl_j, "global_mdl_summary");
        AudJson *mbpt = msum ? aud_jobj_get(msum, "compressed_bytes_per_lean_theorem") : NULL;
        printf("[AUDITOR-FLEET-MDL] logic_loc=%lld raw=%lldB fast_mdl=%lldB lean_thms=%lld B/thm=%.2f dups=%lld\n",
               (long long)(msum ? aud_jobj_int(msum, "total_logic_loc", 0) : 0),
               (long long)(msum ? aud_jobj_int(msum, "total_raw_bytes", 0) : 0),
               (long long)(msum ? aud_jobj_int(msum, "total_fast_mdl_bytes", 0) : 0),
               (long long)(msum ? aud_jobj_int(msum, "total_lean_theorems", 0) : 0),
               (mbpt && mbpt->kind == AUD_JSON_DBL) ? mbpt->u.dval : 0.0,
               (long long)dup_cnt);
        if (dup_cnt > 0) {
            AudJson *pairs = aud_jobj_get(mdl_j, "pairs");
            if (pairs && pairs->kind == AUD_JSON_ARR) {
                size_t shown = 0;
                for (size_t pi = 0; pi < pairs->u.arr.len && shown < 10; pi++) {
                    AudJson *p = pairs->u.arr.items[pi];
                    if (!aud_jobj_bool(p, "is_duplicate", false)) continue;
                    AudJson *ancd = aud_jobj_get(p, "alpha_ncd");
                    AudJson *mib = aud_jobj_get(p, "mi_bytes");
                    printf("  [DUP] %s <-> %s | alphaNCD=%.3f MI=%.1fB\n",
                           aud_jobj_str(p, "a", ""), aud_jobj_str(p, "b", ""),
                           (ancd && ancd->kind == AUD_JSON_DBL) ? ancd->u.dval : 0.0,
                           (mib && mib->kind == AUD_JSON_DBL) ? mib->u.dval : 0.0);
                    shown++;
                }
            }
        }
    }

    int exit_code = (strict && (total_v > 0 || dup_cnt > 0)) ? 1 : 0;
    aud_jfree(fleet_j);
    for (size_t i = 0; i < n; i++) {
        aud_prover_result_free(prs[i]);
        aud_fact_base_free(fbs[i]);
    }
    free(fbs); free(prs);
    aud_sv_free(&abs_repos); aud_sv_free(&repos);
    return exit_code;
}

int main(int argc, char **argv) {
    if (argc < 2 || strcmp(argv[1], "-h") == 0 || strcmp(argv[1], "--help") == 0 || strcmp(argv[1], "help") == 0) {
        print_usage();
        return 0;
    }
    if (strcmp(argv[1], "-V") == 0 || strcmp(argv[1], "--version") == 0) {
        printf("auditor %s\n", AUD_VERSION);
        return 0;
    }
    const char *cmd = argv[1];
    if (strcmp(cmd, "scan") == 0) return cmd_scan(argc, argv);
    if (strcmp(cmd, "bug") == 0) return cmd_bug(argc, argv);
    if (strcmp(cmd, "ct") == 0) return cmd_ct(argc, argv);
    if (strcmp(cmd, "wasm") == 0) return cmd_wasm(argc, argv);
    if (strcmp(cmd, "lean") == 0) return aud_cmd_lean(argc, argv);
    if (strcmp(cmd, "refine") == 0) return aud_cmd_refine(argc, argv);
    if (strcmp(cmd, "gpu") == 0) return cmd_gpu(argc, argv);
    if (strcmp(cmd, "asm") == 0) return cmd_asm(argc, argv);
    if (strcmp(cmd, "mdl") == 0) return cmd_mdl(argc, argv);
    if (strcmp(cmd, "fleet") == 0) return cmd_fleet(argc, argv);
    if (strcmp(cmd, "phase") == 0) return aud_cmd_phase(argc, argv);
    if (strcmp(cmd, "mcp") == 0) return aud_cmd_mcp(argc, argv);

    fprintf(stderr, "error: unrecognized subcommand '%s'\n", cmd);
    return 2;
}
