#include "auditor.h"

#include <ctype.h>
#include <dirent.h>
#include <regex.h>
#include <unistd.h>

static const char *const C_SKIP_DIRS[] = {
    "refs", "archive", "tests", "test", "tools", "oracles",
    "experiments", "examples", "fuzz", "bench", "benches", "benchmarks",
    "fixture", "fixtures", "research", NULL
};

static const char *const C_SKIP_DIRS_INC_TESTS[] = {
    "refs", "archive", "tools", "oracles", "experiments", "examples", "fuzz",
    "research", NULL
};

bool aud_is_cpp_path(const char *path) {
    if (!path) return false;
    const char *dot = strrchr(path, '.');
    if (!dot) return false;
    return strcasecmp(dot, ".cpp") == 0 || strcasecmp(dot, ".cc") == 0 ||
           strcasecmp(dot, ".cxx") == 0 || strcasecmp(dot, ".mm") == 0;
}

char *aud_find_clang(bool cpp) {
    const char *env_keys[2] = { cpp ? "CLANGXX" : "CLANG", cpp ? "CXX" : "CC" };
    for (int i = 0; i < 2; i++) {
        const char *v = getenv(env_keys[i]);
        if (v && *v) {
            char *t = aud_trim_dup(v);
            if (*t && aud_is_file(t)) return t;
            free(t);
        }
    }
    const char *fixed_c[] = {"/opt/homebrew/opt/llvm/bin/clang", "/usr/local/bin/clang", "/usr/bin/clang", NULL};
    const char *fixed_cpp[] = {"/opt/homebrew/opt/llvm/bin/clang++", "/usr/local/bin/clang++", "/usr/bin/clang++", NULL};
    const char *const *fixed = cpp ? fixed_cpp : fixed_c;
    for (size_t i = 0; fixed[i]; i++) {
        if (aud_is_file(fixed[i])) return aud_xstrdup(fixed[i]);
    }
    const char *argv[] = {"which", cpp ? "clang++" : "clang", NULL};
    AudStr out; int rc = -1;
    if (aud_exec_readonly(argv, &out, &rc) && rc == 0) {
        aud_sb_trim(&out);
        if (out.len > 0 && aud_is_file(out.data)) return aud_sb_take(&out);
    }
    aud_sb_free(&out);
    return aud_xstrdup(cpp ? "clang++" : "clang");
}

static void push_unique_dir(AudStrVec *dirs, const char *cand) {
    if (cand && *cand && aud_is_dir(cand) && !aud_sv_contains(dirs, cand)) {
        aud_sv_push(dirs, cand);
    }
}

static void split_shell_words(const char *cmd, AudStrVec *out) {
    AudStr cur; aud_sb_init(&cur);
    char quote = 0;
    for (const char *p = cmd; *p; p++) {
        char c = *p;
        if (!quote && (c == '\'' || c == '"')) { quote = c; continue; }
        if (quote && c == quote) { quote = 0; continue; }
        if (!quote && c == '\\' && p[1]) { aud_sb_putc(&cur, *++p); continue; }
        if (!quote && isspace((unsigned char)c)) {
            if (cur.len > 0) { aud_sv_push_owned(out, aud_sb_take(&cur)); aud_sb_init(&cur); }
            continue;
        }
        aud_sb_putc(&cur, c);
    }
    if (cur.len > 0) aud_sv_push_owned(out, aud_sb_take(&cur));
    else aud_sb_free(&cur);
}

static void compile_flags_free(void *p) {
    AudCompileFlags *f = (AudCompileFlags *)p;
    if (!f) return;
    aud_sv_free(&f->includes);
    aud_sv_free(&f->defines);
    free(f->std_flag);
    free(f);
}

void aud_compile_commands_free(AudMap *cc_map) {
    if (!cc_map) return;
    aud_map_free(cc_map, compile_flags_free);
    free(cc_map);
}

AudMap *aud_load_compile_commands(const char *target) {
    AudMap *map = aud_xcalloc(1, sizeof(AudMap));
    aud_map_init(map);
    char *root = aud_is_file(target) ? aud_dirname(target) : aud_xstrdup(target);
    static const char *const CANDS[] = {
        "compile_commands.json", "build/compile_commands.json",
        "out/compile_commands.json", "cmake-build-debug/compile_commands.json",
        "cmake-build-release/compile_commands.json", NULL
    };
    char *db_path = NULL;
    for (size_t i = 0; CANDS[i]; i++) {
        char *p = aud_path_join(root, CANDS[i]);
        if (aud_is_file(p)) { db_path = p; break; }
        free(p);
    }
    if (!db_path) { free(root); return map; }
    char *raw = aud_read_file(db_path, NULL);
    free(db_path);
    if (!raw) { free(root); return map; }
    AudJson *entries = aud_json_parse(raw);
    free(raw);
    if (!entries || entries->kind != AUD_JSON_ARR) {
        aud_jfree(entries); free(root); return map;
    }

    for (size_t ei = 0; ei < entries->u.arr.len; ei++) {
        AudJson *ent = entries->u.arr.items[ei];
        if (!ent || ent->kind != AUD_JSON_OBJ) continue;
        const char *file = aud_jobj_str(ent, "file", "");
        if (!*file) continue;
        const char *dir = aud_jobj_str(ent, "directory", root);
        char *full = (file[0] == '/') ? aud_xstrdup(file) : aud_path_join(dir, file);
        char *canon = aud_realpath(full);
        free(full);

        AudStrVec argv; aud_sv_init(&argv);
        AudJson *ja = aud_jobj_get(ent, "arguments");
        if (ja && ja->kind == AUD_JSON_ARR) {
            for (size_t k = 0; k < ja->u.arr.len; k++) {
                if (ja->u.arr.items[k]->kind == AUD_JSON_STR)
                    aud_sv_push(&argv, ja->u.arr.items[k]->u.sval);
            }
        } else {
            const char *cmd = aud_jobj_str(ent, "command", "");
            if (*cmd) split_shell_words(cmd, &argv);
        }
        if (argv.len == 0) { aud_sv_free(&argv); free(canon); continue; }

        AudCompileFlags *fl = aud_xcalloc(1, sizeof(AudCompileFlags));
        aud_sv_init(&fl->includes);
        aud_sv_init(&fl->defines);
        for (size_t i = 0; i < argv.len; i++) {
            const char *tok = argv.items[i];
            if ((strcmp(tok, "-I") == 0 || strcmp(tok, "-isystem") == 0) && i + 1 < argv.len) {
                const char *p2 = argv.items[++i];
                char *abs = (p2[0] == '/') ? aud_xstrdup(p2) : aud_path_join(dir, p2);
                push_unique_dir(&fl->includes, abs);
                free(abs);
            } else if (aud_starts_with(tok, "-I") && tok[2]) {
                const char *p2 = tok + 2;
                char *abs = (p2[0] == '/') ? aud_xstrdup(p2) : aud_path_join(dir, p2);
                push_unique_dir(&fl->includes, abs);
                free(abs);
            } else if (strcmp(tok, "-D") == 0 && i + 1 < argv.len) {
                AudStr d; aud_sb_init(&d); aud_sb_printf(&d, "-D%s", argv.items[++i]);
                aud_sv_push_owned(&fl->defines, aud_sb_take(&d));
            } else if (aud_starts_with(tok, "-D") || aud_starts_with(tok, "-U")) {
                aud_sv_push(&fl->defines, tok);
            } else if (aud_starts_with(tok, "-std=")) {
                free(fl->std_flag);
                fl->std_flag = aud_xstrdup(tok);
            }
        }
        aud_sv_free(&argv);
        AudCompileFlags *prev = aud_map_get(map, canon);
        aud_map_set(map, canon, fl);
        if (prev) compile_flags_free(prev);
        free(canon);
    }
    aud_jfree(entries);
    free(root);
    return map;
}

static bool should_skip_unit_rel(const char *rel, bool include_tests) {
    const char *const *skip_dirs = include_tests ? C_SKIP_DIRS_INC_TESTS : C_SKIP_DIRS;
    char *copy = aud_xstrdup(rel);
    char *save = NULL;
    for (char *tok = strtok_r(copy, "/", &save); tok; tok = strtok_r(NULL, "/", &save)) {
        for (size_t i = 0; skip_dirs[i]; i++) {
            if (strcmp(tok, skip_dirs[i]) == 0) { free(copy); return true; }
        }
    }
    free(copy);
    if (!include_tests) {
        char *low = aud_str_lower(aud_basename(rel));
        bool is_t = strstr(low, "test") || strstr(low, "selftest") || strstr(low, "probe");
        free(low);
        if (is_t) return true;
    }
    return false;
}

static bool is_supported_unit(const char *rel, bool include_cpp) {
    if (aud_ends_with(rel, ".c")) return true;
    return include_cpp && aud_is_cpp_path(rel);
}

typedef struct {
    const char *root;
    bool include_cpp;
    bool include_tests;
    AudStrVec *abs;
    AudStrVec *rel;
} CWalkCtx;

static void c_walk_cb(const char *full, const char *rel, bool is_dir, void *ctx) {
    if (is_dir) return;
    CWalkCtx *cw = (CWalkCtx *)ctx;
    if (!is_supported_unit(rel, cw->include_cpp)) return;
    if (should_skip_unit_rel(rel, cw->include_tests)) return;
    /* skip build dir */
    if (aud_starts_with(rel, "build/") || strstr(rel, "/build/")) return;
    aud_sv_push(cw->abs, full);
    aud_sv_push(cw->rel, rel);
}

static void collect_git_units(const char *resolved, const char *const argv[],
                              bool include_cpp, bool include_tests, AudStrVec *cand_rel, bool uniq) {
    (void)resolved;
    AudStr gs; int rc = -1;
    if (aud_exec_readonly(argv, &gs, &rc) && rc == 0) {
        for (size_t pos = 0; pos < gs.len;) {
            const char *r = gs.data + pos; size_t rl = strlen(r); pos += rl + 1;
            if (rl > 0 && is_supported_unit(r, include_cpp) && !should_skip_unit_rel(r, include_tests)) {
                if (uniq) aud_sv_push_unique(cand_rel, r); else aud_sv_push(cand_rel, r);
            }
        }
    }
    aud_sb_free(&gs);
}

static bool matches_subpath(const char *rel, const AudStrVec *subpaths) {
    if (!subpaths || subpaths->len == 0) return true;
    const char *nr = aud_starts_with(rel, "./") ? rel + 2 : rel;
    for (size_t i = 0; i < subpaths->len; i++) {
        char *cl = aud_trim_dup(subpaths->items[i]);
        size_t len = strlen(cl);
        while (len > 0 && cl[len - 1] == '/') cl[--len] = '\0';
        const char *p = cl;
        while (*p == '/') p++;
        if (!*p) { free(cl); return true; }
        size_t pl = strlen(p);
        if (strcmp(nr, p) == 0 || (strncmp(nr, p, pl) == 0 && nr[pl] == '/')) {
            free(cl); return true;
        }
        free(cl);
    }
    return false;
}

AudCTargetInputs aud_collect_c_targets(const char *target, const AudStrVec *extra_incs,
                                       const AudStrVec *subpaths, size_t max_files,
                                       bool include_cpp, bool include_tests) {
    AudCTargetInputs out;
    aud_sv_init(&out.abs_paths);
    aud_sv_init(&out.rel_paths);
    aud_sv_init(&out.dedup_incs);

    char *resolved = aud_realpath(target);
    if (aud_is_file(resolved)) {
        aud_sv_push(&out.abs_paths, resolved);
        aud_sv_push(&out.rel_paths, aud_basename(resolved));
        char *par = aud_dirname(resolved);
        push_unique_dir(&out.dedup_incs, par);
        char *gp = aud_dirname(par);
        char *inc = aud_path_join(gp, "include");
        char *src = aud_path_join(gp, "src");
        push_unique_dir(&out.dedup_incs, inc);
        push_unique_dir(&out.dedup_incs, src);
        free(inc); free(src); free(gp); free(par);
    } else if (aud_is_dir(resolved)) {
        AudStrVec cand_rel; aud_sv_init(&cand_rel);
        const char *ls_argv[] = {"git", "-C", resolved, "ls-files", "-z", NULL};
        const char *untr_argv[] = {"git", "-C", resolved, "ls-files", "--others", "--exclude-standard", "-z", NULL};
        collect_git_units(resolved, ls_argv, include_cpp, include_tests, &cand_rel, false);
        if (cand_rel.len > 0) collect_git_units(resolved, untr_argv, include_cpp, include_tests, &cand_rel, true);
        for (size_t i = 0; i < cand_rel.len; i++) {
            char *fp = aud_path_join(resolved, cand_rel.items[i]);
            if (aud_is_file(fp)) { aud_sv_push_owned(&out.abs_paths, fp); aud_sv_push(&out.rel_paths, cand_rel.items[i]); }
            else free(fp);
        }
        aud_sv_free(&cand_rel);

        if (out.abs_paths.len == 0) {
            static const char *const WSKIP[] = {".git", "node_modules", "target", "build", NULL};
            CWalkCtx cw = { resolved, include_cpp, include_tests, &out.abs_paths, &out.rel_paths };
            aud_walk_dir(resolved, WSKIP, 0, c_walk_cb, &cw);
        }

        static const char *const SUBS[] = {"include", "src", "core", "sdk", "lib", "common", "src/include", "build", NULL};
        for (size_t i = 0; SUBS[i]; i++) {
            char *d = aud_path_join(resolved, SUBS[i]);
            push_unique_dir(&out.dedup_incs, d);
            free(d);
        }
        size_t disc = 0;
        for (size_t i = 0; i < out.abs_paths.len && disc < 64; i++) {
            char *par = aud_dirname(out.abs_paths.items[i]);
            if (!aud_sv_contains(&out.dedup_incs, par) && aud_is_dir(par)) {
                aud_sv_push(&out.dedup_incs, par);
                disc++;
            }
            char *cur = aud_xstrdup(par);
            for (int depth = 0; depth < 3; depth++) {
                if (aud_starts_with(cur, resolved)) {
                    char *ai = aud_path_join(cur, "include");
                    if (aud_is_dir(ai) && !aud_sv_contains(&out.dedup_incs, ai)) {
                        aud_sv_push(&out.dedup_incs, ai);
                        disc++;
                    }
                    free(ai);
                }
                char *up = aud_dirname(cur);
                if (strcmp(up, cur) == 0) { free(up); break; }
                free(cur); cur = up;
            }
            free(cur); free(par);
        }

        /* Homebrew LLVM / Z3 include fallback */
        if (include_cpp && aud_is_dir("/opt/homebrew/opt/llvm/include")) {
            push_unique_dir(&out.dedup_incs, "/opt/homebrew/opt/llvm/include");
        }
        if (aud_is_dir("/opt/homebrew/include")) {
            push_unique_dir(&out.dedup_incs, "/opt/homebrew/include");
        }

        /* Generic sibling repository include discovery (parent, grandparent, optional AUDITOR_SIBLING_ROOT) */
        char *par = aud_dirname(resolved);
        char *par2 = par ? aud_dirname(par) : NULL;
        const char *sib_root = getenv("AUDITOR_SIBLING_ROOT");
        const char *bases[3] = { par, par2, (sib_root && *sib_root) ? sib_root : NULL };
        static const char *const SIB_SUBS[] = { "include", "core", "sdk", "build", NULL };
        for (int bi = 0; bi < 3; bi++) {
            if (!bases[bi]) continue;
            DIR *dp = opendir(bases[bi]);
            if (!dp) continue;
            struct dirent *de;
            while ((de = readdir(dp)) != NULL) {
                const char *name = de->d_name;
                if (!name || name[0] == '.') continue;
                if (strcmp(name, "build") == 0 || strcmp(name, "target") == 0 ||
                    strcmp(name, "node_modules") == 0) continue;
                char *sib = aud_path_join(bases[bi], name);
                if (!aud_is_dir(sib)) { free(sib); continue; }
                for (size_t si = 0; SIB_SUBS[si]; si++) {
                    char *sub = aud_path_join(sib, SIB_SUBS[si]);
                    if (aud_is_dir(sub)) push_unique_dir(&out.dedup_incs, sub);
                    free(sub);
                }
                free(sib);
            }
            closedir(dp);
        }
        free(par2); free(par);
    }

    if (extra_incs) {
        for (size_t i = 0; i < extra_incs->len; i++) {
            char *ep = aud_expand_user(extra_incs->items[i]);
            char *cand = NULL;
            if (ep[0] != '/') {
                char *sub = aud_path_join(resolved, ep);
                cand = aud_is_dir(sub) ? sub : (free(sub), aud_xstrdup(ep));
            } else {
                cand = aud_xstrdup(ep);
            }
            char *rp = aud_realpath(cand);
            push_unique_dir(&out.dedup_incs, rp);
            free(rp); free(cand); free(ep);
        }
    }

    if (subpaths && subpaths->len > 0) {
        for (size_t i = 0; i < subpaths->len; i++) {
            char *cl = aud_trim_dup(subpaths->items[i]);
            char *d = aud_path_join(resolved, cl);
            char *rp = aud_realpath(d);
            push_unique_dir(&out.dedup_incs, rp);
            free(rp); free(d); free(cl);
        }
        size_t w = 0;
        for (size_t i = 0; i < out.rel_paths.len; i++) {
            if (matches_subpath(out.rel_paths.items[i], subpaths)) {
                out.abs_paths.items[w] = out.abs_paths.items[i];
                out.rel_paths.items[w] = out.rel_paths.items[i];
                w++;
            } else {
                free(out.abs_paths.items[i]);
                free(out.rel_paths.items[i]);
            }
        }
        out.abs_paths.len = out.rel_paths.len = w;
    }

    if (max_files > 0 && out.abs_paths.len > max_files) {
        for (size_t i = max_files; i < out.abs_paths.len; i++) {
            free(out.abs_paths.items[i]);
            free(out.rel_paths.items[i]);
        }
        out.abs_paths.len = out.rel_paths.len = max_files;
    }
    free(resolved);
    return out;
}

void aud_c_targets_free(AudCTargetInputs *t) {
    aud_sv_free(&t->abs_paths);
    aud_sv_free(&t->rel_paths);
    aud_sv_free(&t->dedup_incs);
}

/* ---- Compilation to LLVM IR (.ll) ---- */
char *aud_compile_unit_to_ir(const char *clang, const char *clangxx, const char *unit_path,
                              const AudStrVec *dedup_incs, const AudCompileFlags *flags,
                              const AudStrVec *extra_defs, const char *opt_flag,
                              const char *out_ll, char **out_err) {
    if (out_err) *out_err = NULL;
    bool is_cpp = aud_is_cpp_path(unit_path);
    const char *compiler = (is_cpp && clangxx && *clangxx) ? clangxx : clang;

    AudStrVec local_incs; aud_sv_init(&local_incs);
    char *par = aud_dirname(unit_path);
    push_unique_dir(&local_incs, par);
    char *gp = aud_dirname(par);
    char *ginc = aud_path_join(gp, "include");
    char *gsrc = aud_path_join(gp, "src");
    push_unique_dir(&local_incs, ginc);
    push_unique_dir(&local_incs, gsrc);
    free(ginc); free(gsrc); free(gp); free(par);
    if (flags) {
        for (size_t i = 0; i < flags->includes.len; i++) push_unique_dir(&local_incs, flags->includes.items[i]);
    }

    const char *std_flag = (flags && flags->std_flag) ? flags->std_flag : (is_cpp ? "-std=c++20" : "-std=c17");
    bool has_explicit_std = (flags && flags->std_flag != NULL);

    for (int attempt = 0; attempt < 2; attempt++) {
        AudStrVec argv; aud_sv_init(&argv);
        aud_sv_push(&argv, compiler);
        if (attempt == 1 && !is_cpp && !has_explicit_std) aud_sv_push(&argv, "-std=gnu17");
        else aud_sv_push(&argv, std_flag);
        if (is_cpp && attempt == 0) aud_sv_push(&argv, "-fno-exceptions");
        aud_sv_push(&argv, opt_flag ? opt_flag : "-O1");
        aud_sv_push(&argv, "-gline-tables-only");
        aud_sv_push(&argv, "-fno-discard-value-names");
        aud_sv_push(&argv, "-w");
        aud_sv_push(&argv, "-S");
        aud_sv_push(&argv, "-emit-llvm");
        for (size_t i = 0; i < local_incs.len; i++) {
            aud_sv_push(&argv, "-I");
            aud_sv_push(&argv, local_incs.items[i]);
        }
        if (dedup_incs) {
            for (size_t i = 0; i < dedup_incs->len; i++) {
                if (aud_sv_contains(&local_incs, dedup_incs->items[i])) continue;
                bool sys = (strcmp(dedup_incs->items[i], "/opt/homebrew/opt/llvm/include") == 0 ||
                            strcmp(dedup_incs->items[i], "/opt/homebrew/include") == 0);
                aud_sv_push(&argv, sys ? "-isystem" : "-idirafter");
                aud_sv_push(&argv, dedup_incs->items[i]);
            }
        }
        if (flags) {
            for (size_t i = 0; i < flags->defines.len; i++) aud_sv_push(&argv, flags->defines.items[i]);
        }
        if (extra_defs) {
            for (size_t i = 0; i < extra_defs->len; i++) {
                char *tr = aud_trim_dup(extra_defs->items[i]);
                if (*tr) {
                    if (aud_starts_with(tr, "-D") || aud_starts_with(tr, "-U")) aud_sv_push(&argv, tr);
                    else aud_sv_push_owned(&argv, aud_fmt("-D%s", tr));
                }
                free(tr);
            }
        }
        aud_sv_push(&argv, unit_path);
        aud_sv_push(&argv, "-o");
        aud_sv_push(&argv, out_ll);

        const char **c_argv = aud_xmalloc((argv.len + 1) * sizeof(char *));
        for (size_t i = 0; i < argv.len; i++) c_argv[i] = argv.items[i];
        c_argv[argv.len] = NULL;

        AudStr out_s, err_s; int rc = -1;
        bool ok = aud_exec(c_argv, NULL, &out_s, &err_s, &rc);
        free(c_argv);
        aud_sv_free(&argv);
        aud_sb_free(&out_s);

        if (ok && rc == 0 && aud_is_file(out_ll)) {
            aud_sb_free(&err_s);
            aud_sv_free(&local_incs);
            return aud_read_file(out_ll, NULL);
        }
        if (attempt == 1 || (!is_cpp && has_explicit_std)) {
            if (out_err) *out_err = aud_sb_take(&err_s);
            else aud_sb_free(&err_s);
            break;
        }
        aud_sb_free(&err_s);
    }

    aud_sv_free(&local_incs);
    return NULL;
}

/* ---- IR Parsing & C++ Demangling ---- */
void aud_strip_ir_metadata(const char *line, AudStr *out) {
    aud_sb_init(out);
    const char *semi = strchr(line, ';');
    size_t lim = semi ? (size_t)(semi - line) : strlen(line);
    /* Find ", !" outside quotes */
    bool inq = false;
    for (size_t i = 0; i < lim; i++) {
        if (line[i] == '"') inq = !inq;
        if (!inq && i + 2 < lim && line[i] == ',' && line[i + 1] == ' ' && line[i + 2] == '!') {
            lim = i;
            break;
        }
    }
    size_t a = 0;
    while (a < lim && isspace((unsigned char)line[a])) a++;
    while (lim > a && isspace((unsigned char)line[lim - 1])) lim--;
    aud_sb_putsn(out, line + a, lim - a);
}

bool aud_extract_balanced_parens(const char *text, size_t open_idx, AudStr *out, size_t *out_close) {
    aud_sb_init(out);
    size_t n = strlen(text);
    if (open_idx >= n || text[open_idx] != '(') return false;
    size_t depth = 0;
    for (size_t i = open_idx; i < n; i++) {
        if (text[i] == '(') depth++;
        else if (text[i] == ')') {
            depth--;
            if (depth == 0) {
                aud_sb_putsn(out, text + open_idx + 1, i - open_idx - 1);
                if (out_close) *out_close = i;
                return true;
            }
        }
    }
    aud_sb_puts(out, text + open_idx + 1);
    if (out_close) *out_close = n ? n - 1 : 0;
    return true;
}

void aud_split_top_commas(const char *text, AudStrVec *out) {
    size_t depth = 0, start = 0;
    for (size_t i = 0; text[i]; i++) {
        char ch = text[i];
        if (ch == '(' || ch == '{' || ch == '[' || ch == '<') depth++;
        else if ((ch == ')' || ch == '}' || ch == ']' || ch == '>') && depth > 0) depth--;
        else if (ch == ',' && depth == 0) {
            char *seg = aud_xstrndup(text + start, i - start);
            char *tr = aud_trim_dup(seg);
            aud_sv_push_owned(out, tr);
            free(seg);
            start = i + 1;
        }
    }
    char *tail = aud_trim_dup(text + start);
    if (*tail) aud_sv_push_owned(out, tail);
    else free(tail);
}

static char *strip_nested_parens(const char *text) {
    AudStr sb; aud_sb_init(&sb);
    size_t depth = 0;
    for (size_t i = 0; text[i]; i++) {
        if (text[i] == '(') depth++;
        else if (text[i] == ')') { if (depth > 0) depth--; }
        else if (depth == 0) aud_sb_putc(&sb, text[i]);
    }
    return aud_sb_take(&sb);
}

/* Lightweight pure-C Itanium C++ demangler for _Z... */
char *aud_demangle_itanium(const char *mangled) {
    if (!mangled || !aud_starts_with(mangled, "_Z")) return aud_xstrdup(mangled ? mangled : "");
    const char *p = mangled + 2;
    if (*p == 'L') p++;
    AudStr out; aud_sb_init(&out);
    if (*p == 'N') {
        p++;
        while (*p == 'K' || *p == 'V' || *p == 'R' || *p == 'O') p++;
        bool first = true;
        char *last_id = NULL;
        while (*p && *p != 'E') {
            if (isdigit((unsigned char)*p)) {
                size_t len = (size_t)strtoul(p, (char **)&p, 10);
                if (len == 0 || strlen(p) < len) break;
                if (!first) aud_sb_puts(&out, "::");
                first = false;
                aud_sb_putsn(&out, p, len);
                free(last_id);
                last_id = aud_xstrndup(p, len);
                p += len;
            } else if (*p == 'C' && (p[1] == '1' || p[1] == '2' || p[1] == '3')) {
                if (!first) aud_sb_puts(&out, "::");
                aud_sb_puts(&out, last_id ? last_id : "ctor");
                p += 2;
            } else if (*p == 'D' && (p[1] == '0' || p[1] == '1' || p[1] == '2')) {
                if (!first) aud_sb_puts(&out, "::");
                aud_sb_putc(&out, '~');
                aud_sb_puts(&out, last_id ? last_id : "dtor");
                p += 2;
            } else if (*p == 'I') {
                /* skip template args concisely */
                int td = 1; p++;
                while (*p && td > 0) {
                    if (*p == 'I') td++;
                    else if (*p == 'E') td--;
                    p++;
                }
            } else if (*p == 'S') {
                p++;
                if (*p == 't') { if (!first) aud_sb_puts(&out, "::"); aud_sb_puts(&out, "std"); first = false; p++; }
                else { while (*p && *p != '_') p++; if (*p == '_') p++; }
            } else {
                break;
            }
        }
        free(last_id);
    } else if (isdigit((unsigned char)*p)) {
        size_t len = (size_t)strtoul(p, (char **)&p, 10);
        if (len > 0 && strlen(p) >= len) aud_sb_putsn(&out, p, len);
    }
    if (out.len == 0) {
        aud_sb_free(&out);
        return aud_xstrdup(mangled);
    }
    return aud_sb_take(&out);
}

static size_t llvm_type_metric(const char *ty_str, const AudLlvmModule *mod, bool want_align) {
    if (!ty_str) return want_align ? 1 : 0;
    char *t = aud_trim_dup(ty_str);
    size_t res = want_align ? 1 : 0;
    if (strcmp(t, "ptr") == 0 || strcmp(t, "double") == 0) res = 8;
    else if (strcmp(t, "float") == 0) res = 4;
    else if (t[0] == 'i' && isdigit((unsigned char)t[1])) {
        char *end = NULL;
        unsigned long bits = strtoul(t + 1, &end, 10);
        if (end && *end == '\0' && bits > 0) {
            size_t b = (bits + 7) / 8;
            res = !want_align ? b : (b >= 16 ? 16 : (b >= 8 ? 8 : (b >= 4 ? 4 : (b >= 2 ? 2 : 1))));
        }
    } else if (t[0] == '[' && strchr(t, 'x')) {
        size_t cnt = want_align ? 1 : strtoul(t + 1, NULL, 10);
        char *inner = aud_trim_dup(strchr(t, 'x') + 1);
        size_t il = strlen(inner);
        if (il > 0 && inner[il - 1] == ']') inner[il - 1] = '\0';
        res = cnt * llvm_type_metric(inner, mod, want_align);
        free(inner);
    } else if (t[0] == '%' && mod) {
        for (size_t i = 0; i < mod->nstructs; i++) {
            if (strcmp(mod->structs[i].name, t) == 0) {
                uint64_t v = want_align ? mod->structs[i].align : mod->structs[i].total_bytes;
                res = (want_align && !v) ? 1 : (size_t)v;
                break;
            }
        }
    }
    free(t);
    return res;
}

static size_t aud_llvm_type_align(const char *ty_str, const AudLlvmModule *mod) {
    return llvm_type_metric(ty_str, mod, true);
}

size_t aud_llvm_type_bytes(const char *ty_str, const AudLlvmModule *mod) {
    return llvm_type_metric(ty_str, mod, false);
}

static bool is_system_file_path(const char *full_path, const char *project_root) {
    if (!full_path || !*full_path) return false;
    if (aud_starts_with(full_path, "/opt/homebrew/") ||
        aud_starts_with(full_path, "/usr/include/") ||
        aud_starts_with(full_path, "/usr/local/include/") ||
        aud_starts_with(full_path, "/Library/Developer/") ||
        aud_starts_with(full_path, "/System/") ||
        strstr(full_path, "/include/c++/")) {
        if (project_root && *project_root && aud_starts_with(full_path, project_root)) return false;
        return true;
    }
    return false;
}

static const char *find_last_reg(const char *s, char *buf, size_t bsz) {
    const char *last = NULL;
    for (const char *p = s; *p; p++) {
        if (*p == '%' && (isalnum((unsigned char)p[1]) || p[1] == '_' || p[1] == '.' || p[1] == '$' || p[1] == '-')) {
            last = p;
        }
    }
    if (!last) return NULL;
    size_t k = 0;
    while (last[k] && (isalnum((unsigned char)last[k]) || last[k] == '%' || last[k] == '_' ||
           last[k] == '.' || last[k] == '$' || last[k] == '-') && k + 1 < bsz) {
        buf[k] = last[k]; k++;
    }
    buf[k] = '\0';
    return buf;
}

static void parse_params(const char *header, size_t name_end, AudLlvmParam **out_p, size_t *out_n) {
    *out_p = NULL; *out_n = 0;
    const char *op = strchr(header + name_end, '(');
    if (!op) return;
    AudStr raw_p;
    if (!aud_extract_balanced_parens(header, (size_t)(op - header), &raw_p, NULL)) {
        aud_sb_free(&raw_p); return;
    }
    aud_sb_trim(&raw_p);
    if (raw_p.len == 0) { aud_sb_free(&raw_p); return; }

    AudStrVec parts; aud_sv_init(&parts);
    aud_split_top_commas(raw_p.data, &parts);
    aud_sb_free(&raw_p);

    for (size_t i = 0; i < parts.len; i++) {
        const char *raw_part = parts.items[i];
        char *cleaned = strip_nested_parens(raw_part);
        char *tr = aud_trim_dup(cleaned);
        free(cleaned);
        char reg[128];
        if (find_last_reg(tr, reg, sizeof(reg))) {
            AudLlvmParam pr = {0};
            pr.reg = aud_xstrdup(reg);
            pr.is_ptr = aud_re_match("(^|[^A-Za-z0-9_])ptr([^A-Za-z0-9_]|$)", tr, false);
            pr.is_nonnull = aud_re_match("(^|[^A-Za-z0-9_])nonnull([^A-Za-z0-9_]|$)", tr, false);
            const char *dr = strstr(raw_part, "dereferenceable(");
            if (dr) {
                pr.has_deref_bytes = true;
                pr.deref_bytes = strtoul(dr + 16, NULL, 10);
                pr.is_nonnull = true;
            }
            if (tr[0] == 'i' && isdigit((unsigned char)tr[1])) {
                pr.has_int_width = true;
                pr.int_width = (uint32_t)strtoul(tr + 1, NULL, 10);
            }
            const char *rg = strstr(raw_part, "range(");
            if (rg) {
                long long lo = 0, hi = 0;
                if (sscanf(rg, "range( i%*u %lld , %lld )", &lo, &hi) == 2 ||
                    sscanf(rg, "range(i%*u %lld, %lld)", &lo, &hi) == 2) {
                    if ((lo < hi && (lo > 0 || hi <= 0)) || (lo > hi && lo > 0 && hi <= 0))
                        pr.range_nonzero = true;
                }
            }
            *out_p = aud_xrealloc(*out_p, (*out_n + 1) * sizeof(AudLlvmParam));
            (*out_p)[(*out_n)++] = pr;
        }
        free(tr);
    }
    aud_sv_free(&parts);
}

static bool extract_dbg_id(const char *raw, char *out, size_t osz) {
    const char *p = strstr(raw, "!dbg !");
    if (!p) return false;
    p += 6;
    size_t k = 0;
    while (isdigit((unsigned char)p[k]) && k + 1 < osz) { out[k] = p[k]; k++; }
    out[k] = '\0';
    return k > 0;
}

static void extract_di_str_field(const char *line, const char *key, char *out, size_t osz) {
    out[0] = '\0';
    const char *p = strstr(line, key);
    if (!p) return;
    p += strlen(key);
    while (*p == ' ' || *p == '"') { if (*p == '"') { p++; break; } p++; }
    size_t k = 0;
    while (p[k] && p[k] != '"' && k + 1 < osz) { out[k] = p[k]; k++; }
    out[k] = '\0';
}

static bool extract_di_num_field(const char *line, const char *key, char *out, size_t osz) {
    out[0] = '\0';
    const char *p = strstr(line, key);
    if (!p) return false;
    p += strlen(key);
    while (*p == ' ' || *p == '!') p++;
    size_t k = 0;
    while (isdigit((unsigned char)p[k]) && k + 1 < osz) { out[k] = p[k]; k++; }
    out[k] = '\0';
    return k > 0;
}

typedef struct {
    size_t line;
    char scope_id[32];
    char file_id[32];
} DbgNode;

static void resolve_dbg(const AudMap *dbg_map, const AudMap *file_map, const char *id,
                        const char *project_root, size_t *out_line, char **out_file, bool *out_sys) {
    *out_line = 0;
    *out_file = NULL;
    *out_sys = false;
    if (!id || !*id) return;
    const DbgNode *cur = aud_map_get(dbg_map, id);
    if (!cur) return;
    if (cur->line > 0) *out_line = cur->line;
    for (int depth = 0; depth < 8 && cur; depth++) {
        if (cur->file_id[0]) {
            const char *fp = aud_map_get(file_map, cur->file_id);
            if (fp) {
                *out_file = aud_xstrdup(fp);
                *out_sys = is_system_file_path(fp, project_root);
                return;
            }
        }
        if (!cur->scope_id[0]) break;
        cur = aud_map_get(dbg_map, cur->scope_id);
    }
}

static bool extract_label_token(const char *s, const char *prefix, char *out, size_t osz) {
    const char *p = strstr(s, prefix);
    if (!p) return false;
    p += strlen(prefix);
    size_t k = 0;
    while (p[k] && (isalnum((unsigned char)p[k]) || p[k] == '_' || p[k] == '.' || p[k] == '$' || p[k] == '-') && k + 1 < osz) {
        out[k] = p[k]; k++;
    }
    out[k] = '\0';
    return k > 0;
}

static void parse_cfg_with_dbg(AudLlvmFunc *fn, const AudMap *dbg_map, const AudMap *file_map, const char *project_root) {
    AudStrVec norm_lines; aud_sv_init(&norm_lines);
    size_t *norm_lno = NULL;
    char **norm_files = NULL;
    bool *norm_sys = NULL;
    size_t n_norm = 0;

    for (size_t i = 0; i < fn->raw_body.len; i++) {
        AudStr s;
        aud_strip_ir_metadata(fn->raw_body.items[i], &s);
        if (s.len == 0) { aud_sb_free(&s); continue; }
        char dbg_id[32] = {0};
        size_t sln = 0; char *sf = NULL; bool ssys = false;
        if (extract_dbg_id(fn->raw_body.items[i], dbg_id, sizeof(dbg_id))) {
            resolve_dbg(dbg_map, file_map, dbg_id, project_root, &sln, &sf, &ssys);
        }
        const char *join_end = (aud_starts_with(s.data, "switch ") && strchr(s.data, '[') && !strchr(s.data, ']')) ? "]"
                             : ((strstr(s.data, "invoke ") && !strstr(s.data, " unwind ")) ? "unwind " : NULL);
        if (join_end) {
            AudStr buf; aud_sb_init(&buf); aud_sb_puts(&buf, s.data);
            aud_sb_free(&s);
            while (i + 1 < fn->raw_body.len) {
                i++;
                AudStr nxt; aud_strip_ir_metadata(fn->raw_body.items[i], &nxt);
                aud_sb_putc(&buf, ' '); aud_sb_puts(&buf, nxt.data);
                bool done = (strstr(nxt.data, join_end) != NULL);
                aud_sb_free(&nxt);
                if (done) break;
            }
            aud_sv_push_owned(&norm_lines, aud_sb_take(&buf));
        } else {
            aud_sv_push_owned(&norm_lines, aud_sb_take(&s));
        }
        norm_lno = aud_xrealloc(norm_lno, (n_norm + 1) * sizeof(size_t));
        norm_files = aud_xrealloc(norm_files, (n_norm + 1) * sizeof(char *));
        norm_sys = aud_xrealloc(norm_sys, (n_norm + 1) * sizeof(bool));
        norm_lno[n_norm] = sln;
        norm_files[n_norm] = sf;
        norm_sys[n_norm] = ssys;
        n_norm++;
    }

    aud_map_init(&fn->block_idx);
    fn->nblocks = 1;
    fn->blocks = aud_xcalloc(1, sizeof(AudLlvmBlock));
    fn->blocks[0].label = aud_xstrdup("entry");
    aud_sv_init(&fn->blocks[0].insts);
    aud_sv_init(&fn->blocks[0].succs);
    aud_sv_init(&fn->blocks[0].preds);
    aud_map_set(&fn->block_idx, "entry", (void *)(uintptr_t)1);

    size_t cur_bi = 0;
    for (size_t i = 0; i < n_norm; i++) {
        const char *ln = norm_lines.items[i];
        size_t llen = strlen(ln);
        /* Check label: "<ident>:" at start of line */
        bool is_lbl = false;
        if (llen >= 2 && ln[llen - 1] == ':') {
            is_lbl = true;
            for (size_t k = 0; k + 1 < llen; k++) {
                if (!(isalnum((unsigned char)ln[k]) || ln[k] == '_' || ln[k] == '.' || ln[k] == '$' || ln[k] == '-')) {
                    is_lbl = false; break;
                }
            }
        }
        if (is_lbl) {
            char *lbl = aud_xstrndup(ln, llen - 1);
            uintptr_t idx1 = (uintptr_t)aud_map_get(&fn->block_idx, lbl);
            if (idx1 == 0) {
                cur_bi = fn->nblocks++;
                fn->blocks = aud_xrealloc(fn->blocks, fn->nblocks * sizeof(AudLlvmBlock));
                memset(&fn->blocks[cur_bi], 0, sizeof(AudLlvmBlock));
                fn->blocks[cur_bi].label = lbl;
                aud_sv_init(&fn->blocks[cur_bi].insts);
                aud_sv_init(&fn->blocks[cur_bi].succs);
                aud_sv_init(&fn->blocks[cur_bi].preds);
                aud_map_set(&fn->block_idx, lbl, (void *)(uintptr_t)(cur_bi + 1));
            } else {
                cur_bi = (size_t)(idx1 - 1);
                free(lbl);
            }
            if (norm_files) free(norm_files[i]);
            continue;
        }
        AudLlvmBlock *blk = &fn->blocks[cur_bi];
        size_t ni = blk->insts.len;
        aud_sv_push(&blk->insts, ln);
        blk->lines = aud_xrealloc(blk->lines, (ni + 1) * sizeof(size_t));
        blk->files = aud_xrealloc(blk->files, (ni + 1) * sizeof(char *));
        blk->is_system_loc = aud_xrealloc(blk->is_system_loc, (ni + 1) * sizeof(bool));
        if (norm_lno) blk->lines[ni] = norm_lno[i];
        if (norm_files) blk->files[ni] = norm_files[i];
        if (norm_sys) blk->is_system_loc[ni] = norm_sys[i];
    }
    free(norm_lno);
    free(norm_files);
    free(norm_sys);
    aud_sv_free(&norm_lines);

    /* Build CFG edges: br i1, br label, switch, invoke ... to label %X unwind label %Y */
    for (size_t bi = 0; bi < fn->nblocks; bi++) {
        AudLlvmBlock *blk = &fn->blocks[bi];
        if (blk->insts.len == 0) continue;
        const char *term = blk->insts.items[blk->insts.len - 1];
        if (aud_starts_with(term, "br i1 ")) {
            const char *l1 = strstr(term, "label %");
            if (l1) {
                char t1[128];
                if (extract_label_token(l1, "label %", t1, sizeof(t1))) aud_sv_push(&blk->succs, t1);
                const char *l2 = strstr(l1 + 7, "label %");
                if (l2) {
                    char t2[128];
                    if (extract_label_token(l2, "label %", t2, sizeof(t2))) aud_sv_push(&blk->succs, t2);
                }
            }
        } else if (aud_starts_with(term, "br label %")) {
            char t1[128];
            if (extract_label_token(term, "label %", t1, sizeof(t1))) aud_sv_push(&blk->succs, t1);
        } else if (aud_starts_with(term, "switch ")) {
            const char *p = term;
            while ((p = strstr(p, "label %")) != NULL) {
                char tg[128];
                if (extract_label_token(p, "label %", tg, sizeof(tg))) aud_sv_push(&blk->succs, tg);
                p += 7;
            }
        } else if (strstr(term, "invoke ") != NULL) {
            const char *to_l = strstr(term, " to label %");
            const char *unw_l = strstr(term, " unwind label %");
            char tg[128];
            if (to_l && extract_label_token(to_l, "label %", tg, sizeof(tg))) aud_sv_push(&blk->succs, tg);
            if (unw_l && extract_label_token(unw_l, "label %", tg, sizeof(tg))) aud_sv_push(&blk->succs, tg);
        }
        for (size_t si = 0; si < blk->succs.len; si++) {
            uintptr_t sidx1 = (uintptr_t)aud_map_get(&fn->block_idx, blk->succs.items[si]);
            if (sidx1 > 0) aud_sv_push_unique(&fn->blocks[sidx1 - 1].preds, blk->label);
        }
    }
}

void aud_rpo_order(const AudLlvmFunc *fn, size_t *out_order, size_t *out_len) {
    *out_len = 0;
    if (!fn || fn->nblocks == 0) return;
    bool *vis = aud_xcalloc(fn->nblocks, sizeof(bool));
    size_t *stk_b = aud_xmalloc(fn->nblocks * 2 * sizeof(size_t));
    size_t *stk_i = aud_xmalloc(fn->nblocks * 2 * sizeof(size_t));
    size_t sp = 0;
    vis[0] = true;
    stk_b[sp] = 0; stk_i[sp] = 0; sp++;
    size_t *post = aud_xmalloc(fn->nblocks * sizeof(size_t));
    size_t plen = 0;
    while (sp > 0) {
        size_t b = stk_b[sp - 1];
        size_t idx = stk_i[sp - 1];
        sp--;
        const AudLlvmBlock *blk = &fn->blocks[b];
        if (idx < blk->succs.len) {
            stk_b[sp] = b; stk_i[sp] = idx + 1; sp++;
            uintptr_t nxt1 = (uintptr_t)aud_map_get(&fn->block_idx, blk->succs.items[idx]);
            if (nxt1 > 0 && !vis[nxt1 - 1]) {
                vis[nxt1 - 1] = true;
                stk_b[sp] = nxt1 - 1; stk_i[sp] = 0; sp++;
            }
        } else {
            post[plen++] = b;
        }
    }
    for (size_t i = 0; i < plen; i++) out_order[i] = post[plen - 1 - i];
    *out_len = plen;
    free(post); free(stk_b); free(stk_i); free(vis);
}

static void compute_func_ir_sha256(const AudStrVec *body, char out_hex[65]) {
    AudStr joined; aud_sb_init(&joined);
    for (size_t i = 0; i < body->len; i++) {
        AudStr s; aud_strip_ir_metadata(body->items[i], &s);
        if (s.len == 0 || s.data[0] == ';') { aud_sb_free(&s); continue; }
        if (joined.len > 0) aud_sb_putc(&joined, '\n');
        /* Collapse whitespace runs */
        bool prev_ws = false;
        for (size_t k = 0; k < s.len; k++) {
            if (isspace((unsigned char)s.data[k])) {
                if (!prev_ws) { aud_sb_putc(&joined, ' '); prev_ws = true; }
            } else {
                aud_sb_putc(&joined, s.data[k]);
                prev_ws = false;
            }
        }
        aud_sb_free(&s);
    }
    aud_sha256_hex(joined.data, joined.len, out_hex);
    aud_sb_free(&joined);
}

static void extract_func_calls(const AudStrVec *body, AudStrVec *callees) {
    regex_t re;
    if (regcomp(&re, "(^|[^A-Za-z0-9_])((tail|musttail|notail)[[:space:]]+)?(call|invoke)[^@]*@([A-Za-z0-9_.$-]+)\\(", REG_EXTENDED) != 0) return;
    for (size_t i = 0; i < body->len; i++) {
        AudStr s; aud_strip_ir_metadata(body->items[i], &s);
        regmatch_t m[6];
        if (regexec(&re, s.data, 6, m, 0) == 0) {
            char *cal = aud_xstrndup(s.data + m[5].rm_so, (size_t)(m[5].rm_eo - m[5].rm_so));
            if (!aud_starts_with(cal, "llvm.")) aud_sv_push_unique(callees, cal);
            free(cal);
        }
        aud_sb_free(&s);
    }
    regfree(&re);
}

AudLlvmModule *aud_parse_ir_module(const char *ir_text, const char *project_root) {
    AudLlvmModule *mod = aud_xcalloc(1, sizeof(AudLlvmModule));
    AudMap dbg_map, file_map;
    aud_map_init(&dbg_map);
    aud_map_init(&file_map);

    /* Split lines once without modifying ir_text */
    AudStrVec lines; aud_split_lines(ir_text, &lines);

    /* Pass 1: collect %struct/%union/%class type raw inner lists & debug metadata */
    AudPtrVec raw_types; aud_pv_init(&raw_types);
    for (size_t i = 0; i < lines.len; i++) {
        const char *tr = lines.items[i];
        while (*tr == ' ' || *tr == '\t') tr++;
        const char *eq = (tr[0] == '%') ? strstr(tr, " = type ") : NULL;
        if (eq) {
            const char *ob = strchr(eq + 8, '{');
            const char *cb = ob ? strrchr(ob, '}') : NULL;
            if (ob && cb && cb > ob) {
                char *sname = aud_xstrndup(tr, (size_t)(eq - tr));
                char *inner = aud_xstrndup(ob + 1, (size_t)(cb - ob - 1));
                AudStrVec *flds = aud_xcalloc(1, sizeof(AudStrVec));
                aud_split_top_commas(inner, flds);
                AudLlvmStructType st = { .name = sname, .total_bytes = 0, .field_offsets = NULL, .nfields = flds->len };
                st.field_offsets = aud_xcalloc(flds->len ? flds->len : 1, sizeof(uint64_t));
                mod->structs = aud_xrealloc(mod->structs, (mod->nstructs + 1) * sizeof(AudLlvmStructType));
                mod->structs[mod->nstructs++] = st;
                aud_pv_push(&raw_types, flds);
                free(inner);
            }
            continue;
        }
        if (tr[0] != '!') continue;
        char id[32] = {0};
        const char *q = tr + 1;
        size_t ik = 0;
        while (isdigit((unsigned char)q[ik]) && ik + 1 < sizeof(id)) { id[ik] = q[ik]; ik++; }
        id[ik] = '\0';
        if (!ik) continue;
        if (strstr(tr, "!DIFile(")) {
            char fn[512] = {0}, dir[512] = {0};
            extract_di_str_field(tr, "filename:", fn, sizeof(fn));
            extract_di_str_field(tr, "directory:", dir, sizeof(dir));
            char *full = (fn[0] == '/' || !dir[0]) ? aud_xstrdup(fn) : aud_path_join(dir, fn);
            char *norm = aud_norm_rel(full);
            free(full);
            aud_map_set(&file_map, id, norm);
        } else if (strstr(tr, "!DILocation(") || strstr(tr, "!DISubprogram(") || strstr(tr, "!DILexicalBlock(")) {
            DbgNode *dn = aud_xcalloc(1, sizeof(DbgNode));
            char lbuf[32] = {0};
            if (extract_di_num_field(tr, "line:", lbuf, sizeof(lbuf))) dn->line = strtoul(lbuf, NULL, 10);
            extract_di_num_field(tr, "scope:", dn->scope_id, sizeof(dn->scope_id));
            extract_di_num_field(tr, "file:", dn->file_id, sizeof(dn->file_id));
            aud_map_set(&dbg_map, id, dn);
        }
    }

    /* Multi-pass struct/union size & field offset resolution (handles forward references & trailing padding) */
    for (int pass = 0; pass < 4; pass++) {
        for (size_t si = 0; si < mod->nstructs; si++) {
            AudStrVec *flds = (AudStrVec *)raw_types.items[si];
            uint64_t off = 0, max_al = 1;
            bool unknown = false;
            for (size_t fi = 0; fi < flds->len; fi++) {
                size_t fsz = aud_llvm_type_bytes(flds->items[fi], mod);
                if (fsz == 0) { unknown = true; break; }
                size_t align = aud_llvm_type_align(flds->items[fi], mod);
                if (align > max_al) max_al = align;
                if (off % align != 0) off += align - (off % align);
                mod->structs[si].field_offsets[fi] = off;
                off += fsz;
            }
            if (!unknown && off % max_al != 0) off += max_al - (off % max_al);
            mod->structs[si].align = max_al;
            mod->structs[si].total_bytes = unknown ? 0 : off;
        }
    }
    for (size_t si = 0; si < raw_types.len; si++) {
        AudStrVec *flds = (AudStrVec *)raw_types.items[si];
        aud_sv_free(flds);
        free(flds);
    }
    free(raw_types.items);

    /* Pass 2: parse functions */
    regex_t re_def, re_int;
    regcomp(&re_def, "^define[[:space:]].*@([A-Za-z0-9_.$-]+)\\(", REG_EXTENDED);
    regcomp(&re_int, "^define[[:space:]]+([a-z_]+[[:space:]]+)*(internal|private)([[:space:]]|$)", REG_EXTENDED);

    for (size_t i = 0; i < lines.len; i++) {
        char *hdr = aud_trim_dup(lines.items[i]);
        regmatch_t m[2];
        if (regexec(&re_def, hdr, 2, m, 0) != 0 || !strchr(hdr, '{')) { free(hdr); continue; }
        AudLlvmFunc fn = {0};
        fn.name = aud_xstrndup(hdr + m[1].rm_so, (size_t)(m[1].rm_eo - m[1].rm_so));
        fn.demangled_name = aud_demangle_itanium(fn.name);
        fn.header = hdr;
        fn.exported = (regexec(&re_int, hdr, 0, NULL, 0) != 0);
        char dbg_id[32] = {0};
        if (extract_dbg_id(hdr, dbg_id, sizeof(dbg_id))) {
            resolve_dbg(&dbg_map, &file_map, dbg_id, project_root, &fn.func_line, &fn.func_file, &fn.func_is_system);
        }
        parse_params(hdr, (size_t)m[1].rm_eo, &fn.params, &fn.nparams);
        aud_sv_init(&fn.raw_body);
        aud_sv_init(&fn.call_targets);
        i++;
        while (i < lines.len) {
            char *tr = aud_trim_dup(lines.items[i]);
            bool end = (strcmp(tr, "}") == 0);
            free(tr);
            if (end) break;
            aud_sv_push(&fn.raw_body, lines.items[i]);
            i++;
        }
        compute_func_ir_sha256(&fn.raw_body, fn.func_sha256);
        extract_func_calls(&fn.raw_body, &fn.call_targets);
        parse_cfg_with_dbg(&fn, &dbg_map, &file_map, project_root);
        mod->funcs = aud_xrealloc(mod->funcs, (mod->nfuncs + 1) * sizeof(AudLlvmFunc));
        mod->funcs[mod->nfuncs++] = fn;
    }

    regfree(&re_def);
    regfree(&re_int);
    aud_sv_free(&lines);
    aud_map_free(&dbg_map, free);
    aud_map_free(&file_map, free);
    return mod;
}

void aud_llvm_module_free(AudLlvmModule *mod) {
    if (!mod) return;
    for (size_t i = 0; i < mod->nstructs; i++) {
        free(mod->structs[i].name);
        free(mod->structs[i].field_offsets);
    }
    free(mod->structs);
    for (size_t i = 0; i < mod->nfuncs; i++) {
        AudLlvmFunc *f = &mod->funcs[i];
        free(f->name); free(f->demangled_name); free(f->header); free(f->func_file);
        for (size_t p = 0; p < f->nparams; p++) free(f->params[p].reg);
        free(f->params);
        aud_sv_free(&f->raw_body);
        aud_sv_free(&f->call_targets);
        for (size_t b = 0; b < f->nblocks; b++) {
            free(f->blocks[b].label);
            aud_sv_free(&f->blocks[b].insts);
            free(f->blocks[b].lines);
            if (f->blocks[b].files) {
                for (size_t k = 0; k < f->blocks[b].insts.len; k++) free(f->blocks[b].files[k]);
                free(f->blocks[b].files);
            }
            free(f->blocks[b].is_system_loc);
            aud_sv_free(&f->blocks[b].succs);
            aud_sv_free(&f->blocks[b].preds);
        }
        free(f->blocks);
        aud_map_free(&f->block_idx, NULL);
    }
    free(mod->funcs);
    free(mod);
}
