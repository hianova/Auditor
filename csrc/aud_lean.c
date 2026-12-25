#include "auditor.h"
#include <ctype.h>

static bool is_lean_ident_prev(char c) {
    return isalnum((unsigned char)c) || c == '_' || c == '\'' || c == '.';
}

static bool is_lean_ident_next(char c) {
    return isalnum((unsigned char)c) || c == '_' || c == '\'' || c == '!' || c == '?';
}

static void add_lean_finding(AudJson *findings, size_t line, const char *rule, const char *detail) {
    AudJson *f = aud_jobj();
    aud_jobj_set(f, "line", aud_jint((int64_t)line));
    aud_jobj_set(f, "rule", aud_jstr(rule));
    aud_jobj_set(f, "detail", aud_jstr(detail));
    aud_jarr_push(findings, f);
}

static size_t check_lean_block_comment_depth(const char *text) {
    size_t n = strlen(text);
    size_t i = 0, depth = 0;
    while (i < n) {
        char c = text[i];
        char nxt = (i + 1 < n) ? text[i + 1] : 0;
        if (depth == 0 && c == '-' && nxt == '-') {
            i += 2;
            while (i < n && text[i] != '\n') i++;
        } else if (c == '/' && nxt == '-') {
            depth++;
            i += 2;
        } else if (depth > 0 && c == '-' && nxt == '/') {
            depth--;
            i += 2;
        } else if (depth > 0) {
            i++;
        } else if (c == '\'') {
            bool prev_ident = (i > 0) &&
                (isalnum((unsigned char)text[i - 1]) || text[i - 1] == '_' || text[i - 1] == '\'');
            if (!prev_ident && i + 2 < n && text[i + 1] != '\\' && text[i + 1] != '\'' &&
                text[i + 1] != '\n' && text[i + 2] == '\'') {
                i += 3;
            } else if (!prev_ident && i + 3 < n && text[i + 1] == '\\' &&
                       text[i + 2] != '\n' && text[i + 3] == '\'') {
                i += 4;
            } else {
                i++;
            }
        } else if (c == '"') {
            i++;
            while (i < n) {
                if (text[i] == '\\' && i + 1 < n) { i += 2; continue; }
                if (text[i] == '"') { i++; break; }
                i++;
            }
        } else {
            i++;
        }
    }
    return depth;
}

static bool match_lean_token(const char *line, size_t line_len, size_t pos, const char *tok, size_t tok_len) {
    if (pos + tok_len > line_len) return false;
    if (memcmp(line + pos, tok, tok_len) != 0) return false;
    if (pos > 0 && is_lean_ident_prev(line[pos - 1])) return false;
    if (pos + tok_len < line_len && is_lean_ident_next(line[pos + tok_len])) return false;
    return true;
}

static void scan_lean_line_tokens(const char *line, size_t lno, bool pure_init,
                                  AudJson *findings, size_t *theorem_count) {
    size_t len = strlen(line);
    static const char *const ALWAYS_FORBID[] = {
        "sorry", "axiom", "native_decide", "set_option", NULL
    };

    size_t pos = 0;
    while (pos < len) {
        if (!isalpha((unsigned char)line[pos]) && line[pos] != '_') {
            pos++;
            continue;
        }
        size_t start = pos;
        while (pos < len && (isalnum((unsigned char)line[pos]) || line[pos] == '_' ||
                             line[pos] == '\'' || line[pos] == '!' || line[pos] == '?')) {
            pos++;
        }
        size_t tlen = pos - start;
        if (theorem_count && (tlen == 7u || tlen == 5u)) {
            if (match_lean_token(line, len, start, "theorem", 7u) ||
                match_lean_token(line, len, start, "lemma", 5u)) {
                (*theorem_count)++;
            }
        }
        if (pure_init && tlen == 6u && match_lean_token(line, len, start, "import", 6u)) {
            add_lean_finding(findings, lno, "import", "forbidden token `import` under --pure-init");
        }
        for (size_t k = 0; ALWAYS_FORBID[k]; k++) {
            size_t flen = strlen(ALWAYS_FORBID[k]);
            if (tlen == flen && match_lean_token(line, len, start, ALWAYS_FORBID[k], flen)) {
                char *msg = aud_fmt("forbidden token `%s`", ALWAYS_FORBID[k]);
                add_lean_finding(findings, lno, ALWAYS_FORBID[k], msg);
                free(msg);
            }
        }
    }
}

AudJson *aud_lean_audit_buf(const char *raw_src, const char *display_path,
                            bool olean_found, const AudLeanOpts *opts) {
    const char *src = raw_src ? raw_src : "";
    const char *disp = display_path ? display_path : "<memory>.lean";
    bool pure_init = opts ? opts->pure_init : false;
    bool no_olean = opts ? opts->no_olean : false;

    AudJson *findings = aud_jarr();
    size_t theorem_count = 0u;

    /* 1. Check balanced block comments before scanning stripped code. */
    if (check_lean_block_comment_depth(src) > 0u) {
        add_lean_finding(findings, 0u, "unclosed_comment", "unclosed Lean block comment `/-`");
    }

    /* 2. Strip nested block comments, line comments, and string/char literal bodies. */
    char *stripped = aud_strip_lean_comments(src);
    AudStrVec stripped_lines;
    aud_sv_init(&stripped_lines);
    aud_split_lines(stripped, &stripped_lines);
    for (size_t i = 0; i < stripped_lines.len; i++) {
        scan_lean_line_tokens(stripped_lines.items[i], i + 1u, pure_init, findings, &theorem_count);
    }
    aud_sv_free(&stripped_lines);
    free(stripped);

    /* 3. Sibling .olean artifact prohibition (--no-olean). */
    if (no_olean && olean_found) {
        add_lean_finding(findings, 0u, "olean", "sibling `.olean` artifact exists");
    }

    /* 4. Full raw file scan for --forbid substrings and optional --deny-pattern regexes. */
    bool has_forbid = opts && opts->forbid && opts->forbid->len > 0u;
    bool has_deny = opts && opts->deny_patterns && opts->deny_patterns->len > 0u;
    if (has_forbid || has_deny) {
        AudStrVec raw_lines;
        aud_sv_init(&raw_lines);
        aud_split_lines(src, &raw_lines);
        for (size_t i = 0; i < raw_lines.len; i++) {
            const char *line = raw_lines.items[i];
            size_t lno = i + 1u;
            if (has_forbid) {
                for (size_t j = 0; j < opts->forbid->len; j++) {
                    const char *needle = opts->forbid->items[j];
                    if (needle && *needle && strstr(line, needle) != NULL) {
                        char *msg = aud_fmt("forbidden substring `%s`", needle);
                        add_lean_finding(findings, lno, "forbid", msg);
                        free(msg);
                    }
                }
            }
#ifndef AUD_WASM_FREESTANDING
            if (has_deny) {
                for (size_t j = 0; j < opts->deny_patterns->len; j++) {
                    const char *pat = opts->deny_patterns->items[j];
                    if (pat && *pat && aud_re_find(pat, line, false, NULL, NULL)) {
                        char *msg = aud_fmt("matched deny pattern `%s`", pat);
                        add_lean_finding(findings, lno, "deny_pattern", msg);
                        free(msg);
                    }
                }
            }
#endif
        }
        aud_sv_free(&raw_lines);
    }

    size_t vcount = findings->u.arr.len;
    AudJson *rec = aud_jobj();
    aud_jobj_set(rec, "path", aud_jstr(disp));
    aud_jobj_set(rec, "ok", aud_jbool(vcount == 0u));
    aud_jobj_set(rec, "theorem_count", aud_jint((int64_t)theorem_count));
    aud_jobj_set(rec, "violation_count", aud_jint((int64_t)vcount));
    aud_jobj_set(rec, "olean_found", aud_jbool(olean_found));
    aud_jobj_set(rec, "findings", findings);
    return rec;
}

#ifndef AUD_WASM_FREESTANDING

static bool ends_with_lean_icase(const char *path) {
    size_t len = strlen(path);
    if (len < 5u) return false;
    const char *s = path + (len - 5u);
    return s[0] == '.' &&
           (s[1] == 'l' || s[1] == 'L') &&
           (s[2] == 'e' || s[2] == 'E') &&
           (s[3] == 'a' || s[3] == 'A') &&
           (s[4] == 'n' || s[4] == 'N');
}

static char *sibling_olean_path(const char *lean_path) {
    size_t len = strlen(lean_path);
    if (ends_with_lean_icase(lean_path)) {
        size_t base_len = len - 5u;
        char *out = aud_xmalloc(base_len + 7u);
        memcpy(out, lean_path, base_len);
        memcpy(out + base_len, ".olean", 7u);
        return out;
    }
    return aud_fmt("%s.olean", lean_path);
}

static void collect_lean_targets(const AudStrVec *paths, AudStrVec *out_files, AudStrVec *out_errs) {
    static const char *const SKIP_DIRS[] = { ".git", ".lake", "build", "node_modules", NULL };
    static const char *const EXTS[] = { ".lean", NULL };
    AudMap seen;
    aud_map_init(&seen);
    for (size_t i = 0; i < paths->len; i++) {
        const char *p = paths->items[i];
        char *exp = aud_expand_user(p);
        if (aud_is_dir(exp)) {
            AudStrVec found;
            aud_collect_files_ext(exp, SKIP_DIRS, 0, EXTS, true, &found);
            for (size_t j = 0; j < found.len; j++) {
                char *full = aud_path_join(exp, found.items[j]);
                char *rp = aud_realpath(full);
                const char *key = rp ? rp : full;
                if (aud_map_set(&seen, key, (void *)1)) aud_sv_push(out_files, full);
                free(rp);
                free(full);
            }
            aud_sv_free(&found);
        } else if (aud_is_file(exp)) {
            char *rp = aud_realpath(exp);
            const char *key = rp ? rp : exp;
            if (aud_map_set(&seen, key, (void *)1)) aud_sv_push(out_files, exp);
            free(rp);
        } else {
            aud_sv_pushf(out_errs, "path not found: %s", p);
        }
        free(exp);
    }
    aud_map_free(&seen, NULL);
}

AudJson *aud_lean_run(const AudStrVec *paths, const AudLeanOpts *opts) {
    AudStrVec files, errs;
    aud_sv_init(&files);
    aud_sv_init(&errs);
    collect_lean_targets(paths, &files, &errs);

    AudJson *file_arr = aud_jarr();
    AudJson *violations = aud_jarr();
    for (size_t i = 0; i < errs.len; i++) {
        aud_jarr_push(violations, aud_jstr(errs.items[i]));
    }

    for (size_t i = 0; i < files.len; i++) {
        const char *fp = files.items[i];
        size_t flen = 0u;
        char *src = aud_read_file(fp, &flen);
        if (!src) {
            char *emsg = aud_fmt("%s: unable to read file", fp);
            aud_jarr_push(violations, aud_jstr(emsg));
            free(emsg);
            continue;
        }
        char *olean = sibling_olean_path(fp);
        bool olean_exists = aud_is_file(olean);
        AudJson *rec = aud_lean_audit_buf(src, fp, olean_exists, opts);
        free(src);

        AudJson *fnds = aud_jobj_get(rec, "findings");
        if (fnds && fnds->kind == AUD_JSON_ARR) {
            for (size_t j = 0; j < fnds->u.arr.len; j++) {
                AudJson *it = fnds->u.arr.items[j];
                int64_t lno = aud_jobj_int(it, "line", 0);
                const char *detail = aud_jobj_str(it, "detail", "");
                const char *rule = aud_jobj_str(it, "rule", "");
                char *msg = NULL;
                if (strcmp(rule, "olean") == 0) {
                    msg = aud_fmt("%s: sibling `.olean` artifact exists (%s)", fp, olean);
                } else if (lno > 0) {
                    msg = aud_fmt("%s:%lld: %s", fp, (long long)lno, detail);
                } else {
                    msg = aud_fmt("%s: %s", fp, detail);
                }
                aud_jarr_push(violations, aud_jstr(msg));
                free(msg);
            }
        }
        free(olean);
        aud_jarr_push(file_arr, rec);
    }

    aud_sv_free(&files);
    aud_sv_free(&errs);

    size_t total_v = violations->u.arr.len;
    AudJson *res = aud_jobj();
    aud_jobj_set(res, "tool", aud_jstr("auditor-lean"));
    aud_jobj_set(res, "version", aud_jstr(AUD_VERSION));
    aud_jobj_set(res, "ok", aud_jbool(total_v == 0u));
    aud_jobj_set(res, "files_audited", aud_jint((int64_t)file_arr->u.arr.len));
    aud_jobj_set(res, "total_violations", aud_jint((int64_t)total_v));
    aud_jobj_set(res, "pure_init", aud_jbool(opts ? opts->pure_init : false));
    aud_jobj_set(res, "no_olean", aud_jbool(opts ? opts->no_olean : false));
    aud_jobj_set(res, "files", file_arr);
    aud_jobj_set(res, "violations", violations);
    return res;
}

static const char *lean_flag_val(int *idx, int argc, char **argv, const char *flag) {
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

static void append_csv_tokens(const char *csv, AudStrVec *out) {
    if (!csv || !*csv) return;
    const char *p = csv;
    while (*p) {
        const char *comma = strchr(p, ',');
        size_t len = comma ? (size_t)(comma - p) : strlen(p);
        char *raw = aud_xstrndup(p, len);
        char *trimmed = aud_trim_dup(raw);
        free(raw);
        if (trimmed && *trimmed) aud_sv_push_owned(out, trimmed);
        else free(trimmed);
        if (!comma) break;
        p = comma + 1;
    }
}

static void print_lean_usage(void) {
    printf("Usage: auditor lean <path...> [--pure-init] [--no-olean] [--forbid <csv>] [--deny-pattern <pat>] [--json] [--out-json <path>] [--strict]\n");
}

int aud_cmd_lean(int argc, char **argv) {
    AudStrVec paths, forbid, deny_pats;
    aud_sv_init(&paths);
    aud_sv_init(&forbid);
    aud_sv_init(&deny_pats);
    bool pure_init = false, no_olean = false, json_stdout = false, strict = false;
    const char *out_json = NULL;

    for (int i = 2; i < argc; i++) {
        const char *v;
        if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
            print_lean_usage();
            aud_sv_free(&paths); aud_sv_free(&forbid); aud_sv_free(&deny_pats);
            return 0;
        } else if (strcmp(argv[i], "--pure-init") == 0) {
            pure_init = true;
        } else if (strcmp(argv[i], "--no-olean") == 0) {
            no_olean = true;
        } else if (strcmp(argv[i], "--json") == 0) {
            json_stdout = true;
        } else if (strcmp(argv[i], "--strict") == 0) {
            strict = true;
        } else if ((v = lean_flag_val(&i, argc, argv, "--forbid")) != NULL) {
            append_csv_tokens(v, &forbid);
        } else if ((v = lean_flag_val(&i, argc, argv, "--deny-pattern")) != NULL) {
            if (*v) aud_sv_push(&deny_pats, v);
        } else if ((v = lean_flag_val(&i, argc, argv, "--out-json")) != NULL) {
            out_json = v;
        } else if (argv[i][0] != '-') {
            aud_sv_push(&paths, argv[i]);
        } else {
            fprintf(stderr, "error: unknown option %s\n", argv[i]);
            aud_sv_free(&paths); aud_sv_free(&forbid); aud_sv_free(&deny_pats);
            return 2;
        }
    }

    if (paths.len == 0u) {
        fprintf(stderr, "error: lean requires at least one <path...>\n");
        print_lean_usage();
        aud_sv_free(&paths); aud_sv_free(&forbid); aud_sv_free(&deny_pats);
        return 2;
    }

    double t0 = aud_now_ms();
    AudLeanOpts opts = {
        .pure_init = pure_init,
        .no_olean = no_olean,
        .forbid = &forbid,
        .deny_patterns = &deny_pats
    };
    AudJson *res = aud_lean_run(&paths, &opts);
    aud_sv_free(&paths);
    aud_sv_free(&forbid);
    aud_sv_free(&deny_pats);
    if (!res) return 1;

    if (out_json && *out_json) {
        char *dump = aud_json_dump(res, true, false);
        if (dump) {
            aud_write_file(out_json, dump, strlen(dump));
            free(dump);
        }
    }

    bool ok = aud_jobj_bool(res, "ok", false);
    if (json_stdout) {
        char *s = aud_json_dump(res, true, false);
        printf("%s\n", s ? s : "{}");
        free(s);
    } else {
        int64_t nfiles = aud_jobj_int(res, "files_audited", 0);
        int64_t nviols = aud_jobj_int(res, "total_violations", 0);
        printf("[AUDITOR-LEAN v%s] files=%lld ok=%s violations=%lld (%.1f ms)\n",
               AUD_VERSION, (long long)nfiles, ok ? "true" : "false",
               (long long)nviols, aud_now_ms() - t0);
        AudJson *files = aud_jobj_get(res, "files");
        if (files && files->kind == AUD_JSON_ARR) {
            for (size_t i = 0; i < files->u.arr.len; i++) {
                AudJson *f = files->u.arr.items[i];
                bool fok = aud_jobj_bool(f, "ok", false);
                printf("  [%s] %s pure_init=%s theorems=%lld violations=%lld\n",
                       fok ? "OK" : "FAIL",
                       aud_jobj_str(f, "path", ""),
                       pure_init ? "true" : "false",
                       (long long)aud_jobj_int(f, "theorem_count", 0),
                       (long long)aud_jobj_int(f, "violation_count", 0));
            }
        }
        AudJson *viols = aud_jobj_get(res, "violations");
        if (viols && viols->kind == AUD_JSON_ARR) {
            for (size_t i = 0; i < viols->u.arr.len && i < 50u; i++) {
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

#endif /* !AUD_WASM_FREESTANDING */
