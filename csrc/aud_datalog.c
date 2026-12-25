#include "auditor.h"

#include <ctype.h>
#include <sys/stat.h>

static const char *const SKIP_DIRS[] = {
    ".git", ".repos", "node_modules", "vendor", "third_party", "patches",
    "testdata", "fixtures", "dist-electron", ".vite-plus", ".next", ".turbo",
    ".cache", "refs", "archive", "target", ".venv", "venv", "build", "dist",
    ".wrangler", "__pycache__", ".lake", NULL
};

static const char *const BIN_SKIP_DIRS[] = {
    ".git", "node_modules", "refs", "archive", "target", ".venv", ".lake", NULL
};

static const char *const HOSTED_LIBC_HEADERS[] = {
    "stdio.h", "stdlib.h", "unistd.h", "fcntl.h", "pthread.h",
    "sys/socket.h", "sys/types.h", "arpa/inet.h", "netinet/in.h", "dlfcn.h",
    "time.h", "signal.h", "dirent.h", "sys/stat.h", "sys/mman.h", "netdb.h", "math.h", NULL
};

bool aud_is_hosted_libc_header(const char *h) {
    if (!h) return false;
    for (size_t i = 0; HOSTED_LIBC_HEADERS[i]; i++) {
        if (strcmp(HOSTED_LIBC_HEADERS[i], h) == 0) return true;
    }
    return false;
}

static bool is_ident_char(char c) {
    return isalnum((unsigned char)c) || c == '_';
}

static const char *detect_lang(const char *rel) {
    const char *dot = strrchr(rel, '.');
    if (!dot) return NULL;
    dot++;
    if (strcasecmp(dot, "c") == 0 || strcasecmp(dot, "h") == 0) return "c";
    if (strcasecmp(dot, "cc") == 0 || strcasecmp(dot, "cpp") == 0 ||
        strcasecmp(dot, "cxx") == 0 || strcasecmp(dot, "hpp") == 0) return "cpp";
    if (strcasecmp(dot, "lean") == 0) return "lean";
    if (strcasecmp(dot, "rs") == 0) return "rs";
    if (strcasecmp(dot, "js") == 0 || strcasecmp(dot, "mjs") == 0 ||
        strcasecmp(dot, "ts") == 0 || strcasecmp(dot, "tsx") == 0) return "js";
    return NULL;
}

static char *dir_bucket_of(const char *rel) {
    const char *sl = strchr(rel, '/');
    if (!sl) return aud_xstrdup(".");
    return aud_xstrndup(rel, (size_t)(sl - rel));
}

bool aud_is_test_or_tool_path(const char *rel) {
    if (!rel) return false;
    char *low = aud_str_lower(rel);
    char *copy = aud_xstrdup(low);
    char *save = NULL;
    for (char *tok = strtok_r(copy, "/", &save); tok; tok = strtok_r(NULL, "/", &save)) {
        if (strcmp(tok, "test") == 0 || strcmp(tok, "tests") == 0 ||
            aud_ends_with(tok, "test") || aud_ends_with(tok, "tests") ||
            strcmp(tok, "oracles") == 0 || strcmp(tok, "benchmarks") == 0 ||
            strcmp(tok, "experiments") == 0 || strcmp(tok, "examples") == 0) {
            free(copy);
            free(low);
            return true;
        }
    }
    free(copy);
    const char *base = aud_basename(low);
    static const char *const TOKS[] = {"test", "selftest", "sabotage", "oracle", "probe", "bench", "mock", NULL};
    bool hit = false;
    for (size_t i = 0; TOKS[i]; i++) {
        if (strstr(base, TOKS[i])) { hit = true; break; }
    }
    free(low);
    return hit;
}

/* ---- Datalog ---- */
void aud_dl_init(AudDatalog *dl) {
    aud_map_init(&dl->rels);
    aud_map_init(&dl->seen);
}

static void free_sv_void(void *p) {
    AudStrVec *v = (AudStrVec *)p;
    aud_sv_free(v);
    free(v);
}

void aud_dl_free(AudDatalog *dl) {
    aud_map_free(&dl->rels, free_sv_void);
    aud_map_free(&dl->seen, NULL);
}

bool aud_dl_add(AudDatalog *dl, const char *rel, const char *tuple_joined) {
    AudStr key;
    aud_sb_init(&key);
    aud_sb_printf(&key, "%s\x1e%s", rel, tuple_joined);
    bool is_new = aud_map_set(&dl->seen, key.data, (void *)1);
    aud_sb_free(&key);
    if (!is_new) return false;
    AudStrVec *v = aud_map_get(&dl->rels, rel);
    if (!v) {
        v = aud_xcalloc(1, sizeof(AudStrVec));
        aud_sv_init(v);
        aud_map_set(&dl->rels, rel, v);
    }
    aud_sv_push(v, tuple_joined);
    return true;
}

const AudStrVec *aud_dl_get(const AudDatalog *dl, const char *rel) {
    return (const AudStrVec *)aud_map_get(&dl->rels, rel);
}

/* ---- Comment strippers ---- */
char *aud_strip_c_comments_and_strings(const char *text, bool keep_strings) {
    size_t n = strlen(text);
    AudStr sb; aud_sb_init(&sb);
    size_t i = 0;
    while (i < n) {
        char c = text[i];
        char nxt = (i + 1 < n) ? text[i + 1] : 0;
        if (c == '/' && nxt == '/') {
            i += 2;
            while (i < n && text[i] != '\n') { aud_sb_putc(&sb, ' '); i++; }
        } else if (c == '/' && nxt == '*') {
            aud_sb_puts(&sb, "  ");
            i += 2;
            while (i < n) {
                if (text[i] == '*' && i + 1 < n && text[i + 1] == '/') {
                    aud_sb_puts(&sb, "  ");
                    i += 2;
                    break;
                }
                aud_sb_putc(&sb, text[i] == '\n' ? '\n' : ' ');
                i++;
            }
        } else if (!keep_strings && (c == '"' || c == '\'' || c == '`')) {
            char q = c;
            aud_sb_putc(&sb, q);
            i++;
            while (i < n) {
                char ch = text[i];
                if (ch == '\\' && i + 1 < n) { aud_sb_puts(&sb, "  "); i += 2; continue; }
                if (ch == q) { aud_sb_putc(&sb, q); i++; break; }
                aud_sb_putc(&sb, ch == '\n' ? '\n' : ' ');
                i++;
            }
        } else {
            aud_sb_putc(&sb, c);
            i++;
        }
    }
    return aud_sb_take(&sb);
}

char *aud_strip_lean_comments(const char *text) {
    size_t n = strlen(text);
    AudStr sb; aud_sb_init(&sb);
    size_t i = 0, depth = 0;
    while (i < n) {
        char c = text[i];
        char nxt = (i + 1 < n) ? text[i + 1] : 0;
        if (depth == 0 && c == '-' && nxt == '-') {
            i += 2;
            while (i < n && text[i] != '\n') { aud_sb_putc(&sb, ' '); i++; }
        } else if (c == '/' && nxt == '-') {
            depth++; aud_sb_puts(&sb, "  "); i += 2;
        } else if (depth > 0 && c == '-' && nxt == '/') {
            depth--; aud_sb_puts(&sb, "  "); i += 2;
        } else if (depth > 0) {
            aud_sb_putc(&sb, c == '\n' ? '\n' : ' '); i++;
        } else if (c == '\'') {
            bool prev_ident = (i > 0) &&
                (isalnum((unsigned char)text[i - 1]) || text[i - 1] == '_' || text[i - 1] == '\'');
            if (!prev_ident && i + 2 < n && text[i + 1] != '\\' && text[i + 1] != '\'' &&
                text[i + 1] != '\n' && text[i + 2] == '\'') {
                aud_sb_puts(&sb, "   ");
                i += 3;
            } else if (!prev_ident && i + 3 < n && text[i + 1] == '\\' &&
                       text[i + 2] != '\n' && text[i + 3] == '\'') {
                aud_sb_puts(&sb, "    ");
                i += 4;
            } else {
                aud_sb_putc(&sb, c);
                i++;
            }
        } else if (c == '"') {
            aud_sb_putc(&sb, '"'); i++;
            while (i < n) {
                if (text[i] == '\\' && i + 1 < n) {
                    aud_sb_putc(&sb, ' ');
                    aud_sb_putc(&sb, text[i + 1] == '\n' ? '\n' : ' ');
                    i += 2;
                    continue;
                }
                if (text[i] == '"') { aud_sb_putc(&sb, '"'); i++; break; }
                aud_sb_putc(&sb, text[i] == '\n' ? '\n' : ' '); i++;
            }
        } else {
            aud_sb_putc(&sb, c); i++;
        }
    }
    return aud_sb_take(&sb);
}

/* ---- Git Metadata & File Discovery ---- */
static bool list_git_rel_files(const char *const argv[], AudStrVec *out) {
    AudStr sb;
    int rc = -1;
    if (!aud_exec_readonly(argv, &sb, &rc) || rc != 0) {
        aud_sb_free(&sb);
        return false;
    }
    size_t pos = 0;
    while (pos < sb.len) {
        const char *rel = sb.data + pos;
        size_t rlen = strlen(rel);
        if (rlen >= sb.len - pos) break;
        pos += rlen + 1;
        if (rlen == 0) continue;
        bool skip = false;
        char *copy = aud_xstrdup(rel);
        char *save = NULL;
        for (char *tok = strtok_r(copy, "/", &save); tok; tok = strtok_r(NULL, "/", &save)) {
            for (size_t i = 0; SKIP_DIRS[i]; i++) {
                if (strcmp(tok, SKIP_DIRS[i]) == 0) { skip = true; break; }
            }
            if (skip) break;
        }
        free(copy);
        if (!skip && detect_lang(rel)) aud_sv_push(out, rel);
    }
    aud_sb_free(&sb);
    return true;
}

void aud_collect_git_meta(const char *repo, AudGitMeta *gm) {
    memset(gm, 0, sizeof(*gm));
    const char *top_argv[] = {"git", "-C", repo, "rev-parse", "--show-toplevel", NULL};
    AudStr out;
    int rc = -1;
    if (!aud_exec_readonly(top_argv, &out, &rc) || rc != 0) {
        aud_sb_free(&out);
        gm->head_sha = aud_xstrdup("");
        gm->tree_sha = aud_xstrdup("");
        gm->branch = aud_xstrdup("");
        return;
    }
    aud_sb_free(&out);
    gm->is_git = true;

    const char *head_argv[] = {"git", "-C", repo, "rev-parse", "HEAD", NULL};
    if (aud_exec_readonly(head_argv, &out, &rc) && rc == 0) aud_sb_trim(&out);
    gm->head_sha = aud_sb_take(&out);

    const char *tree_argv[] = {"git", "-C", repo, "rev-parse", "HEAD^{tree}", NULL};
    if (aud_exec_readonly(tree_argv, &out, &rc) && rc == 0) aud_sb_trim(&out);
    gm->tree_sha = aud_sb_take(&out);

    const char *br_argv[] = {"git", "-C", repo, "rev-parse", "--abbrev-ref", "HEAD", NULL};
    if (aud_exec_readonly(br_argv, &out, &rc) && rc == 0) aud_sb_trim(&out);
    gm->branch = aud_sb_take(&out);

    const char *st_argv[] = {"git", "-C", repo, "status", "--porcelain", NULL};
    if (aud_exec_readonly(st_argv, &out, &rc) && rc == 0) {
        char *save = NULL;
        for (char *ln = strtok_r(out.data, "\n", &save); ln; ln = strtok_r(NULL, "\n", &save)) {
            char *t = aud_trim_dup(ln);
            if (*t) gm->dirty_count++;
            free(t);
        }
    }
    aud_sb_free(&out);

    AudStrVec untr; aud_sv_init(&untr);
    const char *untr_argv[] = {"git", "-C", repo, "ls-files", "--others", "--exclude-standard", "-z", NULL};
    if (list_git_rel_files(untr_argv, &untr)) gm->untracked_source_count = untr.len;
    aud_sv_free(&untr);
}

void aud_git_meta_free(AudGitMeta *gm) {
    free(gm->head_sha);
    free(gm->tree_sha);
    free(gm->branch);
}

static void src_walk_cb(const char *full, const char *rel, bool is_dir, void *ctx) {
    (void)full;
    if (is_dir) return;
    AudStrVec *out = (AudStrVec *)ctx;
    if (out->len >= AUD_MAX_FILES_WALK) return;
    if (rel[0] == '.') return;
    if (detect_lang(rel)) aud_sv_push(out, rel);
}

typedef struct { AudStrVec *wasms; AudStrVec *ring0s; } BinWalkCtx;

static void bin_walk_cb(const char *full, const char *rel, bool is_dir, void *ctx) {
    (void)full;
    if (is_dir) return;
    BinWalkCtx *bw = (BinWalkCtx *)ctx;
    const char *base = aud_basename(rel);
    if (aud_ends_with(base, ".wasm")) aud_sv_push(bw->wasms, rel);
    else if (aud_ends_with(base, "_ring0.o")) aud_sv_push(bw->ring0s, rel);
}

static char *resolve_local_include(const char *src_rel, const char *target, const AudMap *known, char **out_dir) {
    char *src_parent = aud_dirname(src_rel);
    char *joined = (strcmp(src_parent, ".") == 0) ? aud_xstrdup(target) : aud_path_join(src_parent, target);
    char *cand = aud_norm_rel(joined);
    free(src_parent);
    free(joined);
    if (aud_map_has(known, cand)) {
        *out_dir = dir_bucket_of(cand);
        return cand;
    }
    static const char *const EXTS[] = {
        "", ".h", ".c", ".hpp", ".cpp",
        ".js", ".mjs", ".ts", ".tsx",
        "/index.js", "/index.mjs", "/index.ts", "/index.tsx", NULL
    };
    for (size_t i = 0; EXTS[i]; i++) {
        AudStr w; aud_sb_init(&w);
        aud_sb_printf(&w, "%s%s", cand, EXTS[i]);
        if (aud_map_has(known, w.data)) {
            *out_dir = dir_bucket_of(w.data);
            free(cand);
            return aud_sb_take(&w);
        }
        aud_sb_free(&w);
    }
    size_t clen = strlen(cand);
    if ((clen > 3 && aud_ends_with(cand, ".js")) || (clen > 4 && aud_ends_with(cand, ".mjs"))) {
        size_t slen = aud_ends_with(cand, ".mjs") ? clen - 4 : clen - 3;
        static const char *const TS_EXTS[] = {".ts", ".tsx", NULL};
        for (size_t i = 0; TS_EXTS[i]; i++) {
            AudStr w; aud_sb_init(&w);
            aud_sb_putsn(&w, cand, slen);
            aud_sb_puts(&w, TS_EXTS[i]);
            if (aud_map_has(known, w.data)) {
                *out_dir = dir_bucket_of(w.data);
                free(cand);
                return aud_sb_take(&w);
            }
            aud_sb_free(&w);
        }
    }
    free(cand);

    AudStr sfx; aud_sb_init(&sfx);
    aud_sb_printf(&sfx, "/%s", target);
    AudStrVec matches; aud_sv_init(&matches);
    for (size_t i = 0; i < known->cap; i++) {
        if (known->slots[i].state == 1) {
            const char *kp = known->slots[i].key;
            if (strcmp(kp, target) == 0 || aud_ends_with(kp, sfx.data)) aud_sv_push(&matches, kp);
        }
    }
    aud_sb_free(&sfx);
    if (matches.len > 0) {
        aud_sv_sort(&matches);
        char *r = aud_xstrdup(matches.items[0]);
        *out_dir = dir_bucket_of(r);
        aud_sv_free(&matches);
        return r;
    }
    aud_sv_free(&matches);
    *out_dir = strchr(target, '/') ? dir_bucket_of(target) : aud_xstrdup("");
    return aud_xstrdup(target);
}

static void add_include(AudFactBase *fb, const char *src, const char *sdir, const char *tgt,
                        const char *tdir, bool is_sys, const char *lang, size_t line) {
    fb->includes = aud_xrealloc(fb->includes, (fb->nincludes + 1) * sizeof(AudIncludeFact));
    fb->includes[fb->nincludes++] = (AudIncludeFact){
        .src_file = aud_xstrdup(src),
        .src_dir = aud_xstrdup(sdir),
        .target = aud_xstrdup(tgt),
        .target_dir = aud_xstrdup(tdir),
        .is_system = is_sys,
        .lang = aud_xstrdup(lang),
        .line = line
    };
}

static bool lean_consume_kw(const char **pp, const char *kw) {
    const char *p = *pp;
    size_t n = strlen(kw);
    if (strncmp(p, kw, n) != 0) return false;
    char nxt = p[n];
    if (isalnum((unsigned char)nxt) || nxt == '_' || nxt == '\'') return false;
    p += n;
    while (*p == ' ' || *p == '\t') p++;
    *pp = p;
    return true;
}

static void check_lean_attr_entry(const char *s, const char *e, size_t lno, AudStrVec *out) {
    while (s < e && (*s == ' ' || *s == '\t')) s++;
    while (s < e) {
        if (*s == '-') {
            s++;
            while (s < e && (*s == ' ' || *s == '\t')) s++;
            continue;
        }
        size_t rem = (size_t)(e - s);
        if (rem >= 5 && strncmp(s, "local", 5) == 0 && (rem == 5 || s[5] == ' ' || s[5] == '\t')) {
            s += 5;
            while (s < e && (*s == ' ' || *s == '\t')) s++;
            continue;
        }
        if (rem >= 6 && strncmp(s, "scoped", 6) == 0 && (rem == 6 || s[6] == ' ' || s[6] == '\t')) {
            s += 6;
            while (s < e && (*s == ' ' || *s == '\t')) s++;
            continue;
        }
        break;
    }
    const char *hs = s;
    while (s < e && (isalnum((unsigned char)*s) || *s == '_' || *s == '.')) s++;
    size_t hlen = (size_t)(s - hs);
    if (hlen == 0 || hlen >= 64) return;
    char head[64];
    memcpy(head, hs, hlen);
    head[hlen] = '\0';
    if (!strcmp(head, "csimp") || !strcmp(head, "extern") ||
        !strcmp(head, "implemented_by") || !strcmp(head, "init") || !strcmp(head, "builtin_init")) {
        aud_sv_pushf(out, "%zu: @[%s] compiler/runtime escape", lno, head);
    } else if (!strcmp(head, "megatheorem") || !strcmp(head, "megatheorem_corollary")) {
        aud_sv_pushf(out, "%zu: @[%s] megatheorem axiom escape", lno, head);
    }
}

static void scan_lean_attr_escapes(const char *lstr, size_t lno, AudStrVec *out) {
    const char *p = lstr;
    while ((p = strstr(p, "@[")) != NULL) {
        p += 2;
        int br_depth = 1, par_depth = 0, brc_depth = 0;
        const char *entry_start = p;
        while (*p && br_depth > 0) {
            char c = *p;
            if (c == '(') par_depth++;
            else if (c == ')' && par_depth > 0) par_depth--;
            else if (c == '{') brc_depth++;
            else if (c == '}' && brc_depth > 0) brc_depth--;
            else if (c == '[') br_depth++;
            else if (c == ']') {
                br_depth--;
                if (br_depth == 0) {
                    check_lean_attr_entry(entry_start, p, lno, out);
                    p++;
                    break;
                }
            } else if (c == ',' && br_depth == 1 && par_depth == 0 && brc_depth == 0) {
                check_lean_attr_entry(entry_start, p, lno, out);
                entry_start = p + 1;
            }
            p++;
        }
        if (br_depth > 0) check_lean_attr_entry(entry_start, p, lno, out);
    }
}

static size_t skip_js_ws(const char *s, size_t n, size_t i, size_t *line) {
    while (i < n && isspace((unsigned char)s[i])) {
        if (s[i] == '\n') (*line)++;
        i++;
    }
    return i;
}

static char *read_js_quoted(const char *s, size_t n, size_t *pi, size_t *line) {
    size_t i = *pi;
    if (i >= n || (s[i] != '\'' && s[i] != '"')) return NULL;
    char q = s[i++];
    size_t start = i;
    while (i < n && s[i] != q && s[i] != '\n') {
        if (s[i] == '\\' && i + 1 < n) {
            if (s[i + 1] == '\n') (*line)++;
            i += 2;
            continue;
        }
        i++;
    }
    if (i >= n || s[i] != q) { *pi = i; return NULL; }
    char *val = aud_xstrndup(s + start, i - start);
    *pi = i + 1;
    return val;
}

static bool is_ts_type_only_after_kw(const char *s, size_t n, size_t k) {
    if (k + 4 > n || memcmp(s + k, "type", 4) != 0) return false;
    if (k + 4 < n && (isalnum((unsigned char)s[k + 4]) || s[k + 4] == '_' || s[k + 4] == '$')) return false;
    size_t dummy = 0;
    size_t m = skip_js_ws(s, n, k + 4, &dummy);
    if (m >= n) return false;
    if (s[m] == '{' || s[m] == '*') return true;
    if (isalpha((unsigned char)s[m]) || s[m] == '_' || s[m] == '$') {
        size_t e = m;
        while (e < n && (isalnum((unsigned char)s[e]) || s[e] == '_' || s[e] == '$')) e++;
        return !(e - m == 4 && memcmp(s + m, "from", 4) == 0);
    }
    return false;
}

static void maybe_add_js_rel_edge(AudFactBase *fb, const char *rel, const char *sdir,
                                  const char *spec, const AudMap *known, size_t lno) {
    if (!spec) return;
    if (aud_starts_with(spec, "./") || aud_starts_with(spec, "../") ||
        strcmp(spec, ".") == 0 || strcmp(spec, "..") == 0) {
        char *td = NULL, *rt = resolve_local_include(rel, spec, known, &td);
        add_include(fb, rel, sdir, rt, td, false, "js", lno);
        free(rt);
        free(td);
    }
}

static void extract_js_imports(AudFactBase *fb, const char *rel, const char *sdir,
                               const char *clean, const AudMap *known) {
    size_t n = strlen(clean), i = 0, lno = 1;
    size_t brace_depth = 0, kw_depth = 0;
    bool in_imp_exp = false;
    while (i < n) {
        char c = clean[i];
        if (c == '\n') { lno++; i++; continue; }
        if (c == '\'' || c == '"') {
            char q = c;
            i++;
            while (i < n && clean[i] != q && clean[i] != '\n') {
                if (clean[i] == '\\' && i + 1 < n) {
                    if (clean[i + 1] == '\n') lno++;
                    i += 2;
                    continue;
                }
                i++;
            }
            if (i < n && clean[i] == q) i++;
            continue;
        }
        if (c == '`') {
            i++;
            while (i < n && clean[i] != '`') {
                if (clean[i] == '\\' && i + 1 < n) {
                    if (clean[i + 1] == '\n') lno++;
                    i += 2;
                    continue;
                }
                if (clean[i] == '\n') lno++;
                i++;
            }
            if (i < n && clean[i] == '`') i++;
            continue;
        }
        if (c == '{') { brace_depth++; i++; continue; }
        if (c == '}') { if (brace_depth > 0) brace_depth--; i++; continue; }
        if (c == ';') {
            if (in_imp_exp && brace_depth <= kw_depth) in_imp_exp = false;
            i++;
            continue;
        }
        if (isalpha((unsigned char)c) || c == '_' || c == '$') {
            size_t st = i;
            bool prop_access = (st > 0 && clean[st - 1] == '.');
            size_t kw_line = lno;
            while (i < n && (isalnum((unsigned char)clean[i]) || clean[i] == '_' || clean[i] == '$')) i++;
            size_t tlen = i - st;
            if (!prop_access && tlen == 6 && memcmp(clean + st, "import", 6) == 0) {
                size_t k = skip_js_ws(clean, n, i, &lno);
                if (k < n && (clean[k] == '\'' || clean[k] == '"')) {
                    char *spec = read_js_quoted(clean, n, &k, &lno);
                    maybe_add_js_rel_edge(fb, rel, sdir, spec, known, kw_line);
                    free(spec);
                    i = k;
                } else if (k < n && clean[k] == '(') {
                    k = skip_js_ws(clean, n, k + 1, &lno);
                    if (k < n && (clean[k] == '\'' || clean[k] == '"')) {
                        char *spec = read_js_quoted(clean, n, &k, &lno);
                        maybe_add_js_rel_edge(fb, rel, sdir, spec, known, kw_line);
                        free(spec);
                    }
                    i = k;
                } else if (is_ts_type_only_after_kw(clean, n, k)) {
                    in_imp_exp = false;
                    i = k;
                } else {
                    in_imp_exp = true;
                    kw_depth = brace_depth;
                    i = k;
                }
                continue;
            }
            if (!prop_access && tlen == 6 && memcmp(clean + st, "export", 6) == 0) {
                size_t k = skip_js_ws(clean, n, i, &lno);
                if (is_ts_type_only_after_kw(clean, n, k)) {
                    in_imp_exp = false;
                } else {
                    in_imp_exp = true;
                    kw_depth = brace_depth;
                }
                i = k;
                continue;
            }
            if (!prop_access && in_imp_exp && brace_depth == kw_depth &&
                tlen == 4 && memcmp(clean + st, "from", 4) == 0) {
                size_t k = skip_js_ws(clean, n, i, &lno);
                if (k < n && (clean[k] == '\'' || clean[k] == '"')) {
                    char *spec = read_js_quoted(clean, n, &k, &lno);
                    maybe_add_js_rel_edge(fb, rel, sdir, spec, known, kw_line);
                    free(spec);
                    in_imp_exp = false;
                    i = k;
                    continue;
                }
                i = k;
                continue;
            }
            if (!prop_access && tlen == 7 && memcmp(clean + st, "require", 7) == 0) {
                size_t k = skip_js_ws(clean, n, i, &lno);
                if (k < n && clean[k] == '(') {
                    k = skip_js_ws(clean, n, k + 1, &lno);
                    if (k < n && (clean[k] == '\'' || clean[k] == '"')) {
                        char *spec = read_js_quoted(clean, n, &k, &lno);
                        size_t endp = skip_js_ws(clean, n, k, &lno);
                        if (endp < n && clean[endp] == ')') {
                            maybe_add_js_rel_edge(fb, rel, sdir, spec, known, kw_line);
                            k = endp + 1;
                        }
                        free(spec);
                    }
                    i = k;
                    continue;
                }
            }
            continue;
        }
        i++;
    }
}

static void extract_facts_for_file(AudFactBase *fb, const char *rel, const char *lang,
                                   const char *text, const AudMap *known) {
    char *sdir = dir_bucket_of(rel);

    if (strcmp(lang, "c") == 0 || strcmp(lang, "cpp") == 0) {
        char *clean = aud_strip_c_comments_and_strings(text, true);
        AudStrVec lines; aud_sv_init(&lines); aud_split_lines(clean, &lines);
        for (size_t li_idx = 0; li_idx < lines.len; li_idx++) {
            const char *t = lines.items[li_idx];
            size_t lno = li_idx + 1;
            while (*t == ' ' || *t == '\t') t++;
            if (*t != '#') continue;
            t++;
            while (*t == ' ' || *t == '\t') t++;
            if (strncmp(t, "include", 7) == 0 && !is_ident_char(t[7])) {
                t += 7;
                while (*t == ' ' || *t == '\t') t++;
                if (*t == '<' || *t == '"') {
                    char endc = (*t == '<') ? '>' : '"';
                    const char *s = ++t;
                    while (*t && *t != endc) t++;
                    if (*t == endc && t > s) {
                        char *raw_tgt = aud_xstrndup(s, (size_t)(t - s));
                        if (endc == '>') {
                            add_include(fb, rel, sdir, raw_tgt, "<system>", true, lang, lno);
                        } else {
                            char *td = NULL, *rt = resolve_local_include(rel, raw_tgt, known, &td);
                            add_include(fb, rel, sdir, rt, td, false, lang, lno);
                            free(rt);
                            free(td);
                        }
                        free(raw_tgt);
                    }
                }
            }
        }
        aud_sv_free(&lines);
        free(clean);
    } else if (strcmp(lang, "lean") == 0) {
        char *clean = aud_strip_lean_comments(text);
        AudLeanItemFact li = { .file = aud_xstrdup(rel) };
        aud_sv_init(&li.axiom_names);
        aud_sv_init(&li.kernel_escapes);
        AudStrVec lines; aud_sv_init(&lines); aud_split_lines(clean, &lines);
        for (size_t li_idx = 0; li_idx < lines.len; li_idx++) {
            const char *lstr = lines.items[li_idx], *t = lstr;
            size_t lno = li_idx + 1;
            scan_lean_attr_escapes(lstr, lno, &li.kernel_escapes);
            const char *mx = strstr(lstr, ".megatheoremAx");
            if (mx && !isalnum((unsigned char)mx[14]) && mx[14] != '_' && mx[14] != '\'') {
                aud_sv_pushf(&li.kernel_escapes, "%zu: .megatheoremAx private axiom escape", lno);
            }
            while (*t == ' ' || *t == '\t') t++;
            bool saw_unsafe = false;
            for (;;) {
                if (lean_consume_kw(&t, "unsafe")) { saw_unsafe = true; continue; }
                if (lean_consume_kw(&t, "public") || lean_consume_kw(&t, "private") ||
                    lean_consume_kw(&t, "protected") || lean_consume_kw(&t, "meta") ||
                    lean_consume_kw(&t, "noncomputable") || lean_consume_kw(&t, "scoped") ||
                    lean_consume_kw(&t, "local") || lean_consume_kw(&t, "nonrec") ||
                    lean_consume_kw(&t, "partial")) continue;
                break;
            }
            if (saw_unsafe) {
                aud_sv_pushf(&li.kernel_escapes, "%zu: unsafe declaration/block", lno);
            }
            if (strncmp(t, "import", 6) == 0 && isspace((unsigned char)t[6])) {
                t += 6;
                while (*t == ' ' || *t == '\t') t++;
                bool saw_import_all = false;
                for (;;) {
                    if (lean_consume_kw(&t, "all")) { saw_import_all = true; continue; }
                    if (lean_consume_kw(&t, "public") || lean_consume_kw(&t, "meta")) continue;
                    break;
                }
                if (saw_import_all) {
                    aud_sv_pushf(&li.kernel_escapes, "%zu: import all module-encapsulation bypass", lno);
                }
                const char *ms = t;
                while (isalnum((unsigned char)*t) || *t == '_' || *t == '.') t++;
                if (t > ms) {
                    char *mn = aud_xstrndup(ms, (size_t)(t - ms));
                    AudStr mf; aud_sb_init(&mf);
                    for (char *q = mn; *q; q++) aud_sb_putc(&mf, *q == '.' ? '/' : *q);
                    aud_sb_puts(&mf, ".lean");
                    bool is_sys = aud_starts_with(mn, "Init") || aud_starts_with(mn, "Std") || aud_starts_with(mn, "Lean");
                    bool known_m = aud_map_has(known, mf.data);
                    char *td = known_m ? dir_bucket_of(mf.data) : aud_xstrdup("<lean>");
                    add_include(fb, rel, sdir, known_m ? mf.data : mn, td, is_sys, "lean", lno);
                    free(td); aud_sb_free(&mf); free(mn);
                }
            } else if (strncmp(t, "theorem", 7) == 0 && isspace((unsigned char)t[7])) {
                li.theorems++;
            } else if (strncmp(t, "lemma", 5) == 0 && isspace((unsigned char)t[5])) {
                li.lemmas++;
            } else if (strncmp(t, "axiom", 5) == 0 && isspace((unsigned char)t[5])) {
                t += 5;
                while (isspace((unsigned char)*t)) t++;
                const char *as = t;
                while (isalnum((unsigned char)*t) || *t == '_' || *t == '.' || *t == '\'') t++;
                li.axioms++;
                aud_sv_push_owned(&li.axiom_names, aud_xstrndup(as, (size_t)(t - as)));
            } else if (strncmp(t, "megatheorem", 11) == 0 && isspace((unsigned char)t[11])) {
                t += 11;
                while (isspace((unsigned char)*t)) t++;
                const char *ms = t;
                while (isalnum((unsigned char)*t) || *t == '_' || *t == '.' || *t == '\'') t++;
                if (t > ms) {
                    char *mn = aud_xstrndup(ms, (size_t)(t - ms));
                    aud_sv_pushf(&li.kernel_escapes, "%zu: megatheorem declaration `%s` (unproved axiom)", lno, mn);
                    free(mn);
                } else {
                    aud_sv_pushf(&li.kernel_escapes, "%zu: megatheorem declaration (unproved axiom)", lno);
                }
            } else if ((strncmp(t, "initialize", 10) == 0 &&
                        (t[10] == '\0' || isspace((unsigned char)t[10]) || t[10] == ':' || t[10] == '<')) ||
                       (strncmp(t, "builtin_initialize", 18) == 0 &&
                        (t[18] == '\0' || isspace((unsigned char)t[18]) || t[18] == ':' || t[18] == '<'))) {
                aud_sv_pushf(&li.kernel_escapes, "%zu: initialize/builtin_initialize runtime hook", lno);
            }
            if (aud_re_match("(^|[^A-Za-z0-9_])sorry([^A-Za-z0-9_]|$)", lstr, false)) {
                li.sorry_lines = aud_xrealloc(li.sorry_lines, (li.nsorry + 1) * sizeof(size_t));
                li.sorry_lines[li.nsorry++] = lno;
            }
            if (aud_re_match("(^|[^A-Za-z0-9_])admit([^A-Za-z0-9_]|$)", lstr, false)) {
                aud_sv_pushf(&li.kernel_escapes, "%zu: admit", lno);
            }
            if (aud_re_match("(^|[^A-Za-z0-9_])native_decide([^A-Za-z0-9_]|$)", lstr, false)) {
                li.native_decide_lines = aud_xrealloc(li.native_decide_lines, (li.nnative + 1) * sizeof(size_t));
                li.native_decide_lines[li.nnative++] = lno;
            }
            if (strstr(lstr, "Lean.ofReduceBool") || strstr(lstr, "Lean.trustCompiler") ||
                aud_re_match("(^|[^A-Za-z0-9_])sorryAx([^A-Za-z0-9_]|$)", lstr, false)) {
                li.unsafe_axiom_lines = aud_xrealloc(li.unsafe_axiom_lines, (li.nunsafe + 1) * sizeof(size_t));
                li.unsafe_axiom_lines[li.nunsafe++] = lno;
            }
        }
        aud_sv_free(&lines);
        free(clean);
        fb->lean_items = aud_xrealloc(fb->lean_items, (fb->nlean_items + 1) * sizeof(AudLeanItemFact));
        fb->lean_items[fb->nlean_items++] = li;
    } else if (strcmp(lang, "rs") == 0) {
        AudStrVec lines; aud_sv_init(&lines); aud_split_lines(text, &lines);
        for (size_t li_idx = 0; li_idx < lines.len; li_idx++) {
            char *t = aud_trim_dup(lines.items[li_idx]);
            const char *u = t;
            if (aud_starts_with(u, "pub ")) u += 4;
            while (*u == ' ') u++;
            if (aud_starts_with(u, "use ") || aud_starts_with(u, "mod ")) {
                u += 4;
                while (*u == ' ') u++;
                const char *ms = u;
                while (isalnum((unsigned char)*u) || *u == '_' || *u == ':') u++;
                if (u > ms) {
                    char *mn = aud_xstrndup(ms, (size_t)(u - ms));
                    bool is_sys = aud_starts_with(mn, "std::") || aud_starts_with(mn, "core::") || aud_starts_with(mn, "alloc::");
                    add_include(fb, rel, sdir, mn, is_sys ? "<rs>" : sdir, is_sys, "rs", li_idx + 1);
                    free(mn);
                }
            }
            free(t);
        }
        aud_sv_free(&lines);
    } else if (strcmp(lang, "js") == 0) {
        char *clean = aud_strip_c_comments_and_strings(text, true);
        extract_js_imports(fb, rel, sdir, clean, known);
        free(clean);
    }
    free(sdir);
}

AudFactBase *aud_extract_repo_facts(const char *repo_path, bool include_binaries, bool include_untracked) {
    char *repo = aud_realpath(repo_path);
    if (!repo) repo = aud_xstrdup(repo_path);
    AudFactBase *fb = aud_xcalloc(1, sizeof(AudFactBase));
    fb->repo = aud_xstrdup(repo);
    aud_sv_init(&fb->ring0_object_paths);
    aud_collect_git_meta(repo, &fb->git_meta);

    AudStrVec rels; aud_sv_init(&rels);
    bool got_git = false;
    if (fb->git_meta.is_git) {
        const char *ls_argv[] = {"git", "-C", repo, "ls-files", "-z", NULL};
        if (list_git_rel_files(ls_argv, &rels)) {
            got_git = true;
            if (include_untracked) {
                const char *untr_argv[] = {"git", "-C", repo, "ls-files", "--others", "--exclude-standard", "-z", NULL};
                list_git_rel_files(untr_argv, &rels);
            }
            aud_sv_sort_dedup(&rels);
            if (rels.len > AUD_MAX_FILES_WALK) rels.len = AUD_MAX_FILES_WALK;
        }
    }
    if (!got_git) {
        aud_walk_dir(repo, SKIP_DIRS, 0, src_walk_cb, &rels);
        aud_sv_sort_dedup(&rels);
    }

    AudMap known; aud_map_init(&known);
    for (size_t i = 0; i < rels.len; i++) aud_map_set(&known, rels.items[i], (void *)1);

    for (size_t i = 0; i < rels.len; i++) {
        const char *rel = rels.items[i];
        char *fp = aud_path_join(repo, rel);
        size_t flen = 0;
        char *text = aud_read_file(fp, &flen);
        free(fp);
        if (!text) continue;
        if (flen > AUD_MAX_SOURCE_BYTES) { free(text); continue; }
        const char *lang = detect_lang(rel);
        if (!lang) { free(text); continue; }

        fb->files = aud_xrealloc(fb->files, (fb->nfiles + 1) * sizeof(AudFileFact));
        AudFileFact *ff = &fb->files[fb->nfiles++];
        ff->path = aud_xstrdup(rel);
        ff->dir = dir_bucket_of(rel);
        ff->lang = aud_xstrdup(lang);
        ff->size_bytes = flen;
        aud_sha256_hex(text, flen, ff->sha256);

        extract_facts_for_file(fb, rel, lang, text, &known);
        free(text);
    }
    aud_map_free(&known, NULL);
    aud_sv_free(&rels);

    if (include_binaries) {
        AudStrVec wasms, ring0s;
        aud_sv_init(&wasms); aud_sv_init(&ring0s);
        BinWalkCtx bwc = { .wasms = &wasms, .ring0s = &ring0s };
        aud_walk_dir(repo, BIN_SKIP_DIRS, 5, bin_walk_cb, &bwc);
        aud_sv_sort_dedup(&wasms);
        aud_sv_sort_dedup(&ring0s);
        for (size_t i = 0; i < wasms.len; i++) {
            fb->wasm_artifacts = aud_xrealloc(fb->wasm_artifacts, (fb->nwasm + 1) * sizeof(AudWasmArtifact));
            AudWasmArtifact *wa = &fb->wasm_artifacts[fb->nwasm++];
            memset(wa, 0, sizeof(*wa));
            wa->path = aud_xstrdup(wasms.items[i]);
        }
        for (size_t i = 0; i < ring0s.len; i++) {
            char *fp = aud_path_join(repo, ring0s.items[i]);
            aud_sv_push_owned(&fb->ring0_object_paths, fp);
        }
        aud_sv_free(&wasms);
        aud_sv_free(&ring0s);
    }

    free(repo);
    return fb;
}

void aud_fact_base_free(AudFactBase *fb) {
    if (!fb) return;
    free(fb->repo);
    aud_git_meta_free(&fb->git_meta);
    for (size_t i = 0; i < fb->nfiles; i++) {
        free(fb->files[i].path); free(fb->files[i].dir); free(fb->files[i].lang);
    }
    free(fb->files);
    for (size_t i = 0; i < fb->nincludes; i++) {
        free(fb->includes[i].src_file); free(fb->includes[i].src_dir);
        free(fb->includes[i].target); free(fb->includes[i].target_dir); free(fb->includes[i].lang);
    }
    free(fb->includes);
    for (size_t i = 0; i < fb->nlean_items; i++) {
        free(fb->lean_items[i].file); aud_sv_free(&fb->lean_items[i].axiom_names);
        aud_sv_free(&fb->lean_items[i].kernel_escapes);
        free(fb->lean_items[i].sorry_lines); free(fb->lean_items[i].native_decide_lines);
        free(fb->lean_items[i].unsafe_axiom_lines);
    }
    free(fb->lean_items);
    for (size_t i = 0; i < fb->nwasm; i++) {
        free(fb->wasm_artifacts[i].path); free(fb->wasm_artifacts[i].error);
        for (size_t k = 0; k < fb->wasm_artifacts[i].import_count; k++) {
            free(fb->wasm_artifacts[i].imports[k].module); free(fb->wasm_artifacts[i].imports[k].field);
        }
        free(fb->wasm_artifacts[i].imports);
    }
    free(fb->wasm_artifacts);
    aud_sv_free(&fb->ring0_object_paths);
    free(fb);
}

AudJson *aud_fact_counts_json(const AudFactBase *fb) {
    size_t lthms = 0;
    for (size_t i = 0; i < fb->nlean_items; i++) lthms += fb->lean_items[i].theorems + fb->lean_items[i].lemmas;
    return aud_jpack("iiiiii",
                     "files", (int64_t)fb->nfiles,
                     "includes", (int64_t)fb->nincludes,
                     "lean_files", (int64_t)fb->nlean_items,
                     "lean_theorems", (int64_t)lthms,
                     "wasm_artifacts", (int64_t)fb->nwasm,
                     "ring0_objects", (int64_t)fb->ring0_object_paths.len);
}

AudJson *aud_git_meta_json(const AudGitMeta *gm) {
    return aud_jpack("bsssii", "is_git", (int)gm->is_git, "head_sha", gm->head_sha,
                     "tree_sha", gm->tree_sha, "branch", gm->branch,
                     "dirty_count", (int64_t)gm->dirty_count,
                     "untracked_source_count", (int64_t)gm->untracked_source_count);
}

/* ---- Six Core Static Proofs ---- */
static AudProofRecord mk_proof(const char *id, const char *axis, const char *status, const char *eng,
                               const char *stmt, AudJson *ev) {
    return aud_make_proof(id, axis, status, eng, stmt, ev, NULL);
}

static AudProofRecord finish_space_proof(const char *id, const char *status, const char *eng,
                                         char *stmt_owned, AudJson *ev, AudStrVec *viols, size_t max_v) {
    AudProofRecord pr = aud_make_proof(id, "space", status, eng, stmt_owned, ev, NULL);
    free(stmt_owned);
    if (viols) {
        for (size_t i = 0; i < viols->len && i < max_v; i++) aud_sv_push(&pr.violations, viols->items[i]);
        aud_sv_free(viols);
    }
    return pr;
}

static void dl_add_pair(AudDatalog *dl, const char *rel, const char *a, const char *b) {
    char *t = aud_fmt("%s\x1f%s", a, b);
    aud_dl_add(dl, rel, t);
    free(t);
}

static void map_push_sv(AudMap *m, const char *k, const char *v) {
    AudStrVec *lst = aud_map_get(m, k);
    if (!lst) { lst = aud_xcalloc(1, sizeof(AudStrVec)); aud_sv_init(lst); aud_map_set(m, k, lst); }
    aud_sv_push(lst, v);
}

static size_t dl_fixpoint_reach(AudDatalog *dl, const char *rel, const AudMap *adj) {
    size_t iters = 0;
    while (iters++ < 128) {
        AudStrVec pending; aud_sv_init(&pending);
        const AudStrVec *rs = aud_dl_get(dl, rel);
        for (size_t i = 0; rs && i < rs->len; i++) {
            const char *sep = strchr(rs->items[i], '\x1f');
            AudStrVec *nx = sep ? aud_map_get(adj, sep + 1) : NULL;
            if (!nx) continue;
            char *u = aud_xstrndup(rs->items[i], (size_t)(sep - rs->items[i]));
            for (size_t k = 0; k < nx->len; k++) aud_sv_pushf(&pending, "%s\x1f%s", u, nx->items[k]);
            free(u);
        }
        bool changed = false;
        for (size_t i = 0; i < pending.len; i++) if (aud_dl_add(dl, rel, pending.items[i])) changed = true;
        aud_sv_free(&pending);
        if (!changed) break;
    }
    return iters;
}

static AudProofRecord finish_cycle_proof(AudStrVec *cycles, AudJson *ev, const char *eng,
                                         size_t edge_cnt, const char *viol_fmt) {
    if (cycles->len > 0) {
        aud_sv_sort(cycles);
        AudStrVec cv; aud_sv_init(&cv);
        for (size_t i = 0; i < cycles->len && i < 10; i++) aud_sv_pushf(&cv, "cycle participant: %s", cycles->items[i]);
        aud_sv_free(cycles);
        return finish_space_proof("DL-INCLUDE-ACYCLIC", "VIOLATION", eng,
                                  aud_fmt(viol_fmt, cv.len, edge_cnt), ev, &cv, 10);
    }
    aud_sv_free(cycles);
    return finish_space_proof("DL-INCLUDE-ACYCLIC", "PROVED", eng,
                              aud_fmt("Proved local include/import graph acyclic across %zu edge(s)", edge_cnt),
                              ev, NULL, 0);
}

static AudProofRecord prove_include_acyclic(const AudFactBase *fb) {
    AudMap local; aud_map_init(&local);
    for (size_t i = 0; i < fb->nfiles; i++) {
        if (!aud_is_test_or_tool_path(fb->files[i].path)) aud_map_set(&local, fb->files[i].path, (void *)1);
    }
    AudStrVec e_src, e_dst; aud_sv_init(&e_src); aud_sv_init(&e_dst);
    for (size_t i = 0; i < fb->nincludes; i++) {
        const AudIncludeFact *inc = &fb->includes[i];
        if (!inc->is_system && aud_map_has(&local, inc->src_file) && aud_map_has(&local, inc->target)) {
            aud_sv_push(&e_src, inc->src_file);
            aud_sv_push(&e_dst, inc->target);
        }
    }
    aud_map_free(&local, NULL);

    if (e_src.len == 0) {
        aud_sv_free(&e_src); aud_sv_free(&e_dst);
        return mk_proof("DL-INCLUDE-ACYCLIC", "space", "NOT_APPLICABLE", "datalog",
                        "No local multi-file include edges present", NULL);
    }

    size_t edge_cnt = e_src.len;
    AudMap adj; aud_map_init(&adj);
    AudStrVec nodes; aud_sv_init(&nodes);
    for (size_t i = 0; i < edge_cnt; i++) {
        map_push_sv(&adj, e_src.items[i], e_dst.items[i]);
        aud_sv_push_unique(&nodes, e_src.items[i]);
        aud_sv_push_unique(&nodes, e_dst.items[i]);
    }
    aud_sv_sort(&nodes);
    AudMap state; aud_map_init(&state);
    AudStrVec cycles; aud_sv_init(&cycles);
    typedef struct { const char *u; size_t idx; } Frame;
    Frame *stk = NULL; size_t slen = 0, scap = 0;
    for (size_t ni = 0; ni < nodes.len; ni++) {
        const char *start = nodes.items[ni];
        if (aud_map_has(&state, start)) continue;
        aud_map_set(&state, start, (void *)1);
        slen = 0;
        if (scap == 0) { scap = 64; stk = aud_xmalloc(scap * sizeof(Frame)); }
        stk[slen++] = (Frame){start, 0};
        while (slen > 0) {
            Frame f = stk[--slen];
            AudStrVec *nbrs = aud_map_get(&adj, f.u);
            if (nbrs && f.idx < nbrs->len) {
                const char *v = nbrs->items[f.idx];
                if (slen == scap) { scap *= 2; stk = aud_xrealloc(stk, scap * sizeof(Frame)); }
                stk[slen++] = (Frame){f.u, f.idx + 1};
                uintptr_t st = (uintptr_t)aud_map_get(&state, v);
                if (st == 0) {
                    aud_map_set(&state, v, (void *)1);
                    if (slen == scap) { scap *= 2; stk = aud_xrealloc(stk, scap * sizeof(Frame)); }
                    stk[slen++] = (Frame){v, 0};
                } else if (st == 1) {
                    aud_sv_push_unique(&cycles, v);
                }
            } else {
                aud_map_set(&state, f.u, (void *)2);
            }
        }
    }
    free(stk);
    aud_map_free(&state, NULL);
    aud_sv_free(&nodes);
    aud_map_free(&adj, free_sv_void);
    aud_sv_free(&e_src); aud_sv_free(&e_dst);

    AudJson *ev = aud_jobj();
    aud_jobj_set(ev, "edge_count", aud_jint((int64_t)edge_cnt));
    aud_jobj_set(ev, "mode", aud_jstr("dfs_fastpath"));
    return finish_cycle_proof(&cycles, ev, "graph-dfs", edge_cnt,
                              "Found %zu file(s) on circular local include/import cycles (%zu edges)");
}

static AudProofRecord prove_core_isolation(const AudFactBase *fb) {
    AudStrVec core; aud_sv_init(&core);
    for (size_t i = 0; i < fb->nfiles; i++) {
        const AudFileFact *f = &fb->files[i];
        if ((strcmp(f->lang, "c") == 0 || strcmp(f->lang, "cpp") == 0) &&
            (strcmp(f->dir, "core") == 0 || aud_contains_icase(f->path, "ring0")) &&
            !aud_is_test_or_tool_path(f->path) && !aud_ends_with(f->path, "_io.h")) {
            aud_sv_push_unique(&core, f->path);
        }
    }
    if (core.len == 0) {
        aud_sv_free(&core);
        return mk_proof("DL-CORE-ISOLATION", "space", "NOT_APPLICABLE", "datalog",
                        "No core/ or *_ring0 C/C++ layer detected", NULL);
    }

    AudDatalog dl; aud_dl_init(&dl);
    for (size_t i = 0; i < core.len; i++) dl_add_pair(&dl, "core_reach", core.items[i], core.items[i]);
    AudMap local_adj; aud_map_init(&local_adj);
    for (size_t i = 0; i < fb->nincludes; i++) {
        const AudIncludeFact *inc = &fb->includes[i];
        dl_add_pair(&dl, inc->is_system ? "sys_inc" : "local_inc", inc->src_file, inc->target);
        if (!inc->is_system) map_push_sv(&local_adj, inc->src_file, inc->target);
    }
    size_t iters = dl_fixpoint_reach(&dl, "core_reach", &local_adj);
    aud_map_free(&local_adj, free_sv_void);

    AudStrVec leaks; aud_sv_init(&leaks);
    const AudStrVec *cr = aud_dl_get(&dl, "core_reach");
    const AudStrVec *sy = aud_dl_get(&dl, "sys_inc");
    if (cr && sy) {
        for (size_t i = 0; i < cr->len; i++) {
            const char *csep = strchr(cr->items[i], '\x1f');
            if (!csep) continue;
            const char *c1 = csep + 1;
            for (size_t k = 0; k < sy->len; k++) {
                const char *ssep = strchr(sy->items[k], '\x1f');
                if (!ssep) continue;
                size_t sl0 = (size_t)(ssep - sy->items[k]);
                if (strlen(c1) == sl0 && memcmp(c1, sy->items[k], sl0) == 0 && aud_is_hosted_libc_header(ssep + 1)) {
                    char *c0 = aud_xstrndup(cr->items[i], (size_t)(csep - cr->items[i]));
                    aud_sv_pushf(&leaks, "%s ->* %s -> <%s>", c0, c1, ssep + 1);
                    free(c0);
                }
            }
        }
    }
    aud_dl_free(&dl);

    AudJson *ev = aud_jobj();
    aud_jobj_set(ev, "core_files", aud_jint((int64_t)core.len));
    aud_jobj_set(ev, "fixpoint_iters", aud_jint((int64_t)iters));
    size_t ncore = core.len; aud_sv_free(&core);
    if (leaks.len > 0) {
        aud_sv_sort(&leaks);
        return finish_space_proof("DL-CORE-ISOLATION", "VIOLATION", "datalog",
                                  aud_fmt("Core/Ring-0 layer transitively reaches hosted libc (%zu path(s))", leaks.len),
                                  ev, &leaks, 10);
    }
    aud_sv_free(&leaks);
    return finish_space_proof("DL-CORE-ISOLATION", "PROVED", "datalog",
                              aud_fmt("Proved %zu core/Ring-0 file(s) have 0 transitive paths to hosted libc", ncore),
                              ev, NULL, 0);
}

static AudProofRecord prove_lean_soundness(const AudFactBase *fb) {
    AudPtrVec prod; aud_pv_init(&prod);
    for (size_t i = 0; i < fb->nlean_items; i++) {
        if (!aud_is_test_or_tool_path(fb->lean_items[i].file)) aud_pv_push(&prod, (void *)&fb->lean_items[i]);
    }
    if (prod.len == 0) {
        aud_pv_free(&prod, NULL);
        return mk_proof("DL-LEAN-AXIOM-SOUNDNESS", "space", "NOT_APPLICABLE", "static-lean", "No Lean modules present", NULL);
    }
    AudStrVec viols; aud_sv_init(&viols);
    size_t total_thms = 0, total_escapes = 0;
    for (size_t i = 0; i < prod.len; i++) {
        const AudLeanItemFact *it = (const AudLeanItemFact *)prod.items[i];
        total_thms += it->theorems + it->lemmas;
        total_escapes += it->kernel_escapes.len;
        for (size_t k = 0; k < it->nsorry; k++) aud_sv_pushf(&viols, "%s:%zu: sorry", it->file, it->sorry_lines[k]);
        for (size_t k = 0; k < it->nnative; k++) aud_sv_pushf(&viols, "%s:%zu: native_decide", it->file, it->native_decide_lines[k]);
        for (size_t k = 0; k < it->nunsafe; k++) aud_sv_pushf(&viols, "%s:%zu: forbidden axiom/compiler trust", it->file, it->unsafe_axiom_lines[k]);
        for (size_t k = 0; k < it->kernel_escapes.len; k++) aud_sv_pushf(&viols, "%s:%s", it->file, it->kernel_escapes.items[k]);
        if (it->axioms > 0) {
            char *axj = aud_sv_join(&it->axiom_names, ", ");
            aud_sv_pushf(&viols, "%s: declares raw axiom(s) [%s]", it->file, axj);
            free(axj);
        }
    }
    AudJson *ev = aud_jpack("iii", "lean_files", (int64_t)prod.len,
                            "theorems_and_lemmas", (int64_t)total_thms,
                            "kernel_escapes", (int64_t)total_escapes);
    size_t nprod = prod.len;
    aud_pv_free(&prod, NULL);

    if (viols.len > 0) {
        return finish_space_proof("DL-LEAN-AXIOM-SOUNDNESS", "VIOLATION", "static-lean",
                                  aud_fmt("Detected %zu Lean soundness violation(s) across %zu file(s)", viols.len, nprod),
                                  ev, &viols, 12);
    }
    return finish_space_proof("DL-LEAN-AXIOM-SOUNDNESS", "PROVED", "static-lean",
                              aud_fmt("Proved 0 sorry, 0 admit, 0 native_decide, 0 custom/unsafe axioms, 0 kernel escapes across %zu Lean file(s) (%zu theorems/lemmas)", nprod, total_thms),
                              ev, &viols, 0);
}

static AudProofRecord prove_ring0_binaries(const AudFactBase *fb) {
    if (fb->ring0_object_paths.len == 0) {
        return mk_proof("DL-RING0-BINARY-SOUNDNESS", "space", "NOT_APPLICABLE", "auditor-asm",
                        "No compiled *_ring0.o static artifacts found", NULL);
    }
    AudAsmOpts opts = {0};
    opts.pure_gpr = true;
    opts.zero_undef = true;
    AudJson *res = aud_asm_run(&fb->ring0_object_paths, &opts);
    if (!res) {
        AudStrVec viols; aud_sv_init(&viols);
        aud_sv_push(&viols, "aud_asm_run returned NULL");
        return finish_space_proof("DL-RING0-BINARY-SOUNDNESS", "VIOLATION", "auditor-asm",
                                  aud_xstrdup("Ring-0 object audit failed to run"), NULL, &viols, 1);
    }
    bool ok = aud_jobj_bool(res, "ok", false);
    AudStrVec viols; aud_sv_init(&viols);
    AudJson *vj = aud_jobj_get(res, "violations");
    if (vj && vj->kind == AUD_JSON_ARR) {
        for (size_t i = 0; i < vj->u.arr.len; i++) {
            AudJson *it = vj->u.arr.items[i];
            if (it && it->kind == AUD_JSON_STR && it->u.sval) aud_sv_push(&viols, it->u.sval);
        }
    }
    size_t nf = fb->ring0_object_paths.len;
    AudJson *paths = aud_jarr_from_sv(&fb->ring0_object_paths);
    aud_jfree(res);
    if (!ok || viols.len > 0) {
        if (viols.len == 0) aud_sv_push(&viols, "aud_asm_run reported non-ok status");
        return finish_space_proof("DL-RING0-BINARY-SOUNDNESS", "VIOLATION", "auditor-asm",
                                  aud_fmt("Ring-0 object audit failed on %zu check(s)", viols.len),
                                  aud_jpack("i", "ring0_objects", (int64_t)nf), &viols, 12);
    }
    return finish_space_proof("DL-RING0-BINARY-SOUNDNESS", "PROVED", "auditor-asm",
                              aud_fmt("Proved 0 undef symbols, 0 FPU/SIMD/div/indirect_br ops across %zu Ring-0 object(s)", nf),
                              aud_jpack("o", "ring0_objects", paths), &viols, 0);
}

AudProverResult *aud_run_static_proofs(const AudFactBase *fb) {
    AudProofRecord space[6] = {
        prove_include_acyclic(fb),
        prove_core_isolation(fb),
        prove_lean_soundness(fb),
        prove_ring0_binaries(fb),
        aud_prove_wasm_freestanding(fb),
        aud_prove_gpu_warpdrf(fb),
    };
    AudProverResult *res = aud_xcalloc(1, sizeof(AudProverResult));
    res->nproofs = 6;
    res->proofs = aud_xcalloc(res->nproofs, sizeof(AudProofRecord));
    for (size_t i = 0; i < res->nproofs; i++) {
        res->proofs[i] = space[i];
        if (strcmp(space[i].status, "PROVED") == 0) res->space_proved++;
        else if (strcmp(space[i].status, "VIOLATION") == 0) res->space_violated++;
        else res->space_na++;
    }
    res->proved = res->space_proved;
    res->violated = res->space_violated;
    res->not_applicable = res->space_na;
    return res;
}

void aud_prover_result_free(AudProverResult *pr) {
    if (!pr) return;
    for (size_t i = 0; i < pr->nproofs; i++) {
        free(pr->proofs[i].proof_id);
        free(pr->proofs[i].axis);
        free(pr->proofs[i].status);
        free(pr->proofs[i].engine);
        free(pr->proofs[i].statement);
        aud_jfree(pr->proofs[i].evidence);
        aud_sv_free(&pr->proofs[i].violations);
    }
    free(pr->proofs);
    free(pr);
}

AudJson *aud_proof_to_json(const AudProofRecord *p) {
    return aud_jpack("sssssov", "proof_id", p->proof_id, "axis", p->axis, "status", p->status,
                     "engine", p->engine, "statement", p->statement,
                     "evidence", aud_jclone(p->evidence), "violations", &p->violations);
}

AudJson *aud_prover_to_json(const AudProverResult *pr) {
    AudJson *proofs = aud_jarr();
    for (size_t i = 0; i < pr->nproofs; i++) aud_jarr_push(proofs, aud_proof_to_json(&pr->proofs[i]));
    AudJson *sp = aud_jpack("iii", "proved", (int64_t)pr->space_proved,
                            "violated", (int64_t)pr->space_violated, "not_applicable", (int64_t)pr->space_na);
    AudJson *sum = aud_jpack("iiibo", "proved", (int64_t)pr->proved, "violated", (int64_t)pr->violated,
                             "not_applicable", (int64_t)pr->not_applicable,
                             "all_applicable_proved", (int)(pr->violated == 0),
                             "by_axis", aud_jpack("o", "space", sp));
    return aud_jpack("oo", "proofs", proofs, "summary", sum);
}
