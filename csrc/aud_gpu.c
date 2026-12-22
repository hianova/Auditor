#include "auditor.h"

#include <ctype.h>
#include <stdarg.h>

#define M1_BANKS 32u
#define M1_MAX_SHMEM 32768u
#define CUDA_MAX_SHMEM 49152u
#define MAX_SHMEM_VARS 32u

static bool is_id_s(char c) { return isalpha((unsigned char)c) || c == '_'; }
static bool is_id_c(char c) { return isalnum((unsigned char)c) || c == '_'; }

static bool contains_word(const char *hay, const char *word) {
    size_t hl = strlen(hay), wl = strlen(word);
    if (!wl || hl < wl) return false;
    for (size_t i = 0; i <= hl - wl; i++) {
        if (memcmp(hay + i, word, wl) == 0) {
            bool l_ok = (i == 0 || !is_id_c(hay[i - 1]));
            bool r_ok = (i + wl == hl || !is_id_c(hay[i + wl]));
            if (l_ok && r_ok) return true;
        }
    }
    return false;
}

static size_t find_matching_delim(const char *s, size_t len, size_t open_idx, char open_ch, char close_ch) {
    int depth = 0;
    for (size_t i = open_idx; i < len; i++) {
        if (s[i] == open_ch) depth++;
        else if (s[i] == close_ch) { depth--; if (depth == 0) return i; }
    }
    return open_idx;
}

static char *strip_comments_preserve_lines(const char *src) {
    size_t n = strlen(src);
    AudStr sb; aud_sb_init(&sb);
    bool in_line = false, in_blk = false, in_str = false;
    for (size_t i = 0; i < n; i++) {
        char c = src[i], c1 = (i + 1 < n) ? src[i + 1] : 0;
        if (in_line) { if (c == '\n') { in_line = false; aud_sb_putc(&sb, '\n'); } continue; }
        if (in_blk) {
            if (c == '*' && c1 == '/') { in_blk = false; aud_sb_putc(&sb, ' '); i++; continue; }
            if (c == '\n') aud_sb_putc(&sb, '\n');
            continue;
        }
        if (in_str) {
            aud_sb_putc(&sb, c);
            if (c == '\\' && i + 1 < n) { aud_sb_putc(&sb, c1); i++; continue; }
            if (c == '"') in_str = false;
            continue;
        }
        if (c == '/' && c1 == '/') { in_line = true; i++; continue; }
        if (c == '/' && c1 == '*') { in_blk = true; i++; continue; }
        if (c == '"') in_str = true;
        aud_sb_putc(&sb, c);
    }
    return aud_sb_take(&sb);
}

static size_t type_size_bytes(const char *t) {
    if (!strcmp(t, "half") || !strcmp(t, "short") || !strcmp(t, "ushort") || !strcmp(t, "f16")) return 2;
    if (!strcmp(t, "char") || !strcmp(t, "uchar")) return 1;
    if (!strcmp(t, "float2") || !strcmp(t, "uint2") || !strcmp(t, "int2") || !strcmp(t, "half3") ||
        !strcmp(t, "half4") || !strcmp(t, "short4") || !strcmp(t, "ushort4") ||
        !strcmp(t, "vec2")) return 8;
    if (!strcmp(t, "float3") || !strcmp(t, "float4") || !strcmp(t, "uint4") || !strcmp(t, "int4") ||
        !strcmp(t, "vec3") || !strcmp(t, "vec4")) return 16;
    return 4;
}

static size_t m1_2d_bank_conflict(size_t stride_c, size_t elem_bytes) {
    size_t hits[M1_BANKS] = {0}, worst = 1;
    size_t wpe = (elem_bytes / 4) ? (elem_bytes / 4) : 1;
    for (size_t lane = 0; lane < 32; lane++) {
        size_t elem = (lane / 8 + 1) * stride_c + (lane % 8 + 1);
        size_t word = (elem_bytes >= 4) ? elem * wpe : (elem * elem_bytes) / 4;
        size_t bank = word & (M1_BANKS - 1);
        if (++hits[bank] > worst) worst = hits[bank];
    }
    return worst;
}

static size_t stride_1d_bank_conflict(size_t stride, size_t elem_bytes) {
    size_t hits[M1_BANKS] = {0}, worst = 1;
    for (size_t lane = 0; lane < 32; lane++) {
        size_t bank = ((lane * stride * elem_bytes) >> 2) & (M1_BANKS - 1);
        if (++hits[bank] > worst) worst = hits[bank];
    }
    return worst;
}

static const char *const GPU_KWS[] = {
    "if","else","for","while","return","true","false","bool","uint","int","float","half",
    "short","ushort","char","uchar","uint2","float2","float3","half2","half3","half4",
    "const","device","constant","threadgroup","kernel","void","var","let","fn","u32","i32","f32",NULL
};
static const char *const GPU_UC[] = {
    "simd_all","simd_any","simd_broadcast_first","simd_broadcast","simd_sum","simd_min",
    "simd_max","simd_is_first","subgroupAll","subgroupAny","subgroupBroadcastFirst",
    "subgroupBroadcast","subgroupAdd","subgroupMin","subgroupMax","__all_sync","__any_sync",NULL
};
static const char *const GPU_SC[] = {
    "simd_shuffle_xor","simd_shuffle","simd_prefix_exclusive_sum","simd_prefix_inclusive_sum",
    "subgroupShuffleXor","subgroupShuffle","subgroupShuffleUp","subgroupShuffleDown",
    "subgroupExclusiveAdd","subgroupInclusiveAdd","__shfl_xor_sync","__shfl_sync",NULL
};
static const char *const GPU_BARS[] = {
    "threadgroup_barrier","simdgroup_barrier","workgroupBarrier","storageBarrier",
    "textureBarrier","workgroupUniformLoad","__syncthreads",NULL
};
static const char *const GPU_ATOMS[] = {
    "atomic_fetch_add_explicit","atomic_fetch_min_explicit","atomic_fetch_max_explicit",
    "atomic_store_explicit","atomicAdd","atomicMin","atomicMax",NULL
};

static bool in_tlist(const char *t, const char *const *lst) {
    for (size_t i = 0; lst[i]; i++) if (strcmp(t, lst[i]) == 0) return true;
    return false;
}
static bool has_any_word(const char *hay, const char *const *lst) {
    for (size_t i = 0; lst[i]; i++) if (contains_word(hay, lst[i])) return true;
    return false;
}
static bool is_kw(const char *t) { return in_tlist(t, GPU_KWS); }
static bool is_uni_coll(const char *t) { return in_tlist(t, GPU_UC); }
static bool is_simd_coll(const char *t) { return in_tlist(t, GPU_UC) || in_tlist(t, GPU_SC); }
static bool is_barrier(const char *t) { return in_tlist(t, GPU_BARS); }
static bool is_atomic(const char *t) { return in_tlist(t, GPU_ATOMS); }

static void cond_is_div(const char *cond, const AudStrVec *uni, const AudStrVec *div, bool *out_div, bool *out_sg) {
    *out_div = false; *out_sg = false;
    size_t len = strlen(cond), depth = 0, i = 0;
    size_t ustack[64], ulen = 0;
    while (i < len) {
        if (isdigit((unsigned char)cond[i]) && (i == 0 || !is_id_c(cond[i - 1]))) {
            while (i + 1 < len && (is_id_c(cond[i + 1]) || cond[i + 1] == '.')) i++;
            i++; continue;
        }
        if (is_id_s(cond[i])) {
            size_t s = i;
            while (i < len && is_id_c(cond[i])) i++;
            char *tok = aud_xstrndup(cond + s, i - s);
            size_t k = i; while (k < len && isspace((unsigned char)cond[k])) k++;
            bool is_call = (k < len && cond[k] == '(');
            if (is_call && is_uni_coll(tok)) {
                if (!strcmp(tok, "simd_is_first") || !strcmp(tok, "subgroupElect")) *out_sg = true;
                if (ulen < 64) ustack[ulen++] = depth + 1;
                depth++; i = k + 1; free(tok); continue;
            }
            if (ulen == 0 && !is_kw(tok)) {
                bool is_mem = (s > 0 && cond[s - 1] == '.') || (s > 1 && cond[s - 2] == '-' && cond[s - 1] == '>');
                if (!is_mem && !aud_sv_contains(uni, tok) && (aud_sv_contains(div, tok) || !is_call)) {
                    *out_div = true;
                }
            }
            free(tok); continue;
        }
        if (cond[i] == '(') depth++;
        else if (cond[i] == ')') {
            if (ulen > 0 && ustack[ulen - 1] == depth) ulen--;
            if (depth > 0) depth--;
        }
        i++;
    }
}

static size_t extract_const_stride(const char *idx_expr) {
    const char *pos = strchr(idx_expr, '*');
    if (!pos) return 1;
    const char *r = pos + 1;
    while (*r && isspace((unsigned char)*r)) r++;
    if (isdigit((unsigned char)*r)) {
        size_t v = strtoul(r, NULL, 10);
        return v > 0 ? v : 1;
    }
    const char *l = pos;
    while (l > idx_expr && isspace((unsigned char)l[-1])) l--;
    if (l > idx_expr && l[-1] == 'u') l--;
    const char *ls = l;
    while (ls > idx_expr && isdigit((unsigned char)ls[-1])) ls--;
    if (ls < l) {
        size_t v = strtoul(ls, NULL, 10);
        return v > 0 ? v : 1;
    }
    return 1;
}

static void parse_wg_dims(const char *clean, size_t clen, size_t po, bool *out_1d, bool *out_2d) {
    *out_1d = false; *out_2d = false;
    size_t start = (po > 256) ? po - 256 : 0;
    for (size_t i = po; i > start; i--) {
        if (clean[i - 1] == '}' || clean[i - 1] == ';') { start = i; break; }
    }
    char *pfx = aud_xstrndup(clean + start, po - start);
    char *attr = strstr(pfx, "@workgroup_size");
    while (attr) {
        char *nxt = strstr(attr + 1, "@workgroup_size");
        if (!nxt) break;
        attr = nxt;
    }
    if (attr) {
        size_t op = (size_t)(attr - pfx) + start + strlen("@workgroup_size");
        while (op < po && isspace((unsigned char)clean[op])) op++;
        if (op < po && clean[op] == '(') {
            size_t cp = find_matching_delim(clean, clen, op, '(', ')');
            if (cp > op && cp < po) {
                char *args = aud_xstrndup(clean + op + 1, cp - op - 1), *save = NULL;
                size_t dims[3] = {1, 1, 1}, nd = 0;
                bool ok = true;
                for (char *seg = strtok_r(args, ",", &save); seg; seg = strtok_r(NULL, ",", &save)) {
                    char *t = aud_trim_dup(seg);
                    size_t tl = strlen(t), v = 0;
                    if (tl == 0 || nd >= 3) { ok = false; free(t); break; }
                    if (t[tl - 1] == 'u' || t[tl - 1] == 'U' || t[tl - 1] == 'i') tl--;
                    if (tl == 0) { ok = false; free(t); break; }
                    for (size_t j = 0; j < tl; j++) {
                        if (!isdigit((unsigned char)t[j])) { ok = false; break; }
                        v = v * 10 + (size_t)(t[j] - '0');
                    }
                    free(t);
                    if (!ok || v == 0) { ok = false; break; }
                    dims[nd++] = v;
                }
                free(args);
                if (ok && nd >= 1) {
                    *out_1d = (dims[1] == 1 && dims[2] == 1);
                    *out_2d = (dims[2] == 1);
                }
            }
        }
    }
    free(pfx);
}

static void sv_remove(AudStrVec *v, const char *s) {
    for (size_t i = 0; i < v->len; i++) {
        if (strcmp(v->items[i], s) == 0) {
            free(v->items[i]);
            if (i + 1 < v->len) memmove(&v->items[i], &v->items[i + 1], (v->len - i - 1) * sizeof(char *));
            v->len--;
            return;
        }
    }
}

static char *strip_outer_parens_dup(const char *s) {
    char *cur = aud_trim_dup(s);
    for (;;) {
        size_t len = strlen(cur);
        if (len < 2 || cur[0] != '(' || cur[len - 1] != ')') break;
        if (find_matching_delim(cur, len, 0, '(', ')') != len - 1) break;
        char *inner = aud_xstrndup(cur + 1, len - 2);
        free(cur);
        cur = aud_trim_dup(inner);
        free(inner);
    }
    return cur;
}

static bool is_zero_lit(const char *s) {
    if (s[0] == '0' && s[1] == '\0') return true;
    if (s[0] == '0' && (s[1] == 'u' || s[1] == 'U') && s[2] == '\0') return true;
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X') && s[2] == '0') {
        if (s[3] == '\0' || ((s[3] == 'u' || s[3] == 'U') && s[4] == '\0')) return true;
    }
    return false;
}

static bool is_scalar_lane_expr(const char *expr, const AudStrVec *scalar_lid,
                                const AudStrVec *vec_lid2, const AudStrVec *vec_lid3,
                                bool wg_is_1d) {
    char *e = strip_outer_parens_dup(expr);
    bool ok = false;
    if (aud_sv_contains(scalar_lid, e)) {
        ok = true;
    } else if (wg_is_1d) {
        size_t el = strlen(e);
        if (el > 2 && e[el - 2] == '.' && e[el - 1] == 'x') {
            char *base = aud_xstrndup(e, el - 2);
            char *bt = aud_trim_dup(base);
            ok = aud_sv_contains(vec_lid2, bt) || aud_sv_contains(vec_lid3, bt);
            free(bt); free(base);
        }
    }
    free(e);
    return ok;
}

static bool cond_is_wg_leader(const char *cond, const AudStrVec *scalar_lid,
                              const AudStrVec *vec_lid2, const AudStrVec *vec_lid3,
                              bool wg_is_1d, bool wg_is_2d) {
    char *root = strip_outer_parens_dup(cond);
    size_t len = strlen(root), depth = 0, seg_s = 0;
    for (size_t i = 0; i < len; i++) {
        if (root[i] == '(') depth++;
        else if (root[i] == ')' && depth > 0) depth--;
        else if (depth == 0 && root[i] == '|' && i + 1 < len && root[i + 1] == '|') {
            free(root);
            return false;
        }
    }
    struct { char name[64]; unsigned mask; bool is_2d; } vseen[8];
    size_t nv = 0;
    bool hit = false;
    depth = 0;
    for (size_t i = 0; i <= len && !hit; i++) {
        bool is_sep = (i == len) || (depth == 0 && root[i] == '&' && i + 1 < len && root[i + 1] == '&');
        if (i < len) {
            if (root[i] == '(') depth++;
            else if (root[i] == ')' && depth > 0) depth--;
        }
        if (!is_sep) continue;
        char *raw = aud_xstrndup(root + seg_s, i - seg_s);
        char *atom = strip_outer_parens_dup(raw);
        free(raw);
        size_t al = strlen(atom), eq_pos = al, eq_cnt = 0, ad = 0;
        bool bad_op = false;
        for (size_t j = 0; j < al; j++) {
            if (atom[j] == '(') ad++;
            else if (atom[j] == ')' && ad > 0) ad--;
            else if (ad == 0) {
                if (atom[j] == '=' && j + 1 < al && atom[j + 1] == '=') {
                    eq_pos = j; eq_cnt++; j++;
                } else if (atom[j] == '!' || atom[j] == '<' || atom[j] == '>' || atom[j] == '|') {
                    bad_op = true;
                }
            }
        }
        if (!bad_op && eq_cnt == 1) {
            char *l0 = aud_xstrndup(atom, eq_pos), *r0 = aud_xstrdup(atom + eq_pos + 2);
            char *lhs = strip_outer_parens_dup(l0), *rhs = strip_outer_parens_dup(r0);
            free(l0); free(r0);
            const char *var = is_zero_lit(rhs) ? lhs : (is_zero_lit(lhs) ? rhs : NULL);
            if (var) {
                if (is_scalar_lane_expr(var, scalar_lid, vec_lid2, vec_lid3, wg_is_1d)) {
                    hit = true;
                } else {
                    size_t vl = strlen(var);
                    if (vl > 2 && var[vl - 2] == '.' && (var[vl - 1] == 'x' || var[vl - 1] == 'y' || var[vl - 1] == 'z')) {
                        unsigned bit = (var[vl - 1] == 'x') ? 1u : (var[vl - 1] == 'y') ? 2u : 4u;
                        char *b0 = aud_xstrndup(var, vl - 2), *bt = aud_trim_dup(b0);
                        free(b0);
                        bool is2 = aud_sv_contains(vec_lid2, bt);
                        bool is3 = aud_sv_contains(vec_lid3, bt);
                        if (is2 || is3) {
                            size_t slot = nv;
                            for (size_t k = 0; k < nv; k++) if (!strcmp(vseen[k].name, bt)) { slot = k; break; }
                            if (slot == nv && nv < 8) {
                                snprintf(vseen[nv].name, sizeof(vseen[nv].name), "%s", bt);
                                vseen[nv].mask = 0u;
                                vseen[nv].is_2d = is2;
                                nv++;
                            }
                            if (slot < nv) {
                                vseen[slot].mask |= bit;
                                if ((vseen[slot].is_2d || wg_is_2d) && (vseen[slot].mask & 3u) == 3u) hit = true;
                                if (!vseen[slot].is_2d && (vseen[slot].mask & 7u) == 7u) hit = true;
                            }
                        }
                        free(bt);
                    }
                }
            }
            free(lhs); free(rhs);
        }
        free(atom);
        if (i < len) { i++; seg_s = i + 1; }
    }
    free(root);
    return hit;
}

typedef struct {
    char name[64];
    size_t elem_bytes;
    bool is_2d, dirty, pending_dirty;
} ShVar;

typedef struct {
    bool is_div, is_simd_div, is_loop, simd_guard, wg_leader;
    bool saw_write, saw_bar_after_w, saw_xread_after_b, saw_trail_b;
    bool saw_tree_shift, cond_gt_zero, saw_if_guard;
    size_t loop_line;
} GScope;

typedef struct {
    char *sev, *code, *detail;
    size_t line;
} GFind;

typedef struct {
    char *name, *lang;
    size_t start_line, end_line, shmem_bytes, max_bank, rec_stride;
    bool has_rec_stride, safety_passed;
    size_t div_bars, div_simd, raw_races, loop_races, bar_cnt, unguarded_atom;
    GFind *finds;
    size_t nfinds;
} GKern;

static void push_gfind(GKern *kr, size_t *vetos, size_t *warns, size_t *infos,
                       const char *sev, const char *code, size_t line, const char *detail) {
    if (!strcmp(sev, "VETO")) { (*vetos)++; kr->safety_passed = false; }
    else if (!strcmp(sev, "WARN")) (*warns)++;
    else (*infos)++;
    kr->finds = aud_xrealloc(kr->finds, (kr->nfinds + 1) * sizeof(GFind));
    kr->finds[kr->nfinds++] = (GFind){ aud_xstrdup(sev), aud_xstrdup(code), aud_xstrdup(detail), line };
}

static void push_gfindf(GKern *kr, size_t *vetos, size_t *warns, size_t *infos,
                        const char *sev, const char *code, size_t line, const char *fmt, ...) {
    va_list ap; va_start(ap, fmt);
    char buf[512]; vsnprintf(buf, sizeof(buf), fmt, ap);
    va_end(ap);
    push_gfind(kr, vetos, warns, infos, sev, code, line, buf);
}

static size_t skip_ws(const char *s, size_t i, size_t lim) {
    while (i < lim && isspace((unsigned char)s[i])) i++;
    return i;
}

static char *scan_ident(const char *s, size_t *pi, size_t lim) {
    size_t st = *pi;
    while (*pi < lim && is_id_c(s[*pi])) (*pi)++;
    return aud_xstrndup(s + st, *pi - st);
}

static void report_gpu_atom(GKern *kr, size_t *vetos, size_t *warns, size_t *infos,
                            bool *atom_flag, size_t line, const char *msg) {
    kr->unguarded_atom++;
    if (!*atom_flag) { *atom_flag = true; push_gfind(kr, vetos, warns, infos, "WARN", "GPU-ATOMIC-CONTENTION", line, msg); }
}

static void collect_wgsl_workgroup_vars(const char *clean, size_t clen, ShVar *shvars, size_t *nsh,
                                        size_t *shmem_bytes) {
    for (size_t i = 0; i < clen && *nsh < MAX_SHMEM_VARS;) {
        if (!is_id_s(clean[i])) { i++; continue; }
        char *tok = scan_ident(clean, &i, clen);
        if (!strcmp(tok, "var")) {
            size_t k = skip_ws(clean, i, clen);
            if (k < clen && clean[k] == '<') {
                size_t close_lt = find_matching_delim(clean, clen, k, '<', '>');
                if (close_lt > k) {
                    char *space = aud_xstrndup(clean + k + 1, close_lt - k - 1);
                    char *st = aud_trim_dup(space);
                    free(space);
                    bool is_wg = (!strcmp(st, "workgroup"));
                    free(st);
                    if (is_wg) {
                        size_t p = skip_ws(clean, close_lt + 1, clen);
                        char *vn = scan_ident(clean, &p, clen);
                        p = skip_ws(clean, p, clen);
                        if (*vn && p < clen && clean[p] == ':') {
                            p = skip_ws(clean, p + 1, clen);
                            char *tn = scan_ident(clean, &p, clen);
                            p = skip_ws(clean, p, clen);
                            if (!strcmp(tn, "array") && p < clen && clean[p] == '<') {
                                size_t ac = find_matching_delim(clean, clen, p, '<', '>');
                                if (ac > p) {
                                    size_t tstart = skip_ws(clean, p + 1, ac);
                                    char *et = scan_ident(clean, &tstart, ac);
                                    size_t eb = type_size_bytes(et);
                                    const char *comma = NULL;
                                    int angle = 0;
                                    for (size_t q = p + 1; q < ac; q++) {
                                        if (clean[q] == '<') angle++;
                                        else if (clean[q] == '>' && angle > 0) angle--;
                                        else if (clean[q] == ',' && angle == 0) { comma = clean + q; break; }
                                    }
                                    size_t cnt = 1;
                                    if (comma) {
                                        const char *np = comma + 1;
                                        while (np < clean + ac && isspace((unsigned char)*np)) np++;
                                        size_t v = strtoul(np, NULL, 10);
                                        if (v > 0) cnt = v;
                                    }
                                    *shmem_bytes += cnt * eb;
                                    shvars[*nsh] = (ShVar){ .elem_bytes = eb, .is_2d = false };
                                    snprintf(shvars[*nsh].name, sizeof(shvars[*nsh].name), "%s", vn);
                                    (*nsh)++;
                                    free(et);
                                }
                            }
                            free(tn);
                        }
                        free(vn);
                    }
                }
            }
        }
        free(tok);
    }
}

static GKern audit_kernel(const char *clean, size_t clen, const char *lang, const char *kname,
                          size_t po, size_t pc, size_t bo, size_t bc,
                          const ShVar *mod_shvars, size_t nmod_sh, size_t mod_shmem_bytes,
                          const AudStrVec *atomic_helpers, size_t *vetos, size_t *warns, size_t *infos) {
    GKern kr = { .name = aud_xstrdup(kname), .lang = aud_xstrdup(lang),
                 .start_line = aud_line_at_offset(clean, bo), .end_line = aud_line_at_offset(clean, bc),
                 .safety_passed = true, .max_bank = 1 };
    AudStrVec uni, simd_uni, div, scalar_lid, vec_lid2, vec_lid3;
    aud_sv_init(&uni); aud_sv_init(&simd_uni); aud_sv_init(&div);
    aud_sv_init(&scalar_lid); aud_sv_init(&vec_lid2); aud_sv_init(&vec_lid3);
    bool tid_is_2d = false, wg_is_1d = false, wg_is_2d = false;
    char tid_name[64] = {0};
    if (!strcmp(lang, "wgsl")) parse_wg_dims(clean, clen, po, &wg_is_1d, &wg_is_2d);

    /* 1. Parameters */
    static const char *const UNI_A[] = {"threadgroup_position_in_grid","constant","workgroup_id","blockIdx",NULL};
    static const char *const DIV_A[] = {"thread_position_in_grid","thread_position_in_threadgroup",
                                        "thread_index_in_threadgroup","thread_index_in_simdgroup",
                                        "local_invocation_id","local_invocation_index",
                                        "global_invocation_id","subgroup_invocation_id","threadIdx",NULL};
    char *pstr = aud_xstrndup(clean + po + 1, pc > po ? pc - po - 1 : 0), *psave = NULL;
    for (char *seg = strtok_r(pstr, ",", &psave); seg; seg = strtok_r(NULL, ",", &psave)) {
        char *st = aud_trim_dup(seg);
        if (!*st) { free(st); continue; }
        char pname[64] = {0};
        if (!strcmp(lang, "wgsl")) {
            char *col = strchr(st, ':');
            char *pre = col ? aud_xstrndup(st, (size_t)(col - st)) : aud_xstrdup(st);
            char *pt = aud_trim_dup(pre);
            const char *last = pt;
            for (const char *p = pt; *p; p++) if (isspace((unsigned char)*p)) last = p + 1;
            snprintf(pname, sizeof(pname), "%s", last);
            free(pt); free(pre);
        } else {
            char *br = strstr(st, "[[");
            char *pre = br ? aud_xstrndup(st, (size_t)(br - st)) : aud_xstrdup(st);
            size_t pl = strlen(pre);
            while (pl > 0 && !is_id_c(pre[pl - 1])) pl--;
            size_t ps = pl; while (ps > 0 && is_id_c(pre[ps - 1])) ps--;
            if (pl > ps && pl - ps < sizeof(pname)) { memcpy(pname, pre + ps, pl - ps); pname[pl - ps] = '\0'; }
            free(pre);
        }
        if (*pname) {
            if (has_any_word(st, UNI_A)) { aud_sv_push_unique(&uni, pname); aud_sv_push_unique(&simd_uni, pname); }
            else if (contains_word(st, "simdgroup_index_in_threadgroup")) { aud_sv_push_unique(&simd_uni, pname); aud_sv_push_unique(&div, pname); }
            else if (has_any_word(st, DIV_A)) {
                if (contains_word(st, "thread_position_in_threadgroup")) {
                    if (contains_word(st, "uint2")) {
                        tid_is_2d = true;
                        aud_sv_push_unique(&vec_lid2, pname);
                    } else if (contains_word(st, "uint3")) {
                        aud_sv_push_unique(&vec_lid3, pname);
                    } else {
                        aud_sv_push_unique(&scalar_lid, pname);
                    }
                    snprintf(tid_name, sizeof(tid_name), "%s", pname);
                } else if (contains_word(st, "thread_index_in_threadgroup") || contains_word(st, "local_invocation_index") ||
                           contains_word(st, "thread_index_in_simdgroup") || contains_word(st, "subgroup_invocation_id")) {
                    aud_sv_push_unique(&scalar_lid, pname);
                    snprintf(tid_name, sizeof(tid_name), "%s", pname);
                } else if (contains_word(st, "local_invocation_id")) {
                    if (contains_word(st, "vec2")) aud_sv_push_unique(&vec_lid2, pname);
                    else aud_sv_push_unique(&vec_lid3, pname);
                    snprintf(tid_name, sizeof(tid_name), "%s", pname);
                } else if (contains_word(st, "threadIdx")) {
                    aud_sv_push_unique(&vec_lid3, pname);
                    snprintf(tid_name, sizeof(tid_name), "%s", pname);
                }
                aud_sv_push_unique(&div, pname);
            } else { aud_sv_push_unique(&uni, pname); aud_sv_push_unique(&simd_uni, pname); }
        }
        free(st);
    }
    free(pstr);

    /* 2. Shared declarations */
    ShVar shvars[MAX_SHMEM_VARS]; size_t nsh = 0;
    if (mod_shvars && nmod_sh > 0) {
        size_t copy_n = nmod_sh < MAX_SHMEM_VARS ? nmod_sh : MAX_SHMEM_VARS;
        memcpy(shvars, mod_shvars, copy_n * sizeof(ShVar));
        nsh = copy_n;
        kr.shmem_bytes += mod_shmem_bytes;
    }
    for (size_t idx = bo + 1; idx < bc;) {
        if (!is_id_s(clean[idx])) { idx++; continue; }
        size_t s = idx; char *tok = scan_ident(clean, &idx, bc);
        size_t dline = aud_line_at_offset(clean, s);
        if ((!strcmp(tok, "threadgroup") && clean[idx] != '_') || !strcmp(tok, "__shared__")) {
            size_t k = skip_ws(clean, idx, bc);
            char *tn = scan_ident(clean, &k, bc);
            size_t eb = type_size_bytes(tn);
            while (k < bc && clean[k] != ';') {
                while (k < bc && (isspace((unsigned char)clean[k]) || clean[k] == ',')) k++;
                if (k >= bc || clean[k] == ';') break;
                char *vn = scan_ident(clean, &k, bc);
                k = skip_ws(clean, k, bc);
                if (k < bc && clean[k] == '[' && nsh < MAX_SHMEM_VARS) {
                    size_t c1 = find_matching_delim(clean, clen, k, '[', ']');
                    size_t d0 = strtoul(clean + k + 1, NULL, 10); if (!d0) d0 = 1;
                    k = skip_ws(clean, c1 + 1, bc);
                    size_t d1 = 1; bool is2d = false;
                    if (k < bc && clean[k] == '[') {
                        is2d = true;
                        size_t c2 = find_matching_delim(clean, clen, k, '[', ']');
                        d1 = strtoul(clean + k + 1, NULL, 10); if (!d1) d1 = 1;
                        k = c2 + 1;
                    }
                    size_t bytes = d0 * d1 * eb;
                    kr.shmem_bytes += bytes;
                    if (is2d && tid_is_2d) {
                        size_t bcon = m1_2d_bank_conflict(d1, eb);
                        if (bcon > kr.max_bank) kr.max_bank = bcon;
                        if (bcon > 1) {
                            size_t opt_c = 0;
                            for (size_t c = d1 + 1; c <= 64; c++) if (m1_2d_bank_conflict(c, eb) == 1) { opt_c = c; break; }
                            if (opt_c) { kr.has_rec_stride = true; kr.rec_stride = opt_c; }
                            if (opt_c)
                                push_gfindf(&kr, vetos, warns, infos, "WARN", "GPU-BANK-CONFLICT", dline,
                                            "threadgroup %s %s[%zu][%zu] (%zu B) hits %zux 32-bank conflict on M1 4x8 SIMD32 tile; pad stride to %s[%zu][%zu] (%zu B) for 1x",
                                            tn, vn, d0, d1, bytes, bcon, vn, d0, opt_c, d0 * opt_c * eb);
                            else
                                push_gfindf(&kr, vetos, warns, infos, "WARN", "GPU-BANK-CONFLICT", dline,
                                            "threadgroup %s %s[%zu][%zu] (%zu B) hits %zux 32-bank conflict on M1 4x8 SIMD32 tile; pad column stride",
                                            tn, vn, d0, d1, bytes, bcon);
                        }
                    }
                    shvars[nsh] = (ShVar){ .elem_bytes = eb, .is_2d = is2d };
                    snprintf(shvars[nsh].name, sizeof(shvars[nsh].name), "%s", vn);
                    nsh++;
                } else {
                    while (k < bc && clean[k] != ',' && clean[k] != ';') k++;
                }
                free(vn);
            }
            free(tn); idx = k + 1;
        }
        free(tok);
    }

    size_t sh_lim = !strcmp(lang, "cuda") ? CUDA_MAX_SHMEM : M1_MAX_SHMEM;
    if (kr.shmem_bytes > sh_lim)
        push_gfindf(&kr, vetos, warns, infos, "VETO", "GPU-SHMEM-OVERFLOW", kr.start_line,
                    "Shared memory %zu B exceeds %zu B hardware budget", kr.shmem_bytes, sh_lim);

    /* 3. Control-flow & WarpDRF pass */
    GScope *scopes = aud_xcalloc(64, sizeof(GScope));
    size_t nscopes = 1, cap_scopes = 64;
    GScope pending = {0}; bool pending_valid = false;
    bool div_ret_seen = false, atom_flag = false, simd_red_flag = false, d32_flag = false, dtid7_flag = false;

    for (size_t i = bo + 1; i < bc;) {
        char ch = clean[i];
        if (ch == ';') {
            for (size_t s = 0; s < nsh; s++) if (shvars[s].pending_dirty) { shvars[s].dirty = true; shvars[s].pending_dirty = false; }
            i++; continue;
        }
        if (ch == '{') {
            GScope par = scopes[nscopes - 1], nxt = pending_valid ? pending : (GScope){0};
            pending_valid = false;
            nxt.is_div |= par.is_div; nxt.is_simd_div |= par.is_simd_div;
            nxt.simd_guard |= par.simd_guard; nxt.wg_leader |= par.wg_leader;
            if (nscopes == cap_scopes) { cap_scopes *= 2; scopes = aud_xrealloc(scopes, cap_scopes * sizeof(GScope)); }
            scopes[nscopes++] = nxt;
            memset(&pending, 0, sizeof(pending));
            i++; continue;
        }
        if (ch == '}') {
            if (nscopes > 1) {
                GScope sc = scopes[--nscopes];
                if (sc.is_loop) {
                    if (sc.saw_tree_shift && sc.cond_gt_zero && !simd_red_flag) {
                        simd_red_flag = true;
                        push_gfind(&kr, vetos, warns, infos, "WARN", "GPU-REDUNDANT-SIMD-BARRIERS", sc.loop_line,
                                   "Tree-reduction loop down to > 0 runs 5 redundant threadgroup barriers inside M1 SIMD32; replace with 2-stage simd_sum + single barrier");
                    }
                    if (sc.saw_write && sc.saw_bar_after_w && sc.saw_xread_after_b && !sc.saw_trail_b) {
                        kr.loop_races++;
                        push_gfind(&kr, vetos, warns, infos, "VETO", "GPU-LOOP-CARRIED-RACE", sc.loop_line,
                                   "Loop writes shared array then cross-reads after mid-loop barrier with no trailing barrier before next iteration");
                    }
                }
            }
            i++; continue;
        }
        if (!is_id_s(ch)) { i++; continue; }
        size_t s = i; char *tok = scan_ident(clean, &i, bc);
        size_t line = aud_line_at_offset(clean, s), after = skip_ws(clean, i, bc);
        GScope *top = &scopes[nscopes - 1];
        bool cur_div = top->is_div, cur_sdiv = top->is_simd_div, cur_sg = top->simd_guard, cur_wg = top->wg_leader;

        if (!strcmp(tok, "if") && after < bc && clean[after] == '(') {
            size_t cp = find_matching_delim(clean, clen, after, '(', ')');
            char *cond = aud_xstrndup(clean + after + 1, cp > after ? cp - after - 1 : 0);
            bool cdiv = false, hsg = false, csdiv = false, dum = false;
            bool hwg = cond_is_wg_leader(cond, &scalar_lid, &vec_lid2, &vec_lid3, wg_is_1d, wg_is_2d);
            cond_is_div(cond, &uni, &div, &cdiv, &hsg);
            cond_is_div(cond, &simd_uni, &div, &csdiv, &dum);
            if (!dtid7_flag && tid_is_2d && strstr(cond, "== 7u")) {
                dtid7_flag = true;
                push_gfind(&kr, vetos, warns, infos, "INFO", "GPU-DISPATCH-ASSUMPTION", line,
                           "Halo border check hardcodes `== 7u` (assumes exact 8x8 threadgroup geometry)");
            }
            if (tid_name[0] && contains_word(cond, tid_name) && strchr(cond, '<') && top->is_loop) top->saw_if_guard = true;
            if ((cur_sdiv || div_ret_seen) && (contains_word(cond, "simd_all") || contains_word(cond, "simd_any"))) {
                kr.div_simd++;
                push_gfind(&kr, vetos, warns, infos, "VETO", "GPU-DIVERGENT-SIMD", line,
                           "SIMD collective inside branch condition executed under divergent flow or after divergent early return");
            }
            free(cond);
            size_t ap = skip_ws(clean, cp + 1, bc);
            if (ap < bc && clean[ap] == '{') {
                pending = (GScope){ .is_div = cdiv, .is_simd_div = csdiv, .simd_guard = hsg, .wg_leader = hwg, .loop_line = line };
                pending_valid = true; i = ap; free(tok); continue;
            }
            size_t semi = ap; while (semi < bc && clean[semi] != ';' && clean[semi] != '{') semi++;
            char *stmt = aud_xstrndup(clean + ap, semi - ap);
            if (cdiv && contains_word(stmt, "return")) div_ret_seen = true;
            if ((cdiv || cur_div || div_ret_seen) && has_any_word(stmt, GPU_BARS)) {
                kr.bar_cnt++; kr.div_bars++;
                push_gfind(&kr, vetos, warns, infos, "VETO", "GPU-DIVERGENT-BARRIER", line,
                           "Single-line conditional barrier under divergent condition");
            }
            if ((csdiv || cur_sdiv || div_ret_seen) && (has_any_word(stmt, GPU_UC) || has_any_word(stmt, GPU_SC))) {
                kr.div_simd++;
                push_gfind(&kr, vetos, warns, infos, "VETO", "GPU-DIVERGENT-SIMD", line,
                           "Single-line SIMD collective under divergent condition");
            }
            if (!hsg && !hwg && !cur_sg && !cur_wg && (cdiv || cur_div) && has_any_word(stmt, GPU_ATOMS))
                report_gpu_atom(&kr, vetos, warns, infos, &atom_flag, line,
                                "Per-lane global atomic without simd_is_first() coalescing; coalesce via simd_sum / simd_prefix_exclusive_sum");
            free(stmt); i = (semi > ap) ? semi + 1 : ap; free(tok); continue;
        }

        if (!strcmp(tok, "for") && after < bc && clean[after] == '(') {
            size_t cp = find_matching_delim(clean, clen, after, '(', ')');
            char *hdr = aud_xstrndup(clean + after + 1, cp > after ? cp - after - 1 : 0);
            if (strstr(hdr, "+= 256"))
                push_gfind(&kr, vetos, warns, infos, "INFO", "GPU-DISPATCH-ASSUMPTION", line,
                           "Grid-stride loop hardcodes step `256u` (requires dispatch threadsPerThreadgroup == 256)");
            size_t ap = skip_ws(clean, cp + 1, bc);
            if (ap < bc && clean[ap] == '{') {
                pending = (GScope){ .is_loop = true, .saw_tree_shift = (strstr(hdr, ">>= 1") || strstr(hdr, "/= 2")),
                                    .cond_gt_zero = (strstr(hdr, "> 0") != NULL), .loop_line = line };
                pending_valid = true; free(hdr); i = ap; free(tok); continue;
            }
            free(hdr);
        }

        if (!strcmp(tok, "return") && cur_div) div_ret_seen = true;

        if ((!strcmp(tok, "uint") || !strcmp(tok, "int") || !strcmp(tok, "float") ||
             !strcmp(tok, "bool") || !strcmp(tok, "let") || !strcmp(tok, "var")) &&
            i < bc && isspace((unsigned char)clean[i])) {
            size_t v = skip_ws(clean, i, bc);
            if (v < bc && is_id_s(clean[v])) {
                char *vn = scan_ident(clean, &v, bc);
                size_t eq = skip_ws(clean, v, bc);
                if (!strcmp(tok, "let") && eq < bc && clean[eq] == ':') {
                    eq++;
                    while (eq < bc && clean[eq] != '=' && clean[eq] != ';') eq++;
                }
                if (eq < bc && clean[eq] == '=') {
                    size_t semi = eq + 1; while (semi < bc && clean[semi] != ';') semi++;
                    char *rhs = aud_xstrndup(clean + eq + 1, semi - eq - 1);
                    bool rdiv = false, dum = false;
                    if (!has_any_word(rhs, GPU_UC)) cond_is_div(rhs, &uni, &div, &rdiv, &dum);
                    if (rdiv) aud_sv_push_unique(&div, vn);
                    else { aud_sv_push_unique(&uni, vn); aud_sv_push_unique(&simd_uni, vn); }
                    if ((!strcmp(tok, "let") || !strcmp(tok, "uint")) &&
                        is_scalar_lane_expr(rhs, &scalar_lid, &vec_lid2, &vec_lid3, wg_is_1d)) {
                        aud_sv_push_unique(&scalar_lid, vn);
                        free(rhs); free(vn); free(tok);
                        i = semi;
                        continue;
                    }
                    sv_remove(&scalar_lid, vn);
                    free(rhs);
                }
                free(vn);
            }
        }
        if (after < bc && clean[after] == '=' && (after + 1 >= bc || clean[after + 1] != '=')) {
            sv_remove(&scalar_lid, tok);
        }

        if (is_barrier(tok)) {
            kr.bar_cnt++;
            if (cur_div || div_ret_seen) {
                kr.div_bars++;
                push_gfind(&kr, vetos, warns, infos, "VETO", "GPU-DIVERGENT-BARRIER", line,
                           "Barrier reachable under divergent control flow or after divergent early return (GPU deadlock / UB)");
            }
            for (size_t s2 = 0; s2 < nsh; s2++) shvars[s2].dirty = shvars[s2].pending_dirty = false;
            for (size_t si = nscopes; si > 0; si--) {
                GScope *sc = &scopes[si - 1];
                if (sc->is_loop) {
                    if (sc->saw_write && !sc->saw_bar_after_w) sc->saw_bar_after_w = true;
                    if (sc->saw_xread_after_b) sc->saw_trail_b = true;
                }
            }
        }
        if (is_simd_coll(tok) && (cur_sdiv || div_ret_seen)) {
            kr.div_simd++;
            push_gfind(&kr, vetos, warns, infos, "VETO", "GPU-DIVERGENT-SIMD", line,
                       "SIMD/Subgroup collective invoked under divergent branch or after divergent early return");
        }
        if (cur_sg && !d32_flag) {
            size_t we = s + 96 < bc ? s + 96 : bc;
            char *win = aud_xstrndup(clean + s, we - s);
            if (strstr(win, "32u *")) {
                d32_flag = true;
                push_gfind(&kr, vetos, warns, infos, "INFO", "GPU-DISPATCH-ASSUMPTION", line,
                           "Hardcodes `32u *` under simd_is_first(); prefer `simd_sum(1u)`");
            }
            free(win);
        }
        if ((is_atomic(tok) || aud_sv_contains(atomic_helpers, tok)) && !cur_sg && !cur_wg)
            report_gpu_atom(&kr, vetos, warns, infos, &atom_flag, line,
                            "Device atomic outside simd_is_first() guard can serialize 32 lanes per warp; coalesce via simd_sum / simd_prefix_exclusive_sum");
        for (size_t s2 = 0; s2 < nsh; s2++) {
            if (!strcmp(shvars[s2].name, tok) && after < bc && clean[after] == '[') {
                size_t cb = find_matching_delim(clean, clen, after, '[', ']');
                char *idx_e = aud_xstrndup(clean + after + 1, cb > after ? cb - after - 1 : 0);
                size_t ab1 = skip_ws(clean, cb + 1, bc);
                if (shvars[s2].is_2d && ab1 < bc && clean[ab1] == '[') cb = find_matching_delim(clean, clen, ab1, '[', ']');
                size_t rc = skip_ws(clean, cb + 1, bc);
                char c0 = (rc < bc) ? clean[rc] : 0, c1 = (rc + 1 < bc) ? clean[rc + 1] : 0;
                bool is_pe = (c0 == '+' && c1 == '='), is_wr = (c0 == '=' && c1 != '=') || is_pe;
                if (!shvars[s2].is_2d) {
                    size_t st = extract_const_stride(idx_e), bcon = st > 1 ? stride_1d_bank_conflict(st, shvars[s2].elem_bytes) : 1;
                    if (bcon > kr.max_bank) kr.max_bank = bcon;
                    if (bcon > 1)
                        push_gfindf(&kr, vetos, warns, infos, bcon >= 8 ? "VETO" : "WARN", "GPU-BANK-CONFLICT", line,
                                    "Strided access %s[... * %zu] hits %zux 32-bank conflict", shvars[s2].name, st, bcon);
                }
                bool cross = strchr(idx_e, '+') || strchr(idx_e, '-') || shvars[s2].is_2d;
                if (is_wr) {
                    shvars[s2].pending_dirty = true;
                    for (size_t si = nscopes; si > 0; si--)
                        if (scopes[si - 1].is_loop) { scopes[si - 1].saw_write = true; scopes[si - 1].saw_trail_b = false; }
                }
                if ((!is_wr || is_pe) && cross) {
                    if (shvars[s2].dirty) {
                        kr.raw_races++;
                        push_gfindf(&kr, vetos, warns, infos, "VETO", "GPU-WARP-RAW-RACE", line,
                                    "Cross-lane shared read on `%s` without intervening barrier (WARP RAW race)", shvars[s2].name);
                    }
                    for (size_t si = nscopes; si > 0; si--)
                        if (scopes[si - 1].is_loop && scopes[si - 1].saw_bar_after_w) scopes[si - 1].saw_xread_after_b = true;
                }
                free(idx_e); break;
            }
        }
        free(tok);
    }

    if (kr.nfinds == 0)
        push_gfind(&kr, vetos, warns, infos, "INFO", "GPU-CLEAN", kr.start_line,
                   "Zero WarpDRF violations, 0 bank conflicts, 0 atomic hazards");
    free(scopes); aud_sv_free(&uni); aud_sv_free(&simd_uni); aud_sv_free(&div);
    aud_sv_free(&scalar_lid); aud_sv_free(&vec_lid2); aud_sv_free(&vec_lid3);
    return kr;
}

static const char *lang_from_path(const char *path) {
    if (!path) return "metal";
    if (aud_ends_with(path, ".wgsl")) return "wgsl";
    if (aud_ends_with(path, ".cu") || aud_ends_with(path, ".cuh")) return "cuda";
    return "metal";
}

AudJson *aud_gpu_audit_buf(const char *src, const char *lang, const char *display_path) {
    const char *text = src ? src : "";
    const char *disp = display_path ? display_path : "";
    const char *eff_lang = (lang && *lang) ? lang : lang_from_path(disp);
    char *clean = strip_comments_preserve_lines(text);
    size_t clen = strlen(clean);

    ShVar mod_shvars[MAX_SHMEM_VARS];
    size_t nmod_sh = 0, mod_shmem_bytes = 0;
    if (!strcmp(eff_lang, "wgsl")) {
        collect_wgsl_workgroup_vars(clean, clen, mod_shvars, &nmod_sh, &mod_shmem_bytes);
    }

    AudStrVec helpers; aud_sv_init(&helpers);
    for (size_t i = 0; i < clen;) {
        if (!is_id_s(clean[i])) { i++; continue; }
        size_t s = i; char *tok = scan_ident(clean, &i, clen);
        if (!strcmp(tok, "void") || !strcmp(tok, "uint") || !strcmp(tok, "int") || !strcmp(tok, "fn")) {
            size_t ps = s > 12 ? s - 12 : 0;
            char *pfx = aud_xstrndup(clean + ps, s - ps);
            bool is_k = strstr(pfx, "kernel") || strstr(pfx, "__global__") || strstr(pfx, "@compute");
            free(pfx);
            if (!is_k) {
                size_t k = skip_ws(clean, i, clen);
                if (k < clen && is_id_s(clean[k])) {
                    char *fn = scan_ident(clean, &k, clen);
                    size_t p = skip_ws(clean, k, clen);
                    if (p < clen && clean[p] == '(') {
                        size_t cp = find_matching_delim(clean, clen, p, '(', ')');
                        size_t b = skip_ws(clean, cp + 1, clen);
                        if (b < clen && clean[b] == '{') {
                            size_t eb = find_matching_delim(clean, clen, b, '{', '}');
                            char *body = aud_xstrndup(clean + b, eb - b + 1);
                            if (has_any_word(body, GPU_ATOMS)) aud_sv_push_unique(&helpers, fn);
                            free(body); i = eb + 1; free(fn); free(tok); continue;
                        }
                    }
                    free(fn);
                }
            }
        }
        free(tok);
    }

    size_t fv = 0, fw = 0, fi = 0, max_bank = 1;
    AudJson *kerns_j = aud_jarr();
    for (size_t i = 0; i < clen;) {
        if (!is_id_s(clean[i])) { i++; continue; }
        size_t s = i; char *tok = scan_ident(clean, &i, clen);
        bool is_mc = (!strcmp(tok, "kernel") || !strcmp(tok, "__global__")) && strcmp(eff_lang, "wgsl") != 0;
        bool is_wg = !strcmp(tok, "fn") && !strcmp(eff_lang, "wgsl");
        if (is_wg) {
            size_t ps = s > 96 ? s - 96 : 0;
            char *pfx = aud_xstrndup(clean + ps, s - ps);
            is_wg = (strstr(pfx, "@compute") != NULL);
            free(pfx);
        }
        if (is_mc || is_wg) {
            size_t k = skip_ws(clean, i, clen);
            if (!is_mc || (strncmp(clean + k, "void", 4) == 0 && isspace((unsigned char)clean[k + 4]))) {
                if (is_mc) k = skip_ws(clean, k + 5, clen);
                char *kn = scan_ident(clean, &k, clen);
                size_t po = skip_ws(clean, k, clen);
                if (po < clen && clean[po] == '(') {
                    size_t pc = find_matching_delim(clean, clen, po, '(', ')'), bo = pc + 1;
                    while (bo < clen && (is_wg ? clean[bo] != '{' : isspace((unsigned char)clean[bo]))) bo++;
                    if (bo < clen && clean[bo] == '{') {
                        size_t bc = find_matching_delim(clean, clen, bo, '{', '}');
                        GKern kr = audit_kernel(clean, clen, eff_lang, kn, po, pc, bo, bc,
                                                mod_shvars, nmod_sh, mod_shmem_bytes, &helpers, &fv, &fw, &fi);
                        if (kr.max_bank > max_bank) max_bank = kr.max_bank;
                        AudJson *fj = aud_jarr();
                        for (size_t f = 0; f < kr.nfinds; f++) {
                            aud_jarr_push(fj, aud_jpack("ssis", "severity", kr.finds[f].sev, "code", kr.finds[f].code,
                                                        "line", (int64_t)kr.finds[f].line, "detail", kr.finds[f].detail));
                            free(kr.finds[f].sev); free(kr.finds[f].code); free(kr.finds[f].detail);
                        }
                        AudJson *kj = aud_jpack("ssiibii", "name", kr.name, "lang", kr.lang,
                                                "start_line", (int64_t)kr.start_line, "end_line", (int64_t)kr.end_line,
                                                "safety_passed", (int)kr.safety_passed,
                                                "shmem_bytes", (int64_t)kr.shmem_bytes, "max_bank_conflict", (int64_t)kr.max_bank);
                        aud_jobj_set(kj, "recommended_stride", kr.has_rec_stride ? aud_jint((int64_t)kr.rec_stride) : aud_jnull());
                        aud_jobj_set(kj, "divergent_barriers", aud_jint((int64_t)kr.div_bars));
                        aud_jobj_set(kj, "divergent_simd", aud_jint((int64_t)kr.div_simd));
                        aud_jobj_set(kj, "raw_races", aud_jint((int64_t)kr.raw_races));
                        aud_jobj_set(kj, "loop_races", aud_jint((int64_t)kr.loop_races));
                        aud_jobj_set(kj, "barrier_count", aud_jint((int64_t)kr.bar_cnt));
                        aud_jobj_set(kj, "unguarded_atomics", aud_jint((int64_t)kr.unguarded_atom));
                        aud_jobj_set(kj, "findings", fj);
                        aud_jarr_push(kerns_j, kj);
                        free(kr.finds); free(kr.name); free(kr.lang);
                        i = bc + 1;
                    }
                }
                free(kn);
            }
        }
        free(tok);
    }

    aud_sv_free(&helpers);
    free(clean);
    return aud_jpack("ssoiiii", "path", disp, "lang", eff_lang, "kernels", kerns_j,
                     "total_vetos", (int64_t)fv, "total_warns", (int64_t)fw,
                     "total_infos", (int64_t)fi, "max_bank_conflict", (int64_t)max_bank);
}

#ifndef AUD_WASM_FREESTANDING
static bool is_gpu_ext(const char *p) {
    return aud_ends_with(p, ".metal") || aud_ends_with(p, ".wgsl") || aud_ends_with(p, ".cu") || aud_ends_with(p, ".cuh");
}

static void gpu_walk_cb(const char *full, const char *rel, bool is_dir, void *ctx) {
    (void)rel;
    if (!is_dir && !strstr(full, "/patch/repos") && !strstr(full, "/patch/runs") && is_gpu_ext(full))
        aud_sv_push((AudStrVec *)ctx, full);
}

AudJson *aud_gpu_run(const char *target) {
    char *resolved = aud_realpath(target);
    AudStrVec shaders; aud_sv_init(&shaders);
    if (aud_is_file(resolved)) {
        if (is_gpu_ext(resolved)) aud_sv_push(&shaders, resolved);
    } else if (aud_is_dir(resolved)) {
        static const char *const GSKIP[] = {".git", "build", "target", "node_modules", "conformance_deps", ".venv", "venv", "research", "vendor", "third_party", NULL};
        aud_walk_dir(resolved, GSKIP, 0, gpu_walk_cb, &shaders);
        aud_sv_sort(&shaders);
    }

    size_t total_v = 0, total_w = 0, total_i = 0, total_k = 0, max_bank = 1;
    AudJson *files_j = aud_jarr();

    for (size_t si = 0; si < shaders.len; si++) {
        const char *sp = shaders.items[si];
        char *src = aud_read_file(sp, NULL);
        if (!src) continue;
        AudJson *fj = aud_gpu_audit_buf(src, NULL, sp);
        free(src);
        AudJson *ks = aud_jobj_get(fj, "kernels");
        if (ks && ks->kind == AUD_JSON_ARR) total_k += ks->u.arr.len;
        total_v += (size_t)aud_jobj_int(fj, "total_vetos", 0);
        total_w += (size_t)aud_jobj_int(fj, "total_warns", 0);
        total_i += (size_t)aud_jobj_int(fj, "total_infos", 0);
        size_t mb = (size_t)aud_jobj_int(fj, "max_bank_conflict", 1);
        if (mb > max_bank) max_bank = mb;
        aud_jarr_push(files_j, fj);
    }

    AudJson *res = aud_jpack("sbbiiiiiio", "target", resolved, "pure_static", 1, "executed_target_code", 0,
                             "files_scanned", (int64_t)files_j->u.arr.len, "kernels_analyzed", (int64_t)total_k,
                             "total_vetos", (int64_t)total_v, "total_warns", (int64_t)total_w,
                             "total_infos", (int64_t)total_i, "max_bank_conflict", (int64_t)max_bank, "files", files_j);
    aud_sv_free(&shaders); free(resolved);
    return res;
}

AudProofRecord aud_prove_gpu_warpdrf(const AudFactBase *fb) {
    AudProofRecord p = { .proof_id = aud_xstrdup("GPU-SHADER-WARPDRF"), .axis = aud_xstrdup("space"),
                         .engine = aud_xstrdup("gpu-warpdrf") };
    aud_sv_init(&p.violations);

    AudJson *rep = aud_gpu_run(fb->repo);
    int64_t fs = aud_jobj_int(rep, "files_scanned", 0), ka = aud_jobj_int(rep, "kernels_analyzed", 0);
    if (fs == 0 || ka == 0) {
        aud_jfree(rep);
        p.status = aud_xstrdup("NOT_APPLICABLE");
        p.statement = aud_xstrdup("No GPU compute shaders (.metal/.wgsl/.cu) present");
        p.evidence = aud_jobj();
        return p;
    }
    AudJson *files = aud_jobj_get(rep, "files");
    for (size_t i = 0; files && i < files->u.arr.len; i++) {
        AudJson *fr = files->u.arr.items[i], *ks = aud_jobj_get(fr, "kernels");
        const char *fp = aud_jobj_str(fr, "path", "");
        for (size_t k = 0; ks && k < ks->u.arr.len; k++) {
            AudJson *kr = ks->u.arr.items[k], *fnds = aud_jobj_get(kr, "findings");
            const char *kn = aud_jobj_str(kr, "name", "");
            for (size_t f = 0; fnds && f < fnds->u.arr.len; f++) {
                AudJson *fn = fnds->u.arr.items[f];
                if (strcmp(aud_jobj_str(fn, "severity", ""), "VETO") == 0)
                    aud_sv_pushf(&p.violations, "%s:%lld (%s) [%s] %s", fp, (long long)aud_jobj_int(fn, "line", 0),
                                 kn, aud_jobj_str(fn, "code", ""), aud_jobj_str(fn, "detail", ""));
            }
        }
    }
    int64_t mb = aud_jobj_int(rep, "max_bank_conflict", 1), tv = aud_jobj_int(rep, "total_vetos", 0), tw = aud_jobj_int(rep, "total_warns", 0);
    aud_jfree(rep);
    p.status = aud_xstrdup(p.violations.len == 0 ? "PROVED" : "VIOLATION");
    p.statement = aud_fmt("Audited %lld GPU shader(s), %lld compute kernel(s): max_bank=%lldx, vetos=%lld, warns=%lld",
                          (long long)fs, (long long)ka, (long long)mb, (long long)tv, (long long)tw);
    p.evidence = aud_jpack("iiiii", "files_scanned", fs, "kernels_analyzed", ka, "max_bank_conflict", mb,
                           "total_vetos", tv, "total_warns", tw);
    return p;
}
#endif /* !AUD_WASM_FREESTANDING */
