#include "auditor.h"

#ifndef AUD_WASM_FREESTANDING

#include <ctype.h>
#include <dirent.h>
#include <math.h>
#include <stdlib.h>
#include <unistd.h>

#define AUD_PHASE_MAX_Z3_PROBES_PER_REPO 48u
#define AUD_PHASE_MAX_Z3_INSTS_PER_FN    64u
#define AUD_PHASE_MAX_Z3_BRANCH_CONSTR   6u
#define AUD_PHASE_MAX_INTERPROC_DEPTH    2u
#define AUD_PHASE_DEFAULT_TIMEOUT_MS     35u
#define AUD_PHASE_MAX_IR_REGS            128u
#define AUD_PHASE_MIN_FN_OPS             4u

static const char *const PHASE_SKIP_DIRS[] = {
    ".git", "build", "target", "node_modules", ".lake", ".elan",
    "__pycache__", "venv", ".venv", "refs", "archive", "vendor",
    "assets", "data", ".archive_bundles", "kaggle", "submissions",
    NULL
};

static const char *const PHASE_EXTS[] = { ".c", ".h", NULL };

typedef struct {
    double rho_alpha;
    double mu;
    uint64_t betti1;
    uint64_t z3_conflicts;
    uint64_t z3_probes;
    uint64_t z3_unknown;
    bool llvm_compiled;
    char phase_class[24];
} TuSample;

typedef struct {
    char *repo;
    char *fn_name;
    uint64_t linear_ops;
    uint64_t carry_ops;
    uint64_t mask_ops;
    uint64_t alg_nl_ops;
    uint64_t ctrl_nl_ops;
    uint64_t nonlinear_ops;
    double mu;
    double mu_alg;
    double mu_carry_alg;
    double rho_ir;
    uint64_t betti1;
    uint64_t z3_conflicts;
    uint64_t alg_conflicts;
    uint64_t z3_decisions;
    uint64_t z3_unknown;
    uint64_t interproc_inlines;
    bool gauss_solved;
    char phase_class[24];
} FnSample;

typedef struct {
    char *label;
    uint64_t raw_bytes;
    uint64_t pod_floor_bytes;
    double rho_alpha;
    uint64_t linear_ops;
    uint64_t carry_ops;
    uint64_t mask_ops;
    uint64_t alg_nl_ops;
    uint64_t ctrl_nl_ops;
    uint64_t nonlinear_ops;
    uint64_t total_ops;
    double mu;
    double mu_alg;
    double mu_carry_alg;
    uint64_t betti1;
    uint64_t z3_conflicts;
    uint64_t alg_conflicts;
    uint64_t cdcl_blindspot_conflicts;
    uint64_t gauss_solved;
    uint64_t z3_decisions;
    uint64_t z3_probes;
    uint64_t z3_unsat;
    uint64_t z3_unknown;
    uint64_t interproc_inlines;
    uint64_t llvm_compiled;
    uint64_t ast_fallback;
    uint64_t functions_analyzed;
    uint64_t files_scanned;
    char phase_class[24];
    TuSample *tus;
    size_t ntus;
    FnSample *fns;
    size_t nfns;
} PhaseRow;

typedef struct {
    uint64_t linear_ops;
    uint64_t carry_ops;
    uint64_t mask_ops;
    uint64_t alg_nl_ops;
    uint64_t ctrl_nl_ops;
    uint64_t nonlinear_ops;
    uint64_t betti1;
    uint64_t funcs;
    uint64_t z3_conflicts;
    uint64_t alg_conflicts;
    uint64_t cdcl_blindspot_conflicts;
    uint64_t gauss_solved;
    uint64_t z3_decisions;
    uint64_t z3_probes;
    uint64_t z3_unsat;
    uint64_t z3_unknown;
    uint64_t interproc_inlines;
} IrStats;

typedef struct {
    const char *name;
    uint64_t lin_ops;
    uint64_t carry_ops;
    uint64_t mask_ops;
    uint64_t alg_nl_ops;
    uint64_t ctrl_nl_ops;
    uint64_t nl_ops;
    double mu;
    double mu_alg;
    double mu_carry_alg;
    uint64_t betti1;
    const AudLlvmFunc *fn;
} Z3Cand;

static double clamp01(double v) {
    if (v < 0.0) return 0.0;
    if (v > 1.0) return 1.0;
    return v;
}

static const char *classify_phase_vals(uint64_t raw_bytes, uint64_t total_ops,
                                       double mu, uint64_t betti1,
                                       uint64_t z3_conflicts, uint64_t z3_unknown) {
    if (raw_bytes == 0u && total_ops == 0u) return "NO_C_SOURCE";
    if (mu >= 0.30 || (mu >= 0.18 && betti1 >= 10u) ||
        z3_conflicts >= 50u || z3_unknown > 0u) {
        return "NONLINEAR_NP";
    }
    if (mu < 0.10 && betti1 <= 2u && z3_conflicts == 0u && z3_unknown == 0u) {
        return "LINEAR_POD";
    }
    return "TRANSITIONAL";
}

static void copy_phase_label(char out[24], const char *cls) {
    size_t len = strlen(cls);
    if (len >= 24u) len = 23u;
    memcpy(out, cls, len);
    out[len] = '\0';
}

static void set_phase_class(PhaseRow *r) {
    copy_phase_label(r->phase_class,
                     classify_phase_vals(r->raw_bytes, r->total_ops,
                                         r->mu, r->betti1,
                                         r->alg_conflicts, r->z3_unknown));
}

/* ---- Stage 1->2: Reuse aud_mdl.c alpha-MDL + LZ77 compressor ---- */

static void compute_alpha_mdl_batch(const uint8_t *const *bufs, const size_t *lens, size_t n,
                                    uint64_t *out_raw, uint64_t *out_floor, double *out_rho) {
    *out_raw = 0u;
    *out_floor = 0u;
    *out_rho = 0.0;
    if (n == 0u) return;

    const char **names = aud_xcalloc(n, sizeof(char *));
    char **owned_names = aud_xcalloc(n, sizeof(char *));
    for (size_t i = 0u; i < n; i++) {
        /* Synthetic C logic name guarantees aud_mdl_audit_mem evaluates every buffer as C logic */
        owned_names[i] = aud_fmt("phase/u%zu.c", i);
        names[i] = owned_names[i];
    }

    AudJson *mj = aud_mdl_audit_mem(names, bufs, lens, n, false);
    if (mj) {
        int64_t rb = aud_jobj_int(mj, "raw_bytes", 0);
        int64_t fb = aud_jobj_int(mj, "fast_mdl_bytes", 0);
        if (rb > 0) *out_raw = (uint64_t)rb;
        if (fb > 0) *out_floor = (uint64_t)fb;
        if (*out_raw > 0u) {
            *out_rho = clamp01((double)(*out_floor) / (double)(*out_raw));
        }
        aud_jfree(mj);
    }

    for (size_t i = 0u; i < n; i++) free(owned_names[i]);
    free(owned_names);
    free(names);
}

static char *strip_c_for_mdl_copy(const char *src, size_t src_len, size_t *out_len) {
    if (out_len) *out_len = 0u;
    if (!src || src_len == 0u) return NULL;
    char *stripped = aud_strip_c_comments_and_strings(src, false);
    if (stripped) {
        size_t slen = strlen(stripped);
        if (slen > 0u) {
            if (out_len) *out_len = slen;
            return stripped;
        }
        free(stripped);
    }
    char *dup = aud_xstrdup(src);
    if (out_len) *out_len = strlen(dup);
    return dup;
}

static double compute_fn_ir_rho(const AudLlvmFunc *fn) {
    if (!fn || fn->nblocks == 0u) return 0.0;
    AudStr sb;
    aud_sb_init(&sb);
    for (size_t bi = 0u; bi < fn->nblocks; bi++) {
        const AudLlvmBlock *blk = &fn->blocks[bi];
        for (size_t ii = 0u; ii < blk->insts.len; ii++) {
            aud_sb_printf(&sb, "%s\n", blk->insts.items[ii]);
        }
    }
    char *ir_txt = aud_sb_take(&sb);
    if (!ir_txt || !ir_txt[0]) {
        free(ir_txt);
        return 0.0;
    }
    const uint8_t *ptrs[1] = { (const uint8_t *)ir_txt };
    size_t lens[1] = { strlen(ir_txt) };
    uint64_t rb = 0u, fb = 0u;
    double rho = 0.0;
    compute_alpha_mdl_batch(ptrs, lens, 1u, &rb, &fb, &rho);
    free(ir_txt);
    return rho;
}

/* ---- LLVM IR Helpers ---- */

static bool is_ir_const_token(const char *tok) {
    if (!tok || !*tok) return false;
    const char *p = tok;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p == '-') p++;
    if (isdigit((unsigned char)*p)) return true;
    if (aud_starts_with(p, "true") || aud_starts_with(p, "false") ||
        aud_starts_with(p, "null") || aud_starts_with(p, "zeroinitializer") ||
        aud_starts_with(p, "undef") || aud_starts_with(p, "poison")) {
        return true;
    }
    return false;
}

static bool extract_ir_assign(const char *inst, char *lhs, size_t lhs_sz, const char **out_rhs) {
    if (lhs_sz > 0u) lhs[0] = '\0';
    *out_rhs = inst;
    if (!inst) return false;
    if (inst[0] != '%') {
        return false;
    }
    const char *eq = strstr(inst, " = ");
    if (!eq) return false;
    size_t n = (size_t)(eq - inst);
    if (lhs_sz > 0u) {
        size_t copy = (n < lhs_sz - 1u) ? n : (lhs_sz - 1u);
        memcpy(lhs, inst, copy);
        lhs[copy] = '\0';
    }
    *out_rhs = eq + 3;
    return true;
}

static void extract_opcode(const char *rhs, char *op, size_t op_sz) {
    size_t k = 0u;
    const char *p = rhs;
    while (*p && isspace((unsigned char)*p)) p++;
    while (*p && !isspace((unsigned char)*p) && *p != ',' && k + 1u < op_sz) {
        op[k++] = *p++;
    }
    if (op_sz > 0u) op[k] = '\0';
}

static void parse_reg_or_num_token(const char *s, char *out, size_t osz) {
    size_t k = 0u;
    const char *p = s;
    while (*p && isspace((unsigned char)*p)) p++;
    while (*p && (isalnum((unsigned char)*p) || *p == '%' || *p == '_' ||
                  *p == '.' || *p == '$' || *p == '-') && k + 1u < osz) {
        out[k++] = *p++;
    }
    if (osz > 0u) out[k] = '\0';
}

static unsigned parse_int_width(const char *s) {
    if (!s) return 64u;
    const char *p = s;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p == 'i' && isdigit((unsigned char)p[1])) {
        unsigned long w = strtoul(p + 1, NULL, 10);
        if (w >= 1ul && w <= 64ul) return (unsigned)w;
        if (w > 64ul) return 64u;
    }
    return 64u;
}

static bool gep_has_dynamic_index(const char *rhs) {
    AudStrVec parts;
    aud_sv_init(&parts);
    aud_split_top_commas(rhs, &parts);
    bool dyn = false;
    /* parts[0] = "getelementptr ... <ty>", parts[1] = "ptr %base", parts[2..] = indices */
    for (size_t i = 2u; i < parts.len; i++) {
        const char *seg = parts.items[i];
        const char *sp = strrchr(seg, ' ');
        const char *val = sp ? (sp + 1) : seg;
        if (!is_ir_const_token(val)) {
            dyn = true;
            break;
        }
    }
    aud_sv_free(&parts);
    return dyn;
}

static bool shift_has_const_amount(const char *rhs) {
    const char *comma = strrchr(rhs, ',');
    if (!comma) return false;
    return is_ir_const_token(comma + 1);
}

static bool parse_load_ptr_reg(const char *rhs, char *out, size_t osz) {
    const char *p = strstr(rhs, "ptr ");
    if (!p) return false;
    p += 4;
    parse_reg_or_num_token(p, out, osz);
    return out[0] == '%';
}

static uint64_t compute_cfg_betti1(const AudLlvmFunc *fn) {
    size_t v = fn->nblocks;
    if (v == 0u) return 0u;

    uint64_t e = 0u;
    /* Build undirected adjacency for connected component count */
    size_t *adj_deg = aud_xcalloc(v, sizeof(size_t));
    size_t **adj = aud_xcalloc(v, sizeof(size_t *));
    for (size_t bi = 0u; bi < v; bi++) {
        const AudLlvmBlock *blk = &fn->blocks[bi];
        for (size_t si = 0u; si < blk->succs.len; si++) {
            uintptr_t s1 = (uintptr_t)aud_map_get(&fn->block_idx, blk->succs.items[si]);
            if (s1 == 0u) continue;
            size_t sj = (size_t)(s1 - 1u);
            if (sj >= v) continue;
            e++;
            AUD_APPEND(adj[bi], adj_deg[bi], sj);
            AUD_APPEND(adj[sj], adj_deg[sj], bi);
        }
    }

    bool *vis = aud_xcalloc(v, sizeof(bool));
    size_t *queue = aud_xmalloc(v * sizeof(size_t));
    uint64_t comps = 0u;
    for (size_t start = 0u; start < v; start++) {
        if (vis[start]) continue;
        comps++;
        size_t qh = 0u, qt = 0u;
        vis[start] = true;
        queue[qt++] = start;
        while (qh < qt) {
            size_t cur = queue[qh++];
            for (size_t k = 0u; k < adj_deg[cur]; k++) {
                size_t nxt = adj[cur][k];
                if (nxt < v && !vis[nxt]) {
                    vis[nxt] = true;
                    queue[qt++] = nxt;
                }
            }
        }
    }

    for (size_t bi = 0u; bi < v; bi++) free(adj[bi]);
    free(adj);
    free(adj_deg);
    free(vis);
    free(queue);

    uint64_t lhs = e + comps;
    return (lhs > (uint64_t)v) ? (lhs - (uint64_t)v) : 0u;
}

/* ---- Stage 3: Bounded Z3 BV probe & stats extraction ---- */

static void read_z3_stats(AudZ3 *z, Z3_solver s, uint64_t *out_conflicts, uint64_t *out_decisions) {
    *out_conflicts = 0u;
    *out_decisions = 0u;
    Z3_stats st = Z3_solver_get_statistics(z->ctx, s);
    if (!st) return;
    Z3_stats_inc_ref(z->ctx, st);
    unsigned n = Z3_stats_size(z->ctx, st);
    for (unsigned i = 0u; i < n; i++) {
        const char *k = Z3_stats_get_key(z->ctx, st, i);
        if (!k || !Z3_stats_is_uint(z->ctx, st, i)) continue;
        uint64_t val = (uint64_t)Z3_stats_get_uint_value(z->ctx, st, i);
        if (strcmp(k, "conflicts") == 0 || strcmp(k, "sat conflicts") == 0) {
            *out_conflicts += val;
        } else if (strcmp(k, "decisions") == 0 || strcmp(k, "sat decisions") == 0) {
            *out_decisions += val;
        }
    }
    Z3_stats_dec_ref(z->ctx, st);
}

typedef struct {
    char name[64];
    Z3_ast ast;
    unsigned bits;
} RegEntry;

typedef struct {
    RegEntry regs[AUD_PHASE_MAX_IR_REGS];
    size_t nregs;
} RegEnv;

static void env_set(RegEnv *env, const char *name, Z3_ast ast, unsigned bits) {
    if (!name || !*name || !ast) return;
    for (size_t i = 0u; i < env->nregs; i++) {
        if (strcmp(env->regs[i].name, name) == 0) {
            env->regs[i].ast = ast;
            env->regs[i].bits = bits;
            return;
        }
    }
    if (env->nregs >= AUD_PHASE_MAX_IR_REGS) return;
    size_t idx = env->nregs++;
    size_t len = strlen(name);
    if (len >= sizeof(env->regs[idx].name)) len = sizeof(env->regs[idx].name) - 1u;
    memcpy(env->regs[idx].name, name, len);
    env->regs[idx].name[len] = '\0';
    env->regs[idx].ast = ast;
    env->regs[idx].bits = bits;
}

static Z3_ast env_get_or_mk(AudZ3 *z, RegEnv *env, const char *tok, unsigned bits) {
    if (!tok || !*tok) return aud_z3_bv_u64(z, 0u, bits ? bits : 64u);
    unsigned w = bits ? bits : 64u;
    if (tok[0] == '%') {
        for (size_t i = 0u; i < env->nregs; i++) {
            if (strcmp(env->regs[i].name, tok) == 0) {
                if (env->regs[i].bits == w) return env->regs[i].ast;
                if (env->regs[i].bits < w) {
                    return Z3_mk_zero_ext(z->ctx, w - env->regs[i].bits, env->regs[i].ast);
                }
                return Z3_mk_extract(z->ctx, w - 1u, 0u, env->regs[i].ast);
            }
        }
        Z3_ast fresh = aud_z3_bv_const(z, tok, w);
        env_set(env, tok, fresh, w);
        return fresh;
    }
    if (strcmp(tok, "true") == 0) return aud_z3_bv_u64(z, 1u, w);
    if (strcmp(tok, "false") == 0 || strcmp(tok, "null") == 0 ||
        strcmp(tok, "zeroinitializer") == 0) {
        return aud_z3_bv_u64(z, 0u, w);
    }
    if (tok[0] == '-' || isdigit((unsigned char)tok[0])) {
        if (tok[0] == '-') {
            int64_t sv = (int64_t)strtoll(tok, NULL, 10);
            return aud_z3_bv_i64(z, sv, w);
        }
        uint64_t uv = (uint64_t)strtoull(tok, NULL, 10);
        return aud_z3_bv_u64(z, uv, w);
    }
    Z3_ast sym = aud_z3_bv_const(z, tok, w);
    env_set(env, tok, sym, w);
    return sym;
}

static bool parse_binop_operands(const char *rhs, unsigned *out_w, char *op1, size_t s1, char *op2, size_t s2) {
    /* skip opcode and optional flags (nuw, nsw, exact, disjoint) */
    const char *p = rhs;
    while (*p && !isspace((unsigned char)*p)) p++;
    while (*p) {
        while (*p && isspace((unsigned char)*p)) p++;
        if (aud_starts_with(p, "nuw ") || aud_starts_with(p, "nsw ") ||
            aud_starts_with(p, "exact ") || aud_starts_with(p, "disjoint ")) {
            while (*p && !isspace((unsigned char)*p)) p++;
            continue;
        }
        break;
    }
    if (*p != 'i') return false;
    *out_w = parse_int_width(p);
    while (*p && !isspace((unsigned char)*p)) p++;
    const char *comma = strchr(p, ',');
    if (!comma) return false;
    parse_reg_or_num_token(p, op1, s1);
    parse_reg_or_num_token(comma + 1, op2, s2);
    return op1[0] != '\0' && op2[0] != '\0';
}

static bool binop_both_nonconst(const char *rhs) {
    unsigned w = 0u;
    char t1[64] = {0}, t2[64] = {0};
    if (!parse_binop_operands(rhs, &w, t1, sizeof(t1), t2, sizeof(t2))) return true;
    return !is_ir_const_token(t1) && !is_ir_const_token(t2);
}

/* ---- Pure-C17 F2 Affine Basis Propagator & Gaussian Elimination Oracle ---- */

typedef struct {
    bool valid;
    unsigned bits;
    uint64_t col[64];
    uint64_t c;
} F2Aff64;

typedef struct {
    F2Aff64 aff[AUD_PHASE_MAX_IR_REGS];
} F2AffEnv;

static uint64_t f2_mask_w(unsigned w) {
    if (w == 0u) return 0u;
    if (w >= 64u) return ~UINT64_C(0);
    return (UINT64_C(1) << w) - UINT64_C(1);
}

static void f2_zero_aff(F2Aff64 *a, unsigned w) {
    memset(a, 0, sizeof(*a));
    a->bits = (w >= 1u && w <= 64u) ? w : 64u;
}

static void f2_const_aff(F2Aff64 *a, uint64_t val, unsigned w) {
    f2_zero_aff(a, w);
    a->valid = true;
    a->c = val & f2_mask_w(a->bits);
}

static void f2_id_aff(F2Aff64 *a, unsigned w) {
    f2_zero_aff(a, w);
    a->valid = true;
    for (unsigned j = 0u; j < a->bits; j++) {
        a->col[j] = UINT64_C(1) << j;
    }
}

static void f2_resize_aff(F2Aff64 *a, unsigned w) {
    unsigned nw = (w >= 1u && w <= 64u) ? w : 64u;
    uint64_t mask = f2_mask_w(nw);
    a->c &= mask;
    for (unsigned j = 0u; j < 64u; j++) {
        if (j >= nw) a->col[j] = 0u;
        else a->col[j] &= mask;
    }
    a->bits = nw;
}

static void f2_env_set(const RegEnv *env, F2AffEnv *f2env, const char *name, const F2Aff64 *aff) {
    if (!env || !f2env || !name || !aff) return;
    for (size_t i = 0u; i < env->nregs; i++) {
        if (strcmp(env->regs[i].name, name) == 0) {
            f2env->aff[i] = *aff;
            return;
        }
    }
}

static bool parse_ir_u64_const(const char *tok, uint64_t *out_val) {
    if (!tok || !*tok) return false;
    if (strcmp(tok, "true") == 0) { *out_val = 1u; return true; }
    if (strcmp(tok, "false") == 0 || strcmp(tok, "null") == 0 ||
        strcmp(tok, "zeroinitializer") == 0) {
        *out_val = 0u;
        return true;
    }
    if (tok[0] == '-') {
        int64_t sv = (int64_t)strtoll(tok, NULL, 10);
        *out_val = (uint64_t)sv;
        return true;
    }
    if (isdigit((unsigned char)tok[0])) {
        *out_val = (uint64_t)strtoull(tok, NULL, 10);
        return true;
    }
    return false;
}

static void f2_get_token(const RegEnv *env, const F2AffEnv *f2env,
                         const char *tok, unsigned w, F2Aff64 *out) {
    f2_zero_aff(out, w);
    if (!tok || !*tok) return;
    uint64_t kv = 0u;
    if (parse_ir_u64_const(tok, &kv)) {
        f2_const_aff(out, kv, w);
        return;
    }
    if (tok[0] == '%' && env && f2env) {
        for (size_t i = 0u; i < env->nregs; i++) {
            if (strcmp(env->regs[i].name, tok) == 0) {
                if (f2env->aff[i].valid) {
                    *out = f2env->aff[i];
                    f2_resize_aff(out, w);
                }
                return;
            }
        }
    }
}

static uint64_t f2_eval_aff(const F2Aff64 *aff, uint64_t x) {
    uint64_t acc = aff->c;
    unsigned w = aff->bits;
    for (unsigned j = 0u; j < w; j++) {
        if (((x >> j) & UINT64_C(1)) != 0u) {
            acc ^= aff->col[j];
        }
    }
    return acc & f2_mask_w(w);
}

static bool f2_gauss_solve_64(const F2Aff64 *aff, uint64_t target,
                              bool *out_sat, uint64_t *out_sol) {
    if (!aff || !aff->valid || aff->bits == 0u || aff->bits > 64u) return false;
    unsigned w = aff->bits;
    uint64_t mask = f2_mask_w(w);
    uint64_t t_adj = (target ^ aff->c) & mask;

    uint64_t row[64];
    uint8_t rhs[64];
    int pivot_col[64];
    memset(row, 0, sizeof(row));
    memset(rhs, 0, sizeof(rhs));
    for (unsigned r = 0u; r < 64u; r++) pivot_col[r] = -1;

    for (unsigned r = 0u; r < w; r++) {
        rhs[r] = (uint8_t)((t_adj >> r) & UINT64_C(1));
        for (unsigned j = 0u; j < w; j++) {
            if (((aff->col[j] >> r) & UINT64_C(1)) != 0u) {
                row[r] |= (UINT64_C(1) << j);
            }
        }
    }

    unsigned cur_r = 0u;
    for (unsigned col = 0u; col < w && cur_r < w; col++) {
        unsigned piv = cur_r;
        bool found = false;
        for (unsigned r = cur_r; r < w; r++) {
            if (((row[r] >> col) & UINT64_C(1)) != 0u) {
                piv = r;
                found = true;
                break;
            }
        }
        if (!found) continue;
        if (piv != cur_r) {
            uint64_t tr = row[cur_r];
            row[cur_r] = row[piv];
            row[piv] = tr;
            uint8_t tb = rhs[cur_r];
            rhs[cur_r] = rhs[piv];
            rhs[piv] = tb;
        }
        pivot_col[cur_r] = (int)col;
        for (unsigned r = 0u; r < w; r++) {
            if (r == cur_r) continue;
            if (((row[r] >> col) & UINT64_C(1)) != 0u) {
                row[r] ^= row[cur_r];
                rhs[r] ^= rhs[cur_r];
            }
        }
        cur_r++;
    }

    for (unsigned r = cur_r; r < w; r++) {
        if (row[r] == 0u && rhs[r] != 0u) {
            if (out_sat) *out_sat = false;
            if (out_sol) *out_sol = 0u;
            return true;
        }
    }

    uint64_t sol = 0u;
    for (unsigned r = 0u; r < cur_r; r++) {
        if (pivot_col[r] >= 0 && rhs[r] != 0u) {
            sol |= (UINT64_C(1) << (unsigned)pivot_col[r]);
        }
    }

    if (f2_eval_aff(aff, sol) != (target & mask)) return false;
    if (out_sat) *out_sat = true;
    if (out_sol) *out_sol = sol;
    return true;
}

static const AudLlvmFunc *find_llvm_func(const AudLlvmModule *mod, const char *name) {
    if (!mod || !name || !*name) return NULL;
    for (size_t i = 0u; i < mod->nfuncs; i++) {
        const AudLlvmFunc *f = &mod->funcs[i];
        if (f->func_is_system || f->nblocks == 0u || !f->name) continue;
        if (strcmp(f->name, name) == 0) return f;
    }
    return NULL;
}

typedef struct {
    char from_label[64];
    char cond_reg[64];
    char true_label[64];
    char false_label[64];
} BrEdge;

static void parse_label_token(const char *s, char *out, size_t osz) {
    if (osz == 0u) return;
    out[0] = '\0';
    if (!s) return;
    const char *lp = strstr(s, "label ");
    const char *p = lp ? (lp + 6) : s;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p == '%') p++;
    size_t n = 0u;
    while (*p && (isalnum((unsigned char)*p) || *p == '_' || *p == '.' || *p == '-') && n + 1u < osz) {
        out[n++] = *p++;
    }
    out[n] = '\0';
}

static void collect_br_cond_regs(const AudLlvmFunc *fn, AudMap *br_conds,
                                 BrEdge **out_edges, size_t *out_nedges) {
    if (out_edges) *out_edges = NULL;
    if (out_nedges) *out_nedges = 0u;
    if (!fn || !br_conds) return;
    for (size_t bi = 0u; bi < fn->nblocks; bi++) {
        const AudLlvmBlock *blk = &fn->blocks[bi];
        for (size_t ii = 0u; ii < blk->insts.len; ii++) {
            const char *inst = blk->insts.items[ii];
            if (!inst) continue;
            const char *rhs = inst;
            char lhs[64];
            (void)extract_ir_assign(inst, lhs, sizeof(lhs), &rhs);
            if (rhs && aud_starts_with(rhs, "br i1 ")) {
                char cond_tok[64] = {0};
                parse_reg_or_num_token(rhs + 6, cond_tok, sizeof(cond_tok));
                if (cond_tok[0] == '%') {
                    aud_map_set(br_conds, cond_tok, (void *)(uintptr_t)1u);
                    if (out_edges && out_nedges && blk->label) {
                        const char *c1 = strchr(rhs + 6, ',');
                        const char *c2 = c1 ? strchr(c1 + 1, ',') : NULL;
                        if (c1 && c2) {
                            BrEdge e;
                            memset(&e, 0, sizeof(e));
                            size_t fl = strlen(blk->label);
                            if (fl >= sizeof(e.from_label)) fl = sizeof(e.from_label) - 1u;
                            memcpy(e.from_label, blk->label, fl);
                            e.from_label[fl] = '\0';
                            memcpy(e.cond_reg, cond_tok, sizeof(e.cond_reg));
                            parse_label_token(c1 + 1, e.true_label, sizeof(e.true_label));
                            parse_label_token(c2 + 1, e.false_label, sizeof(e.false_label));
                            AUD_APPEND(*out_edges, *out_nedges, e);
                        }
                    }
                }
            }
        }
    }
}

static bool find_phi_branch_cond(const BrEdge *edges, size_t nedges,
                                 const char *lbl1, const char *lbl2,
                                 const char *cur_lbl, char *cond_out, size_t cond_sz,
                                 bool *first_is_true) {
    if (!edges || nedges == 0u || !cur_lbl || !cond_out || !first_is_true) return false;
    for (size_t i = 0u; i < nedges; i++) {
        const BrEdge *e = &edges[i];
        bool match_t = (strcmp(e->true_label, cur_lbl) == 0);
        bool match_f = (strcmp(e->false_label, cur_lbl) == 0);
        if (lbl1 && strcmp(e->from_label, lbl1) == 0 && (match_t || match_f)) {
            size_t cl = strlen(e->cond_reg);
            if (cl >= cond_sz) cl = cond_sz - 1u;
            memcpy(cond_out, e->cond_reg, cl);
            cond_out[cl] = '\0';
            *first_is_true = match_t;
            return true;
        }
        if (lbl2 && strcmp(e->from_label, lbl2) == 0 && (match_t || match_f)) {
            size_t cl = strlen(e->cond_reg);
            if (cl >= cond_sz) cl = cond_sz - 1u;
            memcpy(cond_out, e->cond_reg, cl);
            cond_out[cl] = '\0';
            *first_is_true = !match_t;
            return true;
        }
    }
    return false;
}

static bool parse_phi_incoming(const char *s, char *val_out, size_t vsz, char *lbl_out, size_t lsz) {
    if (vsz > 0u) val_out[0] = '\0';
    if (lsz > 0u) lbl_out[0] = '\0';
    if (!s) return false;
    const char *lb = strchr(s, '[');
    const char *rb = lb ? strchr(lb + 1, ']') : NULL;
    if (!lb || !rb || rb <= lb + 1) return false;
    const char *comma = memchr(lb + 1, ',', (size_t)(rb - lb - 1));
    if (!comma) return false;
    parse_reg_or_num_token(lb + 1, val_out, vsz);
    const char *lp = comma + 1;
    while (lp < rb && isspace((unsigned char)*lp)) lp++;
    if (*lp == '%') lp++;
    size_t n = 0u;
    while (lp < rb && (isalnum((unsigned char)*lp) || *lp == '_' || *lp == '.' || *lp == '-') && n + 1u < lsz) {
        lbl_out[n++] = *lp++;
    }
    lbl_out[n] = '\0';
    return val_out[0] != '\0';
}

static bool parse_direct_int_call(const char *rhs, char *callee_out, size_t callee_sz,
                                  unsigned *ret_w_out, const char **args_start_out) {
    if (!rhs || !callee_out || callee_sz < 2u || !ret_w_out || !args_start_out) return false;
    callee_out[0] = '\0';
    *ret_w_out = 0u;
    *args_start_out = NULL;

    const char *cp = strstr(rhs, "call ");
    if (!cp) return false;
    if (cp != rhs && !isspace((unsigned char)cp[-1])) return false;
    const char *p = cp + 5;
    while (*p && isspace((unsigned char)*p)) p++;

    /* Find '(' after optional attrs, return type, and @callee name */
    const char *lp = strchr(p, '(');
    if (!lp) return false;
    /* Find '@' immediately preceding '(' for direct call; indirect calls use '%' */
    const char *at = lp;
    while (at > p && *at != '@' && *at != '%') at--;
    if (*at != '@') return false;
    const char *ns = at + 1;
    const char *ne = lp;
    while (ne > ns && isspace((unsigned char)ne[-1])) ne--;
    size_t nlen = (size_t)(ne - ns);
    if (nlen == 0u || nlen >= callee_sz) return false;
    /* Reject quoted/intrinsic names */
    if (ns[0] == '"' || strncmp(ns, "llvm.", 5) == 0) return false;
    for (size_t i = 0u; i < nlen; i++) {
        if (isspace((unsigned char)ns[i]) || ns[i] == ',') return false;
    }

    /* Extract integer return width immediately before '@' (skipping attrs like noundef/zeroext/signext/fastcc) */
    unsigned rw = 0u;
    const char *scan = p;
    while (scan < at) {
        while (scan < at && isspace((unsigned char)*scan)) scan++;
        if (scan >= at) break;
        if (*scan == '{' || *scan == '<' || *scan == '[') return false;
        const char *ws = scan;
        while (scan < at && !isspace((unsigned char)*scan)) scan++;
        size_t tlen = (size_t)(scan - ws);
        if (tlen == 4u && strncmp(ws, "void", 4) == 0) return false;
        if (tlen == 3u && strncmp(ws, "ptr", 3) == 0) return false;
        if (tlen >= 2u && ws[0] == 'i' && isdigit((unsigned char)ws[1])) {
            unsigned w = parse_int_width(ws);
            if (w >= 1u && w <= 64u) rw = w;
        }
    }
    if (rw == 0u) return false;

    memcpy(callee_out, ns, nlen);
    callee_out[nlen] = '\0';
    *ret_w_out = rw;
    *args_start_out = lp + 1;
    return true;
}

static bool parse_call_int_arg(const char *arg_str, unsigned *out_w, char *tok_out, size_t tok_sz) {
    if (!arg_str || !out_w || !tok_out || tok_sz < 2u) return false;
    const char *p = arg_str;
    while (*p && isspace((unsigned char)*p)) p++;
    if (*p != 'i' || !isdigit((unsigned char)p[1])) return false;
    unsigned w = parse_int_width(p);
    if (w < 1u || w > 64u) return false;
    while (*p && !isspace((unsigned char)*p)) p++;
    /* Skip parameter attrs like noundef/zeroext/signext and pick last token */
    const char *end = p + strlen(p);
    while (end > p && isspace((unsigned char)end[-1])) end--;
    const char *ls = end;
    while (ls > p && !isspace((unsigned char)ls[-1])) ls--;
    size_t len = (size_t)(end - ls);
    if (len == 0u || len >= tok_sz) return false;
    memcpy(tok_out, ls, len);
    tok_out[len] = '\0';
    *out_w = w;
    return true;
}

static void eval_func_ir_z3(const AudLlvmModule *mod, const AudLlvmFunc *fn,
                            AudZ3 *z, Z3_solver s, RegEnv *env, F2AffEnv *f2env,
                            unsigned depth, unsigned max_depth,
                            size_t *inst_budget, size_t max_insts,
                            size_t *br_constr, uint64_t *inlines_done,
                            Z3_ast *out_last, unsigned *out_last_w,
                            F2Aff64 *out_last_aff, bool *out_has_ret) {
    if (out_has_ret) *out_has_ret = false;
    if (!fn || fn->nblocks == 0u || !inst_budget || *inst_budget >= max_insts) return;

    AudMap br_conds;
    aud_map_init(&br_conds);
    BrEdge *br_edges = NULL;
    size_t nbr_edges = 0u;
    collect_br_cond_regs(fn, &br_conds, &br_edges, &nbr_edges);

    size_t *order = aud_xmalloc(fn->nblocks * sizeof(size_t));
    size_t olen = 0u;
    aud_rpo_order(fn, order, &olen);

    bool basis_assigned = (depth > 0u);
    Z3_ast last_out = NULL;
    unsigned last_w = 64u;
    F2Aff64 last_aff;
    f2_zero_aff(&last_aff, 64u);

    for (size_t oi = 0u; oi < olen && *inst_budget < max_insts; oi++) {
        const AudLlvmBlock *blk = &fn->blocks[order[oi]];
        for (size_t ii = 0u; ii < blk->insts.len && *inst_budget < max_insts; ii++) {
            const char *inst = blk->insts.items[ii];
            char lhs[64];
            const char *rhs = inst;
            bool has_lhs = extract_ir_assign(inst, lhs, sizeof(lhs), &rhs);
            char op[32];
            extract_opcode(rhs, op, sizeof(op));

            if (has_lhs && (strcmp(op, "xor") == 0 || strcmp(op, "add") == 0 ||
                            strcmp(op, "sub") == 0 || strcmp(op, "and") == 0 ||
                            strcmp(op, "or") == 0 || strcmp(op, "mul") == 0 ||
                            strcmp(op, "udiv") == 0 || strcmp(op, "sdiv") == 0 ||
                            strcmp(op, "urem") == 0 || strcmp(op, "srem") == 0 ||
                            strcmp(op, "shl") == 0 || strcmp(op, "lshr") == 0 ||
                            strcmp(op, "ashr") == 0)) {
                unsigned w = 64u;
                char t1[64], t2[64];
                if (parse_binop_operands(rhs, &w, t1, sizeof(t1), t2, sizeof(t2))) {
                    Z3_ast a = env_get_or_mk(z, env, t1, w);
                    Z3_ast b = env_get_or_mk(z, env, t2, w);
                    Z3_ast r = NULL;
                    if (strcmp(op, "xor") == 0) r = Z3_mk_bvxor(z->ctx, a, b);
                    else if (strcmp(op, "add") == 0) r = Z3_mk_bvadd(z->ctx, a, b);
                    else if (strcmp(op, "sub") == 0) r = Z3_mk_bvsub(z->ctx, a, b);
                    else if (strcmp(op, "and") == 0) r = Z3_mk_bvand(z->ctx, a, b);
                    else if (strcmp(op, "or") == 0) r = Z3_mk_bvor(z->ctx, a, b);
                    else if (strcmp(op, "mul") == 0) r = Z3_mk_bvmul(z->ctx, a, b);
                    else if (strcmp(op, "udiv") == 0) r = Z3_mk_bvudiv(z->ctx, a, b);
                    else if (strcmp(op, "sdiv") == 0) r = Z3_mk_bvsdiv(z->ctx, a, b);
                    else if (strcmp(op, "urem") == 0) r = Z3_mk_bvurem(z->ctx, a, b);
                    else if (strcmp(op, "srem") == 0) r = Z3_mk_bvsrem(z->ctx, a, b);
                    else if (strcmp(op, "shl") == 0) r = Z3_mk_bvshl(z->ctx, a, b);
                    else if (strcmp(op, "lshr") == 0) r = Z3_mk_bvlshr(z->ctx, a, b);
                    else if (strcmp(op, "ashr") == 0) r = Z3_mk_bvashr(z->ctx, a, b);
                    if (r) {
                        env_set(env, lhs, r, w);
                        F2Aff64 ra;
                        f2_zero_aff(&ra, w);
                        if (strcmp(op, "xor") == 0) {
                            F2Aff64 aa, ba;
                            f2_get_token(env, f2env, t1, w, &aa);
                            f2_get_token(env, f2env, t2, w, &ba);
                            if (aa.valid && ba.valid) {
                                ra.valid = true;
                                uint64_t mask = f2_mask_w(w);
                                ra.c = (aa.c ^ ba.c) & mask;
                                for (unsigned j = 0u; j < w; j++) {
                                    ra.col[j] = (aa.col[j] ^ ba.col[j]) & mask;
                                }
                            }
                        } else if (strcmp(op, "shl") == 0 || strcmp(op, "lshr") == 0) {
                            uint64_t sh = 0u;
                            if (parse_ir_u64_const(t2, &sh)) {
                                F2Aff64 aa;
                                f2_get_token(env, f2env, t1, w, &aa);
                                if (aa.valid) {
                                    ra.valid = true;
                                    if (sh < (uint64_t)w) {
                                        unsigned sk = (unsigned)sh;
                                        uint64_t mask = f2_mask_w(w);
                                        if (strcmp(op, "shl") == 0) {
                                            ra.c = (aa.c << sk) & mask;
                                            for (unsigned j = 0u; j < w; j++) {
                                                ra.col[j] = (aa.col[j] << sk) & mask;
                                            }
                                        } else {
                                            ra.c = (aa.c >> sk) & mask;
                                            for (unsigned j = 0u; j < w; j++) {
                                                ra.col[j] = (aa.col[j] >> sk) & mask;
                                            }
                                        }
                                    }
                                }
                            }
                        } else if (strcmp(op, "and") == 0 || strcmp(op, "or") == 0) {
                            uint64_t kv = 0u;
                            const char *vtok = NULL;
                            if (parse_ir_u64_const(t2, &kv)) vtok = t1;
                            else if (parse_ir_u64_const(t1, &kv)) vtok = t2;
                            if (vtok) {
                                F2Aff64 aa;
                                f2_get_token(env, f2env, vtok, w, &aa);
                                if (aa.valid) {
                                    ra.valid = true;
                                    uint64_t mask = f2_mask_w(w);
                                    uint64_t km = kv & mask;
                                    if (strcmp(op, "and") == 0) {
                                        ra.c = (aa.c & km) & mask;
                                        for (unsigned j = 0u; j < w; j++) {
                                            ra.col[j] = (aa.col[j] & km) & mask;
                                        }
                                    } else {
                                        ra.c = (aa.c | km) & mask;
                                        for (unsigned j = 0u; j < w; j++) {
                                            ra.col[j] = (aa.col[j] & ~km) & mask;
                                        }
                                    }
                                }
                            }
                        }
                        f2_env_set(env, f2env, lhs, &ra);
                        last_out = r;
                        last_w = w;
                        last_aff = ra;
                        (*inst_budget)++;
                    }
                }
            } else if (has_lhs && strcmp(op, "icmp") == 0) {
                char pred[16] = {0};
                const char *p = rhs + 4;
                while (*p && isspace((unsigned char)*p)) p++;
                parse_reg_or_num_token(p, pred, sizeof(pred));
                while (*p && !isspace((unsigned char)*p)) p++;
                while (*p && isspace((unsigned char)*p)) p++;
                unsigned w = parse_int_width(p);
                while (*p && !isspace((unsigned char)*p)) p++;
                const char *comma = strchr(p, ',');
                if (comma && pred[0]) {
                    char t1[64], t2[64];
                    parse_reg_or_num_token(p, t1, sizeof(t1));
                    parse_reg_or_num_token(comma + 1, t2, sizeof(t2));
                    Z3_ast a = env_get_or_mk(z, env, t1, w);
                    Z3_ast b = env_get_or_mk(z, env, t2, w);
                    Z3_ast c = NULL;
                    if (strcmp(pred, "eq") == 0) c = Z3_mk_eq(z->ctx, a, b);
                    else if (strcmp(pred, "ne") == 0) c = Z3_mk_not(z->ctx, Z3_mk_eq(z->ctx, a, b));
                    else if (strcmp(pred, "ult") == 0) c = Z3_mk_bvult(z->ctx, a, b);
                    else if (strcmp(pred, "ule") == 0) c = Z3_mk_bvule(z->ctx, a, b);
                    else if (strcmp(pred, "ugt") == 0) c = Z3_mk_bvugt(z->ctx, a, b);
                    else if (strcmp(pred, "uge") == 0) c = Z3_mk_bvuge(z->ctx, a, b);
                    else if (strcmp(pred, "slt") == 0) c = Z3_mk_bvslt(z->ctx, a, b);
                    else if (strcmp(pred, "sle") == 0) c = Z3_mk_bvsle(z->ctx, a, b);
                    else if (strcmp(pred, "sgt") == 0) c = Z3_mk_bvsgt(z->ctx, a, b);
                    else if (strcmp(pred, "sge") == 0) c = Z3_mk_bvsge(z->ctx, a, b);
                    if (c) {
                        Z3_ast bv1 = Z3_mk_ite(z->ctx, c, aud_z3_bv_u64(z, 1u, 1u), aud_z3_bv_u64(z, 0u, 1u));
                        env_set(env, lhs, bv1, 1u);
                        if (aud_map_has(&br_conds, lhs) && br_constr && *br_constr < AUD_PHASE_MAX_Z3_BRANCH_CONSTR) {
                            /* Track conditional branch count for F2-Gauss eligibility without
                             * globally asserting mutually-exclusive diamond br i1 guards. */
                            (*br_constr)++;
                        }
                        (*inst_budget)++;
                    }
                }
            } else if (has_lhs && strcmp(op, "phi") == 0) {
                const char *p = rhs + 3;
                while (*p && isspace((unsigned char)*p)) p++;
                if (*p == 'i') {
                    unsigned w = parse_int_width(p);
                    if (w >= 1u && w <= 64u) {
                        while (*p && !isspace((unsigned char)*p)) p++;
                        AudStrVec parts;
                        aud_sv_init(&parts);
                        aud_split_top_commas(p, &parts);
                        Z3_ast r = NULL;
                        if (parts.len >= 2u) {
                            char v1[64], l1[64], v2[64], l2[64];
                            bool ok1 = parse_phi_incoming(parts.items[0], v1, sizeof(v1), l1, sizeof(l1));
                            bool ok2 = parse_phi_incoming(parts.items[1], v2, sizeof(v2), l2, sizeof(l2));
                            if (ok1 && ok2) {
                                Z3_ast a1 = env_get_or_mk(z, env, v1, w);
                                Z3_ast a2 = env_get_or_mk(z, env, v2, w);
                                char creg[64] = {0};
                                bool first_t = true;
                                if (find_phi_branch_cond(br_edges, nbr_edges, l1, l2, blk->label,
                                                         creg, sizeof(creg), &first_t)) {
                                    Z3_ast cv = env_get_or_mk(z, env, creg, 1u);
                                    Z3_ast cond = Z3_mk_eq(z->ctx, cv, aud_z3_bv_u64(z, 1u, 1u));
                                    r = Z3_mk_ite(z->ctx, cond, first_t ? a1 : a2, first_t ? a2 : a1);
                                } else {
                                    char sym_name[96];
                                    snprintf(sym_name, sizeof(sym_name), "__phi_%s", lhs + (lhs[0] == '%' ? 1 : 0));
                                    Z3_ast sel = aud_z3_bv_const(z, sym_name, 1u);
                                    Z3_ast cond = Z3_mk_eq(z->ctx, sel, aud_z3_bv_u64(z, 1u, 1u));
                                    r = Z3_mk_ite(z->ctx, cond, a1, a2);
                                }
                            }
                        } else if (parts.len == 1u) {
                            char v1[64], l1[64];
                            if (parse_phi_incoming(parts.items[0], v1, sizeof(v1), l1, sizeof(l1))) {
                                r = env_get_or_mk(z, env, v1, w);
                            }
                        }
                        if (r) {
                            env_set(env, lhs, r, w);
                            F2Aff64 inv;
                            f2_zero_aff(&inv, w);
                            f2_env_set(env, f2env, lhs, &inv);
                            last_out = r;
                            last_w = w;
                            last_aff = inv;
                            (*inst_budget)++;
                        }
                        aud_sv_free(&parts);
                    }
                }
            } else if (has_lhs && strcmp(op, "select") == 0) {
                AudStrVec parts;
                aud_sv_init(&parts);
                aud_split_top_commas(rhs, &parts);
                if (parts.len >= 3u) {
                    const char *p0 = strstr(parts.items[0], "i1 ");
                    char ct[64] = {0}, tv[64] = {0}, fv[64] = {0};
                    if (p0) parse_reg_or_num_token(p0 + 3, ct, sizeof(ct));
                    unsigned w = parse_int_width(parts.items[1]);
                    const char *sp1 = strrchr(parts.items[1], ' ');
                    const char *sp2 = strrchr(parts.items[2], ' ');
                    parse_reg_or_num_token(sp1 ? sp1 + 1 : parts.items[1], tv, sizeof(tv));
                    parse_reg_or_num_token(sp2 ? sp2 + 1 : parts.items[2], fv, sizeof(fv));
                    if (ct[0] && tv[0] && fv[0]) {
                        Z3_ast cv = env_get_or_mk(z, env, ct, 1u);
                        Z3_ast cond = Z3_mk_eq(z->ctx, cv, aud_z3_bv_u64(z, 1u, 1u));
                        Z3_ast r = Z3_mk_ite(z->ctx, cond,
                                             env_get_or_mk(z, env, tv, w),
                                             env_get_or_mk(z, env, fv, w));
                        env_set(env, lhs, r, w);
                        F2Aff64 inv;
                        f2_zero_aff(&inv, w);
                        f2_env_set(env, f2env, lhs, &inv);
                        last_out = r;
                        last_w = w;
                        last_aff = inv;
                        (*inst_budget)++;
                    }
                }
                aud_sv_free(&parts);
            } else if (has_lhs && depth < max_depth && mod &&
                       (strcmp(op, "call") == 0 || strcmp(op, "tail") == 0 ||
                        strcmp(op, "notail") == 0 || strcmp(op, "musttail") == 0)) {
                char callee_name[128];
                unsigned ret_w = 0u;
                const char *args_start = NULL;
                if (parse_direct_int_call(rhs, callee_name, sizeof(callee_name), &ret_w, &args_start)) {
                    const AudLlvmFunc *callee = find_llvm_func(mod, callee_name);
                    if (callee && callee != fn && args_start) {
                        const char *rp = strchr(args_start, ')');
                        if (rp && rp >= args_start) {
                            size_t alen = (size_t)(rp - args_start);
                            char *abuf = aud_xmalloc(alen + 1u);
                            memcpy(abuf, args_start, alen);
                            abuf[alen] = '\0';
                            AudStrVec args;
                            aud_sv_init(&args);
                            if (alen > 0u) aud_split_top_commas(abuf, &args);
                            free(abuf);

                            RegEnv *cenv = aud_xcalloc(1u, sizeof(RegEnv));
                            F2AffEnv *cf2 = aud_xcalloc(1u, sizeof(F2AffEnv));
                            size_t np = (callee->nparams < args.len) ? callee->nparams : args.len;
                            for (size_t pi = 0u; pi < np; pi++) {
                                if (!callee->params[pi].reg || !callee->params[pi].has_int_width) continue;
                                unsigned aw = 0u;
                                char atok[64];
                                if (parse_call_int_arg(args.items[pi], &aw, atok, sizeof(atok))) {
                                    Z3_ast aast = env_get_or_mk(z, env, atok, callee->params[pi].int_width);
                                    env_set(cenv, callee->params[pi].reg, aast, callee->params[pi].int_width);
                                    F2Aff64 aaff;
                                    f2_get_token(env, f2env, atok, callee->params[pi].int_width, &aaff);
                                    f2_env_set(cenv, cf2, callee->params[pi].reg, &aaff);
                                }
                            }
                            aud_sv_free(&args);

                            if (inlines_done) (*inlines_done)++;
                            Z3_ast cret = NULL;
                            unsigned cret_w = ret_w;
                            F2Aff64 cret_aff;
                            f2_zero_aff(&cret_aff, ret_w);
                            bool chas_ret = false;
                            eval_func_ir_z3(mod, callee, z, s, cenv, cf2,
                                            depth + 1u, max_depth, inst_budget, max_insts,
                                            br_constr, inlines_done,
                                            &cret, &cret_w, &cret_aff, &chas_ret);
                            if (chas_ret && cret) {
                                Z3_ast bound = cret;
                                if (cret_w < ret_w) {
                                    bound = Z3_mk_zero_ext(z->ctx, ret_w - cret_w, cret);
                                } else if (cret_w > ret_w) {
                                    bound = Z3_mk_extract(z->ctx, ret_w - 1u, 0u, cret);
                                }
                                env_set(env, lhs, bound, ret_w);
                                f2_resize_aff(&cret_aff, ret_w);
                                f2_env_set(env, f2env, lhs, &cret_aff);
                                last_out = bound;
                                last_w = ret_w;
                                last_aff = cret_aff;
                            }
                            free(cf2);
                            free(cenv);
                        }
                    }
                }
            } else if (has_lhs && strcmp(op, "load") == 0 && !basis_assigned) {
                const char *p = rhs + 4;
                while (*p && isspace((unsigned char)*p)) p++;
                if (*p == 'i') {
                    unsigned w = parse_int_width(p);
                    if (w >= 1u && w <= 64u) {
                        Z3_ast lv = aud_z3_bv_const(z, lhs, w);
                        env_set(env, lhs, lv, w);
                        F2Aff64 pa;
                        f2_id_aff(&pa, w);
                        f2_env_set(env, f2env, lhs, &pa);
                        basis_assigned = true;
                        last_out = lv;
                        last_w = w;
                        last_aff = pa;
                    }
                }
            } else if (strcmp(op, "ret") == 0 && !aud_starts_with(rhs, "ret void")) {
                const char *p = rhs + 3;
                while (*p && isspace((unsigned char)*p)) p++;
                if (*p == 'i') {
                    unsigned w = parse_int_width(p);
                    while (*p && !isspace((unsigned char)*p)) p++;
                    char rt[64] = {0};
                    parse_reg_or_num_token(p, rt, sizeof(rt));
                    if (rt[0]) {
                        last_out = env_get_or_mk(z, env, rt, w);
                        last_w = w;
                        f2_get_token(env, f2env, rt, w, &last_aff);
                        if (out_has_ret) *out_has_ret = true;
                    }
                }
            }
        }
    }

    free(order);
    free(br_edges);
    aud_map_free(&br_conds, NULL);
    if (out_last) *out_last = last_out;
    if (out_last_w) *out_last_w = last_w;
    if (out_last_aff) *out_last_aff = last_aff;
}

static void probe_func_z3(const AudLlvmModule *mod, const AudLlvmFunc *fn,
                          unsigned timeout_ms, unsigned interproc_depth, IrStats *st,
                          uint64_t *out_conf, uint64_t *out_alg_conf,
                          uint64_t *out_dec, uint64_t *out_unk,
                          uint64_t *out_inlines, bool *out_gauss_solved) {
    if (out_conf) *out_conf = 0u;
    if (out_alg_conf) *out_alg_conf = 0u;
    if (out_dec) *out_dec = 0u;
    if (out_unk) *out_unk = 0u;
    if (out_inlines) *out_inlines = 0u;
    if (out_gauss_solved) *out_gauss_solved = false;
    if (!fn || fn->nblocks == 0u) return;

    AudZ3 z;
    aud_z3_init(&z);
    Z3_solver s = aud_z3_solver(&z, "QF_BV", timeout_ms ? timeout_ms : AUD_PHASE_DEFAULT_TIMEOUT_MS);
    RegEnv *env = aud_xcalloc(1u, sizeof(RegEnv));
    F2AffEnv *f2env = aud_xcalloc(1u, sizeof(F2AffEnv));

    bool basis_assigned = false;
    for (size_t pi = 0u; pi < fn->nparams; pi++) {
        if (!fn->params[pi].reg || !fn->params[pi].has_int_width) continue;
        unsigned w = fn->params[pi].int_width;
        if (w < 1u) w = 1u;
        if (w > 64u) w = 64u;
        env_set(env, fn->params[pi].reg, aud_z3_bv_const(&z, fn->params[pi].reg, w), w);
        F2Aff64 pa;
        if (!basis_assigned) {
            f2_id_aff(&pa, w);
            basis_assigned = true;
        } else {
            f2_zero_aff(&pa, w);
        }
        f2_env_set(env, f2env, fn->params[pi].reg, &pa);
    }

    Z3_ast last_out = NULL;
    unsigned last_w = 64u;
    F2Aff64 last_aff;
    f2_zero_aff(&last_aff, 64u);
    size_t inst_budget = 0u;
    size_t max_insts = AUD_PHASE_MAX_Z3_INSTS_PER_FN * (size_t)(1u + interproc_depth);
    size_t br_constr = 0u;
    uint64_t inlines_done = 0u;

    eval_func_ir_z3(mod, fn, &z, s, env, f2env, 0u, interproc_depth,
                    &inst_budget, max_insts, &br_constr, &inlines_done,
                    &last_out, &last_w, &last_aff, NULL);

    uint64_t target = UINT64_C(0xA5A5A5A55A5A5A5A);
    if (last_out) {
        /* Probe target preimage satisfiability to expose algebraic/branching conflict load */
        if (last_w < 64u) {
            uint64_t mask = (last_w == 0u) ? 0u : ((UINT64_C(1) << last_w) - UINT64_C(1));
            target &= mask;
        }
        aud_z3_assert(&z, s, Z3_mk_eq(z.ctx, last_out, aud_z3_bv_u64(&z, target, last_w)));
    }

    AudZ3Status res = aud_z3_check(&z, s);
    uint64_t conf = 0u, dec = 0u;
    read_z3_stats(&z, s, &conf, &dec);
    uint64_t unk = (res == AUD_Z3_UNKNOWN) ? 1u : 0u;

    bool gauss_ok = false;
    if (last_out && last_aff.valid && br_constr == 0u) {
        bool gsat = false;
        uint64_t gsol = 0u;
        if (f2_gauss_solve_64(&last_aff, target, &gsat, &gsol)) {
            gauss_ok = true;
        }
    }
    uint64_t alg_conf = gauss_ok ? 0u : conf;
    if (out_conf) *out_conf = conf;
    if (out_alg_conf) *out_alg_conf = alg_conf;
    if (out_dec) *out_dec = dec;
    if (out_unk) *out_unk = unk;
    if (out_inlines) *out_inlines = inlines_done;
    if (out_gauss_solved) *out_gauss_solved = gauss_ok;
    st->z3_probes++;
    st->z3_conflicts += conf;
    st->alg_conflicts += alg_conf;
    st->interproc_inlines += inlines_done;
    if (gauss_ok) {
        st->gauss_solved++;
        st->cdcl_blindspot_conflicts += conf;
    }
    st->z3_decisions += dec;
    if (res == AUD_Z3_UNSAT) st->z3_unsat++;
    else if (res == AUD_Z3_UNKNOWN) st->z3_unknown++;

    free(f2env);
    free(env);
    aud_z3_solver_free(&z, s);
    aud_z3_free(&z);
}

/* ---- Analyze parsed LLVM Module ---- */

static int cmp_z3_cand_mu_asc(const void *a, const void *b) {
    const Z3Cand *ca = (const Z3Cand *)a;
    const Z3Cand *cb = (const Z3Cand *)b;
    if (ca->mu < cb->mu) return -1;
    if (ca->mu > cb->mu) return 1;
    if (ca->betti1 < cb->betti1) return -1;
    if (ca->betti1 > cb->betti1) return 1;
    if (ca->nl_ops < cb->nl_ops) return -1;
    if (ca->nl_ops > cb->nl_ops) return 1;
    return 0;
}

static void analyze_llvm_module(const AudLlvmModule *mod, const char *repo_label,
                                unsigned timeout_ms, unsigned interproc_depth,
                                size_t max_probes_this_mod,
                                size_t *z3_budget_left, IrStats *out,
                                FnSample **out_fns, size_t *out_nfns) {
    if (!mod) return;
    Z3Cand *cands = NULL;
    size_t ncands = 0u;

    for (size_t fi = 0u; fi < mod->nfuncs; fi++) {
        const AudLlvmFunc *fn = &mod->funcs[fi];
        if (fn->func_is_system) continue;
        if (fn->nblocks == 0u) continue;
        out->funcs++;

        uint64_t fn_lin = 0u, fn_carry = 0u, fn_mask = 0u, fn_alg_nl = 0u, fn_ctrl_nl = 0u;
        AudMap dyn_geps;
        aud_map_init(&dyn_geps);

        for (size_t bi = 0u; bi < fn->nblocks; bi++) {
            const AudLlvmBlock *blk = &fn->blocks[bi];
            for (size_t ii = 0u; ii < blk->insts.len; ii++) {
                const char *inst = blk->insts.items[ii];
                char lhs[64];
                const char *rhs = inst;
                bool has_lhs = extract_ir_assign(inst, lhs, sizeof(lhs), &rhs);
                char op[32];
                extract_opcode(rhs, op, sizeof(op));

                if (strcmp(op, "xor") == 0) {
                    fn_lin++;
                } else if (strcmp(op, "add") == 0 || strcmp(op, "sub") == 0) {
                    fn_lin++;
                    fn_carry++;
                } else if (strcmp(op, "shl") == 0 || strcmp(op, "lshr") == 0 || strcmp(op, "ashr") == 0) {
                    if (shift_has_const_amount(rhs)) fn_lin++;
                    else fn_alg_nl++;
                } else if (strcmp(op, "getelementptr") == 0) {
                    if (gep_has_dynamic_index(rhs)) {
                        fn_ctrl_nl++;
                        if (has_lhs) aud_map_set(&dyn_geps, lhs, (void *)(uintptr_t)1u);
                    } else {
                        fn_lin++;
                    }
                } else if (strcmp(op, "and") == 0 || strcmp(op, "or") == 0) {
                    if (binop_both_nonconst(rhs)) {
                        fn_alg_nl++;
                    } else {
                        /* True carry-free F2 constant bitmask: MC=0 linear projection */
                        fn_lin++;
                        fn_mask++;
                    }
                } else if (strcmp(op, "mul") == 0 || strcmp(op, "udiv") == 0 ||
                           strcmp(op, "sdiv") == 0 || strcmp(op, "urem") == 0 ||
                           strcmp(op, "srem") == 0) {
                    /* Carry-propagating arithmetic couples bits over F2 (even with non-pow2 constants) */
                    fn_alg_nl++;
                } else if (strcmp(op, "icmp") == 0 || strcmp(op, "select") == 0 ||
                           strcmp(op, "switch") == 0) {
                    fn_ctrl_nl++;
                } else if (strcmp(op, "br") == 0) {
                    if (aud_starts_with(rhs, "br i1 ")) fn_ctrl_nl++;
                } else if (strcmp(op, "load") == 0) {
                    char ptr_reg[64];
                    if (parse_load_ptr_reg(rhs, ptr_reg, sizeof(ptr_reg)) &&
                        aud_map_has(&dyn_geps, ptr_reg)) {
                        fn_alg_nl++;
                    }
                }
            }
        }
        aud_map_free(&dyn_geps, NULL);

        uint64_t fn_nl = fn_alg_nl + fn_ctrl_nl;
        uint64_t fn_b1 = compute_cfg_betti1(fn);
        out->linear_ops += fn_lin;
        out->carry_ops += fn_carry;
        out->mask_ops += fn_mask;
        out->alg_nl_ops += fn_alg_nl;
        out->ctrl_nl_ops += fn_ctrl_nl;
        out->nonlinear_ops += fn_nl;
        out->betti1 += fn_b1;

        uint64_t tot = fn_lin + fn_nl;
        if (tot >= AUD_PHASE_MIN_FN_OPS && z3_budget_left && *z3_budget_left > 0u) {
            Z3Cand c = {
                .name = fn->name ? fn->name : "anon",
                .lin_ops = fn_lin,
                .carry_ops = fn_carry,
                .mask_ops = fn_mask,
                .alg_nl_ops = fn_alg_nl,
                .ctrl_nl_ops = fn_ctrl_nl,
                .nl_ops = fn_nl,
                .mu = (double)fn_nl / (double)tot,
                .mu_alg = (double)fn_alg_nl / (double)tot,
                .mu_carry_alg = (double)(fn_alg_nl + fn_carry) / (double)tot,
                .betti1 = fn_b1,
                .fn = fn
            };
            AUD_APPEND(cands, ncands, c);
        }
    }

    if (cands && ncands > 1u) qsort(cands, ncands, sizeof(Z3Cand), cmp_z3_cand_mu_asc);
    if (cands && ncands > 0u && z3_budget_left && *z3_budget_left > 0u) {
        size_t cap = *z3_budget_left;
        if (max_probes_this_mod > 0u && max_probes_this_mod < cap) cap = max_probes_this_mod;
        size_t k = (ncands < cap) ? ncands : cap;
        for (size_t i = 0u; i < k; i++) {
            size_t idx = (k > 1u) ? ((i * (ncands - 1u)) / (k - 1u)) : (ncands / 2u);
            const Z3Cand *cand = &cands[idx];
            uint64_t fconf = 0u, falg = 0u, fdec = 0u, funk = 0u, finlines = 0u;
            bool fgauss = false;
            probe_func_z3(mod, cand->fn, timeout_ms, interproc_depth, out,
                          &fconf, &falg, &fdec, &funk, &finlines, &fgauss);
            (*z3_budget_left)--;
            if (out_fns && out_nfns) {
                FnSample fs;
                memset(&fs, 0, sizeof(fs));
                fs.repo = aud_xstrdup(repo_label ? repo_label : "");
                fs.fn_name = aud_xstrdup(cand->name ? cand->name : "anon");
                fs.linear_ops = cand->lin_ops;
                fs.carry_ops = cand->carry_ops;
                fs.mask_ops = cand->mask_ops;
                fs.alg_nl_ops = cand->alg_nl_ops;
                fs.ctrl_nl_ops = cand->ctrl_nl_ops;
                fs.nonlinear_ops = cand->nl_ops;
                fs.mu = cand->mu;
                fs.mu_alg = cand->mu_alg;
                fs.mu_carry_alg = cand->mu_carry_alg;
                fs.rho_ir = compute_fn_ir_rho(cand->fn);
                fs.betti1 = cand->betti1;
                fs.z3_conflicts = fconf;
                fs.alg_conflicts = falg;
                fs.z3_decisions = fdec;
                fs.z3_unknown = funk;
                fs.interproc_inlines = finlines;
                fs.gauss_solved = fgauss;
                copy_phase_label(fs.phase_class,
                                 classify_phase_vals(1u, cand->lin_ops + cand->nl_ops,
                                                     cand->mu, cand->betti1, falg, funk));
                AUD_APPEND(*out_fns, *out_nfns, fs);
            }
        }
    }
    free(cands);
}

/* ---- AST / Token Fallback (for .h headers or TUs that fail standalone compile) ---- */

static bool is_c_kw_at(const char *s, size_t len, size_t pos, const char *kw) {
    size_t kl = strlen(kw);
    if (pos + kl > len) return false;
    if (memcmp(s + pos, kw, kl) != 0) return false;
    if (pos > 0u && (isalnum((unsigned char)s[pos - 1u]) || s[pos - 1u] == '_')) return false;
    if (pos + kl < len && (isalnum((unsigned char)s[pos + kl]) || s[pos + kl] == '_')) return false;
    return true;
}

static void analyze_c_ast_fallback(const char *src, IrStats *out) {
    if (!src || !*src) return;
    char *stripped = aud_strip_c_comments_and_strings(src, false);
    if (!stripped) return;
    size_t n = strlen(stripped);
    bool at_line_start = true;
    bool in_pp = false;

    for (size_t i = 0u; i < n; i++) {
        char c = stripped[i];
        char nxt = (i + 1u < n) ? stripped[i + 1u] : '\0';
        char prev = (i > 0u) ? stripped[i - 1u] : '\0';

        if (c == '\n') {
            if (prev != '\\') in_pp = false;
            at_line_start = true;
            continue;
        }
        if (at_line_start && isspace((unsigned char)c)) continue;
        if (at_line_start && c == '#') { in_pp = true; at_line_start = false; continue; }
        at_line_start = false;
        if (in_pp) continue;

        /* Identifiers / keywords */
        if (isalpha((unsigned char)c) || c == '_') {
            if (is_c_kw_at(stripped, n, i, "if") ||
                is_c_kw_at(stripped, n, i, "switch") ||
                is_c_kw_at(stripped, n, i, "case")) {
                out->nonlinear_ops++;
                out->betti1++;
            } else if (is_c_kw_at(stripped, n, i, "for") ||
                       is_c_kw_at(stripped, n, i, "while")) {
                out->betti1++;
            }
            while (i + 1u < n && (isalnum((unsigned char)stripped[i + 1u]) || stripped[i + 1u] == '_')) i++;
            continue;
        }

        /* Multi-char operators */
        if (c == '^' && nxt == '=') { out->linear_ops++; i++; continue; }
        if (c == '+' && (nxt == '+' || nxt == '=')) { out->linear_ops++; i++; continue; }
        if (c == '-' && (nxt == '-' || nxt == '=')) { out->linear_ops++; i++; continue; }
        if (c == '-' && nxt == '>') { i++; continue; }
        if ((c == '<' && nxt == '<') || (c == '>' && nxt == '>')) {
            size_t j = i + 2u;
            if (j < n && stripped[j] == '=') j++;
            while (j < n && isspace((unsigned char)stripped[j])) j++;
            if (j < n && isdigit((unsigned char)stripped[j])) out->linear_ops++;
            else out->nonlinear_ops++;
            i += (j > i + 2u && stripped[i + 2u] == '=') ? 2u : 1u;
            continue;
        }
        if ((c == '&' && nxt == '&') || (c == '|' && nxt == '|')) {
            out->nonlinear_ops++;
            out->betti1++;
            i++;
            continue;
        }
        if ((c == '=' && nxt == '=') || (c == '!' && nxt == '=') ||
            (c == '<' && nxt == '=') || (c == '>' && nxt == '=')) {
            out->nonlinear_ops++;
            i++;
            continue;
        }
        if ((c == '&' || c == '|' || c == '*' || c == '/' || c == '%') && nxt == '=') {
            out->nonlinear_ops++;
            i++;
            continue;
        }

        /* Single-char operators */
        if (c == '^' || c == '+' || c == '-') { out->linear_ops++; continue; }
        if (c == '&' || c == '|') { out->nonlinear_ops++; continue; }
        if (c == '/' || c == '%') { out->nonlinear_ops++; continue; }
        if (c == '?') { out->nonlinear_ops++; out->betti1++; continue; }
        if (c == '<' || c == '>') { out->nonlinear_ops++; continue; }
        if (c == '[') {
            size_t k = i + 1u;
            while (k < n && isspace((unsigned char)stripped[k])) k++;
            if (k < n && stripped[k] != ']' && !isdigit((unsigned char)stripped[k])) {
                out->nonlinear_ops++;
            }
            continue;
        }
        if (c == '*') {
            /* Heuristic: count binary multiplication when preceded by value token */
            size_t b = i;
            while (b > 0u && isspace((unsigned char)stripped[b - 1u])) b--;
            char bp = (b > 0u) ? stripped[b - 1u] : '\0';
            if (isalnum((unsigned char)bp) || bp == '_' || bp == ')' || bp == ']') {
                out->nonlinear_ops++;
            }
        }
    }

    free(stripped);
}

/* ---- Analyze single buffer (public helper used by tests) ---- */

static size_t detect_phase_workers(void) {
    long n = sysconf(_SC_NPROCESSORS_ONLN);
    if (n < 1) return 4u;
    if (n > 16) return 16u;
    return (size_t)n;
}

static const char *row_provenance(const PhaseRow *r) {
    if (r->llvm_compiled > 0u && r->ast_fallback == 0u) {
        if (r->gauss_solved > 0u && r->alg_conflicts == 0u) return "f2_gauss_exact";
        return "llvm_z3_exact";
    }
    if (r->llvm_compiled > 0u && r->ast_fallback > 0u) return "llvm_plus_ast_heuristic";
    if (r->ast_fallback > 0u) return "ast_heuristic";
    return "none";
}

static AudJson *row_to_json(const PhaseRow *r) {
    AudJson *o = aud_jobj();
    aud_jobj_set(o, "label", aud_jstr(r->label ? r->label : ""));
    aud_jobj_set(o, "provenance", aud_jstr(row_provenance(r)));
    aud_jobj_set(o, "files_scanned", aud_jint((int64_t)r->files_scanned));
    aud_jobj_set(o, "raw_bytes", aud_jint((int64_t)r->raw_bytes));
    aud_jobj_set(o, "pod_floor_bytes", aud_jint((int64_t)r->pod_floor_bytes));
    aud_jobj_set(o, "rho_alpha", aud_jdbl(r->rho_alpha));
    aud_jobj_set(o, "redundancy_pct", aud_jdbl((1.0 - r->rho_alpha) * 100.0));
    aud_jobj_set(o, "linear_ops", aud_jint((int64_t)r->linear_ops));
    aud_jobj_set(o, "carry_ops", aud_jint((int64_t)r->carry_ops));
    aud_jobj_set(o, "mask_ops", aud_jint((int64_t)r->mask_ops));
    aud_jobj_set(o, "alg_nl_ops", aud_jint((int64_t)r->alg_nl_ops));
    aud_jobj_set(o, "ctrl_nl_ops", aud_jint((int64_t)r->ctrl_nl_ops));
    aud_jobj_set(o, "nonlinear_ops", aud_jint((int64_t)r->nonlinear_ops));
    aud_jobj_set(o, "total_ops", aud_jint((int64_t)r->total_ops));
    aud_jobj_set(o, "mu", aud_jdbl(r->mu));
    aud_jobj_set(o, "mu_alg", aud_jdbl(r->mu_alg));
    aud_jobj_set(o, "mu_carry_alg", aud_jdbl(r->mu_carry_alg));
    aud_jobj_set(o, "betti1", aud_jint((int64_t)r->betti1));
    aud_jobj_set(o, "mu_betti1", aud_jdbl(r->mu * (double)r->betti1));
    aud_jobj_set(o, "z3_conflicts", aud_jint((int64_t)r->z3_conflicts));
    aud_jobj_set(o, "alg_conflicts", aud_jint((int64_t)r->alg_conflicts));
    aud_jobj_set(o, "cdcl_blindspot_conflicts", aud_jint((int64_t)r->cdcl_blindspot_conflicts));
    aud_jobj_set(o, "gauss_solved", aud_jint((int64_t)r->gauss_solved));
    aud_jobj_set(o, "z3_decisions", aud_jint((int64_t)r->z3_decisions));
    aud_jobj_set(o, "z3_probes", aud_jint((int64_t)r->z3_probes));
    aud_jobj_set(o, "z3_unsat", aud_jint((int64_t)r->z3_unsat));
    aud_jobj_set(o, "z3_unknown", aud_jint((int64_t)r->z3_unknown));
    aud_jobj_set(o, "interproc_inlines", aud_jint((int64_t)r->interproc_inlines));
    aud_jobj_set(o, "llvm_compiled", aud_jint((int64_t)r->llvm_compiled));
    aud_jobj_set(o, "ast_fallback", aud_jint((int64_t)r->ast_fallback));
    aud_jobj_set(o, "functions_analyzed", aud_jint((int64_t)r->functions_analyzed));
    aud_jobj_set(o, "phase_class", aud_jstr(r->phase_class));
    return o;
}

static void make_temp_path(char *out, size_t osz, const char *suffix) {
    char tmpl[] = "/tmp/aud_phase_XXXXXX";
    int fd = mkstemp(tmpl);
    if (fd >= 0) close(fd);
    unlink(tmpl);
    snprintf(out, osz, "%s%s", tmpl, suffix ? suffix : "");
}

AudJson *aud_phase_analyze_buf(const char *src, const char *display_name, unsigned z3_timeout_ms) {
    PhaseRow r;
    memset(&r, 0, sizeof(r));
    r.label = aud_xstrdup(display_name ? display_name : "snippet.c");
    r.files_scanned = 1u;

    size_t len = src ? strlen(src) : 0u;
    if (len > 0u) {
        size_t slen = 0u;
        char *clean = strip_c_for_mdl_copy(src, len, &slen);
        if (clean && slen > 0u) {
            const uint8_t *bufs[1] = { (const uint8_t *)clean };
            size_t lens[1] = { slen };
            compute_alpha_mdl_batch(bufs, lens, 1u, &r.raw_bytes, &r.pod_floor_bytes, &r.rho_alpha);
        }
        free(clean);
    }

    char tmp_c[128], tmp_ll[128];
    make_temp_path(tmp_c, sizeof(tmp_c), ".c");
    make_temp_path(tmp_ll, sizeof(tmp_ll), ".ll");

    IrStats st;
    memset(&st, 0, sizeof(st));
    bool compiled = false;

    if (len > 0u && aud_write_file(tmp_c, src, len)) {
        char *clang = aud_find_clang(false);
        char *err = NULL;
        char *ir = aud_compile_unit_to_ir(clang, NULL, tmp_c, NULL, NULL, NULL, "-O1", tmp_ll, &err);
        free(err);
        free(clang);
        if (ir) {
            AudLlvmModule *mod = aud_parse_ir_module(ir, NULL);
            free(ir);
            if (mod) {
                size_t budget = 8u;
                analyze_llvm_module(mod, r.label,
                                    z3_timeout_ms ? z3_timeout_ms : AUD_PHASE_DEFAULT_TIMEOUT_MS,
                                    0u, budget, &budget, &st, &r.fns, &r.nfns);
                aud_llvm_module_free(mod);
                compiled = true;
                r.llvm_compiled = 1u;
            }
        }
    }
    unlink(tmp_c);
    unlink(tmp_ll);

    if (!compiled && len > 0u) {
        analyze_c_ast_fallback(src, &st);
        r.ast_fallback = 1u;
    }

    r.linear_ops = st.linear_ops;
    r.carry_ops = st.carry_ops;
    r.mask_ops = st.mask_ops;
    r.alg_nl_ops = st.alg_nl_ops;
    r.ctrl_nl_ops = st.ctrl_nl_ops;
    r.nonlinear_ops = st.nonlinear_ops;
    r.total_ops = st.linear_ops + st.nonlinear_ops;
    r.mu = (r.total_ops > 0u) ? ((double)r.nonlinear_ops / (double)r.total_ops) : 0.0;
    r.mu_alg = (r.total_ops > 0u) ? ((double)r.alg_nl_ops / (double)r.total_ops) : 0.0;
    r.mu_carry_alg = (r.total_ops > 0u) ? ((double)(r.alg_nl_ops + r.carry_ops) / (double)r.total_ops) : 0.0;
    r.betti1 = st.betti1;
    r.functions_analyzed = st.funcs;
    r.z3_conflicts = st.z3_conflicts;
    r.alg_conflicts = st.alg_conflicts;
    r.cdcl_blindspot_conflicts = st.cdcl_blindspot_conflicts;
    r.gauss_solved = st.gauss_solved;
    r.z3_decisions = st.z3_decisions;
    r.z3_probes = st.z3_probes;
    r.z3_unsat = st.z3_unsat;
    r.z3_unknown = st.z3_unknown;
    r.interproc_inlines = st.interproc_inlines;
    set_phase_class(&r);

    AudJson *res = row_to_json(&r);
    for (size_t i = 0u; i < r.nfns; i++) {
        free(r.fns[i].repo);
        free(r.fns[i].fn_name);
    }
    free(r.fns);
    free(r.label);
    return res;
}

/* ---- Synthetic H^1 != 0 frustrated 3-cycle plant ---- */

AudJson *aud_phase_check_h1_cycle3(unsigned timeout_ms) {
    AudZ3 z;
    aud_z3_init(&z);
    unsigned tmo = timeout_ms ? timeout_ms : 200u;

    /* 3 variables over Z/2Z with edges: x0^x1=1, x1^x2=1, x2^x0=1 (locally SAT, globally UNSAT) */
    Z3_ast x[3];
    x[0] = aud_z3_bv_const(&z, "x0", 1u);
    x[1] = aud_z3_bv_const(&z, "x1", 1u);
    x[2] = aud_z3_bv_const(&z, "x2", 1u);
    Z3_ast one = aud_z3_bv_u64(&z, 1u, 1u);

    Z3_ast e[3];
    e[0] = Z3_mk_eq(z.ctx, Z3_mk_bvxor(z.ctx, x[0], x[1]), one);
    e[1] = Z3_mk_eq(z.ctx, Z3_mk_bvxor(z.ctx, x[1], x[2]), one);
    e[2] = Z3_mk_eq(z.ctx, Z3_mk_bvxor(z.ctx, x[2], x[0]), one);

    uint64_t local_sat = 0u;
    for (size_t i = 0u; i < 3u; i++) {
        Z3_solver sl = aud_z3_solver(&z, "QF_BV", tmo);
        aud_z3_assert(&z, sl, e[i]);
        if (aud_z3_check(&z, sl) == AUD_Z3_SAT) local_sat++;
        aud_z3_solver_free(&z, sl);
    }

    Z3_solver sg = aud_z3_solver(&z, "QF_BV", tmo);
    for (size_t i = 0u; i < 3u; i++) aud_z3_assert(&z, sg, e[i]);
    AudZ3Status gs = aud_z3_check(&z, sg);
    uint64_t conf = 0u, dec = 0u;
    read_z3_stats(&z, sg, &conf, &dec);
    aud_z3_solver_free(&z, sg);
    aud_z3_free(&z);

    bool h1_obs = (local_sat == 3u && gs == AUD_Z3_UNSAT);
    AudJson *out = aud_jobj();
    aud_jobj_set(out, "local_edges", aud_jint(3));
    aud_jobj_set(out, "local_sat_count", aud_jint((int64_t)local_sat));
    aud_jobj_set(out, "global_status",
                 aud_jstr(gs == AUD_Z3_UNSAT ? "UNSAT" : (gs == AUD_Z3_SAT ? "SAT" : "UNKNOWN")));
    aud_jobj_set(out, "h1_obstructed", aud_jbool(h1_obs));
    aud_jobj_set(out, "z3_conflicts", aud_jint((int64_t)conf));
    aud_jobj_set(out, "z3_decisions", aud_jint((int64_t)dec));
    return out;
}

/* ---- Spearman Rank Correlation (with average tie ranks) ---- */

typedef struct {
    double val;
    size_t idx;
} RankItem;

static int cmp_rank_item(const void *a, const void *b) {
    const RankItem *ra = (const RankItem *)a;
    const RankItem *rb = (const RankItem *)b;
    if (ra->val < rb->val) return -1;
    if (ra->val > rb->val) return 1;
    if (ra->idx < rb->idx) return -1;
    if (ra->idx > rb->idx) return 1;
    return 0;
}

static void assign_avg_ranks(const double *vals, size_t n, double *out_ranks) {
    RankItem *items = aud_xmalloc((n ? n : 1u) * sizeof(RankItem));
    for (size_t i = 0u; i < n; i++) {
        items[i].val = vals[i];
        items[i].idx = i;
    }
    if (n > 1u) qsort(items, n, sizeof(RankItem), cmp_rank_item);

    size_t i = 0u;
    while (i < n) {
        size_t j = i + 1u;
        while (j < n && fabs(items[j].val - items[i].val) <= 1e-12) j++;
        double avg = 0.5 * ((double)(i + 1u) + (double)j);
        for (size_t k = i; k < j; k++) out_ranks[items[k].idx] = avg;
        i = j;
    }
    free(items);
}

static bool spearman_rho(const double *x, const double *y, size_t n, double *out_r) {
    *out_r = 0.0;
    if (n < 2u) return false;
    double *rx = aud_xmalloc(n * sizeof(double));
    double *ry = aud_xmalloc(n * sizeof(double));
    assign_avg_ranks(x, n, rx);
    assign_avg_ranks(y, n, ry);

    double mx = 0.0, my = 0.0;
    for (size_t i = 0u; i < n; i++) { mx += rx[i]; my += ry[i]; }
    mx /= (double)n;
    my /= (double)n;

    double num = 0.0, vx = 0.0, vy = 0.0;
    for (size_t i = 0u; i < n; i++) {
        double dx = rx[i] - mx;
        double dy = ry[i] - my;
        num += dx * dy;
        vx += dx * dx;
        vy += dy * dy;
    }
    free(rx);
    free(ry);
    double denom = sqrt(vx * vy);
    if (denom <= 1e-12) return false;
    *out_r = num / denom;
    return true;
}

static const char *interpret_spearman(bool valid, double r, bool expect_pos) {
    if (!valid) return "INCONCLUSIVE (n < 2 or zero variance)";
    double ar = expect_pos ? r : -r;
    if (ar >= 0.50) return "SUPPORTS";
    if (ar >= 0.20) return "WEAK_SUPPORT";
    if (ar > -0.20) return "NULL_NO_SEPARATION";
    return "FALSIFIES";
}

/* ---- Scanning a Repo Directory ---- */

static void collect_repo_ch_files(const char *dir, size_t max_files, AudStrVec *out_abs) {
    AudStrVec tmp;
    aud_sv_init(&tmp);
    aud_collect_files_ext(dir, PHASE_SKIP_DIRS, 0u, PHASE_EXTS, true, &tmp);
    size_t limit = (max_files > 0u && tmp.len > max_files) ? max_files : tmp.len;
    for (size_t i = 0u; i < limit; i++) {
        aud_sv_push_owned(out_abs, aud_path_join(dir, tmp.items[i]));
    }
    aud_sv_free(&tmp);
}

static PhaseRow scan_repo_dir(const char *repo_path, const char *label, const char *clang,
                              size_t max_files, unsigned timeout_ms, unsigned interproc_depth) {
    PhaseRow r;
    memset(&r, 0, sizeof(r));
    r.label = aud_xstrdup(label);

    AudStrVec files;
    aud_sv_init(&files);
    collect_repo_ch_files(repo_path, max_files, &files);
    if (files.len == 0u) {
        aud_sv_free(&files);
        set_phase_class(&r);
        return r;
    }

    AudCTargetInputs ct = aud_collect_c_targets(repo_path, NULL, NULL, 0u, false, true);
    AudMap *cc_map = aud_load_compile_commands(repo_path);

    const uint8_t **bufs = aud_xcalloc(files.len, sizeof(uint8_t *));
    size_t *lens = aud_xcalloc(files.len, sizeof(size_t));
    char **owned_bufs = aud_xcalloc(files.len, sizeof(char *));
    size_t nbuf = 0u;

    IrStats st;
    memset(&st, 0, sizeof(st));
    size_t z3_budget = AUD_PHASE_MAX_Z3_PROBES_PER_REPO;
    size_t rem_c_files = 0u;
    for (size_t i = 0u; i < files.len; i++) {
        if (aud_ends_with(files.items[i], ".c")) rem_c_files++;
    }

    char tmp_ll[128];
    make_temp_path(tmp_ll, sizeof(tmp_ll), ".ll");

    for (size_t i = 0u; i < files.len; i++) {
        const char *fp = files.items[i];
        size_t flen = 0u;
        char *raw = aud_read_file(fp, &flen);
        if (!raw) {
            if (aud_ends_with(fp, ".c") && rem_c_files > 0u) rem_c_files--;
            continue;
        }
        r.files_scanned++;
        char *mdl_clean = NULL;
        size_t mdl_len = 0u;
        if (flen > 0u && flen <= AUD_MAX_SOURCE_BYTES) {
            mdl_clean = strip_c_for_mdl_copy(raw, flen, &mdl_len);
            if (mdl_clean && mdl_len > 0u) {
                owned_bufs[nbuf] = mdl_clean;
                bufs[nbuf] = (const uint8_t *)mdl_clean;
                lens[nbuf] = mdl_len;
                nbuf++;
            } else {
                free(mdl_clean);
                mdl_clean = NULL;
            }
        }

        IrStats file_st;
        memset(&file_st, 0, sizeof(file_st));
        bool is_c = aud_ends_with(fp, ".c");
        bool compiled = false;
        if (is_c) {
            size_t file_cap = (rem_c_files > 0u)
                ? ((z3_budget + rem_c_files - 1u) / rem_c_files)
                : z3_budget;
            if (file_cap == 0u && z3_budget > 0u) file_cap = 1u;
            if (rem_c_files > 0u) rem_c_files--;
            char *rp = aud_realpath(fp);
            const AudCompileFlags *flags = (cc_map && rp) ? aud_map_get(cc_map, rp) : NULL;
            free(rp);
            char *err = NULL;
            char *ir = aud_compile_unit_to_ir(clang, NULL, fp, &ct.dedup_incs, flags, NULL, "-O1", tmp_ll, &err);
            free(err);
            if (ir) {
                AudLlvmModule *mod = aud_parse_ir_module(ir, repo_path);
                free(ir);
                if (mod) {
                    analyze_llvm_module(mod, label, timeout_ms, interproc_depth, file_cap, &z3_budget,
                                        &file_st, &r.fns, &r.nfns);
                    aud_llvm_module_free(mod);
                    compiled = true;
                    r.llvm_compiled++;
                }
            }
        }
        if (!compiled) {
            analyze_c_ast_fallback(raw, &file_st);
            r.ast_fallback++;
        }
        st.linear_ops += file_st.linear_ops;
        st.carry_ops += file_st.carry_ops;
        st.mask_ops += file_st.mask_ops;
        st.alg_nl_ops += file_st.alg_nl_ops;
        st.ctrl_nl_ops += file_st.ctrl_nl_ops;
        st.nonlinear_ops += file_st.nonlinear_ops;
        st.betti1 += file_st.betti1;
        st.funcs += file_st.funcs;
        st.z3_conflicts += file_st.z3_conflicts;
        st.alg_conflicts += file_st.alg_conflicts;
        st.cdcl_blindspot_conflicts += file_st.cdcl_blindspot_conflicts;
        st.gauss_solved += file_st.gauss_solved;
        st.z3_decisions += file_st.z3_decisions;
        st.z3_probes += file_st.z3_probes;
        st.z3_unsat += file_st.z3_unsat;
        st.z3_unknown += file_st.z3_unknown;
        st.interproc_inlines += file_st.interproc_inlines;

        PhaseRow tmp_tu;
        memset(&tmp_tu, 0, sizeof(tmp_tu));
        tmp_tu.raw_bytes = (uint64_t)(mdl_len > 0u ? mdl_len : flen);
        tmp_tu.linear_ops = file_st.linear_ops;
        tmp_tu.nonlinear_ops = file_st.nonlinear_ops;
        tmp_tu.total_ops = file_st.linear_ops + file_st.nonlinear_ops;
        tmp_tu.mu = (tmp_tu.total_ops > 0u) ? ((double)tmp_tu.nonlinear_ops / (double)tmp_tu.total_ops) : 0.0;
        tmp_tu.betti1 = file_st.betti1;
        tmp_tu.z3_conflicts = file_st.z3_conflicts;
        tmp_tu.alg_conflicts = file_st.alg_conflicts;
        tmp_tu.z3_unknown = file_st.z3_unknown;
        set_phase_class(&tmp_tu);

        double tu_rho = 0.0;
        if (mdl_clean && mdl_len > 0u) {
            const uint8_t *fb_ptrs[1] = { (const uint8_t *)mdl_clean };
            size_t fb_lens[1] = { mdl_len };
            uint64_t fr = 0u, ff = 0u;
            compute_alpha_mdl_batch(fb_ptrs, fb_lens, 1u, &fr, &ff, &tu_rho);
        }
        free(raw);
        TuSample ts;
        memset(&ts, 0, sizeof(ts));
        ts.rho_alpha = tu_rho;
        ts.mu = tmp_tu.mu;
        ts.betti1 = file_st.betti1;
        ts.z3_conflicts = file_st.z3_conflicts;
        ts.z3_probes = file_st.z3_probes;
        ts.z3_unknown = file_st.z3_unknown;
        ts.llvm_compiled = compiled;
        memcpy(ts.phase_class, tmp_tu.phase_class, sizeof(ts.phase_class));
        AUD_APPEND(r.tus, r.ntus, ts);
    }
    unlink(tmp_ll);

    if (nbuf > 0u) {
        compute_alpha_mdl_batch(bufs, lens, nbuf, &r.raw_bytes, &r.pod_floor_bytes, &r.rho_alpha);
    }

    for (size_t i = 0u; i < nbuf; i++) free(owned_bufs[i]);
    free(owned_bufs);
    free(bufs);
    free(lens);
    aud_compile_commands_free(cc_map);
    aud_c_targets_free(&ct);
    aud_sv_free(&files);

    r.linear_ops = st.linear_ops;
    r.carry_ops = st.carry_ops;
    r.mask_ops = st.mask_ops;
    r.alg_nl_ops = st.alg_nl_ops;
    r.ctrl_nl_ops = st.ctrl_nl_ops;
    r.nonlinear_ops = st.nonlinear_ops;
    r.total_ops = st.linear_ops + st.nonlinear_ops;
    r.mu = (r.total_ops > 0u) ? ((double)r.nonlinear_ops / (double)r.total_ops) : 0.0;
    r.mu_alg = (r.total_ops > 0u) ? ((double)r.alg_nl_ops / (double)r.total_ops) : 0.0;
    r.mu_carry_alg = (r.total_ops > 0u) ? ((double)(r.alg_nl_ops + r.carry_ops) / (double)r.total_ops) : 0.0;
    r.betti1 = st.betti1;
    r.functions_analyzed = st.funcs;
    r.z3_conflicts = st.z3_conflicts;
    r.alg_conflicts = st.alg_conflicts;
    r.cdcl_blindspot_conflicts = st.cdcl_blindspot_conflicts;
    r.gauss_solved = st.gauss_solved;
    r.z3_decisions = st.z3_decisions;
    r.z3_probes = st.z3_probes;
    r.z3_unsat = st.z3_unsat;
    r.z3_unknown = st.z3_unknown;
    r.interproc_inlines = st.interproc_inlines;
    set_phase_class(&r);
    return r;
}

typedef struct {
    const AudStrVec *paths;
    const AudStrVec *labels;
    const char *clang;
    size_t max_files;
    unsigned timeout_ms;
    unsigned interproc_depth;
    PhaseRow *rows;
} PhaseParCtx;

static void phase_worker(size_t idx, void *arg) {
    PhaseParCtx *c = (PhaseParCtx *)arg;
    c->rows[idx] = scan_repo_dir(c->paths->items[idx], c->labels->items[idx],
                                 c->clang, c->max_files, c->timeout_ms, c->interproc_depth);
}

static void print_phase_usage(void) {
    printf("Usage: auditor phase [dir] [--root <dir>] [--out-md <path>] [--out-json <path>] "
           "[--max-files <N>] [--timeout-ms <ms>] [--interproc-depth <0..2>] [--json] [--strict]\n"
           "Empirical Compression-to-NP Phase Transition scanner (a-MDL rho_alpha, LLVM IR mu/betti1, bounded Z3 conflicts).\n");
}

typedef struct {
    const char *cls;
    size_t count;
    double sum_mu;
    double sum_mu_alg;
    double sum_mu_carry_alg;
    double sum_rho_ir;
    double sum_betti1;
    double sum_alg_conf;
    size_t pos_alg_conf;
} FnClassAgg;

static int cmp_fn_sample_conf_desc(const void *a, const void *b) {
    const FnSample *fa = *(const FnSample *const *)a;
    const FnSample *fb = *(const FnSample *const *)b;
    if (fa->alg_conflicts > fb->alg_conflicts) return -1;
    if (fa->alg_conflicts < fb->alg_conflicts) return 1;
    if (fa->z3_conflicts > fb->z3_conflicts) return -1;
    if (fa->z3_conflicts < fb->z3_conflicts) return 1;
    if (fa->z3_decisions > fb->z3_decisions) return -1;
    if (fa->z3_decisions < fb->z3_decisions) return 1;
    if (fa->mu > fb->mu) return -1;
    if (fa->mu < fb->mu) return 1;
    return 0;
}

static char *render_phase_md(const char *title, const PhaseRow *rows, size_t n,
                             bool r1_ok, double r1, size_t n1,
                             bool r2_ok, double r2, size_t n2,
                             bool r2a_ok, double r2a,
                             bool r1_z_ok, double r1_z, size_t n1_z,
                             bool tu_r1_ok, double tu_r1, size_t tu_n1,
                             bool tu_r2_ok, double tu_r2, size_t tu_n2,
                             size_t tu_lin, size_t tu_trn, size_t tu_np,
                             const FnSample *const *all_fns, size_t n_all_fns,
                             const FnClassAgg fagg[3],
                             bool fn_mu_ok, double fn_mu_r,
                             bool fn_mua_ok, double fn_mua_r,
                             bool fn_muca_ok, double fn_muca_r,
                             bool fn_algnl_ok, double fn_algnl_r,
                             bool fn_mb_ok, double fn_mb_r,
                             bool fn_nl_ok, double fn_nl_r,
                             bool fn_ir_mu_ok, double fn_ir_mu_r,
                             bool fn_ir_mua_ok, double fn_ir_mua_r,
                             bool fn_ir_muca_ok, double fn_ir_muca_r,
                             unsigned interproc_depth, uint64_t tot_inlines,
                             const AudJson *h1_j, double elapsed_ms) {
    AudStr sb;
    aud_sb_init(&sb);

    size_t c_lin = 0u, c_trn = 0u, c_np = 0u, c_none = 0u;
    uint64_t tot_files = 0u, tot_llvm = 0u, tot_fb = 0u, tot_fn = 0u, tot_pr = 0u;
    uint64_t tot_conf = 0u, tot_alg_conf = 0u, tot_blind = 0u, tot_gauss = 0u, tot_mask = 0u;
    for (size_t i = 0u; i < n; i++) {
        if (strcmp(rows[i].phase_class, "LINEAR_POD") == 0) c_lin++;
        else if (strcmp(rows[i].phase_class, "TRANSITIONAL") == 0) c_trn++;
        else if (strcmp(rows[i].phase_class, "NONLINEAR_NP") == 0) c_np++;
        else c_none++;
        tot_files += rows[i].files_scanned;
        tot_llvm += rows[i].llvm_compiled;
        tot_fb += rows[i].ast_fallback;
        tot_fn += rows[i].functions_analyzed;
        tot_pr += rows[i].z3_probes;
        tot_conf += rows[i].z3_conflicts;
        tot_alg_conf += rows[i].alg_conflicts;
        tot_blind += rows[i].cdcl_blindspot_conflicts;
        tot_gauss += rows[i].gauss_solved;
        tot_mask += rows[i].mask_ops;
    }

    aud_sb_printf(&sb, "# %s\n\n", title);
    aud_sb_printf(&sb,
                  "Generated by `auditor phase` v4 (Auditor v%s, pure C17, carry-aware MC + stripped/IR a-MDL + F2-Gauss) in `%.1f ms`.\n\n"
                  "## 1. Metric Definitions & Phase Thresholds\n\n"
                  "- **Stage 1→2 (`rho_alpha`, `rho_ir`, `POD_FLOOR`)**: Reuses `aud_mdl.c` (`aud_mdl_audit_mem`) "
                  "α-canonicalized LZ77+KT bit-cost estimator on **comment/string-stripped C source** (`rho_alpha`, "
                  "removing license/doc-comment noise) and per-function **raw LLVM IR text** (`rho_ir`).\n"
                  "- **Stage 2→3 (`mu`, `mu_alg`, `mask_ops`, `betti1`)**: LLVM IR (`-O1`) separates "
                  "`MC=0` carry-free linear/mask ops (`xor`, `add`, `sub`, constant shifts, constant-index `getelementptr`, "
                  "**constant-operand `and`/`or` only** tracked in `Mask Ops`), "
                  "`alg_nl_ops` (carry-propagating or cross-variable nonlinear ops: non-const `and`/`or`, "
                  "**all surviving `mul`/`udiv`/`sdiv`/`urem`/`srem`**, dynamic shifts, dynamic table `load`), "
                  "and `ctrl_nl_ops` (`icmp`, `select`, `switch`, conditional `br i1`, dynamic `getelementptr`). "
                  "`nonlinear_ops = alg_nl_ops + ctrl_nl_ops`, `mu = nonlinear_ops / total_ops`, "
                  "`mu_alg = alg_nl_ops / total_ops`, `betti1 = sum(max(0, |E| - |V| + C))`.\n"
                  "- **Stage 3 (F2-Gauss Oracle + Z3 `QF_BV`)**: Every probed function runs both bounded Z3 `QF_BV` "
                  "(yielding raw `cdcl_conflicts`) and an exact 64-bit F2 affine Gaussian elimination oracle "
                  "(`f2_gauss_solve_64`). When the output is purely F2-affine in param 0 with zero branch constraints, "
                  "`gauss_solved=true` and `alg_conflicts=0` (isolating Z3 CDCL blindspots like `xorshift64`). "
                  "Otherwise `alg_conflicts = cdcl_conflicts`. Stratified up to %u functions/repo (`total_ops >= %u`).\n"
                  "- **Phase Classes** (evaluated on debiased `alg_conflicts`): `LINEAR_POD` (`mu < 0.10`, `betti1 <= 2`, `alg_conflicts == 0`, `z3_unknown == 0`), "
                  "`NONLINEAR_NP` (`mu >= 0.30` OR `mu >= 0.18 && betti1 >= 10` OR `alg_conflicts >= 50` OR `z3_unknown > 0`), "
                  "`TRANSITIONAL` (between).\n\n",
                  AUD_VERSION, elapsed_ms,
                  AUD_PHASE_MAX_Z3_PROBES_PER_REPO, AUD_PHASE_MIN_FN_OPS);

    aud_sb_printf(&sb,
                  "## 2. Empirical Repo Table\n\n"
                  "| Unit / Repo | Files | LLVM / FB | Raw B | POD Floor B | `rho_alpha` | Linear | Carry | Mask | AlgNL | CtrlNL | `mu` | `mu_alg` | `mu_ca` | `betti1` | Z3 Probes | Inlines | Gauss | CDCL Conf | Alg Conf | Blindspot | Unk | Phase |\n"
                  "| :--- | ---: | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |\n");
    for (size_t i = 0u; i < n; i++) {
        const PhaseRow *r = &rows[i];
        aud_sb_printf(&sb,
                      "| `%s` | %llu | %llu/%llu | %llu | %llu | %.3f | %llu | %llu | %llu | %llu | %llu | %.3f | %.3f | %.3f | %llu | %llu | %llu | %llu | %llu | %llu | %llu | %llu | `%s` |\n",
                      r->label,
                      (unsigned long long)r->files_scanned,
                      (unsigned long long)r->llvm_compiled,
                      (unsigned long long)r->ast_fallback,
                      (unsigned long long)r->raw_bytes,
                      (unsigned long long)r->pod_floor_bytes,
                      r->rho_alpha,
                      (unsigned long long)r->linear_ops,
                      (unsigned long long)r->carry_ops,
                      (unsigned long long)r->mask_ops,
                      (unsigned long long)r->alg_nl_ops,
                      (unsigned long long)r->ctrl_nl_ops,
                      r->mu,
                      r->mu_alg,
                      r->mu_carry_alg,
                      (unsigned long long)r->betti1,
                      (unsigned long long)r->z3_probes,
                      (unsigned long long)r->interproc_inlines,
                      (unsigned long long)r->gauss_solved,
                      (unsigned long long)r->z3_conflicts,
                      (unsigned long long)r->alg_conflicts,
                      (unsigned long long)r->cdcl_blindspot_conflicts,
                      (unsigned long long)r->z3_unknown,
                      r->phase_class);
    }

    aud_sb_printf(&sb,
                  "\n## 3. Summary & CDCL vs F2-Gauss Blindspot Analysis\n\n"
                  "- **Total scanned units/repos**: `%zu` | **Files**: `%llu` (`llvm_compiled=%llu`, `ast_fallback=%llu`)\n"
                  "- **Functions analyzed (LLVM IR)**: `%llu` | **Constant mask ops (`MC=0`)**: `%llu` | **Interproc depth / inlines**: `%u / %llu`\n"
                  "- **Stratified probes**: `%llu` (`FnSample` n=`%zu`) | **F2-Gauss solved**: `%llu`\n"
                  "- **Raw CDCL conflicts**: `%llu` | **CDCL blindspot conflicts (Gauss=0)**: `%llu` | **Debiased `alg_conflicts`**: `%llu`\n"
                  "- **Repo classification counts**: `LINEAR_POD=%zu`, `TRANSITIONAL=%zu`, `NONLINEAR_NP=%zu`, `NO_C_SOURCE=%zu`\n\n",
                  n,
                  (unsigned long long)tot_files,
                  (unsigned long long)tot_llvm,
                  (unsigned long long)tot_fb,
                  (unsigned long long)tot_fn,
                  (unsigned long long)tot_mask,
                  interproc_depth,
                  (unsigned long long)tot_inlines,
                  (unsigned long long)tot_pr,
                  n_all_fns,
                  (unsigned long long)tot_gauss,
                  (unsigned long long)tot_conf,
                  (unsigned long long)tot_blind,
                  (unsigned long long)tot_alg_conf,
                  c_lin, c_trn, c_np, c_none);

    aud_sb_printf(&sb, "### F2-Gauss Solved Functions with Z3 CDCL Blindspot (`cdcl_conflicts > 0`)\n\n");
    size_t nblind = 0u;
    for (size_t i = 0u; i < n_all_fns; i++) {
        const FnSample *fs = all_fns[i];
        if (fs->gauss_solved && fs->z3_conflicts > 0u) {
            if (nblind == 0u) {
                aud_sb_printf(&sb,
                              "| Repo | Function | Linear | Mask | AlgNL | `mu` | CDCL Conf | Alg Conf | Phase |\n"
                              "| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | :--- |\n");
            }
            aud_sb_printf(&sb, "| `%s` | `%s` | %llu | %llu | %llu | %.3f | %llu | %llu | `%s` |\n",
                          fs->repo ? fs->repo : "",
                          fs->fn_name ? fs->fn_name : "",
                          (unsigned long long)fs->linear_ops,
                          (unsigned long long)fs->mask_ops,
                          (unsigned long long)fs->alg_nl_ops,
                          fs->mu,
                          (unsigned long long)fs->z3_conflicts,
                          (unsigned long long)fs->alg_conflicts,
                          fs->phase_class);
            nblind++;
        }
    }
    if (nblind == 0u) {
        aud_sb_printf(&sb, "_None detected in probed sample._\n");
    }

    aud_sb_printf(&sb,
                  "\n## 4. Function-Level Phase Distribution (Debiased `alg_conflicts`)\n\n"
                  "| Phase Class | Functions | Share | Mean `mu` | Mean `mu_alg` | Mean `mu_ca` | Mean `rho_ir` | Mean `betti1` | Mean Alg Conf | `%% w/ Alg Conf > 0` |\n"
                  "| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |\n");
    for (size_t k = 0u; k < 3u; k++) {
        const FnClassAgg *a = &fagg[k];
        double pct = (n_all_fns > 0u) ? (100.0 * (double)a->count / (double)n_all_fns) : 0.0;
        double mm = (a->count > 0u) ? (a->sum_mu / (double)a->count) : 0.0;
        double mma = (a->count > 0u) ? (a->sum_mu_alg / (double)a->count) : 0.0;
        double mmca = (a->count > 0u) ? (a->sum_mu_carry_alg / (double)a->count) : 0.0;
        double mri = (a->count > 0u) ? (a->sum_rho_ir / (double)a->count) : 0.0;
        double mb = (a->count > 0u) ? (a->sum_betti1 / (double)a->count) : 0.0;
        double mc = (a->count > 0u) ? (a->sum_alg_conf / (double)a->count) : 0.0;
        double pc = (a->count > 0u) ? (100.0 * (double)a->pos_alg_conf / (double)a->count) : 0.0;
        aud_sb_printf(&sb, "| `%s` | %zu | %.1f%% | %.3f | %.3f | %.3f | %.3f | %.2f | %.2f | %.1f%% |\n",
                      a->cls, a->count, pct, mm, mma, mmca, mri, mb, mc, pc);
    }

    aud_sb_printf(&sb,
                  "\n### Top-10 Highest-Conflict Probed Functions (Sorted by Debiased `alg_conflicts`)\n\n"
                  "| Repo | Function | Linear | Carry | Mask | AlgNL | CtrlNL | `mu` | `mu_alg` | `mu_ca` | `betti1` | Inl | Gauss | CDCL Conf | Alg Conf | Unk | Phase |\n"
                  "| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :---: | ---: | ---: | ---: | :--- |\n");
    size_t topn = (n_all_fns < 10u) ? n_all_fns : 10u;
    for (size_t i = 0u; i < topn; i++) {
        const FnSample *fs = all_fns[i];
        aud_sb_printf(&sb,
                      "| `%s` | `%s` | %llu | %llu | %llu | %llu | %llu | %.3f | %.3f | %.3f | %llu | %llu | %s | %llu | %llu | %llu | `%s` |\n",
                      fs->repo ? fs->repo : "",
                      fs->fn_name ? fs->fn_name : "",
                      (unsigned long long)fs->linear_ops,
                      (unsigned long long)fs->carry_ops,
                      (unsigned long long)fs->mask_ops,
                      (unsigned long long)fs->alg_nl_ops,
                      (unsigned long long)fs->ctrl_nl_ops,
                      fs->mu,
                      fs->mu_alg,
                      fs->mu_carry_alg,
                      (unsigned long long)fs->betti1,
                      (unsigned long long)fs->interproc_inlines,
                      fs->gauss_solved ? "Y" : "N",
                      (unsigned long long)fs->z3_conflicts,
                      (unsigned long long)fs->alg_conflicts,
                      (unsigned long long)fs->z3_unknown,
                      fs->phase_class);
    }

    aud_sb_printf(&sb,
                  "\n## 5. Spearman Rank Correlations & Falsification Check\n\n"
                  "| Hypothesis Pair | Level / Subset | n | `r_s` | Predicted Sign | Verdict |\n"
                  "| :--- | :--- | ---: | ---: | :---: | :--- |\n");
    aud_sb_printf(&sb, "| `r_s(mu, alg_conflicts)` | **Function-level** (debiased) | %zu | %.4f | `+` | **%s** |\n",
                  n_all_fns, fn_mu_r, interpret_spearman(fn_mu_ok, fn_mu_r, true));
    aud_sb_printf(&sb, "| `r_s(mu_alg, alg_conflicts)` | **Function-level** (debiased) | %zu | %.4f | `+` | **%s** |\n",
                  n_all_fns, fn_mua_r, interpret_spearman(fn_mua_ok, fn_mua_r, true));
    aud_sb_printf(&sb, "| `r_s(mu_carry_alg, alg_conflicts)` | **Function-level** (debiased) | %zu | %.4f | `+` | **%s** |\n",
                  n_all_fns, fn_muca_r, interpret_spearman(fn_muca_ok, fn_muca_r, true));
    aud_sb_printf(&sb, "| `r_s(alg_nl_ops, alg_conflicts)` | **Function-level** (debiased) | %zu | %.4f | `+` | **%s** |\n",
                  n_all_fns, fn_algnl_r, interpret_spearman(fn_algnl_ok, fn_algnl_r, true));
    aud_sb_printf(&sb, "| `r_s(mu * (betti1 + 1), alg_conflicts)` | **Function-level** (debiased) | %zu | %.4f | `+` | **%s** |\n",
                  n_all_fns, fn_mb_r, interpret_spearman(fn_mb_ok, fn_mb_r, true));
    aud_sb_printf(&sb, "| `r_s(mu, rho_ir)` | **Function-level** (LLVM IR a-MDL) | %zu | %.4f | `+` (higher entropy) | **%s** |\n",
                  n_all_fns, fn_ir_mu_r, interpret_spearman(fn_ir_mu_ok, fn_ir_mu_r, true));
    aud_sb_printf(&sb, "| `r_s(mu_alg, rho_ir)` | **Function-level** (LLVM IR a-MDL) | %zu | %.4f | `+` (higher entropy) | **%s** |\n",
                  n_all_fns, fn_ir_mua_r, interpret_spearman(fn_ir_mua_ok, fn_ir_mua_r, true));
    aud_sb_printf(&sb, "| `r_s(mu_carry_alg, rho_ir)` | **Function-level** (LLVM IR a-MDL) | %zu | %.4f | `+` (higher entropy) | **%s** |\n",
                  n_all_fns, fn_ir_muca_r, interpret_spearman(fn_ir_muca_ok, fn_ir_muca_r, true));
    aud_sb_printf(&sb, "| `r_s(nl_ops, alg_conflicts)` | **Function-level** (debiased) | %zu | %.4f | `+` | **%s** |\n",
                  n_all_fns, fn_nl_r, interpret_spearman(fn_nl_ok, fn_nl_r, true));
    aud_sb_printf(&sb, "| `r_s(mu * betti1, z3_conflicts)` | All C/H repos | %zu | %.4f | `+` | **%s** |\n",
                  n1, r1, interpret_spearman(r1_ok, r1, true));
    aud_sb_printf(&sb, "| `r_s(mu * betti1, z3_conflicts)` | LLVM+Z3 probed repos | %zu | %.4f | `+` | **%s** |\n",
                  n1_z, r1_z, interpret_spearman(r1_z_ok, r1_z, true));
    aud_sb_printf(&sb, "| `r_s(mu, rho_alpha)` | All C/H repos | %zu | %.4f | `+` (higher entropy) | **%s** |\n",
                  n2, r2, interpret_spearman(r2_ok, r2, true));
    aud_sb_printf(&sb, "| `r_s(mu_alg, rho_alpha)` | All C/H repos | %zu | %.4f | `+` (higher entropy) | **%s** |\n",
                  n2, r2a, interpret_spearman(r2a_ok, r2a, true));
    aud_sb_printf(&sb, "| `r_s(mu * betti1, z3_conflicts)` | Z3-probed `.c` TUs | %zu | %.4f | `+` | **%s** |\n",
                  tu_n1, tu_r1, interpret_spearman(tu_r1_ok, tu_r1, true));
    aud_sb_printf(&sb, "| `r_s(mu, rho_alpha)` | All `.c`/`.h` TUs | %zu | %.4f | `+` (higher entropy) | **%s** |\n",
                  tu_n2, tu_r2, interpret_spearman(tu_r2_ok, tu_r2, true));
    aud_sb_printf(&sb, "\n**TU-level phase distribution**: `LINEAR_POD=%zu`, `TRANSITIONAL=%zu`, `NONLINEAR_NP=%zu` (out of `%zu` non-empty TUs).\n",
                  tu_lin, tu_trn, tu_np, tu_n2);

    if (h1_j) {
        aud_sb_printf(&sb,
                      "\n## 6. Synthetic H^1 != 0 Frustrated 3-Cycle Control\n\n"
                      "- Local pairwise edges satisfiable: `%lld / %lld`\n"
                      "- Global 3-cycle status: `%s`\n"
                      "- `h1_obstructed`: `%s` (`z3_conflicts=%lld`, `z3_decisions=%lld`)\n",
                      (long long)aud_jobj_int(h1_j, "local_sat_count", 0),
                      (long long)aud_jobj_int(h1_j, "local_edges", 3),
                      aud_jobj_str(h1_j, "global_status", "UNKNOWN"),
                      aud_jobj_bool(h1_j, "h1_obstructed", false) ? "true" : "false",
                      (long long)aud_jobj_int(h1_j, "z3_conflicts", 0),
                      (long long)aud_jobj_int(h1_j, "z3_decisions", 0));
    }

    return aud_sb_take(&sb);
}

int aud_cmd_phase(int argc, char **argv) {
    const char *root_arg = NULL;
    const char *target_arg = NULL;
    const char *out_md = NULL;
    const char *out_json = NULL;
    size_t max_files = 0u;
    unsigned timeout_ms = AUD_PHASE_DEFAULT_TIMEOUT_MS;
    unsigned interproc_depth = 0u;
    bool strict = false, json_stdout = false;

    for (size_t ui = 2u; ui < (size_t)argc; ui++) {
        const char *a = argv[ui];
        if (strcmp(a, "-h") == 0 || strcmp(a, "--help") == 0) {
            print_phase_usage();
            return 0;
        } else if (strcmp(a, "--strict") == 0) {
            strict = true;
        } else if (strcmp(a, "--json") == 0) {
            json_stdout = true;
        } else if (strcmp(a, "--root") == 0 && ui + 1u < (size_t)argc) {
            root_arg = argv[++ui];
        } else if (aud_starts_with(a, "--root=")) {
            root_arg = a + 7;
        } else if (strcmp(a, "--out-md") == 0 && ui + 1u < (size_t)argc) {
            out_md = argv[++ui];
        } else if (aud_starts_with(a, "--out-md=")) {
            out_md = a + 9;
        } else if (strcmp(a, "--out-json") == 0 && ui + 1u < (size_t)argc) {
            out_json = argv[++ui];
        } else if (aud_starts_with(a, "--out-json=")) {
            out_json = a + 11;
        } else if (strcmp(a, "--max-files") == 0 && ui + 1u < (size_t)argc) {
            long v = atol(argv[++ui]);
            if (v > 0) max_files = (size_t)v;
        } else if (strcmp(a, "--timeout-ms") == 0 && ui + 1u < (size_t)argc) {
            long v = atol(argv[++ui]);
            if (v > 0) timeout_ms = (unsigned)v;
        } else if (strcmp(a, "--interproc-depth") == 0 && ui + 1u < (size_t)argc) {
            long v = atol(argv[++ui]);
            if (v < 0) v = 0;
            if (v > (long)AUD_PHASE_MAX_INTERPROC_DEPTH) v = (long)AUD_PHASE_MAX_INTERPROC_DEPTH;
            interproc_depth = (unsigned)v;
        } else if (aud_starts_with(a, "--interproc-depth=")) {
            long v = atol(a + 18);
            if (v < 0) v = 0;
            if (v > (long)AUD_PHASE_MAX_INTERPROC_DEPTH) v = (long)AUD_PHASE_MAX_INTERPROC_DEPTH;
            interproc_depth = (unsigned)v;
        } else if (a[0] != '-') {
            target_arg = a;
        } else {
            fprintf(stderr, "error: unknown option %s\n", a);
            return 2;
        }
    }

    double t0 = aud_now_ms();
    char *clang = aud_find_clang(false);

    AudStrVec paths, labels;
    aud_sv_init(&paths);
    aud_sv_init(&labels);

    if (root_arg && *root_arg) {
        char *rabs = aud_realpath(root_arg);
        const char *rbase = rabs ? rabs : root_arg;
        DIR *d = opendir(rbase);
        if (!d) {
            fprintf(stderr, "error: cannot open --root directory %s\n", rbase);
            free(rabs);
            free(clang);
            aud_sv_free(&paths);
            aud_sv_free(&labels);
            return 1;
        }
        AudStrVec names;
        aud_sv_init(&names);
        struct dirent *de;
        while ((de = readdir(d)) != NULL) {
            if (de->d_name[0] == '.') continue;
            char *sub = aud_path_join(rbase, de->d_name);
            if (aud_is_dir(sub)) aud_sv_push(&names, de->d_name);
            free(sub);
        }
        closedir(d);
        aud_sv_sort(&names);
        for (size_t i = 0u; i < names.len; i++) {
            char *sub = aud_path_join(rbase, names.items[i]);
            aud_sv_push_owned(&paths, sub);
            aud_sv_push(&labels, names.items[i]);
        }
        aud_sv_free(&names);
        free(rabs);
    } else {
        const char *t = (target_arg && *target_arg) ? target_arg : ".";
        char *tabs = aud_realpath(t);
        const char *tbase = tabs ? tabs : t;
        aud_sv_push(&paths, tbase);
        aud_sv_push(&labels, aud_basename(tbase));
        free(tabs);
    }

    size_t n = paths.len;
    PhaseRow *rows = aud_xcalloc(n ? n : 1u, sizeof(PhaseRow));
    if (n > 1u) {
        PhaseParCtx ctx = {
            .paths = &paths, .labels = &labels, .clang = clang,
            .max_files = max_files, .timeout_ms = timeout_ms,
            .interproc_depth = interproc_depth, .rows = rows
        };
        aud_parallel_for(n, phase_worker, &ctx, detect_phase_workers());
    } else if (n == 1u) {
        rows[0] = scan_repo_dir(paths.items[0], labels.items[0], clang, max_files, timeout_ms, interproc_depth);
    }

    /* Compute Spearman correlations across active C/H repos and LLVM+Z3 subset */
    double *mb_all = aud_xcalloc(n ? n : 1u, sizeof(double));
    double *z3_all = aud_xcalloc(n ? n : 1u, sizeof(double));
    double *mu_all = aud_xcalloc(n ? n : 1u, sizeof(double));
    double *mua_all = aud_xcalloc(n ? n : 1u, sizeof(double));
    double *rho_all = aud_xcalloc(n ? n : 1u, sizeof(double));
    size_t n_all = 0u;

    double *mb_z = aud_xcalloc(n ? n : 1u, sizeof(double));
    double *z3_z = aud_xcalloc(n ? n : 1u, sizeof(double));
    size_t n_z = 0u;

    uint64_t total_files = 0u, total_unknown = 0u, total_llvm = 0u, total_fb = 0u, tot_inlines = 0u;
    size_t c_lin = 0u, c_trn = 0u, c_np = 0u, c_none = 0u;
    for (size_t i = 0u; i < n; i++) {
        const PhaseRow *r = &rows[i];
        total_files += r->files_scanned;
        total_unknown += r->z3_unknown;
        total_llvm += r->llvm_compiled;
        total_fb += r->ast_fallback;
        tot_inlines += r->interproc_inlines;
        if (strcmp(r->phase_class, "LINEAR_POD") == 0) c_lin++;
        else if (strcmp(r->phase_class, "TRANSITIONAL") == 0) c_trn++;
        else if (strcmp(r->phase_class, "NONLINEAR_NP") == 0) c_np++;
        else c_none++;

        if (r->files_scanned > 0u && r->raw_bytes > 0u) {
            mb_all[n_all] = r->mu * (double)r->betti1;
            z3_all[n_all] = (double)r->z3_conflicts;
            mu_all[n_all] = r->mu;
            mua_all[n_all] = r->mu_alg;
            rho_all[n_all] = r->rho_alpha;
            n_all++;
        }
        if (r->z3_probes > 0u) {
            mb_z[n_z] = r->mu * (double)r->betti1;
            z3_z[n_z] = (double)r->z3_conflicts;
            n_z++;
        }
    }

    double r_mb_z3 = 0.0, r_mu_rho = 0.0, r_mua_rho = 0.0, r_mb_z3_sub = 0.0;
    bool ok_r1 = spearman_rho(mb_all, z3_all, n_all, &r_mb_z3);
    bool ok_r2 = spearman_rho(mu_all, rho_all, n_all, &r_mu_rho);
    bool ok_r2a = spearman_rho(mua_all, rho_all, n_all, &r_mua_rho);
    bool ok_r1z = spearman_rho(mb_z, z3_z, n_z, &r_mb_z3_sub);

    /* Aggregate TU-level samples for higher-power Spearman check */
    size_t tot_tus = 0u;
    for (size_t i = 0u; i < n; i++) tot_tus += rows[i].ntus;
    double *tu_mb = aud_xcalloc(tot_tus ? tot_tus : 1u, sizeof(double));
    double *tu_z3 = aud_xcalloc(tot_tus ? tot_tus : 1u, sizeof(double));
    double *tu_mu = aud_xcalloc(tot_tus ? tot_tus : 1u, sizeof(double));
    double *tu_rho = aud_xcalloc(tot_tus ? tot_tus : 1u, sizeof(double));
    size_t tu_n1 = 0u, tu_n2 = 0u, tu_lin = 0u, tu_trn = 0u, tu_np = 0u;
    for (size_t i = 0u; i < n; i++) {
        if (!rows[i].tus) continue;
        for (size_t j = 0u; j < rows[i].ntus; j++) {
            const TuSample *ts = &rows[i].tus[j];
            if (strcmp(ts->phase_class, "NO_C_SOURCE") == 0) continue;
            if (strcmp(ts->phase_class, "LINEAR_POD") == 0) tu_lin++;
            else if (strcmp(ts->phase_class, "TRANSITIONAL") == 0) tu_trn++;
            else if (strcmp(ts->phase_class, "NONLINEAR_NP") == 0) tu_np++;
            tu_mu[tu_n2] = ts->mu;
            tu_rho[tu_n2] = ts->rho_alpha;
            tu_n2++;
            if (ts->z3_probes > 0u) {
                tu_mb[tu_n1] = ts->mu * (double)ts->betti1;
                tu_z3[tu_n1] = (double)ts->z3_conflicts;
                tu_n1++;
            }
        }
    }
    double tu_r1 = 0.0, tu_r2 = 0.0;
    bool ok_tu_r1 = spearman_rho(tu_mb, tu_z3, tu_n1, &tu_r1);
    bool ok_tu_r2 = spearman_rho(tu_mu, tu_rho, tu_n2, &tu_r2);

    /* Aggregate stratified function-level samples across all repos */
    size_t tot_fns = 0u;
    for (size_t i = 0u; i < n; i++) tot_fns += rows[i].nfns;
    const FnSample **all_fns = aud_xcalloc(tot_fns ? tot_fns : 1u, sizeof(const FnSample *));
    double *fn_mu_arr = aud_xcalloc(tot_fns ? tot_fns : 1u, sizeof(double));
    double *fn_mua_arr = aud_xcalloc(tot_fns ? tot_fns : 1u, sizeof(double));
    double *fn_muca_arr = aud_xcalloc(tot_fns ? tot_fns : 1u, sizeof(double));
    double *fn_rhoir_arr = aud_xcalloc(tot_fns ? tot_fns : 1u, sizeof(double));
    double *fn_algnl_arr = aud_xcalloc(tot_fns ? tot_fns : 1u, sizeof(double));
    double *fn_mb_arr = aud_xcalloc(tot_fns ? tot_fns : 1u, sizeof(double));
    double *fn_nl_arr = aud_xcalloc(tot_fns ? tot_fns : 1u, sizeof(double));
    double *fn_algz_arr = aud_xcalloc(tot_fns ? tot_fns : 1u, sizeof(double));
    FnClassAgg fagg[3] = {
        { "LINEAR_POD", 0u, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0u },
        { "TRANSITIONAL", 0u, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0u },
        { "NONLINEAR_NP", 0u, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0u }
    };
    uint64_t tot_gauss = 0u, tot_blind = 0u, tot_alg_conf = 0u;
    size_t n_all_fns = 0u;
    for (size_t i = 0u; i < n; i++) {
        tot_gauss += rows[i].gauss_solved;
        tot_blind += rows[i].cdcl_blindspot_conflicts;
        tot_alg_conf += rows[i].alg_conflicts;
        if (!rows[i].fns) continue;
        for (size_t j = 0u; j < rows[i].nfns; j++) {
            const FnSample *fs = &rows[i].fns[j];
            all_fns[n_all_fns] = fs;
            fn_mu_arr[n_all_fns] = fs->mu;
            fn_mua_arr[n_all_fns] = fs->mu_alg;
            fn_muca_arr[n_all_fns] = fs->mu_carry_alg;
            fn_rhoir_arr[n_all_fns] = fs->rho_ir;
            fn_algnl_arr[n_all_fns] = (double)fs->alg_nl_ops;
            fn_mb_arr[n_all_fns] = fs->mu * (double)(fs->betti1 + 1u);
            fn_nl_arr[n_all_fns] = (double)fs->nonlinear_ops;
            fn_algz_arr[n_all_fns] = (double)fs->alg_conflicts;
            n_all_fns++;
            size_t ci = 1u;
            if (strcmp(fs->phase_class, "LINEAR_POD") == 0) ci = 0u;
            else if (strcmp(fs->phase_class, "NONLINEAR_NP") == 0) ci = 2u;
            fagg[ci].count++;
            fagg[ci].sum_mu += fs->mu;
            fagg[ci].sum_mu_alg += fs->mu_alg;
            fagg[ci].sum_mu_carry_alg += fs->mu_carry_alg;
            fagg[ci].sum_rho_ir += fs->rho_ir;
            fagg[ci].sum_betti1 += (double)fs->betti1;
            fagg[ci].sum_alg_conf += (double)fs->alg_conflicts;
            if (fs->alg_conflicts > 0u) fagg[ci].pos_alg_conf++;
        }
    }
    if (n_all_fns > 1u) qsort(all_fns, n_all_fns, sizeof(const FnSample *), cmp_fn_sample_conf_desc);
    double fn_mu_r = 0.0, fn_mua_r = 0.0, fn_muca_r = 0.0, fn_algnl_r = 0.0, fn_mb_r = 0.0, fn_nl_r = 0.0;
    double fn_ir_mu_r = 0.0, fn_ir_mua_r = 0.0, fn_ir_muca_r = 0.0;
    bool ok_fn_mu = spearman_rho(fn_mu_arr, fn_algz_arr, n_all_fns, &fn_mu_r);
    bool ok_fn_mua = spearman_rho(fn_mua_arr, fn_algz_arr, n_all_fns, &fn_mua_r);
    bool ok_fn_muca = spearman_rho(fn_muca_arr, fn_algz_arr, n_all_fns, &fn_muca_r);
    bool ok_fn_algnl = spearman_rho(fn_algnl_arr, fn_algz_arr, n_all_fns, &fn_algnl_r);
    bool ok_fn_mb = spearman_rho(fn_mb_arr, fn_algz_arr, n_all_fns, &fn_mb_r);
    bool ok_fn_nl = spearman_rho(fn_nl_arr, fn_algz_arr, n_all_fns, &fn_nl_r);
    bool ok_fn_ir_mu = spearman_rho(fn_mu_arr, fn_rhoir_arr, n_all_fns, &fn_ir_mu_r);
    bool ok_fn_ir_mua = spearman_rho(fn_mua_arr, fn_rhoir_arr, n_all_fns, &fn_ir_mua_r);
    bool ok_fn_ir_muca = spearman_rho(fn_muca_arr, fn_rhoir_arr, n_all_fns, &fn_ir_muca_r);

    AudJson *h1_j = aud_phase_check_h1_cycle3(timeout_ms);
    double elapsed_ms = aud_now_ms() - t0;

    AudJson *root_j = aud_jobj();
    aud_jobj_set(root_j, "schema", aud_jstr("auditor.phase.v4"));
    aud_jobj_set(root_j, "repos_scanned", aud_jint((int64_t)n));
    aud_jobj_set(root_j, "files_scanned", aud_jint((int64_t)total_files));
    aud_jobj_set(root_j, "llvm_compiled", aud_jint((int64_t)total_llvm));
    aud_jobj_set(root_j, "ast_fallback", aud_jint((int64_t)total_fb));
    aud_jobj_set(root_j, "interproc_depth", aud_jint((int64_t)interproc_depth));
    aud_jobj_set(root_j, "interproc_inlines", aud_jint((int64_t)tot_inlines));
    aud_jobj_set(root_j, "gauss_solved", aud_jint((int64_t)tot_gauss));
    aud_jobj_set(root_j, "cdcl_blindspot_conflicts", aud_jint((int64_t)tot_blind));
    aud_jobj_set(root_j, "alg_conflicts", aud_jint((int64_t)tot_alg_conf));
    aud_jobj_set(root_j, "elapsed_ms", aud_jdbl(elapsed_ms));

    AudJson *arr = aud_jarr();
    for (size_t i = 0u; i < n; i++) aud_jarr_push(arr, row_to_json(&rows[i]));
    aud_jobj_set(root_j, "rows", arr);

    AudJson *fn_j = aud_jobj();
    aud_jobj_set(fn_j, "n_functions", aud_jint((int64_t)n_all_fns));
    aud_jobj_set(fn_j, "interproc_depth", aud_jint((int64_t)interproc_depth));
    aud_jobj_set(fn_j, "interproc_inlines", aud_jint((int64_t)tot_inlines));
    aud_jobj_set(fn_j, "gauss_solved", aud_jint((int64_t)tot_gauss));
    aud_jobj_set(fn_j, "cdcl_blindspot_conflicts", aud_jint((int64_t)tot_blind));
    aud_jobj_set(fn_j, "r_s_mu_vs_alg_conflicts", aud_jdbl(fn_mu_r));
    aud_jobj_set(fn_j, "r_s_mu_vs_alg_conflicts_verdict", aud_jstr(interpret_spearman(ok_fn_mu, fn_mu_r, true)));
    aud_jobj_set(fn_j, "r_s_mu_alg_vs_alg_conflicts", aud_jdbl(fn_mua_r));
    aud_jobj_set(fn_j, "r_s_mu_alg_vs_alg_conflicts_verdict", aud_jstr(interpret_spearman(ok_fn_mua, fn_mua_r, true)));
    aud_jobj_set(fn_j, "r_s_mu_carry_alg_vs_alg_conflicts", aud_jdbl(fn_muca_r));
    aud_jobj_set(fn_j, "r_s_mu_carry_alg_vs_alg_conflicts_verdict", aud_jstr(interpret_spearman(ok_fn_muca, fn_muca_r, true)));
    aud_jobj_set(fn_j, "r_s_alg_nl_ops_vs_alg_conflicts", aud_jdbl(fn_algnl_r));
    aud_jobj_set(fn_j, "r_s_alg_nl_ops_vs_alg_conflicts_verdict", aud_jstr(interpret_spearman(ok_fn_algnl, fn_algnl_r, true)));
    aud_jobj_set(fn_j, "r_s_mu_betti1p1_vs_alg_conflicts", aud_jdbl(fn_mb_r));
    aud_jobj_set(fn_j, "r_s_mu_betti1p1_vs_alg_conflicts_verdict", aud_jstr(interpret_spearman(ok_fn_mb, fn_mb_r, true)));
    aud_jobj_set(fn_j, "r_s_nl_ops_vs_alg_conflicts", aud_jdbl(fn_nl_r));
    aud_jobj_set(fn_j, "r_s_nl_ops_vs_alg_conflicts_verdict", aud_jstr(interpret_spearman(ok_fn_nl, fn_nl_r, true)));
    aud_jobj_set(fn_j, "r_s_mu_vs_rho_ir", aud_jdbl(fn_ir_mu_r));
    aud_jobj_set(fn_j, "r_s_mu_vs_rho_ir_verdict", aud_jstr(interpret_spearman(ok_fn_ir_mu, fn_ir_mu_r, true)));
    aud_jobj_set(fn_j, "r_s_mu_alg_vs_rho_ir", aud_jdbl(fn_ir_mua_r));
    aud_jobj_set(fn_j, "r_s_mu_alg_vs_rho_ir_verdict", aud_jstr(interpret_spearman(ok_fn_ir_mua, fn_ir_mua_r, true)));
    aud_jobj_set(fn_j, "r_s_mu_carry_alg_vs_rho_ir", aud_jdbl(fn_ir_muca_r));
    aud_jobj_set(fn_j, "r_s_mu_carry_alg_vs_rho_ir_verdict", aud_jstr(interpret_spearman(ok_fn_ir_muca, fn_ir_muca_r, true)));
    AudJson *fcls_arr = aud_jarr();
    for (size_t k = 0u; k < 3u; k++) {
        const FnClassAgg *a = &fagg[k];
        AudJson *co = aud_jobj();
        aud_jobj_set(co, "phase_class", aud_jstr(a->cls));
        aud_jobj_set(co, "count", aud_jint((int64_t)a->count));
        aud_jobj_set(co, "mean_mu", aud_jdbl(a->count ? (a->sum_mu / (double)a->count) : 0.0));
        aud_jobj_set(co, "mean_mu_alg", aud_jdbl(a->count ? (a->sum_mu_alg / (double)a->count) : 0.0));
        aud_jobj_set(co, "mean_mu_carry_alg", aud_jdbl(a->count ? (a->sum_mu_carry_alg / (double)a->count) : 0.0));
        aud_jobj_set(co, "mean_rho_ir", aud_jdbl(a->count ? (a->sum_rho_ir / (double)a->count) : 0.0));
        aud_jobj_set(co, "mean_betti1", aud_jdbl(a->count ? (a->sum_betti1 / (double)a->count) : 0.0));
        aud_jobj_set(co, "mean_alg_conflicts", aud_jdbl(a->count ? (a->sum_alg_conf / (double)a->count) : 0.0));
        aud_jobj_set(co, "pct_pos_alg_conflicts", aud_jdbl(a->count ? (100.0 * (double)a->pos_alg_conf / (double)a->count) : 0.0));
        aud_jarr_push(fcls_arr, co);
    }
    aud_jobj_set(fn_j, "phase_distribution", fcls_arr);
    AudJson *top_arr = aud_jarr();
    size_t topn = (n_all_fns < 10u) ? n_all_fns : 10u;
    for (size_t i = 0u; i < topn; i++) {
        const FnSample *fs = all_fns[i];
        AudJson *to = aud_jobj();
        aud_jobj_set(to, "repo", aud_jstr(fs->repo ? fs->repo : ""));
        aud_jobj_set(to, "fn_name", aud_jstr(fs->fn_name ? fs->fn_name : ""));
        aud_jobj_set(to, "linear_ops", aud_jint((int64_t)fs->linear_ops));
        aud_jobj_set(to, "carry_ops", aud_jint((int64_t)fs->carry_ops));
        aud_jobj_set(to, "mask_ops", aud_jint((int64_t)fs->mask_ops));
        aud_jobj_set(to, "alg_nl_ops", aud_jint((int64_t)fs->alg_nl_ops));
        aud_jobj_set(to, "ctrl_nl_ops", aud_jint((int64_t)fs->ctrl_nl_ops));
        aud_jobj_set(to, "nonlinear_ops", aud_jint((int64_t)fs->nonlinear_ops));
        aud_jobj_set(to, "mu", aud_jdbl(fs->mu));
        aud_jobj_set(to, "mu_alg", aud_jdbl(fs->mu_alg));
        aud_jobj_set(to, "mu_carry_alg", aud_jdbl(fs->mu_carry_alg));
        aud_jobj_set(to, "rho_ir", aud_jdbl(fs->rho_ir));
        aud_jobj_set(to, "betti1", aud_jint((int64_t)fs->betti1));
        aud_jobj_set(to, "interproc_inlines", aud_jint((int64_t)fs->interproc_inlines));
        aud_jobj_set(to, "gauss_solved", aud_jbool(fs->gauss_solved));
        aud_jobj_set(to, "provenance", aud_jstr(fs->gauss_solved ? "f2_gauss_exact" : "llvm_z3_exact"));
        aud_jobj_set(to, "z3_conflicts", aud_jint((int64_t)fs->z3_conflicts));
        aud_jobj_set(to, "alg_conflicts", aud_jint((int64_t)fs->alg_conflicts));
        aud_jobj_set(to, "z3_decisions", aud_jint((int64_t)fs->z3_decisions));
        aud_jobj_set(to, "z3_unknown", aud_jint((int64_t)fs->z3_unknown));
        aud_jobj_set(to, "phase_class", aud_jstr(fs->phase_class));
        aud_jarr_push(top_arr, to);
    }
    aud_jobj_set(fn_j, "top_conflict_functions", top_arr);
    aud_jobj_set(root_j, "function_level", fn_j);

    AudJson *corr = aud_jobj();
    aud_jobj_set(corr, "n_ch_repos", aud_jint((int64_t)n_all));
    aud_jobj_set(corr, "r_s_mu_betti1_vs_z3_conflicts", aud_jdbl(r_mb_z3));
    aud_jobj_set(corr, "r_s_mu_betti1_vs_z3_conflicts_verdict", aud_jstr(interpret_spearman(ok_r1, r_mb_z3, true)));
    aud_jobj_set(corr, "n_z3_probed", aud_jint((int64_t)n_z));
    aud_jobj_set(corr, "r_s_mu_betti1_vs_z3_conflicts_probed", aud_jdbl(r_mb_z3_sub));
    aud_jobj_set(corr, "r_s_mu_betti1_vs_z3_conflicts_probed_verdict", aud_jstr(interpret_spearman(ok_r1z, r_mb_z3_sub, true)));
    aud_jobj_set(corr, "r_s_mu_vs_rho_alpha", aud_jdbl(r_mu_rho));
    aud_jobj_set(corr, "r_s_mu_vs_rho_alpha_verdict", aud_jstr(interpret_spearman(ok_r2, r_mu_rho, true)));
    aud_jobj_set(corr, "r_s_mu_alg_vs_rho_alpha", aud_jdbl(r_mua_rho));
    aud_jobj_set(corr, "r_s_mu_alg_vs_rho_alpha_verdict", aud_jstr(interpret_spearman(ok_r2a, r_mua_rho, true)));
    aud_jobj_set(corr, "tu_n_z3_probed", aud_jint((int64_t)tu_n1));
    aud_jobj_set(corr, "tu_r_s_mu_betti1_vs_z3_conflicts", aud_jdbl(tu_r1));
    aud_jobj_set(corr, "tu_r_s_mu_betti1_vs_z3_conflicts_verdict", aud_jstr(interpret_spearman(ok_tu_r1, tu_r1, true)));
    aud_jobj_set(corr, "tu_n_all", aud_jint((int64_t)tu_n2));
    aud_jobj_set(corr, "tu_r_s_mu_vs_rho_alpha", aud_jdbl(tu_r2));
    aud_jobj_set(corr, "tu_r_s_mu_vs_rho_alpha_verdict", aud_jstr(interpret_spearman(ok_tu_r2, tu_r2, true)));
    aud_jobj_set(corr, "tu_linear_pod", aud_jint((int64_t)tu_lin));
    aud_jobj_set(corr, "tu_transitional", aud_jint((int64_t)tu_trn));
    aud_jobj_set(corr, "tu_nonlinear_np", aud_jint((int64_t)tu_np));
    aud_jobj_set(root_j, "spearman", corr);
    aud_jobj_set(root_j, "h1_cycle3_control", h1_j);

    if (out_json && *out_json) {
        char *js = aud_json_dump(root_j, true, false);
        if (js) {
            aud_write_file(out_json, js, strlen(js));
            free(js);
        }
    }
    if (out_md && *out_md) {
        char *md = render_phase_md("Nature Compression-to-NP Phase Scan Report (Debiased Branch-Only + Interproc v4.1)", rows, n,
                                   ok_r1, r_mb_z3, n_all,
                                   ok_r2, r_mu_rho, n_all,
                                   ok_r2a, r_mua_rho,
                                   ok_r1z, r_mb_z3_sub, n_z,
                                   ok_tu_r1, tu_r1, tu_n1,
                                   ok_tu_r2, tu_r2, tu_n2,
                                   tu_lin, tu_trn, tu_np,
                                   all_fns, n_all_fns, fagg,
                                   ok_fn_mu, fn_mu_r,
                                   ok_fn_mua, fn_mua_r,
                                   ok_fn_muca, fn_muca_r,
                                   ok_fn_algnl, fn_algnl_r,
                                   ok_fn_mb, fn_mb_r,
                                   ok_fn_nl, fn_nl_r,
                                   ok_fn_ir_mu, fn_ir_mu_r,
                                   ok_fn_ir_mua, fn_ir_mua_r,
                                   ok_fn_ir_muca, fn_ir_muca_r,
                                   interproc_depth, tot_inlines,
                                   h1_j, elapsed_ms);
        if (md) {
            aud_write_file(out_md, md, strlen(md));
            free(md);
        }
    }

    if (json_stdout) {
        char *js = aud_json_dump(root_j, true, false);
        printf("%s\n", js ? js : "{}");
        free(js);
    } else {
        printf("[AUDITOR-PHASE v%s] units=%zu files=%llu llvm=%llu fb=%llu fn_probes=%zu interproc=%u(inlines=%llu) gauss=%llu blindspot_conf=%llu alg_conf=%llu LINEAR_POD=%zu TRANSITIONAL=%zu NONLINEAR_NP=%zu NO_C_SOURCE=%zu (%.1f ms)\n",
               AUD_VERSION, n,
               (unsigned long long)total_files,
               (unsigned long long)total_llvm,
               (unsigned long long)total_fb,
               n_all_fns,
               interproc_depth,
               (unsigned long long)tot_inlines,
               (unsigned long long)tot_gauss,
               (unsigned long long)tot_blind,
               (unsigned long long)tot_alg_conf,
               c_lin, c_trn, c_np, c_none,
               elapsed_ms);
        printf("  [FN n=%zu] r_s(mu, alg_conf)=%.4f (%s) | r_s(mu_alg, alg_conf)=%.4f (%s) | r_s(mu_ca, alg_conf)=%.4f (%s) | r_s(mu*(b1+1), alg_conf)=%.4f (%s)\n",
               n_all_fns,
               fn_mu_r, interpret_spearman(ok_fn_mu, fn_mu_r, true),
               fn_mua_r, interpret_spearman(ok_fn_mua, fn_mua_r, true),
               fn_muca_r, interpret_spearman(ok_fn_muca, fn_muca_r, true),
               fn_mb_r, interpret_spearman(ok_fn_mb, fn_mb_r, true));
        printf("  [FN IR a-MDL n=%zu] r_s(mu, rho_ir)=%.4f (%s) | r_s(mu_alg, rho_ir)=%.4f (%s) | r_s(mu_ca, rho_ir)=%.4f (%s)\n",
               n_all_fns,
               fn_ir_mu_r, interpret_spearman(ok_fn_ir_mu, fn_ir_mu_r, true),
               fn_ir_mua_r, interpret_spearman(ok_fn_ir_mua, fn_ir_mua_r, true),
               fn_ir_muca_r, interpret_spearman(ok_fn_ir_muca, fn_ir_muca_r, true));
        printf("  [FN classes] LINEAR_POD=%zu TRANSITIONAL=%zu NONLINEAR_NP=%zu\n",
               fagg[0].count, fagg[1].count, fagg[2].count);
        printf("  r_s(mu*betti1, z3_conflicts) [repos n=%zu] = %.4f (%s)\n",
               n_all, r_mb_z3, interpret_spearman(ok_r1, r_mb_z3, true));
        printf("  r_s(mu, rho_alpha) [repos n=%zu] = %.4f (%s) | r_s(mu_alg, rho_alpha) = %.4f (%s) | [all TUs n=%zu] = %.4f (%s)\n",
               n_all, r_mu_rho, interpret_spearman(ok_r2, r_mu_rho, true),
               r_mua_rho, interpret_spearman(ok_r2a, r_mua_rho, true),
               tu_n2, tu_r2, interpret_spearman(ok_tu_r2, tu_r2, true));
    }

    int rc = 0;
    if (strict && (total_files == 0u || total_unknown > 0u)) rc = 1;

    aud_jfree(root_j);
    for (size_t i = 0u; i < n; i++) {
        free(rows[i].label);
        free(rows[i].tus);
        if (rows[i].fns) {
            for (size_t j = 0u; j < rows[i].nfns; j++) {
                free(rows[i].fns[j].repo);
                free(rows[i].fns[j].fn_name);
            }
            free(rows[i].fns);
        }
    }
    free(rows);
    free(all_fns);
    free(fn_mu_arr); free(fn_mua_arr); free(fn_muca_arr); free(fn_rhoir_arr); free(fn_algnl_arr);
    free(fn_mb_arr); free(fn_nl_arr); free(fn_algz_arr);
    free(mb_all); free(z3_all); free(mu_all); free(mua_all); free(rho_all);
    free(mb_z); free(z3_z);
    free(tu_mb); free(tu_z3); free(tu_mu); free(tu_rho);
    aud_sv_free(&paths);
    aud_sv_free(&labels);
    free(clang);
    return rc;
}

#endif /* !AUD_WASM_FREESTANDING */
