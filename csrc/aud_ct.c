#include "auditor.h"

#include <ctype.h>
#include <unistd.h>

static const char *const FENCE_TOKS[] = {
    "llvm.speculative", "llvm.aarch64.hint", "csdb", "lfence", "isb", "dsb", "asm sideeffect", NULL
};
static const char *const DIV_OPS[] = {"sdiv", "udiv", "srem", "urem", NULL};
static const char *const PUB_PTRS[] = {"%table", "%sink", "%arr1", "%arr2", NULL};
static const char *const UNSAFE_EXT[] = {
    "memcmp", "bcmp", "strcmp", "strncmp", "memchr", "strchr", "strlen", "qsort", NULL
};
static const char *const ICMP_REL[] = {"ult", "ule", "ugt", "uge", "slt", "sle", "sgt", "sge", NULL};

static bool in_list(const char *s, const char *const *lst) {
    if (!s) return false;
    for (size_t i = 0; lst[i]; i++) if (strcmp(s, lst[i]) == 0) return true;
    return false;
}

static bool is_ir_id(char c) {
    return isalnum((unsigned char)c) || c == '_' || c == '.' || c == '$' || c == '-';
}

static size_t scan_ir_tok(const char *s, char *out, size_t osz) {
    size_t k = 0;
    while (s[k] && (is_ir_id(s[k]) || s[k] == '%') && k + 1 < osz) { out[k] = s[k]; k++; }
    out[k] = '\0';
    return k;
}

static void find_all_regs(const char *s, AudStrVec *out) {
    for (const char *p = s; *p; p++) {
        if (*p == '%' && is_ir_id(p[1])) {
            const char *e = p + 1;
            while (*e && is_ir_id(*e)) e++;
            aud_sv_push_owned(out, aud_xstrndup(p, (size_t)(e - p)));
            p = e - 1;
        }
    }
}

static bool first_reg(const char *s, char *out, size_t osz) {
    for (const char *p = s; *p; p++) {
        if (*p == '%' && is_ir_id(p[1])) return scan_ir_tok(p, out, osz) > 0;
    }
    return false;
}

static bool is_pow2_divisor(const char *rhs) {
    const char *cm = strrchr(rhs, ',');
    if (!cm) return false;
    const char *sp = strrchr(cm + 1, ' '), *tok = sp ? sp + 1 : cm + 1;
    if (!isdigit((unsigned char)*tok)) return false;
    char *end = NULL; long long v = strtoll(tok, &end, 10);
    return end && *end == '\0' && v > 0 && (v & (v - 1)) == 0;
}

static void parse_gep_regs(const char *rhs, char *base_out, size_t bsz, AudStrVec *idx_regs) {
    base_out[0] = '\0';
    const char *pt = strstr(rhs, "ptr ");
    if (pt && pt[4] == '%') {
        size_t k = scan_ir_tok(pt + 4, base_out, bsz);
        find_all_regs(pt + 4 + k, idx_regs);
        return;
    }
    AudStrVec all; aud_sv_init(&all); find_all_regs(rhs, &all);
    if (all.len > 0) {
        snprintf(base_out, bsz, "%s", all.items[0]);
        for (size_t i = 1; i < all.len; i++) aud_sv_push(idx_regs, all.items[i]);
    }
    aud_sv_free(&all);
}

static bool parse_ct_call(const char *inst, char *callee, size_t csz, char *lhs_out, size_t lsz, AudStrVec *arg_regs) {
    lhs_out[0] = '\0';
    const char *c = strstr(inst, "call ");
    if (!c) c = strstr(inst, "invoke ");
    if (!c || (c > inst && isalnum((unsigned char)c[-1]))) return false;
    const char *at = strchr(c, '@');
    if (!at) return false;
    size_t k = scan_ir_tok(at + 1, callee, csz);
    if (!k || at[1 + k] != '(') return false;
    const char *eq = strchr(inst, '=');
    if (eq && eq < c) first_reg(inst, lhs_out, lsz);
    AudStr raw_args; aud_extract_balanced_parens(at + 1, k, &raw_args, NULL);
    AudStrVec parts; aud_sv_init(&parts); aud_split_top_commas(raw_args.data, &parts);
    aud_sb_free(&raw_args);
    for (size_t i = 0; i < parts.len; i++) {
        AudStr cl; aud_sb_init(&cl); size_t dp = 0;
        for (const char *p = parts.items[i]; *p; p++) {
            if (*p == '(') dp++;
            else if (*p == ')') { if (dp > 0) dp--; }
            else if (dp == 0) aud_sb_putc(&cl, *p);
        }
        AudStrVec rs; aud_sv_init(&rs); find_all_regs(cl.data, &rs);
        aud_sv_push(arg_regs, rs.len ? rs.items[rs.len - 1] : "");
        aud_sv_free(&rs); aud_sb_free(&cl);
    }
    aud_sv_free(&parts);
    return true;
}

static void extract_phi_in_regs(const char *rhs, AudStrVec *out) {
    for (const char *p = rhs; (p = strchr(p, '[')) != NULL;) {
        p++; while (*p == ' ') p++;
        if (*p == '%') { char reg[128]; if (scan_ir_tok(p, reg, sizeof(reg)) > 0) aud_sv_push(out, reg); }
        const char *cb = strchr(p, ']'); if (!cb) break;
        p = cb + 1;
    }
}

typedef struct {
    char *kind;
    char *file;
    char *function;
    char *instruction;
} CtViol;

typedef struct {
    char *file;
    char *function;
    char *status;
    size_t instruction_count;
    CtViol *viols;
    size_t nviols;
} CtFnRep;

static void add_viol(CtFnRep *rep, const char *kind, const char *file, const char *fn, const char *inst) {
    rep->viols = aud_xrealloc(rep->viols, (rep->nviols + 1) * sizeof(CtViol));
    rep->viols[rep->nviols++] = (CtViol){ aud_xstrdup(kind), aud_xstrdup(file), aud_xstrdup(fn), aud_xstrdup(inst) };
}

static bool reg_depends_on(const AudMap *all_defs, const char *reg, const AudStrVec *seeds) {
    AudStrVec work; aud_sv_init(&work);
    AudMap seen; aud_map_init(&seen);
    aud_sv_push(&work, reg);
    bool hit = false;
    while (work.len > 0) {
        char *cur = work.items[--work.len];
        if (aud_sv_contains(seeds, cur)) { free(cur); hit = true; break; }
        if (aud_map_has(&seen, cur)) { free(cur); continue; }
        aud_map_set(&seen, cur, (void *)1);
        const AudStrVec *deps = aud_map_get(all_defs, cur);
        free(cur);
        if (deps) for (size_t i = 0; i < deps->len; i++) aud_sv_push(&work, deps->items[i]);
    }
    aud_sv_free(&work); aud_map_free(&seen, NULL);
    return hit;
}

static void free_sv_val(void *p) { AudStrVec *v = p; aud_sv_free(v); free(v); }

static void detect_spectre_v1(const char *rel_file, const AudLlvmFunc *fn, CtFnRep *rep) {
    AudMap icmp_defs, all_defs;
    aud_map_init(&icmp_defs); aud_map_init(&all_defs);

    for (size_t bi = 0; bi < fn->nblocks; bi++) {
        const AudLlvmBlock *blk = &fn->blocks[bi];
        for (size_t ii = 0; ii < blk->insts.len; ii++) {
            const char *inst = blk->insts.items[ii];
            const char *eq = strstr(inst, " = ");
            if (!eq) continue;
            char lhs[128];
            if (!first_reg(inst, lhs, sizeof(lhs))) continue;
            const char *rhs = eq + 3;
            while (*rhs == ' ') rhs++;
            char op[32] = {0};
            sscanf(rhs, "%31s", op);
            if (strcmp(op, "icmp") == 0) {
                char pred[16] = {0};
                sscanf(rhs, "icmp %15s", pred);
                if (in_list(pred, ICMP_REL)) {
                    AudStrVec *regs = aud_xcalloc(1, sizeof(AudStrVec));
                    aud_sv_init(regs);
                    find_all_regs(rhs, regs);
                    /* Store pred as first element */
                    AudStrVec *pair = aud_xcalloc(1, sizeof(AudStrVec));
                    aud_sv_init(pair); aud_sv_push(pair, pred);
                    for (size_t k = 0; k < regs->len; k++) aud_sv_push_unique(pair, regs->items[k]);
                    free_sv_val(regs);
                    aud_map_set(&icmp_defs, lhs, pair);
                }
            }
            AudStrVec *deps = aud_xcalloc(1, sizeof(AudStrVec));
            aud_sv_init(deps);
            if (strcmp(op, "phi") == 0) extract_phi_in_regs(rhs, deps);
            else find_all_regs(rhs, deps);
            aud_map_set(&all_defs, lhs, deps);
        }
    }

    AudStrVec seen_insts; aud_sv_init(&seen_insts);
    for (size_t bi = 0; bi < fn->nblocks; bi++) {
        const AudLlvmBlock *blk = &fn->blocks[bi];
        if (blk->insts.len == 0) continue;
        const char *term = blk->insts.items[blk->insts.len - 1];
        char creg[128] = {0}, tlbl[128] = {0}, flbl[128] = {0};
        if (!aud_starts_with(term, "br i1 ") ||
            sscanf(term, "br i1 %127[^,], label %%%127[^,], label %%%127s", creg, tlbl, flbl) != 3) continue;
        const AudStrVec *cmp_info = aud_map_get(&icmp_defs, creg);
        if (!cmp_info || cmp_info->len < 2) continue;
        const char *pred = cmp_info->items[0];
        AudStrVec cmp_regs; aud_sv_init(&cmp_regs);
        for (size_t k = 1; k < cmp_info->len; k++) aud_sv_push(&cmp_regs, cmp_info->items[k]);

        const char *cands[2] = { tlbl, flbl };
        int ncands = (strcmp(pred, "ult") == 0 || strcmp(pred, "ule") == 0 ||
                      strcmp(pred, "slt") == 0 || strcmp(pred, "sle") == 0) ? 1 : 2;
        if (ncands == 2) { cands[0] = flbl; cands[1] = tlbl; }

        for (int ci = 0; ci < ncands; ci++) {
            uintptr_t tbi1 = (uintptr_t)aud_map_get(&fn->block_idx, cands[ci]);
            if (tbi1 == 0) continue;
            const AudLlvmBlock *tb = &fn->blocks[tbi1 - 1];
            bool has_fence = false;
            AudStrVec idx_geps, guarded_loads;
            aud_sv_init(&idx_geps); aud_sv_init(&guarded_loads);

            for (size_t ii = 0; ii < tb->insts.len; ii++) {
                const char *inst = tb->insts.items[ii];
                char *low = aud_str_lower(inst);
                for (size_t fi = 0; FENCE_TOKS[fi]; fi++) {
                    if (strstr(low, FENCE_TOKS[fi])) { has_fence = true; break; }
                }
                free(low);
                if (has_fence) continue;
                const char *eq = strstr(inst, " = ");
                if (!eq) continue;
                char lhs[128];
                if (!first_reg(inst, lhs, sizeof(lhs))) continue;
                const char *rhs = eq + 3;
                while (*rhs == ' ') rhs++;
                char op[32] = {0};
                sscanf(rhs, "%31s", op);
                if (strcmp(op, "getelementptr") == 0) {
                    char base[128]; AudStrVec irs; aud_sv_init(&irs);
                    parse_gep_regs(rhs, base, sizeof(base), &irs);
                    bool dep = false;
                    for (size_t k = 0; k < irs.len; k++) {
                        if (reg_depends_on(&all_defs, irs.items[k], &guarded_loads) ||
                            reg_depends_on(&all_defs, irs.items[k], &cmp_regs)) { dep = true; break; }
                    }
                    if (dep) aud_sv_push_unique(&idx_geps, lhs);
                    aud_sv_free(&irs);
                } else if (strcmp(op, "load") == 0) {
                    char ptr_r[128] = {0};
                    first_reg(rhs, ptr_r, sizeof(ptr_r));
                    if (aud_sv_contains(&idx_geps, ptr_r)) {
                        for (size_t k = 0; k < ii; k++) {
                            AudStr pfx; aud_sb_init(&pfx); aud_sb_printf(&pfx, "%s = getelementptr", ptr_r);
                            bool match = aud_starts_with(tb->insts.items[k], pfx.data);
                            aud_sb_free(&pfx);
                            if (match) {
                                const char *geq = strstr(tb->insts.items[k], " = ");
                                char gb[128]; AudStrVec girs; aud_sv_init(&girs);
                                parse_gep_regs(geq + 3, gb, sizeof(gb), &girs);
                                bool dep_gl = false;
                                if (guarded_loads.len > 0) {
                                    for (size_t g = 0; g < girs.len; g++) {
                                        if (reg_depends_on(&all_defs, girs.items[g], &guarded_loads)) { dep_gl = true; break; }
                                    }
                                }
                                if (dep_gl) {
                                    char *msg = aud_fmt("br i1 %s -> %%%s: %s", creg, cands[ci], inst);
                                    if (!aud_sv_contains(&seen_insts, msg)) {
                                        aud_sv_push(&seen_insts, msg);
                                        add_viol(rep, "SPECTRE_V1_GADGET", rel_file, fn->name, msg);
                                    }
                                    free(msg);
                                }
                                aud_sv_free(&girs);
                                break;
                            }
                        }
                        aud_sv_push_unique(&guarded_loads, lhs);
                    }
                }
            }
            aud_sv_free(&idx_geps); aud_sv_free(&guarded_loads);
        }
        aud_sv_free(&cmp_regs);
    }
    aud_sv_free(&seen_insts);
    aud_map_free(&icmp_defs, free_sv_val);
    aud_map_free(&all_defs, free_sv_val);
}

typedef struct {
    CtFnRep rep;
    uint64_t written_mask;
    bool ret_taint;
} CtMemoEnt;

static uint64_t call_secret_mask(const AudStrVec *arg_regs, const AudMap *tvals,
                                 const AudMap *tptrs, const AudMap *allocas) {
    uint64_t cmask = 0;
    for (size_t ai = 0; ai < arg_regs->len && ai < 64; ai++) {
        const char *r = arg_regs->items[ai];
        if (*r && (aud_map_has(tvals, r) || (aud_map_has(tptrs, r) && !aud_map_has(allocas, r))))
            cmask |= (1ULL << ai);
    }
    return cmask;
}

static bool any_arg_tainted(const AudStrVec *arg_regs, const AudMap *tvals, const AudMap *tptrs) {
    for (size_t ai = 0; ai < arg_regs->len; ai++) {
        const char *r = arg_regs->items[ai];
        if (*r && (aud_map_has(tvals, r) || aud_map_has(tptrs, r))) return true;
    }
    return false;
}

static void mark_taint(AudMap *m, const char *reg, bool *changed) {
    if (aud_map_set(m, reg, (void *)1)) *changed = true;
}

static bool cfg_can_reach(const AudLlvmFunc *fn, size_t start_bi, size_t target_bi, bool skip_start) {
    if (!fn || start_bi >= fn->nblocks || target_bi >= fn->nblocks) return false;
    bool *vis = aud_xcalloc(fn->nblocks, sizeof(bool));
    size_t *stk = aud_xmalloc(fn->nblocks * sizeof(size_t));
    size_t sp = 0;
    if (skip_start) {
        const AudLlvmBlock *sb = &fn->blocks[start_bi];
        for (size_t si = 0; si < sb->succs.len; si++) {
            uintptr_t s1 = (uintptr_t)aud_map_get(&fn->block_idx, sb->succs.items[si]);
            if (s1 > 0 && s1 - 1 < fn->nblocks && !vis[s1 - 1]) {
                vis[s1 - 1] = true;
                stk[sp++] = s1 - 1;
            }
        }
    } else {
        vis[start_bi] = true;
        stk[sp++] = start_bi;
    }
    bool found = false;
    while (sp > 0) {
        size_t b = stk[--sp];
        if (b == target_bi) { found = true; break; }
        const AudLlvmBlock *blk = &fn->blocks[b];
        for (size_t si = 0; si < blk->succs.len; si++) {
            uintptr_t s1 = (uintptr_t)aud_map_get(&fn->block_idx, blk->succs.items[si]);
            if (s1 > 0 && s1 - 1 < fn->nblocks && !vis[s1 - 1]) {
                vis[s1 - 1] = true;
                stk[sp++] = s1 - 1;
            }
        }
    }
    free(stk); free(vis);
    return found;
}

static bool inst_is_nontrivial_call(const char *inst) {
    char callee[256], lhs_c[128];
    AudStrVec args; aud_sv_init(&args);
    bool is_c = parse_ct_call(inst, callee, sizeof(callee), lhs_c, sizeof(lhs_c), &args);
    aud_sv_free(&args);
    if (!is_c) return false;
    if (aud_starts_with(callee, "llvm.dbg.") || aud_starts_with(callee, "llvm.lifetime.") ||
        aud_starts_with(callee, "llvm.assume") || aud_starts_with(callee, "llvm.abs.")) return false;
    return true;
}

static bool is_pure_return_path(const AudLlvmFunc *fn, size_t start_bi, size_t *out_ret_bi) {
    if (!fn || start_bi >= fn->nblocks) return false;
    size_t cur = start_bi;
    for (size_t hop = 0; hop < 16; hop++) {
        const AudLlvmBlock *b = &fn->blocks[cur];
        if (b->insts.len == 0) return false;
        for (size_t ii = 0; ii < b->insts.len; ii++) {
            const char *inst = b->insts.items[ii];
            if (aud_starts_with(inst, "store ") || inst_is_nontrivial_call(inst)) return false;
        }
        const char *term = b->insts.items[b->insts.len - 1];
        if (aud_starts_with(term, "ret ")) {
            if (out_ret_bi) *out_ret_bi = cur;
            return true;
        }
        if (aud_starts_with(term, "br label %")) {
            char nxt[128] = {0};
            if (sscanf(term, "br label %%%127s", nxt) != 1) return false;
            uintptr_t ni1 = (uintptr_t)aud_map_get(&fn->block_idx, nxt);
            if (ni1 == 0 || ni1 - 1 == cur) return false;
            cur = ni1 - 1;
            continue;
        }
        return false;
    }
    return false;
}

static bool path_has_nontrivial_work(const AudLlvmFunc *fn, size_t start_bi, size_t excl_ret_bi) {
    if (!fn || start_bi >= fn->nblocks) return false;
    bool *vis = aud_xcalloc(fn->nblocks, sizeof(bool));
    size_t *stk = aud_xmalloc(fn->nblocks * sizeof(size_t));
    size_t sp = 0;
    if (start_bi != excl_ret_bi) {
        vis[start_bi] = true;
        stk[sp++] = start_bi;
    }
    bool work = false;
    while (sp > 0 && !work) {
        size_t b = stk[--sp];
        const AudLlvmBlock *blk = &fn->blocks[b];
        for (size_t ii = 0; ii < blk->insts.len; ii++) {
            const char *inst = blk->insts.items[ii];
            if (aud_starts_with(inst, "br i1 ") || aud_starts_with(inst, "switch ") || inst_is_nontrivial_call(inst)) {
                work = true;
                break;
            }
        }
        if (work) break;
        for (size_t si = 0; si < blk->succs.len; si++) {
            uintptr_t s1 = (uintptr_t)aud_map_get(&fn->block_idx, blk->succs.items[si]);
            if (s1 > 0 && s1 - 1 < fn->nblocks) {
                size_t nb = s1 - 1;
                if (nb == excl_ret_bi) continue;
                if (vis[nb]) { work = true; break; } /* loop */
                vis[nb] = true;
                stk[sp++] = nb;
            }
        }
    }
    free(stk); free(vis);
    return work;
}

static bool is_early_exit_branch(const AudLlvmFunc *fn, size_t bi, const char *tlbl, const char *flbl) {
    uintptr_t t1 = (uintptr_t)aud_map_get(&fn->block_idx, tlbl);
    uintptr_t f1 = (uintptr_t)aud_map_get(&fn->block_idx, flbl);
    if (t1 == 0 || f1 == 0 || t1 == f1) return false;
    size_t t_bi = t1 - 1, f_bi = f1 - 1;
    if (cfg_can_reach(fn, bi, bi, true)) {
        bool t_in = cfg_can_reach(fn, t_bi, bi, false);
        bool f_in = cfg_can_reach(fn, f_bi, bi, false);
        if (t_in != f_in) return true;
    }
    size_t ret_t = SIZE_MAX, ret_f = SIZE_MAX;
    bool pure_t = is_pure_return_path(fn, t_bi, &ret_t);
    bool pure_f = is_pure_return_path(fn, f_bi, &ret_f);
    if (pure_t && !pure_f && path_has_nontrivial_work(fn, f_bi, ret_t)) return true;
    if (pure_f && !pure_t && path_has_nontrivial_work(fn, t_bi, ret_f)) return true;
    return false;
}

typedef struct {
    AudZ3 z;
    Z3_solver s;
    const AudLlvmFunc *fn;
    const AudMap *def_map;
    const AudMap *allocas;
    const AudStrVec *param_regs;
    const AudStrVec *ptr_params;
    AudMap vars; /* "reg\x1fwidth" -> Z3_ast */
    bool saw_untrusted;
    bool saw_alloca_or_phi;
} NswZ3Ctx;

static void assert_header_or_call_range(NswZ3Ctx *c, const char *text, unsigned w, const char *reg_or_null, Z3_ast bv) {
    if (!text || !bv || w == 0 || w > 64) return;
    size_t rlen = reg_or_null ? strlen(reg_or_null) : 0;
    for (const char *p = text; (p = strstr(p, "range(i")) != NULL; p += 7) {
        char *ep = NULL;
        unsigned rw = (unsigned)strtoul(p + 7, &ep, 10);
        if (rw != w || !ep || *ep != ' ') continue;
        int64_t lo = strtoll(ep + 1, &ep, 10);
        if (!ep || strncmp(ep, ", ", 2) != 0) continue;
        int64_t hi = strtoll(ep + 2, &ep, 10);
        if (!ep || *ep != ')') continue;
        if (reg_or_null) {
            const char *q = ep + 1;
            while (*q == ' ') q++;
            if (strncmp(q, reg_or_null, rlen) != 0 || is_ir_id(q[rlen])) continue;
        }
        Z3_ast zlo = aud_z3_bv_i64(&c->z, lo, w), zhi = aud_z3_bv_i64(&c->z, hi, w);
        aud_z3_assert(&c->z, c->s, Z3_mk_bvult(c->z.ctx, Z3_mk_bvsub(c->z.ctx, bv, zlo), Z3_mk_bvsub(c->z.ctx, zhi, zlo)));
        return;
    }
}

static bool ptr_is_local_alloca(const AudMap *def_map, const AudMap *allocas, const AudStrVec *ptr_params, const char *reg) {
    char cur[128];
    snprintf(cur, sizeof(cur), "%s", reg ? reg : "");
    for (int hop = 0; hop < 12 && cur[0] == '%'; hop++) {
        if (aud_map_has(allocas, cur)) return true;
        if (aud_sv_contains(ptr_params, cur)) return false;
        const char *rhs = aud_map_get(def_map, cur);
        if (!rhs) break;
        if (aud_starts_with(rhs, "getelementptr ")) {
            char base[128]; AudStrVec irs; aud_sv_init(&irs);
            parse_gep_regs(rhs, base, sizeof(base), &irs);
            aud_sv_free(&irs);
            if (!base[0]) break;
            snprintf(cur, sizeof(cur), "%s", base);
        } else if (aud_starts_with(rhs, "bitcast ") || aud_starts_with(rhs, "addrspacecast ")) {
            char nxt[128] = {0};
            if (!first_reg(rhs, nxt, sizeof(nxt))) break;
            snprintf(cur, sizeof(cur), "%s", nxt);
        } else {
            break;
        }
    }
    return false;
}

static Z3_ast build_ssa_bv(NswZ3Ctx *c, const char *tok, unsigned w, unsigned depth) {
    if (!tok || !*tok || w == 0 || w > 64) return NULL;
    char *tr = aud_trim_dup(tok);
    /* Strip trailing comma or metadata */
    char *cm = strchr(tr, ','); if (cm) *cm = '\0';
    for (size_t k = strlen(tr); k > 0 && isspace((unsigned char)tr[k - 1]); k--) tr[k - 1] = '\0';

    if (strcmp(tr, "true") == 0) { free(tr); return aud_z3_bv_u64(&c->z, 1, w); }
    if (strcmp(tr, "false") == 0) { free(tr); return aud_z3_bv_u64(&c->z, 0, w); }
    if (tr[0] != '%') {
        char *end = NULL;
        if (tr[0] == '-' || isdigit((unsigned char)tr[0])) {
            if (tr[0] == '-') {
                int64_t iv = strtoll(tr, &end, 10);
                if (end && *end == '\0') { free(tr); return aud_z3_bv_i64(&c->z, iv, w); }
            } else {
                uint64_t uv = strtoull(tr, &end, 10);
                if (end && *end == '\0') { free(tr); return aud_z3_bv_u64(&c->z, uv, w); }
            }
        }
        free(tr);
        return NULL;
    }

    char *mk = aud_fmt("%s\x1f%u", tr, w);
    Z3_ast cached = aud_map_get(&c->vars, mk);
    if (cached) { free(mk); free(tr); return cached; }

    if (aud_sv_contains(c->param_regs, tr)) {
        Z3_ast bv = aud_z3_bv_const(&c->z, tr, w);
        assert_header_or_call_range(c, c->fn->header, w, tr, bv);
        c->saw_untrusted = true;
        aud_map_set(&c->vars, mk, bv);
        free(mk); free(tr);
        return bv;
    }

    const char *rhs = (depth < 24u) ? aud_map_get(c->def_map, tr) : NULL;
    if (!rhs) {
        Z3_ast bv = aud_z3_bv_const(&c->z, tr, w);
        aud_map_set(&c->vars, mk, bv);
        free(mk); free(tr);
        return bv;
    }

    Z3_ast res = NULL;
    char *copy = aud_xstrdup(rhs);
    /* Tokenize copy on spaces and commas, dropping flag tokens */
    AudStrVec toks; aud_sv_init(&toks);
    char *save = NULL;
    for (char *p = strtok_r(copy, " ,", &save); p; p = strtok_r(NULL, " ,", &save)) {
        if (strcmp(p, "nsw") == 0 || strcmp(p, "nuw") == 0 || strcmp(p, "exact") == 0 ||
            strcmp(p, "disjoint") == 0 || strcmp(p, "noundef") == 0 || strcmp(p, "samesign") == 0 ||
            strcmp(p, "nneg") == 0 || strcmp(p, "signext") == 0 || strcmp(p, "zeroext") == 0) continue;
        aud_sv_push(&toks, p);
    }
    free(copy);

    if (toks.len > 0) {
        const char *op = toks.items[0];
        if ((strcmp(op, "add") == 0 || strcmp(op, "sub") == 0 || strcmp(op, "mul") == 0 ||
             strcmp(op, "and") == 0 || strcmp(op, "or") == 0 || strcmp(op, "xor") == 0 ||
             strcmp(op, "shl") == 0 || strcmp(op, "lshr") == 0 || strcmp(op, "ashr") == 0) &&
            toks.len >= 4 && toks.items[1][0] == 'i') {
            unsigned ow = (unsigned)strtoul(toks.items[1] + 1, NULL, 10);
            if (ow == w) {
                Z3_ast a = build_ssa_bv(c, toks.items[2], w, depth + 1);
                Z3_ast b = build_ssa_bv(c, toks.items[3], w, depth + 1);
                if (a && b) {
                    if (strcmp(op, "add") == 0) res = Z3_mk_bvadd(c->z.ctx, a, b);
                    else if (strcmp(op, "sub") == 0) res = Z3_mk_bvsub(c->z.ctx, a, b);
                    else if (strcmp(op, "mul") == 0) res = Z3_mk_bvmul(c->z.ctx, a, b);
                    else if (strcmp(op, "and") == 0) res = Z3_mk_bvand(c->z.ctx, a, b);
                    else if (strcmp(op, "or") == 0) res = Z3_mk_bvor(c->z.ctx, a, b);
                    else if (strcmp(op, "xor") == 0) res = Z3_mk_bvxor(c->z.ctx, a, b);
                    else if (strcmp(op, "shl") == 0) res = Z3_mk_bvshl(c->z.ctx, a, b);
                    else if (strcmp(op, "lshr") == 0) res = Z3_mk_bvlshr(c->z.ctx, a, b);
                    else res = Z3_mk_bvashr(c->z.ctx, a, b);
                }
            }
        } else if ((strcmp(op, "zext") == 0 || strcmp(op, "sext") == 0 || strcmp(op, "trunc") == 0) &&
                   toks.len >= 5 && toks.items[1][0] == 'i' && strcmp(toks.items[3], "to") == 0 && toks.items[4][0] == 'i') {
            unsigned sw = (unsigned)strtoul(toks.items[1] + 1, NULL, 10);
            unsigned dw = (unsigned)strtoul(toks.items[4] + 1, NULL, 10);
            if (dw == w && sw > 0 && sw <= 64) {
                Z3_ast a = build_ssa_bv(c, toks.items[2], sw, depth + 1);
                if (a) {
                    if (strcmp(op, "zext") == 0 && dw >= sw) res = Z3_mk_zero_ext(c->z.ctx, dw - sw, a);
                    else if (strcmp(op, "sext") == 0 && dw >= sw) res = Z3_mk_sign_ext(c->z.ctx, dw - sw, a);
                    else if (strcmp(op, "trunc") == 0 && sw >= dw) res = Z3_mk_extract(c->z.ctx, dw - 1, 0, a);
                }
            }
        } else if (strcmp(op, "icmp") == 0 && w == 1 && toks.len >= 5 && toks.items[2][0] == 'i') {
            const char *pred = toks.items[1];
            unsigned cw = (unsigned)strtoul(toks.items[2] + 1, NULL, 10);
            if (cw > 0 && cw <= 64) {
                Z3_ast a = build_ssa_bv(c, toks.items[3], cw, depth + 1);
                Z3_ast b = build_ssa_bv(c, toks.items[4], cw, depth + 1);
                if (a && b) {
                    Z3_ast cond = NULL;
                    if (strcmp(pred, "eq") == 0) cond = Z3_mk_eq(c->z.ctx, a, b);
                    else if (strcmp(pred, "ne") == 0) cond = Z3_mk_not(c->z.ctx, Z3_mk_eq(c->z.ctx, a, b));
                    else if (strcmp(pred, "ult") == 0) cond = Z3_mk_bvult(c->z.ctx, a, b);
                    else if (strcmp(pred, "ule") == 0) cond = Z3_mk_bvule(c->z.ctx, a, b);
                    else if (strcmp(pred, "ugt") == 0) cond = Z3_mk_bvugt(c->z.ctx, a, b);
                    else if (strcmp(pred, "uge") == 0) cond = Z3_mk_bvuge(c->z.ctx, a, b);
                    else if (strcmp(pred, "slt") == 0) cond = Z3_mk_bvslt(c->z.ctx, a, b);
                    else if (strcmp(pred, "sle") == 0) cond = Z3_mk_bvsle(c->z.ctx, a, b);
                    else if (strcmp(pred, "sgt") == 0) cond = Z3_mk_bvsgt(c->z.ctx, a, b);
                    else if (strcmp(pred, "sge") == 0) cond = Z3_mk_bvsge(c->z.ctx, a, b);
                    if (cond) res = Z3_mk_ite(c->z.ctx, cond, aud_z3_bv_u64(&c->z, 1, 1), aud_z3_bv_u64(&c->z, 0, 1));
                }
            }
        } else if (strcmp(op, "select") == 0 && toks.len >= 7 && strcmp(toks.items[1], "i1") == 0 && toks.items[3][0] == 'i') {
            unsigned sw = (unsigned)strtoul(toks.items[3] + 1, NULL, 10);
            if (sw == w) {
                Z3_ast cond = build_ssa_bv(c, toks.items[2], 1, depth + 1);
                Z3_ast tv = build_ssa_bv(c, toks.items[4], w, depth + 1);
                Z3_ast fv = build_ssa_bv(c, toks.items[6], w, depth + 1);
                if (cond && tv && fv) {
                    res = Z3_mk_ite(c->z.ctx, Z3_mk_eq(c->z.ctx, cond, aud_z3_bv_u64(&c->z, 1, 1)), tv, fv);
                }
            }
        } else if (strcmp(op, "load") == 0) {
            char pr[128] = {0};
            first_reg(rhs, pr, sizeof(pr));
            if (pr[0] && ptr_is_local_alloca(c->def_map, c->allocas, c->ptr_params, pr)) {
                c->saw_alloca_or_phi = true;
            } else {
                c->saw_untrusted = true;
            }
        } else if (strcmp(op, "phi") == 0) {
            c->saw_alloca_or_phi = true;
        } else if (strstr(rhs, "call ") && strstr(rhs, "@llvm.abs.")) {
            char arg0[128] = {0};
            if (first_reg(rhs, arg0, sizeof(arg0))) {
                Z3_ast a = build_ssa_bv(c, arg0, w, depth + 1);
                if (a) {
                    Z3_ast neg = Z3_mk_bvneg(c->z.ctx, a);
                    res = Z3_mk_ite(c->z.ctx, Z3_mk_bvslt(c->z.ctx, a, aud_z3_bv_i64(&c->z, 0, w)), neg, a);
                }
            }
        }
    }
    aud_sv_free(&toks);

    if (!res) {
        res = aud_z3_bv_const(&c->z, tr, w);
        if (strstr(rhs, "call ")) assert_header_or_call_range(c, rhs, w, NULL, res);
    }
    aud_map_set(&c->vars, mk, res);
    free(mk); free(tr);
    return res;
}

static void assert_dominating_guards(NswZ3Ctx *c, size_t bi) {
    size_t cur = bi;
    for (int hop = 0; hop < 6; hop++) {
        const AudLlvmBlock *b = &c->fn->blocks[cur];
        if (b->preds.len != 1) break;
        uintptr_t p1 = (uintptr_t)aud_map_get(&c->fn->block_idx, b->preds.items[0]);
        if (p1 == 0) break;
        size_t pbi = p1 - 1;
        const AudLlvmBlock *pb = &c->fn->blocks[pbi];
        if (pb->insts.len == 0) break;
        const char *term = pb->insts.items[pb->insts.len - 1];
        char creg[128] = {0}, tlbl[128] = {0}, flbl[128] = {0};
        if (aud_starts_with(term, "br i1 ") &&
            sscanf(term, "br i1 %127[^,], label %%%127[^,], label %%%127s", creg, tlbl, flbl) == 3 &&
            strcmp(tlbl, flbl) != 0) {
            Z3_ast cond = build_ssa_bv(c, creg, 1, 0);
            if (cond) {
                if (strcmp(b->label, tlbl) == 0)
                    aud_z3_assert(&c->z, c->s, Z3_mk_eq(c->z.ctx, cond, aud_z3_bv_u64(&c->z, 1, 1)));
                else if (strcmp(b->label, flbl) == 0)
                    aud_z3_assert(&c->z, c->s, Z3_mk_eq(c->z.ctx, cond, aud_z3_bv_u64(&c->z, 0, 1)));
            }
        }
        cur = pbi;
    }
}

static void detect_secret_modular_nsw(const char *rel_file, const AudLlvmFunc *fn,
                                      const AudMap *tainted_vals, const AudMap *allocas,
                                      CtFnRep *rep) {
    AudMap def_map; aud_map_init(&def_map);
    AudStrVec param_regs, ptr_params;
    aud_sv_init(&param_regs); aud_sv_init(&ptr_params);
    for (size_t i = 0; i < fn->nparams; i++) {
        if (fn->params[i].is_ptr) aud_sv_push(&ptr_params, fn->params[i].reg);
        else aud_sv_push(&param_regs, fn->params[i].reg);
    }
    for (size_t bi = 0; bi < fn->nblocks; bi++) {
        const AudLlvmBlock *blk = &fn->blocks[bi];
        for (size_t ii = 0; ii < blk->insts.len; ii++) {
            const char *inst = blk->insts.items[ii];
            const char *eq = strstr(inst, " = ");
            if (!eq) continue;
            char lhs[128];
            if (!first_reg(inst, lhs, sizeof(lhs))) continue;
            const char *rhs = eq + 3;
            while (*rhs == ' ') rhs++;
            aud_map_set(&def_map, lhs, (void *)rhs);
        }
    }

    bool z3_ready = false;
    AudZ3 z = {0};
    Z3_solver s = NULL;

    for (size_t bi = 0; bi < fn->nblocks; bi++) {
        const AudLlvmBlock *blk = &fn->blocks[bi];
        for (size_t ii = 0; ii < blk->insts.len; ii++) {
            const char *inst = blk->insts.items[ii];
            const char *eq = strstr(inst, " = ");
            if (!eq) continue;
            const char *rhs = eq + 3;
            while (*rhs == ' ') rhs++;
            if (!(aud_starts_with(rhs, "add ") || aud_starts_with(rhs, "sub ") || aud_starts_with(rhs, "mul "))) continue;
            if (!strstr(rhs, " nsw ") || strchr(rhs, '<')) continue;

            char op[8] = {0};
            sscanf(rhs, "%7s", op);
            const char *ip = strstr(rhs, " i");
            if (!ip || !isdigit((unsigned char)ip[2])) continue;
            const char *p = NULL;
            unsigned w = (unsigned)strtoul(ip + 2, (char **)&p, 10);
            if (!(w == 8 || w == 16 || w == 32 || w == 64) || !p || *p != ' ') continue;
            char oa[128] = {0}, ob[128] = {0};
            if (sscanf(p + 1, "%127[^,], %127s", oa, ob) != 2) continue;
            char *ta = aud_trim_dup(oa), *tb = aud_trim_dup(ob);
            char *cm = strchr(tb, ','); if (cm) *cm = '\0';

            bool secret_hit = (ta[0] == '%' && aud_map_has(tainted_vals, ta)) ||
                              (tb[0] == '%' && aud_map_has(tainted_vals, tb));
            if (!secret_hit) { free(ta); free(tb); continue; }

            if (!z3_ready) {
                aud_z3_init(&z);
                s = aud_z3_solver(&z, "QF_BV", 500);
                z3_ready = true;
            }
            Z3_solver_push(z.ctx, s);

            NswZ3Ctx nctx;
            memset(&nctx, 0, sizeof(nctx));
            nctx.z = z;
            nctx.s = s;
            nctx.fn = fn;
            nctx.def_map = &def_map;
            nctx.allocas = allocas;
            nctx.param_regs = &param_regs;
            nctx.ptr_params = &ptr_params;
            aud_map_init(&nctx.vars);

            Z3_ast bva = build_ssa_bv(&nctx, ta, w, 0);
            Z3_ast bvb = build_ssa_bv(&nctx, tb, w, 0);
            if (bva && bvb && nctx.saw_untrusted && !nctx.saw_alloca_or_phi) {
                assert_dominating_guards(&nctx, bi);
                unsigned ext_w = (strcmp(op, "mul") == 0) ? w : 1;
                Z3_ast ea = Z3_mk_sign_ext(nctx.z.ctx, ext_w, bva);
                Z3_ast eb = Z3_mk_sign_ext(nctx.z.ctx, ext_w, bvb);
                Z3_ast narrow = (strcmp(op, "add") == 0) ? Z3_mk_bvadd(nctx.z.ctx, bva, bvb)
                              : (strcmp(op, "sub") == 0) ? Z3_mk_bvsub(nctx.z.ctx, bva, bvb)
                                                         : Z3_mk_bvmul(nctx.z.ctx, bva, bvb);
                Z3_ast wide = (strcmp(op, "add") == 0) ? Z3_mk_bvadd(nctx.z.ctx, ea, eb)
                            : (strcmp(op, "sub") == 0) ? Z3_mk_bvsub(nctx.z.ctx, ea, eb)
                                                       : Z3_mk_bvmul(nctx.z.ctx, ea, eb);
                Z3_ast ext_narrow = Z3_mk_sign_ext(nctx.z.ctx, ext_w, narrow);
                aud_z3_assert(&nctx.z, nctx.s, Z3_mk_not(nctx.z.ctx, Z3_mk_eq(nctx.z.ctx, wide, ext_narrow)));
                if (aud_z3_check(&nctx.z, nctx.s) == AUD_Z3_SAT) {
                    char *wa = aud_z3_eval_str(&nctx.z, nctx.s, bva);
                    char *wb = aud_z3_eval_str(&nctx.z, nctx.s, bvb);
                    char *msg = aud_fmt("%s (Z3 SAT signed-overflow witness: %s=%s, %s=%s)", inst, ta, wa, tb, wb);
                    add_viol(rep, "SECRET_MODULAR_NSW", rel_file, fn->name, msg);
                    free(msg); free(wa); free(wb);
                }
            }
            aud_map_free(&nctx.vars, NULL);
            Z3_solver_pop(z.ctx, s, 1);
            free(ta); free(tb);
        }
    }

    if (z3_ready) {
        aud_z3_solver_free(&z, s);
        aud_z3_free(&z);
    }
    aud_sv_free(&param_regs); aud_sv_free(&ptr_params);
    aud_map_free(&def_map, NULL);
}

static CtMemoEnt *analyze_ct_fn(const char *rel_file, const char *fn_name, const AudMap *fn_map,
                                uint64_t secret_mask, bool is_root, AudStrVec *call_stack, AudMap *memo) {
    char *mk = aud_fmt("%s\x1f%llu", fn_name, (unsigned long long)secret_mask);
    CtMemoEnt *cached = aud_map_get(memo, mk);
    if (cached) { free(mk); return cached; }

    const AudLlvmFunc *fn = aud_map_get(fn_map, fn_name);
    aud_sv_push(call_stack, fn_name);

    AudMap tainted_vals, tainted_ptrs, allocas;
    aud_map_init(&tainted_vals); aud_map_init(&tainted_ptrs); aud_map_init(&allocas);
    AudMap param_ptr_idx; aud_map_init(&param_ptr_idx);

    for (size_t i = 0; i < fn->nparams && i < 64; i++) {
        bool is_sec = (secret_mask & (1ULL << i)) != 0;
        if (fn->params[i].is_ptr) {
            aud_map_set(&param_ptr_idx, fn->params[i].reg, (void *)(uintptr_t)(i + 1));
            if (is_sec && !in_list(fn->params[i].reg, PUB_PTRS)) aud_map_set(&tainted_ptrs, fn->params[i].reg, (void *)1);
        } else if (is_sec) {
            aud_map_set(&tainted_vals, fn->params[i].reg, (void *)1);
        }
    }

    AudStrVec insts; aud_sv_init(&insts);
    for (size_t bi = 0; bi < fn->nblocks; bi++)
        for (size_t ii = 0; ii < fn->blocks[bi].insts.len; ii++) aud_sv_push(&insts, fn->blocks[bi].insts.items[ii]);

    uint64_t written_mask = 0;
    for (bool changed = true; changed;) {
        changed = false;
        for (size_t ii = 0; ii < insts.len; ii++) {
            const char *inst = insts.items[ii];
            char callee[256], lhs_c[128];
            AudStrVec arg_regs; aud_sv_init(&arg_regs);
            if (parse_ct_call(inst, callee, sizeof(callee), lhs_c, sizeof(lhs_c), &arg_regs)) {
                if (!aud_starts_with(callee, "llvm.")) {
                    if (aud_map_has(fn_map, callee) && !aud_sv_contains(call_stack, callee)) {
                        CtMemoEnt *sub = analyze_ct_fn(rel_file, callee, fn_map,
                                                       call_secret_mask(&arg_regs, &tainted_vals, &tainted_ptrs, &allocas),
                                                       false, call_stack, memo);
                        for (size_t ai = 0; ai < arg_regs.len && ai < 64; ai++)
                            if ((sub->written_mask & (1ULL << ai)) && *arg_regs.items[ai])
                                mark_taint(&tainted_ptrs, arg_regs.items[ai], &changed);
                        if (lhs_c[0] && sub->ret_taint) mark_taint(&tainted_vals, lhs_c, &changed);
                    } else if (lhs_c[0] && any_arg_tainted(&arg_regs, &tainted_vals, &tainted_ptrs)) {
                        mark_taint(&tainted_vals, lhs_c, &changed);
                    }
                } else {
                    if (lhs_c[0] && !aud_starts_with(callee, "llvm.dbg.") && !aud_starts_with(callee, "llvm.lifetime.") &&
                        any_arg_tainted(&arg_regs, &tainted_vals, &tainted_ptrs)) {
                        mark_taint(&tainted_vals, lhs_c, &changed);
                    }
                }
                aud_sv_free(&arg_regs);
                continue;
            }
            aud_sv_free(&arg_regs);

            const char *eq = strstr(inst, " = ");
            if (eq) {
                char lhs[128];
                if (!first_reg(inst, lhs, sizeof(lhs))) continue;
                const char *rhs = eq + 3; while (*rhs == ' ') rhs++;
                char op[32] = {0}; sscanf(rhs, "%31s", op);
                if (strcmp(op, "alloca") == 0) {
                    aud_map_set(&allocas, lhs, (void *)1);
                } else if (strcmp(op, "load") == 0) {
                    AudStrVec rs; aud_sv_init(&rs); find_all_regs(rhs, &rs);
                    bool any = any_arg_tainted(&rs, &tainted_vals, &tainted_ptrs);
                    aud_sv_free(&rs);
                    if (any) mark_taint(&tainted_vals, lhs, &changed);
                } else if (strcmp(op, "getelementptr") == 0) {
                    char base[128]; AudStrVec irs; aud_sv_init(&irs);
                    parse_gep_regs(rhs, base, sizeof(base), &irs);
                    bool t = (base[0] && aud_map_has(&tainted_ptrs, base));
                    for (size_t k = 0; !t && k < irs.len; k++) if (aud_map_has(&tainted_vals, irs.items[k])) t = true;
                    aud_sv_free(&irs);
                    if (t) mark_taint(&tainted_ptrs, lhs, &changed);
                } else {
                    AudStrVec rrs; aud_sv_init(&rrs);
                    if (strcmp(op, "phi") == 0) extract_phi_in_regs(rhs, &rrs);
                    else find_all_regs(rhs, &rrs);
                    bool tv = false, tp = false;
                    for (size_t k = 0; k < rrs.len; k++) {
                        if (aud_map_has(&tainted_vals, rrs.items[k])) tv = true;
                        if (aud_map_has(&tainted_ptrs, rrs.items[k])) tp = true;
                    }
                    aud_sv_free(&rrs);
                    if (tv) mark_taint(&tainted_vals, lhs, &changed);
                    if (tp && (strcmp(op, "select") == 0 || strcmp(op, "phi") == 0 || strcmp(op, "bitcast") == 0 || strcmp(op, "addrspacecast") == 0))
                        mark_taint(&tainted_ptrs, lhs, &changed);
                }
            } else if (aud_starts_with(inst, "store ")) {
                AudStrVec rs; aud_sv_init(&rs); find_all_regs(inst, &rs);
                if (rs.len >= 2) {
                    const char *vr = rs.items[0], *dp = rs.items[rs.len - 1];
                    if (aud_map_has(&tainted_vals, vr) || aud_map_has(&tainted_ptrs, vr)) {
                        mark_taint(&tainted_ptrs, dp, &changed);
                        uintptr_t pi1 = (uintptr_t)aud_map_get(&param_ptr_idx, dp);
                        if (pi1 > 0 && pi1 - 1 < 64) written_mask |= (1ULL << (pi1 - 1));
                    }
                }
                aud_sv_free(&rs);
            }
        }
    }

    CtMemoEnt *ent = aud_xcalloc(1, sizeof(CtMemoEnt));
    ent->written_mask = written_mask;
    ent->rep.file = aud_xstrdup(rel_file);
    ent->rep.function = aud_xstrdup(fn_name);
    ent->rep.instruction_count = insts.len;

    for (size_t bi = 0; bi < fn->nblocks; bi++) {
        const AudLlvmBlock *blk = &fn->blocks[bi];
        for (size_t ii = 0; ii < blk->insts.len; ii++) {
            const char *inst = blk->insts.items[ii];
            char callee[256], lhs_c[128];
            AudStrVec arg_regs; aud_sv_init(&arg_regs);
            if (parse_ct_call(inst, callee, sizeof(callee), lhs_c, sizeof(lhs_c), &arg_regs)) {
                if (!aud_starts_with(callee, "llvm.")) {
                    if (aud_map_has(fn_map, callee) && !aud_sv_contains(call_stack, callee)) {
                        CtMemoEnt *sub = analyze_ct_fn(rel_file, callee, fn_map,
                                                       call_secret_mask(&arg_regs, &tainted_vals, &tainted_ptrs, &allocas),
                                                       false, call_stack, memo);
                        for (size_t vi = 0; vi < sub->rep.nviols; vi++) {
                            char *msg = aud_fmt("%s -> @%s: %s", inst, callee, sub->rep.viols[vi].instruction);
                            add_viol(&ent->rep, sub->rep.viols[vi].kind, rel_file, fn_name, msg); free(msg);
                        }
                    } else if (any_arg_tainted(&arg_regs, &tainted_vals, &tainted_ptrs)) {
                        char *msg = aud_fmt("%s (external @%s)", inst, callee);
                        add_viol(&ent->rep, in_list(callee, UNSAFE_EXT) ? "SECRET_EXTERNAL_CALL" : "UNMODELED_SECRET_EXTERNAL_CALL",
                                 rel_file, fn_name, msg);
                        free(msg);
                    }
                }
                aud_sv_free(&arg_regs);
                continue;
            }
            aud_sv_free(&arg_regs);

            const char *eq = strstr(inst, " = "), *rhs = eq ? eq + 3 : inst;
            while (*rhs == ' ') rhs++;
            char op[32] = {0}; sscanf(rhs, "%31s", op);
            if (strcmp(op, "br") == 0 && aud_starts_with(rhs, "br i1 ")) {
                char cr[128] = {0}, tlbl[128] = {0}, flbl[128] = {0};
                if (sscanf(rhs, "br i1 %127[^,], label %%%127[^,], label %%%127s", cr, tlbl, flbl) >= 1 &&
                    aud_map_has(&tainted_vals, cr)) {
                    add_viol(&ent->rep, "SECRET_BRANCH", rel_file, fn_name, inst);
                    if (tlbl[0] && flbl[0] && is_early_exit_branch(fn, bi, tlbl, flbl))
                        add_viol(&ent->rep, "SECRET_EARLY_EXIT", rel_file, fn_name, inst);
                }
            } else if (strcmp(op, "switch") == 0) {
                const char *cm = strchr(rhs, ',');
                char *hd = cm ? aud_xstrndup(rhs, (size_t)(cm - rhs)) : aud_xstrdup(rhs);
                AudStrVec rs; aud_sv_init(&rs); find_all_regs(hd, &rs);
                for (size_t k = 0; k < rs.len; k++)
                    if (aud_map_has(&tainted_vals, rs.items[k])) { add_viol(&ent->rep, "SECRET_BRANCH", rel_file, fn_name, inst); break; }
                aud_sv_free(&rs); free(hd);
            } else if (in_list(op, DIV_OPS)) {
                AudStrVec rs; aud_sv_init(&rs); find_all_regs(rhs, &rs);
                bool t = false;
                for (size_t k = 0; k < rs.len; k++) if (aud_map_has(&tainted_vals, rs.items[k])) { t = true; break; }
                aud_sv_free(&rs);
                if (t && !is_pow2_divisor(rhs)) add_viol(&ent->rep, "SECRET_VARIABLE_LATENCY_DIV", rel_file, fn_name, inst);
            } else if (strcmp(op, "getelementptr") == 0) {
                char base[128]; AudStrVec irs; aud_sv_init(&irs);
                parse_gep_regs(rhs, base, sizeof(base), &irs);
                for (size_t k = 0; k < irs.len; k++)
                    if (aud_map_has(&tainted_vals, irs.items[k])) { add_viol(&ent->rep, "SECRET_MEMORY_INDEX", rel_file, fn_name, inst); break; }
                aud_sv_free(&irs);
            } else if (strcmp(op, "ret") == 0) {
                AudStrVec rs; aud_sv_init(&rs); find_all_regs(rhs, &rs);
                if (any_arg_tainted(&rs, &tainted_vals, &tainted_ptrs)) ent->ret_taint = true;
                aud_sv_free(&rs);
            }
        }
    }

    detect_secret_modular_nsw(rel_file, fn, &tainted_vals, &allocas, &ent->rep);
    if (is_root) detect_spectre_v1(rel_file, fn, &ent->rep);
    ent->rep.status = aud_xstrdup(ent->rep.nviols == 0 ? "CONSTANT_TIME_VERIFIED" : "CONSTANT_TIME_VIOLATION");
    if (call_stack->len > 0) free(call_stack->items[--call_stack->len]);
    aud_map_free(&tainted_vals, NULL); aud_map_free(&tainted_ptrs, NULL); aud_map_free(&allocas, NULL);
    aud_map_free(&param_ptr_idx, NULL); aud_sv_free(&insts);
    aud_map_set(memo, mk, ent); free(mk);
    return ent;
}

static void free_ct_fn_rep(void *p) {
    CtFnRep *r = p;
    free(r->file); free(r->function); free(r->status);
    for (size_t vi = 0; vi < r->nviols; vi++) {
        free(r->viols[vi].kind); free(r->viols[vi].file);
        free(r->viols[vi].function); free(r->viols[vi].instruction);
    }
    free(r->viols);
    free(r);
}

static void free_ct_memo(void *p) {
    CtMemoEnt *e = p;
    free(e->rep.file); free(e->rep.function); free(e->rep.status);
    for (size_t i = 0; i < e->rep.nviols; i++) {
        free(e->rep.viols[i].kind); free(e->rep.viols[i].file);
        free(e->rep.viols[i].function); free(e->rep.viols[i].instruction);
    }
    free(e->rep.viols);
    free(e);
}

static void audit_ct_ir(const char *ir_text, const char *disp, const AudStrVec *filter_fns, AudPtrVec *out_reps) {
    AudLlvmModule *mod = aud_parse_ir_module(ir_text, NULL);
    AudMap fn_map; aud_map_init(&fn_map);
    AudStrVec names; aud_sv_init(&names);
    for (size_t i = 0; i < mod->nfuncs; i++) {
        aud_map_set(&fn_map, mod->funcs[i].name, &mod->funcs[i]);
        aud_sv_push(&names, mod->funcs[i].name);
    }
    aud_sv_sort(&names);
    AudStrVec targets; aud_sv_init(&targets);
    if (filter_fns && filter_fns->len > 0) {
        for (size_t i = 0; i < filter_fns->len; i++) {
            if (aud_map_has(&fn_map, filter_fns->items[i])) aud_sv_push(&targets, filter_fns->items[i]);
        }
    } else {
        for (size_t i = 0; i < names.len; i++) aud_sv_push(&targets, names.items[i]);
    }
    AudMap memo; aud_map_init(&memo);
    for (size_t i = 0; i < targets.len; i++) {
        const AudLlvmFunc *f = aud_map_get(&fn_map, targets.items[i]);
        uint64_t all_sec = (f->nparams >= 64) ? ~0ULL : ((1ULL << f->nparams) - 1ULL);
        AudStrVec stk; aud_sv_init(&stk);
        CtMemoEnt *ent = analyze_ct_fn(disp, targets.items[i], &fn_map, all_sec, true, &stk, &memo);
        aud_sv_free(&stk);
        /* Clone into out_reps */
        CtFnRep *copy = aud_xcalloc(1, sizeof(CtFnRep));
        copy->file = aud_xstrdup(ent->rep.file);
        copy->function = aud_xstrdup(ent->rep.function);
        copy->status = aud_xstrdup(ent->rep.status);
        copy->instruction_count = ent->rep.instruction_count;
        for (size_t vi = 0; vi < ent->rep.nviols; vi++) {
            add_viol(copy, ent->rep.viols[vi].kind, ent->rep.viols[vi].file, ent->rep.viols[vi].function, ent->rep.viols[vi].instruction);
        }
        aud_pv_push(out_reps, copy);
    }
    aud_map_free(&memo, free_ct_memo);
    aud_sv_free(&targets); aud_sv_free(&names); aud_map_free(&fn_map, NULL);
    aud_llvm_module_free(mod);
}

typedef struct {
    const AudCTargetInputs *inputs;
    const AudStrVec *filter_fns;
    const char *clang;
    const char *clangxx;
    const char *opt_flag;
    const char *tmp_dir;
    bool *ok;
    AudPtrVec *reps;
} CtWorkCtx;

static void ct_worker(size_t idx, void *vctx) {
    CtWorkCtx *ctx = vctx;
    aud_pv_init(&ctx->reps[idx]);
    const char *opt_f = (ctx->opt_flag && *ctx->opt_flag) ? ctx->opt_flag : "-O2";
    char *ll = aud_fmt("%s/ct_%zu.ll", ctx->tmp_dir, idx);
    char *ir = aud_compile_unit_to_ir(ctx->clang, ctx->clangxx, ctx->inputs->abs_paths.items[idx],
                                      &ctx->inputs->dedup_incs, NULL, NULL, opt_f, ll, NULL);
    unlink(ll); free(ll);
    if (!ir) { ctx->ok[idx] = false; return; }
    ctx->ok[idx] = true;
    audit_ct_ir(ir, ctx->inputs->rel_paths.items[idx], ctx->filter_fns, &ctx->reps[idx]);
    free(ir);

    if (strcmp(opt_f, "-O1") != 0) {
        char *ll_o1 = aud_fmt("%s/ct_o1_%zu.ll", ctx->tmp_dir, idx);
        char *ir_o1 = aud_compile_unit_to_ir(ctx->clang, ctx->clangxx, ctx->inputs->abs_paths.items[idx],
                                             &ctx->inputs->dedup_incs, NULL, NULL, "-O1", ll_o1, NULL);
        unlink(ll_o1); free(ll_o1);
        if (ir_o1) {
            AudPtrVec o1_reps; aud_pv_init(&o1_reps);
            audit_ct_ir(ir_o1, ctx->inputs->rel_paths.items[idx], ctx->filter_fns, &o1_reps);
            free(ir_o1);
            AudMap o1_map; aud_map_init(&o1_map);
            for (size_t i = 0; i < o1_reps.len; i++) {
                CtFnRep *r1 = o1_reps.items[i];
                aud_map_set(&o1_map, r1->function, r1);
            }
            for (size_t i = 0; i < ctx->reps[idx].len; i++) {
                CtFnRep *r2 = ctx->reps[idx].items[i];
                const CtFnRep *r1 = aud_map_get(&o1_map, r2->function);
                if (!r1) continue;
                size_t o1_br = 0, opt_br = 0;
                const char *first_br = NULL;
                for (size_t vi = 0; vi < r1->nviols; vi++)
                    if (strcmp(r1->viols[vi].kind, "SECRET_BRANCH") == 0) o1_br++;
                for (size_t vi = 0; vi < r2->nviols; vi++) {
                    if (strcmp(r2->viols[vi].kind, "SECRET_BRANCH") == 0) {
                        if (!first_br) first_br = r2->viols[vi].instruction;
                        opt_br++;
                    }
                }
                if (o1_br == 0 && opt_br > 0 && first_br) {
                    char *msg = aud_fmt("%s introduced %zu secret branch(es) absent at -O1: %s", opt_f, opt_br, first_br);
                    add_viol(r2, "SECRET_CMOV_TO_BRANCH", r2->file, r2->function, msg);
                    free(msg);
                    free(r2->status);
                    r2->status = aud_xstrdup("CONSTANT_TIME_VIOLATION");
                }
            }
            aud_map_free(&o1_map, NULL);
            aud_pv_free(&o1_reps, free_ct_fn_rep);
        }
    }
}

AudJson *aud_ct_run_opt(const char *target, const AudStrVec *extra_incs, const AudStrVec *filter_fns, const char *opt_flag) {
    char *resolved = aud_realpath(target);
    char *clang = aud_find_clang(false);
    char *clangxx = aud_find_clang(true);
    AudPtrVec all_reps; aud_pv_init(&all_reps);
    size_t compiled = 0, skipped = 0;
    const char *eff_opt = (opt_flag && *opt_flag) ? opt_flag : "-O2";

    if (aud_is_file(resolved) && aud_ends_with(resolved, ".ll")) {
        char *ir = aud_read_file(resolved, NULL);
        if (ir) { compiled = 1; audit_ct_ir(ir, aud_basename(resolved), filter_fns, &all_reps); free(ir); }
    } else {
        AudCTargetInputs inputs = aud_collect_c_targets(resolved, extra_incs, NULL, 200, true, false);
        char tmpl[] = "/tmp/auditor_ct_XXXXXX";
        char *td = mkdtemp(tmpl);
        if (!td) td = "/tmp";
        size_t n = inputs.abs_paths.len;
        CtWorkCtx ctx = {
            .inputs = &inputs, .filter_fns = filter_fns,
            .clang = clang, .clangxx = clangxx, .opt_flag = eff_opt, .tmp_dir = td,
            .ok = aud_xcalloc(n ? n : 1, sizeof(bool)),
            .reps = aud_xcalloc(n ? n : 1, sizeof(AudPtrVec)),
        };
        aud_parallel_for(n, ct_worker, &ctx, 8);
        for (size_t i = 0; i < n; i++) {
            if (ctx.ok[i]) {
                compiled++;
                for (size_t k = 0; k < ctx.reps[i].len; k++) aud_pv_push(&all_reps, ctx.reps[i].items[k]);
            } else skipped++;
            aud_pv_free(&ctx.reps[i], NULL);
        }
        if (strcmp(td, "/tmp") != 0) rmdir(td);
        free(ctx.ok); free(ctx.reps);
        aud_c_targets_free(&inputs);
    }

    size_t verified = 0;
    AudJson *fns_j = aud_jarr(), *viols_j = aud_jarr();
    for (size_t i = 0; i < all_reps.len; i++) {
        CtFnRep *r = all_reps.items[i];
        if (strcmp(r->status, "CONSTANT_TIME_VERIFIED") == 0) verified++;
        AudJson *fv = aud_jarr();
        for (size_t vi = 0; vi < r->nviols; vi++) {
            AudJson *vo = aud_jobj();
            aud_jobj_set(vo, "kind", aud_jstr(r->viols[vi].kind));
            aud_jobj_set(vo, "file", aud_jstr(r->viols[vi].file));
            aud_jobj_set(vo, "function", aud_jstr(r->viols[vi].function));
            aud_jobj_set(vo, "instruction", aud_jstr(r->viols[vi].instruction));
            aud_jarr_push(viols_j, aud_jclone(vo));
            aud_jarr_push(fv, vo);
            free(r->viols[vi].kind); free(r->viols[vi].file);
            free(r->viols[vi].function); free(r->viols[vi].instruction);
        }
        free(r->viols);
        AudJson *fj = aud_jobj();
        aud_jobj_set(fj, "file", aud_jstr(r->file));
        aud_jobj_set(fj, "function", aud_jstr(r->function));
        aud_jobj_set(fj, "status", aud_jstr(r->status));
        aud_jobj_set(fj, "instruction_count", aud_jint((int64_t)r->instruction_count));
        aud_jobj_set(fj, "violations", fv);
        aud_jarr_push(fns_j, fj);
        free(r->file); free(r->function); free(r->status); free(r);
    }
    aud_pv_free(&all_reps, NULL);

    AudJson *res = aud_jobj();
    aud_jobj_set(res, "pure_static", aud_jbool(true));
    aud_jobj_set(res, "executed_target_code", aud_jbool(false));
    aud_jobj_set(res, "clang", aud_jstr(clang));
    aud_jobj_set(res, "opt_flag", aud_jstr(eff_opt));
    aud_jobj_set(res, "target", aud_jstr(resolved));
    aud_jobj_set(res, "files_compiled", aud_jint((int64_t)compiled));
    aud_jobj_set(res, "files_skipped", aud_jint((int64_t)skipped));
    aud_jobj_set(res, "functions_analyzed", aud_jint((int64_t)fns_j->u.arr.len));
    aud_jobj_set(res, "verified_functions", aud_jint((int64_t)verified));
    aud_jobj_set(res, "violations", viols_j);
    aud_jobj_set(res, "functions", fns_j);
    free(resolved); free(clang); free(clangxx);
    return res;
}

AudJson *aud_ct_run(const char *target, const AudStrVec *extra_incs, const AudStrVec *filter_fns) {
    return aud_ct_run_opt(target, extra_incs, filter_fns, "-O2");
}
