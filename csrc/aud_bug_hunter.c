#include "auditor.h"

#include <ctype.h>
#include <pthread.h>
#include <regex.h>
#include <unistd.h>

static const char *const ALLOC_NULLABLE_CALLEES[] = {
    "malloc", "calloc", "realloc", "strdup", "strndup", "fopen", "fdopen",
    "popen", "strchr", "strrchr", "strstr", "getenv", "bsearch",
    "_ZnwmRKSt9nothrow_t", "_ZnamRKSt9nothrow_t", NULL
};

static const char *const FREE_CALLEES[] = {
    "free", "_ZdlPv", "_ZdaPv", "_ZdlPvm", "_ZdaPvm", NULL
};

static const char *const EXIT_CALLEES[] = {
    "exit", "_Exit", "abort", "quick_exit", "__assert_fail", "__assert_rtn",
    "__cxa_throw", "_Unwind_Resume", NULL
};

static const char *const DEFAULT_INTERNAL_PATS[] = {
    "*selftest*", "test_*", "*_test", "*benchmark*", "*bench_*", "cmd_selftest", NULL
};

static bool in_str_list(const char *s, const char *const *lst) {
    if (!s) return false;
    for (size_t i = 0; lst[i]; i++) {
        if (strcmp(s, lst[i]) == 0) return true;
    }
    return false;
}

typedef enum {
    NS_UNKNOWN = 0,
    NS_NONNULL = 1,
    NS_NULL_BRANCH = 2,
    NS_MAY_NULL = 3
} NullState;

static bool ns_is_bad(NullState s) { return s == NS_MAY_NULL || s == NS_NULL_BRANCH; }

static NullState ns_join(NullState a, NullState b) {
    if (a == b) return a;
    if (a == NS_MAY_NULL || b == NS_MAY_NULL) return NS_MAY_NULL;
    if (a == NS_NULL_BRANCH || b == NS_NULL_BRANCH) return NS_UNKNOWN;
    if (a == NS_UNKNOWN || b == NS_UNKNOWN) return NS_UNKNOWN;
    return NS_NONNULL;
}

/* ---- Simple key-value state maps for dataflow ---- */
typedef struct { char *k; NullState st; } RegStateEnt;
typedef struct { RegStateEnt *items; size_t len; } RegStateMap;

static NullState rsm_get(const RegStateMap *m, const char *k) {
    if (!m || !m->items) return NS_UNKNOWN;
    for (size_t i = 0; i < m->len; i++) if (strcmp(m->items[i].k, k) == 0) return m->items[i].st;
    return NS_UNKNOWN;
}

static void rsm_set(RegStateMap *m, const char *k, NullState st) {
    if (m->items) {
        for (size_t i = 0; i < m->len; i++) {
            if (strcmp(m->items[i].k, k) == 0) { m->items[i].st = st; return; }
        }
    }
    m->items = aud_xrealloc(m->items, (m->len + 1) * sizeof(RegStateEnt));
    m->items[m->len++] = (RegStateEnt){ aud_xstrdup(k), st };
}

static RegStateMap rsm_clone(const RegStateMap *m) {
    RegStateMap out = {NULL, m->len};
    if (m->len && m->items) {
        out.items = aud_xmalloc(m->len * sizeof(RegStateEnt));
        for (size_t i = 0; i < m->len; i++) out.items[i] = (RegStateEnt){ aud_xstrdup(m->items[i].k), m->items[i].st };
    }
    return out;
}

static void rsm_free(RegStateMap *m) {
    if (m->items) {
        for (size_t i = 0; i < m->len; i++) free(m->items[i].k);
        free(m->items);
    }
    m->items = NULL; m->len = 0;
}

static bool rsm_eq(const RegStateMap *a, const RegStateMap *b) {
    if (a->len != b->len) return false;
    for (size_t i = 0; i < a->len; i++) {
        if (rsm_get(b, a->items[i].k) != a->items[i].st) return false;
    }
    return true;
}

/* BoolFact: "creg\x1f1" or "creg\x1f0" stored in AudStrVec (sorted/deduped) */
static void bf_add(AudStrVec *fs, const char *creg, bool dir) {
    AudStr s; aud_sb_init(&s); aud_sb_printf(&s, "%s\x1f%d", creg, dir ? 1 : 0);
    aud_sv_push_unique(fs, s.data);
    aud_sb_free(&s);
}

typedef struct {
    char *creg;
    char *op;
    char *lhs;
    char *rhs;
    uint32_t width;
} IntCmpDef;

typedef struct {
    char *dst;
    char *op;
    char *a;
    char *b;
    uint32_t width;
} BinopDef;

typedef struct {
    char *dst;
    char *base;
    int64_t off;
} GepSlotDef;

typedef struct {
    AudMap param_widths; /* reg -> (void*)(uintptr_t)(width+1) */
    AudMap icmp_ptr;     /* creg -> "eq|%reg" or "ne|%reg" */
    AudMap int_cmps;     /* creg -> IntCmpDef* */
    AudMap int_casts;    /* dst -> src_reg */
    AudMap int_binops;   /* dst -> BinopDef* */
    AudMap xor_inv;      /* dst -> inner_creg */
    AudMap bool_comb;    /* dst -> "op\x1fl\x1fr" */
    AudMap gep_slot;     /* dst -> GepSlotDef* */
    AudMap gep_base;     /* dst -> base_reg */
    AudMap calloc_bases; /* reg -> (void*)1 */
    AudMap alloc_caps;   /* reg -> (void*)(uintptr_t)(cap+1) */
} FnTables;

static void fn_tables_free(FnTables *t) {
    aud_map_free(&t->param_widths, NULL);
    aud_map_free(&t->icmp_ptr, free);
    for (size_t i = 0; i < t->int_cmps.cap; i++) {
        if (t->int_cmps.slots[i].state == 1) {
            IntCmpDef *d = t->int_cmps.slots[i].val;
            free(d->creg); free(d->op); free(d->lhs); free(d->rhs); free(d);
        }
    }
    aud_map_free(&t->int_cmps, NULL);
    aud_map_free(&t->int_casts, free);
    for (size_t i = 0; i < t->int_binops.cap; i++) {
        if (t->int_binops.slots[i].state == 1) {
            BinopDef *d = t->int_binops.slots[i].val;
            free(d->dst); free(d->op); free(d->a); free(d->b); free(d);
        }
    }
    aud_map_free(&t->int_binops, NULL);
    aud_map_free(&t->xor_inv, free);
    aud_map_free(&t->bool_comb, free);
    for (size_t i = 0; i < t->gep_slot.cap; i++) {
        if (t->gep_slot.slots[i].state == 1) {
            GepSlotDef *g = t->gep_slot.slots[i].val;
            free(g->dst); free(g->base); free(g);
        }
    }
    aud_map_free(&t->gep_slot, NULL);
    aud_map_free(&t->gep_base, free);
    aud_map_free(&t->calloc_bases, NULL);
    aud_map_free(&t->alloc_caps, NULL);
}

static bool split_reg_def(const char *ln, char *dst, size_t dsz, const char **out_rhs) {
    if (ln[0] != '%') return false;
    const char *eq = strstr(ln, " = ");
    if (!eq || (size_t)(eq - ln) >= dsz) return false;
    memcpy(dst, ln, (size_t)(eq - ln));
    dst[eq - ln] = '\0';
    const char *r = eq + 3;
    while (*r == ' ' || *r == '\t') r++;
    *out_rhs = r;
    return true;
}

static bool is_ir_ident_char(char c) {
    return isalnum((unsigned char)c) || c == '_' || c == '.' || c == '$' || c == '-';
}

static bool parse_call_or_invoke(const char *rhs, char *callee, size_t csz, char *args_buf, size_t asz) {
    const char *c = strstr(rhs, "call ");
    if (!c) c = strstr(rhs, "invoke ");
    if (!c) return false;
    /* check word boundary before call/invoke */
    if (c > rhs && isalnum((unsigned char)c[-1])) return false;
    const char *at = strchr(c, '@');
    if (!at) return false;
    at++;
    const char *open_p = NULL;
    if (*at == '"') {
        const char *qs = at + 1;
        const char *qe = strchr(qs, '"');
        if (!qe || qe[1] != '(') return false;
        if ((size_t)(qe - qs) >= 4 && strncmp(qs, "\\01_", 4) == 0) qs += 4;
        size_t nlen = (size_t)(qe - qs);
        if (nlen == 0) return false;
        if (nlen >= csz) nlen = csz - 1;
        memcpy(callee, qs, nlen);
        callee[nlen] = '\0';
        open_p = qe + 1;
    } else {
        size_t k = 0;
        while (at[k] && is_ir_ident_char(at[k])) {
            if (k + 1 < csz) callee[k] = at[k];
            k++;
        }
        callee[(k < csz) ? k : (csz - 1)] = '\0';
        if (!k || at[k] != '(') return false;
        open_p = at + k;
    }
    AudStr args; size_t close_p = 0;
    aud_extract_balanced_parens(open_p, 0, &args, &close_p);
    snprintf(args_buf, asz, "%s", args.data);
    aud_sb_free(&args);
    return true;
}

static bool parse_last_token_reg(const char *arg, char *out, size_t osz) {
    char *tr = aud_trim_dup(arg);
    const char *last = NULL;
    for (const char *p = tr; *p; p++) {
        if (*p == '%' && is_ir_ident_char(p[1]))
            last = p;
    }
    bool ok = false;
    if (last) {
        size_t k = 0;
        while (last[k] && (last[k] == '%' || is_ir_ident_char(last[k])) && k + 1 < osz) {
            out[k] = last[k]; k++;
        }
        out[k] = '\0';
        ok = (k > 1 && last[k] == '\0');
    }
    free(tr);
    return ok;
}

static bool parse_last_token_sym(const char *arg, char *out, size_t osz) {
    char *tr = aud_trim_dup(arg);
    size_t len = strlen(tr);
    bool ok = false;
    if (len > 2 && tr[len - 1] == '"') {
        const char *q = NULL;
        for (size_t i = len - 1; i > 0; i--) {
            if (tr[i - 1] == '"' && i >= 2 && (tr[i - 2] == '@' || tr[i - 2] == '%')) {
                q = &tr[i - 2];
                break;
            }
        }
        if (q) {
            size_t k = 0;
            while (q[k] && k + 1 < osz) { out[k] = q[k]; k++; }
            out[k] = '\0';
            ok = k > 2;
        }
    } else {
        const char *last = NULL;
        for (const char *p = tr; *p; p++) {
            if ((*p == '%' || *p == '@') && is_ir_ident_char(p[1])) last = p;
        }
        if (last) {
            size_t k = 0;
            out[k++] = *last;
            const char *p = last + 1;
            while (*p && is_ir_ident_char(*p) && k + 1 < osz) out[k++] = *p++;
            out[k] = '\0';
            ok = (k > 1 && *p == '\0');
        }
    }
    free(tr);
    return ok;
}

static bool parse_last_token_int(const char *arg, int64_t *out) {
    char *tr = aud_trim_dup(arg);
    const char *sp = strrchr(tr, ' ');
    const char *tok = tr;
    if (sp) tok = sp + 1;
    bool ok = false;
    if (tok && (tok[0] == '-' || isdigit((unsigned char)tok[0]))) {
        char *end = NULL;
        long long v = strtoll(tok, &end, 10);
        if (end && *end == '\0') { *out = (int64_t)v; ok = true; }
    }
    free(tr);
    return ok;
}

static bool parse_load_inst(const char *rhs, char *ty_buf, size_t tsz, char *ptr_buf, size_t psz) {
    if (aud_starts_with(rhs, "load volatile ")) return false;
    if (!aud_starts_with(rhs, "load ")) return false;
    const char *p = rhs + 5;
    const char *pt = strstr(p, ", ptr ");
    if (!pt) return false;
    size_t tl = (size_t)(pt - p);
    if (tl >= tsz) tl = tsz - 1;
    memcpy(ty_buf, p, tl); ty_buf[tl] = '\0';
    const char *a = pt + 6;
    /* skip optional align / attributes before %reg */
    const char *pr = strchr(a, '%');
    if (!pr) return false;
    size_t k = 0;
    while (pr[k] && (isalnum((unsigned char)pr[k]) || pr[k] == '%' || pr[k] == '_' || pr[k] == '.' || pr[k] == '$' || pr[k] == '-') && k + 1 < psz) {
        ptr_buf[k] = pr[k]; k++;
    }
    ptr_buf[k] = '\0';
    return k > 1;
}

static bool parse_store_inst(const char *ln, char *val_buf, size_t vsz, char *ptr_buf, size_t psz) {
    if (!aud_starts_with(ln, "store ")) return false;
    const char *p = ln + 6;
    if (aud_starts_with(p, "volatile ")) p += 9;
    const char *pt = strstr(p, ", ptr ");
    if (!pt) return false;
    size_t vl = (size_t)(pt - p);
    if (vl >= vsz) vl = vsz - 1;
    memcpy(val_buf, p, vl); val_buf[vl] = '\0';
    const char *a = pt + 6;
    const char *pr = strchr(a, '%');
    if (!pr) return false;
    size_t k = 0;
    while (pr[k] && (isalnum((unsigned char)pr[k]) || pr[k] == '%' || pr[k] == '_' || pr[k] == '.' || pr[k] == '$' || pr[k] == '-') && k + 1 < psz) {
        ptr_buf[k] = pr[k]; k++;
    }
    ptr_buf[k] = '\0';
    return k > 1;
}

static bool parse_store_any(const char *ln, char *val_buf, size_t vsz, char *ptr_buf, size_t psz) {
    if (!aud_starts_with(ln, "store ")) return false;
    const char *p = ln + 6;
    if (aud_starts_with(p, "volatile ")) p += 9;
    const char *pt = strstr(p, ", ptr ");
    if (!pt) return false;
    size_t vl = (size_t)(pt - p);
    if (vl >= vsz) vl = vsz - 1;
    memcpy(val_buf, p, vl); val_buf[vl] = '\0';
    const char *a = pt + 6;
    while (*a == ' ') a++;
    const char *sym = NULL;
    for (const char *q = a; *q && *q != ','; q++) {
        if ((*q == '%' || *q == '@') && (q == a || isspace((unsigned char)q[-1]))) {
            sym = q; break;
        }
    }
    if (!sym) {
        snprintf(ptr_buf, psz, "<nonlocal>");
        return true;
    }
    size_t k = 0;
    ptr_buf[k++] = *sym++;
    while (*sym && is_ir_ident_char(*sym) && k + 1 < psz) ptr_buf[k++] = *sym++;
    ptr_buf[k] = '\0';
    return k > 1;
}

static bool parse_gep_inst(const char *rhs, const AudLlvmModule *mod, char *base_buf, size_t bsz, int64_t *out_off, bool *has_off) {
    *has_off = false; *out_off = 0;
    if (!aud_starts_with(rhs, "getelementptr ")) return false;
    const char *p = rhs + 14;
    while (aud_starts_with(p, "inbounds ") || aud_starts_with(p, "nuw ") || aud_starts_with(p, "nusw ")) {
        p = strchr(p, ' ') + 1;
    }
    const char *pt = strstr(p, ", ptr ");
    if (!pt) return false;
    char *elem_ty = aud_xstrndup(p, (size_t)(pt - p));
    char *et = aud_trim_dup(elem_ty);
    free(elem_ty);
    const char *bp = pt + 6;
    if (*bp != '%') { free(et); return false; }
    size_t k = 0;
    while (bp[k] && bp[k] != ',' && !isspace((unsigned char)bp[k]) && k + 1 < bsz) {
        base_buf[k] = bp[k]; k++;
    }
    base_buf[k] = '\0';
    const char *comma = strchr(bp + k, ',');
    if (!comma) { free(et); return true; }

    AudStrVec idx_parts; aud_sv_init(&idx_parts);
    aud_split_top_commas(comma + 1, &idx_parts);
    int64_t idxs[8];
    bool all_const = (idx_parts.len > 0 && idx_parts.len <= 8);
    for (size_t i = 0; i < idx_parts.len && all_const; i++) {
        if (!parse_last_token_int(idx_parts.items[i], &idxs[i])) all_const = false;
    }
    if (all_const) {
        if (idx_parts.len == 1) {
            size_t ew = aud_llvm_type_bytes(et, mod);
            if (ew == 0) ew = 1;
            *out_off = idxs[0] * (int64_t)ew;
            *has_off = true;
        } else if (idx_parts.len == 2 && idxs[0] == 0) {
            if (et[0] == '[') {
                const char *xp = strchr(et, 'x');
                if (xp) {
                    char *sub = aud_trim_dup(xp + 1);
                    size_t sl = strlen(sub);
                    if (sl > 0 && sub[sl - 1] == ']') sub[sl - 1] = '\0';
                    size_t sw = aud_llvm_type_bytes(sub, mod);
                    if (sw == 0) sw = 1;
                    *out_off = idxs[1] * (int64_t)sw;
                    *has_off = true;
                    free(sub);
                }
            } else if (et[0] == '%' && mod) {
                /* Multi-level C/C++ struct field GEP */
                for (size_t si = 0; si < mod->nstructs; si++) {
                    if (strcmp(mod->structs[si].name, et) == 0 && idxs[1] >= 0 && (size_t)idxs[1] < mod->structs[si].nfields) {
                        *out_off = (int64_t)mod->structs[si].field_offsets[idxs[1]];
                        *has_off = true;
                        break;
                    }
                }
            }
        }
    }
    aud_sv_free(&idx_parts);
    free(et);
    return true;
}

static const char *negate_pred(const char *pred) {
    if (strcmp(pred, "eq") == 0) return "ne";
    if (strcmp(pred, "ne") == 0) return "eq";
    if (strcmp(pred, "ugt") == 0) return "ule";
    if (strcmp(pred, "uge") == 0) return "ult";
    if (strcmp(pred, "ult") == 0) return "uge";
    if (strcmp(pred, "ule") == 0) return "ugt";
    if (strcmp(pred, "sgt") == 0) return "sle";
    if (strcmp(pred, "sge") == 0) return "slt";
    if (strcmp(pred, "slt") == 0) return "sge";
    if (strcmp(pred, "sle") == 0) return "sgt";
    return pred;
}

static void build_fn_tables(const AudLlvmFunc *fn, const AudLlvmModule *mod, FnTables *t) {
    memset(t, 0, sizeof(*t));
    aud_map_init(&t->param_widths);
    aud_map_init(&t->icmp_ptr);
    aud_map_init(&t->int_cmps);
    aud_map_init(&t->int_casts);
    aud_map_init(&t->int_binops);
    aud_map_init(&t->xor_inv);
    aud_map_init(&t->bool_comb);
    aud_map_init(&t->gep_slot);
    aud_map_init(&t->gep_base);
    aud_map_init(&t->calloc_bases);
    aud_map_init(&t->alloc_caps);

    for (size_t i = 0; i < fn->nparams; i++) {
        uint32_t w = fn->params[i].has_int_width ? fn->params[i].int_width : 0;
        aud_map_set(&t->param_widths, fn->params[i].reg, (void *)(uintptr_t)(w + 1));
    }

    for (size_t bi = 0; bi < fn->nblocks; bi++) {
        const AudLlvmBlock *blk = &fn->blocks[bi];
        for (size_t ii = 0; ii < blk->insts.len; ii++) {
            const char *ln = blk->insts.items[ii];
            char dst[128]; const char *rhs = NULL;
            if (!split_reg_def(ln, dst, sizeof(dst), &rhs)) continue;

            char callee[256], args_b[1024];
            if (parse_call_or_invoke(rhs, callee, sizeof(callee), args_b, sizeof(args_b))) {
                AudStrVec args; aud_sv_init(&args);
                aud_split_top_commas(args_b, &args);
                if (strcmp(callee, "calloc") == 0) {
                    aud_map_set(&t->calloc_bases, dst, (void *)1);
                    int64_t cnt = 0, sz = 0;
                    if (args.len == 2 && parse_last_token_int(args.items[0], &cnt) && parse_last_token_int(args.items[1], &sz) && cnt >= 0 && sz >= 0)
                        aud_map_set(&t->alloc_caps, dst, (void *)(uintptr_t)(cnt * sz + 1));
                } else if ((strcmp(callee, "malloc") == 0 || strcmp(callee, "_Znwm") == 0 || strcmp(callee, "_Znam") == 0) && args.len == 1) {
                    int64_t nb = 0;
                    if (parse_last_token_int(args.items[0], &nb) && nb >= 0)
                        aud_map_set(&t->alloc_caps, dst, (void *)(uintptr_t)(nb + 1));
                }
                aud_sv_free(&args);
                continue;
            }

            if (aud_starts_with(rhs, "alloca ")) {
                const char *at = rhs + 7;
                const char *cm = strchr(at, ',');
                char *ty = cm ? aud_xstrndup(at, (size_t)(cm - at)) : aud_xstrdup(at);
                size_t bytes = aud_llvm_type_bytes(ty, mod);
                if (bytes > 0) aud_map_set(&t->alloc_caps, dst, (void *)(uintptr_t)(bytes + 1));
                free(ty);
                continue;
            }

            char base[128]; int64_t goff = 0; bool has_off = false;
            if (parse_gep_inst(rhs, mod, base, sizeof(base), &goff, &has_off)) {
                aud_map_set(&t->gep_base, dst, aud_xstrdup(base));
                if (has_off) {
                    const char *rb = base;
                    int64_t acc = goff;
                    GepSlotDef *prev = aud_map_get(&t->gep_slot, base);
                    if (prev) { rb = prev->base; acc += prev->off; }
                    GepSlotDef *gs = aud_xmalloc(sizeof(GepSlotDef));
                    gs->dst = aud_xstrdup(dst);
                    gs->base = aud_xstrdup(rb);
                    gs->off = acc;
                    aud_map_set(&t->gep_slot, dst, gs);
                }
                continue;
            }

            if (aud_starts_with(rhs, "icmp ")) {
                const char *ip = rhs + 5;
                if (aud_starts_with(ip, "samesign ")) ip += 9;
                char pred[16] = {0}, ty[32] = {0}, a[128] = {0}, b[128] = {0};
                if (sscanf(ip, "%15s %31s %127[^,], %127s", pred, ty, a, b) == 4) {
                    char *ta = aud_trim_dup(a), *tb = aud_trim_dup(b);
                    /* strip trailing comma/metadata from tb */
                    char *cm = strchr(tb, ','); if (cm) *cm = '\0';
                    if (strcmp(ty, "ptr") == 0) {
                        const char *pvar = (strcmp(ta, "null") == 0 && tb[0] == '%') ? tb
                                         : (strcmp(tb, "null") == 0 && ta[0] == '%') ? ta : NULL;
                        if (pvar) aud_map_set(&t->icmp_ptr, dst, aud_fmt("%s\x1f%s", pred, pvar));
                    } else if (ty[0] == 'i' && isdigit((unsigned char)ty[1])) {
                        uint32_t w = (uint32_t)strtoul(ty + 1, NULL, 10);
                        IntCmpDef *d = aud_xcalloc(1, sizeof(IntCmpDef));
                        *d = (IntCmpDef){ .creg = aud_xstrdup(dst), .op = aud_xstrdup(pred),
                                          .lhs = aud_xstrdup(ta), .rhs = aud_xstrdup(tb), .width = w };
                        aud_map_set(&t->int_cmps, dst, d);
                    }
                    free(ta); free(tb);
                }
                continue;
            }

            if (aud_starts_with(rhs, "xor i1 ")) {
                char xr[128] = {0};
                if (sscanf(rhs, "xor i1 %127[^,], true", xr) == 1) aud_map_set(&t->xor_inv, dst, aud_trim_dup(xr));
                continue;
            }

            if (aud_starts_with(rhs, "and i1 ") || aud_starts_with(rhs, "or i1 ")) {
                char op[8] = {0}, l[128] = {0}, r[128] = {0};
                if (sscanf(rhs, "%7s i1 %127[^,], %127s", op, l, r) == 3)
                    aud_map_set(&t->bool_comb, dst, aud_fmt("%s\x1f%s\x1f%s", op, l, r));
                continue;
            }

            if (aud_starts_with(rhs, "select i1 ")) {
                char c[128] = {0}, tv[128] = {0}, fv[128] = {0};
                if (sscanf(rhs, "select i1 %127[^,], i1 %127[^,], i1 %127s", c, tv, fv) == 3) {
                    const char *kind = (!strcmp(tv, "true") && fv[0] == '%') ? "or"
                                     : (tv[0] == '%' && !strcmp(fv, "false")) ? "and"
                                     : (!strcmp(tv, "false") && fv[0] == '%') ? "and_not_l"
                                     : (tv[0] == '%' && !strcmp(fv, "true")) ? "or_not_l" : NULL;
                    if (kind) aud_map_set(&t->bool_comb, dst, aud_fmt("%s\x1f%s\x1f%s", kind, c,
                                                                      (!strcmp(tv, "true") || !strcmp(tv, "false")) ? fv : tv));
                }
                continue;
            }

            if (aud_starts_with(rhs, "zext ") || aud_starts_with(rhs, "sext ") || aud_starts_with(rhs, "trunc ")) {
                const char *sr = strchr(rhs, '%');
                if (sr) {
                    char sreg[128]; size_t k = 0;
                    while (sr[k] && (isalnum((unsigned char)sr[k]) || sr[k] == '%' || sr[k] == '_' || sr[k] == '.' || sr[k] == '$' || sr[k] == '-') && k + 1 < sizeof(sreg)) {
                        sreg[k] = sr[k]; k++;
                    }
                    sreg[k] = '\0';
                    aud_map_set(&t->int_casts, dst, aud_xstrdup(sreg));
                }
                continue;
            }

            if (aud_starts_with(rhs, "add ") || aud_starts_with(rhs, "sub ") ||
                aud_starts_with(rhs, "and ") || aud_starts_with(rhs, "or ") || aud_starts_with(rhs, "xor ")) {
                char op[16] = {0};
                const char *p = rhs;
                sscanf(p, "%15s", op);
                const char *ip = strstr(p, " i");
                if (ip && isdigit((unsigned char)ip[2])) {
                    uint32_t w = (uint32_t)strtoul(ip + 2, (char **)&p, 10);
                    if (w > 1 && *p == ' ') {
                        char a[128] = {0}, b[128] = {0};
                        if (sscanf(p + 1, "%127[^,], %127s", a, b) == 2) {
                            BinopDef *bd = aud_xcalloc(1, sizeof(BinopDef));
                            bd->dst = aud_xstrdup(dst); bd->op = aud_xstrdup(op);
                            bd->a = aud_trim_dup(a); bd->b = aud_trim_dup(b); bd->width = w;
                            aud_map_set(&t->int_binops, dst, bd);
                        }
                    }
                }
            }
        }
    }
}

static void collect_edge_ptr_refinements(const FnTables *t, const char *creg, bool dir,
                                         RegStateMap *out, unsigned depth) {
    if (depth > 64U || !creg || creg[0] != '%') return;
    const char *xi = aud_map_get(&t->xor_inv, creg);
    if (xi) { collect_edge_ptr_refinements(t, xi, !dir, out, depth + 1U); return; }
    const char *ip = aud_map_get(&t->icmp_ptr, creg);
    if (ip) {
        const char *sep = strchr(ip, '\x1f');
        if (sep) {
            bool is_ne = (strncmp(ip, "ne\x1f", 3) == 0);
            bool nonnull = dir ? is_ne : !is_ne;
            rsm_set(out, sep + 1, nonnull ? NS_NONNULL : NS_NULL_BRANCH);
        }
        return;
    }
    const char *bc = aud_map_get(&t->bool_comb, creg);
    if (bc) {
        char op[16] = {0}, l[128] = {0}, r[128] = {0};
        if (sscanf(bc, "%15[^\x1f]\x1f%127[^\x1f]\x1f%127s", op, l, r) == 3) {
            if (strcmp(op, "and") == 0 && dir) {
                collect_edge_ptr_refinements(t, l, true, out, depth + 1U);
                collect_edge_ptr_refinements(t, r, true, out, depth + 1U);
            } else if (strcmp(op, "or") == 0 && !dir) {
                collect_edge_ptr_refinements(t, l, false, out, depth + 1U);
                collect_edge_ptr_refinements(t, r, false, out, depth + 1U);
            } else if (strcmp(op, "and_not_l") == 0 && dir) {
                collect_edge_ptr_refinements(t, l, false, out, depth + 1U);
                collect_edge_ptr_refinements(t, r, true, out, depth + 1U);
            } else if (strcmp(op, "or_not_l") == 0 && !dir) {
                collect_edge_ptr_refinements(t, l, true, out, depth + 1U);
                collect_edge_ptr_refinements(t, r, false, out, depth + 1U);
            }
        }
    }
}

static void collect_edge_bool_facts(const FnTables *t, const char *creg, bool dir,
                                    AudStrVec *facts, unsigned depth) {
    if (depth > 64U) return;
    if (!creg || creg[0] != '%') return;
    bf_add(facts, creg, dir);
    const char *xi = aud_map_get(&t->xor_inv, creg);
    if (xi) { collect_edge_bool_facts(t, xi, !dir, facts, depth + 1U); return; }
    const char *bc = aud_map_get(&t->bool_comb, creg);
    if (bc) {
        char op[16] = {0}, l[128] = {0}, r[128] = {0};
        if (sscanf(bc, "%15[^\x1f]\x1f%127[^\x1f]\x1f%127s", op, l, r) == 3) {
            if (strcmp(op, "and") == 0 && dir) {
                collect_edge_bool_facts(t, l, true, facts, depth + 1U);
                collect_edge_bool_facts(t, r, true, facts, depth + 1U);
            } else if (strcmp(op, "or") == 0 && !dir) {
                collect_edge_bool_facts(t, l, false, facts, depth + 1U);
                collect_edge_bool_facts(t, r, false, facts, depth + 1U);
            } else if (strcmp(op, "and_not_l") == 0 && dir) {
                collect_edge_bool_facts(t, l, false, facts, depth + 1U);
                collect_edge_bool_facts(t, r, true, facts, depth + 1U);
            } else if (strcmp(op, "or_not_l") == 0 && !dir) {
                collect_edge_bool_facts(t, l, true, facts, depth + 1U);
                collect_edge_bool_facts(t, r, false, facts, depth + 1U);
            }
        }
    }
}

static Z3_ast encode_bool_fact_z3(AudZ3 *z, const FnTables *t, const char *creg, AudMap *vars) {
    const char *xi = aud_map_get(&t->xor_inv, creg);
    if (xi) return Z3_mk_not(z->ctx, encode_bool_fact_z3(z, t, xi, vars));
    const IntCmpDef *ic = aud_map_get(&t->int_cmps, creg);
    if (ic) {
        uint32_t w = ic->width ? ic->width : 32;
        const char *ops[2] = { ic->lhs, ic->rhs };
        Z3_ast asts[2];
        for (int i = 0; i < 2; i++) {
            if (ops[i][0] == '%') {
                Z3_ast v = (Z3_ast)aud_map_get(vars, ops[i]);
                if (!v) {
                    v = aud_z3_bv_const(z, ops[i], w);
                    aud_map_set(vars, ops[i], (void *)v);
                }
                asts[i] = v;
            } else {
                int64_t val = strtoll(ops[i], NULL, 10);
                asts[i] = aud_z3_bv_i64(z, val, w);
            }
        }
        const char *p = ic->op;
        if (strcmp(p, "eq") == 0) return Z3_mk_eq(z->ctx, asts[0], asts[1]);
        if (strcmp(p, "ne") == 0) return Z3_mk_not(z->ctx, Z3_mk_eq(z->ctx, asts[0], asts[1]));
        if (strcmp(p, "ugt") == 0) return Z3_mk_bvugt(z->ctx, asts[0], asts[1]);
        if (strcmp(p, "uge") == 0) return Z3_mk_bvuge(z->ctx, asts[0], asts[1]);
        if (strcmp(p, "ult") == 0) return Z3_mk_bvult(z->ctx, asts[0], asts[1]);
        if (strcmp(p, "ule") == 0) return Z3_mk_bvule(z->ctx, asts[0], asts[1]);
        if (strcmp(p, "sgt") == 0) return Z3_mk_bvsgt(z->ctx, asts[0], asts[1]);
        if (strcmp(p, "sge") == 0) return Z3_mk_bvsge(z->ctx, asts[0], asts[1]);
        if (strcmp(p, "slt") == 0) return Z3_mk_bvslt(z->ctx, asts[0], asts[1]);
        if (strcmp(p, "sle") == 0) return Z3_mk_bvsle(z->ctx, asts[0], asts[1]);
    }
    AudStr bn; aud_sb_init(&bn); aud_sb_printf(&bn, "__b_%s", creg);
    Z3_ast b = aud_z3_bool_const(z, bn.data);
    aud_sb_free(&bn);
    return b;
}

static bool is_null_guard_refuted_by_z3(const FnTables *t, const AudStrVec *guard_facts, const AudStrVec *blk_facts) {
    if (guard_facts->len == 0 || blk_facts->len == 0) return false;
    AudZ3 z; aud_z3_init(&z);
    Z3_solver s = aud_z3_solver(&z, "QF_BV", 500);
    AudMap vars; aud_map_init(&vars);

    const AudStrVec *sets[2] = { guard_facts, blk_facts };
    for (int si = 0; si < 2; si++) {
        for (size_t i = 0; i < sets[si]->len; i++) {
            const char *sep = strchr(sets[si]->items[i], '\x1f');
            if (!sep) continue;
            char *creg = aud_xstrndup(sets[si]->items[i], (size_t)(sep - sets[si]->items[i]));
            bool dir = (sep[1] == '1');
            Z3_ast f = encode_bool_fact_z3(&z, t, creg, &vars);
            Z3_solver_assert(z.ctx, s, dir ? f : Z3_mk_not(z.ctx, f));
            free(creg);
        }
    }
    aud_map_free(&vars, NULL);
    AudZ3Status st = aud_z3_check(&z, s);
    aud_z3_solver_free(&z, s);
    aud_z3_free(&z);
    return st == AUD_Z3_UNSAT;
}

/* ---- Local nullable callees ---- */
static void infer_local_nullable_callees(const AudLlvmModule *mod, AudMap *nullable) {
    for (size_t i = 0; ALLOC_NULLABLE_CALLEES[i]; i++) {
        aud_map_set(nullable, ALLOC_NULLABLE_CALLEES[i], (void *)1);
    }
    for (size_t fi = 0; fi < mod->nfuncs; fi++) {
        const AudLlvmFunc *f = &mod->funcs[fi];
        const char *at = strchr(f->header, '@');
        if (!at) continue;
        bool ret_ptr = false;
        for (const char *p = f->header; p < at; p++) {
            if (strncmp(p, "ptr", 3) == 0 && (p == f->header || !isalnum((unsigned char)p[-1])) && !isalnum((unsigned char)p[3])) {
                ret_ptr = true; break;
            }
        }
        if (!ret_ptr) continue;
        AudStrVec ret_regs; aud_sv_init(&ret_regs);
        bool direct_null = false;
        for (size_t i = 0; i < f->raw_body.len; i++) {
            const char *s = f->raw_body.items[i];
            while (*s == ' ' || *s == '\t') s++;
            if (aud_starts_with(s, "ret ptr null")) { direct_null = true; break; }
            if (aud_starts_with(s, "ret ptr %")) {
                const char *r = s + 8;
                const char *e = r;
                while (*e && !isspace((unsigned char)*e) && *e != ',') e++;
                aud_sv_push_owned(&ret_regs, aud_xstrndup(r, (size_t)(e - r)));
            }
        }
        if (!direct_null && ret_regs.len > 0) {
            for (size_t i = 0; i < f->raw_body.len && !direct_null; i++) {
                const char *s = f->raw_body.items[i];
                while (*s == ' ' || *s == '\t') s++;
                char dst[128]; const char *rhs = NULL;
                if (split_reg_def(s, dst, sizeof(dst), &rhs) && aud_sv_contains(&ret_regs, dst)) {
                    if ((aud_starts_with(rhs, "phi ptr ") || aud_starts_with(rhs, "select i1 ")) &&
                        (strstr(rhs, "[ null,") || strstr(rhs, "[null,") || strstr(rhs, "ptr null"))) {
                        direct_null = true;
                    }
                }
            }
        }
        if (direct_null) aud_map_set(nullable, f->name, (void *)1);
        aud_sv_free(&ret_regs);
    }
}

/* ---- Finding Builder ---- */
typedef struct {
    char *bug_id;
    char *severity;
    char *file;
    size_t line;
    char *func;
    char *block;
    char *reg;
    char *message;
    char func_sha256[65];
    bool z3_refuted;
    char *exposure;
    AudStrVec entry_path;
    bool has_waiver;
    char *waiver_reviewer;
    char *waiver_reason;
    char *waiver_sha;
} FindingRec;

static void finding_rec_free(FindingRec *f) {
    free(f->bug_id); free(f->severity); free(f->file); free(f->func);
    free(f->block); free(f->reg); free(f->message); free(f->exposure);
    aud_sv_free(&f->entry_path);
    free(f->waiver_reviewer); free(f->waiver_reason); free(f->waiver_sha);
}

static const char *resolve_root_reg(const FnTables *t, const char *reg) {
    const char *cur = reg;
    for (int d = 0; d < 16; d++) {
        const char *prev = aud_map_get(&t->gep_base, cur);
        if (!prev || strcmp(prev, cur) == 0) break;
        cur = prev;
    }
    return cur;
}

static size_t inst_src_line(const AudLlvmFunc *fn, size_t bi, size_t ii) {
    if (fn->blocks[bi].lines && ii < fn->blocks[bi].insts.len && fn->blocks[bi].lines[ii] > 0)
        return fn->blocks[bi].lines[ii];
    return fn->func_line;
}

static bool inst_is_sys(const AudLlvmFunc *fn, size_t bi, size_t ii) {
    if (fn->func_is_system) return true;
    if (fn->blocks[bi].is_system_loc && ii < fn->blocks[bi].insts.len) return fn->blocks[bi].is_system_loc[ii];
    return false;
}

static void sv_remove(AudStrVec *v, const char *s) {
    for (size_t i = 0; i < v->len; ) {
        if (strcmp(v->items[i], s) == 0) {
            free(v->items[i]);
            memmove(&v->items[i], &v->items[i + 1], (v->len - i - 1) * sizeof(char *));
            v->len--;
        } else {
            i++;
        }
    }
}

static bool sv_eq_set(const AudStrVec *a, const AudStrVec *b) {
    if (a->len != b->len) return false;
    for (size_t i = 0; i < a->len; i++) if (!aud_sv_contains(b, a->items[i])) return false;
    return true;
}

static void push_bug(AudPtrVec *findings, const char *id, const char *sev, const char *rel_file,
                     const AudLlvmFunc *fn, size_t bi, size_t ii, const char *blk, const char *reg, char *msg_owned) {
    FindingRec *fr = aud_xcalloc(1, sizeof(FindingRec));
    fr->bug_id = aud_xstrdup(id);
    fr->severity = aud_xstrdup(sev);
    fr->file = aud_xstrdup(rel_file);
    fr->line = inst_src_line(fn, bi, ii);
    fr->func = aud_xstrdup(fn->demangled_name);
    fr->block = aud_xstrdup(blk);
    fr->reg = aud_xstrdup(reg);
    fr->message = msg_owned;
    memcpy(fr->func_sha256, fn->func_sha256, 65);
    fr->exposure = aud_xstrdup("");
    aud_sv_init(&fr->entry_path);
    aud_pv_push(findings, fr);
}

static void assert_bv_pred(AudZ3 *z, Z3_solver s, const char *op, Z3_ast l, Z3_ast r) {
    Z3_ast e = NULL;
    if (!strcmp(op, "eq")) e = Z3_mk_eq(z->ctx, l, r);
    else if (!strcmp(op, "ne")) e = Z3_mk_not(z->ctx, Z3_mk_eq(z->ctx, l, r));
    else if (!strcmp(op, "ugt")) e = Z3_mk_bvugt(z->ctx, l, r);
    else if (!strcmp(op, "uge")) e = Z3_mk_bvuge(z->ctx, l, r);
    else if (!strcmp(op, "ult")) e = Z3_mk_bvult(z->ctx, l, r);
    else if (!strcmp(op, "ule")) e = Z3_mk_bvule(z->ctx, l, r);
    else if (!strcmp(op, "sgt")) e = Z3_mk_bvsgt(z->ctx, l, r);
    else if (!strcmp(op, "sge")) e = Z3_mk_bvsge(z->ctx, l, r);
    else if (!strcmp(op, "slt")) e = Z3_mk_bvslt(z->ctx, l, r);
    else if (!strcmp(op, "sle")) e = Z3_mk_bvsle(z->ctx, l, r);
    if (e) aud_z3_assert(z, s, e);
}

static void assert_igs_bv(AudZ3 *z, Z3_solver s, const AudStrVec *igs, unsigned w,
                          const char *ta, Z3_ast bva, const char *tb, Z3_ast bvb) {
    for (size_t gi = 0; gi < igs->len; gi++) {
        char gop[16] = {0}, gl[128] = {0}, gr[128] = {0}; unsigned gw = 0;
        if (sscanf(igs->items[gi], "%15[^\x1f]\x1f%u\x1f%127[^\x1f]\x1f%127s", gop, &gw, gl, gr) != 4 || gw != w) continue;
        Z3_ast la = !strcmp(gl, ta) ? bva : (tb && !strcmp(gl, tb)) ? bvb
                  : (gl[0] == '-' || isdigit((unsigned char)gl[0])) ? aud_z3_bv_i64(z, strtoll(gl, NULL, 10), w) : NULL;
        Z3_ast ra = !strcmp(gr, ta) ? bva : (tb && !strcmp(gr, tb)) ? bvb
                  : (gr[0] == '-' || isdigit((unsigned char)gr[0])) ? aud_z3_bv_i64(z, strtoll(gr, NULL, 10), w) : NULL;
        if (la && ra) assert_bv_pred(z, s, gop, la, ra);
    }
}

static void u128_dec(unsigned __int128 v, char out[48]) {
    if (v == 0) { strcpy(out, "0"); return; }
    char tmp[48]; int n = 0, k = 0;
    while (v) { tmp[n++] = (char)('0' + (int)(v % 10)); v /= 10; }
    while (n) out[k++] = tmp[--n];
    out[k] = '\0';
}

static void assert_param_range_bv(AudZ3 *z, Z3_solver s, const char *hdr, unsigned w, const char *reg, Z3_ast bv, bool *has_con) {
    if (!hdr || !reg || reg[0] != '%' || !bv) return;
    size_t rlen = strlen(reg);
    for (const char *p = hdr; (p = strstr(p, "range(i")) != NULL; p += 7) {
        char *ep = NULL;
        unsigned rw = (unsigned)strtoul(p + 7, &ep, 10);
        if (rw != w || !ep || *ep != ' ') continue;
        int64_t lo = strtoll(ep + 1, &ep, 10);
        if (!ep || strncmp(ep, ", ", 2) != 0) continue;
        int64_t hi = strtoll(ep + 2, &ep, 10);
        if (!ep || *ep != ')') continue;
        const char *q = ep + 1;
        while (*q == ' ') q++;
        if (strncmp(q, reg, rlen) == 0 && !isalnum((unsigned char)q[rlen]) && q[rlen] != '_') {
            Z3_ast zlo = aud_z3_bv_i64(z, lo, w), zhi = aud_z3_bv_i64(z, hi, w);
            aud_z3_assert(z, s, Z3_mk_bvult(z->ctx, Z3_mk_bvsub(z->ctx, bv, zlo), Z3_mk_bvsub(z->ctx, zhi, zlo)));
            if (has_con) *has_con = true;
            return;
        }
    }
}

/* ---- Null-Deref + UAF / Double-Free Analyzer ---- */
static void sv_copy(AudStrVec *dst, const AudStrVec *src, bool clear_first) {
    if (clear_first) aud_sv_clear(dst);
    for (size_t k = 0; k < src->len; k++) aud_sv_push(dst, src->items[k]);
}

static void sv_intersect_arrived(const AudPtrVec *arrived, AudStrVec *out, bool unique) {
    aud_sv_init(out);
    if (!arrived || arrived->len == 0) return;
    const AudStrVec *v0 = (const AudStrVec *)arrived->items[0];
    for (size_t k = 0; k < v0->len; k++) {
        bool all = true;
        for (size_t ai = 1; ai < arrived->len; ai++) {
            if (!aud_sv_contains((const AudStrVec *)arrived->items[ai], v0->items[k])) { all = false; break; }
        }
        if (all) {
            if (unique) aud_sv_push_unique(out, v0->items[k]);
            else aud_sv_push(out, v0->items[k]);
        }
    }
}

static void rsm_join_arrived(const AudPtrVec *arrived, RegStateMap *out) {
    AudStrVec all_k; aud_sv_init(&all_k);
    for (size_t ai = 0; ai < arrived->len; ai++) {
        const RegStateMap *rm = (const RegStateMap *)arrived->items[ai];
        if (rm) for (size_t k = 0; k < rm->len; k++) aud_sv_push_unique(&all_k, rm->items[k].k);
    }
    for (size_t ki = 0; ki < all_k.len; ki++) {
        NullState st = rsm_get((const RegStateMap *)arrived->items[0], all_k.items[ki]);
        for (size_t ai = 1; ai < arrived->len; ai++) {
            st = ns_join(st, rsm_get((const RegStateMap *)arrived->items[ai], all_k.items[ki]));
        }
        if (st != NS_UNKNOWN) rsm_set(out, all_k.items[ki], st);
    }
    aud_sv_free(&all_k);
}

static void edge_store_rsm(AudMap *m, const char *key, RegStateMap val, bool *changed) {
    RegStateMap *prev = aud_map_get(m, key);
    if (!prev || !rsm_eq(prev, &val)) {
        *changed = true;
        if (prev) { rsm_free(prev); *prev = val; }
        else { RegStateMap *np = aud_xmalloc(sizeof(RegStateMap)); *np = val; aud_map_set(m, key, np); }
    } else rsm_free(&val);
}

static void edge_store_sv(AudMap *m, const char *key, AudStrVec val) {
    AudStrVec *prev = aud_map_get(m, key);
    if (!prev) {
        AudStrVec *np = aud_xmalloc(sizeof(AudStrVec)); *np = val;
        aud_map_set(m, key, np);
    } else {
        sv_copy(prev, &val, true);
        aud_sv_free(&val);
    }
}

static bool slot_key_for_addr(const FnTables *t, const char *addr, char *sk, size_t sk_sz) {
    GepSlotDef *gs = aud_map_get(&t->gep_slot, addr);
    if (gs) { snprintf(sk, sk_sz, "%s\x1f%lld", gs->base, (long long)gs->off); return true; }
    if (aud_map_has(&t->calloc_bases, addr)) { snprintf(sk, sk_sz, "%s\x1f" "0", addr); return true; }
    return false;
}

static bool run_null_uaf_block(const char *rel_file, const AudLlvmFunc *fn, size_t bi,
                               const FnTables *t, const AudMap *nullable, const AudMap *edge_regs,
                               RegStateMap *regs, RegStateMap *slots, AudStrVec *freed,
                               AudMap *opt_loaded_from, const AudStrVec *bfacts,
                               AudMap *seen_keys, size_t *z3_budget,
                               AudPtrVec *findings, size_t *z3_refuted_cnt) {
    const AudLlvmBlock *blk = &fn->blocks[bi];
    bool terminated = false;
    for (size_t ii = 0; ii < blk->insts.len; ii++) {
        const char *ln = blk->insts.items[ii];
        if (strstr(ln, "@llvm.dbg.") || strstr(ln, "@llvm.lifetime.") || strstr(ln, "@llvm.assume")) continue;
        if (aud_starts_with(ln, "ret ") || strcmp(ln, "unreachable") == 0 || aud_starts_with(ln, "resume ")) {
            terminated = true; break;
        }
        char dst[128], ptr_buf[128] = {0}, sink_op[128] = {0};
        const char *rhs = NULL, *sink_ptr = NULL;

        if (split_reg_def(ln, dst, sizeof(dst), &rhs)) {
            sv_remove(freed, dst);
            if (aud_starts_with(rhs, "phi ptr ")) {
                const char *p = rhs + 8;
                bool may_null = false;
                while ((p = strchr(p, '[')) != NULL) {
                    const char *cm = strchr(p, ','), *cb = strchr(p, ']');
                    if (!cm || !cb || cm > cb) break;
                    char *v = aud_xstrndup(p + 1, (size_t)(cm - p - 1));
                    char *vt = aud_trim_dup(v); free(v);
                    const char *pct = strchr(cm, '%');
                    char pred[128] = {0};
                    if (pct && pct < cb) {
                        size_t kl = (size_t)(cb - pct);
                        while (kl > 0 && isspace((unsigned char)pct[kl - 1])) kl--;
                        if (kl < sizeof(pred)) { memcpy(pred, pct, kl); pred[kl] = '\0'; }
                    }
                    char *ek = aud_fmt("%s\x1f%s", pred, blk->label);
                    RegStateMap *pm = aud_map_get(edge_regs, ek);
                    free(ek);
                    if (strcmp(vt, "null") == 0 || (pm && rsm_get(pm, vt) == NS_MAY_NULL)) may_null = true;
                    free(vt);
                    p = cb + 1;
                }
                rsm_set(regs, dst, may_null ? NS_MAY_NULL : NS_NONNULL);
                continue;
            }
            if (aud_starts_with(rhs, "select i1 ")) {
                char c[128] = {0}, tv[128] = {0}, fv[128] = {0};
                if (sscanf(rhs, "select i1 %127[^,], ptr %127[^,], ptr %127[^, \t]", c, tv, fv) == 3) {
                    RegStateMap tref = {0}, fref = {0};
                    collect_edge_ptr_refinements(t, c, true, &tref, 0);
                    collect_edge_ptr_refinements(t, c, false, &fref, 0);
                    const char *rtv = resolve_root_reg(t, tv), *rfv = resolve_root_reg(t, fv);
                    NullState t_r = rsm_get(&tref, tv); if (t_r == NS_UNKNOWN) t_r = rsm_get(&tref, rtv);
                    NullState f_r = rsm_get(&fref, fv); if (f_r == NS_UNKNOWN) f_r = rsm_get(&fref, rfv);
                    bool tb = (strcmp(tv, "null") == 0) || (t_r != NS_UNKNOWN ? t_r != NS_NONNULL : rsm_get(regs, rtv) == NS_MAY_NULL);
                    bool fb2 = (strcmp(fv, "null") == 0) || (f_r != NS_UNKNOWN ? f_r != NS_NONNULL : rsm_get(regs, rfv) == NS_MAY_NULL);
                    rsm_free(&tref); rsm_free(&fref);
                    rsm_set(regs, dst, (tb || fb2) ? NS_MAY_NULL : NS_NONNULL);
                }
                continue;
            }
            char ty_s[64];
            if (parse_load_inst(rhs, ty_s, sizeof(ty_s), ptr_buf, sizeof(ptr_buf))) {
                sink_ptr = ptr_buf;
                snprintf(sink_op, sizeof(sink_op), "load %s", ty_s);
                char sk[192];
                if (strcmp(ty_s, "ptr") == 0 && slot_key_for_addr(t, ptr_buf, sk, sizeof(sk))) {
                    if (opt_loaded_from) aud_map_set(opt_loaded_from, dst, aud_xstrdup(sk));
                    NullState ss = rsm_get(slots, sk);
                    const char *sep = strchr(sk, '\x1f');
                    char *base_r = sep ? aud_xstrndup(sk, (size_t)(sep - sk)) : aud_xstrdup(sk);
                    bool is_cal = aud_map_has(&t->calloc_bases, base_r);
                    free(base_r);
                    if (is_cal && ss == NS_UNKNOWN) { rsm_set(slots, sk, NS_MAY_NULL); ss = NS_MAY_NULL; }
                    if (ss == NS_MAY_NULL) rsm_set(regs, dst, NS_MAY_NULL);
                }
            } else {
                char callee[256], args_b[1024];
                if (parse_call_or_invoke(rhs, callee, sizeof(callee), args_b, sizeof(args_b))) {
                    if (in_str_list(callee, EXIT_CALLEES)) { terminated = true; break; }
                    if (aud_map_has(nullable, callee)) rsm_set(regs, dst, NS_MAY_NULL);
                } else {
                    char base[128]; int64_t goff = 0; bool ho = false;
                    if (parse_gep_inst(rhs, NULL, base, sizeof(base), &goff, &ho)) {
                        NullState bs = rsm_get(regs, base);
                        if (ns_is_bad(bs)) rsm_set(regs, dst, bs);
                        GepSlotDef *gs = aud_map_get(&t->gep_slot, dst);
                        if (gs && aud_map_has(&t->calloc_bases, gs->base)) {
                            char *sk = aud_fmt("%s\x1f%lld", gs->base, (long long)gs->off);
                            if (rsm_get(slots, sk) == NS_UNKNOWN) rsm_set(slots, sk, NS_MAY_NULL);
                            free(sk);
                        }
                    }
                }
            }
        } else {
            char val_p[128];
            if (parse_store_inst(ln, val_p, sizeof(val_p), ptr_buf, sizeof(ptr_buf))) {
                sink_ptr = ptr_buf;
                snprintf(sink_op, sizeof(sink_op), "store %s", val_p);
                char sk[192];
                if (slot_key_for_addr(t, ptr_buf, sk, sizeof(sk)) && aud_starts_with(val_p, "ptr ")) {
                    const char *vr = val_p + 4;
                    while (*vr == ' ') vr++;
                    if (strcmp(vr, "null") == 0 || rsm_get(regs, vr) == NS_MAY_NULL) {
                        rsm_set(slots, sk, NS_MAY_NULL);
                    } else {
                        rsm_set(slots, sk, NS_NONNULL);
                        if (vr[0] == '%') aud_sv_clear(freed); /* re-init clears potential freed alias conservatively */
                    }
                }
            } else {
                char callee[256], args_b[1024];
                if (parse_call_or_invoke(ln, callee, sizeof(callee), args_b, sizeof(args_b))) {
                    if (in_str_list(callee, EXIT_CALLEES)) { terminated = true; break; }
                    bool is_free = in_str_list(callee, FREE_CALLEES);
                    bool is_mem = aud_starts_with(callee, "llvm.memset.") ||
                                  aud_starts_with(callee, "llvm.memcpy.") ||
                                  aud_starts_with(callee, "llvm.memmove.");
                    if (is_free || is_mem) {
                        AudStrVec args; aud_sv_init(&args);
                        aud_split_top_commas(args_b, &args);
                        if (args.len >= 1 && parse_last_token_reg(args.items[0], ptr_buf, sizeof(ptr_buf))) {
                            if (is_free) {
                                const char *root = resolve_root_reg(t, ptr_buf);
                                if (findings && aud_sv_contains(freed, root) && !inst_is_sys(fn, bi, ii)) {
                                    char *key = aud_fmt("DF\x1f%s\x1f%s", blk->label, root);
                                    if (aud_map_set(seen_keys, key, (void *)1))
                                        push_bug(findings, "LLVM-DOUBLE-FREE", "CRITICAL", rel_file, fn, bi, ii, blk->label, root,
                                                 aud_fmt("Double-free of `%s` via `@%s` in block `%%%s`", root, callee, blk->label));
                                    free(key);
                                }
                                aud_sv_push_unique(freed, root);
                            } else {
                                sink_ptr = ptr_buf;
                                snprintf(sink_op, sizeof(sink_op), "@%s", callee);
                            }
                        }
                        aud_sv_free(&args);
                    }
                }
            }
        }

        if (findings && sink_ptr && !inst_is_sys(fn, bi, ii)) {
            const char *root = resolve_root_reg(t, sink_ptr);
            if (aud_sv_contains(freed, root)) {
                char *key = aud_fmt("UAF\x1f%s\x1f%s", blk->label, root);
                if (aud_map_set(seen_keys, key, (void *)1))
                    push_bug(findings, "LLVM-UAF", "CRITICAL", rel_file, fn, bi, ii, blk->label, root,
                             aud_fmt("Use-after-free of `%s` at `%s` in block `%%%s`", root, sink_op, blk->label));
                free(key);
            }
            NullState st = rsm_get(regs, sink_ptr);
            if (ns_is_bad(st)) {
                char *key = aud_fmt("NULL\x1f%s\x1f%s", blk->label, root);
                if (aud_map_set(seen_keys, key, (void *)1)) {
                    bool refuted = false;
                    if (st == NS_MAY_NULL && bfacts && bfacts->len > 0 && *z3_budget < 64) {
                        (*z3_budget)++;
                        if (is_null_guard_refuted_by_z3(t, bfacts, bfacts)) { refuted = true; (*z3_refuted_cnt)++; }
                    }
                    if (!refuted)
                        push_bug(findings, "LLVM-NULL-DEREF", "HIGH", rel_file, fn, bi, ii, blk->label, root,
                                 aud_fmt("Possible NULL pointer dereference of `%s` at `%s` in block `%%%s` (nullable path into %%%s)",
                                         root, sink_op, blk->label, blk->label));
                }
                free(key);
            }
        }
    }
    return terminated;
}

static void analyze_null_and_uaf(const char *rel_file, const AudLlvmFunc *fn, const FnTables *t,
                                 const AudMap *nullable, AudPtrVec *findings, size_t *z3_refuted_cnt) {
    if (fn->nblocks == 0 || fn->func_is_system) return;
    size_t *order = aud_xmalloc(fn->nblocks * sizeof(size_t));
    size_t norder = 0;
    aud_rpo_order(fn, order, &norder);
    if (norder == 0) { free(order); return; }
    size_t *rpo_pos = aud_xmalloc(fn->nblocks * sizeof(size_t));
    for (size_t i = 0; i < fn->nblocks; i++) rpo_pos[i] = SIZE_MAX;
    for (size_t oi = 0; oi < norder; oi++) rpo_pos[order[oi]] = oi;

    RegStateMap *in_regs = aud_xcalloc(fn->nblocks, sizeof(RegStateMap));
    RegStateMap *in_slots = aud_xcalloc(fn->nblocks, sizeof(RegStateMap));
    AudStrVec *in_facts = aud_xcalloc(fn->nblocks, sizeof(AudStrVec));
    AudStrVec *in_freed = aud_xcalloc(fn->nblocks, sizeof(AudStrVec));
    for (size_t i = 0; i < fn->nblocks; i++) {
        aud_sv_init(&in_facts[i]);
        aud_sv_init(&in_freed[i]);
    }
    /* Entry parameter nonnull attributes (e.g., C++ `this`) */
    for (size_t i = 0; i < fn->nparams; i++) {
        if (fn->params[i].is_nonnull) rsm_set(&in_regs[order[0]], fn->params[i].reg, NS_NONNULL);
    }

    AudMap edge_regs, edge_slots, edge_facts, edge_freed;
    aud_map_init(&edge_regs); aud_map_init(&edge_slots);
    aud_map_init(&edge_facts); aud_map_init(&edge_freed);

    size_t max_passes = norder > 400 ? 3 : 6;
    for (size_t pass = 0; pass < max_passes; pass++) {
        bool changed = false;
        for (size_t oi = 0; oi < norder; oi++) {
            size_t bi = order[oi];
            const AudLlvmBlock *blk = &fn->blocks[bi];

            RegStateMap regs = (oi == 0) ? rsm_clone(&in_regs[bi]) : (RegStateMap){0};
            RegStateMap slots = (oi == 0) ? rsm_clone(&in_slots[bi]) : (RegStateMap){0};
            AudStrVec facts; aud_sv_init(&facts);
            AudStrVec freed; aud_sv_init(&freed);

            if (oi > 0) {
                AudPtrVec arrived_regs, arrived_slots, arrived_facts, arrived_freed;
                aud_pv_init(&arrived_regs); aud_pv_init(&arrived_slots);
                aud_pv_init(&arrived_facts); aud_pv_init(&arrived_freed);
                for (size_t pi = 0; pi < blk->preds.len; pi++) {
                    char *ek = aud_fmt("%s\x1f%s", blk->preds.items[pi], blk->label);
                    RegStateMap *er = aud_map_get(&edge_regs, ek);
                    if (er) {
                        aud_pv_push(&arrived_regs, er);
                        aud_pv_push(&arrived_slots, aud_map_get(&edge_slots, ek));
                        aud_pv_push(&arrived_facts, aud_map_get(&edge_facts, ek));
                        void *pb_ptr = aud_map_get(&fn->block_idx, blk->preds.items[pi]);
                        size_t pred_bi = pb_ptr ? (size_t)(uintptr_t)pb_ptr - 1 : SIZE_MAX;
                        if (pred_bi < fn->nblocks && rpo_pos[pred_bi] < oi) {
                            void *efr = aud_map_get(&edge_freed, ek);
                            if (efr) aud_pv_push(&arrived_freed, efr);
                        }
                    }
                    free(ek);
                }
                if (arrived_regs.len == 0) {
                    aud_pv_free(&arrived_regs, NULL); aud_pv_free(&arrived_slots, NULL);
                    aud_pv_free(&arrived_facts, NULL); aud_pv_free(&arrived_freed, NULL);
                    aud_sv_free(&facts); aud_sv_free(&freed);
                    continue;
                }
                sv_intersect_arrived(&arrived_facts, &facts, false);
                if (arrived_freed.len > 0 && arrived_freed.len == arrived_regs.len) {
                    sv_intersect_arrived(&arrived_freed, &freed, true);
                }
                rsm_join_arrived(&arrived_regs, &regs);
                rsm_join_arrived(&arrived_slots, &slots);

                if (!rsm_eq(&in_regs[bi], &regs) || !rsm_eq(&in_slots[bi], &slots) || !sv_eq_set(&in_freed[bi], &freed)) {
                    rsm_free(&in_regs[bi]); in_regs[bi] = rsm_clone(&regs);
                    rsm_free(&in_slots[bi]); in_slots[bi] = rsm_clone(&slots);
                    changed = true;
                }
                sv_copy(&in_facts[bi], &facts, true);
                sv_copy(&in_freed[bi], &freed, true);

                aud_pv_free(&arrived_regs, NULL); aud_pv_free(&arrived_slots, NULL);
                aud_pv_free(&arrived_facts, NULL); aud_pv_free(&arrived_freed, NULL);
            } else {
                sv_copy(&facts, &in_facts[bi], false);
                sv_copy(&freed, &in_freed[bi], false);
            }

            AudMap loaded_from; aud_map_init(&loaded_from);
            bool terminated = run_null_uaf_block(rel_file, fn, bi, t, nullable, &edge_regs,
                                                 &regs, &slots, &freed, &loaded_from,
                                                 NULL, NULL, NULL, NULL, NULL);

            if (!terminated) {
                const char *term = blk->insts.len ? blk->insts.items[blk->insts.len - 1] : "";
                char creg[128] = {0}, tlbl[128] = {0}, flbl[128] = {0};
                bool is_br_cond = aud_starts_with(term, "br i1 ") &&
                    sscanf(term, "br i1 %127[^,], label %%%127[^,], label %%%127s", creg, tlbl, flbl) == 3;
                for (size_t si = 0; si < blk->succs.len; si++) {
                    const char *slbl = blk->succs.items[si];
                    RegStateMap er = rsm_clone(&regs), es = rsm_clone(&slots);
                    AudStrVec ef; aud_sv_init(&ef); sv_copy(&ef, &facts, false);
                    AudStrVec efr; aud_sv_init(&efr); sv_copy(&efr, &freed, false);

                    if (is_br_cond) {
                        bool dir = (strcmp(slbl, tlbl) == 0);
                        collect_edge_bool_facts(t, creg, dir, &ef, 0);
                        RegStateMap refs = {0};
                        collect_edge_ptr_refinements(t, creg, dir, &refs, 0);
                        for (size_t ri = 0; ri < refs.len; ri++) {
                            const char *pr = refs.items[ri].k;
                            NullState ns = refs.items[ri].st;
                            if (ns == NS_NULL_BRANCH) {
                                if (rsm_get(&er, pr) != NS_MAY_NULL) rsm_set(&er, pr, NS_NULL_BRANCH);
                            } else {
                                rsm_set(&er, pr, ns);
                                const char *lsk = aud_map_get(&loaded_from, pr);
                                if (lsk) rsm_set(&es, lsk, ns);
                            }
                        }
                        rsm_free(&refs);
                    }

                    char *ek = aud_fmt("%s\x1f%s", blk->label, slbl);
                    edge_store_rsm(&edge_regs, ek, er, &changed);
                    edge_store_rsm(&edge_slots, ek, es, &changed);
                    edge_store_sv(&edge_facts, ek, ef);
                    edge_store_sv(&edge_freed, ek, efr);
                    free(ek);
                }
            }

            aud_map_free(&loaded_from, free);
            rsm_free(&regs); rsm_free(&slots);
            aud_sv_free(&facts); aud_sv_free(&freed);
        }
        if (!changed) break;
    }

    /* Emit pass: check dereferences and double-free/UAF */
    AudMap seen_keys; aud_map_init(&seen_keys);
    size_t z3_budget = 0;
    for (size_t oi = 0; oi < norder; oi++) {
        size_t bi = order[oi];
        if (oi > 0 && in_regs[bi].len == 0 && in_slots[bi].len == 0 && in_freed[bi].len == 0) {
            bool has_pred = false;
            for (size_t pi = 0; pi < fn->blocks[bi].preds.len; pi++) {
                char *ek = aud_fmt("%s\x1f%s", fn->blocks[bi].preds.items[pi], fn->blocks[bi].label);
                if (aud_map_has(&edge_regs, ek)) has_pred = true;
                free(ek);
            }
            if (!has_pred) continue;
        }
        RegStateMap regs = rsm_clone(&in_regs[bi]), slots = rsm_clone(&in_slots[bi]);
        AudStrVec freed; aud_sv_init(&freed); sv_copy(&freed, &in_freed[bi], false);
        run_null_uaf_block(rel_file, fn, bi, t, nullable, &edge_regs,
                           &regs, &slots, &freed, NULL, &in_facts[bi],
                           &seen_keys, &z3_budget, findings, z3_refuted_cnt);
        rsm_free(&regs); rsm_free(&slots); aud_sv_free(&freed);
    }

    aud_map_free(&seen_keys, NULL);
    for (size_t i = 0; i < fn->nblocks; i++) {
        rsm_free(&in_regs[i]); rsm_free(&in_slots[i]);
        aud_sv_free(&in_facts[i]); aud_sv_free(&in_freed[i]);
    }
    free(in_regs); free(in_slots); free(in_facts); free(in_freed);
    for (size_t i = 0; i < edge_regs.cap; i++) if (edge_regs.slots[i].state == 1) { rsm_free(edge_regs.slots[i].val); free(edge_regs.slots[i].val); }
    aud_map_free(&edge_regs, NULL);
    for (size_t i = 0; i < edge_slots.cap; i++) if (edge_slots.slots[i].state == 1) { rsm_free(edge_slots.slots[i].val); free(edge_slots.slots[i].val); }
    aud_map_free(&edge_slots, NULL);
    for (size_t i = 0; i < edge_facts.cap; i++) if (edge_facts.slots[i].state == 1) { aud_sv_free(edge_facts.slots[i].val); free(edge_facts.slots[i].val); }
    aud_map_free(&edge_facts, NULL);
    for (size_t i = 0; i < edge_freed.cap; i++) if (edge_freed.slots[i].state == 1) { aud_sv_free(edge_freed.slots[i].val); free(edge_freed.slots[i].val); }
    aud_map_free(&edge_freed, NULL);
    free(rpo_pos);
    free(order);
}

static bool is_select_guarded(const AudLlvmBlock *blk, size_t ii, const char *dst,
                              const char *op_a, const char *op_b, const FnTables *t) {
    if (ii + 1 >= blk->insts.len || !strstr(blk->insts.items[ii + 1], "= select i1 ")) return false;
    const char *srhs = strstr(blk->insts.items[ii + 1], "= select i1 ") + 12;
    char sc[128] = {0}, st[128] = {0}, sf[128] = {0};
    if (sscanf(srhs, "%127[^,], %127[^,], %127[^\n]", sc, st, sf) != 3) return false;
    if (!strstr(sf, dst) && !strstr(st, dst)) return false;
    const IntCmpDef *icd = aud_map_get(&t->int_cmps, sc);
    if (!icd) return false;
    bool match_a = (op_a && op_a[0] == '%' && (strcmp(icd->lhs, op_a) == 0 || strcmp(icd->rhs, op_a) == 0));
    bool match_b = (op_b && op_b[0] == '%' && (strcmp(icd->lhs, op_b) == 0 || strcmp(icd->rhs, op_b) == 0));
    return match_a || match_b;
}

static Z3_ast nsw_tok_bv(AudZ3 *z, unsigned w, const char *tok, const char *reg_a, Z3_ast bv_a, const char *reg_b, Z3_ast bv_b) {
    if (!tok || !*tok) return NULL;
    if (reg_a && strcmp(tok, reg_a) == 0) return bv_a;
    if (reg_b && strcmp(tok, reg_b) == 0) return bv_b;
    if (tok[0] == '%') return aud_z3_bv_const(z, tok, w);
    if (tok[0] == '-' || isdigit((unsigned char)tok[0])) return aud_z3_bv_i64(z, strtoll(tok, NULL, 10), w);
    return NULL;
}

static void assert_nsw_select_bv(AudZ3 *z, Z3_solver s, const AudLlvmBlock *blk, size_t max_ii,
                                 const FnTables *t, unsigned w, const char *reg, Z3_ast bv,
                                 const char *other_reg, Z3_ast other_bv, bool *has_con) {
    if (!reg || reg[0] != '%') return;
    size_t rlen = strlen(reg);
    for (size_t k = 0; k < max_ii; k++) {
        const char *ln = blk->insts.items[k];
        if (!aud_starts_with(ln, reg) || strncmp(ln + rlen, " = select i1 ", 13) != 0) continue;
        const char *sr = ln + rlen + 13;
        char sc[128] = {0}, ty1[32] = {0}, st[128] = {0}, ty2[32] = {0}, sf[128] = {0};
        if (sscanf(sr, "%127[^,], %31s %127[^,], %31s %127s", sc, ty1, st, ty2, sf) != 5) break;
        const IntCmpDef *icd = aud_map_get(&t->int_cmps, sc);
        if (!icd || icd->width != w) break;
        Z3_ast cl = nsw_tok_bv(z, w, icd->lhs, reg, bv, other_reg, other_bv);
        Z3_ast cr = nsw_tok_bv(z, w, icd->rhs, reg, bv, other_reg, other_bv);
        Z3_ast tv = nsw_tok_bv(z, w, st, reg, bv, other_reg, other_bv);
        Z3_ast fv = nsw_tok_bv(z, w, sf, reg, bv, other_reg, other_bv);
        if (!cl || !cr || !tv || !fv) break;
        Z3_ast cond = NULL;
        if (!strcmp(icd->op, "eq")) cond = Z3_mk_eq(z->ctx, cl, cr);
        else if (!strcmp(icd->op, "ne")) cond = Z3_mk_not(z->ctx, Z3_mk_eq(z->ctx, cl, cr));
        else if (!strcmp(icd->op, "ugt")) cond = Z3_mk_bvugt(z->ctx, cl, cr);
        else if (!strcmp(icd->op, "uge")) cond = Z3_mk_bvuge(z->ctx, cl, cr);
        else if (!strcmp(icd->op, "ult")) cond = Z3_mk_bvult(z->ctx, cl, cr);
        else if (!strcmp(icd->op, "ule")) cond = Z3_mk_bvule(z->ctx, cl, cr);
        else if (!strcmp(icd->op, "sgt")) cond = Z3_mk_bvsgt(z->ctx, cl, cr);
        else if (!strcmp(icd->op, "sge")) cond = Z3_mk_bvsge(z->ctx, cl, cr);
        else if (!strcmp(icd->op, "slt")) cond = Z3_mk_bvslt(z->ctx, cl, cr);
        else if (!strcmp(icd->op, "sle")) cond = Z3_mk_bvsle(z->ctx, cl, cr);
        if (cond) {
            aud_z3_assert(z, s, Z3_mk_eq(z->ctx, bv, Z3_mk_ite(z->ctx, cond, tv, fv)));
            if (has_con) *has_con = true;
        }
        break;
    }
}

/* ---- Integer Guard Propagation, Static OOB, Div-by-Zero, Shift-UB, NSW Overflow ---- */
static void analyze_oob_div_shift_nsw(const char *rel_file, const AudLlvmFunc *fn, const FnTables *t,
                                      const AudLlvmModule *mod, bool check_nsw,
                                      AudPtrVec *findings, size_t *z3_refuted_cnt) {
    if (fn->nblocks == 0 || fn->func_is_system) return;

    /* 1. Static OOB */
    AudMap seen_oob; aud_map_init(&seen_oob);
    for (size_t bi = 0; bi < fn->nblocks; bi++) {
        const AudLlvmBlock *blk = &fn->blocks[bi];
        for (size_t ii = 0; ii < blk->insts.len; ii++) {
            const char *ln = blk->insts.items[ii];
            if (strstr(ln, "@llvm.dbg.") || strstr(ln, "@llvm.lifetime.") || inst_is_sys(fn, bi, ii)) continue;
            char dst[128]; const char *rhs = NULL;
            char acc_ptr[128] = {0};
            int64_t acc_bytes = -1;
            char acc_kind[64] = {0};

            if (split_reg_def(ln, dst, sizeof(dst), &rhs)) {
                char ty_s[64];
                if (parse_load_inst(rhs, ty_s, sizeof(ty_s), acc_ptr, sizeof(acc_ptr))) {
                    size_t b = aud_llvm_type_bytes(ty_s, mod);
                    if (b > 0) { acc_bytes = (int64_t)b; snprintf(acc_kind, sizeof(acc_kind), "load %s", ty_s); }
                }
            } else {
                char val_p[128];
                if (parse_store_inst(ln, val_p, sizeof(val_p), acc_ptr, sizeof(acc_ptr))) {
                    char st_ty[64] = {0};
                    sscanf(val_p, "%63s", st_ty);
                    size_t b = aud_llvm_type_bytes(st_ty, mod);
                    if (b > 0) { acc_bytes = (int64_t)b; snprintf(acc_kind, sizeof(acc_kind), "store %s", st_ty); }
                } else {
                    char callee[256], args_b[1024];
                    if (parse_call_or_invoke(ln, callee, sizeof(callee), args_b, sizeof(args_b)) &&
                        (aud_starts_with(callee, "llvm.memset.") || aud_starts_with(callee, "llvm.memcpy."))) {
                        AudStrVec args; aud_sv_init(&args);
                        aud_split_top_commas(args_b, &args);
                        if (args.len >= 3 && parse_last_token_reg(args.items[0], acc_ptr, sizeof(acc_ptr))) {
                            int64_t nb = 0;
                            if (parse_last_token_int(args.items[2], &nb)) {
                                acc_bytes = nb;
                                snprintf(acc_kind, sizeof(acc_kind), "@%s", callee);
                            }
                        }
                        aud_sv_free(&args);
                    }
                }
            }

            if (acc_ptr[0] && acc_bytes > 0) {
                const char *base = acc_ptr;
                int64_t off = 0;
                GepSlotDef *gs = aud_map_get(&t->gep_slot, acc_ptr);
                if (gs) { base = gs->base; off = gs->off; }
                else if (!aud_map_has(&t->alloc_caps, acc_ptr)) continue;

                uintptr_t cap1 = (uintptr_t)aud_map_get(&t->alloc_caps, base);
                if (cap1 == 0) continue;
                int64_t cap = (int64_t)(cap1 - 1);
                if (off < 0 || off + acc_bytes > cap) {
                    char *ok = aud_fmt("%s\x1f%lld", base, (long long)off);
                    if (aud_map_set(&seen_oob, ok, (void *)1))
                        push_bug(findings, "LLVM-STATIC-OOB", "CRITICAL", rel_file, fn, bi, ii, blk->label, base,
                                 aud_fmt("Out-of-bounds %s on `%s`: byte span [%lld..%lld) exceeds allocated %lld byte(s)",
                                         acc_kind, base, (long long)off, (long long)(off + acc_bytes), (long long)cap));
                    free(ok);
                }
            }
        }
    }
    aud_map_free(&seen_oob, NULL);

    /* 2. Forward integer guard + nonzero propagation */
    AudStrVec *in_nz = aud_xcalloc(fn->nblocks, sizeof(AudStrVec));
    AudStrVec *in_igs = aud_xcalloc(fn->nblocks, sizeof(AudStrVec));
    bool *seen_b = aud_xcalloc(fn->nblocks, sizeof(bool));
    for (size_t i = 0; i < fn->nblocks; i++) { aud_sv_init(&in_nz[i]); aud_sv_init(&in_igs[i]); }

    size_t *q = aud_xmalloc((fn->nblocks * 4 + 16) * sizeof(size_t));
    size_t qh = 0, qt = 0;
    q[qt++] = 0;
    seen_b[0] = true;
    size_t steps = 0;
    while (qh < qt && steps < 256) {
        size_t bi = q[qh++]; steps++;
        const AudLlvmBlock *blk = &fn->blocks[bi];
        const char *term = blk->insts.len ? blk->insts.items[blk->insts.len - 1] : "";
        char creg[128] = {0}, tlbl[128] = {0}, flbl[128] = {0};
        bool is_br = aud_starts_with(term, "br i1 ") &&
            sscanf(term, "br i1 %127[^,], label %%%127[^,], label %%%127s", creg, tlbl, flbl) == 3;
        for (size_t si = 0; si < blk->succs.len; si++) {
            const char *slbl = blk->succs.items[si];
            uintptr_t sbi1 = (uintptr_t)aud_map_get(&fn->block_idx, slbl);
            if (sbi1 == 0) continue;
            size_t sbi = sbi1 - 1;
            AudStrVec out_nz; aud_sv_init(&out_nz); sv_copy(&out_nz, &in_nz[bi], false);
            AudStrVec out_ig; aud_sv_init(&out_ig); sv_copy(&out_ig, &in_igs[bi], false);

            if (is_br) {
                bool dir = (strcmp(slbl, tlbl) == 0);
                AudStrVec bfacts; aud_sv_init(&bfacts);
                collect_edge_bool_facts(t, creg, dir, &bfacts, 0);
                for (size_t fi = 0; fi < bfacts.len; fi++) {
                    const char *sep = strchr(bfacts.items[fi], '\x1f');
                    if (!sep) continue;
                    char *cr = aud_xstrndup(bfacts.items[fi], (size_t)(sep - bfacts.items[fi]));
                    const IntCmpDef *ic = aud_map_get(&t->int_cmps, cr);
                    if (ic) {
                        const char *eff_op = (sep[1] == '1') ? ic->op : negate_pred(ic->op);
                        char *ig = aud_fmt("%s\x1f%u\x1f%s\x1f%s", eff_op, ic->width, ic->lhs, ic->rhs);
                        aud_sv_push_unique(&out_ig, ig);
                        free(ig);
                        if ((!strcmp(eff_op, "ne") || !strcmp(eff_op, "ugt") || !strcmp(eff_op, "sgt")) &&
                            !strcmp(ic->rhs, "0") && ic->lhs[0] == '%')
                            aud_sv_push_unique(&out_nz, ic->lhs);
                    }
                    free(cr);
                }
                aud_sv_free(&bfacts);
            }

            if (!seen_b[sbi]) {
                seen_b[sbi] = true;
                sv_copy(&in_nz[sbi], &out_nz, true);
                sv_copy(&in_igs[sbi], &out_ig, true);
                if (qt < fn->nblocks * 4 + 16) q[qt++] = sbi;
            } else {
                AudStrVec f_nz, f_ig;
                AudPtrVec bn = { .items = (void *[2]){ &in_nz[sbi], &out_nz }, .len = 2, .cap = 2 };
                AudPtrVec bi_v = { .items = (void *[2]){ &in_igs[sbi], &out_ig }, .len = 2, .cap = 2 };
                sv_intersect_arrived(&bn, &f_nz, false);
                sv_intersect_arrived(&bi_v, &f_ig, false);
                bool ch = (f_nz.len != in_nz[sbi].len || f_ig.len != in_igs[sbi].len);
                aud_sv_free(&in_nz[sbi]); in_nz[sbi] = f_nz;
                aud_sv_free(&in_igs[sbi]); in_igs[sbi] = f_ig;
                if (ch && qt < fn->nblocks * 4 + 16) q[qt++] = sbi;
            }
            aud_sv_free(&out_nz); aud_sv_free(&out_ig);
        }
    }
    free(q); free(seen_b);

    /* Non-negative facts from zext + masked and */
    AudMap nonneg_regs; aud_map_init(&nonneg_regs);
    for (size_t bi = 0; bi < fn->nblocks; bi++) {
        for (size_t ii = 0; ii < fn->blocks[bi].insts.len; ii++) {
            const char *ln = fn->blocks[bi].insts.items[ii];
            char dst[128]; const char *rhs = NULL;
            if (!split_reg_def(ln, dst, sizeof(dst), &rhs)) continue;
            if (aud_starts_with(rhs, "zext ")) {
                const char *to = strstr(rhs, " to i");
                if (to) {
                    uint32_t dw = (uint32_t)strtoul(to + 5, NULL, 10);
                    uint32_t sw = 0;
                    const char *ip = strstr(rhs, " i");
                    if (ip) sw = (uint32_t)strtoul(ip + 2, NULL, 10);
                    if (dw > sw) aud_map_set(&nonneg_regs, dst, (void *)(uintptr_t)(dw + 1));
                }
            } else if (aud_starts_with(rhs, "and i")) {
                uint32_t w = (uint32_t)strtoul(rhs + 5, NULL, 10);
                const char *cm = strchr(rhs, ',');
                int64_t mask = 0;
                if (cm && w > 1 && parse_last_token_int(cm + 1, &mask) && mask >= 0) {
                    if (w < 64 && (uint64_t)mask < (1ULL << (w - 1))) {
                        aud_map_set(&nonneg_regs, dst, (void *)(uintptr_t)(w + 1));
                    }
                }
            }
        }
    }

    /* Helper lambda-style assertion of in_igs into Z3 */
    for (size_t bi = 0; bi < fn->nblocks; bi++) {
        const AudLlvmBlock *blk = &fn->blocks[bi];
        const AudStrVec *nz = &in_nz[bi];
        const AudStrVec *igs = &in_igs[bi];
        for (size_t ii = 0; ii < blk->insts.len; ii++) {
            const char *ln = blk->insts.items[ii];
            if (inst_is_sys(fn, bi, ii)) continue;
            char dst[128]; const char *rhs = NULL;
            if (!split_reg_def(ln, dst, sizeof(dst), &rhs)) continue;

            /* Div-by-Zero */
            if (aud_starts_with(rhs, "sdiv ") || aud_starts_with(rhs, "udiv ") ||
                aud_starts_with(rhs, "srem ") || aud_starts_with(rhs, "urem ")) {
                char op[16] = {0}, ty[32] = {0}, num[128] = {0}, divisor[128] = {0};
                if (sscanf(rhs, "%15s %31s %127[^,], %127s", op, ty, num, divisor) == 4 && ty[0] == 'i') {
                    uint32_t w = (uint32_t)strtoul(ty + 1, NULL, 10);
                    char *cm = strchr(divisor, ','); if (cm) *cm = '\0';
                    const char *base_div = aud_map_get(&t->int_casts, divisor);
                    if (!base_div) base_div = divisor;
                    bool param_nz = false;
                    for (size_t pi = 0; pi < fn->nparams; pi++) {
                        if (fn->params[pi].range_nonzero &&
                            (strcmp(fn->params[pi].reg, divisor) == 0 || strcmp(fn->params[pi].reg, base_div) == 0))
                            param_nz = true;
                    }
                    if (!param_nz && !aud_sv_contains(nz, divisor) && !aud_sv_contains(nz, base_div) &&
                        divisor[0] == '%' &&
                        (aud_map_has(&t->param_widths, divisor) || aud_map_has(&t->param_widths, base_div))) {
                        uintptr_t pw1 = (uintptr_t)aud_map_get(&t->param_widths, base_div);
                        uint32_t sym_w = (pw1 > 1) ? (uint32_t)(pw1 - 1) : w;
                        AudZ3 z; aud_z3_init(&z);
                        Z3_solver s = aud_z3_solver(&z, "QF_BV", 500);
                        Z3_ast bv = aud_z3_bv_const(&z, base_div, sym_w);
                        assert_igs_bv(&z, s, igs, sym_w, base_div, bv, (w == sym_w) ? divisor : NULL, bv);
                        assert_param_range_bv(&z, s, fn->header, sym_w, base_div, bv, NULL);
                        aud_z3_assert(&z, s, Z3_mk_eq(z.ctx, bv, aud_z3_bv_i64(&z, 0, sym_w)));
                        AudZ3Status chk = aud_z3_check(&z, s);
                        if (chk == AUD_Z3_UNSAT) (*z3_refuted_cnt)++;
                        else if (chk == AUD_Z3_SAT)
                            push_bug(findings, "LLVM-DIV-BY-ZERO", "CRITICAL", rel_file, fn, bi, ii, blk->label, divisor,
                                     aud_fmt("Unguarded `%s i%u` by `%s` in block `%%%s` (Z3 SAT witness: %s=0)",
                                             op, w, divisor, blk->label, base_div));
                        aud_z3_solver_free(&z, s); aud_z3_free(&z);
                    }
                }
                continue;
            }

            /* Shift-UB (constant out-of-range shift or unguarded param shift >= bitwidth) */
            if (aud_starts_with(rhs, "shl ") || aud_starts_with(rhs, "lshr ") || aud_starts_with(rhs, "ashr ")) {
                char op[16] = {0};
                sscanf(rhs, "%15s", op);
                const char *ip = strstr(rhs, " i");
                if (ip && isdigit((unsigned char)ip[2])) {
                    const char *p = NULL;
                    uint32_t w = (uint32_t)strtoul(ip + 2, (char **)&p, 10);
                    if (w > 1 && p && *p == ' ') {
                        char oa[128] = {0}, ob[128] = {0};
                        if (sscanf(p + 1, "%127[^,], %127s", oa, ob) == 2) {
                            int64_t sh_c = 0;
                            if (parse_last_token_int(ob, &sh_c)) {
                                if (sh_c < 0 || sh_c >= (int64_t)w)
                                    push_bug(findings, "LLVM-SHIFT-UB", "HIGH", rel_file, fn, bi, ii, blk->label, dst,
                                             aud_fmt("Out-of-range shift `%s i%u` by %lld in block `%%%s`", op, w, (long long)sh_c, blk->label));
                            } else if (fn->exported && ob[0] == '%' && aud_map_has(&t->param_widths, ob)) {
                                if (is_select_guarded(blk, ii, dst, NULL, ob, t)) { (*z3_refuted_cnt)++; continue; }
                                AudZ3 z; aud_z3_init(&z);
                                Z3_solver s = aud_z3_solver(&z, "QF_BV", 500);
                                Z3_ast bv = aud_z3_bv_const(&z, ob, w);
                                assert_igs_bv(&z, s, igs, w, ob, bv, NULL, NULL);
                                assert_param_range_bv(&z, s, fn->header, w, ob, bv, NULL);
                                aud_z3_assert(&z, s, Z3_mk_bvuge(z.ctx, bv, aud_z3_bv_u64(&z, w, w)));
                                if (aud_z3_check(&z, s) == AUD_Z3_SAT) {
                                    char *wit = aud_z3_eval_str(&z, s, bv);
                                    push_bug(findings, "LLVM-SHIFT-UB", "HIGH", rel_file, fn, bi, ii, blk->label, ob,
                                             aud_fmt("Unguarded `%s i%u` shift amount `%s` (Z3 SAT witness: %s=%s >= %u)", op, w, ob, ob, wit, w));
                                    free(wit);
                                }
                                aud_z3_solver_free(&z, s); aud_z3_free(&z);
                            }
                        }
                    }
                }
                continue;
            }

            /* NSW signed overflow */
            if (check_nsw && (aud_starts_with(rhs, "add ") || aud_starts_with(rhs, "sub ") || aud_starts_with(rhs, "mul ")) && strstr(rhs, " nsw ")) {
                char op[8] = {0};
                sscanf(rhs, "%7s", op);
                const char *ip = strstr(rhs, " i");
                if (ip && isdigit((unsigned char)ip[2])) {
                    const char *p = NULL;
                    uint32_t w = (uint32_t)strtoul(ip + 2, (char **)&p, 10);
                    if ((w == 16 || w == 32 || w == 64) && p && *p == ' ') {
                        char oa[128] = {0}, ob[128] = {0};
                        if (sscanf(p + 1, "%127[^,], %127s", oa, ob) == 2) {
                            char *ta = aud_trim_dup(oa), *tb = aud_trim_dup(ob);
                            char *cm = strchr(tb, ','); if (cm) *cm = '\0';
                            if (aud_map_has(&t->param_widths, ta) || aud_map_has(&t->param_widths, tb)) {
                                if (is_select_guarded(blk, ii, dst, ta, tb, t)) { (*z3_refuted_cnt)++; free(ta); free(tb); continue; }
                                AudZ3 z; aud_z3_init(&z);
                                Z3_solver s = aud_z3_solver(&z, "QF_BV", 500);
                                Z3_ast bva = (ta[0] == '%') ? aud_z3_bv_const(&z, ta, w) : aud_z3_bv_i64(&z, strtoll(ta, NULL, 10), w);
                                Z3_ast bvb = (tb[0] == '%') ? aud_z3_bv_const(&z, tb, w) : aud_z3_bv_i64(&z, strtoll(tb, NULL, 10), w);
                                bool has_con = igs->len > 0;
                                assert_igs_bv(&z, s, igs, w, ta, bva, tb, bvb);
                                assert_param_range_bv(&z, s, fn->header, w, ta, bva, &has_con);
                                assert_param_range_bv(&z, s, fn->header, w, tb, bvb, &has_con);
                                assert_nsw_select_bv(&z, s, blk, ii, t, w, ta, bva, tb, bvb, &has_con);
                                assert_nsw_select_bv(&z, s, blk, ii, t, w, tb, bvb, ta, bva, &has_con);
                                if ((uintptr_t)aud_map_get(&nonneg_regs, ta) == (uintptr_t)(w + 1)) {
                                    aud_z3_assert(&z, s, Z3_mk_bvsge(z.ctx, bva, aud_z3_bv_i64(&z, 0, w)));
                                    has_con = true;
                                }
                                if ((uintptr_t)aud_map_get(&nonneg_regs, tb) == (uintptr_t)(w + 1)) {
                                    aud_z3_assert(&z, s, Z3_mk_bvsge(z.ctx, bvb, aud_z3_bv_i64(&z, 0, w)));
                                    has_con = true;
                                }
                                Z3_ast ea = Z3_mk_sign_ext(z.ctx, w, bva), eb = Z3_mk_sign_ext(z.ctx, w, bvb);
                                Z3_ast rw = !strcmp(op, "add") ? Z3_mk_bvadd(z.ctx, ea, eb)
                                          : !strcmp(op, "sub") ? Z3_mk_bvsub(z.ctx, ea, eb) : Z3_mk_bvmul(z.ctx, ea, eb);
                                char smin_s[48], smax_s[48];
                                unsigned __int128 mask_2w = (w == 64) ? ~((unsigned __int128)0) : ((((unsigned __int128)1) << (w * 2)) - 1);
                                u128_dec(((unsigned __int128)(-(((__int128)1) << (w - 1)))) & mask_2w, smin_s);
                                u128_dec(((unsigned __int128)((((__int128)1) << (w - 1)) - 1)) & mask_2w, smax_s);
                                Z3_ast ov[2] = { Z3_mk_bvslt(z.ctx, rw, aud_z3_bv_str(&z, smin_s, w * 2)),
                                                 Z3_mk_bvsgt(z.ctx, rw, aud_z3_bv_str(&z, smax_s, w * 2)) };
                                aud_z3_assert(&z, s, aud_z3_or(&z, ov, 2));
                                AudZ3Status chk = aud_z3_check(&z, s);
                                if (chk == AUD_Z3_UNSAT && has_con) (*z3_refuted_cnt)++;
                                else if (chk == AUD_Z3_SAT) {
                                    char *wit = aud_z3_eval_str(&z, s, bva);
                                    push_bug(findings, "LLVM-NSW-OVERFLOW", "MEDIUM", rel_file, fn, bi, ii, blk->label, dst,
                                             aud_fmt("Reachable `%s nsw i%u` UB in `%s` (`%s`): Z3 SAT witness `%s`=%s",
                                                     op, w, fn->demangled_name, dst, ta, wit));
                                    free(wit);
                                }
                                aud_z3_solver_free(&z, s); aud_z3_free(&z);
                            }
                            free(ta); free(tb);
                        }
                    }
                }
            }
        }
    }

    aud_map_free(&nonneg_regs, NULL);
    for (size_t i = 0; i < fn->nblocks; i++) { aud_sv_free(&in_nz[i]); aud_sv_free(&in_igs[i]); }
    free(in_nz); free(in_igs);
}

/* ---- Resource Lifecycle & Escape Analyzer (Mem/File Leak, Mutex Leak, Unjoined Thread) ---- */
typedef struct { char *k; char *v; } StrKV;
typedef struct { StrKV *items; size_t len; } StrKVMap;

static const char *skv_get(const StrKVMap *m, const char *k) {
    if (!m || !m->items || !k) return NULL;
    for (size_t i = 0; i < m->len; i++) {
        if (strcmp(m->items[i].k, k) == 0) return m->items[i].v;
    }
    return NULL;
}

static void skv_set(StrKVMap *m, const char *k, const char *v) {
    if (!k || !v) return;
    for (size_t i = 0; i < m->len; i++) {
        if (strcmp(m->items[i].k, k) == 0) {
            if (strcmp(m->items[i].v, v) == 0) return;
            free(m->items[i].v);
            m->items[i].v = aud_xstrdup(v);
            return;
        }
    }
    m->items = aud_xrealloc(m->items, (m->len + 1) * sizeof(StrKV));
    m->items[m->len++] = (StrKV){ aud_xstrdup(k), aud_xstrdup(v) };
}

static void skv_merge(StrKVMap *m, const char *k, const char *v) {
    if (!k || !v || !*v) return;
    const char *cur = skv_get(m, k);
    if (!cur) { skv_set(m, k, v); return; }
    if (strcmp(cur, v) == 0) return;
    /* Split v on '|' and append any missing tokens (capped at 8) */
    AudStr sb; aud_sb_init(&sb); aud_sb_puts(&sb, cur);
    size_t count = 1;
    for (const char *p = cur; *p; p++) if (*p == '|') count++;
    const char *p = v;
    while (*p && count < 8) {
        const char *bar = strchr(p, '|');
        size_t tlen = bar ? (size_t)(bar - p) : strlen(p);
        if (tlen > 0) {
            char *tok = aud_xstrndup(p, tlen);
            bool dup = false;
            const char *cp = sb.data;
            while (*cp) {
                const char *cb = strchr(cp, '|');
                size_t clen = cb ? (size_t)(cb - cp) : strlen(cp);
                if (clen == tlen && strncmp(cp, tok, tlen) == 0) { dup = true; break; }
                cp = cb ? cb + 1 : cp + clen;
            }
            if (!dup) { aud_sb_putc(&sb, '|'); aud_sb_puts(&sb, tok); count++; }
            free(tok);
        }
        p = bar ? bar + 1 : p + tlen;
    }
    if (strcmp(cur, sb.data) != 0) skv_set(m, k, sb.data);
    aud_sb_free(&sb);
}

static void skv_del(StrKVMap *m, const char *k) {
    if (!m || !m->items || !k) return;
    for (size_t i = 0; i < m->len; i++) {
        if (strcmp(m->items[i].k, k) == 0) {
            free(m->items[i].k); free(m->items[i].v);
            memmove(&m->items[i], &m->items[i + 1], (m->len - i - 1) * sizeof(StrKV));
            m->len--;
            return;
        }
    }
}

static StrKVMap skv_clone(const StrKVMap *m) {
    StrKVMap out = {NULL, m ? m->len : 0};
    if (out.len && m->items) {
        out.items = aud_xmalloc(out.len * sizeof(StrKV));
        for (size_t i = 0; i < out.len; i++)
            out.items[i] = (StrKV){ aud_xstrdup(m->items[i].k), aud_xstrdup(m->items[i].v) };
    }
    return out;
}

static void skv_free(StrKVMap *m) {
    if (m->items) {
        for (size_t i = 0; i < m->len; i++) { free(m->items[i].k); free(m->items[i].v); }
        free(m->items);
    }
    m->items = NULL; m->len = 0;
}

static bool skv_eq(const StrKVMap *a, const StrKVMap *b) {
    if (a->len != b->len) return false;
    for (size_t i = 0; i < a->len; i++) {
        const char *bv = skv_get(b, a->items[i].k);
        if (!bv || strcmp(bv, a->items[i].v) != 0) return false;
    }
    return true;
}

static void sv_union_into(AudStrVec *dst, const AudStrVec *src) {
    for (size_t i = 0; i < src->len; i++) aud_sv_push_unique(dst, src->items[i]);
}

static void collect_regs_in_str(const char *s, AudStrVec *out) {
    if (!s) return;
    for (const char *p = s; *p; p++) {
        if (*p == '%' && is_ir_ident_char(p[1])) {
            char buf[128];
            size_t k = 0;
            buf[k++] = *p++;
            while (*p && is_ir_ident_char(*p) && k + 1 < sizeof(buf)) buf[k++] = *p++;
            buf[k] = '\0';
            aud_sv_push_unique(out, buf);
            p--;
        }
    }
}

static void parse_phi_incoming(const char *rhs, AudStrVec *out_preds, AudStrVec *out_vals) {
    const char *p = rhs + 4;
    while ((p = strchr(p, '[')) != NULL) {
        const char *cb = strchr(p, ']');
        if (!cb) break;
        const char *cm = NULL;
        for (const char *q = cb; q > p; q--) {
            if (*q == ',') { cm = q; break; }
        }
        if (!cm || cm <= p) { p = cb + 1; continue; }
        char *v = aud_xstrndup(p + 1, (size_t)(cm - p - 1));
        char *vt = aud_trim_dup(v); free(v);
        const char *pct = strchr(cm, '%');
        if (pct && pct < cb) {
            size_t kl = (size_t)(cb - pct);
            while (kl > 0 && isspace((unsigned char)pct[kl - 1])) kl--;
            char *pred = aud_xstrndup(pct + 1, kl > 0 ? kl - 1 : 0);
            aud_sv_push_owned(out_preds, pred);
            aud_sv_push_owned(out_vals, vt);
        } else {
            free(vt);
        }
        p = cb + 1;
    }
}

static bool is_mem_alloc_callee(const char *c) {
    return strcmp(c, "malloc") == 0 || strcmp(c, "calloc") == 0 ||
           strcmp(c, "realloc") == 0 || strcmp(c, "fopen") == 0;
}

static bool is_mem_release_callee(const char *c) {
    return in_str_list(c, FREE_CALLEES) || strcmp(c, "fclose") == 0;
}

static bool is_non_escaping_libc(const char *c) {
    if (aud_starts_with(c, "llvm.")) return true;
    static const char *const NON_ESC[] = {
        "fseek", "fseeko", "ftell", "ftello", "rewind", "fread", "fwrite",
        "fgetc", "getc", "fgets", "fputc", "putc", "fputs", "fprintf", "vfprintf",
        "fscanf", "vfscanf", "feof", "ferror", "clearerr", "fflush", "fileno",
        "ungetc", "setvbuf", "setbuf", "flockfile", "ftrylockfile", "funlockfile",
        "memcpy", "memmove", "memset", "memcmp", "memchr", "strlen", "strnlen",
        "strcmp", "strncmp", "strcasecmp", "strncasecmp", "strchr", "strrchr",
        "strstr", "strcpy", "strncpy", "strcat", "strncat", "strlcpy", "strlcat",
        "snprintf", "vsnprintf", "sprintf", "vsprintf", "sscanf", "vsscanf",
        "printf", "vprintf", "puts", "putchar", "atoi", "atol", "atoll",
        "strtol", "strtoul", "strtoll", "strtoull", "strtod", "strtof",
        "read", "write", "pread", "pwrite", "stat", "lstat", "fstat", "access",
        "mkdir", "rmdir", "unlink", "open", "close", "perror", "strerror",
        "pthread_mutex_init", "pthread_mutex_destroy", "pthread_mutex_lock",
        "pthread_mutex_unlock", "pthread_mutex_trylock", "pthread_cond_wait",
        "pthread_cond_timedwait", "pthread_join", "pthread_detach", "pthread_equal",
        NULL
    };
    return in_str_list(c, NON_ESC) || in_str_list(c, EXIT_CALLEES);
}

static void add_bucket_edge(AudMap *map, AudStrVec *keys, const char *k, const char *v) {
    AudPtrVec *pv = aud_map_bucket(map, keys, k);
    for (size_t i = 0; i < pv->len; i++) {
        if (strcmp((const char *)pv->items[i], v) == 0) return;
    }
    aud_pv_push(pv, aud_xstrdup(v));
}

static void mutex_key_for_arg(const FnTables *t, const char *mtx_sym, char *out, size_t osz) {
    GepSlotDef *gs = aud_map_get(&t->gep_slot, mtx_sym);
    if (gs) snprintf(out, osz, "X:%s+%lld", gs->base, (long long)gs->off);
    else snprintf(out, osz, "X:%s", mtx_sym);
}

typedef struct {
    size_t bi;
    size_t ii;
    char *callee;
    char *sym;
} ResAcqInfo;

typedef struct {
    const AudLlvmFunc *fn;
    const FnTables *t;
    const AudMap *edge_live;
    const char *rk;
    size_t ret_bi;
    size_t *path;
    bool *on_stack;
    size_t steps;
    size_t z3_calls;
    bool found_sat;
} LeakPathCtx;

static bool is_lock_wrapper_fn(const char *fn_name) {
    if (!fn_name || !*fn_name) return false;
    return aud_ends_with(fn_name, "_begin_tx") ||
           aud_ends_with(fn_name, "_lock") ||
           aud_ends_with(fn_name, "_trylock") ||
           aud_ends_with(fn_name, "_rdlock") ||
           aud_ends_with(fn_name, "_wrlock") ||
           aud_ends_with(fn_name, "_acquire") ||
           strcmp(fn_name, "begin_tx") == 0;
}

#define VS_MAX 8
typedef struct {
    int64_t vals[VS_MAX];
    uint8_t n;
    bool is_bot;
} ValSet;

typedef struct {
    char *k;
    ValSet v;
} RegVS;

typedef struct {
    RegVS *items;
    size_t len;
} ValSetMap;

typedef struct {
    char *rk;
    ValSetMap vs;
} ResFactEntry;

typedef struct {
    ResFactEntry *items;
    size_t len;
} ResFactMap;

static ValSet vs_single(int64_t v) {
    ValSet out = { .vals = {v}, .n = 1, .is_bot = false };
    return out;
}

static bool vs_contains(const ValSet *a, int64_t v) {
    for (uint8_t i = 0; i < a->n; i++) {
        if (a->vals[i] == v) return true;
    }
    return false;
}

static bool vs_eq(const ValSet *a, const ValSet *b) {
    if (a->is_bot != b->is_bot || a->n != b->n) return false;
    for (uint8_t i = 0; i < a->n; i++) {
        if (!vs_contains(b, a->vals[i])) return false;
    }
    return true;
}

static ValSet vs_union(const ValSet *a, const ValSet *b, bool *is_top) {
    *is_top = false;
    if (a->is_bot) return *b;
    if (b->is_bot) return *a;
    ValSet out = *a;
    for (uint8_t i = 0; i < b->n; i++) {
        if (!vs_contains(&out, b->vals[i])) {
            if (out.n >= VS_MAX) { *is_top = true; return out; }
            out.vals[out.n++] = b->vals[i];
        }
    }
    return out;
}

static ValSet vs_intersect_arr(const ValSet *a, const int64_t *vals, size_t nvals) {
    ValSet out = {0};
    for (uint8_t i = 0; i < a->n; i++) {
        for (size_t j = 0; j < nvals; j++) {
            if (a->vals[i] == vals[j]) {
                if (out.n < VS_MAX) out.vals[out.n++] = a->vals[i];
                break;
            }
        }
    }
    if (out.n == 0) out.is_bot = true;
    return out;
}

static ValSet vs_exclude_arr(const ValSet *a, const int64_t *excl, size_t nexcl) {
    ValSet out = {0};
    for (uint8_t i = 0; i < a->n; i++) {
        bool ex = false;
        for (size_t j = 0; j < nexcl; j++) {
            if (a->vals[i] == excl[j]) { ex = true; break; }
        }
        if (!ex && out.n < VS_MAX) out.vals[out.n++] = a->vals[i];
    }
    if (out.n == 0) out.is_bot = true;
    return out;
}

static const ValSet *vsm_get(const ValSetMap *m, const char *k) {
    if (!m || !m->items || !k) return NULL;
    for (size_t i = 0; i < m->len; i++) {
        if (strcmp(m->items[i].k, k) == 0) return &m->items[i].v;
    }
    return NULL;
}

static void vsm_del(ValSetMap *m, const char *k) {
    if (!m || !m->items || !k) return;
    for (size_t i = 0; i < m->len; i++) {
        if (strcmp(m->items[i].k, k) == 0) {
            free(m->items[i].k);
            memmove(&m->items[i], &m->items[i + 1], (m->len - i - 1) * sizeof(RegVS));
            m->len--;
            return;
        }
    }
}

static void vsm_set(ValSetMap *m, const char *k, ValSet v) {
    if (!m || !k) return;
    for (size_t i = 0; i < m->len; i++) {
        if (strcmp(m->items[i].k, k) == 0) {
            m->items[i].v = v;
            return;
        }
    }
    if (m->len >= 64) return;
    m->items = aud_xrealloc(m->items, (m->len + 1) * sizeof(RegVS));
    m->items[m->len++] = (RegVS){ aud_xstrdup(k), v };
}

static ValSetMap vsm_clone(const ValSetMap *m) {
    ValSetMap out = {NULL, m ? m->len : 0};
    if (out.len && m->items) {
        out.items = aud_xmalloc(out.len * sizeof(RegVS));
        for (size_t i = 0; i < out.len; i++)
            out.items[i] = (RegVS){ aud_xstrdup(m->items[i].k), m->items[i].v };
    }
    return out;
}

static void vsm_free(ValSetMap *m) {
    if (m->items) {
        for (size_t i = 0; i < m->len; i++) free(m->items[i].k);
        free(m->items);
    }
    m->items = NULL;
    m->len = 0;
}

static bool vsm_eq(const ValSetMap *a, const ValSetMap *b) {
    if (a->len != b->len) return false;
    for (size_t i = 0; i < a->len; i++) {
        const ValSet *bv = vsm_get(b, a->items[i].k);
        if (!bv || !vs_eq(&a->items[i].v, bv)) return false;
    }
    return true;
}

static void vsm_join_into(ValSetMap *dst, const ValSetMap *src) {
    for (size_t i = 0; i < dst->len; ) {
        const ValSet *sv = vsm_get(src, dst->items[i].k);
        if (!sv) {
            free(dst->items[i].k);
            memmove(&dst->items[i], &dst->items[i + 1], (dst->len - i - 1) * sizeof(RegVS));
            dst->len--;
            continue;
        }
        bool is_top = false;
        ValSet u = vs_union(&dst->items[i].v, sv, &is_top);
        if (is_top) {
            free(dst->items[i].k);
            memmove(&dst->items[i], &dst->items[i + 1], (dst->len - i - 1) * sizeof(RegVS));
            dst->len--;
            continue;
        }
        dst->items[i].v = u;
        i++;
    }
}

static ValSetMap *rfm_get(const ResFactMap *m, const char *rk) {
    if (!m || !m->items || !rk) return NULL;
    for (size_t i = 0; i < m->len; i++) {
        if (strcmp(m->items[i].rk, rk) == 0) return &m->items[i].vs;
    }
    return NULL;
}

static ValSetMap *rfm_get_or_add(ResFactMap *m, const char *rk, const ValSetMap *init_vs) {
    ValSetMap *ex = rfm_get(m, rk);
    if (ex) return ex;
    m->items = aud_xrealloc(m->items, (m->len + 1) * sizeof(ResFactEntry));
    m->items[m->len].rk = aud_xstrdup(rk);
    m->items[m->len].vs = init_vs ? vsm_clone(init_vs) : (ValSetMap){NULL, 0};
    return &m->items[m->len++].vs;
}

static void rfm_del(ResFactMap *m, const char *rk) {
    if (!m || !m->items || !rk) return;
    for (size_t i = 0; i < m->len; i++) {
        if (strcmp(m->items[i].rk, rk) == 0) {
            free(m->items[i].rk);
            vsm_free(&m->items[i].vs);
            memmove(&m->items[i], &m->items[i + 1], (m->len - i - 1) * sizeof(ResFactEntry));
            m->len--;
            return;
        }
    }
}

static ResFactMap rfm_clone(const ResFactMap *m) {
    ResFactMap out = {NULL, m ? m->len : 0};
    if (out.len && m->items) {
        out.items = aud_xmalloc(out.len * sizeof(ResFactEntry));
        for (size_t i = 0; i < out.len; i++) {
            out.items[i].rk = aud_xstrdup(m->items[i].rk);
            out.items[i].vs = vsm_clone(&m->items[i].vs);
        }
    }
    return out;
}

static void rfm_free(ResFactMap *m) {
    if (m->items) {
        for (size_t i = 0; i < m->len; i++) {
            free(m->items[i].rk);
            vsm_free(&m->items[i].vs);
        }
        free(m->items);
    }
    m->items = NULL;
    m->len = 0;
}

static bool rfm_eq(const ResFactMap *a, const ResFactMap *b) {
    if (a->len != b->len) return false;
    for (size_t i = 0; i < a->len; i++) {
        const ValSetMap *bv = rfm_get(b, a->items[i].rk);
        if (!bv || !vsm_eq(&a->items[i].vs, bv)) return false;
    }
    return true;
}

static void update_vsm_on_inst(ValSetMap *vs, const FnTables *t, const char *dst, const char *rhs) {
    vsm_del(vs, dst);
    const char *xi = aud_map_get(&t->xor_inv, dst);
    if (xi) {
        const ValSet *xv = vsm_get(vs, xi);
        if (xv) {
            ValSet nv = {0};
            for (uint8_t i = 0; i < xv->n && nv.n < VS_MAX; i++) {
                int64_t fv = xv->vals[i] ? 0 : 1;
                if (!vs_contains(&nv, fv)) nv.vals[nv.n++] = fv;
            }
            if (nv.n > 0) vsm_set(vs, dst, nv);
        }
        return;
    }
    if (aud_starts_with(rhs, "zext ") || aud_starts_with(rhs, "trunc ")) {
        const char *ic = aud_map_get(&t->int_casts, dst);
        if (ic) {
            const ValSet *sv = vsm_get(vs, ic);
            if (sv) {
                if (strstr(rhs, " to i1") != NULL) {
                    ValSet nv = {0};
                    for (uint8_t i = 0; i < sv->n && nv.n < VS_MAX; i++) {
                        int64_t b = sv->vals[i] & 1;
                        if (!vs_contains(&nv, b)) nv.vals[nv.n++] = b;
                    }
                    if (nv.n > 0) vsm_set(vs, dst, nv);
                } else {
                    vsm_set(vs, dst, *sv);
                }
            }
        }
    }
}

static void rfm_update_on_inst(ValSetMap *pvs, ResFactMap *rf, const FnTables *t,
                               const char *dst, const char *rhs) {
    update_vsm_on_inst(pvs, t, dst, rhs);
    for (size_t i = 0; i < rf->len; i++) update_vsm_on_inst(&rf->items[i].vs, t, dst, rhs);
}

typedef struct {
    char sw_reg[128];
    char def_lbl[128];
    int64_t case_vals[32];
    char case_lbls[32][128];
    size_t ncases;
    bool overflow;
} SwitchInfo;

static bool parse_switch_term(const char *term, SwitchInfo *out) {
    if (!aud_starts_with(term, "switch ")) return false;
    memset(out, 0, sizeof(*out));
    const char *p = term + 7;
    if (*p != 'i') return false;
    while (*p && *p != ' ') p++;
    while (*p == ' ') p++;
    if (*p != '%') return false;
    size_t k = 0;
    while (p[k] && (p[k] == '%' || is_ir_ident_char(p[k])) && k + 1 < sizeof(out->sw_reg)) {
        out->sw_reg[k] = p[k]; k++;
    }
    out->sw_reg[k] = '\0';
    if (k <= 1) return false;
    const char *dl = strstr(p + k, "label %");
    if (!dl) return false;
    dl += 7;
    size_t dk = 0;
    while (dl[dk] && !isspace((unsigned char)dl[dk]) && dl[dk] != '[' && dk + 1 < sizeof(out->def_lbl)) {
        out->def_lbl[dk] = dl[dk]; dk++;
    }
    out->def_lbl[dk] = '\0';
    if (dk == 0) return false;
    const char *lb = strchr(dl + dk, '[');
    if (!lb) return true;
    const char *q = lb + 1;
    while (*q && *q != ']') {
        while (*q && isspace((unsigned char)*q)) q++;
        if (*q == ']' || !*q) break;
        if (*q != 'i') { out->overflow = true; break; }
        while (*q && *q != ' ') q++;
        while (*q == ' ') q++;
        char *ep = NULL;
        long long cv = strtoll(q, &ep, 10);
        if (!ep || ep == q) { out->overflow = true; break; }
        q = ep;
        const char *cl = strstr(q, "label %");
        if (!cl) { out->overflow = true; break; }
        cl += 7;
        size_t ck = 0;
        char clbl[128];
        while (cl[ck] && !isspace((unsigned char)cl[ck]) && cl[ck] != ']' && ck + 1 < sizeof(clbl)) {
            clbl[ck] = cl[ck]; ck++;
        }
        clbl[ck] = '\0';
        if (ck > 0) {
            if (out->ncases < 32) {
                out->case_vals[out->ncases] = (int64_t)cv;
                snprintf(out->case_lbls[out->ncases], sizeof(out->case_lbls[out->ncases]), "%s", clbl);
                out->ncases++;
            } else {
                out->overflow = true;
            }
        }
        q = cl + ck;
    }
    return true;
}

static bool eval_cmp_const(const char *op, int64_t lhs, int64_t rhs) {
    if (!strcmp(op, "eq")) return lhs == rhs;
    if (!strcmp(op, "ne")) return lhs != rhs;
    if (!strcmp(op, "slt")) return lhs < rhs;
    if (!strcmp(op, "sle")) return lhs <= rhs;
    if (!strcmp(op, "sgt")) return lhs > rhs;
    if (!strcmp(op, "sge")) return lhs >= rhs;
    if (!strcmp(op, "ult")) return (uint64_t)lhs < (uint64_t)rhs;
    if (!strcmp(op, "ule")) return (uint64_t)lhs <= (uint64_t)rhs;
    if (!strcmp(op, "ugt")) return (uint64_t)lhs > (uint64_t)rhs;
    if (!strcmp(op, "uge")) return (uint64_t)lhs >= (uint64_t)rhs;
    return true;
}

static bool apply_vsm_edge_constraints(ValSetMap *vs, const FnTables *t, const char *slbl,
                                       bool is_br_cond, const char *creg, const char *tlbl,
                                       const char *flbl, const SwitchInfo *sw, bool has_sw) {
    if (is_br_cond && strcmp(tlbl, flbl) != 0) {
        bool dir = (strcmp(slbl, tlbl) == 0);
        AudStrVec bfacts; aud_sv_init(&bfacts);
        collect_edge_bool_facts(t, creg, dir, &bfacts, 0);
        bool ok = true;
        for (size_t fi = 0; fi < bfacts.len && ok; fi++) {
            const char *sep = strchr(bfacts.items[fi], '\x1f');
            if (!sep) continue;
            char *cr = aud_xstrndup(bfacts.items[fi], (size_t)(sep - bfacts.items[fi]));
            int64_t bval = (sep[1] == '1') ? 1 : 0;
            const ValSet *cur = vsm_get(vs, cr);
            if (cur && !vs_contains(cur, bval)) { ok = false; free(cr); break; }
            vsm_set(vs, cr, vs_single(bval));

            const IntCmpDef *ic = aud_map_get(&t->int_cmps, cr);
            if (ic) {
                const char *eff_op = (bval == 1) ? ic->op : negate_pred(ic->op);
                const char *reg = NULL;
                int64_t cval = 0;
                bool flip = false;
                char *ep = NULL;
                if (ic->lhs[0] == '%' && (ic->rhs[0] == '-' || isdigit((unsigned char)ic->rhs[0]))) {
                    long long v = strtoll(ic->rhs, &ep, 10);
                    if (ep && *ep == '\0') { reg = ic->lhs; cval = (int64_t)v; }
                } else if (ic->rhs[0] == '%' && (ic->lhs[0] == '-' || isdigit((unsigned char)ic->lhs[0]))) {
                    long long v = strtoll(ic->lhs, &ep, 10);
                    if (ep && *ep == '\0') { reg = ic->rhs; cval = (int64_t)v; flip = true; }
                }
                if (reg) {
                    const char *op = eff_op;
                    if (flip) {
                        if (!strcmp(eff_op, "slt")) op = "sgt";
                        else if (!strcmp(eff_op, "sgt")) op = "slt";
                        else if (!strcmp(eff_op, "sle")) op = "sge";
                        else if (!strcmp(eff_op, "sge")) op = "sle";
                        else if (!strcmp(eff_op, "ult")) op = "ugt";
                        else if (!strcmp(eff_op, "ugt")) op = "ult";
                        else if (!strcmp(eff_op, "ule")) op = "uge";
                        else if (!strcmp(eff_op, "uge")) op = "ule";
                    }
                    const ValSet *rcur = vsm_get(vs, reg);
                    if (strcmp(op, "eq") == 0) {
                        if (rcur && !vs_contains(rcur, cval)) ok = false;
                        else vsm_set(vs, reg, vs_single(cval));
                    } else if (rcur) {
                        ValSet filt = {0};
                        for (uint8_t vi = 0; vi < rcur->n; vi++) {
                            if (eval_cmp_const(op, rcur->vals[vi], cval) && filt.n < VS_MAX)
                                filt.vals[filt.n++] = rcur->vals[vi];
                        }
                        if (filt.n == 0) ok = false;
                        else vsm_set(vs, reg, filt);
                    }
                }
            }
            free(cr);
        }
        aud_sv_free(&bfacts);
        return ok;
    }
    if (has_sw) {
        int64_t mvals[32];
        size_t nm = 0;
        for (size_t ci = 0; ci < sw->ncases; ci++) {
            if (strcmp(sw->case_lbls[ci], slbl) == 0 && nm < 32) mvals[nm++] = sw->case_vals[ci];
        }
        bool is_def = (strcmp(sw->def_lbl, slbl) == 0);
        if (nm > 0 && !is_def) {
            const ValSet *cur = vsm_get(vs, sw->sw_reg);
            if (cur) {
                ValSet inter = vs_intersect_arr(cur, mvals, nm);
                if (inter.is_bot) return false;
                vsm_set(vs, sw->sw_reg, inter);
            } else if (!sw->overflow && nm <= VS_MAX) {
                ValSet nv = {0};
                for (size_t i = 0; i < nm; i++) nv.vals[nv.n++] = mvals[i];
                vsm_set(vs, sw->sw_reg, nv);
            }
        } else if (is_def && nm == 0 && !sw->overflow) {
            const ValSet *cur = vsm_get(vs, sw->sw_reg);
            if (cur) {
                ValSet ex = vs_exclude_arr(cur, sw->case_vals, sw->ncases);
                if (ex.is_bot) return false;
                vsm_set(vs, sw->sw_reg, ex);
            }
        }
    }
    return true;
}

static void apply_phi_vs_for_pred(const AudLlvmBlock *blk, const char *pred_lbl,
                                  const ValSetMap *src_vs, ValSetMap *dst_vs) {
    for (size_t ii = 0; ii < blk->insts.len; ii++) {
        char pdst[128]; const char *prhs = NULL;
        if (!split_reg_def(blk->insts.items[ii], pdst, sizeof(pdst), &prhs)) continue;
        if (!aud_starts_with(prhs, "phi ")) break;
        if (!aud_starts_with(prhs, "phi i")) continue;
        uint32_t w = (uint32_t)strtoul(prhs + 5, NULL, 10);
        if (w == 0 || w > 64) continue;
        vsm_del(dst_vs, pdst);
        AudStrVec pps, pvs; aud_sv_init(&pps); aud_sv_init(&pvs);
        parse_phi_incoming(prhs, &pps, &pvs);
        for (size_t pk = 0; pk < pps.len; pk++) {
            if (strcmp(pps.items[pk], pred_lbl) != 0) continue;
            const char *v = pvs.items[pk];
            if (w == 1 && (strcmp(v, "true") == 0 || strcmp(v, "false") == 0)) {
                vsm_set(dst_vs, pdst, vs_single(strcmp(v, "true") == 0 ? 1 : 0));
            } else if (v[0] == '-' || isdigit((unsigned char)v[0])) {
                char *ep = NULL;
                long long iv = strtoll(v, &ep, 10);
                if (ep && *ep == '\0') vsm_set(dst_vs, pdst, vs_single((int64_t)iv));
            } else if (v[0] == '%') {
                const ValSet *sv = vsm_get(src_vs, v);
                if (sv) vsm_set(dst_vs, pdst, *sv);
            }
            break;
        }
        aud_sv_free(&pps); aud_sv_free(&pvs);
    }
}

static void assert_phi_edge_z3(AudZ3 *z, const FnTables *t, Z3_solver s, const AudLlvmFunc *fn, size_t pred_bi, size_t cur_bi, AudMap *vars) {
    const char *pred_lbl = fn->blocks[pred_bi].label;
    const AudLlvmBlock *cblk = &fn->blocks[cur_bi];
    for (size_t ii = 0; ii < cblk->insts.len; ii++) {
        const char *ln = cblk->insts.items[ii];
        char dst[128]; const char *rhs = NULL;
        if (!split_reg_def(ln, dst, sizeof(dst), &rhs) || !aud_starts_with(rhs, "phi i")) continue;
        uint32_t w = (uint32_t)strtoul(rhs + 5, NULL, 10);
        if (w == 0 || w > 64) continue;
        AudStrVec preds, vals; aud_sv_init(&preds); aud_sv_init(&vals);
        parse_phi_incoming(rhs, &preds, &vals);
        for (size_t k = 0; k < preds.len; k++) {
            if (strcmp(preds.items[k], pred_lbl) != 0) continue;
            const char *v = vals.items[k];
            if (w == 1) {
                AudStr bn; aud_sb_init(&bn); aud_sb_printf(&bn, "__b_%s", dst);
                Z3_ast b = aud_z3_bool_const(z, bn.data);
                aud_sb_free(&bn);
                if (strcmp(v, "true") == 0 || strcmp(v, "false") == 0) {
                    aud_z3_assert(z, s, (strcmp(v, "true") == 0) ? b : Z3_mk_not(z->ctx, b));
                } else if (v[0] == '%') {
                    Z3_ast vr = encode_bool_fact_z3(z, t, v, vars);
                    aud_z3_assert(z, s, Z3_mk_eq(z->ctx, b, vr));
                }
            } else if (w > 1) {
                Z3_ast dv = (Z3_ast)aud_map_get(vars, dst);
                if (!dv) { dv = aud_z3_bv_const(z, dst, w); aud_map_set(vars, dst, (void *)dv); }
                if (v[0] == '-' || isdigit((unsigned char)v[0])) {
                    aud_z3_assert(z, s, Z3_mk_eq(z->ctx, dv, aud_z3_bv_i64(z, strtoll(v, NULL, 10), w)));
                } else if (v[0] == '%') {
                    Z3_ast sv = (Z3_ast)aud_map_get(vars, v);
                    if (!sv) { sv = aud_z3_bv_const(z, v, w); aud_map_set(vars, v, (void *)sv); }
                    aud_z3_assert(z, s, Z3_mk_eq(z->ctx, dv, sv));
                }
            }
        }
        aud_sv_free(&preds); aud_sv_free(&vals);
    }
}

static bool check_path_z3_sat(const LeakPathCtx *ctx, size_t plen) {
    AudZ3 z; aud_z3_init(&z);
    Z3_solver s = aud_z3_solver(&z, "QF_BV", 250);
    AudMap vars; aud_map_init(&vars);
    for (size_t pi = 0; pi + 1 < plen; pi++) {
        size_t u = ctx->path[pi], v = ctx->path[pi + 1];
        const AudLlvmBlock *ub = &ctx->fn->blocks[u];
        const char *term = ub->insts.len ? ub->insts.items[ub->insts.len - 1] : "";
        char creg[128] = {0}, tlbl[128] = {0}, flbl[128] = {0};
        if (aud_starts_with(term, "br i1 ") &&
            sscanf(term, "br i1 %127[^,], label %%%127[^,], label %%%127s", creg, tlbl, flbl) == 3 &&
            strcmp(tlbl, flbl) != 0) {
            bool dir = (strcmp(ctx->fn->blocks[v].label, tlbl) == 0);
            AudStrVec bfacts; aud_sv_init(&bfacts);
            collect_edge_bool_facts(ctx->t, creg, dir, &bfacts, 0);
            for (size_t fi = 0; fi < bfacts.len; fi++) {
                const char *sep = strchr(bfacts.items[fi], '\x1f');
                if (!sep) continue;
                char *cr = aud_xstrndup(bfacts.items[fi], (size_t)(sep - bfacts.items[fi]));
                bool fdir = (sep[1] == '1');
                Z3_ast ast = encode_bool_fact_z3(&z, ctx->t, cr, &vars);
                aud_z3_assert(&z, s, fdir ? ast : Z3_mk_not(z.ctx, ast));
                free(cr);
            }
            aud_sv_free(&bfacts);
        }
        assert_phi_edge_z3(&z, ctx->t, s, ctx->fn, u, v, &vars);
    }
    aud_map_free(&vars, NULL);
    AudZ3Status st = aud_z3_check(&z, s);
    aud_z3_solver_free(&z, s);
    aud_z3_free(&z);
    return st != AUD_Z3_UNSAT;
}

static void dfs_leak_path(LeakPathCtx *ctx, size_t cur_bi, size_t depth) {
    if (ctx->found_sat || ctx->steps >= 512 || ctx->z3_calls >= 16 || depth >= 128) {
        if (ctx->steps >= 512 || ctx->z3_calls >= 16) ctx->found_sat = true;
        return;
    }
    ctx->steps++;
    ctx->path[depth] = cur_bi;
    if (cur_bi == ctx->ret_bi && depth > 0) {
        ctx->z3_calls++;
        if (check_path_z3_sat(ctx, depth + 1)) ctx->found_sat = true;
        return;
    }
    const AudLlvmBlock *blk = &ctx->fn->blocks[cur_bi];
    for (size_t si = 0; si < blk->succs.len && !ctx->found_sat; si++) {
        const char *slbl = blk->succs.items[si];
        uintptr_t sbi1 = (uintptr_t)aud_map_get(&ctx->fn->block_idx, slbl);
        if (sbi1 == 0) continue;
        size_t sbi = sbi1 - 1;
        if (ctx->on_stack[sbi]) continue;
        char *ek = aud_fmt("%s\x1f%s", blk->label, slbl);
        const AudStrVec *el = aud_map_get(ctx->edge_live, ek);
        free(ek);
        if (!el || !aud_sv_contains(el, ctx->rk)) continue;
        ctx->on_stack[sbi] = true;
        dfs_leak_path(ctx, sbi, depth + 1);
        ctx->on_stack[sbi] = false;
    }
}

static bool is_resource_leak_feasible(const AudLlvmFunc *fn, const FnTables *t, const AudMap *edge_live,
                                      const char *rk, size_t acq_bi, size_t ret_bi, size_t *z3_refuted_cnt) {
    if (acq_bi == ret_bi || fn->nblocks > 128) return true;
    /* Only pay DFS+Z3 check if the function actually has phi nodes or > 1 branch */
    bool has_phi = false;
    for (size_t bi = 0; bi < fn->nblocks && !has_phi; bi++) {
        for (size_t ii = 0; ii < fn->blocks[bi].insts.len; ii++) {
            if (strstr(fn->blocks[bi].insts.items[ii], "= phi ")) { has_phi = true; break; }
        }
    }
    if (!has_phi) return true;
    LeakPathCtx ctx = {
        .fn = fn, .t = t, .edge_live = edge_live, .rk = rk, .ret_bi = ret_bi,
        .path = aud_xmalloc(128 * sizeof(size_t)),
        .on_stack = aud_xcalloc(fn->nblocks, sizeof(bool)),
        .steps = 0, .z3_calls = 0, .found_sat = false
    };
    ctx.on_stack[acq_bi] = true;
    dfs_leak_path(&ctx, acq_bi, 0);
    free(ctx.path);
    free(ctx.on_stack);
    if (!ctx.found_sat) {
        if (z3_refuted_cnt) (*z3_refuted_cnt)++;
        return false;
    }
    return true;
}

static void kill_res_list_rf(AudStrVec *live, ResFactMap *rf, const char *res_list) {
    if (!res_list || !*res_list) return;
    const char *p = res_list;
    while (*p) {
        const char *bar = strchr(p, '|');
        size_t len = bar ? (size_t)(bar - p) : strlen(p);
        if (len > 0) {
            char *rk = aud_xstrndup(p, len);
            sv_remove(live, rk);
            if (rf) rfm_del(rf, rk);
            free(rk);
        }
        p = bar ? bar + 1 : p + len;
    }
}

static void run_res_block(const char *rel_file, const AudLlvmFunc *fn, size_t bi,
                          const FnTables *t, const AudMap *local_allocas, const AudMap *escaped,
                          const AudMap *escaped_mtx, const AudMap *load_src,
                          const AudMap *realloc_parents, const AudMap *acq_info_map,
                          const AudMap *edge_live,
                          AudStrVec *live, StrKVMap *reg_res,
                          ValSetMap *path_vs, ResFactMap *rf,
                          AudMap *seen_keys, AudPtrVec *findings, size_t *z3_refuted_cnt) {
    const AudLlvmBlock *blk = &fn->blocks[bi];
    for (size_t ii = 0; ii < blk->insts.len; ii++) {
        const char *ln = blk->insts.items[ii];
        if (strstr(ln, "@llvm.dbg.") || strstr(ln, "@llvm.lifetime.") || strstr(ln, "@llvm.assume")) continue;
        if (aud_starts_with(ln, "ret ")) {
            if (findings && !inst_is_sys(fn, bi, ii)) {
                for (size_t li = 0; li < live->len; li++) {
                    const char *rk = live->items[li];
                    if (aud_starts_with(rk, "D:")) continue;
                    if (aud_starts_with(rk, "X:") && is_lock_wrapper_fn(fn->demangled_name)) continue;
                    const ResAcqInfo *ai = aud_map_get(acq_info_map, rk);
                    size_t acq_bi = ai ? ai->bi : bi;
                    if (!is_resource_leak_feasible(fn, t, edge_live, rk, acq_bi, bi, z3_refuted_cnt)) continue;
                    const char *bug_id = "LLVM-MEM-LEAK";
                    char *msg = NULL;
                    const char *disp_reg = ai ? ai->sym : rk;
                    if (aud_starts_with(rk, "X:")) {
                        bug_id = "LLVM-MUTEX-LEAK";
                        msg = aud_fmt("Mutex `%s` locked via `@%s` is not unlocked on return path in block `%%%s`",
                                      disp_reg, ai ? ai->callee : "pthread_mutex_lock", blk->label);
                    } else if (aud_starts_with(rk, "T:")) {
                        bug_id = "LLVM-UNJOINED-THREAD";
                        msg = aud_fmt("Local thread `%s` created via `@%s` is neither joined nor detached on return path in block `%%%s`",
                                      disp_reg, ai ? ai->callee : "pthread_create", blk->label);
                    } else {
                        msg = aud_fmt("Allocated resource `%s` from `@%s` is not released before return in block `%%%s`",
                                      disp_reg, ai ? ai->callee : "alloc", blk->label);
                    }
                    char *skey = aud_fmt("%s\x1f%s", bug_id, rk);
                    if (aud_map_set(seen_keys, skey, (void *)1)) {
                        push_bug(findings, bug_id, "HIGH", rel_file, fn, bi, ii, blk->label, disp_reg, msg);
                    } else {
                        free(msg);
                    }
                    free(skey);
                }
            }
            return;
        }
        if (strcmp(ln, "unreachable") == 0 || aud_starts_with(ln, "resume ")) return;

        char dst[128]; const char *rhs = NULL;
        if (split_reg_def(ln, dst, sizeof(dst), &rhs)) {
            if (aud_starts_with(rhs, "phi ")) continue;
            if (path_vs && rf) rfm_update_on_inst(path_vs, rf, t, dst, rhs);
            if (aud_starts_with(rhs, "select i1 ")) {
                char c[128] = {0}, tv[128] = {0}, fv[128] = {0};
                if (sscanf(rhs, "select i1 %127[^,], ptr %127[^,], ptr %127[^, \t]", c, tv, fv) == 3) {
                    const char *tr = skv_get(reg_res, tv), *fr = skv_get(reg_res, fv);
                    if (tr) skv_merge(reg_res, dst, tr);
                    if (fr) skv_merge(reg_res, dst, fr);
                }
                continue;
            }
            char ty_s[64], ptr_buf[128];
            if (parse_load_inst(rhs, ty_s, sizeof(ty_s), ptr_buf, sizeof(ptr_buf))) {
                char sk[192];
                GepSlotDef *gs = aud_map_get(&t->gep_slot, ptr_buf);
                if (gs) snprintf(sk, sizeof(sk), "slot:%s+%lld", gs->base, (long long)gs->off);
                else snprintf(sk, sizeof(sk), "slot:%s", ptr_buf);
                const char *sv = skv_get(reg_res, sk);
                if (sv) skv_set(reg_res, dst, sv);
                continue;
            }
            if (aud_starts_with(rhs, "bitcast ") || aud_starts_with(rhs, "addrspacecast ")) {
                char src_r[128];
                if (parse_last_token_reg(rhs, src_r, sizeof(src_r))) {
                    const char *sv = skv_get(reg_res, src_r);
                    if (sv) skv_set(reg_res, dst, sv);
                }
                continue;
            }
            char callee[256], args_b[2048];
            if (parse_call_or_invoke(rhs, callee, sizeof(callee), args_b, sizeof(args_b))) {
                if (in_str_list(callee, EXIT_CALLEES)) return;
                AudStrVec args; aud_sv_init(&args);
                aud_split_top_commas(args_b, &args);
                if (is_mem_alloc_callee(callee)) {
                    if (strcmp(callee, "realloc") == 0 && args.len >= 1) {
                        char old_sym[128];
                        if (parse_last_token_sym(args.items[0], old_sym, sizeof(old_sym))) {
                            const char *old_r = skv_get(reg_res, old_sym);
                            char *rk = aud_fmt("M:%s", dst);
                            if (aud_map_has(realloc_parents, rk)) {
                                /* Null-checked realloc: keep mapping so NS_NONNULL branch consumes old_sym */
                                skv_set(reg_res, dst, rk);
                            } else if (old_r) {
                                kill_res_list_rf(live, rf, old_r);
                            }
                            free(rk);
                        }
                    }
                    if (!aud_map_has(escaped, dst)) {
                        char *rk = aud_fmt("M:%s", dst);
                        aud_sv_push_unique(live, rk);
                        skv_set(reg_res, dst, rk);
                        if (rf) rfm_get_or_add(rf, rk, path_vs);
                        free(rk);
                    }
                } else if (is_mem_release_callee(callee) && args.len >= 1) {
                    char p_sym[128];
                    if (parse_last_token_sym(args.items[0], p_sym, sizeof(p_sym))) {
                        kill_res_list_rf(live, rf, skv_get(reg_res, p_sym));
                    }
                } else if (strcmp(callee, "pthread_mutex_lock") == 0 && args.len >= 1) {
                    char m_sym[128], mkey[192];
                    if (parse_last_token_sym(args.items[0], m_sym, sizeof(m_sym))) {
                        mutex_key_for_arg(t, m_sym, mkey, sizeof(mkey));
                        if (!aud_map_has(escaped_mtx, mkey)) {
                            aud_sv_push_unique(live, mkey);
                            char *rc_v = aud_fmt("rc:%s", mkey);
                            skv_set(reg_res, dst, rc_v);
                            free(rc_v);
                            if (rf) rfm_get_or_add(rf, mkey, path_vs);
                        }
                    }
                } else if (strcmp(callee, "pthread_mutex_unlock") == 0 && args.len >= 1) {
                    char m_sym[128], mkey[192];
                    if (parse_last_token_sym(args.items[0], m_sym, sizeof(m_sym))) {
                        mutex_key_for_arg(t, m_sym, mkey, sizeof(mkey));
                        sv_remove(live, mkey);
                        if (rf) rfm_del(rf, mkey);
                    }
                } else if (strcmp(callee, "pthread_attr_setdetachstate") == 0 && args.len >= 2) {
                    char a_sym[128];
                    int64_t dval = 0;
                    if (parse_last_token_sym(args.items[0], a_sym, sizeof(a_sym)) &&
                        parse_last_token_int(args.items[1], &dval)) {
                        char *akey = aud_fmt("D:%s", a_sym);
                        if (dval == (int64_t)PTHREAD_CREATE_DETACHED) aud_sv_push_unique(live, akey);
                        else sv_remove(live, akey);
                        free(akey);
                    }
                } else if ((strcmp(callee, "pthread_attr_init") == 0 || strcmp(callee, "pthread_attr_destroy") == 0) && args.len >= 1) {
                    char a_sym[128];
                    if (parse_last_token_sym(args.items[0], a_sym, sizeof(a_sym))) {
                        char *akey = aud_fmt("D:%s", a_sym);
                        sv_remove(live, akey);
                        free(akey);
                    }
                } else if (strcmp(callee, "pthread_create") == 0 && args.len >= 1) {
                    bool is_detached = false;
                    if (args.len >= 2) {
                        char a_sym[128];
                        if (parse_last_token_sym(args.items[1], a_sym, sizeof(a_sym))) {
                            char *akey = aud_fmt("D:%s", a_sym);
                            for (size_t k = 0; k < live->len; k++) {
                                if (strcmp(live->items[k], akey) == 0) { is_detached = true; break; }
                            }
                            free(akey);
                        }
                    }
                    char t_sym[128];
                    if (!is_detached && parse_last_token_sym(args.items[0], t_sym, sizeof(t_sym)) &&
                        aud_map_has(local_allocas, t_sym) && !aud_map_has(escaped, t_sym)) {
                        char *tkey = aud_fmt("T:%s", t_sym);
                        aud_sv_push_unique(live, tkey);
                        char *rc_v = aud_fmt("rc:%s", tkey);
                        skv_set(reg_res, dst, rc_v);
                        free(rc_v);
                        if (rf) rfm_get_or_add(rf, tkey, path_vs);
                        free(tkey);
                    }
                } else if (strcmp(callee, "pthread_attr_setdetachstate") == 0 && args.len >= 2) {
                    char a_sym[128];
                    int64_t dval = 0;
                    if (parse_last_token_sym(args.items[0], a_sym, sizeof(a_sym)) &&
                        parse_last_token_int(args.items[1], &dval)) {
                        char *akey = aud_fmt("D:%s", a_sym);
                        if (dval == (int64_t)PTHREAD_CREATE_DETACHED) aud_sv_push_unique(live, akey);
                        else sv_remove(live, akey);
                        free(akey);
                    }
                } else if ((strcmp(callee, "pthread_attr_init") == 0 || strcmp(callee, "pthread_attr_destroy") == 0) && args.len >= 1) {
                    char a_sym[128];
                    if (parse_last_token_sym(args.items[0], a_sym, sizeof(a_sym))) {
                        char *akey = aud_fmt("D:%s", a_sym);
                        sv_remove(live, akey);
                        free(akey);
                    }
                } else if ((strcmp(callee, "pthread_join") == 0 || strcmp(callee, "pthread_detach") == 0) && args.len >= 1) {
                    char tv[128];
                    if (parse_last_token_sym(args.items[0], tv, sizeof(tv))) {
                        const char *ls = aud_map_get(load_src, tv);
                        const char *tid = ls ? ls : tv;
                        char *tkey = aud_fmt("T:%s", tid);
                        sv_remove(live, tkey);
                        if (rf) rfm_del(rf, tkey);
                        free(tkey);
                    }
                }
                aud_sv_free(&args);
            }
        } else {
            char val_p[128], ptr_buf[128];
            if (parse_store_any(ln, val_p, sizeof(val_p), ptr_buf, sizeof(ptr_buf))) {
                const char *root_dst = resolve_root_reg(t, ptr_buf);
                if (aud_map_has(local_allocas, root_dst) && !aud_map_has(escaped, root_dst) && aud_starts_with(val_p, "ptr ")) {
                    const char *vr = val_p + 4;
                    while (*vr == ' ') vr++;
                    char sk[192];
                    GepSlotDef *gs = aud_map_get(&t->gep_slot, ptr_buf);
                    if (gs) snprintf(sk, sizeof(sk), "slot:%s+%lld", gs->base, (long long)gs->off);
                    else snprintf(sk, sizeof(sk), "slot:%s", ptr_buf);
                    if (strcmp(vr, "null") == 0) skv_del(reg_res, sk);
                    else {
                        const char *rv = skv_get(reg_res, vr);
                        if (rv) skv_set(reg_res, sk, rv);
                    }
                }
                continue;
            }
            char callee[256], args_b[2048];
            if (parse_call_or_invoke(ln, callee, sizeof(callee), args_b, sizeof(args_b))) {
                if (in_str_list(callee, EXIT_CALLEES)) return;
                AudStrVec args; aud_sv_init(&args);
                aud_split_top_commas(args_b, &args);
                if (is_mem_release_callee(callee) && args.len >= 1) {
                    char p_sym[128];
                    if (parse_last_token_sym(args.items[0], p_sym, sizeof(p_sym))) {
                        kill_res_list_rf(live, rf, skv_get(reg_res, p_sym));
                    }
                } else if (strcmp(callee, "pthread_mutex_unlock") == 0 && args.len >= 1) {
                    char m_sym[128], mkey[192];
                    if (parse_last_token_sym(args.items[0], m_sym, sizeof(m_sym))) {
                        mutex_key_for_arg(t, m_sym, mkey, sizeof(mkey));
                        sv_remove(live, mkey);
                        if (rf) rfm_del(rf, mkey);
                    }
                } else if (strcmp(callee, "pthread_attr_setdetachstate") == 0 && args.len >= 2) {
                    char a_sym[128];
                    int64_t dval = 0;
                    if (parse_last_token_sym(args.items[0], a_sym, sizeof(a_sym)) &&
                        parse_last_token_int(args.items[1], &dval)) {
                        char *akey = aud_fmt("D:%s", a_sym);
                        if (dval == (int64_t)PTHREAD_CREATE_DETACHED) aud_sv_push_unique(live, akey);
                        else sv_remove(live, akey);
                        free(akey);
                    }
                } else if ((strcmp(callee, "pthread_attr_init") == 0 || strcmp(callee, "pthread_attr_destroy") == 0) && args.len >= 1) {
                    char a_sym[128];
                    if (parse_last_token_sym(args.items[0], a_sym, sizeof(a_sym))) {
                        char *akey = aud_fmt("D:%s", a_sym);
                        sv_remove(live, akey);
                        free(akey);
                    }
                } else if ((strcmp(callee, "pthread_join") == 0 || strcmp(callee, "pthread_detach") == 0) && args.len >= 1) {
                    char tv[128];
                    if (parse_last_token_sym(args.items[0], tv, sizeof(tv))) {
                        const char *ls = aud_map_get(load_src, tv);
                        const char *tid = ls ? ls : tv;
                        char *tkey = aud_fmt("T:%s", tid);
                        sv_remove(live, tkey);
                        if (rf) rfm_del(rf, tkey);
                        free(tkey);
                    }
                }
                aud_sv_free(&args);
            }
        }
    }
}

static void analyze_resource_lifecycle(const char *rel_file, const AudLlvmFunc *fn, const FnTables *t,
                                       AudPtrVec *findings, size_t *z3_refuted_cnt) {
    if (fn->nblocks == 0 || fn->func_is_system) return;

    /* Quick scan: skip functions without any resource-acquisition calls */
    bool has_acq = false;
    for (size_t bi = 0; bi < fn->nblocks && !has_acq; bi++) {
        for (size_t ii = 0; ii < fn->blocks[bi].insts.len; ii++) {
            const char *ln = fn->blocks[bi].insts.items[ii];
            char callee[256], args_b[2048];
            if (parse_call_or_invoke(ln, callee, sizeof(callee), args_b, sizeof(args_b))) {
                if (is_mem_alloc_callee(callee) ||
                    strcmp(callee, "pthread_mutex_lock") == 0 ||
                    strcmp(callee, "pthread_create") == 0) {
                    has_acq = true; break;
                }
            }
        }
    }
    if (!has_acq) return;

    /* Pre-pass 1: collect local allocas, SSA/slot def-use edges, acquisitions, and direct escapes */
    AudMap local_allocas, escaped, escaped_mtx, load_src, cast_srcs, acq_info_map, realloc_parents;
    aud_map_init(&local_allocas); aud_map_init(&escaped); aud_map_init(&escaped_mtx);
    aud_map_init(&load_src); aud_map_init(&cast_srcs);
    aud_map_init(&acq_info_map); aud_map_init(&realloc_parents);

    AudMap rev_deps; /* dst -> AudPtrVec* of src regs that escape if dst escapes */
    AudStrVec rev_keys;
    aud_map_init(&rev_deps); aud_sv_init(&rev_keys);

    AudMap alloca_stored; /* local alloca -> AudPtrVec* of stored regs */
    AudStrVec as_keys;
    aud_map_init(&alloca_stored); aud_sv_init(&as_keys);

    AudMap dyn_alloca_stored; /* local alloca -> AudPtrVec* of regs stored at dynamic GEP */
    AudStrVec das_keys;
    aud_map_init(&dyn_alloca_stored); aud_sv_init(&das_keys);

    AudStrVec mem_allocs; aud_sv_init(&mem_allocs);

    for (size_t bi = 0; bi < fn->nblocks; bi++) {
        const AudLlvmBlock *blk = &fn->blocks[bi];
        for (size_t ii = 0; ii < blk->insts.len; ii++) {
            const char *ln = blk->insts.items[ii];
            if (strstr(ln, "@llvm.dbg.") || strstr(ln, "@llvm.lifetime.") || strstr(ln, "@llvm.assume")) continue;

            if (aud_starts_with(ln, "ret ") && strcmp(ln, "ret void") != 0) {
                AudStrVec regs; aud_sv_init(&regs);
                collect_regs_in_str(ln + 4, &regs);
                for (size_t k = 0; k < regs.len; k++) aud_map_set(&escaped, regs.items[k], (void *)1);
                aud_sv_free(&regs);
                continue;
            }

            char dst[128]; const char *rhs = NULL;
            if (split_reg_def(ln, dst, sizeof(dst), &rhs)) {
                if (aud_starts_with(rhs, "alloca ")) {
                    aud_map_set(&local_allocas, dst, (void *)1);
                    continue;
                }
                if (aud_starts_with(rhs, "phi ")) {
                    AudStrVec preds, vals; aud_sv_init(&preds); aud_sv_init(&vals);
                    parse_phi_incoming(rhs, &preds, &vals);
                    for (size_t k = 0; k < vals.len; k++) {
                        AudStrVec rs; aud_sv_init(&rs);
                        collect_regs_in_str(vals.items[k], &rs);
                        for (size_t r = 0; r < rs.len; r++) add_bucket_edge(&rev_deps, &rev_keys, dst, rs.items[r]);
                        aud_sv_free(&rs);
                    }
                    aud_sv_free(&preds); aud_sv_free(&vals);
                    continue;
                }
                if (aud_starts_with(rhs, "select i1 ") || aud_starts_with(rhs, "insertvalue ") || aud_starts_with(rhs, "insertelement ")) {
                    AudStrVec rs; aud_sv_init(&rs);
                    collect_regs_in_str(rhs, &rs);
                    for (size_t r = 0; r < rs.len; r++) add_bucket_edge(&rev_deps, &rev_keys, dst, rs.items[r]);
                    aud_sv_free(&rs);
                    continue;
                }
                if (aud_starts_with(rhs, "bitcast ") || aud_starts_with(rhs, "addrspacecast ") || aud_starts_with(rhs, "inttoptr ")) {
                    char sr[128];
                    if (parse_last_token_reg(rhs, sr, sizeof(sr))) add_bucket_edge(&rev_deps, &rev_keys, dst, sr);
                    continue;
                }
                if (aud_starts_with(rhs, "ptrtoint ")) {
                    char sr[128];
                    if (parse_last_token_reg(rhs, sr, sizeof(sr))) aud_map_set(&escaped, sr, (void *)1);
                    continue;
                }
                char ty_s[64], ptr_buf[128];
                if (parse_load_inst(rhs, ty_s, sizeof(ty_s), ptr_buf, sizeof(ptr_buf))) {
                    const char *root_p = resolve_root_reg(t, ptr_buf);
                    if (!aud_map_has(&load_src, dst)) aud_map_set(&load_src, dst, aud_xstrdup(root_p));
                    add_bucket_edge(&rev_deps, &rev_keys, dst, root_p);
                    continue;
                }
                char callee[256], args_b[2048];
                if (parse_call_or_invoke(rhs, callee, sizeof(callee), args_b, sizeof(args_b))) {
                    if (is_mem_alloc_callee(callee)) {
                        aud_sv_push_unique(&mem_allocs, dst);
                        char *rk = aud_fmt("M:%s", dst);
                        if (!aud_map_has(&acq_info_map, rk)) {
                            ResAcqInfo *ai = aud_xmalloc(sizeof(ResAcqInfo));
                            *ai = (ResAcqInfo){ bi, ii, aud_xstrdup(callee), aud_xstrdup(dst) };
                            aud_map_set(&acq_info_map, rk, ai);
                        }
                        free(rk);
                        if (strcmp(callee, "realloc") == 0) {
                            /* Record if realloc result is null-checked anywhere in fn */
                            AudStrVec rargs; aud_sv_init(&rargs); aud_split_top_commas(args_b, &rargs);
                            char old_sym[128] = {0};
                            if (rargs.len >= 1) parse_last_token_sym(rargs.items[0], old_sym, sizeof(old_sym));
                            aud_sv_free(&rargs);
                            if (old_sym[0]) {
                                for (size_t s = 0; s < t->icmp_ptr.cap; s++) {
                                    if (t->icmp_ptr.slots[s].state == 1) {
                                        const char *ip = t->icmp_ptr.slots[s].val;
                                        const char *sep = strchr(ip, '\x1f');
                                        if (sep && strcmp(sep + 1, dst) == 0) {
                                            char *rk2 = aud_fmt("M:%s", dst);
                                            if (!aud_map_has(&realloc_parents, rk2))
                                                aud_map_set(&realloc_parents, rk2, aud_xstrdup(old_sym));
                                            free(rk2);
                                            break;
                                        }
                                    }
                                }
                            }
                        }
                    } else if (strcmp(callee, "pthread_mutex_lock") == 0) {
                        AudStrVec args; aud_sv_init(&args); aud_split_top_commas(args_b, &args);
                        if (args.len >= 1) {
                            char m_sym[128], mkey[192];
                            if (parse_last_token_sym(args.items[0], m_sym, sizeof(m_sym))) {
                                mutex_key_for_arg(t, m_sym, mkey, sizeof(mkey));
                                if (!aud_map_has(&acq_info_map, mkey)) {
                                    ResAcqInfo *ai = aud_xmalloc(sizeof(ResAcqInfo));
                                    *ai = (ResAcqInfo){ bi, ii, aud_xstrdup(callee), aud_xstrdup(m_sym) };
                                    aud_map_set(&acq_info_map, mkey, ai);
                                }
                            }
                        }
                        aud_sv_free(&args);
                    } else if (strcmp(callee, "pthread_create") == 0) {
                        AudStrVec args; aud_sv_init(&args); aud_split_top_commas(args_b, &args);
                        if (args.len >= 1) {
                            char t_sym[128];
                            if (parse_last_token_sym(args.items[0], t_sym, sizeof(t_sym))) {
                                char *tkey = aud_fmt("T:%s", t_sym);
                                if (!aud_map_has(&acq_info_map, tkey)) {
                                    ResAcqInfo *ai = aud_xmalloc(sizeof(ResAcqInfo));
                                    *ai = (ResAcqInfo){ bi, ii, aud_xstrdup(callee), aud_xstrdup(t_sym) };
                                    aud_map_set(&acq_info_map, tkey, ai);
                                }
                                free(tkey);
                            }
                        }
                        if (args.len >= 4) {
                            AudStrVec rs; aud_sv_init(&rs);
                            collect_regs_in_str(args.items[3], &rs);
                            for (size_t r = 0; r < rs.len; r++) aud_map_set(&escaped, rs.items[r], (void *)1);
                            aud_sv_free(&rs);
                        }
                        aud_sv_free(&args);
                    } else if (!is_mem_release_callee(callee) && !is_non_escaping_libc(callee)) {
                        AudStrVec rs; aud_sv_init(&rs);
                        collect_regs_in_str(args_b, &rs);
                        for (size_t r = 0; r < rs.len; r++) {
                            aud_map_set(&escaped, rs.items[r], (void *)1);
                            char mkey[192];
                            mutex_key_for_arg(t, rs.items[r], mkey, sizeof(mkey));
                            aud_map_set(&escaped_mtx, mkey, (void *)1);
                        }
                        aud_sv_free(&rs);
                    }
                    continue;
                }
                /* Indirect call in RHS */
                if (strstr(rhs, "call ") || strstr(rhs, "invoke ")) {
                    AudStrVec rs; aud_sv_init(&rs);
                    collect_regs_in_str(rhs, &rs);
                    for (size_t r = 0; r < rs.len; r++) aud_map_set(&escaped, rs.items[r], (void *)1);
                    aud_sv_free(&rs);
                }
            } else {
                char val_p[128], ptr_buf[128];
                if (parse_store_any(ln, val_p, sizeof(val_p), ptr_buf, sizeof(ptr_buf))) {
                    AudStrVec vregs; aud_sv_init(&vregs);
                    collect_regs_in_str(val_p, &vregs);
                    const char *root_dst = resolve_root_reg(t, ptr_buf);
                    if (aud_map_has(&local_allocas, root_dst)) {
                        for (size_t r = 0; r < vregs.len; r++) {
                            add_bucket_edge(&alloca_stored, &as_keys, root_dst, vregs.items[r]);
                            if (aud_starts_with(val_p, "ptr ") && strcmp(ptr_buf, root_dst) != 0 &&
                                !aud_map_has(&t->gep_slot, ptr_buf)) {
                                add_bucket_edge(&dyn_alloca_stored, &das_keys, root_dst, vregs.items[r]);
                            }
                        }
                    } else {
                        for (size_t r = 0; r < vregs.len; r++) aud_map_set(&escaped, vregs.items[r], (void *)1);
                    }
                    aud_sv_free(&vregs);
                    continue;
                }
                char callee[256], args_b[2048];
                if (parse_call_or_invoke(ln, callee, sizeof(callee), args_b, sizeof(args_b))) {
                    if (aud_starts_with(callee, "llvm.memcpy.") || aud_starts_with(callee, "llvm.memmove.")) {
                        AudStrVec args; aud_sv_init(&args); aud_split_top_commas(args_b, &args);
                        if (args.len >= 2) {
                            char dsym[128], ssym[128];
                            bool hd = parse_last_token_sym(args.items[0], dsym, sizeof(dsym));
                            bool hs = parse_last_token_sym(args.items[1], ssym, sizeof(ssym));
                            const char *rd = hd ? resolve_root_reg(t, dsym) : "";
                            const char *rs2 = hs ? resolve_root_reg(t, ssym) : "";
                            if (hs && aud_map_has(&local_allocas, rs2) && (!hd || !aud_map_has(&local_allocas, rd))) {
                                aud_map_set(&escaped, rs2, (void *)1);
                            }
                        }
                        aud_sv_free(&args);
                    } else if (!is_mem_release_callee(callee) && !is_non_escaping_libc(callee)) {
                        AudStrVec rs; aud_sv_init(&rs);
                        collect_regs_in_str(args_b, &rs);
                        for (size_t r = 0; r < rs.len; r++) {
                            aud_map_set(&escaped, rs.items[r], (void *)1);
                            char mkey[192];
                            mutex_key_for_arg(t, rs.items[r], mkey, sizeof(mkey));
                            aud_map_set(&escaped_mtx, mkey, (void *)1);
                        }
                        aud_sv_free(&rs);
                    }
                } else if (strstr(ln, "call ") || strstr(ln, "invoke ")) {
                    AudStrVec rs; aud_sv_init(&rs);
                    collect_regs_in_str(ln, &rs);
                    for (size_t r = 0; r < rs.len; r++) aud_map_set(&escaped, rs.items[r], (void *)1);
                    aud_sv_free(&rs);
                }
            }
        }
    }

    /* Dynamic-index local array container releases (e.g., terms[n_terms] = malloc(...); free(terms[t]);) */
    if (das_keys.len > 0) {
        AudMap local_array_released; aud_map_init(&local_array_released);
        for (size_t bi = 0; bi < fn->nblocks; bi++) {
            const AudLlvmBlock *blk = &fn->blocks[bi];
            for (size_t ii = 0; ii < blk->insts.len; ii++) {
                char callee[256], args_b[2048];
                if (parse_call_or_invoke(blk->insts.items[ii], callee, sizeof(callee), args_b, sizeof(args_b)) &&
                    is_mem_release_callee(callee)) {
                    AudStrVec args; aud_sv_init(&args); aud_split_top_commas(args_b, &args);
                    if (args.len >= 1) {
                        char p_sym[128];
                        if (parse_last_token_sym(args.items[0], p_sym, sizeof(p_sym))) {
                            const char *ls = aud_map_get(&load_src, p_sym);
                            if (ls && aud_map_has(&local_allocas, ls)) aud_map_set(&local_array_released, ls, (void *)1);
                        }
                    }
                    aud_sv_free(&args);
                }
            }
        }
        for (size_t ki = 0; ki < das_keys.len; ki++) {
            const char *lk = das_keys.items[ki];
            if (!aud_map_has(&local_array_released, lk)) continue;
            AudPtrVec *dv = aud_map_get(&dyn_alloca_stored, lk);
            if (dv) {
                for (size_t r = 0; r < dv->len; r++) aud_map_set(&escaped, (const char *)dv->items[r], (void *)1);
            }
        }
        aud_map_free(&local_array_released, NULL);
    }
    aud_map_free_pv(&dyn_alloca_stored, free); aud_sv_free(&das_keys);

    /* Pre-pass 2: propagate escaped backward along SSA/alloca/GEP edges to fixed point */
    bool esc_changed = true;
    while (esc_changed) {
        esc_changed = false;
        for (size_t s = 0; s < escaped.cap; s++) {
            if (escaped.slots[s].state != 1) continue;
            const char *er = escaped.slots[s].key;
            const char *root_er = resolve_root_reg(t, er);
            if (strcmp(root_er, er) != 0 && aud_map_set(&escaped, root_er, (void *)1)) esc_changed = true;
            AudPtrVec *deps = aud_map_get(&rev_deps, er);
            if (deps) {
                for (size_t i = 0; i < deps->len; i++) {
                    if (aud_map_set(&escaped, (const char *)deps->items[i], (void *)1)) esc_changed = true;
                }
            }
            AudPtrVec *ast = aud_map_get(&alloca_stored, er);
            if (ast) {
                for (size_t i = 0; i < ast->len; i++) {
                    if (aud_map_set(&escaped, (const char *)ast->items[i], (void *)1)) esc_changed = true;
                }
            }
        }
    }
    aud_map_free_pv(&rev_deps, free); aud_sv_free(&rev_keys);
    aud_map_free_pv(&alloca_stored, free); aud_sv_free(&as_keys);
    aud_sv_free(&mem_allocs);

    /* Step 3: RPO Dataflow */
    size_t *order = aud_xmalloc(fn->nblocks * sizeof(size_t));
    size_t norder = 0;
    aud_rpo_order(fn, order, &norder);
    if (norder == 0) {
        free(order);
        aud_map_free(&local_allocas, NULL); aud_map_free(&escaped, NULL);
        aud_map_free(&escaped_mtx, NULL); aud_map_free(&load_src, free);
        aud_map_free(&cast_srcs, free); aud_map_free(&realloc_parents, free);
        for (size_t i = 0; i < acq_info_map.cap; i++) {
            if (acq_info_map.slots[i].state == 1) {
                ResAcqInfo *ai = acq_info_map.slots[i].val;
                free(ai->callee); free(ai->sym); free(ai);
            }
        }
        aud_map_free(&acq_info_map, NULL);
        return;
    }

    AudStrVec *in_live = aud_xcalloc(fn->nblocks, sizeof(AudStrVec));
    StrKVMap *in_reg = aud_xcalloc(fn->nblocks, sizeof(StrKVMap));
    ValSetMap *in_pvs = aud_xcalloc(fn->nblocks, sizeof(ValSetMap));
    ResFactMap *in_rf = aud_xcalloc(fn->nblocks, sizeof(ResFactMap));
    for (size_t i = 0; i < fn->nblocks; i++) aud_sv_init(&in_live[i]);

    AudMap edge_live, edge_reg, edge_pvs, edge_rf;
    aud_map_init(&edge_live); aud_map_init(&edge_reg);
    aud_map_init(&edge_pvs); aud_map_init(&edge_rf);

    size_t max_passes = norder > 800 ? 4 : 8;
    for (size_t pass = 0; pass < max_passes; pass++) {
        bool changed = false;
        for (size_t oi = 0; oi < norder; oi++) {
            size_t bi = order[oi];
            const AudLlvmBlock *blk = &fn->blocks[bi];

            AudStrVec live; aud_sv_init(&live);
            StrKVMap reg_res = {0};
            ValSetMap pvs = {0};
            ResFactMap rf = {0};

            if (oi > 0) {
                size_t arrived = 0;
                for (size_t pi = 0; pi < blk->preds.len; pi++) {
                    char *ek = aud_fmt("%s\x1f%s", blk->preds.items[pi], blk->label);
                    AudStrVec *el = aud_map_get(&edge_live, ek);
                    StrKVMap *er = aud_map_get(&edge_reg, ek);
                    ValSetMap *epv = aud_map_get(&edge_pvs, ek);
                    ResFactMap *erf = aud_map_get(&edge_rf, ek);
                    if (el && er && epv && erf) {
                        arrived++;
                        sv_union_into(&live, el);
                        for (size_t k = 0; k < er->len; k++) skv_merge(&reg_res, er->items[k].k, er->items[k].v);

                        ValSetMap tmp_pv = vsm_clone(epv);
                        apply_phi_vs_for_pred(blk, blk->preds.items[pi], epv, &tmp_pv);
                        if (arrived == 1) { pvs = tmp_pv; }
                        else { vsm_join_into(&pvs, &tmp_pv); vsm_free(&tmp_pv); }

                        for (size_t li = 0; li < el->len; li++) {
                            const char *rk = el->items[li];
                            const ValSetMap *src_vs = rfm_get(erf, rk);
                            if (!src_vs) src_vs = epv;
                            ValSetMap tmp_rv = vsm_clone(src_vs);
                            apply_phi_vs_for_pred(blk, blk->preds.items[pi], src_vs, &tmp_rv);
                            ValSetMap *dst_vs = rfm_get(&rf, rk);
                            if (!dst_vs) {
                                rfm_get_or_add(&rf, rk, &tmp_rv);
                            } else {
                                vsm_join_into(dst_vs, &tmp_rv);
                            }
                            vsm_free(&tmp_rv);
                        }

                        /* Bind phi ptr incoming values from this predecessor edge */
                        for (size_t ii = 0; ii < blk->insts.len; ii++) {
                            char pdst[128]; const char *prhs = NULL;
                            if (!split_reg_def(blk->insts.items[ii], pdst, sizeof(pdst), &prhs)) continue;
                            if (!aud_starts_with(prhs, "phi ")) break;
                            if (!aud_starts_with(prhs, "phi ptr ")) continue;
                            AudStrVec pps, pvs_phi; aud_sv_init(&pps); aud_sv_init(&pvs_phi);
                            parse_phi_incoming(prhs, &pps, &pvs_phi);
                            for (size_t pk = 0; pk < pps.len; pk++) {
                                if (strcmp(pps.items[pk], blk->preds.items[pi]) == 0) {
                                    const char *rv = skv_get(er, pvs_phi.items[pk]);
                                    if (rv) skv_merge(&reg_res, pdst, rv);
                                }
                            }
                            aud_sv_free(&pps); aud_sv_free(&pvs_phi);
                        }
                    }
                    free(ek);
                }
                if (arrived == 0) {
                    aud_sv_free(&live); skv_free(&reg_res);
                    vsm_free(&pvs); rfm_free(&rf);
                    continue;
                }
                if (!sv_eq_set(&in_live[bi], &live) || !skv_eq(&in_reg[bi], &reg_res) ||
                    !vsm_eq(&in_pvs[bi], &pvs) || !rfm_eq(&in_rf[bi], &rf)) {
                    sv_copy(&in_live[bi], &live, true);
                    skv_free(&in_reg[bi]); in_reg[bi] = skv_clone(&reg_res);
                    vsm_free(&in_pvs[bi]); in_pvs[bi] = vsm_clone(&pvs);
                    rfm_free(&in_rf[bi]); in_rf[bi] = rfm_clone(&rf);
                    changed = true;
                }
            } else {
                sv_copy(&live, &in_live[bi], false);
                reg_res = skv_clone(&in_reg[bi]);
                pvs = vsm_clone(&in_pvs[bi]);
                rf = rfm_clone(&in_rf[bi]);
            }

            run_res_block(rel_file, fn, bi, t, &local_allocas, &escaped, &escaped_mtx,
                          &load_src, &realloc_parents, &acq_info_map, &edge_live,
                          &live, &reg_res, &pvs, &rf, NULL, NULL, NULL);

            const char *term = blk->insts.len ? blk->insts.items[blk->insts.len - 1] : "";
            bool block_term = aud_starts_with(term, "ret ") || strcmp(term, "unreachable") == 0 || aud_starts_with(term, "resume ");
            if (!block_term) {
                char creg[128] = {0}, tlbl[128] = {0}, flbl[128] = {0};
                bool is_br_cond = aud_starts_with(term, "br i1 ") &&
                    sscanf(term, "br i1 %127[^,], label %%%127[^,], label %%%127s", creg, tlbl, flbl) == 3;
                SwitchInfo sw;
                bool has_sw = !is_br_cond && parse_switch_term(term, &sw);
                for (size_t si = 0; si < blk->succs.len; si++) {
                    const char *slbl = blk->succs.items[si];
                    ValSetMap epv = vsm_clone(&pvs);
                    if (!apply_vsm_edge_constraints(&epv, t, slbl, is_br_cond, creg, tlbl, flbl, &sw, has_sw)) {
                        vsm_free(&epv);
                        continue;
                    }

                    AudStrVec el; aud_sv_init(&el); sv_copy(&el, &live, false);
                    StrKVMap er = skv_clone(&reg_res);
                    ResFactMap erf = rfm_clone(&rf);

                    if (is_br_cond) {
                        bool dir = (strcmp(slbl, tlbl) == 0);
                        RegStateMap refs = {0};
                        collect_edge_ptr_refinements(t, creg, dir, &refs, 0);
                        for (size_t ri = 0; ri < refs.len; ri++) {
                            const char *pr = refs.items[ri].k;
                            NullState ns = refs.items[ri].st;
                            const char *mapped = skv_get(&er, pr);
                            if (!mapped) continue;
                            if (ns == NS_NULL_BRANCH) {
                                kill_res_list_rf(&el, &erf, mapped);
                            } else if (ns == NS_NONNULL) {
                                const char *old_sym = aud_map_get(&realloc_parents, mapped);
                                if (old_sym) kill_res_list_rf(&el, &erf, skv_get(&er, old_sym));
                            }
                        }
                        rsm_free(&refs);

                        AudStrVec bfacts; aud_sv_init(&bfacts);
                        collect_edge_bool_facts(t, creg, dir, &bfacts, 0);
                        for (size_t fi = 0; fi < bfacts.len; fi++) {
                            const char *sep = strchr(bfacts.items[fi], '\x1f');
                            if (!sep) continue;
                            char *cr = aud_xstrndup(bfacts.items[fi], (size_t)(sep - bfacts.items[fi]));
                            const IntCmpDef *ic = aud_map_get(&t->int_cmps, cr);
                            if (ic) {
                                const char *eff_op = (sep[1] == '1') ? ic->op : negate_pred(ic->op);
                                const char *rc_reg = NULL;
                                if ((!strcmp(eff_op, "ne") || !strcmp(eff_op, "slt") || !strcmp(eff_op, "sgt") || !strcmp(eff_op, "ugt")) &&
                                    !strcmp(ic->rhs, "0") && ic->lhs[0] == '%') {
                                    rc_reg = ic->lhs;
                                } else if ((!strcmp(eff_op, "ne") || !strcmp(eff_op, "ult") || !strcmp(eff_op, "slt") || !strcmp(eff_op, "sgt")) &&
                                           !strcmp(ic->lhs, "0") && ic->rhs[0] == '%') {
                                    rc_reg = ic->rhs;
                                }
                                if (rc_reg) {
                                    const char *rv = skv_get(&er, rc_reg);
                                    if (rv && aud_starts_with(rv, "rc:")) {
                                        sv_remove(&el, rv + 3);
                                        rfm_del(&erf, rv + 3);
                                    }
                                }
                            }
                            free(cr);
                        }
                        aud_sv_free(&bfacts);
                    }

                    /* Prune infeasible per-resource paths along this edge */
                    for (size_t li = 0; li < el.len; ) {
                        const char *rk = el.items[li];
                        ValSetMap *rvs = rfm_get(&erf, rk);
                        if (!rvs) rvs = rfm_get_or_add(&erf, rk, &epv);
                        if (!apply_vsm_edge_constraints(rvs, t, slbl, is_br_cond, creg, tlbl, flbl, &sw, has_sw)) {
                            rfm_del(&erf, rk);
                            sv_remove(&el, rk);
                        } else {
                            li++;
                        }
                    }

                    char *ek = aud_fmt("%s\x1f%s", blk->label, slbl);
                    AudStrVec *prev_l = aud_map_get(&edge_live, ek);
                    StrKVMap *prev_r = aud_map_get(&edge_reg, ek);
                    ValSetMap *prev_p = aud_map_get(&edge_pvs, ek);
                    ResFactMap *prev_rf = aud_map_get(&edge_rf, ek);
                    if (!prev_l || !sv_eq_set(prev_l, &el) || !prev_r || !skv_eq(prev_r, &er) ||
                        !prev_p || !vsm_eq(prev_p, &epv) || !prev_rf || !rfm_eq(prev_rf, &erf)) {
                        changed = true;
                    }
                    edge_store_sv(&edge_live, ek, el);
                    if (prev_r) { skv_free(prev_r); *prev_r = er; }
                    else { StrKVMap *np = aud_xmalloc(sizeof(StrKVMap)); *np = er; aud_map_set(&edge_reg, ek, np); }
                    if (prev_p) { vsm_free(prev_p); *prev_p = epv; }
                    else { ValSetMap *np = aud_xmalloc(sizeof(ValSetMap)); *np = epv; aud_map_set(&edge_pvs, ek, np); }
                    if (prev_rf) { rfm_free(prev_rf); *prev_rf = erf; }
                    else { ResFactMap *np = aud_xmalloc(sizeof(ResFactMap)); *np = erf; aud_map_set(&edge_rf, ek, np); }
                    free(ek);
                }
            }
            aud_sv_free(&live); skv_free(&reg_res);
            vsm_free(&pvs); rfm_free(&rf);
        }
        if (!changed) break;
    }

    /* Emit pass */
    AudMap seen_keys; aud_map_init(&seen_keys);
    for (size_t oi = 0; oi < norder; oi++) {
        size_t bi = order[oi];
        if (oi > 0) {
            bool has_pred = false;
            for (size_t pi = 0; pi < fn->blocks[bi].preds.len; pi++) {
                char *ek = aud_fmt("%s\x1f%s", fn->blocks[bi].preds.items[pi], fn->blocks[bi].label);
                if (aud_map_has(&edge_live, ek)) has_pred = true;
                free(ek);
            }
            if (!has_pred) continue;
        }
        AudStrVec live; aud_sv_init(&live); sv_copy(&live, &in_live[bi], false);
        StrKVMap reg_res = skv_clone(&in_reg[bi]);
        run_res_block(rel_file, fn, bi, t, &local_allocas, &escaped, &escaped_mtx,
                      &load_src, &realloc_parents, &acq_info_map, &edge_live,
                      &live, &reg_res, NULL, NULL, &seen_keys, findings, z3_refuted_cnt);
        aud_sv_free(&live); skv_free(&reg_res);
    }

    aud_map_free(&seen_keys, NULL);
    for (size_t i = 0; i < fn->nblocks; i++) {
        aud_sv_free(&in_live[i]); skv_free(&in_reg[i]);
        vsm_free(&in_pvs[i]); rfm_free(&in_rf[i]);
    }
    free(in_live); free(in_reg); free(in_pvs); free(in_rf);
    for (size_t i = 0; i < edge_live.cap; i++) if (edge_live.slots[i].state == 1) { aud_sv_free(edge_live.slots[i].val); free(edge_live.slots[i].val); }
    aud_map_free(&edge_live, NULL);
    for (size_t i = 0; i < edge_reg.cap; i++) if (edge_reg.slots[i].state == 1) { skv_free(edge_reg.slots[i].val); free(edge_reg.slots[i].val); }
    aud_map_free(&edge_reg, NULL);
    for (size_t i = 0; i < edge_pvs.cap; i++) if (edge_pvs.slots[i].state == 1) { vsm_free(edge_pvs.slots[i].val); free(edge_pvs.slots[i].val); }
    aud_map_free(&edge_pvs, NULL);
    for (size_t i = 0; i < edge_rf.cap; i++) if (edge_rf.slots[i].state == 1) { rfm_free(edge_rf.slots[i].val); free(edge_rf.slots[i].val); }
    aud_map_free(&edge_rf, NULL);
    free(order);
    aud_map_free(&local_allocas, NULL); aud_map_free(&escaped, NULL);
    aud_map_free(&escaped_mtx, NULL); aud_map_free(&load_src, free);
    aud_map_free(&cast_srcs, free); aud_map_free(&realloc_parents, free);
    for (size_t i = 0; i < acq_info_map.cap; i++) {
        if (acq_info_map.slots[i].state == 1) {
            ResAcqInfo *ai = acq_info_map.slots[i].val;
            free(ai->callee); free(ai->sym); free(ai);
        }
    }
    aud_map_free(&acq_info_map, NULL);
}

/* ---- Threat Model & Waivers ---- */
static bool matches_any_pat(const AudStrVec *pats, const char *rel_file, const char *func_name) {
    char *fq = aud_fmt("%s::%s", rel_file, func_name);
    bool hit = false;
    for (size_t i = 0; i < pats->len && !hit; i++) {
        const char *p = pats->items[i];
        if (*p) hit = aud_fnmatch(p, strstr(p, "::") ? fq : func_name);
    }
    free(fq);
    return hit;
}

static bool is_valid_hex12(const char *s) {
    size_t n = strlen(s);
    if (n < 12) return false;
    for (size_t i = 0; i < n; i++) if (!isxdigit((unsigned char)s[i])) return false;
    return true;
}

static int exp_rank(const char *e) {
    if (strcmp(e, "BOUNDARY") == 0) return 0;
    if (strcmp(e, "EXPOSED") == 0) return 1;
    return 2;
}
static int sev_rank(const char *s) {
    if (strcmp(s, "CRITICAL") == 0) return 0;
    if (strcmp(s, "HIGH") == 0) return 1;
    if (strcmp(s, "MEDIUM") == 0) return 2;
    return 3;
}
static int cmp_finding(const void *a, const void *b) {
    const FindingRec *fa = *(const FindingRec *const *)a;
    const FindingRec *fb = *(const FindingRec *const *)b;
    int er = exp_rank(fa->exposure) - exp_rank(fb->exposure);
    if (er != 0) return er;
    int sr = sev_rank(fa->severity) - sev_rank(fb->severity);
    if (sr != 0) return sr;
    int fc = strcmp(fa->file, fb->file);
    if (fc != 0) return fc;
    if (fa->line != fb->line) return fa->line < fb->line ? -1 : 1;
    return strcmp(fa->bug_id, fb->bug_id);
}

static AudJson *finding_to_json(const FindingRec *f) {
    AudJson *ep = aud_jarr_from_sv(&f->entry_path);
    AudJson *j = aud_jpack("sssisssssbs",
                           "bug_id", f->bug_id, "severity", f->severity, "file", f->file,
                           "line", (int64_t)f->line, "func", f->func, "block", f->block,
                           "reg", f->reg, "message", f->message, "func_sha256", f->func_sha256,
                           "z3_refuted", (int)f->z3_refuted, "exposure", f->exposure);
    if (f->line == 0) aud_jobj_del(j, "line");
    aud_jobj_set(j, "entry_path", ep);
    if (f->has_waiver)
        aud_jobj_set(j, "waiver", aud_jpack("sss", "reviewer", f->waiver_reviewer,
                                            "reason", f->waiver_reason, "func_sha256", f->waiver_sha));
    return j;
}

/* ---- Parallel File Compilation + Analysis ---- */
typedef struct {
    const AudCTargetInputs *inputs;
    const AudMap *cc_map;
    const AudStrVec *extra_defines;
    const char *clang;
    const char *clangxx;
    const char *tmp_dir;
    const char *project_root;
    bool check_nsw;
    /* per-unit outputs */
    bool *compiled;
    size_t *fns_count;
    size_t *z3_refuted;
    AudPtrVec *findings;
    AudMap *call_graph;
    AudStrVec *exported;
    AudMap *func_hashes; /* "file\x1ffunc" -> sha256 */
    AudMap *func_files;  /* func -> file */
} BugWorkCtx;

static void bug_unit_worker(size_t idx, void *vctx) {
    BugWorkCtx *ctx = (BugWorkCtx *)vctx;
    const char *abs_p = ctx->inputs->abs_paths.items[idx];
    const char *rel_p = ctx->inputs->rel_paths.items[idx];
    char *canon = aud_realpath(abs_p);
    const AudCompileFlags *ff = aud_map_get(ctx->cc_map, canon);
    free(canon);

    AudStr ll_p; aud_sb_init(&ll_p);
    aud_sb_printf(&ll_p, "%s/unit_%zu.ll", ctx->tmp_dir, idx);
    char *ir = aud_compile_unit_to_ir(ctx->clang, ctx->clangxx, abs_p, &ctx->inputs->dedup_incs,
                                      ff, ctx->extra_defines, "-O1", ll_p.data, NULL);
    aud_sb_free(&ll_p);
    if (!ir) { ctx->compiled[idx] = false; return; }

    ctx->compiled[idx] = true;
    AudLlvmModule *mod = aud_parse_ir_module(ir, ctx->project_root);
    free(ir);

    AudMap nullable; aud_map_init(&nullable);
    infer_local_nullable_callees(mod, &nullable);

    aud_pv_init(&ctx->findings[idx]);
    aud_map_init(&ctx->call_graph[idx]);
    aud_sv_init(&ctx->exported[idx]);
    aud_map_init(&ctx->func_hashes[idx]);
    aud_map_init(&ctx->func_files[idx]);

    for (size_t fi = 0; fi < mod->nfuncs; fi++) {
        const AudLlvmFunc *f = &mod->funcs[fi];
        if (f->func_is_system) continue;
        ctx->fns_count[idx]++;

        AudStr fh_k; aud_sb_init(&fh_k); aud_sb_printf(&fh_k, "%s\x1f%s", rel_p, f->demangled_name);
        aud_map_set(&ctx->func_hashes[idx], fh_k.data, aud_xstrdup(f->func_sha256));
        aud_sb_free(&fh_k);
        aud_map_set(&ctx->func_files[idx], f->demangled_name, aud_xstrdup(rel_p));
        if (f->exported) aud_sv_push_unique(&ctx->exported[idx], f->demangled_name);

        AudStrVec *callees = aud_xcalloc(1, sizeof(AudStrVec));
        aud_sv_init(callees);
        for (size_t ci = 0; ci < f->call_targets.len; ci++) {
            char *dem = aud_demangle_itanium(f->call_targets.items[ci]);
            aud_sv_push_unique(callees, dem);
            free(dem);
        }
        aud_map_set(&ctx->call_graph[idx], f->demangled_name, callees);

        FnTables tbl;
        build_fn_tables(f, mod, &tbl);
        analyze_null_and_uaf(rel_p, f, &tbl, &nullable, &ctx->findings[idx], &ctx->z3_refuted[idx]);
        analyze_oob_div_shift_nsw(rel_p, f, &tbl, mod, ctx->check_nsw, &ctx->findings[idx], &ctx->z3_refuted[idx]);
        analyze_resource_lifecycle(rel_p, f, &tbl, &ctx->findings[idx], &ctx->z3_refuted[idx]);
        fn_tables_free(&tbl);
    }

    aud_map_free(&nullable, NULL);
    aud_llvm_module_free(mod);
}

static void free_sv_p(void *p) { AudStrVec *v = p; aud_sv_free(v); free(v); }

static void merge_str_map(AudMap *dst, AudMap *src) {
    for (size_t s = 0; s < src->cap; s++) {
        if (src->slots[s].state == 1) {
            char *old = aud_map_get(dst, src->slots[s].key);
            aud_map_set(dst, src->slots[s].key, aud_xstrdup(src->slots[s].val));
            free(old);
        }
    }
    aud_map_free(src, free);
}

AudJson *aud_hunt_bugs(const char *target, const AudBugOpts *opts) {
    char *clang = aud_find_clang(false);
    char *clangxx = aud_find_clang(true);
    char *resolved = aud_realpath(target);
    AudMap *cc_map = aud_load_compile_commands(resolved);
    size_t max_files = (opts && opts->max_files > 0) ? opts->max_files : 200;
    AudCTargetInputs inputs = aud_collect_c_targets(
        resolved, opts ? opts->extra_includes : NULL, opts ? opts->subpaths : NULL,
        max_files, opts ? opts->include_cpp : true, opts ? opts->include_tests : false);

    char tmp_tmpl[] = "/tmp/auditor_bug_XXXXXX";
    char *tmp_dir = mkdtemp(tmp_tmpl);
    if (!tmp_dir) tmp_dir = "/tmp";

    size_t n = inputs.abs_paths.len;
    BugWorkCtx ctx = {
        .inputs = &inputs, .cc_map = cc_map,
        .extra_defines = opts ? opts->extra_defines : NULL,
        .clang = clang, .clangxx = clangxx, .tmp_dir = tmp_dir,
        .project_root = resolved, .check_nsw = opts ? opts->check_nsw : false,
        .compiled = aud_xcalloc(n ? n : 1, sizeof(bool)),
        .fns_count = aud_xcalloc(n ? n : 1, sizeof(size_t)),
        .z3_refuted = aud_xcalloc(n ? n : 1, sizeof(size_t)),
        .findings = aud_xcalloc(n ? n : 1, sizeof(AudPtrVec)),
        .call_graph = aud_xcalloc(n ? n : 1, sizeof(AudMap)),
        .exported = aud_xcalloc(n ? n : 1, sizeof(AudStrVec)),
        .func_hashes = aud_xcalloc(n ? n : 1, sizeof(AudMap)),
        .func_files = aud_xcalloc(n ? n : 1, sizeof(AudMap)),
    };

    aud_parallel_for(n, bug_unit_worker, &ctx, 8);

    size_t files_compiled = 0, files_skipped = 0, fns_analyzed = 0, z3_refuted = 0;
    AudJson *skipped_arr = aud_jarr();
    AudPtrVec raw_findings; aud_pv_init(&raw_findings);
    AudMap cg, func_file, func_hash;
    aud_map_init(&cg); aud_map_init(&func_file); aud_map_init(&func_hash);
    AudStrVec exported_funcs; aud_sv_init(&exported_funcs);

    for (size_t i = 0; i < n; i++) {
        if (ctx.compiled[i]) {
            files_compiled++;
            fns_analyzed += ctx.fns_count[i];
            z3_refuted += ctx.z3_refuted[i];
            for (size_t k = 0; k < ctx.findings[i].len; k++) aud_pv_push(&raw_findings, ctx.findings[i].items[k]);
            aud_pv_free(&ctx.findings[i], NULL);
            for (size_t k = 0; k < ctx.exported[i].len; k++) aud_sv_push_unique(&exported_funcs, ctx.exported[i].items[k]);
            aud_sv_free(&ctx.exported[i]);
            for (size_t s = 0; s < ctx.call_graph[i].cap; s++) {
                if (ctx.call_graph[i].slots[s].state == 1) {
                    const char *fn = ctx.call_graph[i].slots[s].key;
                    AudStrVec *c = ctx.call_graph[i].slots[s].val;
                    AudStrVec *dst = aud_map_get(&cg, fn);
                    if (!dst) { dst = aud_xcalloc(1, sizeof(AudStrVec)); aud_sv_init(dst); aud_map_set(&cg, fn, dst); }
                    for (size_t k = 0; k < c->len; k++) aud_sv_push_unique(dst, c->items[k]);
                }
            }
            aud_map_free(&ctx.call_graph[i], free_sv_p);
            merge_str_map(&func_hash, &ctx.func_hashes[i]);
            merge_str_map(&func_file, &ctx.func_files[i]);
        } else {
            files_skipped++;
            aud_jarr_push(skipped_arr, aud_jstr(inputs.rel_paths.items[i]));
        }
    }

    /* Clean temp IR files */
    if (strcmp(tmp_dir, "/tmp") != 0) {
        for (size_t i = 0; i < n; i++) { char *lp = aud_fmt("%s/unit_%zu.ll", tmp_dir, i); unlink(lp); free(lp); }
        rmdir(tmp_dir);
    }

    /* Load Threat Model (auditor.toml) */
    char *tm_path = NULL;
    if (opts && opts->threat_model_path) tm_path = aud_realpath(opts->threat_model_path);
    else {
        char *sr = aud_is_file(resolved) ? aud_dirname(resolved) : aud_xstrdup(resolved);
        char *c1 = aud_path_join(sr, "auditor.toml");
        if (aud_is_file(c1)) tm_path = c1;
        else {
            free(c1);
            char *par = aud_dirname(sr);
            char *c2 = aud_path_join(par, "auditor.toml");
            if (aud_is_file(c2)) tm_path = c2; else free(c2);
            free(par);
        }
        free(sr);
    }

    AudJson *tm_toml = NULL;
    char tm_sha[65] = {0};
    char tm_src[256] = "default_heuristic";
    if (tm_path && aud_is_file(tm_path)) {
        size_t tlen = 0;
        char *traw = aud_read_file(tm_path, &tlen);
        if (traw) {
            aud_sha256_hex(traw, tlen, tm_sha);
            tm_toml = aud_toml_parse(traw);
            snprintf(tm_src, sizeof(tm_src), "auditor.toml:%s", aud_basename(tm_path));
            free(traw);
        }
    }
    free(tm_path);

    /* Compute boundary entries & call-graph BFS paths */
    AudStrVec untrusted_pats, internal_pats;
    aud_sv_init(&untrusted_pats); aud_sv_init(&internal_pats);
    AudJson *tm_sec = aud_jobj_get(tm_toml, "threat_model");
    AudJson *up = aud_jobj_get(tm_sec, "untrusted_entries");
    if (up && up->kind == AUD_JSON_ARR) {
        for (size_t i = 0; i < up->u.arr.len; i++)
            if (up->u.arr.items[i]->kind == AUD_JSON_STR) aud_sv_push(&untrusted_pats, up->u.arr.items[i]->u.sval);
    }
    AudJson *ip = aud_jobj_get(tm_sec, "internal_patterns");
    if (ip && ip->kind == AUD_JSON_ARR) {
        for (size_t i = 0; i < ip->u.arr.len; i++)
            if (ip->u.arr.items[i]->kind == AUD_JSON_STR) aud_sv_push(&internal_pats, ip->u.arr.items[i]->u.sval);
    }
    if (internal_pats.len == 0) {
        for (size_t i = 0; DEFAULT_INTERNAL_PATS[i]; i++) aud_sv_push(&internal_pats, DEFAULT_INTERNAL_PATS[i]);
    }

    AudStrVec boundary_entries; aud_sv_init(&boundary_entries);
    for (size_t s = 0; s < func_file.cap; s++) {
        if (func_file.slots[s].state != 1) continue;
        const char *fn = func_file.slots[s].key;
        const char *rf = func_file.slots[s].val;
        if (matches_any_pat(&internal_pats, rf, fn)) continue;
        if (untrusted_pats.len > 0) {
            if (matches_any_pat(&untrusted_pats, rf, fn)) aud_sv_push_unique(&boundary_entries, fn);
        } else if (aud_sv_contains(&exported_funcs, fn) &&
                   aud_re_match("^(main|.*(decode|parse|load|read|unpack|recv|handle|verify|from_bytes|deserialize|ingest).*)$", fn, true)) {
            aud_sv_push_unique(&boundary_entries, fn);
        }
    }
    aud_sv_sort(&boundary_entries);

    AudMap paths; aud_map_init(&paths);
    AudStrVec bfs_q; aud_sv_init(&bfs_q);
    for (size_t i = 0; i < boundary_entries.len; i++) {
        AudStrVec *pv = aud_xcalloc(1, sizeof(AudStrVec));
        aud_sv_init(pv); aud_sv_push(pv, boundary_entries.items[i]);
        aud_map_set(&paths, boundary_entries.items[i], pv);
        aud_sv_push(&bfs_q, boundary_entries.items[i]);
    }
    for (size_t qi = 0; qi < bfs_q.len; qi++) {
        const char *cur = bfs_q.items[qi];
        const AudStrVec *cpath = aud_map_get(&paths, cur);
        const AudStrVec *callees = aud_map_get(&cg, cur);
        if (!callees || !cpath) continue;
        for (size_t ci = 0; ci < callees->len; ci++) {
            const char *nxt = callees->items[ci];
            if (!aud_map_has(&paths, nxt)) {
                AudStrVec *np = aud_xcalloc(1, sizeof(AudStrVec));
                aud_sv_init(np);
                for (size_t k = 0; k < cpath->len; k++) aud_sv_push(np, cpath->items[k]);
                aud_sv_push(np, nxt);
                aud_map_set(&paths, nxt, np);
                aud_sv_push(&bfs_q, nxt);
            }
        }
    }
    aud_sv_free(&bfs_q);

    /* Apply suppressions */
    AudJson *supps_arr = aud_jobj_get(tm_toml, "suppressions");
    AudJson *stale_j = aud_jarr(), *invalid_j = aud_jarr();
    AudPtrVec active_f, supp_f; aud_pv_init(&active_f); aud_pv_init(&supp_f);
    size_t exp_b = 0, exp_e = 0, exp_i = 0;

    /* Check invalid suppressions first */
    if (supps_arr && supps_arr->kind == AUD_JSON_ARR) {
        for (size_t i = 0; i < supps_arr->u.arr.len; i++) {
            AudJson *sp = supps_arr->u.arr.items[i];
            const char *bid = aud_jobj_str(sp, "bug_id", "");
            const char *fn = aud_jobj_str(sp, "func", "");
            const char *fsha = aud_jobj_str(sp, "func_sha256", "");
            const char *rev = aud_jobj_str(sp, "reviewer", "");
            const char *rsn = aud_jobj_str(sp, "reason", "");
            if (!*bid || !*fn || !is_valid_hex12(fsha) || !*rev || !*rsn) {
                aud_jarr_push(invalid_j, aud_jpack("isss", "index", (int64_t)i, "bug_id", bid, "func", fn,
                                                   "reason", "Missing required bug_id/func/reviewer/reason or func_sha256 (<12 hex chars)"));
            }
        }
    }

    for (size_t fi = 0; fi < raw_findings.len; fi++) {
        FindingRec *f = (FindingRec *)raw_findings.items[fi];
        const AudStrVec *ep = aud_map_get(&paths, f->func);
        free(f->exposure);
        if (aud_sv_contains(&boundary_entries, f->func)) {
            f->exposure = aud_xstrdup("BOUNDARY");
        } else if (ep && ep->len > 1) {
            f->exposure = aud_xstrdup("EXPOSED");
            for (size_t k = 0; k < ep->len; k++) aud_sv_push(&f->entry_path, ep->items[k]);
        } else {
            f->exposure = aud_xstrdup("INTERNAL");
        }

        if (opts && opts->exposed_only && strcmp(f->exposure, "INTERNAL") == 0) {
            finding_rec_free(f); free(f); continue;
        }

        bool matched_waiver = false;
        if (supps_arr && supps_arr->kind == AUD_JSON_ARR) {
            for (size_t si = 0; si < supps_arr->u.arr.len; si++) {
                AudJson *sp = supps_arr->u.arr.items[si];
                const char *bid = aud_jobj_str(sp, "bug_id", ""), *fn = aud_jobj_str(sp, "func", "");
                const char *sfile = aud_jobj_str(sp, "file", ""), *fsha = aud_jobj_str(sp, "func_sha256", "");
                const char *rev = aud_jobj_str(sp, "reviewer", ""), *rsn = aud_jobj_str(sp, "reason", "");
                if (!*bid || !*fn || !is_valid_hex12(fsha) || !*rev || !*rsn) continue;
                if (strcmp(bid, f->bug_id) != 0 || strcmp(fn, f->func) != 0) continue;
                if (*sfile && strcmp(sfile, f->file) != 0) continue;
                char *lsha = aud_str_lower(fsha);
                if (aud_starts_with(f->func_sha256, lsha)) {
                    f->has_waiver = true;
                    f->waiver_reviewer = aud_xstrdup(rev);
                    f->waiver_reason = aud_xstrdup(rsn);
                    f->waiver_sha = aud_xstrdup(lsha);
                    aud_pv_push(&supp_f, f);
                    matched_waiver = true;
                } else {
                    aud_jarr_push(stale_j, aud_jpack("ssssss", "bug_id", f->bug_id, "file", f->file, "func", f->func,
                                                     "expected_sha256", lsha, "live_sha256", f->func_sha256,
                                                     "reason", "IR hash changed since waiver approval"));
                }
                free(lsha);
                if (matched_waiver) break;
            }
        }
        if (!matched_waiver) {
            if (strcmp(f->exposure, "BOUNDARY") == 0) exp_b++;
            else if (strcmp(f->exposure, "EXPOSED") == 0) exp_e++;
            else exp_i++;
            aud_pv_push(&active_f, f);
        }
    }
    aud_pv_free(&raw_findings, NULL);

    if (active_f.len > 1) qsort(active_f.items, active_f.len, sizeof(void *), cmp_finding);
    if (supp_f.len > 1) qsort(supp_f.items, supp_f.len, sizeof(void *), cmp_finding);

    AudJson *fnds_j = aud_jarr(), *supp_j = aud_jarr();
    for (size_t i = 0; i < active_f.len; i++) {
        FindingRec *f = (FindingRec *)active_f.items[i];
        aud_jarr_push(fnds_j, finding_to_json(f));
        finding_rec_free(f); free(f);
    }
    aud_pv_free(&active_f, NULL);
    for (size_t i = 0; i < supp_f.len; i++) {
        FindingRec *f = (FindingRec *)supp_f.items[i];
        aud_jarr_push(supp_j, finding_to_json(f));
        finding_rec_free(f); free(f);
    }
    aud_pv_free(&supp_f, NULL);

    AudJson *ec = aud_jpack("iii", "BOUNDARY", (int64_t)exp_b, "EXPOSED", (int64_t)exp_e, "INTERNAL", (int64_t)exp_i);
    AudJson *res = aud_jpack("bbssiioiioooooss",
                             "pure_static", 1, "executed_target_code", 0, "clang", clang, "target", resolved,
                             "files_compiled", (int64_t)files_compiled, "files_skipped", (int64_t)files_skipped,
                             "skipped_files", skipped_arr, "functions_analyzed", (int64_t)fns_analyzed,
                             "z3_refuted_count", (int64_t)z3_refuted, "findings", fnds_j,
                             "suppressed_findings", supp_j, "stale_suppressions", stale_j,
                             "invalid_suppressions", invalid_j, "exposure_counts", ec,
                             "threat_model_source", tm_src, "threat_model_sha256", tm_sha);

    aud_jfree(tm_toml);
    aud_sv_free(&untrusted_pats); aud_sv_free(&internal_pats);
    aud_sv_free(&boundary_entries);
    aud_map_free(&paths, free_sv_p);
    aud_map_free(&cg, free_sv_p);
    aud_map_free(&func_file, free);
    aud_map_free(&func_hash, free);
    aud_sv_free(&exported_funcs);
    free(ctx.compiled); free(ctx.fns_count); free(ctx.z3_refuted);
    free(ctx.findings); free(ctx.call_graph); free(ctx.exported);
    free(ctx.func_hashes); free(ctx.func_files);
    aud_c_targets_free(&inputs);
    aud_compile_commands_free(cc_map);
    free(resolved); free(clang); free(clangxx);
    return res;
}
