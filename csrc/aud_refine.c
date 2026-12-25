#include "auditor.h"

#ifndef AUD_WASM_FREESTANDING

#include <ctype.h>
#include <errno.h>
#include <unistd.h>

/* =========================================================================
 * Shared helpers: bit-vector values, formatting, small parsing utilities
 * ========================================================================= */

typedef struct {
    Z3_ast ast;
    unsigned bits;
    bool is_signed;
    bool is_bool;
    bool is_pair;     /* LLVM { iW, i1 } result from *.with.overflow.* */
    Z3_ast pair_ovf;  /* 1-bit overflow flag when is_pair is true */
    unsigned vec_len; /* 0 for scalar, >0 for <vec_len x i{bits}> */
    Z3_ast *lanes;    /* owned array of vec_len Z3_asts when vec_len > 0 */
} RefVal;

static void ref_val_free(void *p) {
    RefVal *v = (RefVal *)p;
    if (!v) return;
    free(v->lanes);
    free(v);
}

static RefVal *ref_val_new(Z3_ast ast, unsigned bits, bool is_signed, bool is_bool) {
    RefVal *v = aud_xcalloc(1, sizeof(RefVal));
    v->ast = ast;
    v->bits = bits;
    v->is_signed = is_signed;
    v->is_bool = is_bool;
    return v;
}

static RefVal *ref_vec_new(Z3_ast *lanes, unsigned vec_len, unsigned bits) {
    RefVal *v = aud_xcalloc(1, sizeof(RefVal));
    v->bits = bits;
    v->vec_len = vec_len;
    v->lanes = aud_xmalloc((vec_len ? vec_len : 1u) * sizeof(Z3_ast));
    if (vec_len > 0u && lanes) memcpy(v->lanes, lanes, vec_len * sizeof(Z3_ast));
    return v;
}

static RefVal *ref_pair_new(Z3_ast val_ast, unsigned bits, Z3_ast ovf_ast) {
    RefVal *v = aud_xcalloc(1, sizeof(RefVal));
    v->ast = val_ast;
    v->bits = bits;
    v->is_pair = true;
    v->pair_ovf = ovf_ast;
    return v;
}

static Z3_ast bv_zero(AudZ3 *z, unsigned bits) {
    return aud_z3_bv_u64(z, 0u, bits ? bits : 1u);
}

static Z3_ast bv_one(AudZ3 *z, unsigned bits) {
    return aud_z3_bv_u64(z, 1u, bits ? bits : 1u);
}

static Z3_ast bv_to_bool(AudZ3 *z, Z3_ast v, unsigned bits) {
    if (Z3_get_sort_kind(z->ctx, Z3_get_sort(z->ctx, v)) == Z3_BOOL_SORT) return v;
    return Z3_mk_eq(z->ctx, v, bv_one(z, bits));
}

static Z3_ast bool_to_bv1(AudZ3 *z, Z3_ast b) {
    if (Z3_get_sort_kind(z->ctx, Z3_get_sort(z->ctx, b)) == Z3_BV_SORT) return b;
    return Z3_mk_ite(z->ctx, b, bv_one(z, 1u), bv_zero(z, 1u));
}

static Z3_ast bv_umax(AudZ3 *z, unsigned bits) {
    return Z3_mk_bvnot(z->ctx, bv_zero(z, bits));
}

static Z3_ast bv_smax(AudZ3 *z, unsigned bits) {
    return Z3_mk_bvlshr(z->ctx, bv_umax(z, bits), bv_one(z, bits));
}

static Z3_ast bv_smin(AudZ3 *z, unsigned bits) {
    return Z3_mk_bvnot(z->ctx, bv_smax(z, bits));
}

/* Parse a decimal or hex or binary literal (with optional leading '-' and '_') into a Z3 BV. */
static bool mk_bv_literal(AudZ3 *z, const char *lit, unsigned bits, Z3_ast *out) {
    if (!lit || !*lit || bits == 0u) return false;
    while (*lit == ' ' || *lit == '\t') lit++;
    if (strcmp(lit, "true") == 0) {
        *out = bv_one(z, bits);
        return true;
    }
    if (strcmp(lit, "false") == 0 || strcmp(lit, "zeroinitializer") == 0) {
        *out = bv_zero(z, bits);
        return true;
    }
    bool neg = false;
    if (*lit == '-') {
        neg = true;
        lit++;
    } else if (*lit == '+') {
        lit++;
    }
    while (*lit == ' ' || *lit == '\t') lit++;
    if (!*lit) return false;

    /* Strip '_' separators and detect base. */
    AudStr clean;
    aud_sb_init(&clean);
    int base = 10;
    if (lit[0] == '0' && (lit[1] == 'x' || lit[1] == 'X')) {
        base = 16;
        lit += 2;
    } else if (lit[0] == '0' && (lit[1] == 'b' || lit[1] == 'B')) {
        base = 2;
        lit += 2;
    }
    for (const char *p = lit; *p; p++) {
        if (*p == '_') continue;
        if (base == 16 && isxdigit((unsigned char)*p)) aud_sb_putc(&clean, (char)tolower((unsigned char)*p));
        else if (base == 10 && isdigit((unsigned char)*p)) aud_sb_putc(&clean, *p);
        else if (base == 2 && (*p == '0' || *p == '1')) aud_sb_putc(&clean, *p);
        else { aud_sb_free(&clean); return false; }
    }
    if (clean.len == 0u) { aud_sb_free(&clean); return false; }

    Z3_sort sort = Z3_mk_bv_sort(z->ctx, bits);
    Z3_ast val = NULL;
    if (base == 10) {
        val = Z3_mk_numeral(z->ctx, clean.data, sort);
    } else {
        /* Convert hex or binary string to arbitrary-precision decimal string. */
        size_t cap = clean.len * 2u + 8u;
        uint8_t *dec = aud_xcalloc(cap, sizeof(uint8_t));
        size_t dlen = 1u;
        unsigned radix = (unsigned)base;
        for (size_t i = 0; i < clean.len; i++) {
            char ch = clean.data[i];
            unsigned digit = (ch >= 'a') ? (unsigned)(ch - 'a' + 10) : (unsigned)(ch - '0');
            unsigned carry = digit;
            for (size_t j = 0; j < dlen; j++) {
                unsigned cur = (unsigned)dec[j] * radix + carry;
                dec[j] = (uint8_t)(cur % 10u);
                carry = cur / 10u;
            }
            while (carry > 0u) {
                if (dlen >= cap) {
                    size_t ncap = cap * 2u;
                    dec = aud_xrealloc(dec, ncap);
                    memset(dec + cap, 0, ncap - cap);
                    cap = ncap;
                }
                dec[dlen++] = (uint8_t)(carry % 10u);
                carry /= 10u;
            }
        }
        AudStr dstr;
        aud_sb_init(&dstr);
        for (size_t i = dlen; i > 0u; i--) {
            aud_sb_putc(&dstr, (char)('0' + dec[i - 1u]));
        }
        val = Z3_mk_numeral(z->ctx, dstr.data, sort);
        aud_sb_free(&dstr);
        free(dec);
    }
    aud_sb_free(&clean);
    if (!val) return false;
    *out = neg ? Z3_mk_bvneg(z->ctx, val) : val;
    return true;
}

static Z3_ast bv_cast(AudZ3 *z, Z3_ast v, unsigned src_bits, unsigned dst_bits, bool src_signed) {
    if (src_bits == dst_bits) return v;
    if (dst_bits > src_bits) {
        unsigned ext = dst_bits - src_bits;
        return src_signed ? Z3_mk_sign_ext(z->ctx, ext, v) : Z3_mk_zero_ext(z->ctx, ext, v);
    }
    return Z3_mk_extract(z->ctx, dst_bits - 1u, 0u, v);
}

static bool is_ir_ident_char(char c) {
    return isalnum((unsigned char)c) || c == '_' || c == '.' || c == '$' || c == '-';
}

static size_t read_ir_token(const char *s, char *out, size_t osz) {
    size_t k = 0u;
    if (s[k] == '%' || s[k] == '@') {
        if (k + 1u < osz) out[k] = s[k];
        k++;
    }
    while (s[k] && is_ir_ident_char(s[k]) && k + 1u < osz) {
        out[k] = s[k];
        k++;
    }
    out[k] = '\0';
    return k;
}

static bool parse_int_ty(const char *s, unsigned *out_bits, const char **out_after) {
    while (*s == ' ' || *s == '\t') s++;
    if (*s != 'i' || !isdigit((unsigned char)s[1])) return false;
    char *end = NULL;
    unsigned long w = strtoul(s + 1, &end, 10);
    if (!end || w == 0ul || w > 1024ul) return false;
    if (is_ir_ident_char(*end)) return false;
    *out_bits = (unsigned)w;
    if (out_after) *out_after = end;
    return true;
}

static void skip_ws(const char **p) {
    while (**p == ' ' || **p == '\t' || **p == '\r' || **p == '\n') (*p)++;
}

static bool parse_vec_ty(const char *s, unsigned *out_n, unsigned *out_bits, const char **out_after) {
    while (*s == ' ' || *s == '\t') s++;
    if (*s != '<') return false;
    const char *p = s + 1;
    skip_ws(&p);
    char *end = NULL;
    unsigned long n = strtoul(p, &end, 10);
    if (!end || n == 0ul || n > 64ul) return false;
    p = end;
    skip_ws(&p);
    if (*p != 'x') return false;
    p++;
    unsigned w = 0u;
    if (!parse_int_ty(p, &w, &p)) return false;
    skip_ws(&p);
    if (*p != '>') return false;
    *out_n = (unsigned)n;
    *out_bits = w;
    if (out_after) *out_after = p + 1;
    return true;
}

static void skip_balanced_parens(const char **p) {
    if (**p != '(') return;
    size_t depth = 0u;
    while (**p) {
        if (**p == '(') depth++;
        else if (**p == ')') {
            if (depth > 0u) depth--;
            (*p)++;
            if (depth == 0u) return;
            continue;
        }
        (*p)++;
    }
}

static bool parse_word(const char **p, char *out, size_t osz) {
    skip_ws(p);
    size_t k = 0u;
    while (**p && (isalnum((unsigned char)**p) || **p == '_' || **p == '.') && k + 1u < osz) {
        out[k++] = *(*p)++;
    }
    out[k] = '\0';
    return k > 0u;
}

static bool is_llvm_mod_kw(const char *w) {
    static const char *const KWS[] = {
        "nuw", "nsw", "exact", "disjoint", "nneg", "samesign", "inbounds",
        "nnan", "ninf", "nsz", "arcp", "contract", "afn", "reassoc", "fast",
        "noundef", "signext", "zeroext", "inreg", "nonnull", "immarg",
        "readonly", "writeonly", "readnone", "nocapture", "returned",
        "tail", "musttail", "notail", "volatile", "atomic", NULL
    };
    for (size_t i = 0u; KWS[i]; i++) {
        if (strcmp(w, KWS[i]) == 0) return true;
    }
    return false;
}

static void skip_llvm_attrs_and_mods(const char **p) {
    for (;;) {
        skip_ws(p);
        const char *save = *p;
        char w[64];
        if (!parse_word(p, w, sizeof(w))) { *p = save; return; }
        if (strcmp(w, "range") == 0 || strcmp(w, "align") == 0 ||
            strcmp(w, "dereferenceable") == 0 || strcmp(w, "dereferenceable_or_null") == 0 ||
            strcmp(w, "byval") == 0 || strcmp(w, "sret") == 0 || strcmp(w, "nofpclass") == 0) {
            skip_ws(p);
            if (**p == '(') skip_balanced_parens(p);
            else if (strcmp(w, "align") == 0) {
                while (isdigit((unsigned char)**p)) (*p)++;
            }
            continue;
        }
        if (is_llvm_mod_kw(w)) continue;
        *p = save;
        return;
    }
}

/* Format Z3 BV numeral string as signed decimal (when is_signed) or unsigned decimal + hex. */
static char *dec_to_hex_str(const char *dec, unsigned bits) {
    if (!dec || !isdigit((unsigned char)dec[0])) return aud_xstrdup(dec ? dec : "?");
    size_t len = strlen(dec);
    uint8_t *digits = aud_xmalloc(len);
    for (size_t i = 0; i < len; i++) digits[i] = (uint8_t)(dec[i] - '0');

    AudStr rev;
    aud_sb_init(&rev);
    static const char HEX[] = "0123456789abcdef";
    for (;;) {
        bool nonzero = false;
        unsigned rem = 0u;
        for (size_t i = 0; i < len; i++) {
            unsigned cur = rem * 10u + (unsigned)digits[i];
            digits[i] = (uint8_t)(cur / 16u);
            rem = cur % 16u;
            if (digits[i] != 0u) nonzero = true;
        }
        aud_sb_putc(&rev, HEX[rem & 0xfu]);
        if (!nonzero) break;
    }
    free(digits);
    (void)bits;
    AudStr out;
    aud_sb_init(&out);
    aud_sb_puts(&out, "0x");
    for (size_t i = rev.len; i > 0u; i--) aud_sb_putc(&out, rev.data[i - 1u]);
    aud_sb_free(&rev);
    return aud_sb_take(&out);
}

static char *bv_dec_signed_str(const char *udec, unsigned bits) {
    if (!udec || !isdigit((unsigned char)udec[0]) || bits == 0u || bits > 64u) {
        return aud_xstrdup(udec ? udec : "?");
    }
    errno = 0;
    char *end = NULL;
    unsigned long long uval = strtoull(udec, &end, 10);
    if (errno == ERANGE || !end || *end != '\0') return aud_xstrdup(udec);
    uint64_t mask = (bits == 64u) ? UINT64_MAX : ((1ULL << bits) - 1ULL);
    uint64_t v = (uint64_t)uval & mask;
    uint64_t sign_bit = (mask >> 1u) + 1ULL;
    if (v & sign_bit) {
        uint64_t mag = ((~v) & mask) + 1ULL;
        return aud_fmt("-%llu", (unsigned long long)mag);
    }
    return aud_fmt("%llu", (unsigned long long)v);
}

static void eval_bv_pair(AudZ3 *z, Z3_solver s, Z3_ast expr, unsigned bits, bool is_signed,
                         char **out_dec, char **out_hex) {
    char *raw = aud_z3_eval_str(z, s, expr);
    *out_hex = dec_to_hex_str(raw, bits);
    *out_dec = is_signed ? bv_dec_signed_str(raw, bits) : aud_xstrdup(raw);
    free(raw);
}

/* =========================================================================
 * LLVM SSA IR -> Z3 QF_BV Encoder (acyclic DAG exact + bounded loop unroll)
 * ========================================================================= */

static bool parse_llvm_ret_bits(const char *header, unsigned *out_bits) {
    if (!header) return false;
    const char *p = header;
    while (*p && isspace((unsigned char)*p)) p++;
    if (!aud_starts_with(p, "define")) return false;
    p += 6;
    const char *at = strchr(p, '@');
    if (!at) return false;

    /* Walk tokens up to '@', tracking the last standalone i<N> type before '@'. */
    bool found = false;
    unsigned last_w = 0u;
    while (p < at) {
        skip_ws(&p);
        if (p >= at) break;
        if (*p == '(') { skip_balanced_parens(&p); continue; }
        unsigned w = 0u;
        const char *after = NULL;
        if (parse_int_ty(p, &w, &after) && after <= at) {
            last_w = w;
            found = true;
            p = after;
            continue;
        }
        char tok[128];
        if (parse_word(&p, tok, sizeof(tok))) {
            if (strcmp(tok, "range") == 0 || strcmp(tok, "dereferenceable") == 0 ||
                strcmp(tok, "dereferenceable_or_null") == 0 || strcmp(tok, "nofpclass") == 0) {
                skip_ws(&p);
                if (p < at && *p == '(') skip_balanced_parens(&p);
            }
            continue;
        }
        p++;
    }
    if (!found) return false;
    *out_bits = last_w;
    return true;
}

static bool eval_llvm_operand(AudZ3 *z, const AudMap *env, const char *tok, unsigned bits,
                              Z3_ast *out, char **out_err) {
    char t[256];
    size_t n = 0u;
    while (*tok == ' ' || *tok == '\t') tok++;
    while (tok[n] && tok[n] != ',' && tok[n] != ' ' && tok[n] != '\t' &&
           tok[n] != ')' && tok[n] != ']' && n + 1u < sizeof(t)) {
        t[n] = tok[n];
        n++;
    }
    t[n] = '\0';
    if (n == 0u) {
        if (out_err && !*out_err) *out_err = aud_xstrdup("empty LLVM operand");
        return false;
    }
    if (t[0] == '%') {
        RefVal *rv = aud_map_get(env, t);
        if (!rv) {
            if (out_err && !*out_err) *out_err = aud_fmt("undefined LLVM register `%s`", t);
            return false;
        }
        *out = bv_cast(z, rv->ast, rv->bits, bits, false);
        return true;
    }
    if (strcmp(t, "undef") == 0 || strcmp(t, "poison") == 0) {
        static unsigned poison_seq = 0u;
        char pname[64];
        snprintf(pname, sizeof(pname), "__undef_%u", ++poison_seq);
        *out = aud_z3_bv_const(z, pname, bits);
        return true;
    }
    if (!mk_bv_literal(z, t, bits, out)) {
        if (out_err && !*out_err) *out_err = aud_fmt("unsupported LLVM literal `%s`", t);
        return false;
    }
    return true;
}

static bool eval_llvm_vec_operand(AudZ3 *z, const AudMap *env, const char *s,
                                  unsigned n, unsigned bits, Z3_ast *out_lanes, char **out_err) {
    skip_ws(&s);
    if (*s == '%') {
        char tok[128];
        read_ir_token(s, tok, sizeof(tok));
        RefVal *rv = aud_map_get(env, tok);
        if (!rv || rv->vec_len != n) {
            if (out_err && !*out_err) *out_err = aud_fmt("undefined or mismatched vector register `%s`", tok);
            return false;
        }
        for (unsigned i = 0u; i < n; i++) {
            out_lanes[i] = bv_cast(z, rv->lanes[i], rv->bits, bits, false);
        }
        return true;
    }
    if (aud_starts_with(s, "zeroinitializer")) {
        Z3_ast z0 = bv_zero(z, bits);
        for (unsigned i = 0u; i < n; i++) out_lanes[i] = z0;
        return true;
    }
    if (aud_starts_with(s, "poison") || aud_starts_with(s, "undef")) {
        static unsigned vpoison_seq = 0u;
        for (unsigned i = 0u; i < n; i++) {
            char nm[64];
            snprintf(nm, sizeof(nm), "__vundef_%u_%u", ++vpoison_seq, i);
            out_lanes[i] = aud_z3_bv_const(z, nm, bits);
        }
        return true;
    }
    if (aud_starts_with(s, "splat")) {
        const char *opn = strchr(s, '(');
        if (!opn) return false;
        const char *p = opn + 1;
        unsigned sw = 0u;
        const char *after = NULL;
        if (!parse_int_ty(p, &sw, &after)) return false;
        Z3_ast sv = NULL;
        if (!eval_llvm_operand(z, env, after, bits, &sv, out_err)) return false;
        for (unsigned i = 0u; i < n; i++) out_lanes[i] = sv;
        return true;
    }
    if (*s == '<') {
        const char *gt = strchr(s + 1, '>');
        if (!gt) return false;
        char *inner = aud_xstrndup(s + 1, (size_t)(gt - (s + 1)));
        AudStrVec elems;
        aud_sv_init(&elems);
        aud_split_top_commas(inner, &elems);
        free(inner);
        bool ok = (elems.len == (size_t)n);
        for (size_t i = 0u; i < elems.len && ok; i++) {
            const char *ep = elems.items[i];
            unsigned ew = 0u;
            const char *after = NULL;
            if (!parse_int_ty(ep, &ew, &after) || !eval_llvm_operand(z, env, after, bits, &out_lanes[i], out_err)) {
                ok = false;
            }
        }
        aud_sv_free(&elems);
        return ok;
    }
    if (out_err && !*out_err) *out_err = aud_fmt("unsupported vector operand `%s`", s);
    return false;
}

static Z3_ast apply_bv_binop(Z3_context c, const char *op, Z3_ast lhs, Z3_ast rhs) {
    if (strcmp(op, "add") == 0) return Z3_mk_bvadd(c, lhs, rhs);
    if (strcmp(op, "sub") == 0) return Z3_mk_bvsub(c, lhs, rhs);
    if (strcmp(op, "mul") == 0) return Z3_mk_bvmul(c, lhs, rhs);
    if (strcmp(op, "udiv") == 0) return Z3_mk_bvudiv(c, lhs, rhs);
    if (strcmp(op, "sdiv") == 0) return Z3_mk_bvsdiv(c, lhs, rhs);
    if (strcmp(op, "urem") == 0) return Z3_mk_bvurem(c, lhs, rhs);
    if (strcmp(op, "srem") == 0) return Z3_mk_bvsrem(c, lhs, rhs);
    if (strcmp(op, "shl") == 0) return Z3_mk_bvshl(c, lhs, rhs);
    if (strcmp(op, "lshr") == 0) return Z3_mk_bvlshr(c, lhs, rhs);
    if (strcmp(op, "ashr") == 0) return Z3_mk_bvashr(c, lhs, rhs);
    if (strcmp(op, "and") == 0) return Z3_mk_bvand(c, lhs, rhs);
    if (strcmp(op, "or") == 0) return Z3_mk_bvor(c, lhs, rhs);
    return Z3_mk_bvxor(c, lhs, rhs);
}

static bool encode_llvm_intrinsic(AudZ3 *z, const AudMap *env, const char *callee,
                                  const AudStrVec *arg_strs, bool ret_is_pair,
                                  unsigned ret_bits, RefVal **out_rv, char **out_err) {
    Z3_context c = z->ctx;
    if (aud_starts_with(callee, "llvm.vector.reduce.") && arg_strs->len == 1u) {
        const char *ap = arg_strs->items[0];
        skip_llvm_attrs_and_mods(&ap);
        unsigned vn = 0u, vw = 0u;
        const char *after = NULL;
        if (!parse_vec_ty(ap, &vn, &vw, &after)) {
            if (out_err && !*out_err) *out_err = aud_fmt("unsupported vector reduce arg `%s`", ap);
            return false;
        }
        Z3_ast lanes[64] = {0};
        if (!eval_llvm_vec_operand(z, env, after, vn, vw, lanes, out_err)) return false;
        Z3_ast acc = lanes[0];
        for (unsigned i = 1u; i < vn; i++) {
            if (aud_starts_with(callee, "llvm.vector.reduce.add.")) acc = Z3_mk_bvadd(c, acc, lanes[i]);
            else if (aud_starts_with(callee, "llvm.vector.reduce.or.")) acc = Z3_mk_bvor(c, acc, lanes[i]);
            else if (aud_starts_with(callee, "llvm.vector.reduce.and.")) acc = Z3_mk_bvand(c, acc, lanes[i]);
            else if (aud_starts_with(callee, "llvm.vector.reduce.xor.")) acc = Z3_mk_bvxor(c, acc, lanes[i]);
            else if (aud_starts_with(callee, "llvm.vector.reduce.smin.")) acc = Z3_mk_ite(c, Z3_mk_bvslt(c, lanes[i], acc), lanes[i], acc);
            else if (aud_starts_with(callee, "llvm.vector.reduce.smax.")) acc = Z3_mk_ite(c, Z3_mk_bvsgt(c, lanes[i], acc), lanes[i], acc);
            else if (aud_starts_with(callee, "llvm.vector.reduce.umin.")) acc = Z3_mk_ite(c, Z3_mk_bvult(c, lanes[i], acc), lanes[i], acc);
            else if (aud_starts_with(callee, "llvm.vector.reduce.umax.")) acc = Z3_mk_ite(c, Z3_mk_bvugt(c, lanes[i], acc), lanes[i], acc);
            else {
                if (out_err && !*out_err) *out_err = aud_fmt("unsupported vector reduce `@%s`", callee);
                return false;
            }
        }
        *out_rv = ref_val_new(acc, vw, false, false);
        return true;
    }

    Z3_ast args[4] = {0};
    unsigned aw[4] = {0};
    size_t nargs = 0u;

    for (size_t i = 0u; i < arg_strs->len && i < 4u; i++) {
        const char *ap = arg_strs->items[i];
        skip_llvm_attrs_and_mods(&ap);
        unsigned w = 0u;
        const char *after = NULL;
        if (!parse_int_ty(ap, &w, &after)) {
            if (out_err && !*out_err) *out_err = aud_fmt("unsupported intrinsic arg `%s` in @%s", arg_strs->items[i], callee);
            return false;
        }
        ap = after;
        skip_llvm_attrs_and_mods(&ap);
        if (!eval_llvm_operand(z, env, ap, w, &args[i], out_err)) return false;
        aw[i] = w;
        nargs++;
    }
    if (aud_starts_with(callee, "llvm.sadd.sat.") && nargs == 2u) {
        Z3_ast a = args[0], b = args[1];
        unsigned w = aw[0];
        Z3_ast s = Z3_mk_bvadd(c, a, b);
        Z3_ast no_ovf = Z3_mk_bvadd_no_overflow(c, a, b, true);
        Z3_ast no_udf = Z3_mk_bvadd_no_underflow(c, a, b);
        Z3_ast clamp = Z3_mk_ite(c, Z3_mk_not(c, no_ovf), bv_smax(z, w), bv_smin(z, w));
        *out_rv = ref_val_new(Z3_mk_ite(c, Z3_mk_and(c, 2u, (Z3_ast[]){no_ovf, no_udf}), s, clamp), w, true, false);
        return true;
    }
    if (aud_starts_with(callee, "llvm.ssub.sat.") && nargs == 2u) {
        Z3_ast a = args[0], b = args[1];
        unsigned w = aw[0];
        Z3_ast d = Z3_mk_bvsub(c, a, b);
        Z3_ast no_ovf = Z3_mk_bvsub_no_overflow(c, a, b);
        Z3_ast no_udf = Z3_mk_bvsub_no_underflow(c, a, b, true);
        Z3_ast clamp = Z3_mk_ite(c, Z3_mk_not(c, no_ovf), bv_smax(z, w), bv_smin(z, w));
        *out_rv = ref_val_new(Z3_mk_ite(c, Z3_mk_and(c, 2u, (Z3_ast[]){no_ovf, no_udf}), d, clamp), w, true, false);
        return true;
    }
    if (aud_starts_with(callee, "llvm.uadd.sat.") && nargs == 2u) {
        unsigned w = aw[0];
        Z3_ast s = Z3_mk_bvadd(c, args[0], args[1]);
        Z3_ast no_ovf = Z3_mk_bvadd_no_overflow(c, args[0], args[1], false);
        *out_rv = ref_val_new(Z3_mk_ite(c, no_ovf, s, bv_umax(z, w)), w, false, false);
        return true;
    }
    if (aud_starts_with(callee, "llvm.usub.sat.") && nargs == 2u) {
        unsigned w = aw[0];
        Z3_ast d = Z3_mk_bvsub(c, args[0], args[1]);
        Z3_ast no_udf = Z3_mk_bvsub_no_underflow(c, args[0], args[1], false);
        *out_rv = ref_val_new(Z3_mk_ite(c, no_udf, d, bv_zero(z, w)), w, false, false);
        return true;
    }
    if (aud_starts_with(callee, "llvm.smin.") && nargs == 2u) {
        *out_rv = ref_val_new(Z3_mk_ite(c, Z3_mk_bvslt(c, args[0], args[1]), args[0], args[1]), aw[0], true, false);
        return true;
    }
    if (aud_starts_with(callee, "llvm.smax.") && nargs == 2u) {
        *out_rv = ref_val_new(Z3_mk_ite(c, Z3_mk_bvsgt(c, args[0], args[1]), args[0], args[1]), aw[0], true, false);
        return true;
    }
    if (aud_starts_with(callee, "llvm.umin.") && nargs == 2u) {
        *out_rv = ref_val_new(Z3_mk_ite(c, Z3_mk_bvult(c, args[0], args[1]), args[0], args[1]), aw[0], false, false);
        return true;
    }
    if (aud_starts_with(callee, "llvm.umax.") && nargs == 2u) {
        *out_rv = ref_val_new(Z3_mk_ite(c, Z3_mk_bvugt(c, args[0], args[1]), args[0], args[1]), aw[0], false, false);
        return true;
    }
    if (aud_starts_with(callee, "llvm.abs.") && nargs >= 1u) {
        unsigned w = aw[0];
        Z3_ast neg = Z3_mk_bvneg(c, args[0]);
        *out_rv = ref_val_new(Z3_mk_ite(c, Z3_mk_bvslt(c, args[0], bv_zero(z, w)), neg, args[0]), w, true, false);
        return true;
    }
    if ((aud_starts_with(callee, "llvm.fshl.") || aud_starts_with(callee, "llvm.fshr.")) && nargs == 3u) {
        unsigned w = aw[0];
        bool is_left = aud_starts_with(callee, "llvm.fshl.");
        Z3_ast bw = aud_z3_bv_u64(z, w, w);
        Z3_ast sh = Z3_mk_bvurem(c, args[2], bw);
        Z3_ast inv = Z3_mk_bvsub(c, bw, sh);
        Z3_ast res;
        if (is_left) {
            Z3_ast combined = Z3_mk_bvor(c, Z3_mk_bvshl(c, args[0], sh), Z3_mk_bvlshr(c, args[1], inv));
            res = Z3_mk_ite(c, Z3_mk_eq(c, sh, bv_zero(z, w)), args[0], combined);
        } else {
            Z3_ast combined = Z3_mk_bvor(c, Z3_mk_bvlshr(c, args[1], sh), Z3_mk_bvshl(c, args[0], inv));
            res = Z3_mk_ite(c, Z3_mk_eq(c, sh, bv_zero(z, w)), args[1], combined);
        }
        *out_rv = ref_val_new(res, w, false, false);
        return true;
    }
    if (aud_starts_with(callee, "llvm.bswap.") && nargs == 1u) {
        unsigned w = aw[0];
        if (w % 8u != 0u || w == 0u) {
            if (out_err && !*out_err) *out_err = aud_fmt("unsupported bswap width %u", w);
            return false;
        }
        unsigned nb = w / 8u;
        Z3_ast res = Z3_mk_extract(c, 7u, 0u, args[0]);
        for (unsigned b = 1u; b < nb; b++) {
            res = Z3_mk_concat(c, res, Z3_mk_extract(c, (b + 1u) * 8u - 1u, b * 8u, args[0]));
        }
        *out_rv = ref_val_new(res, w, false, false);
        return true;
    }
    if (aud_starts_with(callee, "llvm.bitreverse.") && nargs == 1u) {
        unsigned w = aw[0];
        Z3_ast res = Z3_mk_extract(c, 0u, 0u, args[0]);
        for (unsigned b = 1u; b < w; b++) {
            res = Z3_mk_concat(c, res, Z3_mk_extract(c, b, b, args[0]));
        }
        *out_rv = ref_val_new(res, w, false, false);
        return true;
    }
    if (aud_starts_with(callee, "llvm.ctpop.") && nargs == 1u) {
        unsigned w = aw[0];
        Z3_ast acc = bv_zero(z, w);
        for (unsigned b = 0u; b < w; b++) {
            Z3_ast bit = Z3_mk_extract(c, b, b, args[0]);
            acc = Z3_mk_bvadd(c, acc, Z3_mk_zero_ext(c, w - 1u, bit));
        }
        *out_rv = ref_val_new(acc, w, false, false);
        return true;
    }
    if (aud_starts_with(callee, "llvm.ctlz.") && nargs >= 1u) {
        unsigned w = aw[0];
        Z3_ast acc = aud_z3_bv_u64(z, w, w);
        for (unsigned b = 0u; b < w; b++) {
            Z3_ast bit = Z3_mk_extract(c, b, b, args[0]);
            acc = Z3_mk_ite(c, Z3_mk_eq(c, bit, bv_one(z, 1u)), aud_z3_bv_u64(z, (w - 1u) - b, w), acc);
        }
        *out_rv = ref_val_new(acc, w, false, false);
        return true;
    }
    if (aud_starts_with(callee, "llvm.cttz.") && nargs >= 1u) {
        unsigned w = aw[0];
        Z3_ast acc = aud_z3_bv_u64(z, w, w);
        for (unsigned b = w; b > 0u; b--) {
            unsigned idx = b - 1u;
            Z3_ast bit = Z3_mk_extract(c, idx, idx, args[0]);
            acc = Z3_mk_ite(c, Z3_mk_eq(c, bit, bv_one(z, 1u)), aud_z3_bv_u64(z, idx, w), acc);
        }
        *out_rv = ref_val_new(acc, w, false, false);
        return true;
    }
    if (ret_is_pair && nargs == 2u) {
        unsigned w = aw[0];
        Z3_ast a = args[0], b = args[1];
        Z3_ast val = NULL, ovf = NULL;
        if (aud_starts_with(callee, "llvm.uadd.with.overflow.")) {
            val = Z3_mk_bvadd(c, a, b);
            ovf = Z3_mk_not(c, Z3_mk_bvadd_no_overflow(c, a, b, false));
        } else if (aud_starts_with(callee, "llvm.sadd.with.overflow.")) {
            val = Z3_mk_bvadd(c, a, b);
            Z3_ast no1 = Z3_mk_bvadd_no_overflow(c, a, b, true);
            Z3_ast no2 = Z3_mk_bvadd_no_underflow(c, a, b);
            ovf = Z3_mk_not(c, Z3_mk_and(c, 2u, (Z3_ast[]){no1, no2}));
        } else if (aud_starts_with(callee, "llvm.usub.with.overflow.")) {
            val = Z3_mk_bvsub(c, a, b);
            ovf = Z3_mk_not(c, Z3_mk_bvsub_no_underflow(c, a, b, false));
        } else if (aud_starts_with(callee, "llvm.ssub.with.overflow.")) {
            val = Z3_mk_bvsub(c, a, b);
            Z3_ast no1 = Z3_mk_bvsub_no_overflow(c, a, b);
            Z3_ast no2 = Z3_mk_bvsub_no_underflow(c, a, b, true);
            ovf = Z3_mk_not(c, Z3_mk_and(c, 2u, (Z3_ast[]){no1, no2}));
        } else if (aud_starts_with(callee, "llvm.umul.with.overflow.")) {
            val = Z3_mk_bvmul(c, a, b);
            ovf = Z3_mk_not(c, Z3_mk_bvmul_no_overflow(c, a, b, false));
        } else if (aud_starts_with(callee, "llvm.smul.with.overflow.")) {
            val = Z3_mk_bvmul(c, a, b);
            Z3_ast no1 = Z3_mk_bvmul_no_overflow(c, a, b, true);
            Z3_ast no2 = Z3_mk_bvmul_no_underflow(c, a, b);
            ovf = Z3_mk_not(c, Z3_mk_and(c, 2u, (Z3_ast[]){no1, no2}));
        }
        if (val && ovf) {
            *out_rv = ref_pair_new(val, w, bool_to_bv1(z, ovf));
            return true;
        }
    }

    (void)ret_bits;
    if (out_err && !*out_err) *out_err = aud_fmt("unsupported LLVM call/intrinsic `@%s`", callee);
    return false;
}

static bool encode_llvm_inst(AudZ3 *z, AudMap *env, const char *inst, char **out_err) {
    const char *p = inst;
    skip_ws(&p);
    if (!*p || *p == ';') return true;
    /* Terminators are handled separately. */
    if (aud_starts_with(p, "br ") || aud_starts_with(p, "switch ") ||
        aud_starts_with(p, "ret ") || aud_starts_with(p, "unreachable")) {
        return true;
    }
    /* Void calls: dbg / lifetime / assume */
    if (aud_starts_with(p, "call ") || aud_starts_with(p, "tail call ") ||
        aud_starts_with(p, "musttail call ") || aud_starts_with(p, "notail call ")) {
        if (strstr(p, "@llvm.dbg.") || strstr(p, "@llvm.lifetime.") ||
            strstr(p, "@llvm.assume") || strstr(p, "@llvm.experimental.")) {
            return true;
        }
        if (out_err && !*out_err) *out_err = aud_fmt("unsupported void call `%s`", p);
        return false;
    }
    if (*p != '%') return true;

    char dst[128];
    size_t dlen = read_ir_token(p, dst, sizeof(dst));
    if (dlen == 0u) return true;
    p += dlen;
    skip_ws(&p);
    if (*p != '=') return true;
    p++;
    skip_ws(&p);

    char op[64];
    if (!parse_word(&p, op, sizeof(op))) return true;
    /* phi is evaluated by the CFG block header pass */
    if (strcmp(op, "phi") == 0) return true;

    /* Skip leading call modifiers like tail/musttail/notail */
    if (strcmp(op, "tail") == 0 || strcmp(op, "musttail") == 0 || strcmp(op, "notail") == 0) {
        if (!parse_word(&p, op, sizeof(op))) return false;
    }

    Z3_context c = z->ctx;

    /* Vector ops: insertelement, extractelement, shufflevector */
    if (strcmp(op, "insertelement") == 0) {
        AudStrVec parts;
        aud_sv_init(&parts);
        aud_split_top_commas(p, &parts);
        unsigned vn = 0u, vw = 0u, ew = 0u, iw = 0u;
        const char *a0 = NULL, *a1 = NULL, *a2 = NULL;
        bool ok = parts.len == 3u &&
                  parse_vec_ty(parts.items[0], &vn, &vw, &a0) &&
                  parse_int_ty(parts.items[1], &ew, &a1) &&
                  parse_int_ty(parts.items[2], &iw, &a2);
        Z3_ast lanes[64] = {0};
        Z3_ast val = NULL;
        unsigned long idx = 0ul;
        if (ok) {
            ok = eval_llvm_vec_operand(z, env, a0, vn, vw, lanes, out_err) &&
                 eval_llvm_operand(z, env, a1, vw, &val, out_err);
            skip_ws(&a2);
            idx = strtoul(a2, NULL, 10);
            if (idx < (unsigned long)vn) lanes[idx] = val;
        }
        aud_sv_free(&parts);
        if (!ok) return false;
        RefVal *prev = aud_map_get(env, dst);
        aud_map_set(env, dst, ref_vec_new(lanes, vn, vw));
        ref_val_free(prev);
        return true;
    }

    if (strcmp(op, "extractelement") == 0) {
        AudStrVec parts;
        aud_sv_init(&parts);
        aud_split_top_commas(p, &parts);
        unsigned vn = 0u, vw = 0u, iw = 0u;
        const char *a0 = NULL, *a1 = NULL;
        bool ok = parts.len == 2u &&
                  parse_vec_ty(parts.items[0], &vn, &vw, &a0) &&
                  parse_int_ty(parts.items[1], &iw, &a1);
        Z3_ast lanes[64] = {0};
        unsigned long idx = 0ul;
        if (ok) {
            ok = eval_llvm_vec_operand(z, env, a0, vn, vw, lanes, out_err);
            skip_ws(&a1);
            idx = strtoul(a1, NULL, 10);
            if (idx >= (unsigned long)vn) ok = false;
        }
        aud_sv_free(&parts);
        if (!ok) return false;
        RefVal *prev = aud_map_get(env, dst);
        aud_map_set(env, dst, ref_val_new(lanes[idx], vw, false, vw == 1u));
        ref_val_free(prev);
        return true;
    }

    if (strcmp(op, "shufflevector") == 0) {
        AudStrVec parts;
        aud_sv_init(&parts);
        aud_split_top_commas(p, &parts);
        unsigned vn = 0u, vw = 0u, vn2 = 0u, vw2 = 0u, mn = 0u, mw = 0u;
        const char *a0 = NULL, *a1 = NULL, *a2 = NULL;
        bool ok = parts.len == 3u &&
                  parse_vec_ty(parts.items[0], &vn, &vw, &a0) &&
                  parse_vec_ty(parts.items[1], &vn2, &vw2, &a1) &&
                  parse_vec_ty(parts.items[2], &mn, &mw, &a2) &&
                  vn == vn2 && vw == vw2;
        Z3_ast l0[64] = {0}, l1[64] = {0}, out_l[64] = {0};
        if (ok) {
            ok = eval_llvm_vec_operand(z, env, a0, vn, vw, l0, out_err) &&
                 eval_llvm_vec_operand(z, env, a1, vn, vw, l1, out_err);
        }
        if (ok) {
            skip_ws(&a2);
            if (aud_starts_with(a2, "zeroinitializer")) {
                for (unsigned i = 0u; i < mn; i++) out_l[i] = l0[0];
            } else if (*a2 == '<') {
                const char *gt = strchr(a2 + 1, '>');
                if (!gt) ok = false;
                else {
                    char *inner = aud_xstrndup(a2 + 1, (size_t)(gt - (a2 + 1)));
                    AudStrVec idxs;
                    aud_sv_init(&idxs);
                    aud_split_top_commas(inner, &idxs);
                    free(inner);
                    if (idxs.len != (size_t)mn) ok = false;
                    for (size_t i = 0u; i < idxs.len && ok; i++) {
                        const char *ip = idxs.items[i];
                        unsigned iw = 0u;
                        const char *ia = NULL;
                        if (!parse_int_ty(ip, &iw, &ia)) { ok = false; break; }
                        skip_ws(&ia);
                        if (aud_starts_with(ia, "poison") || aud_starts_with(ia, "undef")) {
                            out_l[i] = l0[0];
                        } else {
                            unsigned long sel = strtoul(ia, NULL, 10);
                            out_l[i] = (sel < (unsigned long)vn) ? l0[sel] : l1[sel % (unsigned long)vn];
                        }
                    }
                    aud_sv_free(&idxs);
                }
            } else {
                ok = false;
            }
        }
        aud_sv_free(&parts);
        if (!ok) {
            if (out_err && !*out_err) *out_err = aud_fmt("unsupported shufflevector `%s`", inst);
            return false;
        }
        RefVal *prev = aud_map_get(env, dst);
        aud_map_set(env, dst, ref_vec_new(out_l, mn, vw));
        ref_val_free(prev);
        return true;
    }

    /* Binary arithmetic & bitwise ops (scalar or vector) */
    if (strcmp(op, "add") == 0 || strcmp(op, "sub") == 0 || strcmp(op, "mul") == 0 ||
        strcmp(op, "udiv") == 0 || strcmp(op, "sdiv") == 0 || strcmp(op, "urem") == 0 || strcmp(op, "srem") == 0 ||
        strcmp(op, "shl") == 0 || strcmp(op, "lshr") == 0 || strcmp(op, "ashr") == 0 ||
        strcmp(op, "and") == 0 || strcmp(op, "or") == 0 || strcmp(op, "xor") == 0) {
        skip_llvm_attrs_and_mods(&p);
        unsigned vn = 0u, w = 0u;
        const char *after = NULL;
        if (parse_vec_ty(p, &vn, &w, &after)) {
            AudStrVec parts;
            aud_sv_init(&parts);
            aud_split_top_commas(after, &parts);
            Z3_ast l0[64] = {0}, l1[64] = {0}, out_l[64] = {0};
            bool ok = parts.len == 2u &&
                      eval_llvm_vec_operand(z, env, parts.items[0], vn, w, l0, out_err) &&
                      eval_llvm_vec_operand(z, env, parts.items[1], vn, w, l1, out_err);
            aud_sv_free(&parts);
            if (!ok) return false;
            for (unsigned i = 0u; i < vn; i++) out_l[i] = apply_bv_binop(c, op, l0[i], l1[i]);
            RefVal *prev = aud_map_get(env, dst);
            aud_map_set(env, dst, ref_vec_new(out_l, vn, w));
            ref_val_free(prev);
            return true;
        }
        if (!parse_int_ty(p, &w, &after)) {
            if (out_err && !*out_err) *out_err = aud_fmt("unsupported non-int binop `%s`", inst);
            return false;
        }
        p = after;
        skip_ws(&p);
        const char *comma = strchr(p, ',');
        if (!comma) {
            if (out_err && !*out_err) *out_err = aud_fmt("malformed binop `%s`", inst);
            return false;
        }
        Z3_ast lhs = NULL, rhs = NULL;
        if (!eval_llvm_operand(z, env, p, w, &lhs, out_err)) return false;
        if (!eval_llvm_operand(z, env, comma + 1, w, &rhs, out_err)) return false;

        Z3_ast res = apply_bv_binop(c, op, lhs, rhs);

        RefVal *prev = aud_map_get(env, dst);
        aud_map_set(env, dst, ref_val_new(res, w, false, false));
        ref_val_free(prev);
        return true;
    }

    /* icmp */
    if (strcmp(op, "icmp") == 0) {
        skip_llvm_attrs_and_mods(&p);
        char pred[32];
        if (!parse_word(&p, pred, sizeof(pred))) {
            if (out_err && !*out_err) *out_err = aud_fmt("malformed icmp `%s`", inst);
            return false;
        }
        if (strcmp(pred, "samesign") == 0) {
            if (!parse_word(&p, pred, sizeof(pred))) return false;
        }
        unsigned w = 0u;
        const char *after = NULL;
        if (!parse_int_ty(p, &w, &after)) {
            if (out_err && !*out_err) *out_err = aud_fmt("unsupported non-int icmp `%s`", inst);
            return false;
        }
        p = after;
        const char *comma = strchr(p, ',');
        if (!comma) return false;
        Z3_ast lhs = NULL, rhs = NULL;
        if (!eval_llvm_operand(z, env, p, w, &lhs, out_err)) return false;
        if (!eval_llvm_operand(z, env, comma + 1, w, &rhs, out_err)) return false;

        Z3_ast cond = NULL;
        if (strcmp(pred, "eq") == 0) cond = Z3_mk_eq(c, lhs, rhs);
        else if (strcmp(pred, "ne") == 0) cond = Z3_mk_not(c, Z3_mk_eq(c, lhs, rhs));
        else if (strcmp(pred, "ugt") == 0) cond = Z3_mk_bvugt(c, lhs, rhs);
        else if (strcmp(pred, "uge") == 0) cond = Z3_mk_bvuge(c, lhs, rhs);
        else if (strcmp(pred, "ult") == 0) cond = Z3_mk_bvult(c, lhs, rhs);
        else if (strcmp(pred, "ule") == 0) cond = Z3_mk_bvule(c, lhs, rhs);
        else if (strcmp(pred, "sgt") == 0) cond = Z3_mk_bvsgt(c, lhs, rhs);
        else if (strcmp(pred, "sge") == 0) cond = Z3_mk_bvsge(c, lhs, rhs);
        else if (strcmp(pred, "slt") == 0) cond = Z3_mk_bvslt(c, lhs, rhs);
        else if (strcmp(pred, "sle") == 0) cond = Z3_mk_bvsle(c, lhs, rhs);
        else {
            if (out_err && !*out_err) *out_err = aud_fmt("unsupported icmp predicate `%s`", pred);
            return false;
        }
        RefVal *prev = aud_map_get(env, dst);
        aud_map_set(env, dst, ref_val_new(bool_to_bv1(z, cond), 1u, false, true));
        ref_val_free(prev);
        return true;
    }

    /* Casts: zext, sext, trunc, bitcast (scalar or vector) */
    if (strcmp(op, "zext") == 0 || strcmp(op, "sext") == 0 ||
        strcmp(op, "trunc") == 0 || strcmp(op, "bitcast") == 0) {
        skip_llvm_attrs_and_mods(&p);
        unsigned svn = 0u, sw = 0u, dvn = 0u, dw = 0u;
        const char *after = NULL;
        if (parse_vec_ty(p, &svn, &sw, &after)) {
            Z3_ast sl[64] = {0}, dl[64] = {0};
            if (!eval_llvm_vec_operand(z, env, after, svn, sw, sl, out_err)) return false;
            const char *to = strstr(after, " to ");
            if (!to || !parse_vec_ty(to + 4, &dvn, &dw, NULL) || dvn != svn) {
                if (out_err && !*out_err) *out_err = aud_fmt("malformed vector cast `%s`", inst);
                return false;
            }
            for (unsigned i = 0u; i < svn; i++) {
                if (strcmp(op, "zext") == 0) dl[i] = bv_cast(z, sl[i], sw, dw, false);
                else if (strcmp(op, "sext") == 0) dl[i] = bv_cast(z, sl[i], sw, dw, true);
                else if (strcmp(op, "trunc") == 0) dl[i] = bv_cast(z, sl[i], sw, dw, false);
                else dl[i] = sl[i];
            }
            RefVal *prev = aud_map_get(env, dst);
            aud_map_set(env, dst, ref_vec_new(dl, dvn, dw));
            ref_val_free(prev);
            return true;
        }
        if (!parse_int_ty(p, &sw, &after)) {
            if (out_err && !*out_err) *out_err = aud_fmt("unsupported cast `%s`", inst);
            return false;
        }
        p = after;
        skip_ws(&p);
        Z3_ast src = NULL;
        if (!eval_llvm_operand(z, env, p, sw, &src, out_err)) return false;
        const char *to = strstr(p, " to ");
        if (!to || !parse_int_ty(to + 4, &dw, NULL)) {
            if (out_err && !*out_err) *out_err = aud_fmt("malformed cast target `%s`", inst);
            return false;
        }
        Z3_ast res = src;
        if (strcmp(op, "zext") == 0) res = bv_cast(z, src, sw, dw, false);
        else if (strcmp(op, "sext") == 0) res = bv_cast(z, src, sw, dw, true);
        else if (strcmp(op, "trunc") == 0) res = bv_cast(z, src, sw, dw, false);
        RefVal *prev = aud_map_get(env, dst);
        aud_map_set(env, dst, ref_val_new(res, dw, false, false));
        ref_val_free(prev);
        return true;
    }

    /* select */
    if (strcmp(op, "select") == 0) {
        skip_llvm_attrs_and_mods(&p);
        AudStrVec parts;
        aud_sv_init(&parts);
        aud_split_top_commas(p, &parts);
        if (parts.len != 3u) {
            aud_sv_free(&parts);
            if (out_err && !*out_err) *out_err = aud_fmt("malformed select `%s`", inst);
            return false;
        }
        const char *p0 = parts.items[0];
        const char *p1 = parts.items[1];
        const char *p2 = parts.items[2];
        unsigned cw = 0u, vw = 0u, fw = 0u;
        const char *a0 = NULL, *a1 = NULL, *a2 = NULL;
        bool ok = parse_int_ty(p0, &cw, &a0) && cw == 1u &&
                  parse_int_ty(p1, &vw, &a1) &&
                  parse_int_ty(p2, &fw, &a2) && vw == fw;
        Z3_ast cond = NULL, tv = NULL, fv = NULL;
        if (ok) {
            ok = eval_llvm_operand(z, env, a0, 1u, &cond, out_err) &&
                 eval_llvm_operand(z, env, a1, vw, &tv, out_err) &&
                 eval_llvm_operand(z, env, a2, fw, &fv, out_err);
        }
        aud_sv_free(&parts);
        if (!ok) {
            if (out_err && !*out_err) *out_err = aud_fmt("unsupported select `%s`", inst);
            return false;
        }
        Z3_ast res = Z3_mk_ite(c, bv_to_bool(z, cond, 1u), tv, fv);
        RefVal *prev = aud_map_get(env, dst);
        aud_map_set(env, dst, ref_val_new(res, vw, false, vw == 1u));
        ref_val_free(prev);
        return true;
    }

    /* freeze */
    if (strcmp(op, "freeze") == 0) {
        unsigned w = 0u;
        const char *after = NULL;
        if (!parse_int_ty(p, &w, &after)) return false;
        Z3_ast val = NULL;
        if (!eval_llvm_operand(z, env, after, w, &val, out_err)) return false;
        RefVal *prev = aud_map_get(env, dst);
        aud_map_set(env, dst, ref_val_new(val, w, false, false));
        ref_val_free(prev);
        return true;
    }

    /* extractvalue { iW, i1 } %pair, 0|1 */
    if (strcmp(op, "extractvalue") == 0) {
        const char *pct = strchr(p, '%');
        if (!pct) {
            if (out_err && !*out_err) *out_err = aud_fmt("unsupported extractvalue `%s`", inst);
            return false;
        }
        char src_tok[128];
        size_t slen = read_ir_token(pct, src_tok, sizeof(src_tok));
        const char *comma = strchr(pct + slen, ',');
        RefVal *rv = aud_map_get(env, src_tok);
        if (!rv || !rv->is_pair || !comma) {
            if (out_err && !*out_err) *out_err = aud_fmt("unsupported extractvalue source `%s`", inst);
            return false;
        }
        long idx = strtol(comma + 1, NULL, 10);
        RefVal *prev = aud_map_get(env, dst);
        if (idx == 0) aud_map_set(env, dst, ref_val_new(rv->ast, rv->bits, false, false));
        else if (idx == 1) aud_map_set(env, dst, ref_val_new(rv->pair_ovf, 1u, false, true));
        else {
            if (out_err && !*out_err) *out_err = aud_fmt("unsupported extractvalue index %ld", idx);
            return false;
        }
        ref_val_free(prev);
        return true;
    }

    /* call @llvm.* intrinsic */
    if (strcmp(op, "call") == 0) {
        skip_llvm_attrs_and_mods(&p);
        bool is_pair = false;
        unsigned rw = 0u;
        skip_ws(&p);
        if (*p == '{') {
            is_pair = true;
            const char *cb = strchr(p, '}');
            if (!cb) return false;
            parse_int_ty(p + 1, &rw, NULL);
            p = cb + 1;
        } else {
            const char *after = NULL;
            if (!parse_int_ty(p, &rw, &after)) {
                if (out_err && !*out_err) *out_err = aud_fmt("unsupported call return type `%s`", inst);
                return false;
            }
            p = after;
        }
        const char *at = strchr(p, '@');
        if (!at) return false;
        char callee[128];
        size_t clen = read_ir_token(at + 1, callee, sizeof(callee));
        const char *opn = at + 1 + clen;
        if (*opn != '(') return false;
        AudStr raw_args;
        if (!aud_extract_balanced_parens(opn, 0u, &raw_args, NULL)) {
            aud_sb_free(&raw_args);
            return false;
        }
        AudStrVec arg_strs;
        aud_sv_init(&arg_strs);
        if (raw_args.len > 0u) aud_split_top_commas(raw_args.data, &arg_strs);
        aud_sb_free(&raw_args);

        RefVal *rv = NULL;
        bool ok = encode_llvm_intrinsic(z, env, callee, &arg_strs, is_pair, rw, &rv, out_err);
        aud_sv_free(&arg_strs);
        if (!ok) return false;
        RefVal *prev = aud_map_get(env, dst);
        aud_map_set(env, dst, rv);
        ref_val_free(prev);
        return true;
    }

    if (out_err && !*out_err) *out_err = aud_fmt("unsupported LLVM instruction `%s`", inst);
    return false;
}

typedef struct {
    size_t from_bi;
    size_t to_bi;
    Z3_ast cond;
} CfgEdgeCond;

static void add_edge_cond(AudZ3 *z, CfgEdgeCond **edges, size_t *nedges,
                          size_t from_bi, size_t to_bi, Z3_ast cond) {
    for (size_t i = 0u; i < *nedges; i++) {
        if ((*edges)[i].from_bi == from_bi && (*edges)[i].to_bi == to_bi) {
            Z3_ast pair[2] = { (*edges)[i].cond, cond };
            (*edges)[i].cond = Z3_mk_or(z->ctx, 2u, pair);
            return;
        }
    }
    CfgEdgeCond e = { .from_bi = from_bi, .to_bi = to_bi, .cond = cond };
    AUD_APPEND(*edges, *nedges, e);
}

static bool has_cfg_cycle(const AudLlvmFunc *fn, const size_t *rpo, size_t rpo_len) {
    if (fn->nblocks == 0u) return false;
    size_t *pos = aud_xmalloc(fn->nblocks * sizeof(size_t));
    for (size_t i = 0u; i < fn->nblocks; i++) pos[i] = SIZE_MAX;
    for (size_t i = 0u; i < rpo_len; i++) pos[rpo[i]] = i;
    bool cyc = false;
    for (size_t bi = 0u; bi < fn->nblocks && !cyc; bi++) {
        if (pos[bi] == SIZE_MAX) continue;
        const AudLlvmBlock *blk = &fn->blocks[bi];
        for (size_t si = 0u; si < blk->succs.len; si++) {
            uintptr_t idx1 = (uintptr_t)aud_map_get(&fn->block_idx, blk->succs.items[si]);
            if (idx1 == 0u) continue;
            size_t succ = (size_t)(idx1 - 1u);
            if (pos[succ] != SIZE_MAX && pos[succ] <= pos[bi]) {
                cyc = true;
                break;
            }
        }
    }
    free(pos);
    return cyc;
}

static bool encode_phi_for_block(AudZ3 *z, const AudLlvmFunc *fn, const AudLlvmBlock *blk,
                                 const CfgEdgeCond *edges, size_t nedges, size_t cur_bi,
                                 AudMap *env, char **out_err) {
    for (size_t ii = 0u; ii < blk->insts.len; ii++) {
        const char *p = blk->insts.items[ii];
        skip_ws(&p);
        if (*p != '%') break;
        char dst[128];
        size_t dlen = read_ir_token(p, dst, sizeof(dst));
        p += dlen;
        skip_ws(&p);
        if (*p != '=') break;
        p++;
        skip_ws(&p);
        char op[32];
        const char *save = p;
        if (!parse_word(&p, op, sizeof(op)) || strcmp(op, "phi") != 0) {
            (void)save;
            break;
        }
        unsigned w = 0u;
        const char *after = NULL;
        if (!parse_int_ty(p, &w, &after)) {
            if (out_err && !*out_err) *out_err = aud_fmt("unsupported non-int phi `%s`", blk->insts.items[ii]);
            return false;
        }
        p = after;

        Z3_ast acc = NULL;
        bool has_any = false;
        while ((p = strchr(p, '[')) != NULL) {
            p++;
            skip_ws(&p);
            const char *cm = strchr(p, ',');
            const char *cb = strchr(p, ']');
            if (!cm || !cb || cm > cb) break;
            Z3_ast val = NULL;
            if (!eval_llvm_operand(z, env, p, w, &val, out_err)) return false;
            const char *lp = strchr(cm + 1, '%');
            if (!lp || lp > cb) break;
            char lbl[128];
            read_ir_token(lp + 1, lbl, sizeof(lbl));
            uintptr_t pred1 = (uintptr_t)aud_map_get(&fn->block_idx, lbl);
            Z3_ast econd = Z3_mk_false(z->ctx);
            if (pred1 > 0u) {
                size_t pbi = (size_t)(pred1 - 1u);
                for (size_t ei = 0u; ei < nedges; ei++) {
                    if (edges[ei].from_bi == pbi && edges[ei].to_bi == cur_bi) {
                        econd = edges[ei].cond;
                        break;
                    }
                }
            }
            if (!has_any) {
                acc = val;
                has_any = true;
            } else {
                acc = Z3_mk_ite(z->ctx, econd, val, acc);
            }
            p = cb + 1;
        }
        if (!has_any) {
            if (out_err && !*out_err) *out_err = aud_fmt("empty phi `%s`", blk->insts.items[ii]);
            return false;
        }
        RefVal *prev = aud_map_get(env, dst);
        aud_map_set(env, dst, ref_val_new(acc, w, false, w == 1u));
        ref_val_free(prev);
    }
    return true;
}

static bool encode_terminator(AudZ3 *z, const AudLlvmFunc *fn, size_t bi,
                              Z3_ast bpath, AudMap *env, unsigned ret_bits,
                              CfgEdgeCond **edges, size_t *nedges,
                              Z3_ast *ret_conds, Z3_ast *ret_vals, size_t *nrets,
                              char **out_err) {
    const AudLlvmBlock *blk = &fn->blocks[bi];
    if (blk->insts.len == 0u) return true;
    const char *term = blk->insts.items[blk->insts.len - 1u];
    skip_ws(&term);

    if (aud_starts_with(term, "ret ")) {
        const char *p = term + 4;
        unsigned w = 0u;
        const char *after = NULL;
        if (!parse_int_ty(p, &w, &after)) {
            if (out_err && !*out_err) *out_err = aud_fmt("unsupported return `%s`", term);
            return false;
        }
        Z3_ast rv = NULL;
        if (!eval_llvm_operand(z, env, after, ret_bits, &rv, out_err)) return false;
        ret_conds[*nrets] = bpath;
        ret_vals[*nrets] = rv;
        (*nrets)++;
        return true;
    }
    if (aud_starts_with(term, "br label %")) {
        char lbl[128];
        read_ir_token(term + 10, lbl, sizeof(lbl));
        uintptr_t idx1 = (uintptr_t)aud_map_get(&fn->block_idx, lbl);
        if (idx1 > 0u) add_edge_cond(z, edges, nedges, bi, (size_t)(idx1 - 1u), bpath);
        return true;
    }
    if (aud_starts_with(term, "br i1 ")) {
        Z3_ast cv = NULL;
        if (!eval_llvm_operand(z, env, term + 6, 1u, &cv, out_err)) return false;
        Z3_ast cbool = bv_to_bool(z, cv, 1u);
        const char *l1 = strstr(term, "label %");
        if (!l1) return false;
        char tlbl[128], flbl[128];
        read_ir_token(l1 + 7, tlbl, sizeof(tlbl));
        const char *l2 = strstr(l1 + 7, "label %");
        if (!l2) return false;
        read_ir_token(l2 + 7, flbl, sizeof(flbl));
        uintptr_t ti1 = (uintptr_t)aud_map_get(&fn->block_idx, tlbl);
        uintptr_t fi1 = (uintptr_t)aud_map_get(&fn->block_idx, flbl);
        if (ti1 > 0u) {
            Z3_ast tc[2] = { bpath, cbool };
            add_edge_cond(z, edges, nedges, bi, (size_t)(ti1 - 1u), Z3_mk_and(z->ctx, 2u, tc));
        }
        if (fi1 > 0u) {
            Z3_ast fc[2] = { bpath, Z3_mk_not(z->ctx, cbool) };
            add_edge_cond(z, edges, nedges, bi, (size_t)(fi1 - 1u), Z3_mk_and(z->ctx, 2u, fc));
        }
        return true;
    }
    if (aud_starts_with(term, "switch ")) {
        const char *p = term + 7;
        unsigned sw = 0u;
        const char *after = NULL;
        if (!parse_int_ty(p, &sw, &after)) return false;
        Z3_ast sval = NULL;
        if (!eval_llvm_operand(z, env, after, sw, &sval, out_err)) return false;
        const char *dl = strstr(after, "label %");
        if (!dl) return false;
        char def_lbl[128];
        read_ir_token(dl + 7, def_lbl, sizeof(def_lbl));
        Z3_ast not_matched = Z3_mk_true(z->ctx);
        const char *lb = strchr(dl, '[');
        const char *rb = lb ? strchr(lb, ']') : NULL;
        if (lb && rb) {
            const char *cp = lb + 1;
            while (cp < rb) {
                unsigned cw = 0u;
                const char *ca = NULL;
                if (!parse_int_ty(cp, &cw, &ca)) break;
                Z3_ast kval = NULL;
                if (!eval_llvm_operand(z, env, ca, sw, &kval, out_err)) return false;
                const char *cl = strstr(ca, "label %");
                if (!cl || cl >= rb) break;
                char clbl[128];
                read_ir_token(cl + 7, clbl, sizeof(clbl));
                Z3_ast eq = Z3_mk_eq(z->ctx, sval, kval);
                Z3_ast ec[2] = { bpath, eq };
                uintptr_t ci1 = (uintptr_t)aud_map_get(&fn->block_idx, clbl);
                if (ci1 > 0u) add_edge_cond(z, edges, nedges, bi, (size_t)(ci1 - 1u), Z3_mk_and(z->ctx, 2u, ec));
                Z3_ast nm[2] = { not_matched, Z3_mk_not(z->ctx, eq) };
                not_matched = Z3_mk_and(z->ctx, 2u, nm);
                cp = cl + 7 + strlen(clbl);
            }
        }
        uintptr_t di1 = (uintptr_t)aud_map_get(&fn->block_idx, def_lbl);
        if (di1 > 0u) {
            Z3_ast dc[2] = { bpath, not_matched };
            add_edge_cond(z, edges, nedges, bi, (size_t)(di1 - 1u), Z3_mk_and(z->ctx, 2u, dc));
        }
        return true;
    }
    return true; /* unreachable */
}

/* Bounded recursive symbolic execution for CFGs with loops. */
typedef struct {
    AudZ3 *z;
    const AudLlvmFunc *fn;
    unsigned ret_bits;
    unsigned max_steps;
    bool hit_bound;
    Z3_ast *ret_conds;
    Z3_ast *ret_vals;
    size_t nrets;
    size_t cap_rets;
} LoopEncCtx;

static void record_ret(LoopEncCtx *lx, Z3_ast cond, Z3_ast val) {
    if (lx->nrets >= lx->cap_rets) {
        size_t nc = lx->cap_rets ? lx->cap_rets * 2u : 16u;
        lx->ret_conds = aud_xrealloc(lx->ret_conds, nc * sizeof(Z3_ast));
        lx->ret_vals = aud_xrealloc(lx->ret_vals, nc * sizeof(Z3_ast));
        lx->cap_rets = nc;
    }
    lx->ret_conds[lx->nrets] = cond;
    lx->ret_vals[lx->nrets] = val;
    lx->nrets++;
}

static bool encode_env_clone(const AudMap *src, AudMap *dst) {
    aud_map_init(dst);
    for (size_t i = 0u; i < src->cap; i++) {
        if (src->slots[i].state != 1u) continue;
        RefVal *ov = (RefVal *)src->slots[i].val;
        RefVal *nv = aud_xmalloc(sizeof(RefVal));
        *nv = *ov;
        if (ov->vec_len > 0u && ov->lanes) {
            nv->lanes = aud_xmalloc(ov->vec_len * sizeof(Z3_ast));
            memcpy(nv->lanes, ov->lanes, ov->vec_len * sizeof(Z3_ast));
        } else {
            nv->lanes = NULL;
        }
        aud_map_set(dst, src->slots[i].key, nv);
    }
    return true;
}

static bool encode_loop_path(LoopEncCtx *lx, size_t bi, size_t prev_bi,
                             Z3_ast path, unsigned depth, const AudMap *in_env,
                             char **out_err) {
    if (depth >= lx->max_steps) {
        lx->hit_bound = true;
        return true;
    }
    AudMap env;
    encode_env_clone(in_env, &env);
    const AudLlvmBlock *blk = &lx->fn->blocks[bi];

    /* Evaluate phis directly from prev_bi. */
    for (size_t ii = 0u; ii < blk->insts.len; ii++) {
        const char *p = blk->insts.items[ii];
        skip_ws(&p);
        if (*p != '%') break;
        char dst[128];
        size_t dlen = read_ir_token(p, dst, sizeof(dst));
        p += dlen;
        skip_ws(&p);
        if (*p != '=') break;
        p++;
        skip_ws(&p);
        char op[32];
        if (!parse_word(&p, op, sizeof(op)) || strcmp(op, "phi") != 0) break;
        unsigned w = 0u;
        const char *after = NULL;
        if (!parse_int_ty(p, &w, &after)) {
            aud_map_free(&env, ref_val_free);
            return false;
        }
        p = after;
        const char *plbl = (prev_bi < lx->fn->nblocks) ? lx->fn->blocks[prev_bi].label : "";
        Z3_ast chosen = NULL;
        while ((p = strchr(p, '[')) != NULL) {
            p++;
            const char *cm = strchr(p, ',');
            const char *cb = strchr(p, ']');
            if (!cm || !cb || cm > cb) break;
            const char *lp = strchr(cm + 1, '%');
            if (!lp || lp > cb) break;
            char lbl[128];
            read_ir_token(lp + 1, lbl, sizeof(lbl));
            if (strcmp(lbl, plbl) == 0) {
                if (!eval_llvm_operand(lx->z, in_env, p, w, &chosen, out_err)) {
                    aud_map_free(&env, ref_val_free);
                    return false;
                }
                break;
            }
            p = cb + 1;
        }
        if (!chosen) {
            aud_map_free(&env, ref_val_free);
            if (out_err && !*out_err) *out_err = aud_fmt("phi missing incoming edge from %%%s", plbl);
            return false;
        }
        RefVal *prev = aud_map_get(&env, dst);
        aud_map_set(&env, dst, ref_val_new(chosen, w, false, w == 1u));
        ref_val_free(prev);
    }

    for (size_t ii = 0u; ii < blk->insts.len; ii++) {
        if (!encode_llvm_inst(lx->z, &env, blk->insts.items[ii], out_err)) {
            aud_map_free(&env, ref_val_free);
            return false;
        }
    }

    if (blk->insts.len == 0u) { aud_map_free(&env, ref_val_free); return true; }
    const char *term = blk->insts.items[blk->insts.len - 1u];
    skip_ws(&term);

    bool ok = true;
    if (aud_starts_with(term, "ret ")) {
        const char *p = term + 4;
        unsigned w = 0u;
        const char *after = NULL;
        Z3_ast rv = NULL;
        if (!parse_int_ty(p, &w, &after) || !eval_llvm_operand(lx->z, &env, after, lx->ret_bits, &rv, out_err)) {
            ok = false;
        } else {
            record_ret(lx, path, rv);
        }
    } else if (aud_starts_with(term, "br label %")) {
        char lbl[128];
        read_ir_token(term + 10, lbl, sizeof(lbl));
        uintptr_t idx1 = (uintptr_t)aud_map_get(&lx->fn->block_idx, lbl);
        if (idx1 > 0u) ok = encode_loop_path(lx, (size_t)(idx1 - 1u), bi, path, depth + 1u, &env, out_err);
    } else if (aud_starts_with(term, "br i1 ")) {
        Z3_ast cv = NULL;
        if (!eval_llvm_operand(lx->z, &env, term + 6, 1u, &cv, out_err)) ok = false;
        else {
            Z3_ast cbool = bv_to_bool(lx->z, cv, 1u);
            const char *l1 = strstr(term, "label %");
            const char *l2 = l1 ? strstr(l1 + 7, "label %") : NULL;
            if (!l1 || !l2) ok = false;
            else {
                char tl[128], fl[128];
                read_ir_token(l1 + 7, tl, sizeof(tl));
                read_ir_token(l2 + 7, fl, sizeof(fl));
                uintptr_t ti1 = (uintptr_t)aud_map_get(&lx->fn->block_idx, tl);
                uintptr_t fi1 = (uintptr_t)aud_map_get(&lx->fn->block_idx, fl);
                if (ti1 > 0u) {
                    Z3_ast tc[2] = { path, cbool };
                    ok = encode_loop_path(lx, (size_t)(ti1 - 1u), bi, Z3_mk_and(lx->z->ctx, 2u, tc), depth + 1u, &env, out_err);
                }
                if (ok && fi1 > 0u) {
                    Z3_ast fc[2] = { path, Z3_mk_not(lx->z->ctx, cbool) };
                    ok = encode_loop_path(lx, (size_t)(fi1 - 1u), bi, Z3_mk_and(lx->z->ctx, 2u, fc), depth + 1u, &env, out_err);
                }
            }
        }
    }
    aud_map_free(&env, ref_val_free);
    return ok;
}

static bool encode_llvm_func(AudZ3 *z, const AudLlvmFunc *fn,
                             const Z3_ast *param_asts, const unsigned *param_bits,
                             unsigned ret_bits, unsigned unroll_bound,
                             Z3_ast *out_ret, bool *out_bounded, char **out_err) {
    *out_bounded = false;
    if (fn->nblocks == 0u) {
        if (out_err && !*out_err) *out_err = aud_xstrdup("LLVM function has no basic blocks");
        return false;
    }

    AudMap env;
    aud_map_init(&env);
    for (size_t i = 0u; i < fn->nparams; i++) {
        aud_map_set(&env, fn->params[i].reg, ref_val_new(param_asts[i], param_bits[i], false, param_bits[i] == 1u));
    }

    size_t *rpo = aud_xmalloc(fn->nblocks * sizeof(size_t));
    size_t rpo_len = 0u;
    aud_rpo_order(fn, rpo, &rpo_len);
    bool cyclic = has_cfg_cycle(fn, rpo, rpo_len);

    if (cyclic) {
        LoopEncCtx lx = {
            .z = z, .fn = fn, .ret_bits = ret_bits,
            .max_steps = unroll_bound ? unroll_bound * 4u : 64u,
            .hit_bound = false, .ret_conds = NULL, .ret_vals = NULL,
            .nrets = 0u, .cap_rets = 0u
        };
        bool ok = encode_loop_path(&lx, 0u, SIZE_MAX, Z3_mk_true(z->ctx), 0u, &env, out_err);
        *out_bounded = lx.hit_bound;
        if (ok && lx.nrets == 0u) {
            if (out_err && !*out_err) *out_err = aud_xstrdup("no return path found within loop unroll bound");
            ok = false;
        }
        if (ok) {
            Z3_ast acc = lx.ret_vals[lx.nrets - 1u];
            for (size_t i = lx.nrets - 1u; i > 0u; i--) {
                acc = Z3_mk_ite(z->ctx, lx.ret_conds[i - 1u], lx.ret_vals[i - 1u], acc);
            }
            *out_ret = acc;
        }
        free(lx.ret_conds);
        free(lx.ret_vals);
        free(rpo);
        aud_map_free(&env, ref_val_free);
        return ok;
    }

    CfgEdgeCond *edges = NULL;
    size_t nedges = 0u;
    Z3_ast *ret_conds = aud_xcalloc(fn->nblocks ? fn->nblocks : 1u, sizeof(Z3_ast));
    Z3_ast *ret_vals = aud_xcalloc(fn->nblocks ? fn->nblocks : 1u, sizeof(Z3_ast));
    size_t nrets = 0u;
    bool ok = true;

    for (size_t ri = 0u; ri < rpo_len && ok; ri++) {
        size_t bi = rpo[ri];
        Z3_ast bpath = Z3_mk_false(z->ctx);
        if (bi == 0u) {
            bpath = Z3_mk_true(z->ctx);
        } else {
            bool any = false;
            for (size_t ei = 0u; ei < nedges; ei++) {
                if (edges[ei].to_bi == bi) {
                    if (!any) { bpath = edges[ei].cond; any = true; }
                    else {
                        Z3_ast pair[2] = { bpath, edges[ei].cond };
                        bpath = Z3_mk_or(z->ctx, 2u, pair);
                    }
                }
            }
            if (!any) continue;
        }

        const AudLlvmBlock *blk = &fn->blocks[bi];
        if (!encode_phi_for_block(z, fn, blk, edges, nedges, bi, &env, out_err)) { ok = false; break; }
        for (size_t ii = 0u; ii < blk->insts.len; ii++) {
            if (!encode_llvm_inst(z, &env, blk->insts.items[ii], out_err)) { ok = false; break; }
        }
        if (!ok) break;
        if (!encode_terminator(z, fn, bi, bpath, &env, ret_bits, &edges, &nedges,
                               ret_conds, ret_vals, &nrets, out_err)) {
            ok = false;
            break;
        }
    }

    if (ok && nrets == 0u) {
        if (out_err && !*out_err) *out_err = aud_xstrdup("LLVM function has no reachable return");
        ok = false;
    }
    if (ok) {
        Z3_ast acc = ret_vals[nrets - 1u];
        for (size_t i = nrets - 1u; i > 0u; i--) {
            acc = Z3_mk_ite(z->ctx, ret_conds[i - 1u], ret_vals[i - 1u], acc);
        }
        *out_ret = acc;
    }

    free(ret_conds);
    free(ret_vals);
    free(edges);
    free(rpo);
    aud_map_free(&env, ref_val_free);
    return ok;
}

/* =========================================================================
 * Lightweight Pure-Init Lean 4 def Parser & Z3 QF_BV Encoder
 * ========================================================================= */

typedef struct {
    char *name;
    unsigned bits;
    bool is_signed;
    bool is_bool;
} LeanParam;

typedef enum {
    LT_EOF = 0,
    LT_IDENT,
    LT_NUM,
    LT_LPAREN,
    LT_RPAREN,
    LT_COLON,
    LT_COMMA,
    LT_SEMI,
    LT_ASSIGN,    /* := */
    LT_EQ,        /* == or = */
    LT_NE,        /* != */
    LT_LT,        /* < */
    LT_LE,        /* <= */
    LT_GT,        /* > */
    LT_GE,        /* >= */
    LT_PLUS,      /* + */
    LT_MINUS,     /* - */
    LT_STAR,      /* * */
    LT_SLASH,     /* / */
    LT_PCT,       /* % */
    LT_BAND,      /* &&& */
    LT_BOR,       /* ||| */
    LT_BXOR,      /* ^^^ */
    LT_BNOT,      /* ~~~ or ~ */
    LT_SHL,       /* <<< */
    LT_SHR,       /* >>> */
    LT_LAND,      /* && */
    LT_LOR,       /* || */
    LT_LNOT,      /* ! */
    LT_DOT,       /* . (postfix method access after `)`) */
    LT_NL         /* newline (statement separator for `let`) */
} LeanTokKind;

typedef struct {
    LeanTokKind kind;
    char *text;
    bool is_new_line_before;
} LeanTok;

typedef struct {
    LeanTok *items;
    size_t len;
    size_t pos;
    AudZ3 *z;
    char *err;
} LeanParser;

static void lean_tokens_free(LeanTok *toks, size_t n) {
    for (size_t i = 0u; i < n; i++) free(toks[i].text);
    free(toks);
}

static bool is_lean_id_start(char c) {
    return isalpha((unsigned char)c) || c == '_';
}

static bool is_lean_id_cont(char c) {
    return isalnum((unsigned char)c) || c == '_' || c == '\'' || c == '.';
}

static void push_tok(LeanTok **arr, size_t *len, size_t *cap, LeanTokKind k, const char *s, size_t slen, bool nl) {
    if (*len >= *cap) {
        size_t nc = *cap ? *cap * 2u : 64u;
        *arr = aud_xrealloc(*arr, nc * sizeof(LeanTok));
        *cap = nc;
    }
    (*arr)[*len].kind = k;
    (*arr)[*len].text = aud_xstrndup(s, slen);
    (*arr)[*len].is_new_line_before = nl;
    (*len)++;
}

static LeanTok *lean_lex(const char *src, size_t *out_len) {
    LeanTok *arr = NULL;
    size_t len = 0u, cap = 0u;
    const char *p = src;
    bool saw_nl = false;

    while (*p) {
        if (*p == '\n') {
            saw_nl = true;
            p++;
            continue;
        }
        if (*p == ' ' || *p == '\t' || *p == '\r') { p++; continue; }

        bool nl = saw_nl;
        saw_nl = false;

        /* 3-char operators */
        if (strncmp(p, "&&&", 3) == 0) { push_tok(&arr, &len, &cap, LT_BAND, p, 3, nl); p += 3; continue; }
        if (strncmp(p, "|||", 3) == 0) { push_tok(&arr, &len, &cap, LT_BOR, p, 3, nl); p += 3; continue; }
        if (strncmp(p, "^^^", 3) == 0) { push_tok(&arr, &len, &cap, LT_BXOR, p, 3, nl); p += 3; continue; }
        if (strncmp(p, "~~~", 3) == 0) { push_tok(&arr, &len, &cap, LT_BNOT, p, 3, nl); p += 3; continue; }
        if (strncmp(p, "<<<", 3) == 0) { push_tok(&arr, &len, &cap, LT_SHL, p, 3, nl); p += 3; continue; }
        if (strncmp(p, ">>>", 3) == 0) { push_tok(&arr, &len, &cap, LT_SHR, p, 3, nl); p += 3; continue; }

        /* 2-char operators */
        if (strncmp(p, ":=", 2) == 0) { push_tok(&arr, &len, &cap, LT_ASSIGN, p, 2, nl); p += 2; continue; }
        if (strncmp(p, "==", 2) == 0) { push_tok(&arr, &len, &cap, LT_EQ, p, 2, nl); p += 2; continue; }
        if (strncmp(p, "!=", 2) == 0) { push_tok(&arr, &len, &cap, LT_NE, p, 2, nl); p += 2; continue; }
        if (strncmp(p, "<=", 2) == 0) { push_tok(&arr, &len, &cap, LT_LE, p, 2, nl); p += 2; continue; }
        if (strncmp(p, ">=", 2) == 0) { push_tok(&arr, &len, &cap, LT_GE, p, 2, nl); p += 2; continue; }
        if (strncmp(p, "&&", 2) == 0) { push_tok(&arr, &len, &cap, LT_LAND, p, 2, nl); p += 2; continue; }
        if (strncmp(p, "||", 2) == 0) { push_tok(&arr, &len, &cap, LT_LOR, p, 2, nl); p += 2; continue; }

        /* 1-char tokens */
        char ch = *p;
        if (ch == '(') { push_tok(&arr, &len, &cap, LT_LPAREN, p++, 1, nl); continue; }
        if (ch == ')') { push_tok(&arr, &len, &cap, LT_RPAREN, p++, 1, nl); continue; }
        if (ch == ':') { push_tok(&arr, &len, &cap, LT_COLON, p++, 1, nl); continue; }
        if (ch == ',') { push_tok(&arr, &len, &cap, LT_COMMA, p++, 1, nl); continue; }
        if (ch == ';') { push_tok(&arr, &len, &cap, LT_SEMI, p++, 1, nl); continue; }
        if (ch == '=') { push_tok(&arr, &len, &cap, LT_EQ, p++, 1, nl); continue; }
        if (ch == '<') { push_tok(&arr, &len, &cap, LT_LT, p++, 1, nl); continue; }
        if (ch == '>') { push_tok(&arr, &len, &cap, LT_GT, p++, 1, nl); continue; }
        if (ch == '+') { push_tok(&arr, &len, &cap, LT_PLUS, p++, 1, nl); continue; }
        if (ch == '-') { push_tok(&arr, &len, &cap, LT_MINUS, p++, 1, nl); continue; }
        if (ch == '*') { push_tok(&arr, &len, &cap, LT_STAR, p++, 1, nl); continue; }
        if (ch == '/') { push_tok(&arr, &len, &cap, LT_SLASH, p++, 1, nl); continue; }
        if (ch == '%') { push_tok(&arr, &len, &cap, LT_PCT, p++, 1, nl); continue; }
        if (ch == '~') { push_tok(&arr, &len, &cap, LT_BNOT, p++, 1, nl); continue; }
        if (ch == '!') { push_tok(&arr, &len, &cap, LT_LNOT, p++, 1, nl); continue; }
        if (ch == '.') { push_tok(&arr, &len, &cap, LT_DOT, p++, 1, nl); continue; }

        if (isdigit((unsigned char)ch)) {
            const char *st = p;
            if (p[0] == '0' && (p[1] == 'x' || p[1] == 'X')) {
                p += 2;
                while (isxdigit((unsigned char)*p) || *p == '_') p++;
            } else if (p[0] == '0' && (p[1] == 'b' || p[1] == 'B')) {
                p += 2;
                while (*p == '0' || *p == '1' || *p == '_') p++;
            } else {
                while (isdigit((unsigned char)*p) || *p == '_') p++;
            }
            push_tok(&arr, &len, &cap, LT_NUM, st, (size_t)(p - st), nl);
            continue;
        }

        if (is_lean_id_start(ch)) {
            const char *st = p;
            p++;
            while (*p && is_lean_id_cont(*p)) p++;
            push_tok(&arr, &len, &cap, LT_IDENT, st, (size_t)(p - st), nl);
            continue;
        }

        p++;
    }
    push_tok(&arr, &len, &cap, LT_EOF, "", 0u, saw_nl);
    *out_len = len;
    return arr;
}

static const LeanTok *lp_peek(const LeanParser *lp) {
    return (lp->pos < lp->len) ? &lp->items[lp->pos] : &lp->items[lp->len - 1u];
}

static const LeanTok *lp_next(LeanParser *lp) {
    const LeanTok *t = lp_peek(lp);
    if (lp->pos + 1u < lp->len) lp->pos++;
    return t;
}

static bool lp_is_kw(const LeanParser *lp, const char *kw) {
    const LeanTok *t = lp_peek(lp);
    return t->kind == LT_IDENT && strcmp(t->text, kw) == 0;
}

static bool parse_lean_type(const char *name, unsigned *out_bits, bool *out_signed, bool *out_bool) {
    *out_signed = false;
    *out_bool = false;
    if (strcmp(name, "UInt64") == 0) { *out_bits = 64u; return true; }
    if (strcmp(name, "Int64") == 0)  { *out_bits = 64u; *out_signed = true; return true; }
    if (strcmp(name, "UInt32") == 0) { *out_bits = 32u; return true; }
    if (strcmp(name, "Int32") == 0)  { *out_bits = 32u; *out_signed = true; return true; }
    if (strcmp(name, "UInt16") == 0) { *out_bits = 16u; return true; }
    if (strcmp(name, "Int16") == 0)  { *out_bits = 16u; *out_signed = true; return true; }
    if (strcmp(name, "UInt8") == 0)  { *out_bits = 8u; return true; }
    if (strcmp(name, "Int8") == 0)   { *out_bits = 8u; *out_signed = true; return true; }
    if (strcmp(name, "Bool") == 0)   { *out_bits = 1u; *out_bool = true; return true; }
    return false;
}

static bool parse_lean_type_tokens(LeanParser *lp, unsigned *out_bits, bool *out_signed, bool *out_bool) {
    const LeanTok *t = lp_peek(lp);
    if (t->kind != LT_IDENT) return false;
    if (strcmp(t->text, "BitVec") == 0) {
        lp_next(lp);
        const LeanTok *nt = lp_peek(lp);
        if (nt->kind != LT_NUM) return false;
        lp_next(lp);
        unsigned long w = strtoul(nt->text, NULL, 10);
        if (w == 0ul || w > 1024ul) return false;
        *out_bits = (unsigned)w;
        *out_signed = false;
        *out_bool = false;
        return true;
    }
    if (parse_lean_type(t->text, out_bits, out_signed, out_bool)) {
        lp_next(lp);
        return true;
    }
    return false;
}

typedef struct {
    Z3_ast ast;
    unsigned bits;
    bool is_signed;
    bool is_bool;
    bool is_lit;       /* true if untyped integer literal that can adapt to partner's type */
    char *lit_text;    /* raw literal text when is_lit is true (owned) */
} LExpr;

static LExpr le_make(Z3_ast ast, unsigned bits, bool is_signed, bool is_bool) {
    LExpr e = { .ast = ast, .bits = bits, .is_signed = is_signed, .is_bool = is_bool, .is_lit = false, .lit_text = NULL };
    return e;
}

static void le_free(LExpr *e) {
    free(e->lit_text);
    e->lit_text = NULL;
}

static bool le_coerce(LeanParser *lp, LExpr *e, unsigned bits, bool is_signed, bool is_bool) {
    if (is_bool) {
        if (e->is_bool) return true;
        if (e->is_lit) {
            Z3_ast bv = NULL;
            if (!mk_bv_literal(lp->z, e->lit_text, 1u, &bv)) return false;
            le_free(e);
            *e = le_make(Z3_mk_eq(lp->z->ctx, bv, bv_one(lp->z, 1u)), 1u, false, true);
            return true;
        }
        e->ast = bv_to_bool(lp->z, e->ast, e->bits);
        e->bits = 1u; e->is_bool = true; e->is_signed = false;
        return true;
    }
    if (e->is_lit) {
        Z3_ast bv = NULL;
        if (!mk_bv_literal(lp->z, e->lit_text, bits, &bv)) {
            if (!lp->err) lp->err = aud_fmt("invalid integer literal `%s`", e->lit_text);
            return false;
        }
        le_free(e);
        *e = le_make(bv, bits, is_signed, false);
        return true;
    }
    if (e->is_bool) {
        e->ast = bv_cast(lp->z, bool_to_bv1(lp->z, e->ast), 1u, bits, false);
        e->bits = bits; e->is_signed = is_signed; e->is_bool = false;
        return true;
    }
    if (e->bits != bits) {
        e->ast = bv_cast(lp->z, e->ast, e->bits, bits, e->is_signed);
        e->bits = bits;
    }
    e->is_signed = is_signed;
    return true;
}

static bool le_unify_pair(LeanParser *lp, LExpr *a, LExpr *b) {
    if (a->is_lit && !b->is_lit) return le_coerce(lp, a, b->bits, b->is_signed, b->is_bool);
    if (!a->is_lit && b->is_lit) return le_coerce(lp, b, a->bits, a->is_signed, a->is_bool);
    if (a->is_lit && b->is_lit) {
        return le_coerce(lp, a, 64u, true, false) && le_coerce(lp, b, 64u, true, false);
    }
    if (a->is_bool != b->is_bool) {
        if (!lp->err) lp->err = aud_xstrdup("type mismatch between Bool and integer in Lean spec");
        return false;
    }
    if (a->bits != b->bits) {
        unsigned w = (a->bits > b->bits) ? a->bits : b->bits;
        bool sgn = a->is_signed || b->is_signed;
        return le_coerce(lp, a, w, sgn, false) && le_coerce(lp, b, w, sgn, false);
    }
    return true;
}

static bool apply_lean_conv(LeanParser *lp, LExpr *e, const char *method) {
    unsigned dst_w = 0u;
    bool dst_s = false, dst_b = false;
    if (strcmp(method, "toNat") == 0) {
        if (e->is_lit) {
            return le_coerce(lp, e, 64u, false, false);
        }
        if (e->is_bool) {
            return le_coerce(lp, e, 1u, false, false);
        }
        e->is_signed = false;
        e->is_bool = false;
        return true;
    }
    if (strcmp(method, "toUInt64") == 0) { dst_w = 64u; dst_s = false; }
    else if (strcmp(method, "toInt64") == 0) { dst_w = 64u; dst_s = true; }
    else if (strcmp(method, "toUInt32") == 0) { dst_w = 32u; dst_s = false; }
    else if (strcmp(method, "toInt32") == 0) { dst_w = 32u; dst_s = true; }
    else if (strcmp(method, "toUInt16") == 0) { dst_w = 16u; dst_s = false; }
    else if (strcmp(method, "toInt16") == 0) { dst_w = 16u; dst_s = true; }
    else if (strcmp(method, "toUInt8") == 0) { dst_w = 8u; dst_s = false; }
    else if (strcmp(method, "toInt8") == 0) { dst_w = 8u; dst_s = true; }
    else if (strcmp(method, "toBool") == 0) { dst_w = 1u; dst_b = true; }
    else return false;
    return le_coerce(lp, e, dst_w, dst_s, dst_b);
}

static bool apply_lean_postfix_chain(LeanParser *lp, LExpr *cur, const char *chain) {
    const char *mp = chain;
    while (mp && *mp) {
        const char *nd = strchr(mp, '.');
        char *meth = nd ? aud_xstrndup(mp, (size_t)(nd - mp)) : aud_xstrdup(mp);
        bool ok = apply_lean_conv(lp, cur, meth);
        free(meth);
        if (!ok) {
            if (!lp->err) lp->err = aud_fmt("unsupported Lean method in `%s`", chain);
            return false;
        }
        if (!nd) break;
        mp = nd + 1;
    }
    return true;
}

static bool consume_lean_postfixes(LeanParser *lp, LExpr *cur) {
    while (lp_peek(lp)->kind == LT_DOT) {
        lp_next(lp);
        const LeanTok *mt = lp_peek(lp);
        if (mt->kind != LT_IDENT || !mt->text[0]) {
            if (!lp->err) lp->err = aud_xstrdup("expected method name after `.` in Lean spec");
            return false;
        }
        lp_next(lp);
        if (!apply_lean_postfix_chain(lp, cur, mt->text)) return false;
    }
    return true;
}

static bool parse_lean_expr(LeanParser *lp, AudMap *env, unsigned hint_bits, bool hint_signed,
                            bool hint_bool, LExpr *out);

static bool parse_lean_primary(LeanParser *lp, AudMap *env, unsigned hint_bits, bool hint_signed,
                               bool hint_bool, LExpr *out) {
    const LeanTok *t = lp_peek(lp);

    if (t->kind == LT_LPAREN) {
        lp_next(lp);
        LExpr inner = {0};
        if (!parse_lean_expr(lp, env, hint_bits, hint_signed, hint_bool, &inner)) return false;
        if (lp_peek(lp)->kind == LT_COLON) {
            lp_next(lp);
            unsigned tw = 0u; bool ts = false, tb = false;
            if (!parse_lean_type_tokens(lp, &tw, &ts, &tb)) {
                le_free(&inner);
                if (!lp->err) lp->err = aud_xstrdup("invalid type annotation in Lean spec");
                return false;
            }
            if (!le_coerce(lp, &inner, tw, ts, tb)) { le_free(&inner); return false; }
        }
        if (lp_peek(lp)->kind != LT_RPAREN) {
            le_free(&inner);
            if (!lp->err) lp->err = aud_xstrdup("expected `)` in Lean spec");
            return false;
        }
        lp_next(lp);
        *out = inner;
        if (!consume_lean_postfixes(lp, out)) { le_free(out); return false; }
        return true;
    }

    if (t->kind == LT_NUM) {
        lp_next(lp);
        *out = (LExpr){ .ast = NULL, .bits = hint_bits ? hint_bits : 64u, .is_signed = hint_signed,
                        .is_bool = false, .is_lit = true, .lit_text = aud_xstrdup(t->text) };
        return true;
    }

    if (t->kind == LT_IDENT) {
        if (strcmp(t->text, "true") == 0) {
            lp_next(lp);
            *out = le_make(Z3_mk_true(lp->z->ctx), 1u, false, true);
            return true;
        }
        if (strcmp(t->text, "false") == 0) {
            lp_next(lp);
            *out = le_make(Z3_mk_false(lp->z->ctx), 1u, false, true);
            return true;
        }
        /* Handle simple function calls: min a b, max a b, decide c, Int64.ofInt32 x, UInt64.ofUInt32 x, etc. */
        if (strcmp(t->text, "min") == 0 || strcmp(t->text, "max") == 0) {
            bool is_min = (strcmp(t->text, "min") == 0);
            lp_next(lp);
            LExpr a = {0}, b = {0};
            if (!parse_lean_primary(lp, env, hint_bits, hint_signed, false, &a)) return false;
            if (!parse_lean_primary(lp, env, a.bits, a.is_signed, false, &b)) { le_free(&a); return false; }
            if (!le_unify_pair(lp, &a, &b)) { le_free(&a); le_free(&b); return false; }
            Z3_ast cond = a.is_signed
                        ? (is_min ? Z3_mk_bvslt(lp->z->ctx, a.ast, b.ast) : Z3_mk_bvsgt(lp->z->ctx, a.ast, b.ast))
                        : (is_min ? Z3_mk_bvult(lp->z->ctx, a.ast, b.ast) : Z3_mk_bvugt(lp->z->ctx, a.ast, b.ast));
            *out = le_make(Z3_mk_ite(lp->z->ctx, cond, a.ast, b.ast), a.bits, a.is_signed, false);
            return true;
        }
        if (strcmp(t->text, "decide") == 0) {
            lp_next(lp);
            LExpr a = {0};
            if (!parse_lean_primary(lp, env, 1u, false, true, &a)) return false;
            if (!le_coerce(lp, &a, 1u, false, true)) { le_free(&a); return false; }
            *out = a;
            return true;
        }
        if (strcmp(t->text, "BitVec.ofNat") == 0 || strcmp(t->text, "BitVec.ofInt") == 0 ||
            strcmp(t->text, "BitVec.zeroExtend") == 0 || strcmp(t->text, "BitVec.signExtend") == 0) {
            bool is_signed = (strcmp(t->text, "BitVec.ofInt") == 0 ||
                              strcmp(t->text, "BitVec.signExtend") == 0);
            lp_next(lp);
            const LeanTok *wt = lp_peek(lp);
            if (wt->kind != LT_NUM) {
                if (!lp->err) lp->err = aud_xstrdup("expected bit-width literal after BitVec conversion");
                return false;
            }
            unsigned long w = strtoul(wt->text, NULL, 10);
            if (w == 0ul || w > 256ul) {
                if (!lp->err) lp->err = aud_fmt("BitVec width out of range [1, 256]: `%s`", wt->text);
                return false;
            }
            lp_next(lp);
            LExpr a = {0};
            if (!parse_lean_primary(lp, env, (unsigned)w, is_signed, false, &a)) return false;
            if (a.is_lit) {
                if (!le_coerce(lp, &a, (unsigned)w, is_signed, false)) { le_free(&a); return false; }
            } else {
                a.is_signed = is_signed;
                if (!le_coerce(lp, &a, (unsigned)w, is_signed, false)) { le_free(&a); return false; }
            }
            *out = a;
            if (!consume_lean_postfixes(lp, out)) { le_free(out); return false; }
            return true;
        }
        if (strcmp(t->text, "Int64.ofInt32") == 0 || strcmp(t->text, "Int32.toInt64") == 0 ||
            strcmp(t->text, "UInt64.ofUInt32") == 0 || strcmp(t->text, "UInt32.toUInt64") == 0 ||
            strcmp(t->text, "Int64.toInt32") == 0 || strcmp(t->text, "UInt64.toUInt32") == 0 ||
            strcmp(t->text, "Int64.ofUInt64") == 0 || strcmp(t->text, "UInt64.toInt64") == 0 ||
            strcmp(t->text, "UInt64.ofInt64") == 0 || strcmp(t->text, "Int64.toUInt64") == 0 ||
            strcmp(t->text, "Int32.ofUInt32") == 0 || strcmp(t->text, "UInt32.toInt32") == 0 ||
            strcmp(t->text, "UInt32.ofInt32") == 0 || strcmp(t->text, "Int32.toUInt32") == 0 ||
            strcmp(t->text, "Bool.toUInt64") == 0 || strcmp(t->text, "Bool.toUInt32") == 0) {
            const char *fn = lp_next(lp)->text;
            LExpr a = {0};
            if (!parse_lean_primary(lp, env, 0u, false, false, &a)) return false;
            unsigned tw = strstr(fn, "64") ? 64u : 32u;
            bool ts = (strstr(fn, "ofInt64") || strstr(fn, "toInt64") || strstr(fn, "ofInt32") || strstr(fn, "toInt32")) &&
                      !(strstr(fn, "UInt64") && aud_starts_with(fn, "UInt64.of")) &&
                      !(strstr(fn, "toUInt"));
            if (strcmp(fn, "Int64.ofInt32") == 0 || strcmp(fn, "Int32.toInt64") == 0 ||
                strcmp(fn, "Int64.ofUInt64") == 0 || strcmp(fn, "UInt64.toInt64") == 0) { tw = 64u; ts = true; }
            else if (strcmp(fn, "UInt64.ofUInt32") == 0 || strcmp(fn, "UInt32.toUInt64") == 0 ||
                     strcmp(fn, "UInt64.ofInt64") == 0 || strcmp(fn, "Int64.toUInt64") == 0 ||
                     strcmp(fn, "Bool.toUInt64") == 0) { tw = 64u; ts = false; }
            else if (strcmp(fn, "Int64.toInt32") == 0 || strcmp(fn, "Int32.ofUInt32") == 0 ||
                     strcmp(fn, "UInt32.toInt32") == 0) { tw = 32u; ts = true; }
            else { tw = 32u; ts = false; }
            if (!le_coerce(lp, &a, tw, ts, false)) { le_free(&a); return false; }
            *out = a;
            return true;
        }

        /* Look up full identifier, then handle dot-method chains like `a.toInt64` or `a.toUInt32`. */
        lp_next(lp);
        RefVal *rv = aud_map_get(env, t->text);
        if (rv) {
            *out = le_make(rv->ast, rv->bits, rv->is_signed, rv->is_bool);
            return true;
        }
        const char *dot = strchr(t->text, '.');
        if (dot) {
            char *base = aud_xstrndup(t->text, (size_t)(dot - t->text));
            RefVal *brv = aud_map_get(env, base);
            free(base);
            if (brv) {
                LExpr cur = le_make(brv->ast, brv->bits, brv->is_signed, brv->is_bool);
                if (!apply_lean_postfix_chain(lp, &cur, dot + 1)) {
                    le_free(&cur);
                    return false;
                }
                *out = cur;
                if (!consume_lean_postfixes(lp, out)) { le_free(out); return false; }
                return true;
            }
        }
        if (!lp->err) lp->err = aud_fmt("unknown identifier `%s` in Lean spec", t->text);
        return false;
    }

    if (!lp->err) lp->err = aud_fmt("unexpected token `%s` in Lean spec", t->text);
    return false;
}

static bool parse_lean_unary(LeanParser *lp, AudMap *env, unsigned hb, bool hs, bool hbool, LExpr *out) {
    const LeanTok *t = lp_peek(lp);
    if (t->kind == LT_MINUS) {
        lp_next(lp);
        LExpr inner = {0};
        if (!parse_lean_unary(lp, env, hb, hs, false, &inner)) return false;
        if (inner.is_lit) {
            char *neg = aud_fmt("-%s", inner.lit_text);
            le_free(&inner);
            inner.lit_text = neg;
            *out = inner;
            return true;
        }
        *out = le_make(Z3_mk_bvneg(lp->z->ctx, inner.ast), inner.bits, inner.is_signed, false);
        return true;
    }
    if (t->kind == LT_BNOT) {
        lp_next(lp);
        LExpr inner = {0};
        if (!parse_lean_unary(lp, env, hb, hs, false, &inner)) return false;
        if (inner.is_lit && !le_coerce(lp, &inner, hb ? hb : 64u, hs, false)) { le_free(&inner); return false; }
        *out = le_make(Z3_mk_bvnot(lp->z->ctx, inner.ast), inner.bits, inner.is_signed, false);
        return true;
    }
    if (t->kind == LT_LNOT || lp_is_kw(lp, "not")) {
        lp_next(lp);
        LExpr inner = {0};
        if (!parse_lean_unary(lp, env, 1u, false, true, &inner)) return false;
        if (!le_coerce(lp, &inner, 1u, false, true)) { le_free(&inner); return false; }
        *out = le_make(Z3_mk_not(lp->z->ctx, inner.ast), 1u, false, true);
        return true;
    }
    return parse_lean_primary(lp, env, hb, hs, hbool, out);
}

static bool parse_lean_mul(LeanParser *lp, AudMap *env, unsigned hb, bool hs, LExpr *out) {
    if (!parse_lean_unary(lp, env, hb, hs, false, out)) return false;
    while (lp_peek(lp)->kind == LT_STAR || lp_peek(lp)->kind == LT_SLASH || lp_peek(lp)->kind == LT_PCT) {
        LeanTokKind op = lp_next(lp)->kind;
        LExpr rhs = {0};
        if (!parse_lean_unary(lp, env, out->bits, out->is_signed, false, &rhs)) { le_free(out); return false; }
        if (!le_unify_pair(lp, out, &rhs)) { le_free(out); le_free(&rhs); return false; }
        Z3_context c = lp->z->ctx;
        if (op == LT_STAR) {
            out->ast = Z3_mk_bvmul(c, out->ast, rhs.ast);
        } else if (op == LT_SLASH) {
            Z3_ast div = out->is_signed ? Z3_mk_bvsdiv(c, out->ast, rhs.ast) : Z3_mk_bvudiv(c, out->ast, rhs.ast);
            out->ast = Z3_mk_ite(c, Z3_mk_eq(c, rhs.ast, bv_zero(lp->z, out->bits)), bv_zero(lp->z, out->bits), div);
        } else {
            Z3_ast rem = out->is_signed ? Z3_mk_bvsrem(c, out->ast, rhs.ast) : Z3_mk_bvurem(c, out->ast, rhs.ast);
            out->ast = Z3_mk_ite(c, Z3_mk_eq(c, rhs.ast, bv_zero(lp->z, out->bits)), out->ast, rem);
        }
    }
    return true;
}

static bool parse_lean_add(LeanParser *lp, AudMap *env, unsigned hb, bool hs, LExpr *out) {
    if (!parse_lean_mul(lp, env, hb, hs, out)) return false;
    while (lp_peek(lp)->kind == LT_PLUS || lp_peek(lp)->kind == LT_MINUS) {
        LeanTokKind op = lp_next(lp)->kind;
        LExpr rhs = {0};
        if (!parse_lean_mul(lp, env, out->bits, out->is_signed, &rhs)) { le_free(out); return false; }
        if (!le_unify_pair(lp, out, &rhs)) { le_free(out); le_free(&rhs); return false; }
        out->ast = (op == LT_PLUS) ? Z3_mk_bvadd(lp->z->ctx, out->ast, rhs.ast)
                                   : Z3_mk_bvsub(lp->z->ctx, out->ast, rhs.ast);
    }
    return true;
}

static bool parse_lean_shift(LeanParser *lp, AudMap *env, unsigned hb, bool hs, LExpr *out) {
    if (!parse_lean_add(lp, env, hb, hs, out)) return false;
    while (lp_peek(lp)->kind == LT_SHL || lp_peek(lp)->kind == LT_SHR) {
        LeanTokKind op = lp_next(lp)->kind;
        LExpr rhs = {0};
        if (!parse_lean_add(lp, env, out->bits, out->is_signed, &rhs)) { le_free(out); return false; }
        if (!le_unify_pair(lp, out, &rhs)) { le_free(out); le_free(&rhs); return false; }
        Z3_ast sh = Z3_mk_bvurem(lp->z->ctx, rhs.ast, aud_z3_bv_u64(lp->z, out->bits, out->bits));
        if (op == LT_SHL) out->ast = Z3_mk_bvshl(lp->z->ctx, out->ast, sh);
        else out->ast = out->is_signed ? Z3_mk_bvashr(lp->z->ctx, out->ast, sh) : Z3_mk_bvlshr(lp->z->ctx, out->ast, sh);
    }
    return true;
}

static bool parse_lean_band(LeanParser *lp, AudMap *env, unsigned hb, bool hs, LExpr *out) {
    if (!parse_lean_shift(lp, env, hb, hs, out)) return false;
    while (lp_peek(lp)->kind == LT_BAND) {
        lp_next(lp);
        LExpr rhs = {0};
        if (!parse_lean_shift(lp, env, out->bits, out->is_signed, &rhs)) { le_free(out); return false; }
        if (!le_unify_pair(lp, out, &rhs)) { le_free(out); le_free(&rhs); return false; }
        out->ast = Z3_mk_bvand(lp->z->ctx, out->ast, rhs.ast);
    }
    return true;
}

static bool parse_lean_bxor(LeanParser *lp, AudMap *env, unsigned hb, bool hs, LExpr *out) {
    if (!parse_lean_band(lp, env, hb, hs, out)) return false;
    while (lp_peek(lp)->kind == LT_BXOR) {
        lp_next(lp);
        LExpr rhs = {0};
        if (!parse_lean_band(lp, env, out->bits, out->is_signed, &rhs)) { le_free(out); return false; }
        if (!le_unify_pair(lp, out, &rhs)) { le_free(out); le_free(&rhs); return false; }
        out->ast = Z3_mk_bvxor(lp->z->ctx, out->ast, rhs.ast);
    }
    return true;
}

static bool parse_lean_bor(LeanParser *lp, AudMap *env, unsigned hb, bool hs, LExpr *out) {
    if (!parse_lean_bxor(lp, env, hb, hs, out)) return false;
    while (lp_peek(lp)->kind == LT_BOR) {
        lp_next(lp);
        LExpr rhs = {0};
        if (!parse_lean_bxor(lp, env, out->bits, out->is_signed, &rhs)) { le_free(out); return false; }
        if (!le_unify_pair(lp, out, &rhs)) { le_free(out); le_free(&rhs); return false; }
        out->ast = Z3_mk_bvor(lp->z->ctx, out->ast, rhs.ast);
    }
    return true;
}

static bool parse_lean_cmp(LeanParser *lp, AudMap *env, unsigned hb, bool hs, bool hbool, LExpr *out) {
    if (!parse_lean_bor(lp, env, hb, hs, out)) return false;
    LeanTokKind k = lp_peek(lp)->kind;
    if (k == LT_EQ || k == LT_NE || k == LT_LT || k == LT_LE || k == LT_GT || k == LT_GE) {
        lp_next(lp);
        LExpr rhs = {0};
        if (!parse_lean_bor(lp, env, out->bits, out->is_signed, &rhs)) { le_free(out); return false; }
        if (!le_unify_pair(lp, out, &rhs)) { le_free(out); le_free(&rhs); return false; }
        Z3_context c = lp->z->ctx;
        Z3_ast cond = NULL;
        if (k == LT_EQ) cond = Z3_mk_eq(c, out->ast, rhs.ast);
        else if (k == LT_NE) cond = Z3_mk_not(c, Z3_mk_eq(c, out->ast, rhs.ast));
        else if (k == LT_LT) cond = out->is_signed ? Z3_mk_bvslt(c, out->ast, rhs.ast) : Z3_mk_bvult(c, out->ast, rhs.ast);
        else if (k == LT_LE) cond = out->is_signed ? Z3_mk_bvsle(c, out->ast, rhs.ast) : Z3_mk_bvule(c, out->ast, rhs.ast);
        else if (k == LT_GT) cond = out->is_signed ? Z3_mk_bvsgt(c, out->ast, rhs.ast) : Z3_mk_bvugt(c, out->ast, rhs.ast);
        else cond = out->is_signed ? Z3_mk_bvsge(c, out->ast, rhs.ast) : Z3_mk_bvuge(c, out->ast, rhs.ast);
        *out = le_make(cond, 1u, false, true);
    }
    (void)hbool;
    return true;
}

static bool parse_lean_land(LeanParser *lp, AudMap *env, unsigned hb, bool hs, bool hbool, LExpr *out) {
    if (!parse_lean_cmp(lp, env, hb, hs, hbool, out)) return false;
    while (lp_peek(lp)->kind == LT_LAND) {
        lp_next(lp);
        LExpr rhs = {0};
        if (!parse_lean_cmp(lp, env, 1u, false, true, &rhs)) { le_free(out); return false; }
        if (!le_coerce(lp, out, 1u, false, true) || !le_coerce(lp, &rhs, 1u, false, true)) {
            le_free(out); le_free(&rhs); return false;
        }
        Z3_ast pair[2] = { out->ast, rhs.ast };
        out->ast = Z3_mk_and(lp->z->ctx, 2u, pair);
    }
    return true;
}

static bool parse_lean_lor(LeanParser *lp, AudMap *env, unsigned hb, bool hs, bool hbool, LExpr *out) {
    if (!parse_lean_land(lp, env, hb, hs, hbool, out)) return false;
    while (lp_peek(lp)->kind == LT_LOR) {
        lp_next(lp);
        LExpr rhs = {0};
        if (!parse_lean_land(lp, env, 1u, false, true, &rhs)) { le_free(out); return false; }
        if (!le_coerce(lp, out, 1u, false, true) || !le_coerce(lp, &rhs, 1u, false, true)) {
            le_free(out); le_free(&rhs); return false;
        }
        Z3_ast pair[2] = { out->ast, rhs.ast };
        out->ast = Z3_mk_or(lp->z->ctx, 2u, pair);
    }
    return true;
}

static bool parse_lean_expr(LeanParser *lp, AudMap *env, unsigned hint_bits, bool hint_signed,
                            bool hint_bool, LExpr *out) {
    if (lp_is_kw(lp, "let")) {
        lp_next(lp);
        const LeanTok *nt = lp_peek(lp);
        if (nt->kind != LT_IDENT) {
            if (!lp->err) lp->err = aud_xstrdup("expected identifier after `let` in Lean spec");
            return false;
        }
        const char *name = lp_next(lp)->text;
        unsigned tw = 0u; bool ts = false, tb = false, has_ty = false;
        if (lp_peek(lp)->kind == LT_COLON) {
            lp_next(lp);
            if (!parse_lean_type_tokens(lp, &tw, &ts, &tb)) {
                if (!lp->err) lp->err = aud_xstrdup("invalid type in `let` binding");
                return false;
            }
            has_ty = true;
        }
        if (lp_peek(lp)->kind != LT_ASSIGN) {
            if (!lp->err) lp->err = aud_fmt("expected `:=` after `let %s`", name);
            return false;
        }
        lp_next(lp);
        LExpr val = {0};
        if (!parse_lean_expr(lp, env, has_ty ? tw : 0u, has_ty ? ts : false, has_ty ? tb : false, &val)) {
            return false;
        }
        if (has_ty && !le_coerce(lp, &val, tw, ts, tb)) { le_free(&val); return false; }
        if (val.is_lit && !le_coerce(lp, &val, hint_bits ? hint_bits : 64u, hint_signed, false)) {
            le_free(&val); return false;
        }
        if (lp_peek(lp)->kind == LT_SEMI) lp_next(lp);

        RefVal *prev = aud_map_get(env, name);
        RefVal *bound = ref_val_new(val.ast, val.bits, val.is_signed, val.is_bool);
        aud_map_set(env, name, bound);
        bool ok = parse_lean_expr(lp, env, hint_bits, hint_signed, hint_bool, out);
        if (prev) aud_map_set(env, name, prev);
        else aud_map_del(env, name);
        free(bound);
        return ok;
    }

    if (lp_is_kw(lp, "if")) {
        lp_next(lp);
        LExpr cond = {0}, tv = {0}, fv = {0};
        if (!parse_lean_expr(lp, env, 1u, false, true, &cond)) return false;
        if (!le_coerce(lp, &cond, 1u, false, true)) { le_free(&cond); return false; }
        if (!lp_is_kw(lp, "then")) {
            le_free(&cond);
            if (!lp->err) lp->err = aud_xstrdup("expected `then` in Lean `if` expression");
            return false;
        }
        lp_next(lp);
        if (!parse_lean_expr(lp, env, hint_bits, hint_signed, hint_bool, &tv)) {
            le_free(&cond); return false;
        }
        if (!lp_is_kw(lp, "else")) {
            le_free(&cond); le_free(&tv);
            if (!lp->err) lp->err = aud_xstrdup("expected `else` in Lean `if` expression");
            return false;
        }
        lp_next(lp);
        if (!parse_lean_expr(lp, env, hint_bits ? hint_bits : tv.bits,
                             hint_bits ? hint_signed : tv.is_signed,
                             hint_bits ? hint_bool : tv.is_bool, &fv)) {
            le_free(&cond); le_free(&tv); return false;
        }
        if (hint_bits > 0u) {
            if (!le_coerce(lp, &tv, hint_bits, hint_signed, hint_bool) ||
                !le_coerce(lp, &fv, hint_bits, hint_signed, hint_bool)) {
                le_free(&cond); le_free(&tv); le_free(&fv); return false;
            }
        } else if (!le_unify_pair(lp, &tv, &fv)) {
            le_free(&cond); le_free(&tv); le_free(&fv); return false;
        }
        *out = le_make(Z3_mk_ite(lp->z->ctx, cond.ast, tv.ast, fv.ast), tv.bits, tv.is_signed, tv.is_bool);
        return true;
    }

    return parse_lean_lor(lp, env, hint_bits, hint_signed, hint_bool, out);
}

static bool is_lean_decl_start(const char *line) {
    static const char *const KW[] = {
        "def ", "theorem ", "lemma ", "abbrev ", "structure ", "inductive ",
        "private ", "protected ", "public ", "instance ", "example ",
        "namespace ", "section ", "end ", "end\n", "#check", "#eval", "#print", NULL
    };
    for (size_t i = 0u; KW[i]; i++) {
        if (aud_starts_with(line, KW[i])) return true;
    }
    return false;
}

static char *extract_lean_def_text(const char *stripped_src, const char *spec_fn) {
    AudStrVec lines;
    aud_sv_init(&lines);
    aud_split_lines(stripped_src, &lines);

    char pat1[256], pat2[256];
    snprintf(pat1, sizeof(pat1), "def %s", spec_fn);
    snprintf(pat2, sizeof(pat2), "private def %s", spec_fn);
    size_t p1l = strlen(pat1), p2l = strlen(pat2);

    size_t start = SIZE_MAX;
    for (size_t i = 0u; i < lines.len; i++) {
        const char *ln = lines.items[i];
        if (aud_starts_with(ln, pat1) && (ln[p1l] == ' ' || ln[p1l] == '\t' || ln[p1l] == '(' || ln[p1l] == ':')) {
            start = i; break;
        }
        if (aud_starts_with(ln, pat2) && (ln[p2l] == ' ' || ln[p2l] == '\t' || ln[p2l] == '(' || ln[p2l] == ':')) {
            start = i; break;
        }
    }
    if (start == SIZE_MAX) { aud_sv_free(&lines); return NULL; }

    AudStr body;
    aud_sb_init(&body);
    aud_sb_puts(&body, lines.items[start]);
    aud_sb_putc(&body, '\n');
    for (size_t i = start + 1u; i < lines.len; i++) {
        const char *ln = lines.items[i];
        if (is_lean_decl_start(ln)) break;
        aud_sb_puts(&body, ln);
        aud_sb_putc(&body, '\n');
    }
    aud_sv_free(&lines);
    return aud_sb_take(&body);
}

static bool parse_and_encode_lean_spec(AudZ3 *z, const char *lean_src, const char *spec_fn,
                                       LeanParam **out_params, size_t *out_nparams,
                                       Z3_ast **out_param_asts,
                                       unsigned *out_ret_bits, bool *out_ret_signed,
                                       Z3_ast *out_ret_ast, char **out_err) {
    char *stripped = aud_strip_lean_comments(lean_src);
    char *def_txt = extract_lean_def_text(stripped, spec_fn);
    free(stripped);
    if (!def_txt) {
        if (out_err && !*out_err) *out_err = aud_fmt("Lean spec `def %s` not found", spec_fn);
        return false;
    }

    size_t ntoks = 0u;
    LeanTok *toks = lean_lex(def_txt, &ntoks);
    free(def_txt);
    LeanParser lp = { .items = toks, .len = ntoks, .pos = 0u, .z = z, .err = NULL };

    if (lp_is_kw(&lp, "private")) lp_next(&lp);
    if (!lp_is_kw(&lp, "def")) {
        lean_tokens_free(toks, ntoks);
        if (out_err && !*out_err) *out_err = aud_xstrdup("expected `def` in Lean spec");
        return false;
    }
    lp_next(&lp);
    lp_next(&lp); /* def name */

    LeanParam *params = NULL;
    size_t nparams = 0u;

    /* Parse (a b : Type) parameter groups. */
    while (lp_peek(&lp)->kind == LT_LPAREN) {
        lp_next(&lp);
        AudStrVec names;
        aud_sv_init(&names);
        while (lp_peek(&lp)->kind == LT_IDENT) {
            aud_sv_push(&names, lp_next(&lp)->text);
        }
        if (names.len == 0u || lp_peek(&lp)->kind != LT_COLON) {
            aud_sv_free(&names);
            lp.err = aud_xstrdup("malformed parameter group in Lean spec");
            break;
        }
        lp_next(&lp);
        unsigned pw = 0u; bool ps = false, pb = false;
        if (!parse_lean_type_tokens(&lp, &pw, &ps, &pb)) {
            aud_sv_free(&names);
            lp.err = aud_xstrdup("unsupported parameter type in Lean spec");
            break;
        }
        if (lp_peek(&lp)->kind != LT_RPAREN) {
            aud_sv_free(&names);
            lp.err = aud_xstrdup("expected `)` closing parameter group in Lean spec");
            break;
        }
        lp_next(&lp);
        for (size_t i = 0u; i < names.len; i++) {
            LeanParam pr = { .name = aud_xstrdup(names.items[i]), .bits = pw, .is_signed = ps, .is_bool = pb };
            AUD_APPEND(params, nparams, pr);
        }
        aud_sv_free(&names);
    }

    unsigned ret_bits = 0u;
    bool ret_signed = false, ret_bool = false;
    if (!lp.err && lp_peek(&lp)->kind == LT_COLON) {
        lp_next(&lp);
        if (!parse_lean_type_tokens(&lp, &ret_bits, &ret_signed, &ret_bool)) {
            lp.err = aud_xstrdup("unsupported return type in Lean spec (expected UInt64|Int64|UInt32|Int32|UInt16|Int16|UInt8|Int8|Bool|BitVec N)");
        }
    }
    if (!lp.err) {
        if (lp_peek(&lp)->kind != LT_ASSIGN) {
            lp.err = aud_xstrdup("expected `:=` in Lean spec definition");
        } else {
            lp_next(&lp);
        }
    }

    Z3_ast *pasts = aud_xcalloc(nparams ? nparams : 1u, sizeof(Z3_ast));
    AudMap env;
    aud_map_init(&env);
    for (size_t i = 0u; i < nparams; i++) {
        pasts[i] = params[i].is_bool ? aud_z3_bool_const(z, params[i].name)
                                     : aud_z3_bv_const(z, params[i].name, params[i].bits);
        aud_map_set(&env, params[i].name, ref_val_new(pasts[i], params[i].bits, params[i].is_signed, params[i].is_bool));
    }

    LExpr body = {0};
    bool ok = !lp.err && parse_lean_expr(&lp, &env, ret_bits, ret_signed, ret_bool, &body);
    if (ok) {
        if (ret_bits == 0u) { ret_bits = body.bits; ret_signed = body.is_signed; ret_bool = body.is_bool; }
        ok = le_coerce(&lp, &body, ret_bits, ret_signed, ret_bool);
    }

    aud_map_free(&env, free);
    lean_tokens_free(toks, ntoks);

    if (!ok) {
        le_free(&body);
        for (size_t i = 0u; i < nparams; i++) free(params[i].name);
        free(params);
        free(pasts);
        if (out_err && !*out_err) *out_err = lp.err ? lp.err : aud_xstrdup("failed to parse Lean spec");
        else free(lp.err);
        return false;
    }

    free(lp.err);
    *out_params = params;
    *out_nparams = nparams;
    *out_param_asts = pasts;
    *out_ret_bits = ret_bits;
    *out_ret_signed = ret_signed;
    *out_ret_ast = body.ast;
    le_free(&body);
    return true;
}

static bool parse_precondition(AudZ3 *z, const char *expr, const LeanParam *params, size_t nparams,
                               const Z3_ast *pasts, Z3_ast *out_ast, char **out_err) {
    size_t ntoks = 0u;
    LeanTok *toks = lean_lex(expr, &ntoks);
    LeanParser lp = { .items = toks, .len = ntoks, .pos = 0u, .z = z, .err = NULL };
    AudMap env;
    aud_map_init(&env);
    for (size_t i = 0u; i < nparams; i++) {
        aud_map_set(&env, params[i].name, ref_val_new(pasts[i], params[i].bits, params[i].is_signed, params[i].is_bool));
    }
    LExpr e = {0};
    bool ok = parse_lean_expr(&lp, &env, 1u, false, true, &e) && le_coerce(&lp, &e, 1u, false, true);
    aud_map_free(&env, free);
    lean_tokens_free(toks, ntoks);
    if (!ok) {
        le_free(&e);
        if (out_err && !*out_err) *out_err = lp.err ? lp.err : aud_fmt("invalid --pre expression `%s`", expr);
        else free(lp.err);
        return false;
    }
    free(lp.err);
    *out_ast = e.ast;
    le_free(&e);
    return true;
}

/* =========================================================================
 * Public Entry Point: aud_refine_run
 * ========================================================================= */

static AudJson *make_refine_err(const AudRefineOpts *opts, const char *spec_fn,
                                const char *opt_flag, double t0, const char *msg) {
    AudJson *res = aud_jobj();
    aud_jobj_set(res, "tool", aud_jstr("auditor-refine"));
    aud_jobj_set(res, "version", aud_jstr(AUD_VERSION));
    aud_jobj_set(res, "ok", aud_jbool(false));
    aud_jobj_set(res, "status", aud_jstr("ERROR"));
    aud_jobj_set(res, "c_file", aud_jstr(opts->c_path ? opts->c_path : ""));
    aud_jobj_set(res, "fn", aud_jstr(opts->fn_name ? opts->fn_name : ""));
    aud_jobj_set(res, "spec_file", aud_jstr(opts->spec_path ? opts->spec_path : ""));
    aud_jobj_set(res, "spec_fn", aud_jstr(spec_fn ? spec_fn : ""));
    aud_jobj_set(res, "opt", aud_jstr(opt_flag ? opt_flag : "-O2"));
    aud_jobj_set(res, "bounded", aud_jbool(false));
    aud_jobj_set(res, "error", aud_jstr(msg ? msg : "unknown error"));
    aud_jobj_set(res, "counterexample", aud_jnull());
    aud_jobj_set(res, "elapsed_ms", aud_jdbl(aud_now_ms() - t0));
    return res;
}

AudJson *aud_refine_run(const AudRefineOpts *opts) {
    double t0 = aud_now_ms();
    if (!opts || !opts->c_path || !opts->fn_name || !opts->spec_path) {
        return make_refine_err(opts, "", "-O2", t0, "c_path, fn_name, and spec_path are required");
    }
    const char *spec_fn = (opts->spec_fn && *opts->spec_fn) ? opts->spec_fn : opts->fn_name;
    const char *raw_opt = (opts->opt_level && *opts->opt_level) ? opts->opt_level : "O2";
    char opt_flag[16];
    if (raw_opt[0] == '-') snprintf(opt_flag, sizeof(opt_flag), "%s", raw_opt);
    else snprintf(opt_flag, sizeof(opt_flag), "-%s", raw_opt);

    if (!aud_is_file(opts->c_path)) {
        return make_refine_err(opts, spec_fn, opt_flag, t0, "C source file not found");
    }
    if (!aud_is_file(opts->spec_path)) {
        return make_refine_err(opts, spec_fn, opt_flag, t0, "Lean spec file not found");
    }

    char *spec_src = aud_read_file(opts->spec_path, NULL);
    if (!spec_src) {
        return make_refine_err(opts, spec_fn, opt_flag, t0, "unable to read Lean spec file");
    }

    /* Compile C source to LLVM SSA IR in an isolated temp file. */
    char tmpl[] = "/tmp/aud_refine_XXXXXX";
    int fd = mkstemp(tmpl);
    if (fd < 0) {
        free(spec_src);
        return make_refine_err(opts, spec_fn, opt_flag, t0, "mkstemp failed");
    }
    close(fd);
    char *ll_path = aud_fmt("%s.ll", tmpl);
    unlink(tmpl);

    char *clang = aud_find_clang(false);
    char *c_err = NULL;
    AudStrVec dedup_incs;
    aud_sv_init(&dedup_incs);
    char *c_dir = aud_dirname(opts->c_path);
    if (c_dir && *c_dir) aud_sv_push(&dedup_incs, c_dir);
    if (opts->extra_includes) {
        for (size_t i = 0u; i < opts->extra_includes->len; i++) {
            aud_sv_push_unique(&dedup_incs, opts->extra_includes->items[i]);
        }
    }
    char *ir_text = aud_compile_unit_to_ir(clang, NULL, opts->c_path, &dedup_incs, NULL,
                                           opts->extra_defines, opt_flag, ll_path, &c_err);
    unlink(ll_path);
    free(ll_path);
    free(clang);
    aud_sv_free(&dedup_incs);

    if (!ir_text) {
        char *msg = aud_fmt("clang failed to emit LLVM IR: %s", c_err ? c_err : "unknown");
        free(c_err);
        free(c_dir);
        free(spec_src);
        AudJson *ej = make_refine_err(opts, spec_fn, opt_flag, t0, msg);
        free(msg);
        return ej;
    }
    free(c_err);

    AudLlvmModule *mod = aud_parse_ir_module(ir_text, c_dir ? c_dir : ".");
    free(ir_text);
    free(c_dir);

    const AudLlvmFunc *fn = NULL;
    for (size_t i = 0u; i < mod->nfuncs; i++) {
        if (strcmp(mod->funcs[i].name, opts->fn_name) == 0) {
            fn = &mod->funcs[i];
            break;
        }
    }
    if (!fn) {
        char *msg = aud_fmt("function `%s` not found in compiled LLVM IR", opts->fn_name);
        aud_llvm_module_free(mod);
        free(spec_src);
        AudJson *ej = make_refine_err(opts, spec_fn, opt_flag, t0, msg);
        free(msg);
        return ej;
    }

    unsigned c_ret_bits = 0u;
    if (!parse_llvm_ret_bits(fn->header, &c_ret_bits)) {
        aud_llvm_module_free(mod);
        free(spec_src);
        return make_refine_err(opts, spec_fn, opt_flag, t0, "unsupported LLVM return type (expected integer i<N>)");
    }

    AudZ3 z;
    aud_z3_init(&z);
    unsigned timeout_ms = opts->timeout_ms ? opts->timeout_ms : 10000u;
    unsigned unroll_bound = opts->unroll_bound ? opts->unroll_bound : 16u;

    LeanParam *lparams = NULL;
    size_t nlparams = 0u;
    Z3_ast *pasts = NULL;
    unsigned s_ret_bits = 0u;
    bool s_ret_signed = false;
    Z3_ast spec_ret = NULL;
    char *err = NULL;

    bool ok = parse_and_encode_lean_spec(&z, spec_src, spec_fn, &lparams, &nlparams, &pasts,
                                         &s_ret_bits, &s_ret_signed, &spec_ret, &err);
    free(spec_src);

    if (ok && nlparams != fn->nparams) {
        err = aud_fmt("parameter count mismatch: C `%s` has %zu, Lean `%s` has %zu",
                      opts->fn_name, fn->nparams, spec_fn, nlparams);
        ok = false;
    }
    unsigned *pbits = aud_xcalloc(nlparams ? nlparams : 1u, sizeof(unsigned));
    if (ok) {
        for (size_t i = 0u; i < nlparams; i++) {
            if (!fn->params[i].has_int_width) {
                err = aud_fmt("non-integer C parameter `%s` is not supported", fn->params[i].reg);
                ok = false;
                break;
            }
            if (fn->params[i].int_width != lparams[i].bits) {
                err = aud_fmt("parameter %zu bit-width mismatch: C is i%u, Lean `%s` is %u bits",
                              i, fn->params[i].int_width, lparams[i].name, lparams[i].bits);
                ok = false;
                break;
            }
            pbits[i] = lparams[i].bits;
        }
    }
    if (ok && c_ret_bits != s_ret_bits) {
        err = aud_fmt("return bit-width mismatch: C is i%u, Lean is %u bits", c_ret_bits, s_ret_bits);
        ok = false;
    }

    Z3_ast c_ret = NULL;
    bool bounded = false;
    if (ok) {
        ok = encode_llvm_func(&z, fn, pasts, pbits, c_ret_bits, unroll_bound, &c_ret, &bounded, &err);
    }

    Z3_solver s = aud_z3_solver(&z, "QF_BV", timeout_ms);
    if (ok && opts->preconditions) {
        for (size_t i = 0u; i < opts->preconditions->len && ok; i++) {
            Z3_ast pre = NULL;
            if (!parse_precondition(&z, opts->preconditions->items[i], lparams, nlparams, pasts, &pre, &err)) {
                ok = false;
                break;
            }
            aud_z3_assert(&z, s, pre);
        }
    }

    AudJson *res = NULL;
    if (!ok) {
        res = make_refine_err(opts, spec_fn, opt_flag, t0, err ? err : "verification error");
    } else {
        aud_z3_assert(&z, s, Z3_mk_not(z.ctx, Z3_mk_eq(z.ctx, c_ret, spec_ret)));
        AudZ3Status st = aud_z3_check(&z, s);

        res = aud_jobj();
        aud_jobj_set(res, "tool", aud_jstr("auditor-refine"));
        aud_jobj_set(res, "version", aud_jstr(AUD_VERSION));
        aud_jobj_set(res, "c_file", aud_jstr(opts->c_path));
        aud_jobj_set(res, "fn", aud_jstr(opts->fn_name));
        aud_jobj_set(res, "spec_file", aud_jstr(opts->spec_path));
        aud_jobj_set(res, "spec_fn", aud_jstr(spec_fn));
        aud_jobj_set(res, "opt", aud_jstr(opt_flag));
        aud_jobj_set(res, "bounded", aud_jbool(bounded));
        aud_jobj_set(res, "return_bits", aud_jint((int64_t)c_ret_bits));
        aud_jobj_set(res, "return_signed", aud_jbool(s_ret_signed));

        AudJson *pj = aud_jarr();
        for (size_t i = 0u; i < nlparams; i++) {
            AudJson *pi = aud_jobj();
            aud_jobj_set(pi, "name", aud_jstr(lparams[i].name));
            aud_jobj_set(pi, "bits", aud_jint((int64_t)lparams[i].bits));
            aud_jobj_set(pi, "signed", aud_jbool(lparams[i].is_signed));
            aud_jarr_push(pj, pi);
        }
        aud_jobj_set(res, "params", pj);

        if (st == AUD_Z3_UNSAT) {
            aud_jobj_set(res, "ok", aud_jbool(true));
            aud_jobj_set(res, "status", aud_jstr(bounded ? "EQUIVALENT_BOUNDED" : "EQUIVALENT"));
            aud_jobj_set(res, "counterexample", aud_jnull());
            aud_jobj_set(res, "error", aud_jnull());
        } else if (st == AUD_Z3_SAT) {
            aud_jobj_set(res, "ok", aud_jbool(false));
            aud_jobj_set(res, "status", aud_jstr("MISMATCH"));
            aud_jobj_set(res, "error", aud_jnull());

            AudJson *ce = aud_jobj();
            AudJson *inps = aud_jobj();
            for (size_t i = 0u; i < nlparams; i++) {
                char *dec = NULL, *hex = NULL;
                eval_bv_pair(&z, s, pasts[i], lparams[i].bits, lparams[i].is_signed, &dec, &hex);
                aud_jobj_set(inps, lparams[i].name, aud_jstr(dec));
                char *hkey = aud_fmt("%s_hex", lparams[i].name);
                aud_jobj_set(inps, hkey, aud_jstr(hex));
                free(hkey);
                free(dec);
                free(hex);
            }
            aud_jobj_set(ce, "inputs", inps);
            char *cd = NULL, *ch = NULL, *sd = NULL, *sh = NULL;
            eval_bv_pair(&z, s, c_ret, c_ret_bits, s_ret_signed, &cd, &ch);
            eval_bv_pair(&z, s, spec_ret, s_ret_bits, s_ret_signed, &sd, &sh);
            aud_jobj_set(ce, "c_ret", aud_jstr(cd));
            aud_jobj_set(ce, "c_ret_hex", aud_jstr(ch));
            aud_jobj_set(ce, "spec_ret", aud_jstr(sd));
            aud_jobj_set(ce, "spec_ret_hex", aud_jstr(sh));
            free(cd); free(ch); free(sd); free(sh);
            aud_jobj_set(res, "counterexample", ce);
        } else {
            aud_jobj_set(res, "ok", aud_jbool(false));
            aud_jobj_set(res, "status", aud_jstr("UNKNOWN"));
            aud_jobj_set(res, "counterexample", aud_jnull());
            aud_jobj_set(res, "error", aud_jstr("Z3 returned unknown (timeout or complexity limit)"));
        }
        aud_jobj_set(res, "elapsed_ms", aud_jdbl(aud_now_ms() - t0));
    }

    aud_z3_solver_free(&z, s);
    aud_z3_free(&z);
    for (size_t i = 0u; i < nlparams; i++) free(lparams[i].name);
    free(lparams);
    free(pasts);
    free(pbits);
    free(err);
    aud_llvm_module_free(mod);
    return res;
}

/* =========================================================================
 * CLI Subcommand: auditor refine
 * ========================================================================= */

static const char *ref_flag_val(int *idx, int argc, char **argv, const char *flag) {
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

static void print_refine_usage(void) {
    printf("Usage: auditor refine <file.c> --fn <name> --spec <file.lean> [--spec-fn <name>] [--pre <expr>] [--opt O1|O2] [--unroll <N>] [--timeout-ms <N>] [-I <dir>] [-D <def>] [--json] [--out-json <path>] [--strict]\n");
}

int aud_cmd_refine(int argc, char **argv) {
    const char *c_path = NULL, *fn_name = NULL, *spec_path = NULL, *spec_fn = NULL;
    const char *opt_level = "O2", *out_json = NULL;
    unsigned timeout_ms = 10000u, unroll_bound = 16u;
    bool json_stdout = false, strict = false;
    AudStrVec pres, incs, defs;
    aud_sv_init(&pres);
    aud_sv_init(&incs);
    aud_sv_init(&defs);

    for (int i = 2; i < argc; i++) {
        const char *v;
        if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
            print_refine_usage();
            aud_sv_free(&pres); aud_sv_free(&incs); aud_sv_free(&defs);
            return 0;
        } else if (strcmp(argv[i], "--json") == 0) {
            json_stdout = true;
        } else if (strcmp(argv[i], "--strict") == 0) {
            strict = true;
        } else if ((v = ref_flag_val(&i, argc, argv, "--c")) != NULL) {
            c_path = v;
        } else if ((v = ref_flag_val(&i, argc, argv, "--fn")) != NULL) {
            fn_name = v;
        } else if ((v = ref_flag_val(&i, argc, argv, "--spec")) != NULL) {
            spec_path = v;
        } else if ((v = ref_flag_val(&i, argc, argv, "--spec-fn")) != NULL) {
            spec_fn = v;
        } else if ((v = ref_flag_val(&i, argc, argv, "--pre")) != NULL) {
            if (*v) aud_sv_push(&pres, v);
        } else if ((v = ref_flag_val(&i, argc, argv, "--opt")) != NULL) {
            opt_level = v;
        } else if ((v = ref_flag_val(&i, argc, argv, "--timeout-ms")) != NULL) {
            timeout_ms = (unsigned)strtoul(v, NULL, 10);
        } else if ((v = ref_flag_val(&i, argc, argv, "--unroll")) != NULL) {
            unroll_bound = (unsigned)strtoul(v, NULL, 10);
        } else if ((v = ref_flag_val(&i, argc, argv, "-I")) != NULL ||
                   (v = ref_flag_val(&i, argc, argv, "--include")) != NULL) {
            aud_sv_push(&incs, v);
        } else if (strncmp(argv[i], "-I", 2) == 0 && argv[i][2]) {
            aud_sv_push(&incs, argv[i] + 2);
        } else if ((v = ref_flag_val(&i, argc, argv, "-D")) != NULL ||
                   (v = ref_flag_val(&i, argc, argv, "--define")) != NULL) {
            aud_sv_push(&defs, v);
        } else if (strncmp(argv[i], "-D", 2) == 0 && argv[i][2]) {
            aud_sv_push(&defs, argv[i] + 2);
        } else if ((v = ref_flag_val(&i, argc, argv, "--out-json")) != NULL) {
            out_json = v;
        } else if (argv[i][0] != '-') {
            c_path = argv[i];
        } else {
            fprintf(stderr, "error: unknown option %s\n", argv[i]);
            aud_sv_free(&pres); aud_sv_free(&incs); aud_sv_free(&defs);
            return 2;
        }
    }

    if (!c_path || !fn_name || !spec_path) {
        fprintf(stderr, "error: refine requires <file.c>, --fn <name>, and --spec <file.lean>\n");
        print_refine_usage();
        aud_sv_free(&pres); aud_sv_free(&incs); aud_sv_free(&defs);
        return 2;
    }

    AudRefineOpts opts = {
        .c_path = c_path,
        .fn_name = fn_name,
        .spec_path = spec_path,
        .spec_fn = spec_fn,
        .opt_level = opt_level,
        .preconditions = &pres,
        .extra_includes = &incs,
        .extra_defines = &defs,
        .timeout_ms = timeout_ms,
        .unroll_bound = unroll_bound
    };
    AudJson *res = aud_refine_run(&opts);
    aud_sv_free(&pres);
    aud_sv_free(&incs);
    aud_sv_free(&defs);
    if (!res) return 1;

    if (out_json && *out_json) {
        char *dump = aud_json_dump(res, true, false);
        if (dump) {
            aud_write_file(out_json, dump, strlen(dump));
            free(dump);
        }
    }

    bool ok = aud_jobj_bool(res, "ok", false);
    const char *status = aud_jobj_str(res, "status", "ERROR");
    if (json_stdout) {
        char *s = aud_json_dump(res, true, false);
        printf("%s\n", s ? s : "{}");
        free(s);
    } else {
        AudJson *elp = aud_jobj_get(res, "elapsed_ms");
        double ms = (elp && elp->kind == AUD_JSON_DBL) ? elp->u.dval : 0.0;
        const char *tag = (strcmp(status, "EQUIVALENT") == 0) ? "EQUIVALENT (PROVED)"
                        : (strcmp(status, "EQUIVALENT_BOUNDED") == 0) ? "EQUIVALENT (BOUNDED)"
                        : status;
        printf("[AUDITOR-REFINE v%s] %s fn=%s spec=%s opt=%s bits=%lld (%.1f ms)\n",
               AUD_VERSION, tag,
               aud_jobj_str(res, "fn", ""),
               aud_jobj_str(res, "spec_fn", ""),
               aud_jobj_str(res, "opt", ""),
               (long long)aud_jobj_int(res, "return_bits", 0), ms);
        if (strcmp(status, "MISMATCH") == 0) {
            AudJson *ce = aud_jobj_get(res, "counterexample");
            AudJson *params = aud_jobj_get(res, "params");
            AudJson *inps = ce ? aud_jobj_get(ce, "inputs") : NULL;
            if (ce && inps && params && params->kind == AUD_JSON_ARR) {
                AudStr line;
                aud_sb_init(&line);
                for (size_t i = 0u; i < params->u.arr.len; i++) {
                    const char *pn = aud_jobj_str(params->u.arr.items[i], "name", "");
                    char *hk = aud_fmt("%s_hex", pn);
                    if (i > 0u) aud_sb_puts(&line, ", ");
                    aud_sb_printf(&line, "%s=%s (%s)", pn,
                                  aud_jobj_str(inps, pn, "?"),
                                  aud_jobj_str(inps, hk, "?"));
                    free(hk);
                }
                printf("  [WITNESS] %s\n", line.data);
                aud_sb_free(&line);
                printf("  [WITNESS] c_ret=%s (%s) != spec_ret=%s (%s)\n",
                       aud_jobj_str(ce, "c_ret", "?"), aud_jobj_str(ce, "c_ret_hex", "?"),
                       aud_jobj_str(ce, "spec_ret", "?"), aud_jobj_str(ce, "spec_ret_hex", "?"));
            }
        } else if (strcmp(status, "ERROR") == 0 || strcmp(status, "UNKNOWN") == 0) {
            printf("  [ERROR] %s\n", aud_jobj_str(res, "error", "unknown error"));
        }
    }

    aud_jfree(res);
    return (strict && !ok) ? 1 : 0;
}

#endif /* !AUD_WASM_FREESTANDING */
