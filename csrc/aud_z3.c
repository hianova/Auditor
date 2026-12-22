#include "auditor.h"

static void z3_silent_err(Z3_context c, Z3_error_code e) {
    (void)c;
    (void)e;
}

void aud_z3_init(AudZ3 *z) {
    Z3_config cfg = Z3_mk_config();
    Z3_set_param_value(cfg, "model", "true");
    z->ctx = Z3_mk_context(cfg);
    Z3_del_config(cfg);
    Z3_set_error_handler(z->ctx, z3_silent_err);
}

void aud_z3_free(AudZ3 *z) {
    if (z->ctx) {
        Z3_del_context(z->ctx);
        z->ctx = NULL;
    }
}

Z3_solver aud_z3_solver(AudZ3 *z, const char *logic, unsigned timeout_ms) {
    Z3_solver s;
    if (logic && *logic) {
        Z3_symbol sym = Z3_mk_string_symbol(z->ctx, logic);
        s = Z3_mk_solver_for_logic(z->ctx, sym);
    } else {
        s = Z3_mk_solver(z->ctx);
    }
    Z3_solver_inc_ref(z->ctx, s);
    if (timeout_ms > 0) {
        Z3_params p = Z3_mk_params(z->ctx);
        Z3_params_inc_ref(z->ctx, p);
        Z3_symbol k = Z3_mk_string_symbol(z->ctx, "timeout");
        Z3_params_set_uint(z->ctx, p, k, timeout_ms);
        Z3_solver_set_params(z->ctx, s, p);
        Z3_params_dec_ref(z->ctx, p);
    }
    return s;
}

void aud_z3_solver_free(AudZ3 *z, Z3_solver s) {
    if (z->ctx && s) Z3_solver_dec_ref(z->ctx, s);
}

Z3_ast aud_z3_bool_const(AudZ3 *z, const char *name) {
    return Z3_mk_const(z->ctx, Z3_mk_string_symbol(z->ctx, name ? name : "b"), Z3_mk_bool_sort(z->ctx));
}

Z3_ast aud_z3_int_const(AudZ3 *z, const char *name) {
    return Z3_mk_const(z->ctx, Z3_mk_string_symbol(z->ctx, name ? name : "x"), Z3_mk_int_sort(z->ctx));
}

Z3_ast aud_z3_bv_const(AudZ3 *z, const char *name, unsigned bits) {
    return Z3_mk_const(z->ctx, Z3_mk_string_symbol(z->ctx, name ? name : "v"), Z3_mk_bv_sort(z->ctx, bits ? bits : 1));
}

Z3_ast aud_z3_int64(AudZ3 *z, int64_t v) {
    return Z3_mk_int64(z->ctx, v, Z3_mk_int_sort(z->ctx));
}

Z3_ast aud_z3_int_str(AudZ3 *z, const char *dec) {
    return Z3_mk_numeral(z->ctx, dec ? dec : "0", Z3_mk_int_sort(z->ctx));
}

Z3_ast aud_z3_bv_i64(AudZ3 *z, int64_t v, unsigned bits) {
    return Z3_mk_int64(z->ctx, v, Z3_mk_bv_sort(z->ctx, bits ? bits : 1));
}

Z3_ast aud_z3_bv_u64(AudZ3 *z, uint64_t v, unsigned bits) {
    return Z3_mk_unsigned_int64(z->ctx, v, Z3_mk_bv_sort(z->ctx, bits ? bits : 1));
}

Z3_ast aud_z3_bv_str(AudZ3 *z, const char *dec, unsigned bits) {
    return Z3_mk_numeral(z->ctx, dec ? dec : "0", Z3_mk_bv_sort(z->ctx, bits ? bits : 1));
}

Z3_ast aud_z3_and(AudZ3 *z, const Z3_ast *args, unsigned n) {
    if (n == 0) return Z3_mk_true(z->ctx);
    if (n == 1) return args[0];
    return Z3_mk_and(z->ctx, n, args);
}

Z3_ast aud_z3_or(AudZ3 *z, const Z3_ast *args, unsigned n) {
    if (n == 0) return Z3_mk_false(z->ctx);
    if (n == 1) return args[0];
    return Z3_mk_or(z->ctx, n, args);
}

Z3_ast aud_z3_add(AudZ3 *z, const Z3_ast *args, unsigned n) {
    if (n == 0) return aud_z3_int64(z, 0);
    if (n == 1) return args[0];
    return Z3_mk_add(z->ctx, n, args);
}

Z3_ast aud_z3_sub(AudZ3 *z, Z3_ast a, Z3_ast b) {
    Z3_ast args[2] = { a, b };
    return Z3_mk_sub(z->ctx, 2, args);
}

Z3_ast aud_z3_mul(AudZ3 *z, const Z3_ast *args, unsigned n) {
    if (n == 0) return aud_z3_int64(z, 1);
    if (n == 1) return args[0];
    return Z3_mk_mul(z->ctx, n, args);
}

AudZ3Status aud_z3_check(AudZ3 *z, Z3_solver s) {
    Z3_lbool r = Z3_solver_check(z->ctx, s);
    if (r == Z3_L_FALSE) return AUD_Z3_UNSAT;
    if (r == Z3_L_TRUE) return AUD_Z3_SAT;
    return AUD_Z3_UNKNOWN;
}

bool aud_z3_eval_i64(AudZ3 *z, Z3_solver s, Z3_ast expr, int64_t *out) {
    Z3_model m = Z3_solver_get_model(z->ctx, s);
    if (!m) return false;
    Z3_model_inc_ref(z->ctx, m);
    Z3_ast val = NULL;
    bool ok = Z3_model_eval(z->ctx, m, expr, true, &val) && val != NULL && Z3_get_numeral_int64(z->ctx, val, out);
    Z3_model_dec_ref(z->ctx, m);
    return ok;
}

void aud_z3_assert(AudZ3 *z, Z3_solver s, Z3_ast e) {
    Z3_solver_assert(z->ctx, s, e);
}

char *aud_z3_eval_str(AudZ3 *z, Z3_solver s, Z3_ast expr) {
    Z3_model m = Z3_solver_get_model(z->ctx, s);
    if (!m) return aud_xstrdup("?");
    Z3_model_inc_ref(z->ctx, m);
    Z3_ast val = NULL;
    char *res = NULL;
    if (Z3_model_eval(z->ctx, m, expr, true, &val) && val) {
        Z3_string ns = Z3_get_numeral_string(z->ctx, val);
        if (ns && *ns) res = aud_xstrdup(ns);
        else {
            Z3_string as = Z3_ast_to_string(z->ctx, val);
            res = aud_xstrdup(as ? as : "?");
        }
    } else {
        res = aud_xstrdup("?");
    }
    Z3_model_dec_ref(z->ctx, m);
    return res;
}
