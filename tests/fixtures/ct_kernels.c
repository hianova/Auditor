#include "ct_kernels.h"

int16_t kyber_montgomery_reduce(int32_t a) {
    uint16_t tu = (uint16_t)((uint32_t)(uint16_t)(uint32_t)a * KYBER_QINV_U16);
    int16_t t = (int16_t)tu;
    int32_t prod = (int32_t)t * (int32_t)KYBER_Q;
    return (int16_t)((a - prod) >> 16);
}

int16_t kyber_barrett_reduce(int16_t a) {
    int32_t t = ((int32_t)KYBER_BARRETT_V * (int32_t)a + (1 << 25)) >> 26;
    return (int16_t)((int32_t)a - t * (int32_t)KYBER_Q);
}

void kyber_ct_butterfly(int16_t *a, int16_t *b, int16_t zeta) {
    int16_t t = kyber_montgomery_reduce((int32_t)zeta * (int32_t)(*b));
    int16_t a0 = *a;
    *b = (int16_t)(a0 - t);
    *a = (int16_t)(a0 + t);
}

int32_t dilithium_montgomery_reduce(int64_t a) {
    uint32_t tu = (uint32_t)((uint64_t)a * (uint64_t)DILITHIUM_QINV_U32);
    int32_t t = (int32_t)tu;
    int64_t prod = (int64_t)t * (int64_t)DILITHIUM_Q;
    return (int32_t)((a - prod) >> 32);
}

int32_t dilithium_reduce32(int32_t a) {
    int32_t t = (a + (1 << 22)) >> 23;
    return a - t * DILITHIUM_Q;
}

int32_t dilithium_caddq(int32_t a) {
    return a + ((a >> 31) & DILITHIUM_Q);
}

void curve25519_cswap(uint64_t swap, uint64_t *a, uint64_t *b) {
    uint64_t mask = 0ULL - swap;
    uint64_t x = mask & (*a ^ *b);
    *a ^= x;
    *b ^= x;
}

void curve25519_carry_wrap(uint64_t *h0, uint64_t *h4) {
    uint64_t carry = (*h4) >> 51;
    *h4 = (*h4) & CURVE25519_LIMB51_MASK;
    *h0 = (*h0) + carry * 19ULL;
}

/* ---------- Buggy Arithmetic Regressions ---------- */

int16_t kyber_montgomery_reduce_buggy(int32_t a) {
    uint16_t tu = (uint16_t)((uint32_t)(uint16_t)(uint32_t)a * KYBER_QINV_U16);
    /* BUG: forgets widening to int32_t before multiplying by KYBER_Q */
    int32_t prod = (int16_t)((uint16_t)tu * (uint16_t)KYBER_Q);
    return (int16_t)((a - prod) >> 16);
}

int16_t kyber_barrett_reduce_buggy(int16_t a) {
    /* BUG: off-by-one Barrett constant 20158 instead of 20159 */
    int32_t t = ((int32_t)20158 * (int32_t)a + (1 << 25)) >> 26;
    return (int16_t)((int32_t)a - t * (int32_t)KYBER_Q);
}

void kyber_ct_butterfly_unreduced_buggy(int16_t *a, int16_t *b, int16_t zeta1, int16_t zeta2) {
    /* BUG: two butterfly layers without intermediate Barrett reduction overflow int16_t */
    int16_t t1 = kyber_montgomery_reduce((int32_t)zeta1 * (int32_t)(*b));
    int16_t a1 = (int16_t)((uint16_t)(*a) + (uint16_t)t1);
    int16_t b1 = (int16_t)((uint16_t)(*a) - (uint16_t)t1);
    int16_t t2 = kyber_montgomery_reduce((int32_t)zeta2 * (int32_t)b1);
    *a = (int16_t)((uint16_t)a1 + (uint16_t)t2);
    *b = (int16_t)((uint16_t)a1 - (uint16_t)t2);
}

int32_t dilithium_montgomery_reduce_buggy(int64_t a) {
    uint32_t tu = (uint32_t)((uint64_t)a * (uint64_t)DILITHIUM_QINV_U32);
    /* BUG: 32-bit multiply truncation before widening to int64_t */
    int64_t prod = (int64_t)(int32_t)(tu * (uint32_t)DILITHIUM_Q);
    return (int32_t)((a - prod) >> 32);
}

int32_t dilithium_reduce32_buggy(int32_t a) {
    /* BUG: missing upper domain guard (a <= 2143289343) wraps past INT32_MAX */
    uint32_t su = (uint32_t)a + (1U << 22);
    int32_t t = (int32_t)su >> 23;
    return (int32_t)((uint32_t)a - (uint32_t)t * (uint32_t)DILITHIUM_Q);
}

void curve25519_cswap_buggy(uint64_t swap, uint64_t *a, uint64_t *b) {
    /* BUG: bitwise NOT (~swap) instead of two's-complement negation (0 - swap) */
    uint64_t mask = ~swap;
    uint64_t x = mask & (*a ^ *b);
    *a ^= x;
    *b ^= x;
}

/* ---------- Constant-Time Leaky Regressions ---------- */

int32_t dilithium_caddq_leaky(int32_t a, volatile int32_t *sink) {
    if (a < 0) {
        a += DILITHIUM_Q;
        *sink = a;
    }
    return a;
}

void curve25519_cswap_leaky(uint64_t swap, uint64_t *a, uint64_t *b, volatile uint64_t *sink) {
    if (swap != 0ULL) {
        uint64_t tmp = *a;
        *a = *b;
        *b = tmp;
        *sink = tmp;
    }
}

uint8_t sbox_lookup_leaky(uint32_t secret_idx, const uint8_t *table) {
    return table[secret_idx & 255U];
}

__attribute__((noinline))
int32_t mod_div_leaky(int32_t a, int32_t secret_mod) {
    if (secret_mod == 0) {
        return 0;
    }
    return a % secret_mod;
}

uint8_t spectre_v1_leaky(uint32_t untrusted_x, uint32_t limit, const uint8_t *arr1, const uint8_t *arr2) {
    if (untrusted_x < limit) {
        uint8_t secret = arr1[untrusted_x];
        return arr2[((uint32_t)secret) << 6];
    }
    return 0U;
}

__attribute__((noinline))
static void spill_secret_slot(int32_t *slot, int32_t secret_val) {
    *slot = secret_val;
}

int32_t stack_interproc_leaky(int32_t a, int32_t secret_m) {
    int32_t slot = 0;
    spill_secret_slot(&slot, secret_m);
    return mod_div_leaky(a, slot);
}

/* ---------- Clean PQC Constant-Time & Overflow-Free Kernels ---------- */

uint32_t pqc_ct_memeq32(const uint8_t a[32], const uint8_t b[32]) {
    uint32_t diff = 0U;
    for (uint32_t i = 0U; i < 32U; i++) {
        diff |= (uint32_t)(a[i] ^ b[i]);
    }
    return ((diff | (0U - diff)) >> 31U) ^ 1U;
}

int32_t pqc_rejection_mask16_ct(const int32_t z[16], int32_t bound) {
    uint32_t ok = 1U;
    uint32_t ub = (uint32_t)bound;
    for (uint32_t i = 0U; i < 16U; i++) {
        uint32_t uz = (uint32_t)z[i];
        uint32_t sign = uz >> 31U;
        uint32_t mask = 0U - sign;
        uint32_t abs_v = (uz ^ mask) - mask;
        uint32_t lt = ((abs_v ^ ((abs_v ^ ub) | ((abs_v - ub) ^ ub))) >> 31U) & 1U;
        ok &= lt;
    }
    return (int32_t)ok;
}

void pqc_cmov_loop_ct(uint32_t secret, int32_t out[32], const int32_t in[32]) {
    uint32_t mask = 0U - (secret & 1U);
    __asm__ volatile("" : "+r"(mask));
    for (uint32_t i = 0U; i < 32U; i++) {
        uint32_t v = (uint32_t)in[i];
        uint32_t a = v + 1U;
        uint32_t b = v ^ 0x5aU;
        out[i] = (int32_t)((a & mask) | (b & ~mask));
    }
}

int32_t pqc_ntt_butterfly_clean(int16_t a, int16_t b, int16_t zeta) {
    int32_t t = (int32_t)kyber_montgomery_reduce((int32_t)zeta * (int32_t)b);
    return (int32_t)a + t;
}

/* ---------- PQC Early-Exit, CMOV-to-Branch & Modular NSW Regressions ---------- */

int32_t pqc_ntt_butterfly_nsw_buggy(int32_t a, int32_t b, int32_t zeta) {
    /* BUG: unwidened signed int32_t multiply & add emits nsw UB */
    int32_t t = zeta * b;
    return a + t;
}

int32_t pqc_modular_add_nsw_buggy(int32_t a, int32_t b) {
    /* BUG: signed addition before branchless modular reduction overflows int32_t */
    int32_t s = a + b;
    int32_t r = s - DILITHIUM_Q;
    return r + ((r >> 31) & DILITHIUM_Q);
}

uint32_t pqc_memcmp_early_exit_leaky(const uint8_t a[32], const uint8_t b[32]) {
    for (uint32_t i = 0U; i < 32U; i++) {
        if (a[i] != b[i]) {
            return 0U;
        }
    }
    return 1U;
}

int32_t pqc_rejection_early_exit_leaky(const int32_t z[16], int32_t bound) {
    for (uint32_t i = 0U; i < 16U; i++) {
        int32_t v = z[i];
        if (v < 0) {
            v = -v;
        }
        if (v >= bound) {
            return 0;
        }
    }
    return 1;
}

void pqc_cmov_alias_o2_leaky(uint32_t secret, uint32_t *p, uint32_t *q) {
    uint32_t *dst = (secret & 1U) ? p : q;
    for (uint32_t i = 0U; i < 64U; i++) {
        dst[i] += p[i];
    }
}

void pqc_cmov_unswitch_o3_leaky(uint32_t secret, int32_t out[32], const int32_t in[32]) {
    for (uint32_t i = 0U; i < 32U; i++) {
        uint32_t v = (uint32_t)in[i];
        out[i] = (int32_t)((secret & 1U) ? (v + 1U) : (v ^ 0x5aU));
    }
}
