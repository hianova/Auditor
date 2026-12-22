#ifndef AUDITOR_CRYPTO_KERNELS_H
#define AUDITOR_CRYPTO_KERNELS_H

#include <stdint.h>

/* NIST FIPS 203 (ML-KEM / Kyber) constants */
#define KYBER_Q 3329
#define KYBER_QINV_U16 62209U /* 3329 * 62209 == 1 (mod 2^16), i.e., -3327 mod 2^16 */
#define KYBER_BARRETT_V 20159 /* round(2^26 / 3329) */
#define KYBER_MONT_DOMAIN_BOUND 109084672LL /* 3329 * 32768 */

/* NIST FIPS 204 (ML-DSA / Dilithium) constants */
#define DILITHIUM_Q 8380417
#define DILITHIUM_QINV_U32 58728449U /* 8380417 * 58728449 == 1 (mod 2^32) */
#define DILITHIUM_REDUCE32_MAX 2143289343 /* 2^31 - 2^22 - 1 */

/* RFC 7748 (Curve25519 / X25519) 51-bit radix constant */
#define CURVE25519_LIMB51_MASK ((1ULL << 51) - 1ULL)

/* Patched constant-time, overflow-free C17 kernels */
int16_t kyber_montgomery_reduce(int32_t a);
int16_t kyber_barrett_reduce(int16_t a);
void kyber_ct_butterfly(int16_t *a, int16_t *b, int16_t zeta);
int32_t dilithium_montgomery_reduce(int64_t a);
int32_t dilithium_reduce32(int32_t a);
int32_t dilithium_caddq(int32_t a);
void curve25519_cswap(uint64_t swap, uint64_t *a, uint64_t *b);
void curve25519_carry_wrap(uint64_t *h0, uint64_t *h4);
uint32_t pqc_ct_memeq32(const uint8_t a[32], const uint8_t b[32]);
int32_t pqc_rejection_mask16_ct(const int32_t z[16], int32_t bound);
void pqc_cmov_loop_ct(uint32_t secret, int32_t out[32], const int32_t in[32]);
int32_t pqc_ntt_butterfly_clean(int16_t a, int16_t b, int16_t zeta);

/* Buggy arithmetic regressions (caught by Z3 QF_BV + C replay + SECRET_MODULAR_NSW) */
int16_t kyber_montgomery_reduce_buggy(int32_t a);
int16_t kyber_barrett_reduce_buggy(int16_t a);
void kyber_ct_butterfly_unreduced_buggy(int16_t *a, int16_t *b, int16_t zeta1, int16_t zeta2);
int32_t dilithium_montgomery_reduce_buggy(int64_t a);
int32_t dilithium_reduce32_buggy(int32_t a);
void curve25519_cswap_buggy(uint64_t swap, uint64_t *a, uint64_t *b);
int32_t pqc_ntt_butterfly_nsw_buggy(int32_t a, int32_t b, int32_t zeta);
int32_t pqc_modular_add_nsw_buggy(int32_t a, int32_t b);

/* Side-channel leaky regressions (caught by LLVM IR CT analyzer) */
int32_t dilithium_caddq_leaky(int32_t a, volatile int32_t *sink);
void curve25519_cswap_leaky(uint64_t swap, uint64_t *a, uint64_t *b, volatile uint64_t *sink);
uint8_t sbox_lookup_leaky(uint32_t secret_idx, const uint8_t *table);
int32_t mod_div_leaky(int32_t a, int32_t secret_mod);
uint8_t spectre_v1_leaky(uint32_t untrusted_x, uint32_t limit, const uint8_t *arr1, const uint8_t *arr2);
int32_t stack_interproc_leaky(int32_t a, int32_t secret_m);
uint32_t pqc_memcmp_early_exit_leaky(const uint8_t a[32], const uint8_t b[32]);
int32_t pqc_rejection_early_exit_leaky(const int32_t z[16], int32_t bound);
void pqc_cmov_alias_o2_leaky(uint32_t secret, uint32_t *p, uint32_t *q);
void pqc_cmov_unswitch_o3_leaky(uint32_t secret, int32_t out[32], const int32_t in[32]);

#endif /* AUDITOR_CRYPTO_KERNELS_H */
