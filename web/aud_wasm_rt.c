/* Freestanding wasm32 runtime support for Auditor Web analyzer.
 * Implements a segregated boundary-tag allocator, byte-safe string ops,
 * IEEE-754 math helpers, heapsort qsort, number parsers, and vsnprintf.
 */
#include <ctype.h>
#include <limits.h>
#include <math.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define WASM_PAGE_BYTES 65536u
#define HEAP_ALIGN      16u
#define NUM_BINS        16u
#define FLAG_ALLOC      1u
#define FLAG_HAS_PREV   2u
#define BLK_MAGIC       0xA0D1704Du

extern unsigned char __heap_base;

typedef struct BlockHdr {
    uint32_t body_len; /* payload bytes, multiple of 16 */
    uint32_t prev_len; /* preceding block payload bytes (valid when FLAG_HAS_PREV) */
    uint32_t flags;
    uint32_t magic;
} BlockHdr;

typedef struct FreeLink {
    struct FreeLink *prev;
    struct FreeLink *next;
} FreeLink;

static uintptr_t g_brk_start = 0u;
static uintptr_t g_brk_end = 0u;
static BlockHdr *g_tail = NULL;
static FreeLink *g_bins[NUM_BINS];

_Noreturn void abort(void) {
    __builtin_trap();
}

/* ---- Segregated boundary-tag allocator ---- */

static size_t align_up16(size_t n) {
    return (n + (HEAP_ALIGN - 1u)) & ~(size_t)(HEAP_ALIGN - 1u);
}

static size_t size_to_bin(uint32_t body_len) {
    size_t bin = 0u;
    uint32_t v = body_len >> 4u;
    while (v > 1u && bin + 1u < NUM_BINS) {
        v >>= 1u;
        bin++;
    }
    return bin;
}

static void bin_insert(BlockHdr *hdr) {
    size_t bin = size_to_bin(hdr->body_len);
    FreeLink *node = (FreeLink *)(hdr + 1);
    node->prev = NULL;
    node->next = g_bins[bin];
    if (g_bins[bin]) g_bins[bin]->prev = node;
    g_bins[bin] = node;
}

static void bin_unlink(BlockHdr *hdr) {
    size_t bin = size_to_bin(hdr->body_len);
    FreeLink *node = (FreeLink *)(hdr + 1);
    if (node->prev) node->prev->next = node->next;
    else g_bins[bin] = node->next;
    if (node->next) node->next->prev = node->prev;
    node->prev = NULL;
    node->next = NULL;
}

static BlockHdr *next_phys(BlockHdr *hdr) {
    uintptr_t p = (uintptr_t)(hdr + 1) + hdr->body_len;
    return (p < g_brk_end) ? (BlockHdr *)p : NULL;
}

static BlockHdr *prev_phys(BlockHdr *hdr) {
    if ((hdr->flags & FLAG_HAS_PREV) == 0u) return NULL;
    uintptr_t p = (uintptr_t)hdr - sizeof(BlockHdr) - hdr->prev_len;
    return (p >= g_brk_start) ? (BlockHdr *)p : NULL;
}

static void heap_bootstrap(void) {
    if (g_brk_start != 0u) return;
    uintptr_t base = ((uintptr_t)&__heap_base + 15u) & ~(uintptr_t)15u;
    uintptr_t cur_end = (uintptr_t)__builtin_wasm_memory_size(0) * WASM_PAGE_BYTES;
    g_brk_start = base;
    g_brk_end = base;
    if (cur_end > base + sizeof(BlockHdr) + HEAP_ALIGN) {
        size_t avail = (cur_end - base) & ~(size_t)(HEAP_ALIGN - 1u);
        uint32_t body = (uint32_t)(avail - sizeof(BlockHdr));
        BlockHdr *first = (BlockHdr *)base;
        first->body_len = body;
        first->prev_len = 0u;
        first->flags = 0u;
        first->magic = BLK_MAGIC;
        g_brk_end = base + sizeof(BlockHdr) + body;
        g_tail = first;
        bin_insert(first);
    }
}

static bool heap_grow(uint32_t min_body) {
    size_t cur_pages = (size_t)__builtin_wasm_memory_size(0);
    size_t cur_end = cur_pages * WASM_PAGE_BYTES;
    size_t used_end = g_brk_end;
    size_t slack = (cur_end > used_end) ? (cur_end - used_end) : 0u;
    size_t need_total = sizeof(BlockHdr) + (size_t)min_body;
    size_t delta_bytes = (need_total > slack) ? (need_total - slack) : 0u;
    size_t pages_needed = (delta_bytes + WASM_PAGE_BYTES - 1u) / WASM_PAGE_BYTES;
    if (pages_needed < 2u) pages_needed = 2u;

    if (pages_needed > 0u) {
        long prev_pages = __builtin_wasm_memory_grow(0, (int)pages_needed);
        if (prev_pages < 0) return false;
    }
    size_t new_end = (size_t)__builtin_wasm_memory_size(0) * WASM_PAGE_BYTES;
    if (new_end <= used_end + sizeof(BlockHdr) + HEAP_ALIGN) return false;
    size_t chunk = (new_end - used_end) & ~(size_t)(HEAP_ALIGN - 1u);
    uint32_t chunk_body = (uint32_t)(chunk - sizeof(BlockHdr));

    if (g_tail && (g_tail->flags & FLAG_ALLOC) == 0u) {
        bin_unlink(g_tail);
        if (chunk <= UINT32_MAX - g_tail->body_len) {
            g_tail->body_len += (uint32_t)chunk;
            g_brk_end = used_end + chunk;
            bin_insert(g_tail);
            return true;
        }
        bin_insert(g_tail);
    }

    BlockHdr *blk = (BlockHdr *)used_end;
    blk->body_len = chunk_body;
    blk->prev_len = g_tail ? g_tail->body_len : 0u;
    blk->flags = g_tail ? FLAG_HAS_PREV : 0u;
    blk->magic = BLK_MAGIC;
    g_brk_end = used_end + sizeof(BlockHdr) + chunk_body;
    g_tail = blk;
    bin_insert(blk);
    return true;
}

static void maybe_split(BlockHdr *hdr, uint32_t want) {
    uint32_t rem = hdr->body_len - want;
    if (rem < (uint32_t)(sizeof(BlockHdr) + HEAP_ALIGN)) return;
    hdr->body_len = want;
    BlockHdr *rest = (BlockHdr *)((uintptr_t)(hdr + 1) + want);
    rest->body_len = rem - (uint32_t)sizeof(BlockHdr);
    rest->prev_len = want;
    rest->flags = FLAG_HAS_PREV;
    rest->magic = BLK_MAGIC;
    BlockHdr *after = next_phys(rest);
    if (after) {
        after->prev_len = rest->body_len;
        after->flags |= FLAG_HAS_PREV;
    } else {
        g_tail = rest;
    }
    bin_insert(rest);
}

void *malloc(size_t n) {
    heap_bootstrap();
    if (n > (size_t)UINT32_MAX - 64u) return NULL;
    uint32_t want = (uint32_t)align_up16(n ? n : 1u);
    if (want < sizeof(FreeLink)) want = (uint32_t)align_up16(sizeof(FreeLink));

    for (int attempt = 0; attempt < 2; attempt++) {
        size_t start_bin = size_to_bin(want);
        for (size_t b = start_bin; b < NUM_BINS; b++) {
            for (FreeLink *cur = g_bins[b]; cur; cur = cur->next) {
                BlockHdr *hdr = ((BlockHdr *)cur) - 1;
                if (hdr->body_len >= want) {
                    bin_unlink(hdr);
                    maybe_split(hdr, want);
                    hdr->flags |= FLAG_ALLOC;
                    return (void *)(hdr + 1);
                }
            }
        }
        if (!heap_grow(want)) return NULL;
    }
    return NULL;
}

void free(void *ptr) {
    if (!ptr) return;
    BlockHdr *hdr = ((BlockHdr *)ptr) - 1;
    if (hdr->magic != BLK_MAGIC || (hdr->flags & FLAG_ALLOC) == 0u) abort();
    hdr->flags &= ~FLAG_ALLOC;

    BlockHdr *nx = next_phys(hdr);
    if (nx && (nx->flags & FLAG_ALLOC) == 0u) {
        bin_unlink(nx);
        hdr->body_len += (uint32_t)sizeof(BlockHdr) + nx->body_len;
        BlockHdr *nx2 = next_phys(hdr);
        if (nx2) nx2->prev_len = hdr->body_len;
        else g_tail = hdr;
    }

    BlockHdr *pv = prev_phys(hdr);
    if (pv && (pv->flags & FLAG_ALLOC) == 0u) {
        bin_unlink(pv);
        pv->body_len += (uint32_t)sizeof(BlockHdr) + hdr->body_len;
        BlockHdr *after = next_phys(pv);
        if (after) after->prev_len = pv->body_len;
        else g_tail = pv;
        hdr = pv;
    }

    bin_insert(hdr);
}

void *calloc(size_t count, size_t size) {
    if (count != 0u && size > (size_t)UINT32_MAX / count) return NULL;
    size_t total = count * size;
    void *p = malloc(total);
    if (p && total > 0u) memset(p, 0, total);
    return p;
}

void *realloc(void *ptr, size_t n) {
    if (!ptr) return malloc(n);
    if (n == 0u) {
        free(ptr);
        return NULL;
    }
    if (n > (size_t)UINT32_MAX - 64u) return NULL;
    BlockHdr *hdr = ((BlockHdr *)ptr) - 1;
    if (hdr->magic != BLK_MAGIC) abort();
    uint32_t want = (uint32_t)align_up16(n);
    if (want <= hdr->body_len) {
        maybe_split(hdr, want);
        return ptr;
    }
    BlockHdr *nx = next_phys(hdr);
    if (nx && (nx->flags & FLAG_ALLOC) == 0u) {
        uint32_t combined = hdr->body_len + (uint32_t)sizeof(BlockHdr) + nx->body_len;
        if (combined >= want) {
            bin_unlink(nx);
            hdr->body_len = combined;
            BlockHdr *after = next_phys(hdr);
            if (after) after->prev_len = hdr->body_len;
            else g_tail = hdr;
            maybe_split(hdr, want);
            return ptr;
        }
    }
    void *fresh = malloc(n);
    if (!fresh) return NULL;
    memcpy(fresh, ptr, hdr->body_len);
    free(ptr);
    return fresh;
}

/* ---- Byte & String routines ---- */

void *memcpy(void *dst, const void *src, size_t n) {
    unsigned char *d = (unsigned char *)dst;
    const unsigned char *s = (const unsigned char *)src;
    for (size_t i = 0u; i < n; i++) d[i] = s[i];
    return dst;
}

void *memmove(void *dst, const void *src, size_t n) {
    unsigned char *d = (unsigned char *)dst;
    const unsigned char *s = (const unsigned char *)src;
    if (d == s || n == 0u) return dst;
    if ((uintptr_t)d < (uintptr_t)s) {
        for (size_t i = 0u; i < n; i++) d[i] = s[i];
    } else {
        for (size_t i = n; i > 0u; i--) d[i - 1u] = s[i - 1u];
    }
    return dst;
}

void *memset(void *dst, int val, size_t n) {
    unsigned char *d = (unsigned char *)dst;
    unsigned char b = (unsigned char)val;
    for (size_t i = 0u; i < n; i++) d[i] = b;
    return dst;
}

int memcmp(const void *a, const void *b, size_t n) {
    const unsigned char *pa = (const unsigned char *)a;
    const unsigned char *pb = (const unsigned char *)b;
    for (size_t i = 0u; i < n; i++) {
        if (pa[i] != pb[i]) return (int)pa[i] - (int)pb[i];
    }
    return 0;
}

size_t strlen(const char *s) {
    size_t n = 0u;
    while (s[n]) n++;
    return n;
}

size_t strnlen(const char *s, size_t maxlen) {
    size_t n = 0u;
    while (n < maxlen && s[n]) n++;
    return n;
}

int strcmp(const char *a, const char *b) {
    size_t i = 0u;
    while (a[i] && a[i] == b[i]) i++;
    return (int)(unsigned char)a[i] - (int)(unsigned char)b[i];
}

int strncmp(const char *a, const char *b, size_t n) {
    for (size_t i = 0u; i < n; i++) {
        unsigned char ca = (unsigned char)a[i];
        unsigned char cb = (unsigned char)b[i];
        if (ca != cb) return (int)ca - (int)cb;
        if (ca == 0u) return 0;
    }
    return 0;
}

int strncasecmp(const char *a, const char *b, size_t n) {
    for (size_t i = 0u; i < n; i++) {
        int ca = tolower((unsigned char)a[i]);
        int cb = tolower((unsigned char)b[i]);
        if (ca != cb) return ca - cb;
        if (ca == 0) return 0;
    }
    return 0;
}

char *strcpy(char *dst, const char *src) {
    size_t i = 0u;
    while ((dst[i] = src[i]) != '\0') i++;
    return dst;
}

char *strchr(const char *s, int ch) {
    unsigned char target = (unsigned char)ch;
    for (;; s++) {
        if ((unsigned char)*s == target) return (char *)s;
        if (*s == '\0') return NULL;
    }
}

char *strrchr(const char *s, int ch) {
    unsigned char target = (unsigned char)ch;
    const char *found = NULL;
    for (;; s++) {
        if ((unsigned char)*s == target) found = s;
        if (*s == '\0') return (char *)found;
    }
}

char *strstr(const char *haystack, const char *needle) {
    if (!*needle) return (char *)haystack;
    size_t nlen = strlen(needle);
    for (const char *p = haystack; *p; p++) {
        if (*p == *needle && strncmp(p, needle, nlen) == 0) return (char *)p;
    }
    return NULL;
}

char *strtok_r(char *str, const char *delim, char **saveptr) {
    char *cur = str ? str : *saveptr;
    if (!cur) return NULL;
    while (*cur && strchr(delim, *cur) != NULL) cur++;
    if (!*cur) {
        *saveptr = cur;
        return NULL;
    }
    char *start = cur;
    while (*cur && strchr(delim, *cur) == NULL) cur++;
    if (*cur) {
        *cur = '\0';
        *saveptr = cur + 1;
    } else {
        *saveptr = cur;
    }
    return start;
}

/* ---- IEEE-754 Math helpers ---- */

double fabs(double x) {
    uint64_t u = 0u;
    memcpy(&u, &x, sizeof(u));
    u &= UINT64_C(0x7FFFFFFFFFFFFFFF);
    double out = 0.0;
    memcpy(&out, &u, sizeof(out));
    return out;
}

static bool dbl_isfinite(double x) {
    uint64_t u = 0u;
    memcpy(&u, &x, sizeof(u));
    return ((u >> 52u) & 0x7FFu) != 0x7FFu;
}

static bool dbl_isnan(double x) {
    uint64_t u = 0u;
    memcpy(&u, &x, sizeof(u));
    return ((u >> 52u) & 0x7FFu) == 0x7FFu && (u & UINT64_C(0x000FFFFFFFFFFFFF)) != 0u;
}

static double dbl_trunc_int(double x) {
    if (!dbl_isfinite(x)) return x;
    if (fabs(x) >= 4503599627370496.0) return x; /* 2^52 */
    int64_t iv = (int64_t)x;
    return (double)iv;
}

double floor(double x) {
    double t = dbl_trunc_int(x);
    return (t > x) ? (t - 1.0) : t;
}

double ceil(double x) {
    double t = dbl_trunc_int(x);
    return (t < x) ? (t + 1.0) : t;
}

double log2(double x) {
    if (x < 0.0 || dbl_isnan(x)) return (double)NAN;
    if (x == 0.0) return -(double)INFINITY;
    if (!dbl_isfinite(x)) return (double)INFINITY;

    uint64_t bits = 0u;
    memcpy(&bits, &x, sizeof(bits));
    int exp2 = (int)((bits >> 52u) & 0x7FFu) - 1023;
    if (exp2 == -1023) {
        /* Normalize subnormal */
        x *= 4503599627370496.0; /* 2^52 */
        memcpy(&bits, &x, sizeof(bits));
        exp2 = (int)((bits >> 52u) & 0x7FFu) - 1023 - 52;
    }
    bits = (bits & UINT64_C(0x000FFFFFFFFFFFFF)) | UINT64_C(0x3FF0000000000000);
    double m = 1.0;
    memcpy(&m, &bits, sizeof(m));
    if (m > 1.4142135623730950488) {
        m *= 0.5;
        exp2 += 1;
    }
    double u = (m - 1.0) / (m + 1.0);
    double u2 = u * u;
    double p = 1.0 / 15.0;
    p = p * u2 + 1.0 / 13.0;
    p = p * u2 + 1.0 / 11.0;
    p = p * u2 + 1.0 / 9.0;
    p = p * u2 + 1.0 / 7.0;
    p = p * u2 + 1.0 / 5.0;
    p = p * u2 + 1.0 / 3.0;
    p = p * u2 + 1.0;
    double ln_m = 2.0 * u * p;
    return (double)exp2 + ln_m * 1.44269504088896340736;
}

/* ---- Heapsort qsort (O(1) stack, O(n log n) worst case) ---- */

static void swap_bytes(unsigned char *a, unsigned char *b, size_t sz) {
    if (a == b) return;
    for (size_t i = 0u; i < sz; i++) {
        unsigned char t = a[i];
        a[i] = b[i];
        b[i] = t;
    }
}

static void sift_down(unsigned char *base, size_t start, size_t end, size_t sz,
                      int (*cmp)(const void *, const void *)) {
    size_t root = start;
    for (;;) {
        size_t child = root * 2u + 1u;
        if (child >= end) break;
        size_t best = root;
        if (cmp(base + best * sz, base + child * sz) < 0) best = child;
        if (child + 1u < end && cmp(base + best * sz, base + (child + 1u) * sz) < 0) {
            best = child + 1u;
        }
        if (best == root) break;
        swap_bytes(base + root * sz, base + best * sz, sz);
        root = best;
    }
}

void qsort(void *base, size_t nmemb, size_t size, int (*cmp)(const void *, const void *)) {
    if (!base || nmemb < 2u || size == 0u || !cmp) return;
    unsigned char *arr = (unsigned char *)base;
    for (size_t i = nmemb / 2u; i > 0u; i--) {
        sift_down(arr, i - 1u, nmemb, size, cmp);
    }
    for (size_t end = nmemb; end > 1u; end--) {
        swap_bytes(arr, arr + (end - 1u) * size, size);
        sift_down(arr, 0u, end - 1u, size, cmp);
    }
}

/* ---- Numeric parsing ---- */

static int digit_val(unsigned char c) {
    if (c >= '0' && c <= '9') return (int)(c - '0');
    if (c >= 'a' && c <= 'z') return (int)(c - 'a') + 10;
    if (c >= 'A' && c <= 'Z') return (int)(c - 'A') + 10;
    return -1;
}

static unsigned long long parse_u64(const char *s, char **endptr, int base, bool *out_neg, bool *out_ovf) {
    const char *p = s;
    while (isspace((unsigned char)*p)) p++;
    bool neg = false;
    if (*p == '-') { neg = true; p++; }
    else if (*p == '+') p++;

    if (base == 0) {
        if (p[0] == '0' && (p[1] == 'x' || p[1] == 'X')) { base = 16; p += 2; }
        else if (p[0] == '0') base = 8;
        else base = 10;
    } else if (base == 16 && p[0] == '0' && (p[1] == 'x' || p[1] == 'X')) {
        p += 2;
    }

    unsigned long long acc = 0ULL;
    unsigned long long ub = (unsigned long long)base;
    bool any = false, ovf = false;
    while (*p) {
        int d = digit_val((unsigned char)*p);
        if (d < 0 || d >= base) break;
        any = true;
        if (acc > (ULLONG_MAX - (unsigned long long)d) / ub) ovf = true;
        else acc = acc * ub + (unsigned long long)d;
        p++;
    }
    if (endptr) *endptr = (char *)(any ? p : s);
    if (out_neg) *out_neg = neg;
    if (out_ovf) *out_ovf = ovf;
    return acc;
}

unsigned long long strtoull(const char *s, char **endptr, int base) {
    bool neg = false, ovf = false;
    unsigned long long v = parse_u64(s, endptr, base, &neg, &ovf);
    if (ovf) return ULLONG_MAX;
    return neg ? (0ULL - v) : v;
}

unsigned long strtoul(const char *s, char **endptr, int base) {
    bool neg = false, ovf = false;
    unsigned long long v = parse_u64(s, endptr, base, &neg, &ovf);
    if (ovf || v > (unsigned long long)ULONG_MAX) return ULONG_MAX;
    unsigned long r = (unsigned long)v;
    return neg ? (0UL - r) : r;
}

long long strtoll(const char *s, char **endptr, int base) {
    bool neg = false, ovf = false;
    unsigned long long v = parse_u64(s, endptr, base, &neg, &ovf);
    if (neg) {
        if (ovf || v > (unsigned long long)LLONG_MAX + 1ULL) return LLONG_MIN;
        if (v == (unsigned long long)LLONG_MAX + 1ULL) return LLONG_MIN;
        return -(long long)v;
    }
    if (ovf || v > (unsigned long long)LLONG_MAX) return LLONG_MAX;
    return (long long)v;
}

static double pow10_int(int e) {
    static const double pos_tab[9] = {
        1e1, 1e2, 1e4, 1e8, 1e16, 1e32, 1e64, 1e128, 1e256
    };
    bool neg = (e < 0);
    unsigned ae = neg ? (unsigned)(-e) : (unsigned)e;
    if (ae > 350u) return neg ? 0.0 : (double)INFINITY;
    double r = 1.0;
    for (int i = 0; i < 9 && ae > 0u; i++) {
        if (ae & 1u) r *= pos_tab[i];
        ae >>= 1u;
    }
    return neg ? (1.0 / r) : r;
}

double strtod(const char *s, char **endptr) {
    const char *p = s;
    while (isspace((unsigned char)*p)) p++;
    bool neg = false;
    if (*p == '-') { neg = true; p++; }
    else if (*p == '+') p++;

    double val = 0.0;
    int exp10 = 0;
    int sig = 0;
    bool any = false;
    while (isdigit((unsigned char)*p)) {
        any = true;
        if (sig < 18) {
            val = val * 10.0 + (double)(*p - '0');
            if (val != 0.0) sig++;
        } else {
            exp10++;
        }
        p++;
    }
    if (*p == '.') {
        p++;
        while (isdigit((unsigned char)*p)) {
            any = true;
            if (sig < 18) {
                val = val * 10.0 + (double)(*p - '0');
                exp10--;
                if (val != 0.0) sig++;
            }
            p++;
        }
    }
    if (!any) {
        if (endptr) *endptr = (char *)s;
        return 0.0;
    }
    if (*p == 'e' || *p == 'E') {
        const char *ep = p + 1;
        bool eneg = false;
        if (*ep == '-') { eneg = true; ep++; }
        else if (*ep == '+') ep++;
        if (isdigit((unsigned char)*ep)) {
            int eacc = 0;
            while (isdigit((unsigned char)*ep)) {
                if (eacc < 1000) eacc = eacc * 10 + (*ep - '0');
                ep++;
            }
            exp10 += eneg ? -eacc : eacc;
            p = ep;
        }
    }
    if (exp10 != 0 && val != 0.0) val *= pow10_int(exp10);
    if (endptr) *endptr = (char *)p;
    return neg ? -val : val;
}

/* ---- Compact vsnprintf / snprintf ---- */

typedef struct {
    char *dst;
    size_t cap;
    size_t len;
} OutBuf;

static void ob_put(OutBuf *ob, char c) {
    if (ob->dst && ob->cap > 0u && ob->len + 1u < ob->cap) {
        ob->dst[ob->len] = c;
    }
    ob->len++;
}

static void ob_pad(OutBuf *ob, char c, int n) {
    for (int i = 0; i < n; i++) ob_put(ob, c);
}

static void ob_putsn(OutBuf *ob, const char *s, size_t n) {
    for (size_t i = 0u; i < n; i++) ob_put(ob, s[i]);
}

static int fmt_uint(char tmp[64], unsigned long long v, unsigned base, bool upper) {
    static const char lo[] = "0123456789abcdef";
    static const char hi[] = "0123456789ABCDEF";
    const char *digits = upper ? hi : lo;
    if (v == 0ULL) {
        tmp[0] = '0';
        return 1;
    }
    int n = 0;
    while (v > 0ULL && n < 64) {
        tmp[n++] = digits[v % base];
        v /= base;
    }
    for (int i = 0; i < n / 2; i++) {
        char c = tmp[i];
        tmp[i] = tmp[n - 1 - i];
        tmp[n - 1 - i] = c;
    }
    return n;
}

static int fmt_float_buf(char out[128], double val, char spec, int prec, bool alt) {
    if (dbl_isnan(val)) {
        strcpy(out, "nan");
        return 3;
    }
    int pos = 0;
    uint64_t raw = 0u;
    memcpy(&raw, &val, sizeof(raw));
    bool neg = (raw >> 63u) != 0u;
    if (neg) {
        out[pos++] = '-';
        val = fabs(val);
    }
    if (!dbl_isfinite(val)) {
        strcpy(out + pos, "inf");
        return pos + 3;
    }
    bool is_g = (spec == 'g' || spec == 'G');
    bool is_e = (spec == 'e' || spec == 'E');
    bool upper = (spec == 'E' || spec == 'G' || spec == 'F');
    if (prec < 0) prec = 6;
    if (prec > 17) prec = 17;

    if (val == 0.0) {
        if (is_g && !alt) {
            out[pos++] = '0';
            out[pos] = '\0';
            return pos;
        }
        out[pos++] = '0';
        if (prec > 0 || alt) {
            out[pos++] = '.';
            int zc = is_g ? (prec > 1 ? prec - 1 : 0) : prec;
            for (int i = 0; i < zc; i++) out[pos++] = '0';
        }
        if (is_e) {
            out[pos++] = upper ? 'E' : 'e';
            out[pos++] = '+';
            out[pos++] = '0';
            out[pos++] = '0';
        }
        out[pos] = '\0';
        return pos;
    }

    int exp10 = 0;
    double norm = val;
    while (norm >= 10.0 && exp10 < 310) { norm *= 0.1; exp10++; }
    while (norm < 1.0 && exp10 > -310) { norm *= 10.0; exp10--; }

    bool use_exp = is_e || (is_g && (exp10 < -4 || exp10 >= (prec > 0 ? prec : 1)));
    int sig_digits = is_g ? (prec > 0 ? prec : 1) : (use_exp ? (prec + 1) : (exp10 + 1 + prec));
    if (sig_digits < 1) sig_digits = 1;
    if (sig_digits > 17) sig_digits = 17;

    /* Extract decimal digits with rounding */
    double scaled = norm * pow10_int(sig_digits - 1);
    unsigned long long mant = (unsigned long long)(scaled + 0.5);
    unsigned long long carry_lim = 1ULL;
    for (int i = 0; i < sig_digits; i++) carry_lim *= 10ULL;
    if (mant >= carry_lim) {
        mant /= 10ULL;
        exp10++;
        if (is_g) use_exp = (exp10 < -4 || exp10 >= (prec > 0 ? prec : 1));
    }

    char digs[32];
    int nd = fmt_uint(digs, mant, 10u, false);
    if (nd < sig_digits) {
        memmove(digs + (sig_digits - nd), digs, (size_t)nd);
        memset(digs, '0', (size_t)(sig_digits - nd));
        nd = sig_digits;
    }

    if (use_exp) {
        int end = nd;
        if (is_g && !alt) {
            while (end > 1 && digs[end - 1] == '0') end--;
        }
        out[pos++] = digs[0];
        if (end > 1 || alt) {
            out[pos++] = '.';
            for (int i = 1; i < end; i++) out[pos++] = digs[i];
        }
        out[pos++] = upper ? 'E' : 'e';
        out[pos++] = (exp10 < 0) ? '-' : '+';
        int ae = (exp10 < 0) ? -exp10 : exp10;
        if (ae >= 100) out[pos++] = (char)('0' + (ae / 100));
        out[pos++] = (char)('0' + ((ae / 10) % 10));
        out[pos++] = (char)('0' + (ae % 10));
    } else {
        int int_len = exp10 + 1;
        if (int_len <= 0) {
            out[pos++] = '0';
            int end = nd;
            if (is_g && !alt) {
                while (end > 0 && digs[end - 1] == '0') end--;
            }
            if (end > 0 || alt) {
                out[pos++] = '.';
                for (int i = 0; i < -int_len; i++) out[pos++] = '0';
                for (int i = 0; i < end; i++) out[pos++] = digs[i];
            }
        } else {
            for (int i = 0; i < int_len; i++) {
                out[pos++] = (i < nd) ? digs[i] : '0';
            }
            int end = nd;
            if (is_g && !alt) {
                while (end > int_len && digs[end - 1] == '0') end--;
            }
            if (end > int_len || alt) {
                out[pos++] = '.';
                for (int i = int_len; i < end; i++) out[pos++] = digs[i];
            }
        }
    }
    out[pos] = '\0';
    return pos;
}

int vsnprintf(char *dst, size_t cap, const char *fmt, va_list ap) {
    OutBuf ob = { dst, cap, 0u };
    for (const char *p = fmt; p && *p; p++) {
        if (*p != '%') {
            ob_put(&ob, *p);
            continue;
        }
        p++;
        bool left = false, plus = false, space = false, zero = false, alt = false;
        for (;;) {
            if (*p == '-') { left = true; p++; }
            else if (*p == '+') { plus = true; p++; }
            else if (*p == ' ') { space = true; p++; }
            else if (*p == '0') { zero = true; p++; }
            else if (*p == '#') { alt = true; p++; }
            else break;
        }
        int width = 0;
        if (*p == '*') { width = va_arg(ap, int); p++; }
        else while (isdigit((unsigned char)*p)) { width = width * 10 + (*p - '0'); p++; }

        int prec = -1;
        if (*p == '.') {
            p++;
            prec = 0;
            if (*p == '*') { prec = va_arg(ap, int); p++; }
            else while (isdigit((unsigned char)*p)) { prec = prec * 10 + (*p - '0'); p++; }
        }

        int len_mod = 0; /* 1=l, 2=ll, 3=z */
        if (*p == 'l') {
            p++;
            if (*p == 'l') { len_mod = 2; p++; }
            else len_mod = 1;
        } else if (*p == 'z') {
            len_mod = 3;
            p++;
        } else if (*p == 'h') {
            p++;
            if (*p == 'h') p++;
        }

        char sp = *p;
        if (!sp) break;
        if (sp == '%') { ob_put(&ob, '%'); continue; }
        if (sp == 'c') {
            char ch = (char)va_arg(ap, int);
            if (!left && width > 1) ob_pad(&ob, ' ', width - 1);
            ob_put(&ob, ch);
            if (left && width > 1) ob_pad(&ob, ' ', width - 1);
            continue;
        }
        if (sp == 's') {
            const char *s = va_arg(ap, const char *);
            if (!s) s = "(null)";
            size_t sl = (prec >= 0) ? strnlen(s, (size_t)prec) : strlen(s);
            int pad = (width > (int)sl) ? (width - (int)sl) : 0;
            if (!left) ob_pad(&ob, ' ', pad);
            ob_putsn(&ob, s, sl);
            if (left) ob_pad(&ob, ' ', pad);
            continue;
        }
        if (sp == 'f' || sp == 'F' || sp == 'e' || sp == 'E' || sp == 'g' || sp == 'G') {
            double fv = va_arg(ap, double);
            char fbuf[128];
            int fl = fmt_float_buf(fbuf, fv, sp, prec, alt);
            int pad = (width > fl) ? (width - fl) : 0;
            if (!left) ob_pad(&ob, zero ? '0' : ' ', pad);
            ob_putsn(&ob, fbuf, (size_t)fl);
            if (left) ob_pad(&ob, ' ', pad);
            continue;
        }
        if (sp == 'd' || sp == 'i' || sp == 'u' || sp == 'x' || sp == 'X' || sp == 'o' || sp == 'p') {
            char nbuf[64];
            const char *pfx = "";
            unsigned base = (sp == 'x' || sp == 'X' || sp == 'p') ? 16u : (sp == 'o' ? 8u : 10u);
            unsigned long long uv = 0ULL;
            if (sp == 'd' || sp == 'i') {
                long long sv = (len_mod == 2) ? va_arg(ap, long long)
                             : (len_mod == 1) ? (long long)va_arg(ap, long)
                             : (len_mod == 3) ? (long long)va_arg(ap, ptrdiff_t)
                                              : (long long)va_arg(ap, int);
                if (sv < 0) {
                    pfx = "-";
                    uv = (unsigned long long)(-(sv + 1LL)) + 1ULL;
                } else {
                    if (plus) pfx = "+";
                    else if (space) pfx = " ";
                    uv = (unsigned long long)sv;
                }
            } else if (sp == 'p') {
                uv = (unsigned long long)(uintptr_t)va_arg(ap, void *);
                pfx = "0x";
            } else {
                uv = (len_mod == 2) ? va_arg(ap, unsigned long long)
                   : (len_mod == 1) ? (unsigned long long)va_arg(ap, unsigned long)
                   : (len_mod == 3) ? (unsigned long long)va_arg(ap, size_t)
                                    : (unsigned long long)va_arg(ap, unsigned int);
                if (alt && uv != 0ULL) {
                    if (sp == 'x') pfx = "0x";
                    else if (sp == 'X') pfx = "0X";
                    else if (sp == 'o') pfx = "0";
                }
            }
            int nl = fmt_uint(nbuf, uv, base, sp == 'X');
            int zpad = (prec > nl) ? (prec - nl) : 0;
            int plen = (int)strlen(pfx);
            int total = plen + zpad + nl;
            int pad = (width > total) ? (width - total) : 0;
            if (!left && !(zero && prec < 0)) ob_pad(&ob, ' ', pad);
            ob_putsn(&ob, pfx, (size_t)plen);
            if (!left && zero && prec < 0) ob_pad(&ob, '0', pad);
            ob_pad(&ob, '0', zpad);
            ob_putsn(&ob, nbuf, (size_t)nl);
            if (left) ob_pad(&ob, ' ', pad);
            continue;
        }
        ob_put(&ob, '%');
        ob_put(&ob, sp);
    }
    if (ob.dst && ob.cap > 0u) {
        size_t end = (ob.len < ob.cap) ? ob.len : (ob.cap - 1u);
        ob.dst[end] = '\0';
    }
    return (int)ob.len;
}

int snprintf(char *dst, size_t cap, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    int r = vsnprintf(dst, cap, fmt, ap);
    va_end(ap);
    return r;
}
