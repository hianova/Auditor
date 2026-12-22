#include <cstdint>
#include <cstdlib>

struct BaseHandler {
    int slots[4];
    virtual ~BaseHandler() = default;
    virtual int compute(int x, int d) const {
        if (d == 0) return x;
        return x / d;
    }
};

struct DerivedHandler : public BaseHandler {
    int extra;
    DerivedHandler(int e) : extra(e) {
        for (int i = 0; i < 4; i++) slots[i] = i + e;
    }
    int compute(int x, int d) const override {
        if (d == 0) return extra;
        return (x + extra) / d;
    }
};

// Clean safe C++ functions (MUST produce 0 false positives)
int cpp_safe_virtual_and_guard(const BaseHandler *h, int x, int d) {
    if (!h) return -1;
    if (d == 0) return 0;
    return h->compute(x, d);
}

int cpp_safe_heap_oob_guarded(int idx) {
    int *buf = static_cast<int *>(std::malloc(4 * sizeof(int)));
    if (!buf) return -1;
    buf[0] = 10;
    int v = (idx >= 0 && idx < 4) ? buf[idx] : 0;
    std::free(buf);
    return v;
}

int cpp_safe_shift_guarded(uint32_t x, uint32_t sh) {
    if (sh >= 32) return 0;
    return static_cast<int>(x << sh);
}

// Seeded C++ bugs (EVERY one MUST be caught)
DerivedHandler *cpp_bug_null_deref_class(int val) {
    DerivedHandler *p = static_cast<DerivedHandler *>(std::malloc(sizeof(DerivedHandler)));
    p->extra = val;
    return p;
}

BaseHandler *cpp_bug_gep_oob(int val) {
    BaseHandler *b = static_cast<BaseHandler *>(std::malloc(sizeof(int)));
    if (!b) return nullptr;
    b->slots[3] = val;
    return b;
}

int cpp_bug_div_zero(int x, int d) {
    return x / d;
}

uint32_t cpp_bug_shift_ub(uint32_t x, uint32_t s) {
    return x << s;
}

int cpp_bug_uaf() {
    int *p = static_cast<int *>(std::malloc(16));
    if (!p) return 0;
    *p = 7;
    std::free(p);
    return *p;
}

int cpp_bug_nsw_overflow(int a, int b) {
    return a + b;
}
