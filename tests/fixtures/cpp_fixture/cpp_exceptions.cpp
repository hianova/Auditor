#include <cstdlib>
#include <stdexcept>

struct BoxedOp {
    int *ptr;
    explicit BoxedOp(int *p) : ptr(p) {}
    int read_or_throw(bool fail) const {
        if (fail) throw std::runtime_error("fail");
        return *ptr;
    }
};

static int may_throw(int v) {
    if (v < 0 || v > 1000) throw std::runtime_error("range");
    return v + 1;
}

int cpp_invoke_clean(int v) {
    if (v < 0 || v > 1000) return -1;
    try {
        int r = may_throw(v);
        int a = 10;
        if (r < 0 || r > 10000) return -1;
        return a + r;
    } catch (const std::runtime_error &) {
        return -1;
    }
}

BoxedOp *cpp_invoke_null_deref(int v, int *out) {
    BoxedOp *op = static_cast<BoxedOp *>(std::malloc(sizeof(BoxedOp)));
    try {
        int r = may_throw(v);
        *out = op->read_or_throw(false) + r;
        return op;
    } catch (const std::runtime_error &) {
        std::free(op);
        return nullptr;
    }
}
