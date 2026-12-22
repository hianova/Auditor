#include "auditor.h"

#include <ctype.h>
#include <limits.h>
#include <stdarg.h>
#ifdef AUD_WASM_FREESTANDING
typedef ptrdiff_t ssize_t;
#else
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <pthread.h>
#include <regex.h>
#include <spawn.h>
#include <stdatomic.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

extern char **environ;
#endif

/* ---- Memory helpers ---- */
void *aud_xmalloc(size_t sz) {
    void *p = malloc(sz ? sz : 1);
    if (!p) abort();
    return p;
}

void *aud_xcalloc(size_t n, size_t sz) {
    void *p = calloc(n ? n : 1, sz ? sz : 1);
    if (!p) abort();
    return p;
}

void *aud_xrealloc(void *ptr, size_t sz) {
    void *p = realloc(ptr, sz ? sz : 1);
    if (!p) abort();
    return p;
}

char *aud_xstrdup(const char *s) {
    if (!s) s = "";
    size_t n = strlen(s);
    char *p = aud_xmalloc(n + 1);
    memcpy(p, s, n + 1);
    return p;
}

char *aud_xstrndup(const char *s, size_t n) {
    if (!s) return aud_xstrdup("");
    size_t len = strnlen(s, n);
    char *p = aud_xmalloc(len + 1);
    memcpy(p, s, len);
    p[len] = '\0';
    return p;
}

/* ---- Growable string ---- */
void aud_sb_init(AudStr *sb) {
    sb->len = 0;
    sb->cap = 64;
    sb->data = aud_xmalloc(sb->cap);
    sb->data[0] = '\0';
}

void aud_sb_free(AudStr *sb) {
    free(sb->data);
    sb->data = NULL;
    sb->len = sb->cap = 0;
}

char *aud_sb_take(AudStr *sb) {
    char *r = sb->data ? sb->data : aud_xstrdup("");
    sb->data = NULL;
    sb->len = sb->cap = 0;
    return r;
}

static void sb_grow(AudStr *sb, size_t add) {
    if (!sb->data) aud_sb_init(sb);
    if (sb->len + add + 1 <= sb->cap) return;
    size_t nc = sb->cap ? sb->cap : 64;
    while (nc < sb->len + add + 1) nc *= 2;
    sb->data = aud_xrealloc(sb->data, nc);
    sb->cap = nc;
}

void aud_sb_putc(AudStr *sb, char c) {
    sb_grow(sb, 1);
    sb->data[sb->len++] = c;
    sb->data[sb->len] = '\0';
}

void aud_sb_putsn(AudStr *sb, const char *s, size_t n) {
    if (!s || n == 0) return;
    sb_grow(sb, n);
    memcpy(sb->data + sb->len, s, n);
    sb->len += n;
    sb->data[sb->len] = '\0';
}

void aud_sb_puts(AudStr *sb, const char *s) {
    if (s) aud_sb_putsn(sb, s, strlen(s));
}

static void sb_vprintf(AudStr *sb, const char *fmt, va_list ap) {
    va_list ap2; va_copy(ap2, ap);
    int need = vsnprintf(NULL, 0, fmt, ap);
    if (need > 0) {
        sb_grow(sb, (size_t)need);
        vsnprintf(sb->data + sb->len, (size_t)need + 1, fmt, ap2);
        sb->len += (size_t)need;
    }
    va_end(ap2);
}

void aud_sb_printf(AudStr *sb, const char *fmt, ...) {
    va_list ap; va_start(ap, fmt); sb_vprintf(sb, fmt, ap); va_end(ap);
}

void aud_sb_trim(AudStr *sb) {
    if (!sb->data || sb->len == 0) return;
    size_t a = 0;
    while (a < sb->len && isspace((unsigned char)sb->data[a])) a++;
    size_t b = sb->len;
    while (b > a && isspace((unsigned char)sb->data[b - 1])) b--;
    if (a > 0 && b > a) memmove(sb->data, sb->data + a, b - a);
    sb->len = b - a;
    sb->data[sb->len] = '\0';
}

char *aud_fmt(const char *fmt, ...) {
    AudStr sb; aud_sb_init(&sb);
    va_list ap; va_start(ap, fmt); sb_vprintf(&sb, fmt, ap); va_end(ap);
    return aud_sb_take(&sb);
}

/* ---- String vector ---- */
void aud_sv_init(AudStrVec *v) {
    v->items = NULL;
    v->len = v->cap = 0;
}

void aud_sv_clear(AudStrVec *v) {
    for (size_t i = 0; i < v->len; i++) free(v->items[i]);
    v->len = 0;
}

void aud_sv_free(AudStrVec *v) {
    aud_sv_clear(v);
    free(v->items);
    v->items = NULL;
    v->cap = 0;
}

void aud_sv_push_owned(AudStrVec *v, char *s) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->items = aud_xrealloc(v->items, v->cap * sizeof(char *));
    }
    v->items[v->len++] = s;
}

void aud_sv_push(AudStrVec *v, const char *s) {
    aud_sv_push_owned(v, aud_xstrdup(s ? s : ""));
}

void aud_sv_pushf(AudStrVec *v, const char *fmt, ...) {
    AudStr sb; aud_sb_init(&sb);
    va_list ap; va_start(ap, fmt); sb_vprintf(&sb, fmt, ap); va_end(ap);
    aud_sv_push_owned(v, aud_sb_take(&sb));
}

void aud_split_lines(const char *text, AudStrVec *out) {
    aud_sv_init(out);
    if (!text) return;
    const char *p = text;
    while (*p) {
        const char *nl = strchr(p, '\n');
        size_t len = nl ? (size_t)(nl - p) : strlen(p);
        if (len > 0 && p[len - 1] == '\r') len--;
        aud_sv_push_owned(out, aud_xstrndup(p, len));
        if (!nl) break;
        p = nl + 1;
    }
}

bool aud_sv_contains(const AudStrVec *v, const char *s) {
    if (!s) return false;
    for (size_t i = 0; i < v->len; i++) {
        if (strcmp(v->items[i], s) == 0) return true;
    }
    return false;
}

void aud_sv_push_unique(AudStrVec *v, const char *s) {
    if (s && !aud_sv_contains(v, s)) aud_sv_push(v, s);
}

static int cmp_str_ptr(const void *a, const void *b) {
    const char *sa = *(const char *const *)a;
    const char *sb = *(const char *const *)b;
    return strcmp(sa, sb);
}

void aud_sv_sort(AudStrVec *v) {
    if (v->len > 1) qsort(v->items, v->len, sizeof(char *), cmp_str_ptr);
}

void aud_sv_sort_dedup(AudStrVec *v) {
    if (v->len <= 1) return;
    aud_sv_sort(v);
    size_t w = 1;
    for (size_t i = 1; i < v->len; i++) {
        if (strcmp(v->items[i], v->items[w - 1]) == 0) {
            free(v->items[i]);
        } else {
            v->items[w++] = v->items[i];
        }
    }
    v->len = w;
}

char *aud_sv_join(const AudStrVec *v, const char *sep) {
    AudStr sb;
    aud_sb_init(&sb);
    for (size_t i = 0; i < v->len; i++) {
        if (i > 0 && sep) aud_sb_puts(&sb, sep);
        aud_sb_puts(&sb, v->items[i]);
    }
    return aud_sb_take(&sb);
}

/* ---- Pointer vector ---- */
void aud_pv_init(AudPtrVec *v) {
    v->items = NULL;
    v->len = v->cap = 0;
}

void aud_pv_free(AudPtrVec *v, void (*dtor)(void *)) {
    if (dtor) {
        for (size_t i = 0; i < v->len; i++) dtor(v->items[i]);
    }
    free(v->items);
    v->items = NULL;
    v->len = v->cap = 0;
}

void aud_pv_push(AudPtrVec *v, void *p) {
    if (v->len == v->cap) {
        v->cap = v->cap ? v->cap * 2 : 8;
        v->items = aud_xrealloc(v->items, v->cap * sizeof(void *));
    }
    v->items[v->len++] = p;
}

/* ---- Hash Map ---- */
static uint64_t fnv1a(const char *s) {
    uint64_t h = 14695981039346656037ULL;
    for (const unsigned char *p = (const unsigned char *)s; *p; p++) {
        h ^= *p;
        h *= 1099511628211ULL;
    }
    return h ? h : 1;
}

void aud_map_init(AudMap *m) {
    m->slots = NULL;
    m->cap = m->len = m->tombs = 0;
}

void aud_map_free(AudMap *m, void (*val_dtor)(void *)) {
    for (size_t i = 0; i < m->cap; i++) {
        if (m->slots[i].state == 1) {
            free(m->slots[i].key);
            if (val_dtor && m->slots[i].val) val_dtor(m->slots[i].val);
        }
    }
    free(m->slots);
    m->slots = NULL;
    m->cap = m->len = m->tombs = 0;
}

static void map_rehash(AudMap *m, size_t new_cap) {
    AudMapSlot *ns = aud_xcalloc(new_cap, sizeof(AudMapSlot));
    size_t mask = new_cap - 1;
    for (size_t i = 0; i < m->cap; i++) {
        if (m->slots[i].state != 1) continue;
        size_t idx = (size_t)(m->slots[i].hash & mask);
        while (ns[idx].state == 1) idx = (idx + 1) & mask;
        ns[idx] = m->slots[i];
    }
    free(m->slots);
    m->slots = ns;
    m->cap = new_cap;
    m->tombs = 0;
}

static ssize_t map_find_slot(const AudMap *m, const char *key, uint64_t h, bool *found) {
    *found = false;
    if (m->cap == 0) return -1;
    size_t mask = m->cap - 1;
    size_t idx = (size_t)(h & mask);
    ssize_t first_tomb = -1;
    for (;;) {
        const AudMapSlot *s = &m->slots[idx];
        if (s->state == 0) return first_tomb >= 0 ? first_tomb : (ssize_t)idx;
        if (s->state == 2) {
            if (first_tomb < 0) first_tomb = (ssize_t)idx;
        } else if (s->hash == h && strcmp(s->key, key) == 0) {
            *found = true;
            return (ssize_t)idx;
        }
        idx = (idx + 1) & mask;
    }
}

void *aud_map_get(const AudMap *m, const char *key) {
    if (!key || m->len == 0) return NULL;
    bool found = false;
    ssize_t idx = map_find_slot(m, key, fnv1a(key), &found);
    return found ? m->slots[idx].val : NULL;
}

bool aud_map_has(const AudMap *m, const char *key) {
    if (!key || m->len == 0) return false;
    bool found = false;
    (void)map_find_slot(m, key, fnv1a(key), &found);
    return found;
}

bool aud_map_set(AudMap *m, const char *key, void *val) {
    if (!key) return false;
    if (m->cap == 0) map_rehash(m, 32);
    else if ((m->len + m->tombs + 1) * 10 >= m->cap * 7) map_rehash(m, m->cap * 2);
    uint64_t h = fnv1a(key);
    bool found = false;
    ssize_t idx = map_find_slot(m, key, h, &found);
    if (found) {
        m->slots[idx].val = val;
        return false;
    }
    if (m->slots[idx].state == 2) m->tombs--;
    m->slots[idx].key = aud_xstrdup(key);
    m->slots[idx].val = val;
    m->slots[idx].hash = h;
    m->slots[idx].state = 1;
    m->len++;
    return true;
}

bool aud_map_del(AudMap *m, const char *key) {
    if (!key || m->len == 0) return false;
    bool found = false;
    ssize_t idx = map_find_slot(m, key, fnv1a(key), &found);
    if (!found) return false;
    free(m->slots[idx].key);
    m->slots[idx].key = NULL;
    m->slots[idx].val = NULL;
    m->slots[idx].state = 2;
    m->len--;
    m->tombs++;
    return true;
}

AudPtrVec *aud_map_bucket(AudMap *m, AudStrVec *keys, const char *key) {
    AudPtrVec *pv = aud_map_get(m, key);
    if (!pv) {
        pv = aud_xcalloc(1, sizeof(AudPtrVec));
        aud_map_set(m, key, pv);
        if (keys) aud_sv_push(keys, key);
    }
    return pv;
}

void aud_map_free_pv(AudMap *m, void (*item_free)(void *)) {
    for (size_t i = 0; i < m->cap; i++) {
        if (m->slots[i].state == 1 && m->slots[i].val) {
            aud_pv_free((AudPtrVec *)m->slots[i].val, item_free);
            free(m->slots[i].val);
        }
    }
    aud_map_free(m, NULL);
}

void aud_i128_str(__int128 v, char out[48]) {
    if (v == 0) { strcpy(out, "0"); return; }
    bool neg = v < 0;
    unsigned __int128 uv = neg ? (unsigned __int128)(-(v + 1)) + 1u : (unsigned __int128)v;
    char tmp[48];
    int n = 0;
    while (uv > 0) { tmp[n++] = (char)('0' + (int)(uv % 10u)); uv /= 10u; }
    int pos = 0;
    if (neg) out[pos++] = '-';
    while (n > 0) out[pos++] = tmp[--n];
    out[pos] = '\0';
}

/* ---- JSON DOM ---- */
static AudJson *jnew(AudJsonKind k) {
    AudJson *j = aud_xcalloc(1, sizeof(AudJson));
    j->kind = k;
    return j;
}

AudJson *aud_jnull(void) { return jnew(AUD_JSON_NULL); }
AudJson *aud_jbool(bool b) { AudJson *j = jnew(AUD_JSON_BOOL); j->u.bval = b; return j; }
AudJson *aud_jint(int64_t v) { AudJson *j = jnew(AUD_JSON_INT); j->u.ival = v; return j; }
AudJson *aud_jdbl(double v) { AudJson *j = jnew(AUD_JSON_DBL); j->u.dval = v; return j; }
AudJson *aud_jstr(const char *s) { AudJson *j = jnew(AUD_JSON_STR); j->u.sval = aud_xstrdup(s ? s : ""); return j; }
AudJson *aud_jarr(void) { return jnew(AUD_JSON_ARR); }
AudJson *aud_jobj(void) { return jnew(AUD_JSON_OBJ); }

void aud_jfree(AudJson *j) {
    if (!j) return;
    switch (j->kind) {
        case AUD_JSON_STR: free(j->u.sval); break;
        case AUD_JSON_ARR:
            for (size_t i = 0; i < j->u.arr.len; i++) aud_jfree(j->u.arr.items[i]);
            free(j->u.arr.items);
            break;
        case AUD_JSON_OBJ:
            for (size_t i = 0; i < j->u.obj.len; i++) {
                free(j->u.obj.keys[i]);
                aud_jfree(j->u.obj.vals[i]);
            }
            free(j->u.obj.keys);
            free(j->u.obj.vals);
            break;
        default: break;
    }
    free(j);
}

AudJson *aud_jclone(const AudJson *j) {
    if (!j) return aud_jnull();
    switch (j->kind) {
        case AUD_JSON_NULL: return aud_jnull();
        case AUD_JSON_BOOL: return aud_jbool(j->u.bval);
        case AUD_JSON_INT: return aud_jint(j->u.ival);
        case AUD_JSON_DBL: return aud_jdbl(j->u.dval);
        case AUD_JSON_STR: return aud_jstr(j->u.sval);
        case AUD_JSON_ARR: {
            AudJson *a = aud_jarr();
            for (size_t i = 0; i < j->u.arr.len; i++) aud_jarr_push(a, aud_jclone(j->u.arr.items[i]));
            return a;
        }
        case AUD_JSON_OBJ: {
            AudJson *o = aud_jobj();
            for (size_t i = 0; i < j->u.obj.len; i++) aud_jobj_set(o, j->u.obj.keys[i], aud_jclone(j->u.obj.vals[i]));
            return o;
        }
    }
    return aud_jnull();
}

void aud_jarr_push(AudJson *arr, AudJson *item) {
    if (!arr || arr->kind != AUD_JSON_ARR) { aud_jfree(item); return; }
    if (!arr->u.arr.items || arr->u.arr.len == arr->u.arr.cap) {
        arr->u.arr.cap = arr->u.arr.cap ? arr->u.arr.cap * 2 : 8;
        arr->u.arr.items = aud_xrealloc(arr->u.arr.items, arr->u.arr.cap * sizeof(AudJson *));
    }
    arr->u.arr.items[arr->u.arr.len++] = item ? item : aud_jnull();
}

void aud_jobj_set(AudJson *obj, const char *key, AudJson *val) {
    if (!obj || obj->kind != AUD_JSON_OBJ || !key) { aud_jfree(val); return; }
    for (size_t i = 0; i < obj->u.obj.len; i++) {
        if (strcmp(obj->u.obj.keys[i], key) == 0) {
            aud_jfree(obj->u.obj.vals[i]);
            obj->u.obj.vals[i] = val ? val : aud_jnull();
            return;
        }
    }
    if (obj->u.obj.len == obj->u.obj.cap) {
        obj->u.obj.cap = obj->u.obj.cap ? obj->u.obj.cap * 2 : 8;
        obj->u.obj.keys = aud_xrealloc(obj->u.obj.keys, obj->u.obj.cap * sizeof(char *));
        obj->u.obj.vals = aud_xrealloc(obj->u.obj.vals, obj->u.obj.cap * sizeof(AudJson *));
    }
    obj->u.obj.keys[obj->u.obj.len] = aud_xstrdup(key);
    obj->u.obj.vals[obj->u.obj.len] = val ? val : aud_jnull();
    obj->u.obj.len++;
}

void aud_jobj_del(AudJson *obj, const char *key) {
    if (!obj || obj->kind != AUD_JSON_OBJ || !key) return;
    for (size_t i = 0; i < obj->u.obj.len; i++) {
        if (strcmp(obj->u.obj.keys[i], key) == 0) {
            free(obj->u.obj.keys[i]);
            aud_jfree(obj->u.obj.vals[i]);
            for (size_t k = i + 1; k < obj->u.obj.len; k++) {
                obj->u.obj.keys[k - 1] = obj->u.obj.keys[k];
                obj->u.obj.vals[k - 1] = obj->u.obj.vals[k];
            }
            obj->u.obj.len--;
            return;
        }
    }
}

AudJson *aud_jobj_get(const AudJson *obj, const char *key) {
    if (!obj || obj->kind != AUD_JSON_OBJ || !key) return NULL;
    for (size_t i = 0; i < obj->u.obj.len; i++) {
        if (strcmp(obj->u.obj.keys[i], key) == 0) return obj->u.obj.vals[i];
    }
    return NULL;
}

AudJson *aud_jarr_from_sv(const AudStrVec *v) {
    AudJson *a = aud_jarr();
    if (v) for (size_t i = 0; i < v->len; i++) aud_jarr_push(a, aud_jstr(v->items[i]));
    return a;
}

AudJson *aud_jpack(const char *spec, ...) {
    AudJson *o = aud_jobj();
    va_list ap; va_start(ap, spec);
    for (const char *p = spec ? spec : ""; *p; p++) {
        const char *k = va_arg(ap, const char *);
        AudJson *v = NULL;
        if (*p == 's') v = aud_jstr(va_arg(ap, const char *));
        else if (*p == 'S') { char *s = va_arg(ap, char *); v = aud_jstr(s); free(s); }
        else if (*p == 'i') v = aud_jint(va_arg(ap, int64_t));
        else if (*p == 'b') v = aud_jbool(va_arg(ap, int) != 0);
        else if (*p == 'o') v = va_arg(ap, AudJson *);
        else if (*p == 'O') v = aud_jclone(va_arg(ap, const AudJson *));
        else if (*p == 'v') v = aud_jarr_from_sv(va_arg(ap, const AudStrVec *));
        else if (*p == 'n') v = aud_jnull();
        if (v) aud_jobj_set(o, k, v);
    }
    va_end(ap);
    return o;
}

const char *aud_jobj_str(const AudJson *obj, const char *key, const char *def) {
    AudJson *v = aud_jobj_get(obj, key);
    return (v && v->kind == AUD_JSON_STR) ? v->u.sval : def;
}

int64_t aud_jobj_int(const AudJson *obj, const char *key, int64_t def) {
    AudJson *v = aud_jobj_get(obj, key);
    if (!v) return def;
    if (v->kind == AUD_JSON_INT) return v->u.ival;
    if (v->kind == AUD_JSON_DBL) return (int64_t)v->u.dval;
    return def;
}

bool aud_jobj_bool(const AudJson *obj, const char *key, bool def) {
    AudJson *v = aud_jobj_get(obj, key);
    return (v && v->kind == AUD_JSON_BOOL) ? v->u.bval : def;
}

/* ---- JSON serializer ---- */
static void jdump_str(AudStr *sb, const char *s) {
    aud_sb_putc(sb, '"');
    for (const unsigned char *p = (const unsigned char *)(s ? s : ""); *p; p++) {
        unsigned char c = *p;
        if (c == '"') aud_sb_puts(sb, "\\\"");
        else if (c == '\\') aud_sb_puts(sb, "\\\\");
        else if (c == '\b') aud_sb_puts(sb, "\\b");
        else if (c == '\f') aud_sb_puts(sb, "\\f");
        else if (c == '\n') aud_sb_puts(sb, "\\n");
        else if (c == '\r') aud_sb_puts(sb, "\\r");
        else if (c == '\t') aud_sb_puts(sb, "\\t");
        else if (c < 0x20) aud_sb_printf(sb, "\\u%04x", (unsigned)c);
        else aud_sb_putc(sb, (char)c);
    }
    aud_sb_putc(sb, '"');
}

typedef struct { const char *k; AudJson *v; } JPair;
static int cmp_jpair(const void *a, const void *b) {
    return strcmp(((const JPair *)a)->k, ((const JPair *)b)->k);
}

static void jdump_rec(const AudJson *j, AudStr *sb, bool pretty, bool sort_keys, size_t depth) {
    if (!j) { aud_sb_puts(sb, "null"); return; }
    switch (j->kind) {
        case AUD_JSON_NULL: aud_sb_puts(sb, "null"); break;
        case AUD_JSON_BOOL: aud_sb_puts(sb, j->u.bval ? "true" : "false"); break;
        case AUD_JSON_INT: aud_sb_printf(sb, "%lld", (long long)j->u.ival); break;
        case AUD_JSON_DBL: {
            char buf[64];
            snprintf(buf, sizeof(buf), "%.6g", j->u.dval);
            /* Keep fractional look if needed; use %.15g if precision lost */
            double back = strtod(buf, NULL);
            if (back != j->u.dval) snprintf(buf, sizeof(buf), "%.15g", j->u.dval);
            aud_sb_puts(sb, buf);
            break;
        }
        case AUD_JSON_STR: jdump_str(sb, j->u.sval); break;
        case AUD_JSON_ARR: {
            if (j->u.arr.len == 0) { aud_sb_puts(sb, "[]"); break; }
            aud_sb_putc(sb, '[');
            for (size_t i = 0; i < j->u.arr.len; i++) {
                if (i > 0) aud_sb_putc(sb, ',');
                if (pretty) {
                    aud_sb_putc(sb, '\n');
                    for (size_t d = 0; d < (depth + 1) * 2; d++) aud_sb_putc(sb, ' ');
                }
                jdump_rec(j->u.arr.items[i], sb, pretty, sort_keys, depth + 1);
            }
            if (pretty) {
                aud_sb_putc(sb, '\n');
                for (size_t d = 0; d < depth * 2; d++) aud_sb_putc(sb, ' ');
            }
            aud_sb_putc(sb, ']');
            break;
        }
        case AUD_JSON_OBJ: {
            size_t n = j->u.obj.len;
            if (n == 0) { aud_sb_puts(sb, "{}"); break; }
            JPair *pairs = aud_xmalloc(n * sizeof(JPair));
            for (size_t i = 0; i < n; i++) {
                pairs[i].k = j->u.obj.keys[i];
                pairs[i].v = j->u.obj.vals[i];
            }
            if (sort_keys) qsort(pairs, n, sizeof(JPair), cmp_jpair);
            aud_sb_putc(sb, '{');
            for (size_t i = 0; i < n; i++) {
                if (i > 0) aud_sb_putc(sb, ',');
                if (pretty) {
                    aud_sb_putc(sb, '\n');
                    for (size_t d = 0; d < (depth + 1) * 2; d++) aud_sb_putc(sb, ' ');
                }
                jdump_str(sb, pairs[i].k);
                aud_sb_puts(sb, pretty ? ": " : ":");
                jdump_rec(pairs[i].v, sb, pretty, sort_keys, depth + 1);
            }
            if (pretty) {
                aud_sb_putc(sb, '\n');
                for (size_t d = 0; d < depth * 2; d++) aud_sb_putc(sb, ' ');
            }
            aud_sb_putc(sb, '}');
            free(pairs);
            break;
        }
    }
}

char *aud_json_dump(const AudJson *j, bool pretty, bool sort_keys) {
    AudStr sb;
    aud_sb_init(&sb);
    jdump_rec(j, &sb, pretty, sort_keys, 0);
    return aud_sb_take(&sb);
}

/* ---- JSON parser ---- */
typedef struct { const char *p; } JParser;

static void jp_ws(JParser *jp) {
    while (*jp->p && isspace((unsigned char)*jp->p)) jp->p++;
}

static char *jp_parse_str(JParser *jp) {
    if (*jp->p != '"') return NULL;
    jp->p++;
    AudStr sb;
    aud_sb_init(&sb);
    while (*jp->p && *jp->p != '"') {
        unsigned char c = (unsigned char)*jp->p++;
        if (c == '\\') {
            char esc = *jp->p++;
            if (!esc) { aud_sb_free(&sb); return NULL; }
            if (esc == '"' || esc == '\\' || esc == '/') aud_sb_putc(&sb, esc);
            else if (esc == 'b') aud_sb_putc(&sb, '\b');
            else if (esc == 'f') aud_sb_putc(&sb, '\f');
            else if (esc == 'n') aud_sb_putc(&sb, '\n');
            else if (esc == 'r') aud_sb_putc(&sb, '\r');
            else if (esc == 't') aud_sb_putc(&sb, '\t');
            else if (esc == 'u') {
                unsigned code = 0;
                for (int i = 0; i < 4 && isxdigit((unsigned char)jp->p[i]); i++) {
                    char h = jp->p[i];
                    code = (code << 4) | (unsigned)(isdigit((unsigned char)h) ? h - '0' : tolower((unsigned char)h) - 'a' + 10);
                }
                for (int i = 0; i < 4 && *jp->p; i++) jp->p++;
                if (code < 0x80) aud_sb_putc(&sb, (char)code);
                else if (code < 0x800) {
                    aud_sb_putc(&sb, (char)(0xC0 | (code >> 6)));
                    aud_sb_putc(&sb, (char)(0x80 | (code & 0x3F)));
                } else {
                    aud_sb_putc(&sb, (char)(0xE0 | (code >> 12)));
                    aud_sb_putc(&sb, (char)(0x80 | ((code >> 6) & 0x3F)));
                    aud_sb_putc(&sb, (char)(0x80 | (code & 0x3F)));
                }
            } else aud_sb_putc(&sb, esc);
        } else {
            aud_sb_putc(&sb, (char)c);
        }
    }
    if (*jp->p != '"') { aud_sb_free(&sb); return NULL; }
    jp->p++;
    return aud_sb_take(&sb);
}

static AudJson *jp_parse_val(JParser *jp, int depth);

static AudJson *jp_parse_val(JParser *jp, int depth) {
    if (depth > 256) return NULL;
    jp_ws(jp);
    char c = *jp->p;
    if (!c) return NULL;
    if (c == 'n' && strncmp(jp->p, "null", 4) == 0) { jp->p += 4; return aud_jnull(); }
    if (c == 't' && strncmp(jp->p, "true", 4) == 0) { jp->p += 4; return aud_jbool(true); }
    if (c == 'f' && strncmp(jp->p, "false", 5) == 0) { jp->p += 5; return aud_jbool(false); }
    if (c == '"') {
        char *s = jp_parse_str(jp);
        if (!s) return NULL;
        AudJson *r = aud_jstr(s);
        free(s);
        return r;
    }
    if (c == '[') {
        jp->p++;
        AudJson *arr = aud_jarr();
        jp_ws(jp);
        if (*jp->p == ']') { jp->p++; return arr; }
        for (;;) {
            AudJson *it = jp_parse_val(jp, depth + 1);
            if (!it) { aud_jfree(arr); return NULL; }
            aud_jarr_push(arr, it);
            jp_ws(jp);
            if (*jp->p == ',') { jp->p++; continue; }
            if (*jp->p == ']') { jp->p++; return arr; }
            aud_jfree(arr);
            return NULL;
        }
    }
    if (c == '{') {
        jp->p++;
        AudJson *obj = aud_jobj();
        jp_ws(jp);
        if (*jp->p == '}') { jp->p++; return obj; }
        for (;;) {
            jp_ws(jp);
            char *k = jp_parse_str(jp);
            if (!k) { aud_jfree(obj); return NULL; }
            jp_ws(jp);
            if (*jp->p != ':') { free(k); aud_jfree(obj); return NULL; }
            jp->p++;
            AudJson *v = jp_parse_val(jp, depth + 1);
            if (!v) { free(k); aud_jfree(obj); return NULL; }
            aud_jobj_set(obj, k, v);
            free(k);
            jp_ws(jp);
            if (*jp->p == ',') { jp->p++; continue; }
            if (*jp->p == '}') { jp->p++; return obj; }
            aud_jfree(obj);
            return NULL;
        }
    }
    if (c == '-' || isdigit((unsigned char)c)) {
        const char *start = jp->p;
        if (*jp->p == '-') jp->p++;
        while (isdigit((unsigned char)*jp->p)) jp->p++;
        bool is_flt = false;
        if (*jp->p == '.') { is_flt = true; jp->p++; while (isdigit((unsigned char)*jp->p)) jp->p++; }
        if (*jp->p == 'e' || *jp->p == 'E') {
            is_flt = true; jp->p++;
            if (*jp->p == '+' || *jp->p == '-') jp->p++;
            while (isdigit((unsigned char)*jp->p)) jp->p++;
        }
        if (jp->p == start) return NULL;
        if (is_flt) return aud_jdbl(strtod(start, NULL));
        return aud_jint(strtoll(start, NULL, 10));
    }
    return NULL;
}

AudJson *aud_json_parse(const char *text) {
    if (!text) return NULL;
    JParser jp = { text };
    AudJson *v = jp_parse_val(&jp, 0);
    if (!v) return NULL;
    jp_ws(&jp);
    if (*jp.p != '\0') { aud_jfree(v); return NULL; }
    return v;
}

/* ---- TOML Mini-Parser (into AudJson DOM) ---- */
static void toml_skip_ws_comments(const char **pp) {
    const char *p = *pp;
    for (;;) {
        while (*p && (*p == ' ' || *p == '\t' || *p == '\r' || *p == '\n')) p++;
        if (*p == '#') {
            while (*p && *p != '\n') p++;
            continue;
        }
        break;
    }
    *pp = p;
}

static char *toml_sq_str(const char **pp) {
    const char *p = *pp + 1, *s = p;
    while (*p && *p != '\'') p++;
    char *r = aud_xstrndup(s, (size_t)(p - s));
    if (*p == '\'') p++;
    *pp = p;
    return r;
}

static char *toml_parse_key(const char **pp) {
    const char *p = *pp;
    while (*p == ' ' || *p == '\t') p++;
    if (*p == '"') {
        JParser jp = { p };
        char *s = jp_parse_str(&jp);
        if (s) *pp = jp.p;
        return s;
    }
    if (*p == '\'') { *pp = p; return toml_sq_str(pp); }
    const char *s = p;
    while (*p && (isalnum((unsigned char)*p) || *p == '_' || *p == '-')) p++;
    if (p == s) return NULL;
    *pp = p;
    return aud_xstrndup(s, (size_t)(p - s));
}

static AudJson *toml_parse_val(const char **pp);

static AudJson *toml_parse_val(const char **pp) {
    toml_skip_ws_comments(pp);
    const char *p = *pp;
    if (*p == '"') {
        if (strncmp(p, "\"\"\"", 3) == 0) {
            p += 3;
            if (*p == '\n') p++;
            const char *end = strstr(p, "\"\"\"");
            if (!end) return NULL;
            char *r = aud_xstrndup(p, (size_t)(end - p));
            *pp = end + 3;
            AudJson *j = aud_jstr(r);
            free(r);
            return j;
        }
        JParser jp = { p };
        char *s = jp_parse_str(&jp);
        if (!s) return NULL;
        *pp = jp.p;
        AudJson *j = aud_jstr(s);
        free(s);
        return j;
    }
    if (*p == '\'') { char *r = toml_sq_str(pp); AudJson *j = aud_jstr(r); free(r); return j; }
    if (*p == '[') {
        p++;
        AudJson *arr = aud_jarr();
        for (;;) {
            toml_skip_ws_comments(&p);
            if (*p == ']') { p++; *pp = p; return arr; }
            if (!*p) { aud_jfree(arr); return NULL; }
            AudJson *it = toml_parse_val(&p);
            if (!it) { aud_jfree(arr); return NULL; }
            aud_jarr_push(arr, it);
            toml_skip_ws_comments(&p);
            if (*p == ',') p++;
        }
    }
    if (*p == '{') {
        p++;
        AudJson *obj = aud_jobj();
        for (;;) {
            toml_skip_ws_comments(&p);
            if (*p == '}') { p++; *pp = p; return obj; }
            char *k = toml_parse_key(&p);
            if (!k) { aud_jfree(obj); return NULL; }
            while (*p == ' ' || *p == '\t') p++;
            if (*p == '=') p++;
            AudJson *v = toml_parse_val(&p);
            if (!v) { free(k); aud_jfree(obj); return NULL; }
            aud_jobj_set(obj, k, v);
            free(k);
            while (*p == ' ' || *p == '\t') p++;
            if (*p == ',') p++;
        }
    }
    if (strncmp(p, "true", 4) == 0 && !isalnum((unsigned char)p[4])) { *pp = p + 4; return aud_jbool(true); }
    if (strncmp(p, "false", 5) == 0 && !isalnum((unsigned char)p[5])) { *pp = p + 5; return aud_jbool(false); }
    if (*p == '-' || isdigit((unsigned char)*p)) {
        char *end = NULL;
        long long iv = strtoll(p, &end, 10);
        if (end > p) { *pp = end; return aud_jint((int64_t)iv); }
    }
    return NULL;
}

static AudJson *toml_ensure_path(AudJson *root, const char *hdr, bool is_arr) {
    AudJson *cur = root;
    char *copy = aud_xstrdup(hdr);
    char *p = copy;
    while (p && *p) {
        char *dot = strchr(p, '.');
        if (dot) *dot = '\0';
        char *k = aud_trim_dup(p);
        /* strip quotes if any */
        size_t kl = strlen(k);
        if (kl >= 2 && ((k[0] == '"' && k[kl - 1] == '"') || (k[0] == '\'' && k[kl - 1] == '\''))) {
            memmove(k, k + 1, kl - 2);
            k[kl - 2] = '\0';
        }
        bool last = (dot == NULL);
        AudJson *nxt = aud_jobj_get(cur, k);
        if (last && is_arr) {
            if (!nxt || nxt->kind != AUD_JSON_ARR) {
                nxt = aud_jarr();
                aud_jobj_set(cur, k, nxt);
            }
            AudJson *elem = aud_jobj();
            aud_jarr_push(nxt, elem);
            cur = elem;
        } else {
            if (!nxt) {
                nxt = aud_jobj();
                aud_jobj_set(cur, k, nxt);
            } else if (nxt->kind == AUD_JSON_ARR && nxt->u.arr.len > 0) {
                nxt = nxt->u.arr.items[nxt->u.arr.len - 1];
            }
            cur = nxt;
        }
        free(k);
        p = dot ? dot + 1 : NULL;
    }
    free(copy);
    return cur;
}

AudJson *aud_toml_parse(const char *text) {
    if (!text) return NULL;
    AudJson *root = aud_jobj();
    AudJson *cur = root;
    const char *p = text;
    while (*p) {
        toml_skip_ws_comments(&p);
        if (!*p) break;
        if (*p == '[') {
            bool is_arr = (p[1] == '[');
            p += is_arr ? 2 : 1;
            const char *s = p;
            while (*p && *p != ']' && *p != '\n') p++;
            char *hdr = aud_xstrndup(s, (size_t)(p - s));
            if (*p == ']') p++;
            if (is_arr && *p == ']') p++;
            cur = toml_ensure_path(root, hdr, is_arr);
            free(hdr);
            while (*p && *p != '\n') p++;
            continue;
        }
        char *k = toml_parse_key(&p);
        if (!k) {
            while (*p && *p != '\n') p++;
            continue;
        }
        /* support dotted keys like a.b = v */
        AudJson *target = cur;
        while (*p == '.') {
            p++;
            AudJson *sub = aud_jobj_get(target, k);
            if (!sub || sub->kind != AUD_JSON_OBJ) {
                sub = aud_jobj();
                aud_jobj_set(target, k, sub);
            }
            target = sub;
            free(k);
            k = toml_parse_key(&p);
            if (!k) break;
        }
        if (!k) { while (*p && *p != '\n') p++; continue; }
        while (*p == ' ' || *p == '\t') p++;
        if (*p != '=') {
            free(k);
            while (*p && *p != '\n') p++;
            continue;
        }
        p++;
        AudJson *v = toml_parse_val(&p);
        if (v) aud_jobj_set(target, k, v);
        free(k);
        while (*p && *p != '\n') p++;
    }
    return root;
}

/* ---- String / Regex / Glob helpers ---- */
bool aud_starts_with(const char *s, const char *pfx) {
    if (!s || !pfx) return false;
    return strncmp(s, pfx, strlen(pfx)) == 0;
}

bool aud_ends_with(const char *s, const char *sfx) {
    if (!s || !sfx) return false;
    size_t sl = strlen(s), xl = strlen(sfx);
    return sl >= xl && memcmp(s + sl - xl, sfx, xl) == 0;
}

bool aud_contains_icase(const char *hay, const char *needle) {
    if (!hay || !needle) return false;
    size_t nl = strlen(needle);
    if (nl == 0) return true;
    for (const char *p = hay; *p; p++) {
        if (strncasecmp(p, needle, nl) == 0) return true;
    }
    return false;
}

char *aud_trim_dup(const char *s) {
    if (!s) return aud_xstrdup("");
    while (*s && isspace((unsigned char)*s)) s++;
    size_t n = strlen(s);
    while (n > 0 && isspace((unsigned char)s[n - 1])) n--;
    return aud_xstrndup(s, n);
}

char *aud_str_lower(const char *s) {
    char *r = aud_xstrdup(s);
    for (char *p = r; *p; p++) *p = (char)tolower((unsigned char)*p);
    return r;
}

char *aud_str_upper(const char *s) {
    char *r = aud_xstrdup(s);
    for (char *p = r; *p; p++) *p = (char)toupper((unsigned char)*p);
    return r;
}

size_t aud_line_at_offset(const char *s, size_t off) {
    size_t line = 1;
    for (size_t i = 0; i < off && s[i]; i++) {
        if (s[i] == '\n') line++;
    }
    return line;
}

bool aud_fnmatch(const char *pat, const char *str) {
    const char *sp = NULL, *st = NULL;
    while (*str) {
        if (*pat == '?' || *pat == *str) { pat++; str++; }
        else if (*pat == '*') { sp = pat++; st = str; }
        else if (sp) { pat = sp + 1; str = ++st; }
        else return false;
    }
    while (*pat == '*') pat++;
    return *pat == '\0';
}

#ifndef AUD_WASM_FREESTANDING
bool aud_re_match(const char *ere, const char *str, bool icase) {
    return aud_re_find(ere, str, icase, NULL, NULL);
}

bool aud_re_find(const char *ere, const char *str, bool icase, size_t *out_start, size_t *out_end) {
    regex_t re;
    int flags = REG_EXTENDED | (icase ? REG_ICASE : 0);
    if (regcomp(&re, ere, flags) != 0) return false;
    regmatch_t m;
    int rc = regexec(&re, str, 1, &m, 0);
    regfree(&re);
    if (rc != 0) return false;
    if (out_start) *out_start = (size_t)m.rm_so;
    if (out_end) *out_end = (size_t)m.rm_eo;
    return true;
}
#endif

/* ---- Portable FIPS 180-4 SHA-256 & Timing ---- */
static uint32_t sha256_rotr(uint32_t x, uint32_t n) {
    return (x >> n) | (x << (32u - n));
}

static void sha256_compress(uint32_t state[8], const uint8_t block[64]) {
    static const uint32_t K[64] = {
        0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u, 0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
        0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u, 0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
        0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu, 0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
        0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u, 0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
        0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u, 0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
        0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u, 0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
        0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u, 0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
        0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u, 0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
    };
    uint32_t w[64];
    for (size_t i = 0; i < 16; i++) {
        size_t j = i * 4;
        w[i] = ((uint32_t)block[j] << 24) | ((uint32_t)block[j + 1] << 16) |
               ((uint32_t)block[j + 2] << 8) | (uint32_t)block[j + 3];
    }
    for (size_t i = 16; i < 64; i++) {
        uint32_t s0 = sha256_rotr(w[i - 15], 7u) ^ sha256_rotr(w[i - 15], 18u) ^ (w[i - 15] >> 3);
        uint32_t s1 = sha256_rotr(w[i - 2], 17u) ^ sha256_rotr(w[i - 2], 19u) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }
    uint32_t a = state[0], b = state[1], c = state[2], d = state[3];
    uint32_t e = state[4], f = state[5], g = state[6], h = state[7];
    for (size_t i = 0; i < 64; i++) {
        uint32_t s1 = sha256_rotr(e, 6u) ^ sha256_rotr(e, 11u) ^ sha256_rotr(e, 25u);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + s1 + ch + K[i] + w[i];
        uint32_t s0 = sha256_rotr(a, 2u) ^ sha256_rotr(a, 13u) ^ sha256_rotr(a, 22u);
        uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        uint32_t t2 = s0 + maj;
        h = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
    }
    state[0] += a; state[1] += b; state[2] += c; state[3] += d;
    state[4] += e; state[5] += f; state[6] += g; state[7] += h;
}

void aud_sha256_hex(const void *data, size_t len, char out_hex[65]) {
    uint32_t state[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };
    const uint8_t *bytes = (const uint8_t *)data;
    size_t off = 0;
    while (len - off >= 64u) {
        sha256_compress(state, bytes + off);
        off += 64u;
    }
    uint8_t tail[128] = {0};
    size_t rem = len - off;
    if (rem > 0 && bytes) memcpy(tail, bytes + off, rem);
    tail[rem] = 0x80u;
    size_t pad_len = (rem < 56u) ? 64u : 128u;
    uint64_t bit_len = (uint64_t)len * 8u;
    for (size_t i = 0; i < 8; i++) {
        tail[pad_len - 1u - i] = (uint8_t)((bit_len >> (i * 8u)) & 0xFFu);
    }
    sha256_compress(state, tail);
    if (pad_len == 128u) sha256_compress(state, tail + 64);

    static const char hex[] = "0123456789abcdef";
    for (size_t i = 0; i < 8; i++) {
        uint32_t v = state[i];
        for (size_t j = 0; j < 4; j++) {
            uint8_t byte = (uint8_t)((v >> (24u - j * 8u)) & 0xFFu);
            size_t pos = (i * 4u + j) * 2u;
            out_hex[pos] = hex[(byte >> 4) & 0xFu];
            out_hex[pos + 1u] = hex[byte & 0xFu];
        }
    }
    out_hex[64] = '\0';
}

bool aud_ct_eq(const char *a, const char *b) {
    if (!a || !b) return false;
    size_t la = strlen(a), lb = strlen(b);
    if (la != lb) return false;
    uint8_t diff = 0;
    for (size_t i = 0; i < la; i++) diff |= (uint8_t)(a[i] ^ b[i]);
    return diff == 0;
}

const char *aud_basename(const char *path) {
    if (!path) return "";
    const char *sl = strrchr(path, '/');
    return sl ? sl + 1 : path;
}

#ifndef AUD_WASM_FREESTANDING
double aud_now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec / 1e6;
}

void aud_utc_iso(char out[32]) {
    time_t now = time(NULL);
    struct tm t;
    gmtime_r(&now, &t);
    strftime(out, 32, "%Y-%m-%dT%H:%M:%SZ", &t);
}

/* ---- File & Path helpers ---- */
char *aud_read_file(const char *path, size_t *out_len) {
    FILE *f = fopen(path, "rb");
    if (!f) return NULL;
    if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return NULL; }
    long sz = ftell(f);
    if (sz < 0) { fclose(f); return NULL; }
    rewind(f);
    char *buf = aud_xmalloc((size_t)sz + 1);
    size_t rd = sz > 0 ? fread(buf, 1, (size_t)sz, f) : 0;
    buf[rd] = '\0';
    fclose(f);
    if (out_len) *out_len = rd;
    return buf;
}

bool aud_mkdir_p(const char *path) {
    if (!path || !*path) return true;
    char *tmp = aud_xstrdup(path);
    size_t len = strlen(tmp);
    if (len > 1 && tmp[len - 1] == '/') tmp[len - 1] = '\0';
    for (char *p = tmp + 1; *p; p++) {
        if (*p == '/') {
            *p = '\0';
            if (mkdir(tmp, 0755) != 0 && errno != EEXIST) { free(tmp); return false; }
            *p = '/';
        }
    }
    bool ok = (mkdir(tmp, 0755) == 0 || errno == EEXIST);
    free(tmp);
    return ok;
}

bool aud_write_file(const char *path, const void *data, size_t len) {
    char *dir = aud_dirname(path);
    if (dir && *dir && strcmp(dir, ".") != 0) {
        if (!aud_mkdir_p(dir)) { free(dir); return false; }
    }
    free(dir);
    FILE *f = fopen(path, "wb");
    if (!f) return false;
    size_t wr = len > 0 ? fwrite(data, 1, len, f) : 0;
    bool closed = (fclose(f) == 0);
    return (wr == len) && closed;
}

bool aud_is_file(const char *path) {
    struct stat st;
    return path && stat(path, &st) == 0 && S_ISREG(st.st_mode);
}

bool aud_is_dir(const char *path) {
    struct stat st;
    return path && stat(path, &st) == 0 && S_ISDIR(st.st_mode);
}

char *aud_realpath(const char *path) {
    if (!path) return aud_xstrdup(".");
    char *rp = realpath(path, NULL);
    return rp ? rp : aud_xstrdup(path);
}

char *aud_expand_user(const char *path) {
    if (!path) return aud_xstrdup(".");
    if (path[0] == '~' && (path[1] == '/' || path[1] == '\0')) {
        const char *home = getenv("HOME");
        if (home) {
            if (path[1] == '\0') return aud_xstrdup(home);
            return aud_path_join(home, path + 2);
        }
    }
    return aud_xstrdup(path);
}

char *aud_path_join(const char *a, const char *b) {
    if (!a || !*a) return aud_xstrdup(b ? b : "");
    if (!b || !*b) return aud_xstrdup(a);
    size_t la = strlen(a);
    bool slash = (a[la - 1] == '/');
    AudStr sb;
    aud_sb_init(&sb);
    aud_sb_puts(&sb, a);
    if (!slash && b[0] != '/') aud_sb_putc(&sb, '/');
    if (slash && b[0] == '/') b++;
    aud_sb_puts(&sb, b);
    return aud_sb_take(&sb);
}

char *aud_dirname(const char *path) {
    if (!path) return aud_xstrdup(".");
    const char *sl = strrchr(path, '/');
    if (!sl) return aud_xstrdup(".");
    if (sl == path) return aud_xstrdup("/");
    return aud_xstrndup(path, (size_t)(sl - path));
}

char *aud_norm_rel(const char *rel) {
    AudStrVec stk;
    aud_sv_init(&stk);
    char *copy = aud_xstrdup(rel ? rel : "");
    char *save = NULL;
    for (char *tok = strtok_r(copy, "/", &save); tok; tok = strtok_r(NULL, "/", &save)) {
        if (strcmp(tok, ".") == 0 || *tok == '\0') continue;
        if (strcmp(tok, "..") == 0) {
            if (stk.len > 0 && strcmp(stk.items[stk.len - 1], "..") != 0) {
                free(stk.items[--stk.len]);
            } else {
                aud_sv_push(&stk, "..");
            }
        } else {
            aud_sv_push(&stk, tok);
        }
    }
    free(copy);
    char *res = stk.len == 0 ? aud_xstrdup(".") : aud_sv_join(&stk, "/");
    aud_sv_free(&stk);
    return res;
}

/* ---- Process execution via posix_spawnp ---- */
bool aud_exec(const char *const argv[], const char *cwd, AudStr *out_stdout, AudStr *out_stderr, int *out_code) {
    if (out_stdout) aud_sb_init(out_stdout);
    if (out_stderr) aud_sb_init(out_stderr);
    if (out_code) *out_code = -1;
    if (!argv || !argv[0]) return false;

    int out_p[2] = {-1, -1}, err_p[2] = {-1, -1};
    if (pipe(out_p) != 0 || pipe(err_p) != 0) {
        if (out_p[0] >= 0) { close(out_p[0]); close(out_p[1]); }
        if (err_p[0] >= 0) { close(err_p[0]); close(err_p[1]); }
        return false;
    }

    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_adddup2(&fa, out_p[1], STDOUT_FILENO);
    posix_spawn_file_actions_adddup2(&fa, err_p[1], STDERR_FILENO);
    posix_spawn_file_actions_addclose(&fa, out_p[0]);
    posix_spawn_file_actions_addclose(&fa, out_p[1]);
    posix_spawn_file_actions_addclose(&fa, err_p[0]);
    posix_spawn_file_actions_addclose(&fa, err_p[1]);
    int devnull = open("/dev/null", O_RDONLY);
    if (devnull >= 0) {
        posix_spawn_file_actions_adddup2(&fa, devnull, STDIN_FILENO);
        posix_spawn_file_actions_addclose(&fa, devnull);
    }
    if (cwd && *cwd) posix_spawn_file_actions_addchdir(&fa, cwd);

    pid_t pid = 0;
    int rc = posix_spawnp(&pid, argv[0], &fa, NULL, (char *const *)argv, environ);
    posix_spawn_file_actions_destroy(&fa);
    if (devnull >= 0) close(devnull);
    close(out_p[1]);
    close(err_p[1]);

    if (rc != 0) {
        close(out_p[0]);
        close(err_p[0]);
        return false;
    }

    struct pollfd pfds[2] = {
        { .fd = out_p[0], .events = POLLIN },
        { .fd = err_p[0], .events = POLLIN },
    };
    int open_cnt = 2;
    char buf[8192];
    while (open_cnt > 0) {
        int pr = poll(pfds, 2, -1);
        if (pr < 0) {
            if (errno == EINTR) continue;
            break;
        }
        for (int i = 0; i < 2; i++) {
            if (pfds[i].fd < 0) continue;
            if (pfds[i].revents & (POLLIN | POLLHUP | POLLERR)) {
                ssize_t n = read(pfds[i].fd, buf, sizeof(buf));
                if (n > 0) {
                    AudStr *dst = (i == 0) ? out_stdout : out_stderr;
                    if (dst) aud_sb_putsn(dst, buf, (size_t)n);
                } else if (n == 0 || (n < 0 && errno != EINTR)) {
                    close(pfds[i].fd);
                    pfds[i].fd = -1;
                    open_cnt--;
                }
            }
        }
    }
    if (pfds[0].fd >= 0) close(pfds[0].fd);
    if (pfds[1].fd >= 0) close(pfds[1].fd);

    int st = 0;
    while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
    if (out_code) {
        *out_code = WIFEXITED(st) ? WEXITSTATUS(st) : 128 + WTERMSIG(st);
    }
    return true;
}

bool aud_exec_readonly(const char *const argv[], AudStr *out_stdout, int *out_code) {
    return aud_exec(argv, NULL, out_stdout, NULL, out_code);
}

bool aud_exec_readonly_stdin(const char *const argv[], const void *stdin_data, size_t stdin_len,
                             AudStr *out_stdout, int *out_code) {
    if (!argv || !argv[0]) return false;
    if (!stdin_data || stdin_len == 0) {
        return aud_exec(argv, NULL, out_stdout, NULL, out_code);
    }

    int in_p[2] = {-1, -1}, out_p[2] = {-1, -1}, err_p[2] = {-1, -1};
    if (pipe(in_p) != 0 || pipe(out_p) != 0 || pipe(err_p) != 0) {
        if (in_p[0] >= 0) { close(in_p[0]); close(in_p[1]); }
        if (out_p[0] >= 0) { close(out_p[0]); close(out_p[1]); }
        if (err_p[0] >= 0) { close(err_p[0]); close(err_p[1]); }
        return false;
    }

    posix_spawn_file_actions_t fa;
    posix_spawn_file_actions_init(&fa);
    posix_spawn_file_actions_adddup2(&fa, in_p[0], STDIN_FILENO);
    posix_spawn_file_actions_adddup2(&fa, out_p[1], STDOUT_FILENO);
    posix_spawn_file_actions_adddup2(&fa, err_p[1], STDERR_FILENO);
    posix_spawn_file_actions_addclose(&fa, in_p[0]);
    posix_spawn_file_actions_addclose(&fa, in_p[1]);
    posix_spawn_file_actions_addclose(&fa, out_p[0]);
    posix_spawn_file_actions_addclose(&fa, out_p[1]);
    posix_spawn_file_actions_addclose(&fa, err_p[0]);
    posix_spawn_file_actions_addclose(&fa, err_p[1]);

    pid_t pid = 0;
    int rc = posix_spawnp(&pid, argv[0], &fa, NULL, (char *const *)argv, environ);
    posix_spawn_file_actions_destroy(&fa);
    close(in_p[0]);
    close(out_p[1]);
    close(err_p[1]);

    if (rc != 0) {
        close(in_p[1]);
        close(out_p[0]);
        close(err_p[0]);
        return false;
    }

    int inflags = fcntl(in_p[1], F_GETFL, 0);
    if (inflags >= 0) (void)fcntl(in_p[1], F_SETFL, inflags | O_NONBLOCK);
#ifdef F_SETNOSIGPIPE
    (void)fcntl(in_p[1], F_SETNOSIGPIPE, 1);
#endif

    const uint8_t *src = (const uint8_t *)stdin_data;
    size_t written = 0;
    struct pollfd pfds[3] = {
        { .fd = out_p[0], .events = POLLIN },
        { .fd = err_p[0], .events = POLLIN },
        { .fd = in_p[1],  .events = POLLOUT },
    };
    int open_cnt = 3;
    char buf[8192];
    while (open_cnt > 0) {
        int pr = poll(pfds, 3, -1);
        if (pr < 0) {
            if (errno == EINTR) continue;
            break;
        }
        if (pfds[2].fd >= 0 && (pfds[2].revents & (POLLOUT | POLLERR | POLLHUP))) {
            if (pfds[2].revents & (POLLERR | POLLHUP)) {
                close(pfds[2].fd);
                pfds[2].fd = -1;
                open_cnt--;
            } else {
                size_t rem = stdin_len - written;
                size_t chunk = (rem > 16384u) ? 16384u : rem;
                ssize_t w = write(pfds[2].fd, src + written, chunk);
                if (w > 0) {
                    written += (size_t)w;
                    if (written >= stdin_len) {
                        close(pfds[2].fd);
                        pfds[2].fd = -1;
                        open_cnt--;
                    }
                } else if (w < 0 && errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR) {
                    close(pfds[2].fd);
                    pfds[2].fd = -1;
                    open_cnt--;
                }
            }
        }
        for (int i = 0; i < 2; i++) {
            if (pfds[i].fd < 0) continue;
            if (pfds[i].revents & (POLLIN | POLLHUP | POLLERR)) {
                ssize_t n = read(pfds[i].fd, buf, sizeof(buf));
                if (n > 0) {
                    if (i == 0 && out_stdout) aud_sb_putsn(out_stdout, buf, (size_t)n);
                } else if (n == 0 || (n < 0 && errno != EINTR)) {
                    close(pfds[i].fd);
                    pfds[i].fd = -1;
                    open_cnt--;
                }
            }
        }
    }
    if (pfds[0].fd >= 0) close(pfds[0].fd);
    if (pfds[1].fd >= 0) close(pfds[1].fd);
    if (pfds[2].fd >= 0) close(pfds[2].fd);

    int st = 0;
    while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
    if (out_code) {
        *out_code = WIFEXITED(st) ? WEXITSTATUS(st) : 128 + WTERMSIG(st);
    }
    return true;
}

/* ---- Recursive directory walker ---- */
static bool in_skip_list(const char *name, const char *const *skip_dirs) {
    if (!skip_dirs) return false;
    for (size_t i = 0; skip_dirs[i]; i++) {
        if (strcmp(name, skip_dirs[i]) == 0) return true;
        if (strcmp(skip_dirs[i], ".venv") == 0 && aud_starts_with(name, ".venv")) return true;
        if (strcmp(skip_dirs[i], "venv") == 0 && aud_starts_with(name, "venv")) return true;
    }
    return false;
}

static void walk_rec(const char *root, const char *rel_prefix, const char *const *skip_dirs,
                     size_t depth, size_t max_depth, AudWalkCb cb, void *ctx) {
    if (max_depth > 0 && depth > max_depth) return;
    DIR *d = opendir(root);
    if (!d) return;
    AudStrVec names;
    aud_sv_init(&names);
    struct dirent *ent;
    while ((ent = readdir(d)) != NULL) {
        if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
        aud_sv_push(&names, ent->d_name);
    }
    closedir(d);
    aud_sv_sort(&names);

    for (size_t i = 0; i < names.len; i++) {
        const char *name = names.items[i];
        char *full = aud_path_join(root, name);
        char *rel = rel_prefix && *rel_prefix ? aud_path_join(rel_prefix, name) : aud_xstrdup(name);
        struct stat st;
        if (lstat(full, &st) == 0) {
            if (S_ISDIR(st.st_mode)) {
                if (!in_skip_list(name, skip_dirs)) {
                    cb(full, rel, true, ctx);
                    walk_rec(full, rel, skip_dirs, depth + 1, max_depth, cb, ctx);
                }
            } else if (S_ISREG(st.st_mode)) {
                cb(full, rel, false, ctx);
            }
        }
        free(full);
        free(rel);
    }
    aud_sv_free(&names);
}

void aud_walk_dir(const char *root, const char *const *skip_dirs, size_t max_depth, AudWalkCb cb, void *ctx) {
    walk_rec(root, "", skip_dirs, 1, max_depth, cb, ctx);
}

typedef struct { const char *const *exts; AudStrVec *out; } CollectExtCtx;
static void collect_ext_cb(const char *full, const char *rel, bool is_dir, void *ctx) {
    (void)full;
    if (is_dir) return;
    CollectExtCtx *c = (CollectExtCtx *)ctx;
    for (size_t i = 0; c->exts && c->exts[i]; i++) {
        if (aud_ends_with(rel, c->exts[i])) { aud_sv_push(c->out, rel); return; }
    }
}

void aud_collect_files_ext(const char *root, const char *const *skip_dirs, size_t max_depth,
                           const char *const *exts, bool sort_dedup, AudStrVec *out) {
    aud_sv_init(out);
    CollectExtCtx c = { exts, out };
    aud_walk_dir(root, skip_dirs, max_depth, collect_ext_cb, &c);
    if (sort_dedup) aud_sv_sort_dedup(out);
}

AudProofRecord aud_make_proof(const char *id, const char *axis, const char *status,
                              const char *engine, const char *stmt, AudJson *ev,
                              const AudStrVec *viols) {
    AudProofRecord r;
    r.proof_id = aud_xstrdup(id);
    r.axis = aud_xstrdup(axis);
    r.status = aud_xstrdup(status);
    r.engine = aud_xstrdup(engine);
    r.statement = aud_xstrdup(stmt);
    r.evidence = ev ? ev : aud_jobj();
    aud_sv_init(&r.violations);
    if (viols) for (size_t i = 0; i < viols->len; i++) aud_sv_push(&r.violations, viols->items[i]);
    return r;
}

/* ---- Thread pool via pthread ---- */
typedef struct {
    size_t count;
    atomic_size_t next;
    void (*fn)(size_t, void *);
    void *ctx;
} ParPool;

static void *par_worker(void *arg) {
    ParPool *pp = (ParPool *)arg;
    for (;;) {
        size_t i = atomic_fetch_add_explicit(&pp->next, 1, memory_order_relaxed);
        if (i >= pp->count) break;
        pp->fn(i, pp->ctx);
    }
    return NULL;
}

void aud_parallel_for(size_t count, void (*fn)(size_t idx, void *ctx), void *ctx, size_t max_threads) {
    if (count == 0) return;
    if (count == 1 || max_threads <= 1) {
        for (size_t i = 0; i < count; i++) fn(i, ctx);
        return;
    }
    long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
    size_t nt = (ncpu > 0) ? (size_t)ncpu : 4;
    if (max_threads > 0 && nt > max_threads) nt = max_threads;
    if (nt > count) nt = count;
    if (nt > 16) nt = 16;

    ParPool pp = { .count = count, .next = 0, .fn = fn, .ctx = ctx };
    pthread_t *threads = aud_xcalloc(nt, sizeof(pthread_t));
    size_t spawned = 0;
    for (size_t i = 0; i < nt; i++) {
        if (pthread_create(&threads[i], NULL, par_worker, &pp) == 0) spawned++;
    }
    if (spawned == 0) {
        free(threads);
        for (size_t i = 0; i < count; i++) fn(i, ctx);
        return;
    }
    for (size_t i = 0; i < spawned; i++) pthread_join(threads[i], NULL);
    free(threads);
}
#endif /* !AUD_WASM_FREESTANDING */
