#include "auditor.h"

#include <ctype.h>
#include <math.h>
#ifndef AUD_WASM_FREESTANDING
#include <sys/stat.h>
#endif

#define AUD_MDL_MIN_BYTES 256u
#define AUD_MDL_SIG_K     128u
#define AUD_MDL_GROUP_MAX 16u

#define AUD_LANG_RAW       0u
#define AUD_LANG_C         1u
#define AUD_LANG_LEAN      2u
#define AUD_LANG_PY        3u
#define AUD_LANG_LEAN_EXPR 4u
#define AUD_LANG_JS        5u

#define AUD_MDL_FNV_OFFSET UINT64_C(0xCBF29CE484222325)
#define AUD_MDL_FNV_PRIME  UINT64_C(0x00000100000001B3)

#define AUD_ALPHA_HT_SIZE 16384u
#define AUD_ALPHA_HT_MASK (AUD_ALPHA_HT_SIZE - 1u)

#define AUD_LZ_WIN_BITS  19u
#define AUD_LZ_WIN_SIZE  (1u << AUD_LZ_WIN_BITS) /* 512 KiB sliding window */
#define AUD_LZ_WIN_MASK  (AUD_LZ_WIN_SIZE - 1u)
#define AUD_LZ_HT_BITS   16u
#define AUD_LZ_HT_SIZE   (1u << AUD_LZ_HT_BITS)
#define AUD_LZ_HT_MASK   (AUD_LZ_HT_SIZE - 1u)
#define AUD_LZ_MIN_MATCH 4u
#define AUD_LZ_MAX_CHAIN 32u

#ifndef AUD_WASM_FREESTANDING
static const char *const MDL_SKIP_DIRS[] = {
    "build", ".git", "assets", "data", "__pycache__", ".elan",
    "node_modules", "target", ".lake", "vendor", "kaggle", "patch",
    "refs", "research", "venv", ".venv", "dfthcsos_opt", "submissions",
    NULL
};

static const char *const MDL_EXTS[] = {
    ".c", ".h", ".lean", ".py", ".js", ".mjs", ".ts", ".tsx", NULL
};
#endif

static const char *const C_KEYWORDS[] = {
    "auto", "break", "case", "char", "const", "continue", "default", "do",
    "double", "else", "enum", "extern", "float", "for", "goto", "if",
    "inline", "int", "long", "register", "restrict", "return", "short",
    "signed", "sizeof", "static", "struct", "switch", "typedef", "union",
    "unsigned", "void", "volatile", "while",
    "_Alignas", "_Alignof", "_Atomic", "_Bool", "_Complex", "_Generic",
    "_Imaginary", "_Noreturn", "_Static_assert", "_Thread_local",
    "bool", "true", "false", "NULL", "size_t", "ssize_t", "ptrdiff_t",
    "intptr_t", "uintptr_t", "int8_t", "int16_t", "int32_t", "int64_t",
    "uint8_t", "uint16_t", "uint32_t", "uint64_t",
    "INT8_C", "INT16_C", "INT32_C", "INT64_C",
    "UINT8_C", "UINT16_C", "UINT32_C", "UINT64_C",
    NULL
};

static const char *const C_PP_KEYWORDS[] = {
    "include", "define", "undef", "ifdef", "ifndef", "if", "elif",
    "else", "endif", "pragma", "error", "warning", "line", NULL
};

static const char *const LEAN_KEYWORDS[] = {
    "abbrev", "admit", "aesop", "apply", "axiom", "by", "calc", "case",
    "cases", "change", "class", "clear", "congr", "constructor", "decide",
    "def", "deriving", "do", "dsimp", "else", "end", "exact", "example",
    "exists", "ext", "extends", "false", "for", "forall", "from", "fun",
    "funext", "generalize", "have", "if", "import", "in", "induction",
    "inductive", "infix", "infixl", "infixr", "instance", "intro", "intros",
    "left", "lemma", "let", "linarith", "macro", "match", "meta", "mut",
    "mutual", "namespace", "native_decide", "noncomputable", "norm_num",
    "notation", "obtain", "omega", "opaque", "open", "partial", "postfix",
    "prefix", "private", "protected", "rcases", "rec", "refine", "rename",
    "return", "revert", "rfl", "right", "ring", "rintro", "rw", "section",
    "set_option", "show", "simp", "sorry", "specialize", "split",
    "structure", "syntax", "then", "theorem", "trivial", "true", "try",
    "type", "unfold", "unsafe", "use", "variable", "where", "with",
    "Type", "Prop", "Sort", "Nat", "Int", "Bool", "String", "Char",
    "UInt8", "UInt16", "UInt32", "UInt64", "USize", "Float", "ByteArray",
    "Array", "List", "Option", "Except", "IO", "Unit", "Empty", "PUnit",
    NULL
};

static const char *const PY_KEYWORDS[] = {
    "False", "None", "True", "and", "as", "assert", "async", "await",
    "break", "case", "class", "continue", "def", "del", "elif", "else",
    "except", "finally", "for", "from", "global", "if", "import", "in",
    "is", "lambda", "match", "nonlocal", "not", "or", "pass", "raise",
    "return", "try", "type", "while", "with", "yield",
    "int", "float", "str", "bytes", "bool", "list", "dict", "set", "tuple",
    "len", "range", "enumerate", "zip", "isinstance", "print",
    NULL
};

static const char *const JS_KEYWORDS[] = {
    "abstract", "any", "as", "asserts", "async", "await", "bigint",
    "boolean", "break", "case", "catch", "class", "const", "constructor",
    "continue", "debugger", "declare", "default", "delete", "do", "else",
    "enum", "export", "extends", "false", "finally", "for", "from",
    "function", "get", "if", "implements", "import", "in", "infer",
    "instanceof", "interface", "is", "keyof", "let", "module", "namespace",
    "never", "new", "null", "number", "object", "of", "override",
    "package", "private", "protected", "public", "readonly", "require",
    "return", "satisfies", "set", "static", "string", "super", "switch",
    "symbol", "this", "throw", "true", "try", "type", "typeof",
    "undefined", "unique", "unknown", "var", "void", "while", "with",
    "yield",
    NULL
};

typedef struct {
    uint64_t hash;
    uint32_t off;
    uint32_t len;
    uint32_t id;
    uint32_t gen;
} AlphaSlot;

typedef struct {
    AlphaSlot slots[AUD_ALPHA_HT_SIZE];
    uint32_t gen;
    uint32_t next_id;
} AlphaWs;

typedef struct {
    uint32_t head[AUD_LZ_HT_SIZE];
    uint32_t prev[AUD_LZ_WIN_SIZE];
    uint8_t win[AUD_LZ_WIN_SIZE];
    uint32_t freq[256];
    uint32_t total_freq;
    uint32_t pos_base;
} MdlCodecWs;

#ifndef AUD_WASM_FREESTANDING
typedef struct {
    uint32_t count;
    double sum_indep_bits;
    double seq_joint_bits;
    double shared_bits;
    double sum_cond_shared_bits;
    double joint_savings_bits;
    double extract_gain_bits;
} MdlJointStats;
#endif

typedef struct {
    char *abs_path;
    char *repo;
    char *rel_path;
    char *label;
    char *role;
    const char *lang_str;
    uint32_t lang_id;
    bool is_header;
    uint64_t raw_bytes;
    uint64_t loc;
    uint64_t fast_mdl_bytes;
    uint64_t lean_theorems;
    uint8_t *canon;
    size_t canon_len;
    bool has_stream_eval;
    double alpha_bits;
    uint64_t sig[AUD_MDL_SIG_K];
    size_t sig_len;
} MdlFile;

typedef struct {
    size_t a;
    size_t b;
    double jaccard;
    double alpha_ncd;
    double mi_bytes;
    double redund_pct;
    bool is_duplicate;
} MdlPair;

/* ---- Core hashing & language helpers ---- */

static uint64_t fnv1a_step(uint64_t h, uint64_t v) {
    h ^= v;
    h *= AUD_MDL_FNV_PRIME;
    return h;
}

static uint64_t fnv1a_bytes(const uint8_t *buf, size_t len) {
    uint64_t h = AUD_MDL_FNV_OFFSET;
    for (size_t i = 0u; i < len; i++) {
        h = fnv1a_step(h, (uint64_t)buf[i]);
    }
    return h;
}

#ifndef AUD_WASM_FREESTANDING
static uint32_t parse_lang_id(const char *s, const char **out_name) {
    if (s && (strcmp(s, "c") == 0 || strcmp(s, "h") == 0)) {
        if (out_name) *out_name = "c";
        return AUD_LANG_C;
    }
    if (s && strcmp(s, "lean") == 0) {
        if (out_name) *out_name = "lean";
        return AUD_LANG_LEAN;
    }
    if (s && strcmp(s, "py") == 0) {
        if (out_name) *out_name = "py";
        return AUD_LANG_PY;
    }
    if (s && strcmp(s, "expr") == 0) {
        if (out_name) *out_name = "expr";
        return AUD_LANG_LEAN_EXPR;
    }
    if (s && (strcmp(s, "js") == 0 || strcmp(s, "mjs") == 0 ||
              strcmp(s, "ts") == 0 || strcmp(s, "tsx") == 0)) {
        if (out_name) *out_name = "js";
        return AUD_LANG_JS;
    }
    if (out_name) *out_name = "raw";
    return AUD_LANG_RAW;
}
#endif

static uint32_t ext_to_lang(const char *path, const char **out_name, bool *out_hdr) {
    if (out_hdr) *out_hdr = false;
    if (aud_ends_with(path, ".c")) {
        if (out_name) *out_name = "c";
        return AUD_LANG_C;
    }
    if (aud_ends_with(path, ".h")) {
        if (out_name) *out_name = "c";
        if (out_hdr) *out_hdr = true;
        return AUD_LANG_C;
    }
    if (aud_ends_with(path, ".lean")) {
        if (out_name) *out_name = "lean";
        return AUD_LANG_LEAN;
    }
    if (aud_ends_with(path, ".py")) {
        if (out_name) *out_name = "py";
        return AUD_LANG_PY;
    }
    if (aud_ends_with(path, ".js") || aud_ends_with(path, ".mjs") ||
        aud_ends_with(path, ".ts") || aud_ends_with(path, ".tsx")) {
        if (out_name) *out_name = "js";
        return AUD_LANG_JS;
    }
    if (out_name) *out_name = "raw";
    return AUD_LANG_RAW;
}

/* ---- Alpha-canonicalizer (pure C17, zero external deps) ---- */

static void alpha_reset(AlphaWs *aws) {
    aws->gen++;
    if (aws->gen == 0u) {
        memset(aws->slots, 0, sizeof(aws->slots));
        aws->gen = 1u;
    }
    aws->next_id = 0u;
}

static uint32_t alpha_intern_id(AlphaWs *aws, const uint8_t *src, size_t off, size_t len) {
    uint64_t h = fnv1a_bytes(src + off, len);
    if (off > (size_t)UINT32_MAX || len > (size_t)UINT32_MAX) {
        return (uint32_t)(h & 4095u);
    }
    size_t idx = (size_t)(h & (uint64_t)AUD_ALPHA_HT_MASK);
    for (size_t probe = 0u; probe < AUD_ALPHA_HT_SIZE; probe++) {
        AlphaSlot *s = &aws->slots[(idx + probe) & AUD_ALPHA_HT_MASK];
        if (s->gen != aws->gen) {
            s->hash = h;
            s->off = (uint32_t)off;
            s->len = (uint32_t)len;
            s->id = aws->next_id++;
            s->gen = aws->gen;
            return s->id;
        }
        if (s->hash == h && s->len == (uint32_t)len &&
            memcmp(src + s->off, src + off, len) == 0) {
            return s->id;
        }
    }
    return (uint32_t)(h & 4095u);
}

static bool kw_in_table(const char *const *tbl, const uint8_t *tok, size_t tlen) {
    for (size_t i = 0u; tbl[i] != NULL; i++) {
        if (strlen(tbl[i]) == tlen && memcmp(tbl[i], tok, tlen) == 0) return true;
    }
    return false;
}

static bool is_lang_keyword(uint32_t lang, bool after_hash, const uint8_t *tok, size_t tlen) {
    if (lang == AUD_LANG_C) {
        if (after_hash && kw_in_table(C_PP_KEYWORDS, tok, tlen)) return true;
        return kw_in_table(C_KEYWORDS, tok, tlen);
    }
    if (lang == AUD_LANG_LEAN || lang == AUD_LANG_LEAN_EXPR) {
        return kw_in_table(LEAN_KEYWORDS, tok, tlen);
    }
    if (lang == AUD_LANG_PY) return kw_in_table(PY_KEYWORDS, tok, tlen);
    if (lang == AUD_LANG_JS) return kw_in_table(JS_KEYWORDS, tok, tlen);
    return false;
}

static void emit_byte(uint8_t *dst, size_t cap, size_t *out_len, uint8_t b) {
    if (*out_len < cap) {
        dst[*out_len] = b;
        (*out_len)++;
    }
}

static void emit_bytes(uint8_t *dst, size_t cap, size_t *out_len, const uint8_t *src, size_t n) {
    size_t out = *out_len;
    for (size_t k = 0u; k < n && out < cap; k++) {
        dst[out++] = src[k];
    }
    *out_len = out;
}

static void emit_v_id(uint8_t *dst, size_t cap, size_t *out_len, uint32_t id) {
    uint8_t tmp[12];
    size_t len = 0u;
    uint32_t v = id;
    if (v == 0u) {
        tmp[len++] = '0';
    } else {
        while (v > 0u && len < sizeof(tmp)) {
            tmp[len++] = (uint8_t)('0' + (v % 10u));
            v /= 10u;
        }
    }
    emit_byte(dst, cap, out_len, 'v');
    while (len > 0u) {
        len--;
        emit_byte(dst, cap, out_len, tmp[len]);
    }
}

static bool is_ident_start(uint32_t lang, uint8_t c) {
    if (isalpha(c) || c == '_') return true;
    if (lang == AUD_LANG_JS && c == '$') return true;
    return false;
}

static bool is_ident_cont(uint32_t lang, uint8_t c) {
    if (isalnum(c) || c == '_') return true;
    if (lang == AUD_LANG_JS && c == '$') return true;
    if ((lang == AUD_LANG_LEAN || lang == AUD_LANG_LEAN_EXPR) &&
        (c == '\'' || c == '?' || c == '!')) {
        return true;
    }
    return false;
}

static bool is_py_str_prefix(uint8_t c) {
    return c == 'r' || c == 'R' || c == 'b' || c == 'B' ||
           c == 'f' || c == 'F' || c == 'u' || c == 'U';
}

static size_t skip_quoted_string(const uint8_t *src, size_t len, size_t start, uint8_t quote,
                                 bool allow_triple) {
    if (allow_triple && start + 2u < len &&
        src[start + 1u] == quote && src[start + 2u] == quote) {
        size_t i = start + 3u;
        while (i < len) {
            if (src[i] == '\\' && i + 1u < len) {
                i += 2u;
                continue;
            }
            if (i + 2u < len && src[i] == quote && src[i + 1u] == quote &&
                src[i + 2u] == quote) {
                return i + 3u;
            }
            i++;
        }
        return len;
    }
    size_t i = start + 1u;
    while (i < len) {
        if (src[i] == '\\' && i + 1u < len) {
            i += 2u;
            continue;
        }
        if (src[i] == quote) return i + 1u;
        i++;
    }
    return len;
}

static size_t skip_numeric_literal(const uint8_t *src, size_t len, size_t start) {
    size_t i = start;
    while (i < len) {
        uint8_t c = src[i];
        uint8_t next = (i + 1u < len) ? src[i + 1u] : 0u;
        if (isalnum(c) || c == '_') {
            if ((c == 'e' || c == 'E' || c == 'p' || c == 'P') &&
                (next == '+' || next == '-')) {
                i += 2u;
                continue;
            }
            i++;
            continue;
        }
        if (c == '.' && isdigit(next)) {
            i += 2u;
            continue;
        }
        break;
    }
    return i;
}

static size_t alpha_canonicalize(AlphaWs *aws, const uint8_t *src, size_t src_len,
                                 uint32_t lang, uint8_t *dst, size_t dst_cap) {
    if (dst_cap == 0u || src_len == 0u) return 0u;
    if (lang == AUD_LANG_RAW) {
        size_t copy = (src_len < dst_cap) ? src_len : dst_cap;
        memcpy(dst, src, copy);
        return copy;
    }

    alpha_reset(aws);
    size_t i = 0u;
    size_t out = 0u;
    bool after_hash = false;

    while (i < src_len && out < dst_cap) {
        uint8_t c = src[i];
        uint8_t next = (i + 1u < src_len) ? src[i + 1u] : 0u;

        /* Language-specific comment stripping */
        if (lang == AUD_LANG_C || lang == AUD_LANG_JS) {
            if (c == '/' && next == '/') {
                i += 2u;
                while (i < src_len && src[i] != '\n') i++;
                continue;
            }
            if (c == '/' && next == '*') {
                i += 2u;
                while (i + 1u < src_len && !(src[i] == '*' && src[i + 1u] == '/')) i++;
                i = (i + 1u < src_len) ? (i + 2u) : src_len;
                emit_byte(dst, dst_cap, &out, ' ');
                continue;
            }
        } else if (lang == AUD_LANG_LEAN || lang == AUD_LANG_LEAN_EXPR) {
            if (c == '-' && next == '-') {
                i += 2u;
                while (i < src_len && src[i] != '\n') i++;
                continue;
            }
            if (c == '/' && next == '-') {
                size_t depth = 1u;
                i += 2u;
                while (i + 1u < src_len && depth > 0u) {
                    if (src[i] == '/' && src[i + 1u] == '-') {
                        depth++;
                        i += 2u;
                    } else if (src[i] == '-' && src[i + 1u] == '/') {
                        depth--;
                        i += 2u;
                    } else {
                        i++;
                    }
                }
                if (depth > 0u) i = src_len;
                emit_byte(dst, dst_cap, &out, ' ');
                continue;
            }
        } else if (lang == AUD_LANG_PY) {
            if (c == '#') {
                i++;
                while (i < src_len && src[i] != '\n') i++;
                continue;
            }
        }

        /* Python prefixed string literals (r"...", b'...', rf"""...""", etc.) */
        if (lang == AUD_LANG_PY && is_py_str_prefix(c)) {
            if (next == '"' || next == '\'') {
                i = skip_quoted_string(src, src_len, i + 1u, next, true);
                emit_bytes(dst, dst_cap, &out, (const uint8_t *)"\"\"", 2u);
                after_hash = false;
                continue;
            }
            uint8_t third = (i + 2u < src_len) ? src[i + 2u] : 0u;
            if (is_py_str_prefix(next) && (third == '"' || third == '\'')) {
                i = skip_quoted_string(src, src_len, i + 2u, third, true);
                emit_bytes(dst, dst_cap, &out, (const uint8_t *)"\"\"", 2u);
                after_hash = false;
                continue;
            }
        }

        /* String & char literals -> normalized "" */
        if (c == '"') {
            i = skip_quoted_string(src, src_len, i, '"', lang == AUD_LANG_PY);
            emit_bytes(dst, dst_cap, &out, (const uint8_t *)"\"\"", 2u);
            after_hash = false;
            continue;
        }
        if (c == '\'' && (lang == AUD_LANG_C || lang == AUD_LANG_JS || lang == AUD_LANG_PY)) {
            i = skip_quoted_string(src, src_len, i, '\'', lang == AUD_LANG_PY);
            emit_bytes(dst, dst_cap, &out, (const uint8_t *)"\"\"", 2u);
            after_hash = false;
            continue;
        }
        if (c == '\'' && (lang == AUD_LANG_LEAN || lang == AUD_LANG_LEAN_EXPR)) {
            if (i + 2u < src_len && src[i + 1u] != '\\' && src[i + 1u] != '\n' &&
                src[i + 2u] == '\'') {
                i += 3u;
                emit_bytes(dst, dst_cap, &out, (const uint8_t *)"\"\"", 2u);
                continue;
            }
            if (i + 3u < src_len && src[i + 1u] == '\\' && src[i + 3u] == '\'') {
                i += 4u;
                emit_bytes(dst, dst_cap, &out, (const uint8_t *)"\"\"", 2u);
                continue;
            }
        }
        if (c == '`' && lang == AUD_LANG_JS) {
            i = skip_quoted_string(src, src_len, i, '`', false);
            emit_bytes(dst, dst_cap, &out, (const uint8_t *)"\"\"", 2u);
            continue;
        }

        /* Numeric literals -> normalized 0 */
        if (isdigit(c)) {
            i = skip_numeric_literal(src, src_len, i);
            emit_byte(dst, dst_cap, &out, '0');
            after_hash = false;
            continue;
        }

        /* Identifiers & keywords */
        if (is_ident_start(lang, c)) {
            size_t start = i;
            i++;
            while (i < src_len && is_ident_cont(lang, src[i])) i++;
            size_t tlen = i - start;
            if (is_lang_keyword(lang, after_hash, src + start, tlen)) {
                emit_bytes(dst, dst_cap, &out, src + start, tlen);
            } else {
                uint32_t id = alpha_intern_id(aws, src, start, tlen);
                emit_v_id(dst, dst_cap, &out, id);
            }
            after_hash = false;
            continue;
        }

        /* Track C preprocessor '#' token so directive keywords stay literal */
        if (lang == AUD_LANG_C && c == '#') {
            after_hash = true;
        } else if (c == '\n') {
            after_hash = false;
        } else if (c != ' ' && c != '\t' && c != '\r') {
            after_hash = false;
        }

        emit_byte(dst, dst_cap, &out, c);
        i++;
    }

    return out;
}

/* ---- Hash-chain LZ77 + adaptive KT bit-cost estimator ---- */

static void codec_reset_stream(MdlCodecWs *ws, uint32_t reserve_bytes) {
    if (ws->pos_base == 0u ||
        reserve_bytes > (UINT32_MAX - 1024u) ||
        ws->pos_base > (UINT32_MAX - 1024u - reserve_bytes)) {
        memset(ws->head, 0, sizeof(ws->head));
        ws->pos_base = 1u;
    }
    memset(ws->freq, 0, sizeof(ws->freq));
    ws->total_freq = 0u;
}

static uint32_t lz_hash4(uint8_t b0, uint8_t b1, uint8_t b2, uint8_t b3) {
    uint32_t v = (uint32_t)b0 | ((uint32_t)b1 << 8u) |
                 ((uint32_t)b2 << 16u) | ((uint32_t)b3 << 24u);
    v *= UINT32_C(2654435761);
    return (v >> (32u - AUD_LZ_HT_BITS)) & AUD_LZ_HT_MASK;
}

static void lz_insert_at(MdlCodecWs *ws, uint32_t pos, uint32_t h) {
    ws->prev[pos & AUD_LZ_WIN_MASK] = ws->head[h];
    ws->head[h] = pos;
}

static double kt_lit_bits(const MdlCodecWs *ws, uint8_t b) {
    double num = (double)ws->total_freq + 128.0;
    double den = (double)ws->freq[b] + 0.5;
    return 1.0 + log2(num / den);
}

static double lz_match_bits(uint32_t dist, uint32_t mlen) {
    double dist_bits = 2.0 + log2((double)dist + 1.0);
    double len_bits = 1.0 + 2.0 * floor(log2((double)(mlen - (AUD_LZ_MIN_MATCH - 1u))));
    return 1.0 + dist_bits + len_bits;
}

static double lz_eval_bits(MdlCodecWs *ws,
                           const uint8_t *const *dict_ptrs, const size_t *dict_lens, size_t ndicts,
                           const uint8_t *data, size_t data_len) {
    if (data_len == 0u) return 0.0;

    size_t total_dict = 0u;
    for (size_t di = 0u; di < ndicts; di++) {
        if (dict_ptrs && dict_ptrs[di] && dict_lens) total_dict += dict_lens[di];
    }
    size_t prime_len = (total_dict > AUD_LZ_WIN_SIZE) ? AUD_LZ_WIN_SIZE : total_dict;
    size_t skip_dict = total_dict - prime_len;

    size_t reserve = prime_len + data_len + 16u;
    uint32_t reserve_u32 = (reserve > (size_t)UINT32_MAX) ? UINT32_MAX : (uint32_t)reserve;
    codec_reset_stream(ws, reserve_u32);

    uint32_t stream_start = ws->pos_base;
    uint32_t pos = stream_start;

    /* Prime sliding window, hash chains, and byte frequencies from dictionary prefix */
    size_t skipped = 0u;
    for (size_t di = 0u; di < ndicts; di++) {
        if (!dict_ptrs || !dict_ptrs[di] || !dict_lens || dict_lens[di] == 0u) continue;
        const uint8_t *dp = dict_ptrs[di];
        size_t dl = dict_lens[di];
        size_t start_off = 0u;
        if (skipped < skip_dict) {
            size_t rem_skip = skip_dict - skipped;
            if (dl <= rem_skip) {
                skipped += dl;
                continue;
            }
            start_off = rem_skip;
            skipped = skip_dict;
        }
        for (size_t k = start_off; k < dl; k++) {
            uint8_t b = dp[k];
            ws->win[pos & AUD_LZ_WIN_MASK] = b;
            ws->freq[b]++;
            ws->total_freq++;
            if (pos >= stream_start + (AUD_LZ_MIN_MATCH - 1u)) {
                uint32_t p0 = pos - 3u;
                uint32_t h = lz_hash4(ws->win[p0 & AUD_LZ_WIN_MASK],
                                      ws->win[(p0 + 1u) & AUD_LZ_WIN_MASK],
                                      ws->win[(p0 + 2u) & AUD_LZ_WIN_MASK],
                                      ws->win[(p0 + 3u) & AUD_LZ_WIN_MASK]);
                lz_insert_at(ws, p0, h);
            }
            pos++;
        }
    }

    /* Encode target data causally against dictionary + already-seen target prefix */
    double bits = 0.0;
    size_t i = 0u;
    while (i < data_len) {
        uint32_t best_len = 0u;
        uint32_t best_dist = 0u;

        if (i + AUD_LZ_MIN_MATCH <= data_len) {
            uint32_t h = lz_hash4(data[i], data[i + 1u], data[i + 2u], data[i + 3u]);
            uint32_t cand = ws->head[h];
            uint32_t chain = 0u;

            while (cand >= stream_start && cand < pos && (pos - cand) < AUD_LZ_WIN_SIZE &&
                   chain < AUD_LZ_MAX_CHAIN) {
                uint32_t dist = pos - cand;
                size_t rem = data_len - i;
                uint32_t mlen = 0u;
                while ((size_t)mlen < rem) {
                    uint8_t wb = (mlen < dist)
                                     ? ws->win[(cand + mlen) & AUD_LZ_WIN_MASK]
                                     : data[i + (size_t)(mlen - dist)];
                    if (wb != data[i + (size_t)mlen]) break;
                    mlen++;
                }
                if (mlen >= AUD_LZ_MIN_MATCH && mlen > best_len) {
                    best_len = mlen;
                    best_dist = dist;
                    if ((size_t)mlen == rem) break;
                }
                uint32_t next_cand = ws->prev[cand & AUD_LZ_WIN_MASK];
                if (next_cand >= cand) break;
                cand = next_cand;
                chain++;
            }
        }

        bool use_match = false;
        if (best_len >= AUD_LZ_MIN_MATCH) {
            double mbits = lz_match_bits(best_dist, best_len);
            double lsum = 0.0;
            for (uint32_t k = 0u; k < best_len; k++) {
                lsum += kt_lit_bits(ws, data[i + (size_t)k]);
                if (lsum > mbits) {
                    use_match = true;
                    break;
                }
            }
            if (use_match) {
                bits += mbits;
                for (uint32_t k = 0u; k < best_len; k++) {
                    uint8_t b = data[i + (size_t)k];
                    ws->win[pos & AUD_LZ_WIN_MASK] = b;
                    if (pos >= stream_start + (AUD_LZ_MIN_MATCH - 1u)) {
                        uint32_t p0 = pos - 3u;
                        uint32_t mh = lz_hash4(ws->win[p0 & AUD_LZ_WIN_MASK],
                                               ws->win[(p0 + 1u) & AUD_LZ_WIN_MASK],
                                               ws->win[(p0 + 2u) & AUD_LZ_WIN_MASK],
                                               ws->win[(p0 + 3u) & AUD_LZ_WIN_MASK]);
                        lz_insert_at(ws, p0, mh);
                    }
                    pos++;
                }
                i += (size_t)best_len;
                continue;
            }
        }

        uint8_t b = data[i];
        bits += kt_lit_bits(ws, b);
        ws->win[pos & AUD_LZ_WIN_MASK] = b;
        ws->freq[b]++;
        ws->total_freq++;
        if (pos >= stream_start + (AUD_LZ_MIN_MATCH - 1u)) {
            uint32_t p0 = pos - 3u;
            uint32_t lh = lz_hash4(ws->win[p0 & AUD_LZ_WIN_MASK],
                                   ws->win[(p0 + 1u) & AUD_LZ_WIN_MASK],
                                   ws->win[(p0 + 2u) & AUD_LZ_WIN_MASK],
                                   ws->win[(p0 + 3u) & AUD_LZ_WIN_MASK]);
            lz_insert_at(ws, p0, lh);
        }
        pos++;
        i++;
    }

    ws->pos_base = pos + 1u;
    return bits;
}

#ifndef AUD_WASM_FREESTANDING
static void eval_joint_mdl(MdlCodecWs *ws,
                           const uint8_t *const *streams, const size_t *lens, size_t count,
                           const uint8_t *shared_buf, size_t shared_len,
                           MdlJointStats *out) {
    memset(out, 0, sizeof(*out));
    out->count = (uint32_t)count;
    for (size_t i = 0u; i < count; i++) {
        out->sum_indep_bits += lz_eval_bits(ws, NULL, NULL, 0u, streams[i], lens[i]);
        out->seq_joint_bits += lz_eval_bits(ws, streams, lens, i, streams[i], lens[i]);
    }
    if (shared_buf && shared_len > 0u) {
        out->shared_bits = lz_eval_bits(ws, NULL, NULL, 0u, shared_buf, shared_len);
        for (size_t i = 0u; i < count; i++) {
            out->sum_cond_shared_bits += lz_eval_bits(ws, &shared_buf, &shared_len, 1u,
                                                      streams[i], lens[i]);
        }
        out->extract_gain_bits =
            out->sum_indep_bits - (out->shared_bits + out->sum_cond_shared_bits);
    }
    out->joint_savings_bits = out->sum_indep_bits - out->seq_joint_bits;
}
#endif

/* ---- Metadata & classification helpers ---- */

static uint64_t count_lines(const char *text, size_t len) {
    if (len == 0u) return 0u;
    uint64_t lines = 0u;
    for (size_t i = 0u; i < len; i++) {
        if (text[i] == '\n') lines++;
    }
    if (text[len - 1u] != '\n') lines++;
    return lines;
}

static bool kw_at(const char *s, size_t len, size_t pos, const char *kw) {
    size_t klen = strlen(kw);
    if (pos + klen > len) return false;
    if (memcmp(s + pos, kw, klen) != 0) return false;
    if (pos + klen == len) return true;
    unsigned char ch = (unsigned char)s[pos + klen];
    return isspace(ch) || ch == ':' || ch == '(' || ch == '{' || ch == '[';
}

static uint64_t count_lean_theorems(const char *text, size_t len) {
    uint64_t thms = 0u;
    size_t depth = 0u;
    bool line_cmt = false;
    bool line_start = true;
    size_t i = 0u;

    while (i < len) {
        char c = text[i];
        char next = (i + 1u < len) ? text[i + 1u] : '\0';

        if (line_cmt) {
            if (c == '\n') {
                line_cmt = false;
                line_start = true;
            }
            i++;
            continue;
        }
        if (depth > 0u) {
            if (c == '/' && next == '-') {
                depth++;
                i += 2u;
                continue;
            }
            if (c == '-' && next == '/') {
                depth--;
                i += 2u;
                continue;
            }
            if (c == '\n') line_start = true;
            i++;
            continue;
        }
        if (c == '/' && next == '-') {
            depth = 1u;
            line_start = false;
            i += 2u;
            continue;
        }
        if (c == '-' && next == '-') {
            line_cmt = true;
            line_start = false;
            i += 2u;
            continue;
        }
        if (c == '\n') {
            line_start = true;
            i++;
            continue;
        }
        if (line_start) {
            if (c == ' ' || c == '\t' || c == '\r') {
                i++;
                continue;
            }
            size_t p = i;
            if (kw_at(text, len, p, "private")) {
                p += 7u;
                while (p < len && (text[p] == ' ' || text[p] == '\t')) p++;
            } else if (kw_at(text, len, p, "protected")) {
                p += 9u;
                while (p < len && (text[p] == ' ' || text[p] == '\t')) p++;
            }
            if (kw_at(text, len, p, "theorem")) thms++;
            line_start = false;
        }
        i++;
    }
    return thms;
}

static size_t count_substr_word(const char *hay, const char *word) {
    size_t wlen = strlen(word);
    if (wlen == 0u) return 0u;
    size_t hits = 0u;
    const char *p = hay;
    while ((p = strstr(p, word)) != NULL) {
        bool l_ok = (p == hay) || !(isalnum((unsigned char)p[-1]) || p[-1] == '_');
        bool r_ok = !(isalnum((unsigned char)p[wlen]) || p[wlen] == '_');
        if (l_ok && r_ok) hits++;
        p += wlen;
    }
    return hits;
}

static bool has_dir_segment(const char *rel_low, const char *dir_name) {
    size_t dlen = strlen(dir_name);
    if (aud_starts_with(rel_low, dir_name) && rel_low[dlen] == '/') return true;
    const char *p = rel_low;
    while ((p = strchr(p, '/')) != NULL) {
        p++;
        if (aud_starts_with(p, dir_name) && p[dlen] == '/') return true;
    }
    return false;
}

static char *classify_role(const char *rel_path, const char *text, uint32_t lang_id,
                           bool is_header, uint64_t lean_thms) {
    char *rel_low = aud_str_lower(rel_path);
    const char *bname = aud_basename(rel_low);
    bool has_slash = (strchr(rel_low, '/') != NULL);

    if (strstr(rel_low, "fixtures/") || strstr(rel_low, "datasets/") ||
        strstr(rel_low, "manifests/") || strstr(bname, "manifest") ||
        strstr(bname, "fixture") || strstr(bname, "dataset")) {
        free(rel_low);
        return aud_xstrdup("data_manifest");
    }
    if (has_dir_segment(rel_low, "benchmarks") ||
        has_dir_segment(rel_low, "experiments") ||
        has_dir_segment(rel_low, "scripts")) {
        free(rel_low);
        return aud_xstrdup("experiment_script");
    }
    if (has_dir_segment(rel_low, "tests") ||
        has_dir_segment(rel_low, "test") ||
        has_dir_segment(rel_low, "__tests__")) {
        free(rel_low);
        return aud_xstrdup("test");
    }
    if (has_dir_segment(rel_low, "oracles") || strstr(bname, "_oracle") ||
        strstr(bname, "oracle_")) {
        free(rel_low);
        return aud_xstrdup("domain_oracle");
    }
    if (lang_id == AUD_LANG_LEAN && !has_slash && lean_thms == 0u &&
        (strstr(text, "emit-schema") || strstr(text, "emitCHeader") ||
         strstr(text, "CellLayout64"))) {
        free(rel_low);
        return aud_xstrdup("abi_header");
    }
    if (is_header && (aud_starts_with(rel_low, "include/") || strstr(bname, "_abi")) &&
        !strstr(bname, "_cert") && !aud_starts_with(bname, "flow_")) {
        size_t loops = count_substr_word(text, "for") + count_substr_word(text, "while");
        if (loops <= 2u && (strstr(text, "typedef struct") ||
                            strstr(text, "#define ") ||
                            aud_starts_with(rel_low, "include/"))) {
            free(rel_low);
            return aud_xstrdup("abi_header");
        }
    }
    free(rel_low);
    return aud_xstrdup("logic");
}

/* ---- MinHash shingling & candidate pair sorting ---- */

static void insert_bottom_k(uint64_t *sig, size_t *sig_len, uint64_t h) {
    if (h == 0u) h = 1u;
    size_t n = *sig_len;
    for (size_t i = 0u; i < n; i++) {
        if (sig[i] == h) return;
        if (h < sig[i]) {
            size_t limit = (n < AUD_MDL_SIG_K) ? n : (AUD_MDL_SIG_K - 1u);
            for (size_t j = limit; j > i; j--) sig[j] = sig[j - 1u];
            sig[i] = h;
            if (n < AUD_MDL_SIG_K) *sig_len = n + 1u;
            return;
        }
    }
    if (n < AUD_MDL_SIG_K) {
        sig[n] = h;
        *sig_len = n + 1u;
    }
}

static void build_shingles(const uint8_t *buf, size_t len, uint64_t *sig, size_t *sig_len) {
    *sig_len = 0u;
    uint64_t win[4] = {0u, 0u, 0u, 0u};
    size_t wcount = 0u;
    size_t i = 0u;

    while (i < len) {
        while (i < len && isspace(buf[i])) i++;
        if (i >= len) break;
        uint64_t th = AUD_MDL_FNV_OFFSET;
        if (isalnum(buf[i]) || buf[i] == '_') {
            while (i < len && (isalnum(buf[i]) || buf[i] == '_')) {
                th = fnv1a_step(th, buf[i]);
                i++;
            }
        } else {
            th = fnv1a_step(th, buf[i]);
            i++;
        }
        win[0] = win[1];
        win[1] = win[2];
        win[2] = win[3];
        win[3] = th;
        wcount++;
        if (wcount >= 4u) {
            uint64_t g = AUD_MDL_FNV_OFFSET;
            for (size_t k = 0u; k < 4u; k++) g = fnv1a_step(g, win[k]);
            insert_bottom_k(sig, sig_len, g);
        }
    }
    if (*sig_len == 0u && len > 0u) {
        uint64_t g = fnv1a_bytes(buf, len);
        insert_bottom_k(sig, sig_len, g);
    }
}

static double signature_jaccard(const MdlFile *a, const MdlFile *b) {
    size_t na = a->sig_len, nb = b->sig_len;
    if (na == 0u || nb == 0u) return 0.0;
    size_t ia = 0u, ib = 0u, inter = 0u, uni = 0u;
    while (ia < na && ib < nb && uni < AUD_MDL_SIG_K) {
        uint64_t va = a->sig[ia];
        uint64_t vb = b->sig[ib];
        if (va == vb) {
            inter++;
            uni++;
            ia++;
            ib++;
        } else if (va < vb) {
            uni++;
            ia++;
        } else {
            uni++;
            ib++;
        }
    }
    while (ia < na && uni < AUD_MDL_SIG_K) { uni++; ia++; }
    while (ib < nb && uni < AUD_MDL_SIG_K) { uni++; ib++; }
    if (uni == 0u) return 0.0;
    return (double)inter / (double)uni;
}

static int cmp_pair_jaccard_desc(const void *pa, const void *pb) {
    const MdlPair *a = (const MdlPair *)pa;
    const MdlPair *b = (const MdlPair *)pb;
    if (b->jaccard > a->jaccard) return 1;
    if (b->jaccard < a->jaccard) return -1;
    return 0;
}

static int cmp_pair_mi_desc(const void *pa, const void *pb) {
    const MdlPair *a = (const MdlPair *)pa;
    const MdlPair *b = (const MdlPair *)pb;
    if (b->is_duplicate != a->is_duplicate) return b->is_duplicate ? 1 : -1;
    if (b->mi_bytes > a->mi_bytes) return 1;
    if (b->mi_bytes < a->mi_bytes) return -1;
    return 0;
}

static double ensure_file_alpha_bits(MdlCodecWs *ws, MdlFile *f) {
    if (!f->has_stream_eval) {
        f->alpha_bits = lz_eval_bits(ws, NULL, NULL, 0u, f->canon, f->canon_len);
        f->has_stream_eval = true;
    }
    return f->alpha_bits;
}

#ifndef AUD_WASM_FREESTANDING
static size_t uf_find(size_t *parent, size_t x) {
    while (parent[x] != x) {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    return x;
}
#endif

static void mdl_file_free(MdlFile *f) {
    free(f->abs_path);
    free(f->repo);
    free(f->rel_path);
    free(f->label);
    free(f->role);
    free(f->canon);
}

/* Shared indexing & pair-evaluation core used by both CLI and in-memory WASM API. */
static void mdl_index_buffer(MdlCodecWs *ws, AlphaWs *aws,
                             uint8_t *canon_scratch, size_t canon_cap,
                             const char *abs_path, const char *repo,
                             const char *rel_path, const char *label,
                             const uint8_t *raw_buf, size_t raw_len,
                             MdlFile *mf) {
    char *raw_txt = aud_xmalloc(raw_len + 1u);
    if (raw_len > 0u && raw_buf) memcpy(raw_txt, raw_buf, raw_len);
    raw_txt[raw_len] = '\0';

    const char *lang_str = "raw";
    bool is_hdr = false;
    uint32_t lang_id = ext_to_lang(rel_path, &lang_str, &is_hdr);
    uint64_t loc = count_lines(raw_txt, raw_len);
    uint64_t thms = (lang_id == AUD_LANG_LEAN) ? count_lean_theorems(raw_txt, raw_len) : 0u;
    char *role = classify_role(rel_path, raw_txt, lang_id, is_hdr, thms);

    double raw_bits = lz_eval_bits(ws, NULL, NULL, 0u, (const uint8_t *)raw_txt, raw_len);
    uint64_t fast_bytes = (uint64_t)ceil(raw_bits / 8.0);

    memset(mf, 0, sizeof(*mf));
    mf->abs_path = abs_path ? aud_xstrdup(abs_path) : NULL;
    mf->repo = aud_xstrdup(repo);
    mf->rel_path = aud_xstrdup(rel_path);
    mf->label = aud_xstrdup(label);
    mf->role = role;
    mf->lang_str = lang_str;
    mf->lang_id = lang_id;
    mf->is_header = is_hdr;
    mf->raw_bytes = (uint64_t)raw_len;
    mf->loc = loc;
    mf->fast_mdl_bytes = fast_bytes;
    mf->lean_theorems = thms;

    if (strcmp(role, "logic") == 0) {
        size_t clen = alpha_canonicalize(aws, (const uint8_t *)raw_txt, raw_len,
                                         lang_id, canon_scratch, canon_cap);
        if (clen > 0u) {
            mf->canon = aud_xmalloc(clen);
            memcpy(mf->canon, canon_scratch, clen);
            mf->canon_len = clen;
        } else if (raw_len > 0u) {
            mf->canon = aud_xmalloc(raw_len);
            memcpy(mf->canon, raw_txt, raw_len);
            mf->canon_len = raw_len;
        }
        if (mf->canon_len > 0u) {
            build_shingles(mf->canon, mf->canon_len, mf->sig, &mf->sig_len);
        }
    }
    free(raw_txt);
}

static size_t mdl_eval_pairs(MdlCodecWs *ws, MdlFile *files, size_t nfiles,
                             bool intra, size_t max_ncd_eval,
                             MdlPair **out_cands, size_t *out_eval_limit) {
    size_t cands_cap = 64u;
    MdlPair *cands = aud_xcalloc(cands_cap, sizeof(MdlPair));
    size_t ncands = 0u;
    for (size_t i = 0u; i < nfiles; i++) {
        if (!files[i].canon) continue;
        for (size_t j = i + 1u; j < nfiles; j++) {
            if (!files[j].canon) continue;
            if (files[i].lang_id != files[j].lang_id) continue;
            if (!intra && strcmp(files[i].repo, files[j].repo) == 0) continue;
            double jac = signature_jaccard(&files[i], &files[j]);
            if (jac < 0.12) continue;
            if (ncands >= cands_cap) {
                cands_cap *= 2u;
                cands = aud_xrealloc(cands, cands_cap * sizeof(MdlPair));
            }
            MdlPair *p = &cands[ncands++];
            memset(p, 0, sizeof(*p));
            p->a = i;
            p->b = j;
            p->jaccard = jac;
        }
    }

    if (ncands > 1u) qsort(cands, ncands, sizeof(MdlPair), cmp_pair_jaccard_desc);
    size_t eval_limit = (ncands < max_ncd_eval) ? ncands : max_ncd_eval;
    size_t duplicate_count = 0u;

    for (size_t ci = 0u; ci < eval_limit; ci++) {
        MdlPair *p = &cands[ci];
        MdlFile *fa = &files[p->a];
        MdlFile *fb = &files[p->b];
        double ba = ensure_file_alpha_bits(ws, fa);
        double bb = ensure_file_alpha_bits(ws, fb);
        const uint8_t *pa = fa->canon;
        const uint8_t *pb = fb->canon;
        size_t la = fa->canon_len;
        size_t lb = fb->canon_len;

        double eba = lz_eval_bits(ws, &pa, &la, 1u, pb, lb);
        double eab = lz_eval_bits(ws, &pb, &lb, 1u, pa, la);

        double opt1 = ba + eba;
        double opt2 = bb + eab;
        double joint_b = (opt1 < opt2) ? opt1 : opt2;
        double indep_b = ba + bb;
        double min_bits = (ba < bb) ? ba : bb;
        double max_bits = (ba > bb) ? ba : bb;

        double ncd = (max_bits > 0.0 && joint_b > min_bits)
                         ? ((joint_b - min_bits) / max_bits)
                         : 0.0;
        double mi_b = (indep_b > joint_b) ? ((indep_b - joint_b) / 8.0) : 0.0;
        double min_b = min_bits / 8.0;
        double redund = (min_b > 0.0) ? ((mi_b / min_b) * 100.0) : 0.0;

        p->alpha_ncd = ncd;
        p->mi_bytes = mi_b;
        p->redund_pct = redund;
        p->is_duplicate = (ncd <= 0.45 && mi_b >= 128.0);
        if (p->is_duplicate) duplicate_count++;
    }

    if (eval_limit > 1u) qsort(cands, eval_limit, sizeof(MdlPair), cmp_pair_mi_desc);
    *out_cands = cands;
    *out_eval_limit = eval_limit;
    return duplicate_count;
}

/* ---- Public API ---- */

AudJson *aud_mdl_audit_mem(const char *const *names, const uint8_t *const *bufs,
                          const size_t *lens, size_t nfiles_in, bool intra) {
    size_t max_buf = 0u;
    for (size_t i = 0u; i < nfiles_in; i++) {
        if (bufs && lens && bufs[i] && lens[i] > max_buf && lens[i] <= AUD_MAX_SOURCE_BYTES) {
            max_buf = lens[i];
        }
    }
    size_t canon_cap = max_buf * 2u + 4096u;
    MdlCodecWs *ws = aud_xcalloc(1u, sizeof(MdlCodecWs));
    AlphaWs *aws = aud_xcalloc(1u, sizeof(AlphaWs));
    uint8_t *canon_scratch = aud_xmalloc(canon_cap);

    MdlFile *files = aud_xcalloc(nfiles_in ? nfiles_in : 1u, sizeof(MdlFile));
    size_t nfiles = 0u;

    for (size_t i = 0u; i < nfiles_in; i++) {
        if (!bufs || !lens || !bufs[i] || lens[i] == 0u || lens[i] > AUD_MAX_SOURCE_BYTES) continue;
        const char *name = (names && names[i] && names[i][0]) ? names[i] : "file.c";
        const char *sl = strchr(name, '/');
        char *repo = sl ? aud_xstrndup(name, (size_t)(sl - name)) : aud_xstrdup("mem");
        const char *rel = sl ? (sl + 1) : name;
        mdl_index_buffer(ws, aws, canon_scratch, canon_cap,
                         NULL, repo, rel, name, bufs[i], lens[i], &files[nfiles++]);
        free(repo);
    }

    uint64_t total_logic_files = 0u, total_logic_loc = 0u;
    uint64_t total_raw_bytes = 0u, total_fast_mdl_bytes = 0u;
    for (size_t i = 0u; i < nfiles; i++) {
        if (strcmp(files[i].role, "logic") != 0) continue;
        total_logic_files++;
        total_logic_loc += files[i].loc;
        total_raw_bytes += files[i].raw_bytes;
        total_fast_mdl_bytes += files[i].fast_mdl_bytes;
    }

    MdlPair *cands = NULL;
    size_t eval_limit = 0u;
    size_t duplicate_count = mdl_eval_pairs(ws, files, nfiles, intra, 128u, &cands, &eval_limit);

    AudJson *dups_arr = aud_jarr();
    for (size_t i = 0u; i < eval_limit; i++) {
        const MdlPair *p = &cands[i];
        if (!p->is_duplicate) continue;
        double sim = 1.0 - p->alpha_ncd;
        if (sim < 0.0) sim = 0.0;
        if (sim > 1.0) sim = 1.0;
        const char *kind = (strcmp(files[p->a].repo, files[p->b].repo) == 0) ? "intra" : "cross";
        AudJson *dj = aud_jobj();
        aud_jobj_set(dj, "a", aud_jstr(files[p->a].label));
        aud_jobj_set(dj, "b", aud_jstr(files[p->b].label));
        aud_jobj_set(dj, "similarity", aud_jdbl(sim));
        aud_jobj_set(dj, "shared_bytes", aud_jdbl(p->mi_bytes));
        aud_jobj_set(dj, "kind", aud_jstr(kind));
        aud_jarr_push(dups_arr, dj);
    }

    double redund_pct = (total_raw_bytes > 0u && total_raw_bytes > total_fast_mdl_bytes)
                            ? (((double)(total_raw_bytes - total_fast_mdl_bytes) / (double)total_raw_bytes) * 100.0)
                            : 0.0;

    AudJson *res = aud_jobj();
    aud_jobj_set(res, "files_indexed", aud_jint((int64_t)nfiles));
    aud_jobj_set(res, "logic_files", aud_jint((int64_t)total_logic_files));
    aud_jobj_set(res, "logic_loc", aud_jint((int64_t)total_logic_loc));
    aud_jobj_set(res, "raw_bytes", aud_jint((int64_t)total_raw_bytes));
    aud_jobj_set(res, "fast_mdl_bytes", aud_jint((int64_t)total_fast_mdl_bytes));
    aud_jobj_set(res, "redundancy_pct", aud_jdbl(redund_pct));
    aud_jobj_set(res, "dup_count", aud_jint((int64_t)duplicate_count));
    aud_jobj_set(res, "duplicates", dups_arr);

    free(cands);
    for (size_t i = 0u; i < nfiles; i++) mdl_file_free(&files[i]);
    free(files);
    free(canon_scratch);
    free(aws);
    free(ws);
    return res;
}

#ifndef AUD_WASM_FREESTANDING
AudJson *aud_mdl_run_ex(const AudMdlOpts *opts, bool intra) {
    double t0 = aud_now_ms();
    AudStrVec fallback_roots;
    aud_sv_init(&fallback_roots);
    const AudStrVec *roots = (opts && opts->roots && opts->roots->len > 0u) ? opts->roots : &fallback_roots;
    if (roots == &fallback_roots) aud_sv_push(&fallback_roots, ".");

    size_t max_ncd_eval = (opts && opts->max_ncd_eval > 0u) ? opts->max_ncd_eval : 80u;
    size_t top_pairs = (opts && opts->top_pairs > 0u) ? opts->top_pairs : 20u;

    MdlCodecWs *ws = aud_xcalloc(1u, sizeof(MdlCodecWs));
    AlphaWs *aws = aud_xcalloc(1u, sizeof(AlphaWs));
    size_t canon_cap = (size_t)AUD_MAX_SOURCE_BYTES * 2u + 4096u;
    uint8_t *canon_scratch = aud_xmalloc(canon_cap);

    size_t files_cap = 64u;
    MdlFile *files = aud_xcalloc(files_cap, sizeof(MdlFile));
    size_t nfiles = 0u;
    AudMap seen_paths;
    aud_map_init(&seen_paths);
    AudStrVec repo_names;
    aud_sv_init(&repo_names);

    for (size_t ri = 0u; ri < roots->len; ri++) {
        char *rabs = aud_realpath(roots->items[ri]);
        if (!rabs || !aud_is_dir(rabs)) {
            free(rabs);
            continue;
        }
        const char *rbase = aud_basename(rabs);
        aud_sv_push_unique(&repo_names, rbase);

        AudStrVec found;
        aud_sv_init(&found);
        aud_collect_files_ext(rabs, MDL_SKIP_DIRS, 14u, MDL_EXTS, true, &found);

        for (size_t fi = 0u; fi < found.len; fi++) {
            const char *rel = found.items[fi];
            char *fpath = aud_path_join(rabs, rel);
            char *freal = aud_realpath(fpath);
            const char *key = freal ? freal : fpath;
            if (aud_map_has(&seen_paths, key)) {
                free(freal);
                free(fpath);
                continue;
            }
            struct stat st;
            if (stat(fpath, &st) != 0 || !S_ISREG(st.st_mode)) {
                free(freal);
                free(fpath);
                continue;
            }
            uint64_t fsz = (uint64_t)st.st_size;
            if (fsz < AUD_MDL_MIN_BYTES || fsz > (uint64_t)AUD_MAX_SOURCE_BYTES) {
                free(freal);
                free(fpath);
                continue;
            }
            size_t raw_len = 0u;
            char *raw_txt = aud_read_file(fpath, &raw_len);
            if (!raw_txt || raw_len < AUD_MDL_MIN_BYTES || raw_len > AUD_MAX_SOURCE_BYTES) {
                free(raw_txt);
                free(freal);
                free(fpath);
                continue;
            }
            aud_map_set(&seen_paths, key, (void *)1);

            char *label = aud_fmt("%s/%s", rbase, rel);
            if (nfiles >= files_cap) {
                files_cap *= 2u;
                files = aud_xrealloc(files, files_cap * sizeof(MdlFile));
            }
            mdl_index_buffer(ws, aws, canon_scratch, canon_cap,
                             freal ? freal : fpath, rbase, rel, label,
                             (const uint8_t *)raw_txt, raw_len, &files[nfiles++]);
            free(label);
            free(freal);
            free(fpath);
            free(raw_txt);
        }
        aud_sv_free(&found);
        free(rabs);
    }

    uint64_t total_logic_files = 0u, total_logic_loc = 0u, total_raw_bytes = 0u;
    uint64_t total_fast_mdl_bytes = 0u, total_lean_thms = 0u;
    for (size_t i = 0u; i < nfiles; i++) {
        if (strcmp(files[i].role, "logic") != 0) continue;
        total_logic_files++;
        total_logic_loc += files[i].loc;
        total_raw_bytes += files[i].raw_bytes;
        total_fast_mdl_bytes += files[i].fast_mdl_bytes;
        total_lean_thms += files[i].lean_theorems;
    }

    MdlPair *cands = NULL;
    size_t eval_limit = 0u;
    size_t duplicate_count = mdl_eval_pairs(ws, files, nfiles, intra, max_ncd_eval, &cands, &eval_limit);

    /* Connected components of duplicate pairs -> joint MDL clusters */
    AudJson *clusters_arr = aud_jarr();
    if (duplicate_count > 0u && nfiles > 0u) {
        size_t *parent = aud_xmalloc(nfiles * sizeof(size_t));
        bool *in_dup = aud_xcalloc(nfiles, sizeof(bool));
        for (size_t i = 0u; i < nfiles; i++) parent[i] = i;
        for (size_t ci = 0u; ci < eval_limit; ci++) {
            if (!cands[ci].is_duplicate) continue;
            in_dup[cands[ci].a] = true;
            in_dup[cands[ci].b] = true;
            size_t ra = uf_find(parent, cands[ci].a);
            size_t rb = uf_find(parent, cands[ci].b);
            if (ra != rb) parent[rb] = ra;
        }
        bool *done = aud_xcalloc(nfiles, sizeof(bool));
        for (size_t i = 0u; i < nfiles; i++) {
            if (!in_dup[i]) continue;
            size_t root = uf_find(parent, i);
            if (done[root]) continue;
            done[root] = true;

            const uint8_t *ptrs[AUD_MDL_GROUP_MAX];
            size_t lens[AUD_MDL_GROUP_MAX];
            size_t mcnt = 0u;
            AudStrVec members, crepos;
            aud_sv_init(&members);
            aud_sv_init(&crepos);

            for (size_t j = 0u; j < nfiles && mcnt < AUD_MDL_GROUP_MAX; j++) {
                if (in_dup[j] && uf_find(parent, j) == root) {
                    ptrs[mcnt] = files[j].canon;
                    lens[mcnt] = files[j].canon_len;
                    mcnt++;
                    aud_sv_push(&members, files[j].label);
                    aud_sv_push_unique(&crepos, files[j].repo);
                }
            }
            if (mcnt >= 2u && (intra || crepos.len >= 2u)) {
                MdlJointStats jm;
                eval_joint_mdl(ws, ptrs, lens, mcnt, ptrs[0], lens[0], &jm);
                double delta_b = jm.joint_savings_bits / 8.0;
                AudJson *cj = aud_jobj();
                aud_jobj_set(cj, "lang", aud_jstr(files[root].lang_str));
                aud_jobj_set(cj, "delta_mdl_bytes", aud_jdbl(delta_b));
                aud_jobj_set(cj, "repos", aud_jarr_from_sv(&crepos));
                aud_jobj_set(cj, "members", aud_jarr_from_sv(&members));
                aud_jarr_push(clusters_arr, cj);
            }
            aud_sv_free(&members);
            aud_sv_free(&crepos);
        }
        free(done);
        free(in_dup);
        free(parent);
    }

    AudJson *pairs_arr = aud_jarr();
    size_t shown = (eval_limit < top_pairs) ? eval_limit : top_pairs;
    for (size_t i = 0u; i < shown; i++) {
        const MdlPair *p = &cands[i];
        AudJson *pj = aud_jobj();
        aud_jobj_set(pj, "a", aud_jstr(files[p->a].label));
        aud_jobj_set(pj, "b", aud_jstr(files[p->b].label));
        aud_jobj_set(pj, "lang", aud_jstr(files[p->a].lang_str));
        aud_jobj_set(pj, "jaccard", aud_jdbl(p->jaccard));
        aud_jobj_set(pj, "alpha_ncd", aud_jdbl(p->alpha_ncd));
        aud_jobj_set(pj, "mi_bytes", aud_jdbl(p->mi_bytes));
        aud_jobj_set(pj, "redundancy_pct", aud_jdbl(p->redund_pct));
        aud_jobj_set(pj, "is_duplicate", aud_jbool(p->is_duplicate));
        aud_jarr_push(pairs_arr, pj);
    }

    double b_per_thm = (total_lean_thms > 0u)
                           ? ((double)total_fast_mdl_bytes / (double)total_lean_thms)
                           : 0.0;

    AudJson *summary = aud_jobj();
    aud_jobj_set(summary, "total_logic_files", aud_jint((int64_t)total_logic_files));
    aud_jobj_set(summary, "total_logic_loc", aud_jint((int64_t)total_logic_loc));
    aud_jobj_set(summary, "total_raw_bytes", aud_jint((int64_t)total_raw_bytes));
    aud_jobj_set(summary, "total_fast_mdl_bytes", aud_jint((int64_t)total_fast_mdl_bytes));
    aud_jobj_set(summary, "total_lean_theorems", aud_jint((int64_t)total_lean_thms));
    aud_jobj_set(summary, "compressed_bytes_per_lean_theorem", aud_jdbl(b_per_thm));

    AudJson *res = aud_jobj();
    aud_jobj_set(res, "schema", aud_jstr("auditor.mdl.v1"));
    aud_jobj_set(res, "repos", aud_jarr_from_sv(&repo_names));
    aud_jobj_set(res, "files_indexed", aud_jint((int64_t)nfiles));
    aud_jobj_set(res, "candidate_pairs_evaluated", aud_jint((int64_t)eval_limit));
    aud_jobj_set(res, "duplicate_pairs", aud_jint((int64_t)duplicate_count));
    aud_jobj_set(res, "global_mdl_summary", summary);
    aud_jobj_set(res, "logic_clusters", clusters_arr);
    aud_jobj_set(res, "pairs", pairs_arr);
    aud_jobj_set(res, "elapsed_ms", aud_jdbl(aud_now_ms() - t0));

    free(cands);
    for (size_t i = 0u; i < nfiles; i++) mdl_file_free(&files[i]);
    free(files);
    aud_sv_free(&repo_names);
    aud_map_free(&seen_paths, NULL);
    aud_sv_free(&fallback_roots);
    free(canon_scratch);
    free(aws);
    free(ws);
    return res;
}

AudJson *aud_mdl_run(const AudMdlOpts *opts) {
    return aud_mdl_run_ex(opts, false);
}

AudJson *aud_mdl_group_run(const AudMdlGroupOpts *opts) {
    AudJson *res = aud_jobj();
    aud_jobj_set(res, "schema", aud_jstr("auditor.mdl_group.v1"));
    if (!opts || !opts->files || opts->files->len == 0u) {
        aud_jobj_set(res, "ok", aud_jbool(false));
        aud_jobj_set(res, "error", aud_jstr("no input files"));
        return res;
    }

    const char *lang_name = "raw";
    uint32_t lang_id = parse_lang_id(opts->lang, &lang_name);
    size_t n = (opts->files->len < AUD_MDL_GROUP_MAX) ? opts->files->len : AUD_MDL_GROUP_MAX;

    MdlCodecWs *ws = aud_xcalloc(1u, sizeof(MdlCodecWs));
    AlphaWs *aws = aud_xcalloc(1u, sizeof(AlphaWs));

    uint8_t *bufs[AUD_MDL_GROUP_MAX] = {0};
    const uint8_t *ptrs[AUD_MDL_GROUP_MAX] = {0};
    size_t lens[AUD_MDL_GROUP_MAX] = {0};
    size_t loaded = 0u;

    for (size_t i = 0u; i < n; i++) {
        size_t flen = 0u;
        char *raw = aud_read_file(opts->files->items[i], &flen);
        if (!raw || flen == 0u || flen > AUD_MAX_SOURCE_BYTES) {
            free(raw);
            continue;
        }
        if (opts->alpha) {
            size_t cap = flen * 2u + 4096u;
            uint8_t *cb = aud_xmalloc(cap);
            size_t clen = alpha_canonicalize(aws, (const uint8_t *)raw, flen, lang_id, cb, cap);
            free(raw);
            bufs[loaded] = cb;
            ptrs[loaded] = cb;
            lens[loaded] = clen;
        } else {
            bufs[loaded] = (uint8_t *)raw;
            ptrs[loaded] = (const uint8_t *)raw;
            lens[loaded] = flen;
        }
        loaded++;
    }

    uint8_t *shared_buf = NULL;
    size_t shared_len = 0u;
    if (opts->shared_path && *opts->shared_path) {
        size_t slen = 0u;
        char *sraw = aud_read_file(opts->shared_path, &slen);
        if (sraw && slen > 0u && slen <= AUD_MAX_SOURCE_BYTES) {
            if (opts->alpha) {
                size_t cap = slen * 2u + 4096u;
                shared_buf = aud_xmalloc(cap);
                shared_len = alpha_canonicalize(aws, (const uint8_t *)sraw, slen,
                                                lang_id, shared_buf, cap);
                free(sraw);
            } else {
                shared_buf = (uint8_t *)sraw;
                shared_len = slen;
            }
        } else {
            free(sraw);
        }
    }

    if (loaded == 0u) {
        aud_jobj_set(res, "ok", aud_jbool(false));
        aud_jobj_set(res, "error", aud_jstr("no readable non-empty files"));
    } else {
        MdlJointStats jm;
        eval_joint_mdl(ws, ptrs, lens, loaded, shared_buf, shared_len, &jm);
        double indep_b = jm.sum_indep_bits / 8.0;
        double seq_b = jm.seq_joint_bits / 8.0;
        double shared_b = jm.shared_bits / 8.0;
        double sav_b = jm.joint_savings_bits / 8.0;
        double gain_b = jm.extract_gain_bits / 8.0;
        double red_pct = (indep_b > 0.0) ? ((sav_b / indep_b) * 100.0) : 0.0;

        aud_jobj_set(res, "ok", aud_jbool(true));
        aud_jobj_set(res, "lang", aud_jstr(lang_name));
        aud_jobj_set(res, "alpha", aud_jbool(opts->alpha));
        aud_jobj_set(res, "count", aud_jint((int64_t)jm.count));
        aud_jobj_set(res, "sum_indep_bytes", aud_jdbl(indep_b));
        aud_jobj_set(res, "seq_joint_bytes", aud_jdbl(seq_b));
        aud_jobj_set(res, "shared_bytes", aud_jdbl(shared_b));
        aud_jobj_set(res, "joint_savings_bytes", aud_jdbl(sav_b));
        aud_jobj_set(res, "extract_gain_bytes", aud_jdbl(gain_b));
        aud_jobj_set(res, "redundancy_pct", aud_jdbl(red_pct));
    }

    for (size_t i = 0u; i < loaded; i++) free(bufs[i]);
    free(shared_buf);
    free(aws);
    free(ws);
    return res;
}

#define HIST_MIN_BLOB_BYTES    64u
#define HIST_MAX_BLOB_BYTES    AUD_MAX_SOURCE_BYTES
#define HIST_CORPUS_CAP_BYTES  (96u * 1024u)
#define HIST_MAX_ORPHAN_CANDS  48u

typedef struct {
    char sha[41];
    uint64_t size;
    char *path;
} HistTreeEntry;

typedef struct {
    uint8_t *data;
    size_t len;
} HistBlob;

static void hist_blob_free(void *p) {
    HistBlob *b = (HistBlob *)p;
    if (!b) return;
    free(b->data);
    free(b);
}

typedef struct {
    char commit_sha[9];
    char subject[73];
    char *path;
    const char *lang_name;
    uint32_t lang_id;
    char old_sha[41];
    char new_sha[41];
    size_t commit_idx;
} HistEdge;

typedef struct {
    char commit[9];
    char subject[73];
    char *path;
    const char *lang_name;
    double raw_ncd;
    double alpha_ncd;
    double alpha_lba_bytes;
    bool is_noise;
} HistTransition;

typedef struct {
    char *path;
    const char *lang_name;
    uint32_t lang_id;
    AudStrVec shas;
} HistRevList;

typedef struct {
    char sha[41];
    char last_commit[9];
    char *path;
    const char *lang_name;
    uint32_t lang_id;
    double arch_w;
    double pre_score;
    double raw_bytes;
    double comp_bytes;
    double bpb;
    double weighted_invs;
    double inv_dens;
    double novelty;
    double score;
} HistOrphan;

static int cmp_hist_trans_desc(const void *a, const void *b) {
    const HistTransition *ta = (const HistTransition *)a;
    const HistTransition *tb = (const HistTransition *)b;
    if (ta->alpha_lba_bytes < tb->alpha_lba_bytes) return 1;
    if (ta->alpha_lba_bytes > tb->alpha_lba_bytes) return -1;
    return 0;
}

static int cmp_hist_orphan_pre_desc(const void *a, const void *b) {
    const HistOrphan *oa = (const HistOrphan *)a;
    const HistOrphan *ob = (const HistOrphan *)b;
    if (oa->pre_score < ob->pre_score) return 1;
    if (oa->pre_score > ob->pre_score) return -1;
    return 0;
}

static int cmp_hist_orphan_score_desc(const void *a, const void *b) {
    const HistOrphan *oa = (const HistOrphan *)a;
    const HistOrphan *ob = (const HistOrphan *)b;
    if (oa->score < ob->score) return 1;
    if (oa->score > ob->score) return -1;
    return 0;
}

static int cmp_rev_list_ptr_desc(const void *a, const void *b) {
    const HistRevList *ra = *(const HistRevList *const *)a;
    const HistRevList *rb = *(const HistRevList *const *)b;
    if (ra->shas.len < rb->shas.len) return 1;
    if (ra->shas.len > rb->shas.len) return -1;
    return 0;
}

static double clamp_d(double v, double lo, double hi) {
    if (v < lo) return lo;
    if (v > hi) return hi;
    return v;
}

static uint32_t hist_detect_lang(const char *path, const char **out_name, bool *out_tracked) {
    const char *lname = "raw";
    uint32_t lid = ext_to_lang(path, &lname, NULL);
    if (lid != AUD_LANG_RAW) {
        if (out_name) *out_name = lname;
        if (out_tracked) *out_tracked = true;
        return lid;
    }
    if (aud_ends_with(path, ".c") || aud_ends_with(path, ".h") ||
        aud_ends_with(path, ".m") || aud_ends_with(path, ".mm") ||
        aud_ends_with(path, ".cpp") || aud_ends_with(path, ".hpp") ||
        aud_ends_with(path, ".rs")) {
        if (out_name) *out_name = "c";
        if (out_tracked) *out_tracked = true;
        return AUD_LANG_C;
    }
    if (out_name) *out_name = "raw";
    if (out_tracked) {
        const char *base = aud_basename(path);
        *out_tracked = aud_ends_with(path, ".md") || aud_ends_with(path, ".txt") ||
                       aud_ends_with(path, ".json") || aud_ends_with(path, ".toml") ||
                       aud_ends_with(path, ".yml") || aud_ends_with(path, ".yaml") ||
                       aud_ends_with(path, ".sh") || aud_ends_with(path, ".css") ||
                       aud_ends_with(path, ".html") || aud_ends_with(path, ".sql") ||
                       strcmp(base, "Makefile") == 0 || strcmp(base, "README") == 0 ||
                       strcmp(base, "LICENSE") == 0;
    }
    return AUD_LANG_RAW;
}

static bool is_archive_seg(const char *seg, size_t len) {
    static const char *const ARCH[] = {
        "archive", "archived", "backup", "backups", "deprecated", "legacy", "old", NULL
    };
    for (size_t i = 0; ARCH[i]; i++) {
        size_t al = strlen(ARCH[i]);
        if (al != len) continue;
        bool eq = true;
        for (size_t j = 0; j < len; j++) {
            if (tolower((unsigned char)seg[j]) != ARCH[i][j]) { eq = false; break; }
        }
        if (eq) return true;
    }
    return false;
}

static double path_archive_weight(const char *rel_path) {
    const char *p = rel_path;
    while (p && *p) {
        const char *sl = strchr(p, '/');
        if (!sl) break;
        if (is_archive_seg(p, (size_t)(sl - p))) return 0.25;
        p = sl + 1;
    }
    return 1.0;
}

static bool is_word_ch(unsigned char c) {
    return isalnum(c) || c == '_';
}

static bool tok_match_at(const char *s, size_t len, size_t pos, const char *kw) {
    size_t kl = strlen(kw);
    if (pos + kl > len) return false;
    if (memcmp(s + pos, kw, kl) != 0) return false;
    bool left_ok = (pos == 0) || !is_word_ch((unsigned char)s[pos - 1]);
    bool right_ok = (pos + kl == len) || !is_word_ch((unsigned char)s[pos + kl]);
    return left_ok && right_ok;
}

static double count_structural_invariants(const uint8_t *buf, size_t len, uint32_t lang_id) {
    if (!buf || len == 0 || lang_id == AUD_LANG_RAW) return 0.0;
    const char *s = (const char *)buf;
    double score = 0.0;
    if (lang_id == AUD_LANG_LEAN) {
        size_t pos = 0;
        while (pos < len) {
            size_t nl = pos;
            while (nl < len && s[nl] != '\n') nl++;
            size_t i = pos;
            while (i < nl && (s[i] == ' ' || s[i] == '\t')) i++;
            if (tok_match_at(s, nl, i, "private")) {
                i += 7;
                while (i < nl && (s[i] == ' ' || s[i] == '\t')) i++;
            } else if (tok_match_at(s, nl, i, "protected")) {
                i += 9;
                while (i < nl && (s[i] == ' ' || s[i] == '\t')) i++;
            }
            if (tok_match_at(s, nl, i, "theorem") || tok_match_at(s, nl, i, "lemma")) {
                score += 4.0;
            } else if (tok_match_at(s, nl, i, "structure") || tok_match_at(s, nl, i, "inductive") ||
                       tok_match_at(s, nl, i, "class") || tok_match_at(s, nl, i, "axiom")) {
                score += 2.5;
            } else if (tok_match_at(s, nl, i, "def") || tok_match_at(s, nl, i, "abbrev")) {
                score += 0.8;
            }
            pos = (nl < len) ? nl + 1 : len;
        }
        return score;
    }
    if (lang_id == AUD_LANG_C) {
        for (size_t i = 0; i < len; i++) {
            char c = s[i];
            if (c == '_' && tok_match_at(s, len, i, "_Static_assert")) { score += 3.0; i += 13; }
            else if (c == 's') {
                if (tok_match_at(s, len, i, "static_assert")) { score += 3.0; i += 12; }
                else if (tok_match_at(s, len, i, "static")) {
                    size_t j = i + 6;
                    while (j < len && isspace((unsigned char)s[j])) j++;
                    if (tok_match_at(s, len, j, "inline")) { score += 2.0; i = j + 5; }
                }
            } else if (c == 't' && tok_match_at(s, len, i, "typedef")) {
                size_t j = i + 7;
                while (j < len && isspace((unsigned char)s[j])) j++;
                if (tok_match_at(s, len, j, "struct")) { score += 1.5; i = j + 5; }
            } else if (c == 'a' && tok_match_at(s, len, i, "assert")) {
                size_t j = i + 6;
                while (j < len && (s[j] == ' ' || s[j] == '\t')) j++;
                if (j < len && s[j] == '(') { score += 0.5; i = j; }
            }
        }
        return score;
    }
    if (lang_id == AUD_LANG_PY) {
        size_t pos = 0;
        while (pos < len) {
            size_t nl = pos;
            while (nl < len && s[nl] != '\n') nl++;
            size_t i = pos;
            while (i < nl && (s[i] == ' ' || s[i] == '\t')) i++;
            if (tok_match_at(s, nl, i, "def") || tok_match_at(s, nl, i, "class")) {
                score += 1.2;
            }
            for (size_t k = i; k < nl; k++) {
                if (s[k] == 'a' && tok_match_at(s, nl, k, "assert")) { score += 0.5; k += 5; }
            }
            pos = (nl < len) ? nl + 1 : len;
        }
        return score;
    }
    if (lang_id == AUD_LANG_JS) {
        for (size_t i = 0; i < len; i++) {
            if ((s[i] == 'f' && tok_match_at(s, len, i, "function")) ||
                (s[i] == 'c' && tok_match_at(s, len, i, "class"))) {
                score += 1.0;
                i += 4;
            } else if (s[i] == 'a' && tok_match_at(s, len, i, "assert")) {
                size_t j = i + 6;
                while (j < len && (s[j] == ' ' || s[j] == '\t')) j++;
                if (j < len && s[j] == '(') { score += 0.5; i = j; }
            }
        }
        return score;
    }
    return 0.0;
}

static HistTreeEntry *git_parse_ls_tree(const char *repo, const char *treeish, size_t *out_len) {
    *out_len = 0;
    AudStr out;
    aud_sb_init(&out);
    const char *argv[] = {"git", "-C", repo, "ls-tree", "-r", "-l", "-z", treeish, NULL};
    int rc = 0;
    if (!aud_exec_readonly(argv, &out, &rc) || rc != 0 || !out.data || out.len == 0) {
        aud_sb_free(&out);
        return NULL;
    }
    HistTreeEntry *entries = NULL;
    size_t n = 0, cap = 0;
    size_t pos = 0;
    while (pos < out.len) {
        const char *rec = out.data + pos;
        const char *nul = (const char *)memchr(rec, '\0', out.len - pos);
        size_t rlen = nul ? (size_t)(nul - rec) : (out.len - pos);
        pos = nul ? (pos + rlen + 1) : out.len;
        if (rlen == 0) continue;
        const char *tab = (const char *)memchr(rec, '\t', rlen);
        if (!tab) continue;
        size_t mlen = (size_t)(tab - rec);
        size_t plen = rlen - mlen - 1;
        if (plen == 0 || mlen >= 128) continue;
        char meta[128];
        memcpy(meta, rec, mlen);
        meta[mlen] = '\0';
        char mode[16], type[16], sha[48], szs[32];
        if (sscanf(meta, "%15s %15s %47s %31s", mode, type, sha, szs) != 4) continue;
        if (strcmp(type, "blob") != 0 || strlen(sha) != 40) continue;
        uint64_t sz = (szs[0] == '-') ? 0u : strtoull(szs, NULL, 10);
        if (n == cap) {
            cap = cap ? cap * 2u : 128u;
            entries = aud_xrealloc(entries, cap * sizeof(HistTreeEntry));
        }
        memcpy(entries[n].sha, sha, 41);
        entries[n].size = sz;
        entries[n].path = aud_xstrndup(tab + 1, plen);
        n++;
    }
    aud_sb_free(&out);
    *out_len = n;
    return entries;
}

static void git_batch_blobs(const char *repo, const AudStrVec *shas, AudMap *out_blobs) {
    if (!shas || shas->len == 0) return;
    AudMap seen;
    aud_map_init(&seen);
    AudStr inp;
    aud_sb_init(&inp);
    for (size_t i = 0; i < shas->len; i++) {
        const char *s = shas->items[i];
        if (!s || strlen(s) != 40 || aud_map_has(&seen, s) || aud_map_has(out_blobs, s)) continue;
        aud_map_set(&seen, s, (void *)1);
        aud_sb_putsn(&inp, s, 40);
        aud_sb_putc(&inp, '\n');
    }
    aud_map_free(&seen, NULL);
    if (inp.len == 0) { aud_sb_free(&inp); return; }

    AudStr out;
    aud_sb_init(&out);
    const char *argv[] = {"git", "-C", repo, "cat-file", "--batch", NULL};
    int rc = 0;
    if (aud_exec_readonly_stdin(argv, inp.data, inp.len, &out, &rc) && rc == 0 && out.data && out.len > 0) {
        size_t pos = 0;
        while (pos < out.len) {
            const char *nl = (const char *)memchr(out.data + pos, '\n', out.len - pos);
            if (!nl) break;
            size_t hlen = (size_t)(nl - (out.data + pos));
            char hdr[160];
            if (hlen >= sizeof(hdr)) break;
            memcpy(hdr, out.data + pos, hlen);
            hdr[hlen] = '\0';
            pos = (size_t)(nl - out.data) + 1;
            char sha[48], type[24], szs[32];
            int tok = sscanf(hdr, "%47s %23s %31s", sha, type, szs);
            if (tok >= 2 && strcmp(type, "missing") == 0) continue;
            if (tok != 3 || strcmp(type, "blob") != 0 || strlen(sha) != 40) break;
            size_t sz = (size_t)strtoull(szs, NULL, 10);
            if (sz > out.len - pos) break;
            HistBlob *hb = aud_xmalloc(sizeof(HistBlob));
            hb->data = aud_xmalloc(sz ? sz : 1u);
            if (sz > 0) memcpy(hb->data, out.data + pos, sz);
            hb->len = sz;
            aud_map_set(out_blobs, sha, hb);
            pos += sz;
            if (pos < out.len && out.data[pos] == '\n') pos++;
        }
    }
    aud_sb_free(&out);
    aud_sb_free(&inp);
}

static double vitanyi_ncd_bits(double la, double lb, double lba, double lab) {
    double hi = (la > lb) ? la : lb;
    double lo = (la < lb) ? la : lb;
    double j1 = la + lba;
    double j2 = lb + lab;
    double joint = (j1 < j2) ? j1 : j2;
    return clamp_d((joint - lo) / ((hi > 1.0) ? hi : 1.0), 0.0, 1.2);
}

static void eval_pair_ncd(MdlCodecWs *ws, AlphaWs *aws,
                          const uint8_t *old_b, size_t old_len,
                          const uint8_t *new_b, size_t new_len,
                          uint32_t lang_id,
                          uint8_t *cbuf_a, uint8_t *cbuf_b, size_t canon_cap,
                          double *out_raw_ncd, double *out_alpha_ncd,
                          double *out_alpha_lba_bytes) {
    double r_la = lz_eval_bits(ws, NULL, NULL, 0, old_b, old_len);
    double r_lb = lz_eval_bits(ws, NULL, NULL, 0, new_b, new_len);
    const uint8_t *dp_old[1] = { old_b }; size_t dl_old[1] = { old_len };
    const uint8_t *dp_new[1] = { new_b }; size_t dl_new[1] = { new_len };
    double r_lba = lz_eval_bits(ws, dp_old, dl_old, 1, new_b, new_len);
    double r_lab = lz_eval_bits(ws, dp_new, dl_new, 1, old_b, old_len);
    *out_raw_ncd = vitanyi_ncd_bits(r_la, r_lb, r_lba, r_lab);

    if (lang_id == AUD_LANG_RAW) {
        *out_alpha_ncd = *out_raw_ncd;
        *out_alpha_lba_bytes = r_lba / 8.0;
        return;
    }
    size_t ca = alpha_canonicalize(aws, old_b, old_len, lang_id, cbuf_a, canon_cap);
    size_t cb = alpha_canonicalize(aws, new_b, new_len, lang_id, cbuf_b, canon_cap);
    if (ca == cb && (ca == 0 || memcmp(cbuf_a, cbuf_b, ca) == 0)) {
        *out_alpha_ncd = 0.0;
        *out_alpha_lba_bytes = 0.0;
        return;
    }
    double a_la = lz_eval_bits(ws, NULL, NULL, 0, cbuf_a, ca);
    double a_lb = lz_eval_bits(ws, NULL, NULL, 0, cbuf_b, cb);
    const uint8_t *ap_old[1] = { cbuf_a }; size_t al_old[1] = { ca };
    const uint8_t *ap_new[1] = { cbuf_b }; size_t al_new[1] = { cb };
    double a_lba = lz_eval_bits(ws, ap_old, al_old, 1, cbuf_b, cb);
    double a_lab = lz_eval_bits(ws, ap_new, al_new, 1, cbuf_a, ca);
    double raw_lba_b = r_lba / 8.0;
    double alpha_lba_b = a_lba / 8.0;
    double a_ncd = vitanyi_ncd_bits(a_la, a_lb, a_lba, a_lab);
    /* Guard against sequential alpha-ID shifting when identifiers are inserted near top of file. */
    *out_alpha_ncd = (a_ncd < *out_raw_ncd) ? a_ncd : *out_raw_ncd;
    *out_alpha_lba_bytes = (alpha_lba_b < raw_lba_b) ? alpha_lba_b : raw_lba_b;
}

static size_t hist_lang_slot(uint32_t lang_id) {
    if (lang_id == AUD_LANG_C) return 1u;
    if (lang_id == AUD_LANG_LEAN) return 2u;
    if (lang_id == AUD_LANG_PY) return 3u;
    if (lang_id == AUD_LANG_JS) return 4u;
    return 0u;
}

AudJson *aud_mdl_history_run(const AudMdlHistoryOpts *opts) {
    const char *raw_repo = (opts && opts->repo_path && *opts->repo_path) ? opts->repo_path : ".";
    char *repo = aud_realpath(raw_repo);
    if (!repo) repo = aud_xstrdup(raw_repo);
    size_t max_commits = (opts && opts->max_commits > 0u) ? opts->max_commits : 40u;
    size_t top_orphans = (opts && opts->top_orphans > 0u) ? opts->top_orphans : 10u;
    size_t max_transitions = max_commits * 2u;
    if (max_transitions < 60u) max_transitions = 60u;
    if (max_transitions > 120u) max_transitions = 120u;
    size_t orphan_commit_limit = (max_commits > 200u) ? max_commits : 200u;

    /* ==== Pillar 1: Storage Amplification & Dead-Blob Baggage ==== */
    size_t nhead = 0;
    HistTreeEntry *head_entries = git_parse_ls_tree(repo, "HEAD", &nhead);
    uint64_t head_bytes = 0u;
    AudMap head_paths, head_shas;
    aud_map_init(&head_paths);
    aud_map_init(&head_shas);
    if (head_entries) {
        for (size_t i = 0; i < nhead; i++) {
            head_bytes += head_entries[i].size;
            aud_map_set(&head_paths, head_entries[i].path, (void *)1);
            aud_map_set(&head_shas, head_entries[i].sha, (void *)1);
        }
    }

    uint64_t git_obj_bytes = 0u;
    AudStr co_out;
    aud_sb_init(&co_out);
    const char *co_argv[] = {"git", "-C", repo, "count-objects", "-v", NULL};
    int rc = 0;
    if (aud_exec_readonly(co_argv, &co_out, &rc) && rc == 0 && co_out.data) {
        AudStrVec lines;
        aud_sv_init(&lines);
        aud_split_lines(co_out.data, &lines);
        for (size_t i = 0u; i < lines.len; i++) {
            const char *ln = lines.items[i];
            if (aud_starts_with(ln, "size: ") || aud_starts_with(ln, "size-pack: ")) {
                const char *sp = strchr(ln, ' ');
                if (sp) git_obj_bytes += strtoull(sp + 1, NULL, 10) * UINT64_C(1024);
            }
        }
        aud_sv_free(&lines);
    }
    aud_sb_free(&co_out);

    uint64_t unique_blobs = 0u, unique_blob_bytes = 0u;
    uint64_t dead_blobs = 0u, dead_blob_bytes = 0u;
    AudStr rev_objs;
    aud_sb_init(&rev_objs);
    const char *ro_argv[] = {"git", "-C", repo, "rev-list", "--objects", "--all", NULL};
    if (aud_exec_readonly(ro_argv, &rev_objs, &rc) && rc == 0 && rev_objs.data && rev_objs.len > 0) {
        AudStr sha_in;
        aud_sb_init(&sha_in);
        size_t pos = 0;
        while (pos < rev_objs.len) {
            const char *nl = (const char *)memchr(rev_objs.data + pos, '\n', rev_objs.len - pos);
            size_t llen = nl ? (size_t)(nl - (rev_objs.data + pos)) : (rev_objs.len - pos);
            if (llen >= 40) {
                aud_sb_putsn(&sha_in, rev_objs.data + pos, 40);
                aud_sb_putc(&sha_in, '\n');
            }
            pos = nl ? (size_t)(nl - rev_objs.data) + 1 : rev_objs.len;
        }
        if (sha_in.len > 0) {
            AudStr bc_out;
            aud_sb_init(&bc_out);
            const char *bc_argv[] = {"git", "-C", repo, "cat-file",
                                     "--batch-check=%(objecttype) %(objectname) %(objectsize)", NULL};
            if (aud_exec_readonly_stdin(bc_argv, sha_in.data, sha_in.len, &bc_out, &rc) &&
                rc == 0 && bc_out.data) {
                AudMap seen_blob;
                aud_map_init(&seen_blob);
                AudStrVec blines;
                aud_sv_init(&blines);
                aud_split_lines(bc_out.data, &blines);
                for (size_t i = 0; i < blines.len; i++) {
                    char type[24], sha[48], szs[32];
                    if (sscanf(blines.items[i], "%23s %47s %31s", type, sha, szs) != 3) continue;
                    if (strcmp(type, "blob") != 0 || strlen(sha) != 40) continue;
                    if (aud_map_has(&seen_blob, sha)) continue;
                    aud_map_set(&seen_blob, sha, (void *)1);
                    uint64_t sz = strtoull(szs, NULL, 10);
                    unique_blobs++;
                    unique_blob_bytes += sz;
                    if (!aud_map_has(&head_shas, sha)) {
                        dead_blobs++;
                        dead_blob_bytes += sz;
                    }
                }
                aud_sv_free(&blines);
                aud_map_free(&seen_blob, NULL);
            }
            aud_sb_free(&bc_out);
        }
        aud_sb_free(&sha_in);
    }
    aud_sb_free(&rev_objs);

    double amp = (head_bytes > 0u) ? ((double)git_obj_bytes / (double)head_bytes) : 0.0;
    double dead_frac = (unique_blob_bytes > 0u) ? ((double)dead_blob_bytes / (double)unique_blob_bytes) : 0.0;

    /* ==== Pillar 2 & 3: Commit Entropy, Regime Switches & Joint Alpha-MDL ==== */
    char max_str[32];
    snprintf(max_str, sizeof(max_str), "%zu", max_commits);
    AudStr log_out;
    aud_sb_init(&log_out);
    const char *log_argv[] = {"git", "-C", repo, "log", "-n", max_str,
                              "--reverse", "--format=%H\t%s", "HEAD", NULL};
    AudStrVec commit_shas, commit_subjs;
    aud_sv_init(&commit_shas);
    aud_sv_init(&commit_subjs);
    if (aud_exec_readonly(log_argv, &log_out, &rc) && rc == 0 && log_out.data) {
        AudStrVec lines;
        aud_sv_init(&lines);
        aud_split_lines(log_out.data, &lines);
        for (size_t i = 0; i < lines.len; i++) {
            char *ln = lines.items[i];
            if (!ln[0]) continue;
            char *tab = strchr(ln, '\t');
            if (tab) {
                *tab = '\0';
                aud_sv_push(&commit_shas, ln);
                aud_sv_push(&commit_subjs, tab + 1);
            } else {
                aud_sv_push(&commit_shas, ln);
                aud_sv_push(&commit_subjs, "");
            }
        }
        aud_sv_free(&lines);
    }
    aud_sb_free(&log_out);

    size_t ecap = 64u, rcap = 64u;
    HistEdge *edges = aud_xcalloc(ecap, sizeof(HistEdge));
    size_t nedges = 0;
    HistRevList *revs = aud_xcalloc(rcap, sizeof(HistRevList));
    size_t nrevs = 0;
    AudMap rev_idx;
    aud_map_init(&rev_idx);
    AudStrVec need_shas;
    aud_sv_init(&need_shas);

    for (size_t ci = 1; ci < commit_shas.len; ci++) {
        const char *parent = commit_shas.items[ci - 1];
        const char *sha = commit_shas.items[ci];
        const char *subj = commit_subjs.items[ci];
        AudStr dt_out;
        aud_sb_init(&dt_out);
        const char *dt_argv[] = {"git", "-C", repo, "diff-tree", "-r", "-M", "--no-abbrev",
                                 "--no-commit-id", parent, sha, NULL};
        if (aud_exec_readonly(dt_argv, &dt_out, &rc) && rc == 0 && dt_out.data) {
            AudStrVec dlines;
            aud_sv_init(&dlines);
            aud_split_lines(dt_out.data, &dlines);
            for (size_t di = 0; di < dlines.len; di++) {
                const char *ln = dlines.items[di];
                if (ln[0] != ':') continue;
                const char *tab = strchr(ln, '\t');
                if (!tab || !tab[1]) continue;
                const char *last_tab = strrchr(tab, '\t');
                const char *rel_path = (last_tab && last_tab[1]) ? (last_tab + 1) : (tab + 1);
                char m1[16], m2[16], osha[48], nsha[48], status[16];
                if (sscanf(ln + 1, "%15s %15s %47s %47s %15s", m1, m2, osha, nsha, status) != 5) continue;
                if (status[0] != 'M' && status[0] != 'R') continue;
                if (strlen(osha) != 40 || strlen(nsha) != 40) continue;
                const char *lname = "raw";
                bool tracked = false;
                uint32_t lid = hist_detect_lang(rel_path, &lname, &tracked);
                if (!tracked) continue;

                uintptr_t ri1 = (uintptr_t)aud_map_get(&rev_idx, rel_path);
                size_t ri = 0;
                if (ri1 == 0) {
                    if (nrevs == rcap) {
                        rcap = rcap ? rcap * 2u : 64u;
                        revs = aud_xrealloc(revs, rcap * sizeof(HistRevList));
                    }
                    ri = nrevs++;
                    revs[ri].path = aud_xstrdup(rel_path);
                    revs[ri].lang_name = lname;
                    revs[ri].lang_id = lid;
                    aud_sv_init(&revs[ri].shas);
                    aud_sv_push(&revs[ri].shas, osha);
                    aud_map_set(&rev_idx, rel_path, (void *)(uintptr_t)(ri + 1));
                } else {
                    ri = (size_t)(ri1 - 1);
                }
                bool dup_s = false;
                for (size_t si = 0; si < revs[ri].shas.len; si++) {
                    if (strcmp(revs[ri].shas.items[si], nsha) == 0) { dup_s = true; break; }
                }
                if (!dup_s) aud_sv_push(&revs[ri].shas, nsha);

                if (nedges < max_transitions) {
                    if (nedges == ecap) {
                        ecap = ecap ? ecap * 2u : 64u;
                        edges = aud_xrealloc(edges, ecap * sizeof(HistEdge));
                    }
                    HistEdge *e = &edges[nedges++];
                    memset(e, 0, sizeof(*e));
                    memcpy(e->commit_sha, sha, 8);
                    e->commit_sha[8] = '\0';
                    strncpy(e->subject, subj, 72);
                    e->subject[72] = '\0';
                    e->path = aud_xstrdup(rel_path);
                    e->lang_name = lname;
                    e->lang_id = lid;
                    memcpy(e->old_sha, osha, 41);
                    memcpy(e->new_sha, nsha, 41);
                    e->commit_idx = ci;
                    aud_sv_push(&need_shas, osha);
                    aud_sv_push(&need_shas, nsha);
                }
            }
            aud_sv_free(&dlines);
        }
        aud_sb_free(&dt_out);
    }

    /* Top 5 highest-churn files for cross-revision joint alpha-MDL */
    HistRevList **ranked_revs = aud_xcalloc(nrevs ? nrevs : 1u, sizeof(HistRevList *));
    for (size_t i = 0; i < nrevs; i++) ranked_revs[i] = &revs[i];
    if (nrevs > 1) qsort(ranked_revs, nrevs, sizeof(HistRevList *), cmp_rev_list_ptr_desc);
    size_t top_churn = (nrevs < 5u) ? nrevs : 5u;
    for (size_t i = 0; i < top_churn; i++) {
        size_t sl = (ranked_revs[i]->shas.len < AUD_MDL_GROUP_MAX) ? ranked_revs[i]->shas.len : AUD_MDL_GROUP_MAX;
        for (size_t j = 0; j < sl; j++) aud_sv_push(&need_shas, ranked_revs[i]->shas.items[j]);
    }

    /* Fetch HEAD corpus blobs + all edge/churn blobs in ONE batch */
    size_t lang_est[5] = {0};
    AudStrVec head_lang_shas[5];
    for (size_t l = 0; l < 5; l++) aud_sv_init(&head_lang_shas[l]);
    if (head_entries) {
        for (size_t i = 0; i < nhead; i++) {
            bool tracked = false;
            uint32_t lid = hist_detect_lang(head_entries[i].path, NULL, &tracked);
            if (!tracked || head_entries[i].size < HIST_MIN_BLOB_BYTES || head_entries[i].size > HIST_MAX_BLOB_BYTES)
                continue;
            size_t slot = hist_lang_slot(lid);
            if (lang_est[slot] < HIST_CORPUS_CAP_BYTES) {
                aud_sv_push(&head_lang_shas[slot], head_entries[i].sha);
                aud_sv_push(&need_shas, head_entries[i].sha);
                lang_est[slot] += (size_t)head_entries[i].size;
            }
        }
    }

    AudMap blobs;
    aud_map_init(&blobs);
    git_batch_blobs(repo, &need_shas, &blobs);
    aud_sv_free(&need_shas);

    MdlCodecWs *ws = aud_xcalloc(1u, sizeof(MdlCodecWs));
    AlphaWs *aws = aud_xcalloc(1u, sizeof(AlphaWs));
    size_t canon_cap = (size_t)HIST_MAX_BLOB_BYTES * 2u + 4096u;
    uint8_t *cbuf_a = aud_xmalloc(canon_cap);
    uint8_t *cbuf_b = aud_xmalloc(canon_cap);

    bool *commit_saw_code = aud_xcalloc(commit_shas.len ? commit_shas.len : 1u, sizeof(bool));
    bool *commit_saw_struct = aud_xcalloc(commit_shas.len ? commit_shas.len : 1u, sizeof(bool));

    HistTransition *trans = aud_xcalloc(nedges ? nedges : 1u, sizeof(HistTransition));
    size_t ntrans = 0;
    size_t cosmetic_noise_cnt = 0;
    double sum_raw_ncd = 0.0, sum_alpha_ncd = 0.0;

    for (size_t i = 0; i < nedges; i++) {
        const HistEdge *e = &edges[i];
        const HistBlob *bo = (const HistBlob *)aud_map_get(&blobs, e->old_sha);
        const HistBlob *bn = (const HistBlob *)aud_map_get(&blobs, e->new_sha);
        if (!bo || !bn) continue;
        if (bo->len < HIST_MIN_BLOB_BYTES || bo->len > HIST_MAX_BLOB_BYTES ||
            bn->len < HIST_MIN_BLOB_BYTES || bn->len > HIST_MAX_BLOB_BYTES) continue;

        double raw_n = 0.0, alpha_n = 0.0, alpha_lba_b = 0.0;
        eval_pair_ncd(ws, aws, bo->data, bo->len, bn->data, bn->len, e->lang_id,
                      cbuf_a, cbuf_b, canon_cap, &raw_n, &alpha_n, &alpha_lba_b);
        bool is_noise = (raw_n >= 0.012) && (alpha_n <= 0.025 || alpha_n <= 0.45 * raw_n);
        if (commit_saw_code) {
            commit_saw_code[e->commit_idx] = true;
            if (!is_noise) commit_saw_struct[e->commit_idx] = true;
        }
        if (is_noise) cosmetic_noise_cnt++;
        sum_raw_ncd += raw_n;
        sum_alpha_ncd += alpha_n;

        HistTransition *t = &trans[ntrans++];
        memcpy(t->commit, e->commit_sha, 9);
        memcpy(t->subject, e->subject, 73);
        t->path = aud_xstrdup(e->path);
        t->lang_name = e->lang_name;
        t->raw_ncd = raw_n;
        t->alpha_ncd = alpha_n;
        t->alpha_lba_bytes = alpha_lba_b;
        t->is_noise = is_noise;
    }

    uint64_t structural_commits = 0u, cosmetic_commits = 0u;
    for (size_t ci = 0; ci < commit_shas.len; ci++) {
        if (commit_saw_struct && commit_saw_struct[ci]) structural_commits++;
        else if (commit_saw_code && commit_saw_code[ci]) cosmetic_commits++;
    }
    free(commit_saw_code);
    free(commit_saw_struct);

    if (ntrans > 1) qsort(trans, ntrans, sizeof(HistTransition), cmp_hist_trans_desc);
    AudJson *rs_arr = aud_jarr();
    size_t rlim = (ntrans < 5u) ? ntrans : 5u;
    for (size_t i = 0; i < rlim; i++) {
        AudJson *o = aud_jobj();
        aud_jobj_set(o, "commit", aud_jstr(trans[i].commit));
        aud_jobj_set(o, "subject", aud_jstr(trans[i].subject));
        aud_jobj_set(o, "path", aud_jstr(trans[i].path));
        aud_jobj_set(o, "lang", aud_jstr(trans[i].lang_name));
        aud_jobj_set(o, "raw_ncd", aud_jdbl(trans[i].raw_ncd));
        aud_jobj_set(o, "alpha_ncd", aud_jdbl(trans[i].alpha_ncd));
        aud_jobj_set(o, "alpha_lba_bytes", aud_jdbl(trans[i].alpha_lba_bytes));
        aud_jobj_set(o, "class", aud_jstr(trans[i].is_noise ? "ALPHA_COSMETIC_NOISE" : "STRUCTURAL_INNOVATION"));
        aud_jarr_push(rs_arr, o);
    }

    AudJson *mg_arr = aud_jarr();
    for (size_t i = 0; i < top_churn; i++) {
        const HistRevList *rl = ranked_revs[i];
        if (rl->shas.len < 2) continue;
        uint8_t *gbufs[AUD_MDL_GROUP_MAX] = {0};
        const uint8_t *gptrs[AUD_MDL_GROUP_MAX] = {0};
        size_t glens[AUD_MDL_GROUP_MAX] = {0};
        size_t loaded = 0;
        size_t sl = (rl->shas.len < AUD_MDL_GROUP_MAX) ? rl->shas.len : AUD_MDL_GROUP_MAX;
        for (size_t j = 0; j < sl; j++) {
            const HistBlob *hb = (const HistBlob *)aud_map_get(&blobs, rl->shas.items[j]);
            if (!hb || hb->len < HIST_MIN_BLOB_BYTES || hb->len > HIST_MAX_BLOB_BYTES) continue;
            size_t cl = alpha_canonicalize(aws, hb->data, hb->len, rl->lang_id, cbuf_a, canon_cap);
            if (cl == 0) continue;
            uint8_t *cp = aud_xmalloc(cl);
            memcpy(cp, cbuf_a, cl);
            gbufs[loaded] = cp;
            gptrs[loaded] = cp;
            glens[loaded] = cl;
            loaded++;
        }
        if (loaded >= 2) {
            MdlJointStats jm;
            eval_joint_mdl(ws, gptrs, glens, loaded, NULL, 0, &jm);
            double indep_b = jm.sum_indep_bits / 8.0;
            double seq_b = jm.seq_joint_bits / 8.0;
            double sav_b = jm.joint_savings_bits / 8.0;
            double red_pct = (indep_b > 0.0) ? ((sav_b / indep_b) * 100.0) : 0.0;
            AudJson *g = aud_jobj();
            aud_jobj_set(g, "path", aud_jstr(rl->path));
            aud_jobj_set(g, "lang", aud_jstr(rl->lang_name));
            aud_jobj_set(g, "revisions", aud_jint((int64_t)loaded));
            aud_jobj_set(g, "sum_indep_bytes", aud_jdbl(indep_b));
            aud_jobj_set(g, "seq_joint_bytes", aud_jdbl(seq_b));
            aud_jobj_set(g, "joint_savings_bytes", aud_jdbl(sav_b));
            aud_jobj_set(g, "redundancy_pct", aud_jdbl(red_pct));
            aud_jarr_push(mg_arr, g);
        }
        for (size_t j = 0; j < loaded; j++) free(gbufs[j]);
    }

    /* ==== Pillar 4: Buried High-Density Orphaned Invariants ==== */
    AudStr lang_raw_corp[5];
    uint8_t *lang_raw_buf[5] = {0};
    size_t lang_raw_len[5] = {0};
    uint8_t *lang_alpha_corp[5] = {0};
    size_t lang_alpha_len[5] = {0};
    for (size_t l = 0; l < 5; l++) {
        aud_sb_init(&lang_raw_corp[l]);
        for (size_t i = 0; i < head_lang_shas[l].len; i++) {
            const HistBlob *hb = (const HistBlob *)aud_map_get(&blobs, head_lang_shas[l].items[i]);
            if (!hb || lang_raw_corp[l].len >= HIST_CORPUS_CAP_BYTES) continue;
            size_t room = HIST_CORPUS_CAP_BYTES - lang_raw_corp[l].len;
            size_t take = (hb->len < room) ? hb->len : room;
            aud_sb_putsn(&lang_raw_corp[l], (const char *)hb->data, take);
            aud_sb_putc(&lang_raw_corp[l], '\n');
        }
        aud_sv_free(&head_lang_shas[l]);
        if (lang_raw_corp[l].len >= HIST_MIN_BLOB_BYTES) {
            lang_raw_buf[l] = aud_xmalloc(lang_raw_corp[l].len);
            memcpy(lang_raw_buf[l], lang_raw_corp[l].data, lang_raw_corp[l].len);
            lang_raw_len[l] = lang_raw_corp[l].len;
            uint32_t lid = (l == 1u) ? AUD_LANG_C : (l == 2u) ? AUD_LANG_LEAN :
                           (l == 3u) ? AUD_LANG_PY : (l == 4u) ? AUD_LANG_JS : AUD_LANG_RAW;
            size_t al = alpha_canonicalize(aws, lang_raw_buf[l],
                                           lang_raw_len[l], lid, cbuf_a, canon_cap);
            if (al >= HIST_MIN_BLOB_BYTES) {
                lang_alpha_corp[l] = aud_xmalloc(al);
                memcpy(lang_alpha_corp[l], cbuf_a, al);
                lang_alpha_len[l] = al;
            }
        }
        aud_sb_free(&lang_raw_corp[l]);
    }

    char olimit_str[32];
    snprintf(olimit_str, sizeof(olimit_str), "%zu", orphan_commit_limit);
    AudStr del_out;
    aud_sb_init(&del_out);
    const char *del_argv[] = {"git", "-C", repo, "log", "-n", olimit_str,
                              "-M", "--no-abbrev", "--diff-filter=D", "--raw",
                              "--format=COMMIT %H", "HEAD", NULL};
    size_t ocap = 64u;
    HistOrphan *orphs = aud_xcalloc(ocap, sizeof(HistOrphan));
    size_t norphs = 0;
    AudMap orph_by_sha;
    aud_map_init(&orph_by_sha);
    AudStrVec orph_shas;
    aud_sv_init(&orph_shas);

    if (aud_exec_readonly(del_argv, &del_out, &rc) && rc == 0 && del_out.data) {
        AudStrVec lines;
        aud_sv_init(&lines);
        aud_split_lines(del_out.data, &lines);
        char cur_commit[9] = {0};
        for (size_t i = 0; i < lines.len; i++) {
            const char *ln = lines.items[i];
            if (aud_starts_with(ln, "COMMIT ") && strlen(ln) >= 15) {
                memcpy(cur_commit, ln + 7, 8);
                cur_commit[8] = '\0';
                continue;
            }
            if (ln[0] != ':') continue;
            const char *tab = strchr(ln, '\t');
            if (!tab || !tab[1]) continue;
            const char *rel_path = tab + 1;
            char m1[16], m2[16], osha[48], nsha[48], status[16];
            if (sscanf(ln + 1, "%15s %15s %47s %47s %15s", m1, m2, osha, nsha, status) != 5) continue;
            if (status[0] != 'D' || strlen(osha) != 40) continue;
            if (aud_map_has(&head_paths, rel_path) || aud_map_has(&head_shas, osha)) continue;
            const char *lname = "raw";
            bool tracked = false;
            uint32_t lid = hist_detect_lang(rel_path, &lname, &tracked);
            if (!tracked) continue;
            double aw = path_archive_weight(rel_path);
            uintptr_t prev1 = (uintptr_t)aud_map_get(&orph_by_sha, osha);
            if (prev1 == 0) {
                if (norphs == ocap) {
                    ocap = ocap ? ocap * 2u : 64u;
                    orphs = aud_xrealloc(orphs, ocap * sizeof(HistOrphan));
                }
                HistOrphan *o = &orphs[norphs];
                memset(o, 0, sizeof(*o));
                memcpy(o->sha, osha, 41);
                memcpy(o->last_commit, cur_commit, 9);
                o->path = aud_xstrdup(rel_path);
                o->lang_name = lname;
                o->lang_id = lid;
                o->arch_w = aw;
                aud_map_set(&orph_by_sha, osha, (void *)(uintptr_t)(norphs + 1));
                aud_sv_push(&orph_shas, osha);
                norphs++;
            } else {
                HistOrphan *po = &orphs[prev1 - 1];
                bool prev_arch = (po->arch_w <= 0.5);
                bool cur_arch = (aw <= 0.5);
                if ((prev_arch && !cur_arch) ||
                    (prev_arch == cur_arch && strlen(rel_path) < strlen(po->path))) {
                    free(po->path);
                    po->path = aud_xstrdup(rel_path);
                    po->arch_w = aw;
                }
            }
        }
        aud_sv_free(&lines);
    }
    aud_sb_free(&del_out);
    aud_map_free(&orph_by_sha, NULL);

    git_batch_blobs(repo, &orph_shas, &blobs);
    aud_sv_free(&orph_shas);

    /* Pre-rank candidates by heuristic invariant density */
    size_t valid_orphs = 0;
    for (size_t i = 0; i < norphs; i++) {
        const HistBlob *hb = (const HistBlob *)aud_map_get(&blobs, orphs[i].sha);
        if (!hb || hb->len < HIST_MIN_BLOB_BYTES || hb->len > HIST_MAX_BLOB_BYTES) {
            free(orphs[i].path);
            orphs[i].path = NULL;
            continue;
        }
        double invs = count_structural_invariants(hb->data, hb->len, orphs[i].lang_id);
        double kb = (double)hb->len / 1024.0;
        double hdens = (1.0 + invs) / ((kb > 0.5) ? kb : 0.5);
        orphs[i].raw_bytes = (double)hb->len;
        orphs[i].weighted_invs = invs;
        orphs[i].pre_score = hdens * orphs[i].arch_w * log2(1.0 + (double)hb->len / 256.0);
        if (valid_orphs != i) {
            orphs[valid_orphs] = orphs[i];
            orphs[i].path = NULL;
        }
        valid_orphs++;
    }
    if (valid_orphs > 1) qsort(orphs, valid_orphs, sizeof(HistOrphan), cmp_hist_orphan_pre_desc);

    size_t eval_orphs = (valid_orphs < HIST_MAX_ORPHAN_CANDS) ? valid_orphs : HIST_MAX_ORPHAN_CANDS;
    for (size_t i = 0; i < eval_orphs; i++) {
        HistOrphan *o = &orphs[i];
        const HistBlob *hb = (const HistBlob *)aud_map_get(&blobs, o->sha);
        if (!hb) continue;
        double comp_bits = lz_eval_bits(ws, NULL, NULL, 0, hb->data, hb->len);
        double comp_b = comp_bits / 8.0;
        double bpb = (hb->len > 0) ? (comp_bits / (double)hb->len) : 0.0;
        size_t slot = hist_lang_slot(o->lang_id);
        double novelty = 1.0;
        if (lang_alpha_corp[slot] && lang_alpha_len[slot] >= HIST_MIN_BLOB_BYTES &&
            lang_raw_buf[slot] && lang_raw_len[slot] >= HIST_MIN_BLOB_BYTES) {
            const uint8_t *rrp[1] = { lang_raw_buf[slot] };
            size_t rrl[1] = { lang_raw_len[slot] };
            double r_lba = lz_eval_bits(ws, rrp, rrl, 1, hb->data, hb->len);
            double r_nov = clamp_d(r_lba / ((comp_bits > 1.0) ? comp_bits : 1.0), 0.0, 1.2);
            novelty = r_nov;
            size_t al = alpha_canonicalize(aws, hb->data, hb->len, o->lang_id, cbuf_a, canon_cap);
            if (al > 0) {
                const uint8_t *rp_arr[1] = { lang_alpha_corp[slot] };
                size_t rl_arr[1] = { lang_alpha_len[slot] };
                double a_lb = lz_eval_bits(ws, NULL, NULL, 0, cbuf_a, al);
                double a_lba = lz_eval_bits(ws, rp_arr, rl_arr, 1, cbuf_a, al);
                double a_nov = clamp_d(a_lba / ((a_lb > 1.0) ? a_lb : 1.0), 0.0, 1.2);
                if (a_nov < novelty) novelty = a_nov;
            }
        }
        double ckb = comp_b / 1024.0;
        double idens = (1.0 + o->weighted_invs) / ((ckb > 0.5) ? ckb : 0.5);
        o->comp_bytes = comp_b;
        o->bpb = bpb;
        o->novelty = novelty;
        o->inv_dens = idens;
        o->score = idens * novelty * o->arch_w * log2(1.0 + comp_b / 256.0);
    }
    if (eval_orphs > 1) qsort(orphs, eval_orphs, sizeof(HistOrphan), cmp_hist_orphan_score_desc);

    AudJson *bo_arr = aud_jarr();
    AudJson *orph_paths_arr = aud_jarr();
    size_t olimit = (eval_orphs < top_orphans) ? eval_orphs : top_orphans;
    for (size_t i = 0; i < olimit; i++) {
        const HistOrphan *o = &orphs[i];
        aud_jarr_push(orph_paths_arr, aud_jstr(o->path));
        AudJson *jo = aud_jobj();
        aud_jobj_set(jo, "path", aud_jstr(o->path));
        aud_jobj_set(jo, "last_commit", aud_jstr(o->last_commit));
        aud_jobj_set(jo, "lang", aud_jstr(o->lang_name));
        aud_jobj_set(jo, "raw_bytes", aud_jint((int64_t)o->raw_bytes));
        aud_jobj_set(jo, "compressed_bytes", aud_jdbl(o->comp_bytes));
        aud_jobj_set(jo, "bpb", aud_jdbl(o->bpb));
        aud_jobj_set(jo, "weighted_invariants", aud_jdbl(o->weighted_invs));
        aud_jobj_set(jo, "invariant_density", aud_jdbl(o->inv_dens));
        aud_jobj_set(jo, "novelty_vs_head", aud_jdbl(o->novelty));
        aud_jobj_set(jo, "special_density_score", aud_jdbl(o->score));
        aud_jarr_push(bo_arr, jo);
    }

    AudJson *storage_j = aud_jobj();
    aud_jobj_set(storage_j, "head_files", aud_jint((int64_t)nhead));
    aud_jobj_set(storage_j, "head_bytes", aud_jint((int64_t)head_bytes));
    aud_jobj_set(storage_j, "git_disk_bytes", aud_jint((int64_t)git_obj_bytes));
    aud_jobj_set(storage_j, "unique_reachable_blobs", aud_jint((int64_t)unique_blobs));
    aud_jobj_set(storage_j, "unique_reachable_blob_bytes", aud_jint((int64_t)unique_blob_bytes));
    aud_jobj_set(storage_j, "dead_blobs", aud_jint((int64_t)dead_blobs));
    aud_jobj_set(storage_j, "dead_blob_bytes", aud_jint((int64_t)dead_blob_bytes));
    aud_jobj_set(storage_j, "dead_blob_fraction", aud_jdbl(dead_frac));

    AudJson *ce_j = aud_jobj();
    aud_jobj_set(ce_j, "evaluated_transitions", aud_jint((int64_t)ntrans));
    aud_jobj_set(ce_j, "cosmetic_noise_count", aud_jint((int64_t)cosmetic_noise_cnt));
    aud_jobj_set(ce_j, "structural_count", aud_jint((int64_t)(ntrans - cosmetic_noise_cnt)));
    aud_jobj_set(ce_j, "mean_raw_ncd", aud_jdbl(ntrans ? (sum_raw_ncd / (double)ntrans) : 0.0));
    aud_jobj_set(ce_j, "mean_alpha_ncd", aud_jdbl(ntrans ? (sum_alpha_ncd / (double)ntrans) : 0.0));

    AudJson *res = aud_jobj();
    aud_jobj_set(res, "schema", aud_jstr("auditor.mdl_history.v2"));
    aud_jobj_set(res, "repo", aud_jstr(aud_basename(repo)));
    aud_jobj_set(res, "head_tracked_bytes", aud_jint((int64_t)head_bytes));
    aud_jobj_set(res, "git_object_bytes", aud_jint((int64_t)git_obj_bytes));
    aud_jobj_set(res, "storage_amplification", aud_jdbl(amp));
    aud_jobj_set(res, "commits_analyzed", aud_jint((int64_t)commit_shas.len));
    aud_jobj_set(res, "structural_commits", aud_jint((int64_t)structural_commits));
    aud_jobj_set(res, "cosmetic_commits", aud_jint((int64_t)cosmetic_commits));
    aud_jobj_set(res, "orphan_count", aud_jint((int64_t)valid_orphs));
    aud_jobj_set(res, "orphans", orph_paths_arr);
    aud_jobj_set(res, "storage", storage_j);
    aud_jobj_set(res, "commit_entropy", ce_j);
    aud_jobj_set(res, "regime_switches", rs_arr);
    aud_jobj_set(res, "multi_revision_joint_mdl", mg_arr);
    aud_jobj_set(res, "buried_orphans", bo_arr);

    for (size_t l = 0; l < 5; l++) {
        free(lang_raw_buf[l]);
        free(lang_alpha_corp[l]);
    }
    for (size_t i = 0; i < norphs; i++) free(orphs[i].path);
    free(orphs);
    for (size_t i = 0; i < ntrans; i++) free(trans[i].path);
    free(trans);
    for (size_t i = 0; i < nedges; i++) free(edges[i].path);
    free(edges);
    free(ranked_revs);
    for (size_t i = 0; i < nrevs; i++) {
        free(revs[i].path);
        aud_sv_free(&revs[i].shas);
    }
    free(revs);
    aud_map_free(&rev_idx, NULL);
    aud_sv_free(&commit_shas);
    aud_sv_free(&commit_subjs);
    free(cbuf_a);
    free(cbuf_b);
    free(aws);
    free(ws);
    aud_map_free(&blobs, hist_blob_free);
    if (head_entries) {
        for (size_t i = 0; i < nhead; i++) free(head_entries[i].path);
        free(head_entries);
    }
    aud_map_free(&head_paths, NULL);
    aud_map_free(&head_shas, NULL);
    free(repo);
    return res;
}
#endif /* !AUD_WASM_FREESTANDING */
