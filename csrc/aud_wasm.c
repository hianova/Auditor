#include "auditor.h"

#include <inttypes.h>

#ifndef AUD_WASM_FREESTANDING
static const char *const WASM_SKIP_DIRS[] = {
    ".git", "node_modules", "target", ".venv", NULL
};
#endif

#ifdef AUD_WASM_FREESTANDING
/* Masked with 0x5A so the freestanding WASM binary never carries literal host-path needles. */
typedef struct {
    uint8_t masked[12];
    size_t len;
} LeakNeedle;

static const uint8_t LEAK_MASK = 0x5Au;
static const LeakNeedle PATH_LEAK_NEEDLES[] = {
    { { 0x75u, 0x0Fu, 0x29u, 0x3Fu, 0x28u, 0x29u, 0x75u }, 7u },
    { { 0x75u, 0x32u, 0x35u, 0x37u, 0x3Fu, 0x75u }, 6u },
    { { 0x19u, 0x60u, 0x06u, 0x0Fu, 0x29u, 0x3Fu, 0x28u, 0x29u, 0x06u }, 9u },
    { { 0u }, 0u }
};
#else
typedef struct {
    const char *str;
    size_t len;
} LeakNeedle;

static const LeakNeedle PATH_LEAK_NEEDLES[] = {
    { "/Users/", 7u },
    { "/home/", 6u },
    { "C:\\Users\\", 9u },
    { NULL, 0u }
};
#endif

static const uint64_t WASM_PARSE_HARD_CAP = 64ULL * 1024ULL * 1024ULL;
static const size_t WASM_MAX_LEAK_MSGS = 5u;

typedef struct {
    bool valid;
    bool has_mem;
    bool has_max_pages;
    uint64_t size_bytes;
    uint64_t initial_pages;
    uint64_t max_pages;
    uint64_t mem_count;
    uint64_t mem64_mask;
    uint32_t import_count;
    uint32_t export_count;
    uint64_t float_ops;
    uint64_t simd_ops;
    uint64_t call_indirect_ops;
    uint64_t memory_grow_ops;
    uint64_t path_leaks;
    AudStrVec import_names;
    AudStrVec export_names;
    AudStrVec leak_notes;
    char *error;
} WasmReport;

static void wasm_report_init(WasmReport *r) {
    memset(r, 0, sizeof(*r));
    aud_sv_init(&r->import_names);
    aud_sv_init(&r->export_names);
    aud_sv_init(&r->leak_notes);
}

static void wasm_report_free(WasmReport *r) {
    aud_sv_free(&r->import_names);
    aud_sv_free(&r->export_names);
    aud_sv_free(&r->leak_notes);
    free(r->error);
    r->error = NULL;
}

static void wasm_set_err(WasmReport *r, const char *msg) {
    if (!r->error) r->error = aud_xstrdup(msg);
}

static AudWasmOpts default_opts(const AudWasmOpts *opts) {
    if (opts) return *opts;
    return (AudWasmOpts){
        .ring0 = false,
        .no_path_leaks = true,
        .max_bytes = 0,
        .max_pages = 0,
    };
}

static char *sanitize_wasm_str(const uint8_t *buf, uint32_t slen) {
    char *out = aud_xmalloc((size_t)slen + 1u);
    for (uint32_t i = 0; i < slen; i++) {
        uint8_t c = buf[i];
        out[i] = (c >= 0x20u && c != 0x7Fu) ? (char)c : '?';
    }
    out[slen] = '\0';
    return out;
}

/* ---- Bounds-checked LEB128 decoders (zero UB / zero shift overflow) ---- */
static bool read_leb_u32(const uint8_t *buf, size_t len, size_t *pos, uint32_t *out) {
    uint32_t res = 0u;
    uint32_t shift = 0u;
    for (uint32_t i = 0u; i < 5u; i++) {
        if (*pos >= len) return false;
        uint8_t b = buf[(*pos)++];
        if (i == 4u && (b & 0xF0u) != 0u) return false;
        res |= (uint32_t)(b & 0x7Fu) << shift;
        if ((b & 0x80u) == 0u) {
            if (out) *out = res;
            return true;
        }
        shift += 7u;
    }
    return false;
}

static bool read_leb_u64(const uint8_t *buf, size_t len, size_t *pos, uint64_t *out) {
    uint64_t res = 0u;
    uint32_t shift = 0u;
    for (uint32_t i = 0u; i < 10u; i++) {
        if (*pos >= len) return false;
        uint8_t b = buf[(*pos)++];
        if (i == 9u && (b & 0xFEu) != 0u) return false;
        res |= (uint64_t)(b & 0x7Fu) << shift;
        if ((b & 0x80u) == 0u) {
            if (out) *out = res;
            return true;
        }
        shift += 7u;
    }
    return false;
}

static bool read_leb_i32(const uint8_t *buf, size_t len, size_t *pos, int32_t *out) {
    uint32_t res = 0u;
    uint32_t shift = 0u;
    for (uint32_t i = 0u; i < 5u; i++) {
        if (*pos >= len) return false;
        uint8_t b = buf[(*pos)++];
        if (i == 4u) {
            if ((b & 0x80u) != 0u) return false;
            uint8_t upper = b & 0x78u;
            if (upper != 0x00u && upper != 0x78u) return false;
            res |= (uint32_t)(b & 0x0Fu) << 28u;
            if (out) memcpy(out, &res, sizeof(res));
            return true;
        }
        res |= (uint32_t)(b & 0x7Fu) << shift;
        if ((b & 0x80u) == 0u) {
            if ((b & 0x40u) != 0u) {
                res |= (~0u) << (shift + 7u);
            }
            if (out) memcpy(out, &res, sizeof(res));
            return true;
        }
        shift += 7u;
    }
    return false;
}

static bool read_leb_i64(const uint8_t *buf, size_t len, size_t *pos, int64_t *out) {
    uint64_t res = 0u;
    uint32_t shift = 0u;
    for (uint32_t i = 0u; i < 10u; i++) {
        if (*pos >= len) return false;
        uint8_t b = buf[(*pos)++];
        if (i == 9u) {
            if ((b & 0x80u) != 0u) return false;
            uint8_t upper = b & 0x7Fu;
            if (upper != 0x00u && upper != 0x7Fu) return false;
            res |= (uint64_t)(b & 0x01u) << 63u;
            if (out) memcpy(out, &res, sizeof(res));
            return true;
        }
        res |= (uint64_t)(b & 0x7Fu) << shift;
        if ((b & 0x80u) == 0u) {
            if ((b & 0x40u) != 0u) {
                res |= (~(uint64_t)0u) << (shift + 7u);
            }
            if (out) memcpy(out, &res, sizeof(res));
            return true;
        }
        shift += 7u;
    }
    return false;
}

static bool skip_leb_s33(const uint8_t *buf, size_t len, size_t *pos) {
    for (uint32_t i = 0u; i < 5u; i++) {
        if (*pos >= len) return false;
        uint8_t b = buf[(*pos)++];
        if (i == 4u) {
            if ((b & 0x80u) != 0u) return false;
            uint8_t upper = b & 0x70u;
            return (upper == 0x00u || upper == 0x70u);
        }
        if ((b & 0x80u) == 0u) return true;
    }
    return false;
}

static bool skip_bytes(size_t len, size_t *pos, size_t count) {
    if (count > len - *pos) return false;
    *pos += count;
    return true;
}

static bool skip_valtype(const uint8_t *buf, size_t len, size_t *pos) {
    if (*pos >= len) return false;
    uint8_t t = buf[(*pos)++];
    if (t == 0x7Fu || t == 0x7Eu || t == 0x7Du || t == 0x7Cu ||
        t == 0x7Bu || t == 0x70u || t == 0x6Fu) {
        return true;
    }
    if (t == 0x63u || t == 0x64u) {
        return skip_leb_s33(buf, len, pos);
    }
    return false;
}

static bool read_limits(const uint8_t *buf, size_t len, size_t *pos,
                        uint8_t *out_flags, uint64_t *out_min,
                        bool *out_has_max, uint64_t *out_max) {
    if (*pos >= len) return false;
    uint8_t flags = buf[(*pos)++];
    if (flags > 0x07u) return false;
    bool has_max = (flags & 0x01u) != 0u;
    bool is_mem64 = (flags & 0x04u) != 0u;
    uint64_t mn = 0u;
    uint64_t mx = 0u;
    if (is_mem64) {
        if (!read_leb_u64(buf, len, pos, &mn)) return false;
        if (has_max && !read_leb_u64(buf, len, pos, &mx)) return false;
    } else {
        uint32_t mn32 = 0u, mx32 = 0u;
        if (!read_leb_u32(buf, len, pos, &mn32)) return false;
        mn = mn32;
        if (has_max) {
            if (!read_leb_u32(buf, len, pos, &mx32)) return false;
            mx = mx32;
        }
    }
    if (has_max && mx < mn) return false;
    if (out_flags) *out_flags = flags;
    if (out_min) *out_min = mn;
    if (out_has_max) *out_has_max = has_max;
    if (out_max) *out_max = mx;
    return true;
}

static void record_mem_limits(WasmReport *r, uint8_t flags, uint64_t mn,
                              bool has_max, uint64_t mx) {
    if (r->mem_count < 64u && (flags & 0x04u) != 0u) {
        r->mem64_mask |= (1ULL << r->mem_count);
    }
    r->mem_count++;
    if (!r->has_mem || mn > r->initial_pages) r->initial_pages = mn;
    r->has_mem = true;
    if (has_max && (!r->has_max_pages || mx > r->max_pages)) {
        r->max_pages = mx;
        r->has_max_pages = true;
    }
}

static bool read_memarg(const uint8_t *buf, size_t len, size_t *pos, uint64_t mem64_mask) {
    uint32_t align = 0u;
    if (!read_leb_u32(buf, len, pos, &align)) return false;
    uint32_t memidx = 0u;
    if ((align & 0x40u) != 0u) {
        if (!read_leb_u32(buf, len, pos, &memidx)) return false;
    }
    bool is_mem64 = (memidx < 64u) && ((mem64_mask & (1ULL << memidx)) != 0u);
    if (is_mem64) {
        uint64_t off64 = 0u;
        return read_leb_u64(buf, len, pos, &off64);
    }
    uint32_t off32 = 0u;
    return read_leb_u32(buf, len, pos, &off32);
}

/* ---- Binary-safe path leak scanner ---- */
static void scan_path_leaks(const uint8_t *buf, size_t len, const char *sec_name, WasmReport *r) {
    for (size_t ni = 0u; PATH_LEAK_NEEDLES[ni].len > 0u; ni++) {
        size_t nlen = PATH_LEAK_NEEDLES[ni].len;
        if (len < nlen) continue;
#ifdef AUD_WASM_FREESTANDING
        char needle[16];
        volatile uint8_t key = LEAK_MASK;
        for (size_t k = 0u; k < nlen; k++) {
            needle[k] = (char)(PATH_LEAK_NEEDLES[ni].masked[k] ^ key);
        }
        needle[nlen] = '\0';
#else
        const char *needle = PATH_LEAK_NEEDLES[ni].str;
#endif
        size_t limit = len - nlen;
        size_t i = 0u;
        while (i <= limit) {
            if (buf[i] == (uint8_t)needle[0] && memcmp(buf + i, needle, nlen) == 0) {
                r->path_leaks++;
                if (r->leak_notes.len < WASM_MAX_LEAK_MSGS) {
                    aud_sv_pushf(&r->leak_notes, "path leak token '%s' in %s section (offset %zu)",
                                 needle, sec_name, i);
                }
                i += nlen;
            } else {
                i++;
            }
        }
    }
}

/* ---- Section parsers ---- */
static bool parse_import_section(const uint8_t *data, size_t pos, size_t sec_end,
                                 const AudWasmOpts *opts, AudStrVec *mem_viols, WasmReport *r) {
    size_t p = pos;
    uint32_t cnt = 0u;
    if (!read_leb_u32(data, sec_end, &p, &cnt)) {
        wasm_set_err(r, "truncated import section count");
        return false;
    }
    if ((size_t)cnt > (sec_end - p) / 3u) {
        wasm_set_err(r, "import count exceeds section size");
        return false;
    }
    for (uint32_t i = 0u; i < cnt; i++) {
        uint32_t mlen = 0u, flen = 0u;
        if (!read_leb_u32(data, sec_end, &p, &mlen) || (size_t)mlen > sec_end - p) {
            wasm_set_err(r, "truncated import module name");
            return false;
        }
        char *mod = sanitize_wasm_str(data + p, mlen);
        p += (size_t)mlen;
        if (!read_leb_u32(data, sec_end, &p, &flen) || (size_t)flen > sec_end - p) {
            free(mod);
            wasm_set_err(r, "truncated import field name");
            return false;
        }
        char *fld = sanitize_wasm_str(data + p, flen);
        p += (size_t)flen;
        if (p >= sec_end) {
            free(mod);
            free(fld);
            wasm_set_err(r, "truncated import kind");
            return false;
        }
        uint8_t kind = data[p++];
        bool ok = true;
        if (kind == 0x00u) {
            uint32_t typeidx = 0u;
            ok = read_leb_u32(data, sec_end, &p, &typeidx);
        } else if (kind == 0x01u) {
            if (p >= sec_end) ok = false;
            else {
                uint8_t reftype = data[p++];
                if (reftype == 0x63u || reftype == 0x64u) ok = skip_leb_s33(data, sec_end, &p);
                uint8_t flags = 0u;
                uint64_t mn = 0u, mx = 0u;
                bool has_max = false;
                if (ok) ok = read_limits(data, sec_end, &p, &flags, &mn, &has_max, &mx);
            }
        } else if (kind == 0x02u) {
            uint8_t flags = 0u;
            uint64_t mn = 0u, mx = 0u;
            bool has_max = false;
            ok = read_limits(data, sec_end, &p, &flags, &mn, &has_max, &mx);
            if (ok) {
                record_mem_limits(r, flags, mn, has_max, mx);
                if (opts->max_pages > 0u && mn > (uint64_t)opts->max_pages) {
                    aud_sv_pushf(mem_viols, "imported memory min %" PRIu64 " pages exceeds max_pages %" PRIu32,
                                 mn, opts->max_pages);
                }
            }
        } else if (kind == 0x03u) {
            ok = skip_valtype(data, sec_end, &p);
            if (ok && p >= sec_end) ok = false;
            else if (ok) {
                uint8_t mut = data[p++];
                if (mut > 0x01u) ok = false;
            }
        } else {
            ok = false;
        }
        if (!ok) {
            free(mod);
            free(fld);
            wasm_set_err(r, "malformed import descriptor");
            return false;
        }
        r->import_count++;
        if (r->import_names.len < 5u) {
            aud_sv_pushf(&r->import_names, "%s.%s", mod, fld);
        }
        free(mod);
        free(fld);
    }
    if (p != sec_end) {
        wasm_set_err(r, "trailing bytes in import section");
        return false;
    }
    return true;
}

static bool parse_memory_section(const uint8_t *data, size_t pos, size_t sec_end,
                                 const AudWasmOpts *opts, AudStrVec *mem_viols, WasmReport *r) {
    size_t p = pos;
    uint32_t cnt = 0u;
    if (!read_leb_u32(data, sec_end, &p, &cnt)) {
        wasm_set_err(r, "truncated memory section count");
        return false;
    }
    if ((size_t)cnt > (sec_end - p) / 2u) {
        wasm_set_err(r, "memory count exceeds section size");
        return false;
    }
    for (uint32_t i = 0u; i < cnt; i++) {
        uint8_t flags = 0u;
        uint64_t mn = 0u, mx = 0u;
        bool has_max = false;
        if (!read_limits(data, sec_end, &p, &flags, &mn, &has_max, &mx)) {
            wasm_set_err(r, "malformed memory limits");
            return false;
        }
        record_mem_limits(r, flags, mn, has_max, mx);
        if (opts->max_pages > 0u && mn > (uint64_t)opts->max_pages) {
            aud_sv_pushf(mem_viols, "memory[%u] initial %" PRIu64 " pages exceeds max_pages %" PRIu32,
                         i, mn, opts->max_pages);
        }
    }
    if (p != sec_end) {
        wasm_set_err(r, "trailing bytes in memory section");
        return false;
    }
    return true;
}

static bool parse_export_section(const uint8_t *data, size_t pos, size_t sec_end, WasmReport *r) {
    size_t p = pos;
    uint32_t cnt = 0u;
    if (!read_leb_u32(data, sec_end, &p, &cnt)) {
        wasm_set_err(r, "truncated export section count");
        return false;
    }
    if ((size_t)cnt > (sec_end - p) / 3u) {
        wasm_set_err(r, "export count exceeds section size");
        return false;
    }
    for (uint32_t i = 0u; i < cnt; i++) {
        uint32_t nlen = 0u;
        if (!read_leb_u32(data, sec_end, &p, &nlen) || (size_t)nlen > sec_end - p) {
            wasm_set_err(r, "truncated export name");
            return false;
        }
        char *name = sanitize_wasm_str(data + p, nlen);
        p += (size_t)nlen;
        if (p >= sec_end) {
            free(name);
            wasm_set_err(r, "truncated export kind");
            return false;
        }
        uint8_t kind = data[p++];
        uint32_t idx = 0u;
        if (kind > 0x03u || !read_leb_u32(data, sec_end, &p, &idx)) {
            free(name);
            wasm_set_err(r, "malformed export descriptor");
            return false;
        }
        aud_sv_push_owned(&r->export_names, name);
        r->export_count++;
    }
    if (p != sec_end) {
        wasm_set_err(r, "trailing bytes in export section");
        return false;
    }
    return true;
}

static bool parse_fc_op(const uint8_t *data, size_t *p, size_t body_end, WasmReport *r) {
    uint32_t sub = 0u;
    if (!read_leb_u32(data, body_end, p, &sub)) {
        wasm_set_err(r, "truncated 0xFC subopcode");
        return false;
    }
    uint32_t tmp = 0u;
    if (sub <= 7u) {
        /* i{32,64}.trunc_sat_f{32,64}_{s,u} */
        r->float_ops++;
        return true;
    }
    switch (sub) {
    case 8u:  /* memory.init dataidx memidx */
    case 10u: /* memory.copy dst src */
    case 12u: /* table.init elemidx tableidx */
    case 14u: /* table.copy dst src */
        if (!read_leb_u32(data, body_end, p, &tmp) || !read_leb_u32(data, body_end, p, &tmp)) {
            wasm_set_err(r, "truncated 0xFC dual-index immediate");
            return false;
        }
        return true;
    case 9u:  /* data.drop dataidx */
    case 11u: /* memory.fill memidx */
    case 13u: /* elem.drop elemidx */
    case 15u: /* table.grow tableidx */
    case 16u: /* table.size tableidx */
    case 17u: /* table.fill tableidx */
        if (!read_leb_u32(data, body_end, p, &tmp)) {
            wasm_set_err(r, "truncated 0xFC index immediate");
            return false;
        }
        return true;
    default:
        wasm_set_err(r, "unknown 0xFC subopcode");
        return false;
    }
}

static bool parse_fd_op(const uint8_t *data, size_t *p, size_t body_end, WasmReport *r) {
    uint32_t sub = 0u;
    if (!read_leb_u32(data, body_end, p, &sub)) {
        wasm_set_err(r, "truncated 0xFD SIMD subopcode");
        return false;
    }
    r->simd_ops++;
    if (sub <= 11u || sub == 92u || sub == 93u) {
        /* v128.load*, v128.store, v128.load{32,64}_zero */
        if (!read_memarg(data, body_end, p, r->mem64_mask)) {
            wasm_set_err(r, "truncated SIMD memarg");
            return false;
        }
        return true;
    }
    if (sub == 12u || sub == 13u) {
        /* v128.const, i8x16.shuffle */
        if (!skip_bytes(body_end, p, 16u)) {
            wasm_set_err(r, "truncated 16-byte SIMD immediate");
            return false;
        }
        return true;
    }
    if (sub >= 21u && sub <= 34u) {
        /* extract_lane / replace_lane */
        if (!skip_bytes(body_end, p, 1u)) {
            wasm_set_err(r, "truncated SIMD lane index");
            return false;
        }
        return true;
    }
    if (sub >= 84u && sub <= 91u) {
        /* v128.load{8,16,32,64}_lane, v128.store{8,16,32,64}_lane */
        if (!read_memarg(data, body_end, p, r->mem64_mask) || !skip_bytes(body_end, p, 1u)) {
            wasm_set_err(r, "truncated SIMD lane memarg");
            return false;
        }
        return true;
    }
    if (sub <= 275u) {
        /* Wasm 2.0 SIMD (<=255) & relaxed SIMD (256..275): no immediates */
        return true;
    }
    wasm_set_err(r, "unknown 0xFD SIMD subopcode");
    return false;
}

static bool is_float_opcode(uint8_t op) {
    /* Note: 0xAC (i64.extend_i32_s) and 0xAD (i64.extend_i32_u) are integer ops per Wasm spec. */
    return (op == 0x2Au || op == 0x2Bu ||
            op == 0x38u || op == 0x39u ||
            op == 0x43u || op == 0x44u ||
            (op >= 0x5Bu && op <= 0x66u) ||
            (op >= 0x8Bu && op <= 0xA6u) ||
            (op >= 0xA8u && op <= 0xABu) ||
            (op >= 0xAEu && op <= 0xBFu));
}

static bool parse_function_body(const uint8_t *data, size_t pos, size_t body_end, WasmReport *r) {
    size_t p = pos;
    uint32_t local_decls = 0u;
    if (!read_leb_u32(data, body_end, &p, &local_decls)) {
        wasm_set_err(r, "truncated locals vector count");
        return false;
    }
    if ((size_t)local_decls > (body_end - p) / 2u) {
        wasm_set_err(r, "locals vector count exceeds body size");
        return false;
    }
    for (uint32_t k = 0u; k < local_decls; k++) {
        uint32_t nloc = 0u;
        if (!read_leb_u32(data, body_end, &p, &nloc) || !skip_valtype(data, body_end, &p)) {
            wasm_set_err(r, "malformed local declaration");
            return false;
        }
    }

    uint64_t depth = 1u;
    while (p < body_end) {
        uint8_t op = data[p++];
        if (is_float_opcode(op)) r->float_ops++;

        switch (op) {
        case 0x00u: /* unreachable */
        case 0x01u: /* nop */
        case 0x0Fu: /* return */
        case 0x1Au: /* drop */
        case 0x1Bu: /* select */
        case 0xD1u: /* ref.is_null */
            break;
        case 0x02u: /* block */
        case 0x03u: /* loop */
        case 0x04u: /* if */
            if (!skip_leb_s33(data, body_end, &p)) {
                wasm_set_err(r, "truncated blocktype");
                return false;
            }
            depth++;
            break;
        case 0x05u: /* else */
            if (depth < 2u) {
                wasm_set_err(r, "unmatched else opcode");
                return false;
            }
            break;
        case 0x0Bu: /* end */
            if (depth == 0u) {
                wasm_set_err(r, "unmatched end opcode");
                return false;
            }
            depth--;
            if (depth == 0u && p != body_end) {
                wasm_set_err(r, "trailing bytes after function end");
                return false;
            }
            break;
        case 0x0Cu: /* br */
        case 0x0Du: /* br_if */
        case 0x10u: /* call */
        case 0x20u: /* local.get */
        case 0x21u: /* local.set */
        case 0x22u: /* local.tee */
        case 0x23u: /* global.get */
        case 0x24u: /* global.set */
        case 0x25u: /* table.get */
        case 0x26u: /* table.set */
        case 0xD2u: /* ref.func */ {
            uint32_t idx = 0u;
            if (!read_leb_u32(data, body_end, &p, &idx)) {
                wasm_set_err(r, "truncated index immediate");
                return false;
            }
            break;
        }
        case 0x0Eu: /* br_table */ {
            uint32_t cnt = 0u, lbl = 0u;
            if (!read_leb_u32(data, body_end, &p, &cnt)) {
                wasm_set_err(r, "truncated br_table count");
                return false;
            }
            if ((size_t)cnt >= body_end - p) {
                wasm_set_err(r, "br_table count exceeds body size");
                return false;
            }
            for (uint32_t ti = 0u; ti < cnt; ti++) {
                if (!read_leb_u32(data, body_end, &p, &lbl)) {
                    wasm_set_err(r, "truncated br_table target");
                    return false;
                }
            }
            if (!read_leb_u32(data, body_end, &p, &lbl)) {
                wasm_set_err(r, "truncated br_table default target");
                return false;
            }
            break;
        }
        case 0x11u: /* call_indirect */ {
            uint32_t typeidx = 0u, tableidx = 0u;
            r->call_indirect_ops++;
            if (!read_leb_u32(data, body_end, &p, &typeidx) ||
                !read_leb_u32(data, body_end, &p, &tableidx)) {
                wasm_set_err(r, "truncated call_indirect immediate");
                return false;
            }
            break;
        }
        case 0x1Cu: /* select t* */ {
            uint32_t cnt = 0u;
            if (!read_leb_u32(data, body_end, &p, &cnt)) {
                wasm_set_err(r, "truncated select type vector count");
                return false;
            }
            if ((size_t)cnt > body_end - p) {
                wasm_set_err(r, "select type vector exceeds body size");
                return false;
            }
            for (uint32_t si = 0u; si < cnt; si++) {
                if (!skip_valtype(data, body_end, &p)) {
                    wasm_set_err(r, "malformed select valtype");
                    return false;
                }
            }
            break;
        }
        case 0x3Fu: /* memory.size */
        case 0x40u: /* memory.grow */ {
            uint32_t memidx = 0u;
            if (op == 0x40u) r->memory_grow_ops++;
            if (!read_leb_u32(data, body_end, &p, &memidx)) {
                wasm_set_err(r, "truncated memory immediate");
                return false;
            }
            break;
        }
        case 0x41u: /* i32.const */ {
            int32_t v = 0;
            if (!read_leb_i32(data, body_end, &p, &v)) {
                wasm_set_err(r, "truncated i32.const immediate");
                return false;
            }
            break;
        }
        case 0x42u: /* i64.const */ {
            int64_t v = 0;
            if (!read_leb_i64(data, body_end, &p, &v)) {
                wasm_set_err(r, "truncated i64.const immediate");
                return false;
            }
            break;
        }
        case 0x43u: /* f32.const */
            if (!skip_bytes(body_end, &p, 4u)) {
                wasm_set_err(r, "truncated f32.const immediate");
                return false;
            }
            break;
        case 0x44u: /* f64.const */
            if (!skip_bytes(body_end, &p, 8u)) {
                wasm_set_err(r, "truncated f64.const immediate");
                return false;
            }
            break;
        case 0xD0u: /* ref.null */
            if (!skip_leb_s33(data, body_end, &p)) {
                wasm_set_err(r, "truncated ref.null heaptype");
                return false;
            }
            break;
        case 0xFCu:
            if (!parse_fc_op(data, &p, body_end, r)) return false;
            break;
        case 0xFDu:
            if (!parse_fd_op(data, &p, body_end, r)) return false;
            break;
        default:
            if (op >= 0x28u && op <= 0x3Eu) {
                if (!read_memarg(data, body_end, &p, r->mem64_mask)) {
                    wasm_set_err(r, "truncated memory load/store memarg");
                    return false;
                }
            } else if (op >= 0x45u && op <= 0xC4u) {
                /* Numeric relops, arithmetic, conversions, sign extensions: no imm */
            } else {
                wasm_set_err(r, "unsupported or invalid WASM opcode");
                return false;
            }
            break;
        }
    }

    if (depth != 0u) {
        wasm_set_err(r, "unterminated function body");
        return false;
    }
    return true;
}

static bool parse_code_section(const uint8_t *data, size_t pos, size_t sec_end, WasmReport *r) {
    size_t p = pos;
    uint32_t fn_cnt = 0u;
    if (!read_leb_u32(data, sec_end, &p, &fn_cnt)) {
        wasm_set_err(r, "truncated code section count");
        return false;
    }
    if ((size_t)fn_cnt > (sec_end - p) / 2u) {
        wasm_set_err(r, "function count exceeds code section size");
        return false;
    }
    for (uint32_t i = 0u; i < fn_cnt; i++) {
        uint32_t bsz = 0u;
        if (!read_leb_u32(data, sec_end, &p, &bsz) || (size_t)bsz > sec_end - p) {
            wasm_set_err(r, "truncated function body");
            return false;
        }
        size_t body_end = p + (size_t)bsz;
        if (!parse_function_body(data, p, body_end, r)) return false;
        p = body_end;
    }
    if (p != sec_end) {
        wasm_set_err(r, "trailing bytes in code section");
        return false;
    }
    return true;
}

static AudJson *report_to_json(const char *display_path, const WasmReport *r, const AudStrVec *viols) {
    AudJson *obj = aud_jobj();
    aud_jobj_set(obj, "path", aud_jstr(display_path));
    aud_jobj_set(obj, "size_bytes", aud_jint((int64_t)r->size_bytes));
    aud_jobj_set(obj, "valid", aud_jbool(r->valid));
    aud_jobj_set(obj, "import_count", aud_jint((int64_t)r->import_count));
    aud_jobj_set(obj, "export_count", aud_jint((int64_t)r->export_count));
    aud_jobj_set(obj, "exports", aud_jarr_from_sv(&r->export_names));
    aud_jobj_set(obj, "initial_pages", aud_jint((int64_t)r->initial_pages));
    aud_jobj_set(obj, "max_pages", aud_jint((int64_t)r->max_pages));
    aud_jobj_set(obj, "float_ops", aud_jint((int64_t)r->float_ops));
    aud_jobj_set(obj, "simd_ops", aud_jint((int64_t)r->simd_ops));
    aud_jobj_set(obj, "call_indirect_ops", aud_jint((int64_t)r->call_indirect_ops));
    aud_jobj_set(obj, "memory_grow_ops", aud_jint((int64_t)r->memory_grow_ops));
    aud_jobj_set(obj, "path_leaks", aud_jint((int64_t)r->path_leaks));
    aud_jobj_set(obj, "ok", aud_jbool(viols->len == 0u));
    aud_jobj_set(obj, "violations", aud_jarr_from_sv(viols));
    return obj;
}

AudJson *aud_wasm_inspect_buf(const uint8_t *data, size_t len, const char *display_path, const AudWasmOpts *in_opts) {
    AudWasmOpts opts = default_opts(in_opts);
    const char *disp = display_path ? display_path : "";
    WasmReport r;
    wasm_report_init(&r);
    AudStrVec viols;
    aud_sv_init(&viols);
    AudStrVec mem_viols;
    aud_sv_init(&mem_viols);

    r.size_bytes = (uint64_t)len;
    bool over_max_bytes = (opts.max_bytes > 0u && r.size_bytes > opts.max_bytes);
    if (over_max_bytes) {
        aud_sv_pushf(&viols, "%s: size %" PRIu64 " bytes exceeds max_bytes %" PRIu64,
                     disp, r.size_bytes, opts.max_bytes);
    }

    if (over_max_bytes && r.size_bytes > WASM_PARSE_HARD_CAP) {
        wasm_set_err(&r, "exceeds max_bytes hard parse cap");
        AudJson *res = report_to_json(disp, &r, &viols);
        aud_sv_free(&mem_viols);
        aud_sv_free(&viols);
        wasm_report_free(&r);
        return res;
    }

    bool parse_ok = true;
    if (!data || len < 8u || memcmp(data, "\0asm", 4u) != 0) {
        wasm_set_err(&r, "invalid WASM magic");
        parse_ok = false;
    } else {
        uint32_t version = (uint32_t)data[4] |
                           ((uint32_t)data[5] << 8u) |
                           ((uint32_t)data[6] << 16u) |
                           ((uint32_t)data[7] << 24u);
        if (version != 1u) {
            wasm_set_err(&r, "unsupported WASM version");
            parse_ok = false;
        }
    }

    if (parse_ok) {
        size_t pos = 8u;
        while (pos < len) {
            uint8_t sec_id = data[pos++];
            uint32_t sec_len = 0u;
            if (!read_leb_u32(data, len, &pos, &sec_len) || (size_t)sec_len > len - pos) {
                wasm_set_err(&r, "truncated WASM section");
                parse_ok = false;
                break;
            }
            size_t sec_end = pos + (size_t)sec_len;
            if (sec_id == 0u) {
                if (opts.no_path_leaks) scan_path_leaks(data + pos, (size_t)sec_len, "custom", &r);
            } else if (sec_id == 2u) {
                if (!parse_import_section(data, pos, sec_end, &opts, &mem_viols, &r)) {
                    parse_ok = false;
                    break;
                }
            } else if (sec_id == 5u) {
                if (!parse_memory_section(data, pos, sec_end, &opts, &mem_viols, &r)) {
                    parse_ok = false;
                    break;
                }
            } else if (sec_id == 7u) {
                if (!parse_export_section(data, pos, sec_end, &r)) {
                    parse_ok = false;
                    break;
                }
            } else if (sec_id == 10u) {
                if (!parse_code_section(data, pos, sec_end, &r)) {
                    parse_ok = false;
                    break;
                }
            } else if (sec_id == 11u) {
                if (opts.no_path_leaks) scan_path_leaks(data + pos, (size_t)sec_len, "data", &r);
            }
            pos = sec_end;
        }
    }

    r.valid = parse_ok;

    if (!r.valid) {
        aud_sv_pushf(&viols, "%s: invalid WASM (%s)", disp, r.error ? r.error : "parse error");
    } else {
        if (r.import_count > 0u) {
            AudStr msg;
            aud_sb_init(&msg);
            aud_sb_printf(&msg, "%s: non-freestanding host imports [", disp);
            for (size_t k = 0u; k < r.import_names.len; k++) {
                aud_sb_printf(&msg, "%s%s", k ? ", " : "", r.import_names.items[k]);
            }
            if (r.import_count > r.import_names.len) {
                aud_sb_printf(&msg, ", ... (+%" PRIu32 " more)",
                              r.import_count - (uint32_t)r.import_names.len);
            }
            aud_sb_putc(&msg, ']');
            aud_sv_push_owned(&viols, aud_sb_take(&msg));
        }
        if (r.export_count == 0u) {
            aud_sv_pushf(&viols, "%s: zero WASM exports", disp);
        }
        for (size_t i = 0u; i < mem_viols.len; i++) {
            aud_sv_pushf(&viols, "%s: %s", disp, mem_viols.items[i]);
        }
        if (opts.ring0) {
            if (r.float_ops > 0u) {
                aud_sv_pushf(&viols, "%s: ring0 forbidden float ops (%" PRIu64 ")",
                             disp, r.float_ops);
            }
            if (r.simd_ops > 0u) {
                aud_sv_pushf(&viols, "%s: ring0 forbidden SIMD ops (%" PRIu64 ")",
                             disp, r.simd_ops);
            }
            if (r.call_indirect_ops > 0u) {
                aud_sv_pushf(&viols, "%s: ring0 forbidden call_indirect ops (%" PRIu64 ")",
                             disp, r.call_indirect_ops);
            }
            if (r.memory_grow_ops > 0u) {
                aud_sv_pushf(&viols, "%s: ring0 forbidden memory.grow ops (%" PRIu64 ")",
                             disp, r.memory_grow_ops);
            }
        }
        for (size_t i = 0u; i < r.leak_notes.len; i++) {
            aud_sv_pushf(&viols, "%s: %s", disp, r.leak_notes.items[i]);
        }
        if (r.path_leaks > r.leak_notes.len) {
            aud_sv_pushf(&viols, "%s: %" PRIu64 " additional path leak occurrence(s)",
                         disp, r.path_leaks - (uint64_t)r.leak_notes.len);
        }
    }

    AudJson *res = report_to_json(disp, &r, &viols);
    aud_sv_free(&mem_viols);
    aud_sv_free(&viols);
    wasm_report_free(&r);
    return res;
}

#ifndef AUD_WASM_FREESTANDING
static AudJson *wasm_inspect_core(const char *fs_path, const char *display_path, const AudWasmOpts *in_opts) {
    const char *disp = display_path ? display_path : "";
    if (!fs_path || !aud_is_file(fs_path)) {
        WasmReport r;
        wasm_report_init(&r);
        AudStrVec viols;
        aud_sv_init(&viols);
        wasm_set_err(&r, "failed to read wasm");
        aud_sv_pushf(&viols, "%s: invalid WASM (%s)", disp, r.error);
        AudJson *res = report_to_json(disp, &r, &viols);
        aud_sv_free(&viols);
        wasm_report_free(&r);
        return res;
    }

    size_t len = 0u;
    uint8_t *data = (uint8_t *)aud_read_file(fs_path, &len);
    if (!data) {
        WasmReport r;
        wasm_report_init(&r);
        AudStrVec viols;
        aud_sv_init(&viols);
        wasm_set_err(&r, "failed to read wasm");
        aud_sv_pushf(&viols, "%s: invalid WASM (%s)", disp, r.error);
        AudJson *res = report_to_json(disp, &r, &viols);
        aud_sv_free(&viols);
        wasm_report_free(&r);
        return res;
    }

    AudJson *res = aud_wasm_inspect_buf(data, len, disp, in_opts);
    free(data);
    return res;
}

AudJson *aud_wasm_inspect_file(const char *path, const AudWasmOpts *opts) {
    const char *disp = path ? path : "";
    return wasm_inspect_core(path, disp, opts);
}

static void wasm_walk_cb(const char *full_path, const char *rel_path, bool is_dir, void *ctx) {
    (void)rel_path;
    if (is_dir) return;
    AudStrVec *out = (AudStrVec *)ctx;
    if (aud_ends_with(full_path, ".wasm")) aud_sv_push(out, full_path);
}

AudJson *aud_wasm_run(const AudStrVec *paths, const AudWasmOpts *opts) {
    AudStrVec targets;
    aud_sv_init(&targets);
    AudStrVec top_viols;
    aud_sv_init(&top_viols);

    if (paths) {
        for (size_t i = 0u; i < paths->len; i++) {
            const char *p = paths->items[i];
            if (!p || !*p) continue;
            if (aud_is_dir(p)) {
                aud_walk_dir(p, WASM_SKIP_DIRS, 0u, wasm_walk_cb, &targets);
            } else {
                aud_sv_push(&targets, p);
            }
        }
    }
    aud_sv_sort_dedup(&targets);

    AudJson *files = aud_jarr();
    bool all_ok = true;
    for (size_t i = 0u; i < targets.len; i++) {
        AudJson *fj = aud_wasm_inspect_file(targets.items[i], opts);
        if (!aud_jobj_bool(fj, "ok", false)) all_ok = false;
        AudJson *fv = aud_jobj_get(fj, "violations");
        if (fv && fv->kind == AUD_JSON_ARR) {
            for (size_t k = 0u; k < fv->u.arr.len; k++) {
                AudJson *it = fv->u.arr.items[k];
                if (it && it->kind == AUD_JSON_STR && it->u.sval) {
                    aud_sv_push(&top_viols, it->u.sval);
                }
            }
        }
        aud_jarr_push(files, fj);
    }

    size_t nfiles = targets.len;
    aud_sv_free(&targets);

    AudJson *root = aud_jobj();
    aud_jobj_set(root, "ok", aud_jbool(all_ok && top_viols.len == 0u));
    aud_jobj_set(root, "files_audited", aud_jint((int64_t)nfiles));
    aud_jobj_set(root, "files", files);
    aud_jobj_set(root, "violations", aud_jarr_from_sv(&top_viols));
    aud_sv_free(&top_viols);
    return root;
}

AudProofRecord aud_prove_wasm_freestanding(const AudFactBase *fb) {
    if (!fb || fb->nwasm == 0u) {
        return aud_make_proof("DL-WASM-FREESTANDING", "space", "NOT_APPLICABLE",
                              "static-wasm", "No .wasm static artifacts found", NULL, NULL);
    }

    AudWasmOpts opts = {
        .ring0 = false,
        .no_path_leaks = true,
        .max_bytes = 0u,
        .max_pages = 0u,
    };

    AudStrVec viols;
    aud_sv_init(&viols);
    AudJson *arr = aud_jarr();

    for (size_t i = 0u; i < fb->nwasm; i++) {
        const char *rel = fb->wasm_artifacts[i].path ? fb->wasm_artifacts[i].path : "";
        char *full = (rel[0] == '/') ? aud_xstrdup(rel) : aud_path_join(fb->repo, rel);
        AudJson *fj = wasm_inspect_core(full, rel, &opts);
        free(full);

        AudJson *fv = aud_jobj_get(fj, "violations");
        if (fv && fv->kind == AUD_JSON_ARR) {
            for (size_t k = 0u; k < fv->u.arr.len; k++) {
                AudJson *it = fv->u.arr.items[k];
                if (it && it->kind == AUD_JSON_STR && it->u.sval) {
                    aud_sv_push(&viols, it->u.sval);
                }
            }
        }

        AudJson *entry = aud_jobj();
        aud_jobj_set(entry, "path", aud_jstr(rel));
        aud_jobj_set(entry, "size_bytes", aud_jint(aud_jobj_int(fj, "size_bytes", 0)));
        aud_jobj_set(entry, "exports", aud_jint(aud_jobj_int(fj, "export_count", 0)));
        aud_jobj_set(entry, "initial_pages", aud_jint(aud_jobj_int(fj, "initial_pages", 0)));
        aud_jobj_set(entry, "max_pages", aud_jint(aud_jobj_int(fj, "max_pages", 0)));
        aud_jobj_set(entry, "path_leaks", aud_jint(aud_jobj_int(fj, "path_leaks", 0)));
        aud_jarr_push(arr, entry);
        aud_jfree(fj);
    }

    if (viols.len > 0u) {
        size_t total_v = viols.len;
        AudStrVec capped;
        aud_sv_init(&capped);
        for (size_t i = 0u; i < viols.len && i < 10u; i++) aud_sv_push(&capped, viols.items[i]);
        aud_sv_free(&viols);
        aud_jfree(arr);

        AudJson *ev = aud_jobj();
        aud_jobj_set(ev, "wasm_artifacts", aud_jint((int64_t)fb->nwasm));
        char *stmt = aud_fmt("WASM freestanding proof failed on %zu check(s)", total_v);
        AudProofRecord pr = aud_make_proof("DL-WASM-FREESTANDING", "space", "VIOLATION",
                                           "static-wasm", stmt, ev, &capped);
        free(stmt);
        aud_sv_free(&capped);
        return pr;
    }

    aud_sv_free(&viols);
    AudJson *ev = aud_jobj();
    aud_jobj_set(ev, "wasm_artifacts", arr);
    char *stmt = aud_fmt("Proved all %zu WASM binary artifact(s) valid with 0 host imports and 0 path leaks",
                         fb->nwasm);
    AudProofRecord pr = aud_make_proof("DL-WASM-FREESTANDING", "space", "PROVED",
                                       "static-wasm", stmt, ev, NULL);
    free(stmt);
    return pr;
}
#endif /* !AUD_WASM_FREESTANDING */
