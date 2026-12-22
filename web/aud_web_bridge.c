/* Freestanding WebAssembly bridge exposing Auditor's pure-C17 analyzers to browsers. */
#include "auditor.h"

#define AUD_WEB_ABI_VERSION 0x040100u
#define AUD_WEB_MDL_MAX_FILES 128u
#define AUD_WEB_MDL_MAX_BYTES (4u * 1024u * 1024u)

typedef struct {
    char *name;
    uint8_t *buf;
    size_t len;
} MdlSlot;

static char *g_res_buf = NULL;
static uint32_t g_res_len = 0u;

static MdlSlot g_mdl_slots[AUD_WEB_MDL_MAX_FILES];
static uint32_t g_mdl_count = 0u;
static uint32_t g_mdl_total_bytes = 0u;

static char *store_json_result(AudJson *doc) {
    free(g_res_buf);
    g_res_buf = aud_json_dump(doc, false, false);
    aud_jfree(doc);
    g_res_len = g_res_buf ? (uint32_t)strlen(g_res_buf) : 0u;
    return g_res_buf;
}

uint32_t aud_web_abi_version(void) {
    return AUD_WEB_ABI_VERSION;
}

void *aud_web_alloc(uint32_t sz) {
    return malloc(sz ? (size_t)sz : 1u);
}

void aud_web_free(void *p) {
    if (!p || p == (void *)g_res_buf) return;
    free(p);
}

uint32_t aud_web_result_len(void) {
    return g_res_len;
}

char *aud_web_inspect_wasm(const uint8_t *buf, uint32_t len, const char *name,
                           uint32_t ring0, uint32_t no_path_leaks) {
    AudWasmOpts opts = {
        .ring0 = (ring0 != 0u),
        .no_path_leaks = (no_path_leaks != 0u),
        .max_bytes = 0u,
        .max_pages = 0u,
    };
    const char *disp = (name && name[0]) ? name : "module.wasm";
    AudJson *doc = aud_wasm_inspect_buf(buf, (size_t)len, disp, &opts);
    return store_json_result(doc);
}

char *aud_web_audit_gpu(const char *src, uint32_t len, const char *lang, const char *name) {
    char *copy = aud_xmalloc((size_t)len + 1u);
    if (len > 0u && src) memcpy(copy, src, (size_t)len);
    copy[len] = '\0';
    const char *disp = (name && name[0]) ? name : "shader.wgsl";
    const char *eff_lang = (lang && lang[0]) ? lang : NULL;
    AudJson *doc = aud_gpu_audit_buf(copy, eff_lang, disp);
    free(copy);
    return store_json_result(doc);
}

void aud_web_mdl_reset(void) {
    for (uint32_t i = 0u; i < g_mdl_count; i++) {
        free(g_mdl_slots[i].name);
        free(g_mdl_slots[i].buf);
        g_mdl_slots[i].name = NULL;
        g_mdl_slots[i].buf = NULL;
        g_mdl_slots[i].len = 0u;
    }
    g_mdl_count = 0u;
    g_mdl_total_bytes = 0u;
}

uint32_t aud_web_mdl_add(const char *name, const uint8_t *buf, uint32_t len) {
    if (g_mdl_count >= AUD_WEB_MDL_MAX_FILES) return g_mdl_count;
    if (!buf && len > 0u) return g_mdl_count;
    if (len > AUD_WEB_MDL_MAX_BYTES - g_mdl_total_bytes) return g_mdl_count;

    const char *disp = (name && name[0]) ? name : "file.c";
    char *name_copy = aud_xstrdup(disp);
    uint8_t *buf_copy = aud_xmalloc(len ? (size_t)len : 1u);
    if (len > 0u && buf) memcpy(buf_copy, buf, (size_t)len);

    g_mdl_slots[g_mdl_count].name = name_copy;
    g_mdl_slots[g_mdl_count].buf = buf_copy;
    g_mdl_slots[g_mdl_count].len = (size_t)len;
    g_mdl_count++;
    g_mdl_total_bytes += len;
    return g_mdl_count;
}

char *aud_web_mdl_run(uint32_t intra) {
    const char *names[AUD_WEB_MDL_MAX_FILES];
    const uint8_t *bufs[AUD_WEB_MDL_MAX_FILES];
    size_t lens[AUD_WEB_MDL_MAX_FILES];

    for (uint32_t i = 0u; i < g_mdl_count; i++) {
        names[i] = g_mdl_slots[i].name;
        bufs[i] = g_mdl_slots[i].buf;
        lens[i] = g_mdl_slots[i].len;
    }
    AudJson *doc = aud_mdl_audit_mem(names, bufs, lens, (size_t)g_mdl_count, intra != 0u);
    return store_json_result(doc);
}
