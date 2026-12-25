#include "auditor.h"

#include <assert.h>
#include <dirent.h>
#include <errno.h>
#include <sys/stat.h>
#include <unistd.h>

static void rm_rf(const char *path) {
    struct stat st;
    if (lstat(path, &st) != 0) return;
    if (S_ISDIR(st.st_mode)) {
        DIR *d = opendir(path);
        if (d) {
            struct dirent *ent;
            while ((ent = readdir(d)) != NULL) {
                if (strcmp(ent->d_name, ".") == 0 || strcmp(ent->d_name, "..") == 0) continue;
                char *sub = aud_path_join(path, ent->d_name);
                rm_rf(sub);
                free(sub);
            }
            closedir(d);
        }
        rmdir(path);
    } else {
        unlink(path);
    }
}

static void must_write(const char *dir, const char *rel, const char *content) {
    char *full = aud_path_join(dir, rel);
    char *parent = aud_dirname(full);
    assert(aud_mkdir_p(parent));
    assert(aud_write_file(full, content, strlen(content)));
    free(parent);
    free(full);
}

static void must_write_bin(const char *dir, const char *rel, const uint8_t *buf, size_t len) {
    char *full = aud_path_join(dir, rel);
    char *parent = aud_dirname(full);
    assert(aud_mkdir_p(parent));
    assert(aud_write_file(full, buf, len));
    free(parent);
    free(full);
}

static bool json_arr_has_str_field(const AudJson *arr, const char *field, const char *val) {
    if (!arr || arr->kind != AUD_JSON_ARR) return false;
    for (size_t i = 0; i < arr->u.arr.len; i++) {
        const char *got = aud_jobj_str(arr->u.arr.items[i], field, "");
        if (strcmp(got, val) == 0) return true;
    }
    return false;
}

static const AudProofRecord *find_proof(const AudProverResult *pr, const char *id) {
    for (size_t i = 0; i < pr->nproofs; i++) {
        if (strcmp(pr->proofs[i].proof_id, id) == 0) return &pr->proofs[i];
    }
    return NULL;
}

static void test_asm(const char *tmp) {
    char *clang = aud_find_clang(false);
    assert(clang != NULL);

    const char *clean_src =
        "#include <stdint.h>\n"
        "uint64_t clean_mix(uint64_t x, uint64_t y) {\n"
        "    uint64_t z = x ^ (y + UINT64_C(0x9E3779B97F4A7C15));\n"
        "    z ^= (z >> 30U);\n"
        "    z *= UINT64_C(0xBF58476D1CE4E5B9);\n"
        "    return z ^ (z >> 27U);\n"
        "}\n";
    const char *bad_src =
        "#include <stdint.h>\n"
        "extern uint64_t ext_helper(uint64_t v);\n"
        "double bad_mix(uint64_t a, uint64_t b) {\n"
        "    uint64_t q = (b != 0U) ? (a / b) : 0U;\n"
        "    return (double)ext_helper(q) * 1.25;\n"
        "}\n";
    must_write(tmp, "asm_clean.c", clean_src);
    must_write(tmp, "asm_bad.c", bad_src);

    char *c_in = aud_path_join(tmp, "asm_clean.c");
    char *c_obj = aud_path_join(tmp, "asm_clean_ring0.o");
    char *b_in = aud_path_join(tmp, "asm_bad.c");
    char *b_obj = aud_path_join(tmp, "asm_bad_ring0.o");

    const char *argv_c[] = {clang, "-std=c17", "-O2", "-ffreestanding", "-mgeneral-regs-only", "-c", c_in, "-o", c_obj, NULL};
    const char *argv_b[] = {clang, "-std=c17", "-O2", "-c", b_in, "-o", b_obj, NULL};
    AudStr out, err;
    int rc = -1;
    assert(aud_exec(argv_c, NULL, &out, &err, &rc) && rc == 0);
    aud_sb_free(&out); aud_sb_free(&err);
    assert(aud_exec(argv_b, NULL, &out, &err, &rc) && rc == 0);
    aud_sb_free(&out); aud_sb_free(&err);

    AudStrVec p_ok; aud_sv_init(&p_ok); aud_sv_push(&p_ok, c_obj);
    AudAsmOpts opts = {0};
    opts.pure_gpr = true;
    opts.zero_undef = true;
    AudJson *r_ok = aud_asm_run(&p_ok, &opts);
    assert(r_ok && aud_jobj_bool(r_ok, "ok", false));
    assert(aud_jobj_int(r_ok, "undef_count", -1) == 0);
    assert(aud_jobj_int(r_ok, "fp_simd_count", -1) == 0);
    assert(aud_jobj_int(r_ok, "div_count", -1) == 0);
    aud_jfree(r_ok);
    aud_sv_free(&p_ok);

    AudStrVec p_bad; aud_sv_init(&p_bad); aud_sv_push(&p_bad, b_obj);
    AudJson *r_bad = aud_asm_run(&p_bad, &opts);
    assert(r_bad && !aud_jobj_bool(r_bad, "ok", true));
    assert(aud_jobj_int(r_bad, "undef_count", 0) > 0);
    assert(aud_jobj_int(r_bad, "fp_simd_count", 0) > 0);
    assert(aud_jobj_int(r_bad, "div_count", 0) > 0);
    aud_jfree(r_bad);
    aud_sv_free(&p_bad);

    free(c_in); free(c_obj); free(b_in); free(b_obj); free(clang);
    printf("  [PASS] asm\n");
}

static void test_ct(void) {
    AudStrVec incs; aud_sv_init(&incs);
    aud_sv_push(&incs, "tests/fixtures");

    AudJson *r2 = aud_ct_run_opt("tests/fixtures/ct_kernels.c", &incs, NULL, "-O2");
    assert(r2 && aud_jobj_int(r2, "files_compiled", 0) == 1);
    AudJson *v2 = aud_jobj_get(r2, "violations");
    assert(v2 && v2->kind == AUD_JSON_ARR && v2->u.arr.len > 0);
    assert(json_arr_has_str_field(v2, "function", "dilithium_caddq_leaky"));
    assert(json_arr_has_str_field(v2, "function", "sbox_lookup_leaky"));
    assert(json_arr_has_str_field(v2, "function", "mod_div_leaky"));
    assert(json_arr_has_str_field(v2, "function", "spectre_v1_leaky"));
    assert(json_arr_has_str_field(v2, "function", "pqc_memcmp_early_exit_leaky"));
    assert(!json_arr_has_str_field(v2, "function", "kyber_montgomery_reduce"));
    assert(!json_arr_has_str_field(v2, "function", "curve25519_cswap"));
    assert(!json_arr_has_str_field(v2, "function", "pqc_ct_memeq32"));
    aud_jfree(r2);

    AudJson *r3 = aud_ct_run_opt("tests/fixtures/ct_kernels.c", &incs, NULL, "-O3");
    assert(r3 && aud_jobj_int(r3, "files_compiled", 0) == 1);
    AudJson *v3 = aud_jobj_get(r3, "violations");
    assert(v3 && v3->kind == AUD_JSON_ARR && v3->u.arr.len > 0);
    assert(json_arr_has_str_field(v3, "function", "pqc_cmov_unswitch_o3_leaky"));
    assert(!json_arr_has_str_field(v3, "function", "pqc_cmov_loop_ct"));
    aud_jfree(r3);

    aud_sv_free(&incs);
    printf("  [PASS] ct\n");
}

static void test_bug(const char *tmp) {
    char *dir_ok = aud_path_join(tmp, "bug_ok");
    char *dir_bad = aud_path_join(tmp, "bug_bad");
    must_write(dir_ok, "ok.c",
               "#include <stdint.h>\n"
               "uint32_t safe_add(uint32_t a, uint32_t b) { return a + b; }\n"
               "int safe_deref(const int *p) { return p ? *p : 0; }\n");
    must_write(dir_bad, "bad.c",
               "#include <stdint.h>\n"
               "#include <stdlib.h>\n"
               "int *null_hit(size_t n) { int *p = malloc(n * sizeof(int)); p[0] = 42; return p; }\n"
               "int div_hit(int a, int b) { return a / b; }\n"
               "int shift_hit(int a, int s) { return a << s; }\n"
               "int nsw_hit(int x) { return x + 1; }\n");

    AudBugOpts opts = { .check_nsw = true, .include_cpp = true, .include_tests = true };
    AudJson *ok_r = aud_hunt_bugs(dir_ok, &opts);
    assert(ok_r && aud_jobj_int(ok_r, "files_compiled", 0) == 1);
    AudJson *ok_f = aud_jobj_get(ok_r, "findings");
    assert(ok_f && ok_f->kind == AUD_JSON_ARR && ok_f->u.arr.len == 0);
    aud_jfree(ok_r);

    AudJson *bad_r = aud_hunt_bugs(dir_bad, &opts);
    assert(bad_r && aud_jobj_int(bad_r, "files_compiled", 0) == 1);
    AudJson *bad_f = aud_jobj_get(bad_r, "findings");
    assert(bad_f && bad_f->kind == AUD_JSON_ARR && bad_f->u.arr.len >= 4);
    assert(json_arr_has_str_field(bad_f, "bug_id", "LLVM-NULL-DEREF"));
    assert(json_arr_has_str_field(bad_f, "bug_id", "LLVM-DIV-BY-ZERO"));
    assert(json_arr_has_str_field(bad_f, "bug_id", "LLVM-SHIFT-UB"));
    assert(json_arr_has_str_field(bad_f, "bug_id", "LLVM-NSW-OVERFLOW"));
    aud_jfree(bad_r);

    AudBugOpts cpp_opts = { .check_nsw = false, .include_cpp = true, .include_tests = true };
    AudJson *cpp_r = aud_hunt_bugs("tests/fixtures/cpp_fixture/cpp_torture.cpp", &cpp_opts);
    assert(cpp_r && aud_jobj_int(cpp_r, "files_compiled", 0) == 1);
    AudJson *cpp_f = aud_jobj_get(cpp_r, "findings");
    assert(cpp_f && cpp_f->kind == AUD_JSON_ARR && cpp_f->u.arr.len >= 5);
    assert(json_arr_has_str_field(cpp_f, "bug_id", "LLVM-STATIC-OOB"));
    assert(json_arr_has_str_field(cpp_f, "bug_id", "LLVM-UAF"));
    assert(json_arr_has_str_field(cpp_f, "bug_id", "LLVM-DIV-BY-ZERO"));
    assert(json_arr_has_str_field(cpp_f, "bug_id", "LLVM-NULL-DEREF"));
    assert(json_arr_has_str_field(cpp_f, "bug_id", "LLVM-SHIFT-UB"));
    aud_jfree(cpp_r);

    free(dir_ok);
    free(dir_bad);
    printf("  [PASS] bug\n");
}

static void test_gpu(const char *tmp) {
    char *d_ok = aud_path_join(tmp, "gpu_ok");
    char *d_bad = aud_path_join(tmp, "gpu_bad");
    must_write(d_ok, "clean.wgsl",
               "var<workgroup> buf: array<u32, 256>;\n"
               "@compute @workgroup_size(64)\n"
               "fn main(@builtin(local_invocation_id) lid: vec3<u32>) {\n"
               "    buf[lid.x] = lid.x;\n"
               "    workgroupBarrier();\n"
               "}\n");
    must_write(d_bad, "diverge.wgsl",
               "var<workgroup> buf: array<u32, 256>;\n"
               "@compute @workgroup_size(64)\n"
               "fn main(@builtin(local_invocation_id) lid: vec3<u32>) {\n"
               "    if (lid.x == 0u) {\n"
               "        workgroupBarrier();\n"
               "    }\n"
               "    buf[lid.x] = lid.x;\n"
               "}\n");

    AudJson *r_ok = aud_gpu_run(d_ok);
    assert(r_ok && aud_jobj_int(r_ok, "files_scanned", 0) == 1);
    assert(aud_jobj_int(r_ok, "total_vetos", -1) == 0);
    aud_jfree(r_ok);

    AudJson *r_bad = aud_gpu_run(d_bad);
    assert(r_bad && aud_jobj_int(r_bad, "files_scanned", 0) == 1);
    assert(aud_jobj_int(r_bad, "total_vetos", 0) > 0);
    aud_jfree(r_bad);

    char *d_lidx = aud_path_join(tmp, "gpu_lidx");
    must_write(d_lidx, "diverge_idx.wgsl",
               "var<workgroup> buf: array<u32, 256>;\n"
               "@compute @workgroup_size(64)\n"
               "fn main(@builtin(local_invocation_index) idx: u32) {\n"
               "    if (idx == 0u) {\n"
               "        workgroupBarrier();\n"
               "    }\n"
               "    buf[idx] = idx;\n"
               "}\n");
    AudJson *r_lidx = aud_gpu_run(d_lidx);
    assert(r_lidx && aud_jobj_int(r_lidx, "files_scanned", 0) == 1);
    assert(aud_jobj_int(r_lidx, "total_vetos", 0) > 0);
    aud_jfree(r_lidx);
    free(d_lidx);

    char *d_lead = aud_path_join(tmp, "gpu_leader_ok");
    must_write(d_lead, "leader.wgsl",
               "@group(0) @binding(0) var<storage, read_write> acc: array<atomic<u32>>;\n"
               "@compute @workgroup_size(64)\n"
               "fn k1(@builtin(local_invocation_id) lid_v: vec3<u32>) {\n"
               "    let lid = lid_v.x;\n"
               "    if (lid == 0u) {\n"
               "        let total = 1u;\n"
               "        if (total > 0u) { atomicAdd(&acc[0], total); }\n"
               "    }\n"
               "}\n"
               "@compute @workgroup_size(8, 8)\n"
               "fn k2(@builtin(local_invocation_index) lidx: u32) {\n"
               "    if (lidx == 0u) {\n"
               "        atomicAdd(&acc[1], 1u);\n"
               "    }\n"
               "}\n");
    must_write(d_lead, "leader.metal",
               "kernel void km(device atomic_uint *out [[buffer(0)]],\n"
               "               uint tid [[thread_index_in_threadgroup]]) {\n"
               "    if (tid == 0u) {\n"
               "        atomic_fetch_add_explicit(out, 1u, memory_order_relaxed);\n"
               "    }\n"
               "}\n");
    AudJson *r_lead = aud_gpu_run(d_lead);
    assert(r_lead && aud_jobj_int(r_lead, "files_scanned", 0) == 2);
    assert(aud_jobj_int(r_lead, "total_vetos", -1) == 0);
    assert(aud_jobj_int(r_lead, "total_warns", -1) == 0);
    aud_jfree(r_lead);
    free(d_lead);

    char *d_lbad = aud_path_join(tmp, "gpu_leader_bad");
    must_write(d_lbad, "bad_2d.wgsl",
               "@group(0) @binding(0) var<storage, read_write> acc: array<atomic<u32>>;\n"
               "@compute @workgroup_size(8, 8)\n"
               "fn k2d(@builtin(local_invocation_id) lid_v: vec3<u32>) {\n"
               "    if (lid_v.x == 0u) { atomicAdd(&acc[0], 1u); }\n"
               "}\n");
    must_write(d_lbad, "bad_or.wgsl",
               "@group(0) @binding(0) var<storage, read_write> acc: array<atomic<u32>>;\n"
               "@compute @workgroup_size(64)\n"
               "fn kor(@builtin(local_invocation_index) lidx: u32, @builtin(workgroup_id) wid: vec3<u32>) {\n"
               "    if (lidx == 0u || wid.x == 0u) { atomicAdd(&acc[0], 1u); }\n"
               "}\n");
    must_write(d_lbad, "bad_else.wgsl",
               "@group(0) @binding(0) var<storage, read_write> acc: array<atomic<u32>>;\n"
               "@compute @workgroup_size(64)\n"
               "fn kelse(@builtin(local_invocation_index) lidx: u32) {\n"
               "    if (lidx == 0u) { } else { atomicAdd(&acc[0], 1u); }\n"
               "}\n");
    AudJson *r_lbad = aud_gpu_run(d_lbad);
    assert(r_lbad && aud_jobj_int(r_lbad, "files_scanned", 0) == 3);
    assert(aud_jobj_int(r_lbad, "total_warns", 0) == 3);
    aud_jfree(r_lbad);
    free(d_lbad);

    free(d_ok);
    free(d_bad);
    printf("  [PASS] gpu\n");
}

static void put_u32_leb(AudStr *s, uint32_t v) {
    do {
        uint8_t b = (uint8_t)(v & 0x7Fu);
        v >>= 7u;
        if (v) b |= 0x80u;
        aud_sb_putc(s, (char)b);
    } while (v);
}

static void add_wasm_sec(AudStr *m, uint8_t id, const AudStr *body) {
    aud_sb_putc(m, (char)id);
    put_u32_leb(m, (uint32_t)body->len);
    aud_sb_putsn(m, body->data, body->len);
}

static void write_synth_wasm(const char *path, bool with_imp, bool with_exp,
                             uint8_t mem_min, bool mem_has_max, uint8_t mem_max,
                             const uint8_t *code, size_t code_len,
                             const char *data_bytes, size_t data_len,
                             const char *custom_str) {
    AudStr m;
    aud_sb_init(&m);
    aud_sb_putsn(&m, "\0asm\x01\x00\x00\x00", 8);
    if (with_imp) {
        AudStr b; aud_sb_init(&b);
        aud_sb_putc(&b, 1);
        aud_sb_putc(&b, 3); aud_sb_putsn(&b, "env", 3);
        aud_sb_putc(&b, 5); aud_sb_putsn(&b, "abort", 5);
        aud_sb_putc(&b, 0); aud_sb_putc(&b, 0);
        add_wasm_sec(&m, 2, &b);
        aud_sb_free(&b);
    }
    if (mem_min > 0 || mem_has_max) {
        AudStr b; aud_sb_init(&b);
        aud_sb_putc(&b, 1);
        aud_sb_putc(&b, mem_has_max ? 1 : 0);
        put_u32_leb(&b, mem_min);
        if (mem_has_max) put_u32_leb(&b, mem_max);
        add_wasm_sec(&m, 5, &b);
        aud_sb_free(&b);
    }
    if (with_exp) {
        AudStr b; aud_sb_init(&b);
        aud_sb_putc(&b, 1);
        aud_sb_putc(&b, 3); aud_sb_putsn(&b, "run", 3);
        aud_sb_putc(&b, 0); aud_sb_putc(&b, 0);
        add_wasm_sec(&m, 7, &b);
        aud_sb_free(&b);
    }
    if (code && code_len > 0) {
        AudStr fn; aud_sb_init(&fn);
        aud_sb_putc(&fn, 0); /* 0 local decls */
        aud_sb_putsn(&fn, (const char *)code, code_len);
        AudStr b; aud_sb_init(&b);
        aud_sb_putc(&b, 1);
        put_u32_leb(&b, (uint32_t)fn.len);
        aud_sb_putsn(&b, fn.data, fn.len);
        aud_sb_free(&fn);
        add_wasm_sec(&m, 10, &b);
        aud_sb_free(&b);
    }
    if (data_bytes && data_len > 0) {
        AudStr b; aud_sb_init(&b);
        aud_sb_putc(&b, 1);
        aud_sb_putc(&b, 1); /* passive data segment */
        put_u32_leb(&b, (uint32_t)data_len);
        aud_sb_putsn(&b, data_bytes, data_len);
        add_wasm_sec(&m, 11, &b);
        aud_sb_free(&b);
    }
    if (custom_str) {
        AudStr b; aud_sb_init(&b);
        aud_sb_putc(&b, 4); aud_sb_putsn(&b, "name", 4);
        aud_sb_puts(&b, custom_str);
        add_wasm_sec(&m, 0, &b);
        aud_sb_free(&b);
    }
    assert(aud_write_file(path, m.data, m.len));
    aud_sb_free(&m);
}

static void test_wasm(const char *tmp) {
    char *dir = aud_path_join(tmp, "wasm_suite");
    assert(aud_mkdir_p(dir));
    char *p_clean = aud_path_join(dir, "clean.wasm");
    char *p_imp = aud_path_join(dir, "imp.wasm");
    char *p_noexp = aud_path_join(dir, "noexp.wasm");
    char *p_float = aud_path_join(dir, "float.wasm");
    char *p_simd = aud_path_join(dir, "simd.wasm");
    char *p_ci = aud_path_join(dir, "ci.wasm");
    char *p_grow = aud_path_join(dir, "grow.wasm");
    char *p_leak = aud_path_join(dir, "leak.wasm");
    char *p_skip = aud_path_join(dir, "node_modules/ignored.wasm");

    /* Pure integer code w/ immediate 0x43, br_table, i64.extend_i32_s/u (0xAC/0xAD), bulk memory.copy */
    static const uint8_t CLEAN_CODE[] = {
        0x02, 0x40, 0x41, 0x43, 0x0E, 0x02, 0x00, 0x43, 0x00, 0x0B,
        0xAC, 0xAD, 0xFC, 0x0A, 0x00, 0x00, 0x0B
    };
    static const uint8_t FLOAT_CODE[] = { 0x43, 0x00, 0x00, 0x80, 0x3F, 0x1A, 0x0B };
    static const uint8_t SIMD_CODE[] = {
        0xFD, 0x0C, 0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,0,
        0xFD, 0x54, 0x00, 0x00, 0x01, 0x0B
    };
    static const uint8_t CI_CODE[] = { 0x11, 0x00, 0x00, 0x0B };
    static const uint8_t GROW_CODE[] = { 0x40, 0x00, 0x1A, 0x0B };

    write_synth_wasm(p_clean, false, true, 2, true, 8, CLEAN_CODE, sizeof(CLEAN_CODE), "ok", 2, "clean");
    write_synth_wasm(p_imp, true, true, 1, false, 0, NULL, 0, NULL, 0, NULL);
    write_synth_wasm(p_noexp, false, false, 1, false, 0, NULL, 0, NULL, 0, NULL);
    write_synth_wasm(p_float, false, true, 0, false, 0, FLOAT_CODE, sizeof(FLOAT_CODE), NULL, 0, NULL);
    write_synth_wasm(p_simd, false, true, 0, false, 0, SIMD_CODE, sizeof(SIMD_CODE), NULL, 0, NULL);
    write_synth_wasm(p_ci, false, true, 0, false, 0, CI_CODE, sizeof(CI_CODE), NULL, 0, NULL);
    write_synth_wasm(p_grow, false, true, 0, false, 0, GROW_CODE, sizeof(GROW_CODE), NULL, 0, NULL);
    static const char LEAK_DATA[] = "a/Users/x\0b/home/y";
    write_synth_wasm(p_leak, false, true, 0, false, 0, NULL, 0, LEAK_DATA, sizeof(LEAK_DATA) - 1, "C:\\Users\\z");
    write_synth_wasm(p_skip, true, false, 0, false, 0, NULL, 0, NULL, 0, NULL);

    AudWasmOpts r0 = { .ring0 = true, .no_path_leaks = true, .max_bytes = 0, .max_pages = 4 };
    AudJson *jc = aud_wasm_inspect_file(p_clean, &r0);
    assert(aud_jobj_bool(jc, "ok", false) && aud_jobj_bool(jc, "valid", false));
    assert(aud_jobj_int(jc, "initial_pages", -1) == 2 && aud_jobj_int(jc, "max_pages", -1) == 8);
    assert(aud_jobj_int(jc, "float_ops", -1) == 0 && aud_jobj_int(jc, "simd_ops", -1) == 0);
    assert(aud_jobj_int(jc, "path_leaks", -1) == 0);
    aud_jfree(jc);

    AudWasmOpts mp = { .ring0 = true, .no_path_leaks = true, .max_bytes = 0, .max_pages = 1 };
    AudJson *jmp = aud_wasm_inspect_file(p_clean, &mp);
    assert(!aud_jobj_bool(jmp, "ok", true));
    aud_jfree(jmp);

    AudWasmOpts mb = { .ring0 = false, .no_path_leaks = true, .max_bytes = 8, .max_pages = 0 };
    AudJson *jmb = aud_wasm_inspect_file(p_clean, &mb);
    assert(!aud_jobj_bool(jmb, "ok", true));
    aud_jfree(jmb);

    AudJson *ji = aud_wasm_inspect_file(p_imp, &r0);
    assert(!aud_jobj_bool(ji, "ok", true) && aud_jobj_int(ji, "import_count", 0) == 1);
    aud_jfree(ji);

    AudJson *jn = aud_wasm_inspect_file(p_noexp, &r0);
    assert(!aud_jobj_bool(jn, "ok", true) && aud_jobj_int(jn, "export_count", -1) == 0);
    aud_jfree(jn);

    AudJson *jf = aud_wasm_inspect_file(p_float, &r0);
    assert(!aud_jobj_bool(jf, "ok", true) && aud_jobj_int(jf, "float_ops", 0) == 1);
    aud_jfree(jf);

    AudJson *js = aud_wasm_inspect_file(p_simd, &r0);
    assert(!aud_jobj_bool(js, "ok", true) && aud_jobj_int(js, "simd_ops", 0) == 2);
    aud_jfree(js);

    AudJson *jci = aud_wasm_inspect_file(p_ci, &r0);
    assert(!aud_jobj_bool(jci, "ok", true) && aud_jobj_int(jci, "call_indirect_ops", 0) == 1);
    aud_jfree(jci);

    AudJson *jg = aud_wasm_inspect_file(p_grow, &r0);
    assert(!aud_jobj_bool(jg, "ok", true) && aud_jobj_int(jg, "memory_grow_ops", 0) == 1);
    aud_jfree(jg);

    AudWasmOpts nr0 = { .ring0 = false, .no_path_leaks = true, .max_bytes = 0, .max_pages = 0 };
    AudJson *jl = aud_wasm_inspect_file(p_leak, &nr0);
    assert(!aud_jobj_bool(jl, "ok", true) && aud_jobj_int(jl, "path_leaks", 0) == 3);
    aud_jfree(jl);

    AudWasmOpts allow = { .ring0 = false, .no_path_leaks = false, .max_bytes = 0, .max_pages = 0 };
    AudJson *jla = aud_wasm_inspect_file(p_leak, &allow);
    assert(aud_jobj_bool(jla, "ok", false));
    aud_jfree(jla);

    AudStrVec sv; aud_sv_init(&sv);
    aud_sv_push(&sv, dir);
    AudJson *jr = aud_wasm_run(&sv, &nr0);
    assert(aud_jobj_int(jr, "files_audited", -1) == 8); /* node_modules/ignored.wasm skipped */
    assert(!aud_jobj_bool(jr, "ok", true));
    aud_jfree(jr);
    aud_sv_free(&sv);

    free(p_clean); free(p_imp); free(p_noexp); free(p_float); free(p_simd);
    free(p_ci); free(p_grow); free(p_leak); free(p_skip); free(dir);
    printf("  [PASS] wasm\n");
}

static void test_sha256(void) {
    char hex[65];
    aud_sha256_hex("", 0, hex);
    assert(strcmp(hex, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855") == 0);
    aud_sha256_hex("abc", 3, hex);
    assert(strcmp(hex, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") == 0);
    printf("  [PASS] sha256\n");
}

static void test_mdl(const char *tmp) {
    char *d1 = aud_path_join(tmp, "mdl_r1");
    char *d2 = aud_path_join(tmp, "mdl_r2");
    const char *clone_a =
        "int compute_alpha_kernel(int *dst, const int *src, int n, int bias) {\n"
        "    int acc = bias;\n"
        "    for (int i = 0; i < n; i++) {\n"
        "        int val = src[i];\n"
        "        if (val > 0) { acc += val * 3; dst[i] = val + bias; }\n"
        "        else { acc -= val; dst[i] = bias - val; }\n"
        "    }\n"
        "    if (acc > 1000) { acc = 1000; }\n"
        "    if (acc < -1000) { acc = -1000; }\n"
        "    return acc;\n"
        "}\n";
    const char *clone_b =
        "int evaluate_beta_kernel(int *out_buf, const int *in_buf, int len, int offset) {\n"
        "    int sum = offset;\n"
        "    for (int k = 0; k < len; k++) {\n"
        "        int elem = in_buf[k];\n"
        "        if (elem > 0) { sum += elem * 3; out_buf[k] = elem + offset; }\n"
        "        else { sum -= elem; out_buf[k] = offset - elem; }\n"
        "    }\n"
        "    if (sum > 1000) { sum = 1000; }\n"
        "    if (sum < -1000) { sum = -1000; }\n"
        "    return sum;\n"
        "}\n";
    must_write(d1, "a.c", clone_a);
    must_write(d2, "b.c", clone_b);

    AudStrVec roots; aud_sv_init(&roots);
    aud_sv_push(&roots, d1);
    aud_sv_push(&roots, d2);
    AudMdlOpts opts = { .roots = &roots, .top_pairs = 10, .max_ncd_eval = 16, .strict = false };
    AudJson *res = aud_mdl_run(&opts);
    assert(res && aud_jobj_int(res, "duplicate_pairs", 0) >= 1);
    aud_jfree(res);
    aud_sv_free(&roots);
    free(d1);
    free(d2);

    /* TS/JS alpha-clone + intra-repo detection */
    char *di = aud_path_join(tmp, "mdl_intra_ts");
    const char *ts_a =
        "export function computeAlphaKernel(dst: number[], src: number[], n: number, bias: number): number {\n"
        "    let acc = bias;\n"
        "    for (let i = 0; i < n; i++) {\n"
        "        const val = src[i];\n"
        "        if (val > 0) { acc += val * 3; dst[i] = val + bias; }\n"
        "        else { acc -= val; dst[i] = bias - val; }\n"
        "    }\n"
        "    if (acc > 1000) { acc = 1000; }\n"
        "    if (acc < -1000) { acc = -1000; }\n"
        "    return acc;\n"
        "}\n";
    const char *ts_b =
        "export function evaluateBetaKernel(outBuf: number[], inBuf: number[], len: number, offset: number): number {\n"
        "    let sum = offset;\n"
        "    for (let k = 0; k < len; k++) {\n"
        "        const elem = inBuf[k];\n"
        "        if (elem > 0) { sum += elem * 3; outBuf[k] = elem + offset; }\n"
        "        else { sum -= elem; outBuf[k] = offset - elem; }\n"
        "    }\n"
        "    if (sum > 1000) { sum = 1000; }\n"
        "    if (sum < -1000) { sum = -1000; }\n"
        "    return sum;\n"
        "}\n";
    must_write(di, "alpha.ts", ts_a);
    must_write(di, "beta.ts", ts_b);

    AudStrVec iroots; aud_sv_init(&iroots);
    aud_sv_push(&iroots, di);
    AudMdlOpts iopts = { .roots = &iroots, .top_pairs = 10, .max_ncd_eval = 16, .strict = false };
    AudJson *rx = aud_mdl_run_ex(&iopts, false);
    assert(rx && aud_jobj_int(rx, "duplicate_pairs", -1) == 0);
    aud_jfree(rx);
    AudJson *ri = aud_mdl_run_ex(&iopts, true);
    assert(ri && aud_jobj_int(ri, "duplicate_pairs", 0) >= 1);
    aud_jfree(ri);
    aud_sv_free(&iroots);
    free(di);

    printf("  [PASS] mdl\n");
}

static void run_git(const char *repo, const char *const args[]) {
    AudStr out, err;
    aud_sb_init(&out); aud_sb_init(&err);
    int rc = -1;
    assert(aud_exec(args, repo, &out, &err, &rc) && rc == 0);
    aud_sb_free(&out); aud_sb_free(&err);
}

static void test_mdl_history(const char *tmp) {
    char *repo = aud_path_join(tmp, "mdl_hist_repo");
    assert(aud_mkdir_p(repo));

    const char *init_a[] = {"git", "init", "-b", "main", NULL};
    const char *cfg_n[]  = {"git", "config", "user.name", "Test", NULL};
    const char *cfg_e[]  = {"git", "config", "user.email", "test@example.com", NULL};
    const char *add_a[]  = {"git", "add", ".", NULL};
    const char *c1[]     = {"git", "commit", "-m", "initial core and legacy", NULL};
    const char *c2[]     = {"git", "commit", "-m", "cosmetic rename and comments", NULL};
    const char *c3[]     = {"git", "commit", "-m", "structural logic update", NULL};
    const char *c4[]     = {"git", "commit", "-m", "remove legacy math", NULL};

    run_git(repo, init_a);
    run_git(repo, cfg_n);
    run_git(repo, cfg_e);

    const char *core_v1 =
        "int compute_sum(int *arr, int count, int bias) {\n"
        "    int total = bias;\n"
        "    for (int i = 0; i < count; i++) {\n"
        "        int item = arr[i];\n"
        "        if (item > 0) { total += item * 2; }\n"
        "        else { total -= item; }\n"
        "    }\n"
        "    return total;\n"
        "}\n";
    const char *core_v2_cosmetic =
        "/* Renamed local identifiers and added verbose documentation comment block */\n"
        "int compute_sum(int *values, int length, int offset) {\n"
        "    /* Initialize running accumulator */\n"
        "    int accum = offset;\n"
        "    for (int idx = 0; idx < length; idx++) {\n"
        "        int elem = values[idx];\n"
        "        if (elem > 0) { accum += elem * 2; }\n"
        "        else { accum -= elem; }\n"
        "    }\n"
        "    return accum;\n"
        "}\n";
    const char *core_v3_struct =
        "/* Renamed local identifiers and added verbose documentation comment block */\n"
        "int compute_sum(int *values, int length, int offset) {\n"
        "    int accum = offset;\n"
        "    int peaks = 0;\n"
        "    for (int idx = 0; idx < length; idx++) {\n"
        "        int elem = values[idx];\n"
        "        if (elem > 128) { peaks += 1; accum ^= (elem << 3) - 17; }\n"
        "        else if (elem > 0) { accum += elem * 5 + peaks; }\n"
        "        else if (elem < -64) { accum = (accum >> 1) - elem * 7; }\n"
        "        else { accum -= elem; }\n"
        "    }\n"
        "    if (peaks > 4) { accum = accum * 13 + 97; }\n"
        "    return (accum & 0x7fffffff) ^ (peaks << 9);\n"
        "}\n";
    const char *legacy_math =
        "#include <stdint.h>\n"
        "typedef struct { uint64_t hi; uint64_t lo; } U128Pair;\n"
        "_Static_assert(sizeof(U128Pair) == 16, \"u128 layout\");\n"
        "static inline uint64_t rotl64_exact(uint64_t x, int r) {\n"
        "    return (x << (r & 63)) | (x >> ((64 - r) & 63));\n"
        "}\n"
        "static inline U128Pair mix_pair(U128Pair p, uint64_t k) {\n"
        "    U128Pair out = { rotl64_exact(p.hi ^ k, 17), rotl64_exact(p.lo + k, 41) };\n"
        "    return out;\n"
        "}\n";

    must_write(repo, "core.c", core_v1);
    must_write(repo, "legacy_math.c", legacy_math);
    run_git(repo, add_a);
    run_git(repo, c1);

    must_write(repo, "core.c", core_v2_cosmetic);
    run_git(repo, add_a);
    run_git(repo, c2);

    must_write(repo, "core.c", core_v3_struct);
    run_git(repo, add_a);
    run_git(repo, c3);

    char *leg_p = aud_path_join(repo, "legacy_math.c");
    assert(unlink(leg_p) == 0);
    free(leg_p);
    const char *rm_a[] = {"git", "rm", "legacy_math.c", NULL};
    (void)rm_a;
    const char *add_u[] = {"git", "add", "-A", NULL};
    run_git(repo, add_u);
    run_git(repo, c4);

    AudMdlHistoryOpts opts = { .repo_path = repo, .max_commits = 20, .top_orphans = 10 };
    AudJson *res = aud_mdl_history_run(&opts);
    assert(res != NULL);
    assert(strcmp(aud_jobj_str(res, "schema", ""), "auditor.mdl_history.v2") == 0);

    AudJson *st = aud_jobj_get(res, "storage");
    assert(st && aud_jobj_int(st, "dead_blobs", 0) >= 1);

    AudJson *ce = aud_jobj_get(res, "commit_entropy");
    assert(ce != NULL);
    assert(aud_jobj_int(ce, "cosmetic_noise_count", 0) >= 1);
    assert(aud_jobj_int(ce, "structural_count", 0) >= 1);

    AudJson *rs = aud_jobj_get(res, "regime_switches");
    assert(rs && rs->kind == AUD_JSON_ARR && rs->u.arr.len >= 1);

    AudJson *mg = aud_jobj_get(res, "multi_revision_joint_mdl");
    assert(mg && mg->kind == AUD_JSON_ARR && mg->u.arr.len >= 1);
    AudJson *sav = aud_jobj_get(mg->u.arr.items[0], "joint_savings_bytes");
    assert(sav && sav->kind == AUD_JSON_DBL && sav->u.dval > 0.0);

    AudJson *bo = aud_jobj_get(res, "buried_orphans");
    assert(bo && bo->kind == AUD_JSON_ARR && bo->u.arr.len >= 1);
    bool found_legacy = false;
    for (size_t i = 0; i < bo->u.arr.len; i++) {
        AudJson *o = bo->u.arr.items[i];
        if (strcmp(aud_jobj_str(o, "path", ""), "legacy_math.c") == 0) {
            AudJson *wi = aud_jobj_get(o, "weighted_invariants");
            AudJson *nv = aud_jobj_get(o, "novelty_vs_head");
            assert(wi && wi->kind == AUD_JSON_DBL && wi->u.dval >= 6.0);
            assert(nv && nv->kind == AUD_JSON_DBL && nv->u.dval > 0.3);
            found_legacy = true;
        }
    }
    assert(found_legacy);

    aud_jfree(res);
    free(repo);
    printf("  [PASS] mdl_history\n");
}

static void test_scan(const char *tmp) {
    /* Minimal valid WASM (0 imports, 1 empty export): magic+ver + empty export sec(7) count=1 "f" func 0 */
    static const uint8_t WASM_CLEAN[] = {
        0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
        0x07, 0x05, 0x01, 0x01, 'f', 0x00, 0x00
    };
    /* WASM with 1 host import ("e"."h" func 0) */
    static const uint8_t WASM_IMP[] = {
        0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00,
        0x02, 0x07, 0x01, 0x01, 'e', 0x01, 'h', 0x00, 0x00
    };

    char *r_ok = aud_path_join(tmp, "scan_ok");
    must_write(r_ok, "core/good_ring0.h", "#ifndef G_H\n#define G_H\n#include <stdint.h>\n#endif\n");
    must_write(r_ok, "core/good_ring0.c", "#include \"good_ring0.h\"\nint ok_fn(int x) { return x; }\n");
    must_write(r_ok, "Spec.lean", "theorem trivial_ok : True := by trivial\n");
    must_write_bin(r_ok, "ok.wasm", WASM_CLEAN, sizeof(WASM_CLEAN));

    AudFactBase *fb_ok = aud_extract_repo_facts(r_ok, true, true);
    AudProverResult *pr_ok = aud_run_static_proofs(fb_ok);
    assert(pr_ok->nproofs == 6);
    assert(pr_ok->violated == 0);
    assert(strcmp(find_proof(pr_ok, "DL-INCLUDE-ACYCLIC")->status, "PROVED") == 0);
    assert(strcmp(find_proof(pr_ok, "DL-CORE-ISOLATION")->status, "PROVED") == 0);
    assert(strcmp(find_proof(pr_ok, "DL-LEAN-AXIOM-SOUNDNESS")->status, "PROVED") == 0);
    assert(strcmp(find_proof(pr_ok, "DL-WASM-FREESTANDING")->status, "PROVED") == 0);
    aud_prover_result_free(pr_ok);
    aud_fact_base_free(fb_ok);
    free(r_ok);

    char *r_bad = aud_path_join(tmp, "scan_bad");
    must_write(r_bad, "a.h", "#include \"b.h\"\n");
    must_write(r_bad, "b.h", "#include \"a.h\"\n");
    must_write(r_bad, "core/bad_ring0.c", "#include <stdio.h>\nint f(void) { return 0; }\n");
    must_write(r_bad, "Bad.lean", "theorem hole : 1 = 2 := by sorry\n");
    must_write_bin(r_bad, "bad.wasm", WASM_IMP, sizeof(WASM_IMP));

    AudFactBase *fb_bad = aud_extract_repo_facts(r_bad, true, true);
    AudProverResult *pr_bad = aud_run_static_proofs(fb_bad);
    assert(strcmp(find_proof(pr_bad, "DL-INCLUDE-ACYCLIC")->status, "VIOLATION") == 0);
    assert(strcmp(find_proof(pr_bad, "DL-CORE-ISOLATION")->status, "VIOLATION") == 0);
    assert(strcmp(find_proof(pr_bad, "DL-LEAN-AXIOM-SOUNDNESS")->status, "VIOLATION") == 0);
    assert(strcmp(find_proof(pr_bad, "DL-WASM-FREESTANDING")->status, "VIOLATION") == 0);
    aud_prover_result_free(pr_bad);
    aud_fact_base_free(fb_bad);
    free(r_bad);

    /* Lean `admit` detection + JS/TS relative import cycle */
    char *r_admit = aud_path_join(tmp, "scan_admit");
    must_write(r_admit, "Admit.lean", "theorem hole : True := by admit\n");
    AudFactBase *fb_adm = aud_extract_repo_facts(r_admit, false, true);
    AudProverResult *pr_adm = aud_run_static_proofs(fb_adm);
    assert(strcmp(find_proof(pr_adm, "DL-LEAN-AXIOM-SOUNDNESS")->status, "VIOLATION") == 0);
    aud_prover_result_free(pr_adm);
    aud_fact_base_free(fb_adm);
    free(r_admit);

    char *r_js_type = aud_path_join(tmp, "scan_js_type_cycle");
    must_write(r_js_type, "i18n.ts", "import type { Locale } from './types';\nexport type Msg = Locale;\n");
    must_write(r_js_type, "types.ts", "import type { Msg } from './i18n';\nexport type Locale = 'en' | Msg;\n");
    AudFactBase *fb_jst = aud_extract_repo_facts(r_js_type, false, true);
    AudProverResult *pr_jst = aud_run_static_proofs(fb_jst);
    assert(strcmp(find_proof(pr_jst, "DL-INCLUDE-ACYCLIC")->status, "VIOLATION") != 0);
    aud_prover_result_free(pr_jst);
    aud_fact_base_free(fb_jst);
    free(r_js_type);

    char *r_js = aud_path_join(tmp, "scan_js_cycle");
    must_write(r_js, "a.ts", "import { b } from './b.js';\nexport const a = b + 1;\n");
    must_write(r_js, "b.ts", "import { a } from './a';\nexport const b = a + 1;\n");
    AudFactBase *fb_js = aud_extract_repo_facts(r_js, false, true);
    AudProverResult *pr_js = aud_run_static_proofs(fb_js);
    assert(strcmp(find_proof(pr_js, "DL-INCLUDE-ACYCLIC")->status, "VIOLATION") == 0);
    aud_prover_result_free(pr_js);
    aud_fact_base_free(fb_js);
    free(r_js);

    printf("  [PASS] scan\n");
}

static void test_cli(const char *tmp) {
    AudStr out, err;
    int rc = -1;
    const char *v_argv[] = {"./build/auditor", "--version", NULL};
    assert(aud_exec(v_argv, NULL, &out, &err, &rc) && rc == 0);
    assert(strstr(out.data, "auditor 4.1.0") != NULL);
    aud_sb_free(&out); aud_sb_free(&err);

    const char *s_argv[] = {"./build/auditor", "scan", "-C", ".", "--strict", NULL};
    assert(aud_exec(s_argv, NULL, &out, &err, &rc) && rc == 0);
    assert(strstr(out.data, "violated=0") != NULL);
    aud_sb_free(&out); aud_sb_free(&err);

    /* scan --bugs enables --check-nsw by default; --no-check-nsw opts out */
    char *nsw_dir = aud_path_join(tmp, "cli_nsw_default");
    must_write(nsw_dir, "nsw.c", "int nsw_hit(int x) { return x + 1; }\n");
    const char *sn_def[] = {"./build/auditor", "scan", "-C", nsw_dir, "--bugs", "--strict", NULL};
    assert(aud_exec(sn_def, NULL, &out, &err, &rc) && rc == 1);
    assert(strstr(out.data, "bugs=1") != NULL);
    aud_sb_free(&out); aud_sb_free(&err);

    const char *sn_off[] = {"./build/auditor", "scan", "-C", nsw_dir, "--bugs", "--no-check-nsw", "--strict", NULL};
    assert(aud_exec(sn_off, NULL, &out, &err, &rc) && rc == 0);
    assert(strstr(out.data, "bugs=0") != NULL);
    aud_sb_free(&out); aud_sb_free(&err);
    free(nsw_dir);

    /* fleet --mdl --with-intra --strict catches intra-repo clones and passes when clean */
    char *fl_bad = aud_path_join(tmp, "cli_fleet_bad");
    const char *c_a =
        "int compute_alpha_kernel(int *dst, const int *src, int n, int bias) {\n"
        "    int acc = bias;\n"
        "    for (int i = 0; i < n; i++) {\n"
        "        int val = src[i];\n"
        "        if (val > 0) { acc += val * 3; dst[i] = val + bias; }\n"
        "        else { acc -= val; dst[i] = bias - val; }\n"
        "    }\n"
        "    if (acc > 1000) { acc = 1000; }\n"
        "    if (acc < -1000) { acc = -1000; }\n"
        "    return acc;\n"
        "}\n";
    const char *c_b =
        "int evaluate_beta_kernel(int *out_buf, const int *in_buf, int len, int offset) {\n"
        "    int sum = offset;\n"
        "    for (int k = 0; k < len; k++) {\n"
        "        int elem = in_buf[k];\n"
        "        if (elem > 0) { sum += elem * 3; out_buf[k] = elem + offset; }\n"
        "        else { sum -= elem; out_buf[k] = offset - elem; }\n"
        "    }\n"
        "    if (sum > 1000) { sum = 1000; }\n"
        "    if (sum < -1000) { sum = -1000; }\n"
        "    return sum;\n"
        "}\n";
    must_write(fl_bad, "repo_one/a.c", c_a);
    must_write(fl_bad, "repo_one/b.c", c_b);
    const char *fb_argv[] = {"./build/auditor", "fleet", "--root", fl_bad, "--mdl", "--with-intra", "--strict", NULL};
    assert(aud_exec(fb_argv, NULL, &out, &err, &rc) && rc == 1);
    assert(strstr(out.data, "dups=1") != NULL && strstr(out.data, "[DUP]") != NULL);
    aud_sb_free(&out); aud_sb_free(&err);
    free(fl_bad);

    char *fl_ok = aud_path_join(tmp, "cli_fleet_ok");
    must_write(fl_ok, "repo_one/a.c", c_a);
    must_write(fl_ok, "repo_one/other.c", "unsigned mix_u(unsigned x) { return (x ^ 0x5Au) * 17u + 3u; }\n");
    const char *fo_argv[] = {"./build/auditor", "fleet", "--root", fl_ok, "--mdl", "--with-intra", "--strict", NULL};
    assert(aud_exec(fo_argv, NULL, &out, &err, &rc) && rc == 0);
    assert(strstr(out.data, "dups=0") != NULL);
    aud_sb_free(&out); aud_sb_free(&err);
    free(fl_ok);

    const char *w_argv[] = {"./build/auditor", "wasm", "--help", NULL};
    assert(aud_exec(w_argv, NULL, &out, &err, &rc) && rc == 0);
    assert(strstr(out.data, "auditor wasm") != NULL);
    aud_sb_free(&out); aud_sb_free(&err);

    const char *p_argv[] = {"./build/auditor", "phase", "--help", NULL};
    assert(aud_exec(p_argv, NULL, &out, &err, &rc) && rc == 0);
    assert(strstr(out.data, "auditor phase") != NULL);
    aud_sb_free(&out); aud_sb_free(&err);

    const char *old_argv[] = {"./build/auditor", "flow", ".", NULL};
    assert(aud_exec(old_argv, NULL, &out, &err, &rc) && rc == 2);
    aud_sb_free(&out); aud_sb_free(&err);

    printf("  [PASS] cli\n");
}

static void test_phase_transition(void) {
    /* 1. Ablation control: pure F2 XOR/shift (MC=0) vs nonlinear Ascon-like AND/S-Box (MC>=1) */
    const char *linear_src =
        "#include <stdint.h>\n"
        "uint64_t linear_f2(uint64_t a, uint64_t b, uint64_t c) {\n"
        "    uint64_t x = a ^ b;\n"
        "    x = x ^ c;\n"
        "    x = x ^ (a >> 7);\n"
        "    x = x ^ (b << 13);\n"
        "    return x ^ (c >> 3);\n"
        "}\n";
    const char *nonlinear_src =
        "#include <stdint.h>\n"
        "uint64_t ascon_sbox_nl(uint64_t x0, uint64_t x1, uint64_t x2, uint64_t x3, uint64_t x4) {\n"
        "    uint64_t t0 = (~x0) & x1;\n"
        "    uint64_t t1 = (~x1) & x2;\n"
        "    uint64_t t2 = (~x2) & x3;\n"
        "    uint64_t t3 = (~x3) & x4;\n"
        "    uint64_t t4 = (~x4) & x0;\n"
        "    uint64_t m0 = (t0 | t2) & (t1 | t3);\n"
        "    uint64_t m1 = (t3 & t4) | (x0 * x2);\n"
        "    uint64_t m2 = (m0 & m1) | (x1 * x3);\n"
        "    uint64_t m3 = (m1 & x4) | (m2 & x0);\n"
        "    return m0 | m1 | m2 | m3;\n"
        "}\n";

    const char *mask_src =
        "#include <stdint.h>\n"
        "uint64_t mask_only(uint64_t x) {\n"
        "    return ((x & 0xFFu) ^ (x >> 3)) & 0xFFFFu;\n"
        "}\n";
    const char *xorshift_src =
        "#include <stdint.h>\n"
        "uint64_t xorshift64_f2(uint64_t x) {\n"
        "    x ^= x << 13;\n"
        "    x ^= x >> 7;\n"
        "    x ^= x << 17;\n"
        "    return x;\n"
        "}\n";
    const char *carry_src =
        "#include <stdint.h>\n"
        "uint64_t time_ms_carry(uint64_t s, uint64_t ns) {\n"
        "    return s * 1000u + ns / 1000000u;\n"
        "}\n";

    AudJson *jl = aud_phase_analyze_buf(linear_src, "linear_affine.c", 100u);
    AudJson *jm = aud_phase_analyze_buf(mask_src, "mask_only.c", 100u);
    AudJson *jx = aud_phase_analyze_buf(xorshift_src, "xorshift64_f2.c", 100u);
    AudJson *jc = aud_phase_analyze_buf(carry_src, "time_ms_carry.c", 100u);
    AudJson *jn = aud_phase_analyze_buf(nonlinear_src, "ascon_sbox_nl.c", 100u);
    assert(jl != NULL && jm != NULL && jx != NULL && jc != NULL && jn != NULL);
    assert(aud_jobj_int(jl, "llvm_compiled", 0) == 1);
    assert(aud_jobj_int(jm, "llvm_compiled", 0) == 1);
    assert(aud_jobj_int(jx, "llvm_compiled", 0) == 1);
    assert(aud_jobj_int(jc, "llvm_compiled", 0) == 1);
    assert(aud_jobj_int(jn, "llvm_compiled", 0) == 1);

    AudJson *jml = aud_jobj_get(jl, "mu");
    AudJson *jmm = aud_jobj_get(jm, "mu");
    AudJson *jmx = aud_jobj_get(jx, "mu");
    AudJson *jmac = aud_jobj_get(jc, "mu_alg");
    AudJson *jmn = aud_jobj_get(jn, "mu");
    assert(jml && jml->kind == AUD_JSON_DBL);
    assert(jmm && jmm->kind == AUD_JSON_DBL);
    assert(jmx && jmx->kind == AUD_JSON_DBL);
    assert(jmac && jmac->kind == AUD_JSON_DBL);
    assert(jmn && jmn->kind == AUD_JSON_DBL);
    double mu_lin = jml->u.dval;
    double mu_mask = jmm->u.dval;
    double mu_xs = jmx->u.dval;
    double mu_alg_carry = jmac->u.dval;
    double mu_nl = jmn->u.dval;
    assert(mu_lin < 0.10);
    assert(mu_mask == 0.0);
    assert(mu_xs == 0.0);
    assert(aud_jobj_int(jm, "mask_ops", 0) > 0);
    assert(aud_jobj_int(jm, "z3_conflicts", 0) == 0);
    assert(aud_jobj_int(jx, "gauss_solved", 0) == 1);
    assert(aud_jobj_int(jx, "alg_conflicts", 0) == 0);
    assert(aud_jobj_int(jx, "z3_conflicts", 0) > 0);
    assert(aud_jobj_int(jc, "alg_nl_ops", 0) >= 2);
    assert(mu_alg_carry > 0.0);
    assert(mu_nl > mu_lin);
    assert(mu_nl >= 0.30);

    const char *cl = aud_jobj_str(jl, "phase_class", "");
    const char *cm = aud_jobj_str(jm, "phase_class", "");
    const char *cx = aud_jobj_str(jx, "phase_class", "");
    const char *cc = aud_jobj_str(jc, "phase_class", "");
    const char *cn = aud_jobj_str(jn, "phase_class", "");
    assert(strcmp(cl, "LINEAR_POD") == 0);
    assert(strcmp(cm, "LINEAR_POD") == 0);
    assert(strcmp(cx, "LINEAR_POD") == 0);
    assert(strcmp(cc, "LINEAR_POD") != 0);
    assert(strcmp(cn, "NONLINEAR_NP") == 0);
    assert(strcmp(cl, cn) != 0);
    aud_jfree(jl);
    aud_jfree(jm);
    aud_jfree(jx);
    aud_jfree(jc);
    aud_jfree(jn);

    /* 2. Synthetic H^1 != 0 frustrated 3-cycle plant: locally SAT, globally UNSAT */
    AudJson *h1 = aud_phase_check_h1_cycle3(200u);
    assert(h1 != NULL);
    assert(aud_jobj_int(h1, "local_edges", 0) == 3);
    assert(aud_jobj_int(h1, "local_sat_count", 0) == 3);
    assert(strcmp(aud_jobj_str(h1, "global_status", ""), "UNSAT") == 0);
    assert(aud_jobj_bool(h1, "h1_obstructed", false) == true);
    aud_jfree(h1);

    printf("  [PASS] phase_transition\n");
}

static void test_mcp(void) {
    /* 1. initialize */
    char *r_init = aud_mcp_handle_line(
        "{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"initialize\",\"params\":{\"protocolVersion\":\"2024-11-05\"}}");
    assert(r_init != NULL);
    AudJson *ji = aud_json_parse(r_init);
    free(r_init);
    assert(ji != NULL);
    AudJson *res = aud_jobj_get(ji, "result");
    assert(res && res->kind == AUD_JSON_OBJ);
    assert(aud_jobj_get(res, "capabilities") != NULL);
    AudJson *sinfo = aud_jobj_get(res, "serverInfo");
    assert(sinfo && strcmp(aud_jobj_str(sinfo, "name", ""), "auditor") == 0);
    aud_jfree(ji);

    /* 2. notifications/initialized -> NULL (no reply) */
    char *r_notif = aud_mcp_handle_line(
        "{\"jsonrpc\":\"2.0\",\"method\":\"notifications/initialized\"}");
    assert(r_notif == NULL);

    /* 3. tools/list -> 5 tools */
    char *r_list = aud_mcp_handle_line(
        "{\"jsonrpc\":\"2.0\",\"id\":2,\"method\":\"tools/list\"}");
    assert(r_list != NULL);
    AudJson *jl = aud_json_parse(r_list);
    free(r_list);
    assert(jl != NULL);
    AudJson *lres = aud_jobj_get(jl, "result");
    AudJson *tools = lres ? aud_jobj_get(lres, "tools") : NULL;
    assert(tools && tools->kind == AUD_JSON_ARR && tools->u.arr.len == 5u);
    aud_jfree(jl);

    /* 4. tools/call auditor_phase_snippet on xorshift64_f2 */
    char *r_ph = aud_mcp_handle_line(
        "{\"jsonrpc\":\"2.0\",\"id\":3,\"method\":\"tools/call\",\"params\":{"
        "\"name\":\"auditor_phase_snippet\",\"arguments\":{"
        "\"src\":\"#include <stdint.h>\\nuint64_t xorshift64_f2(uint64_t x){x^=x<<13;x^=x>>7;x^=x<<17;return x;}\\n\","
        "\"name\":\"xs.c\"}}}");
    assert(r_ph != NULL);
    AudJson *jp = aud_json_parse(r_ph);
    free(r_ph);
    assert(jp != NULL);
    AudJson *pres = aud_jobj_get(jp, "result");
    assert(pres && !aud_jobj_bool(pres, "isError", true));
    AudJson *pcont = aud_jobj_get(pres, "content");
    assert(pcont && pcont->kind == AUD_JSON_ARR && pcont->u.arr.len == 1u);
    const char *ptxt = aud_jobj_str(pcont->u.arr.items[0], "text", "");
    AudJson *pobj = aud_json_parse(ptxt);
    assert(pobj != NULL);
    assert(aud_jobj_int(pobj, "gauss_solved", 0) == 1);
    assert(aud_jobj_int(pobj, "alg_conflicts", -1) == 0);
    assert(strcmp(aud_jobj_str(pobj, "provenance", ""), "f2_gauss_exact") == 0);
    assert(strcmp(aud_jobj_str(pobj, "phase_class", ""), "LINEAR_POD") == 0);
    aud_jfree(pobj);
    aud_jfree(jp);

    /* 5. tools/call auditor_h1_probe */
    char *r_h1 = aud_mcp_handle_line(
        "{\"jsonrpc\":\"2.0\",\"id\":4,\"method\":\"tools/call\",\"params\":{\"name\":\"auditor_h1_probe\",\"arguments\":{}}}");
    assert(r_h1 != NULL);
    AudJson *jh = aud_json_parse(r_h1);
    free(r_h1);
    assert(jh != NULL);
    AudJson *hcont = aud_jobj_get(aud_jobj_get(jh, "result"), "content");
    AudJson *hobj = aud_json_parse(aud_jobj_str(hcont->u.arr.items[0], "text", ""));
    assert(hobj && aud_jobj_bool(hobj, "h1_obstructed", false) == true);
    aud_jfree(hobj);
    aud_jfree(jh);

    /* 6. tools/call auditor_bug_check pagination contract */
    char *r_bug = aud_mcp_handle_line(
        "{\"jsonrpc\":\"2.0\",\"id\":5,\"method\":\"tools/call\",\"params\":{"
        "\"name\":\"auditor_bug_check\",\"arguments\":{\"path\":\"csrc\",\"limit\":2,\"offset\":0}}}");
    assert(r_bug != NULL);
    AudJson *jb = aud_json_parse(r_bug);
    free(r_bug);
    assert(jb != NULL);
    AudJson *bcont = aud_jobj_get(aud_jobj_get(jb, "result"), "content");
    AudJson *bobj = aud_json_parse(aud_jobj_str(bcont->u.arr.items[0], "text", ""));
    assert(bobj != NULL);
    assert(aud_jobj_int(bobj, "offset", -1) == 0);
    assert(aud_jobj_int(bobj, "limit", -1) == 2);
    assert(aud_jobj_get(bobj, "total") != NULL);
    assert(aud_jobj_get(bobj, "has_more") != NULL);
    aud_jfree(bobj);
    aud_jfree(jb);

    /* 7. unknown method -> JSON-RPC -32601 */
    char *r_unk = aud_mcp_handle_line("{\"jsonrpc\":\"2.0\",\"id\":6,\"method\":\"no/such\"}");
    assert(r_unk != NULL);
    AudJson *ju = aud_json_parse(r_unk);
    free(r_unk);
    assert(ju != NULL);
    AudJson *uerr = aud_jobj_get(ju, "error");
    assert(uerr && aud_jobj_int(uerr, "code", 0) == -32601);
    aud_jfree(ju);

    printf("  [PASS] mcp\n");
}

static void test_lean(const char *tmp) {
    /* 1. Clean pure-Init file with forbidden tokens inside nested block comments, line comments, strings, and ident substrings */
    const char *clean_src =
        "/- Outer comment mentioning import sorry axiom native_decide set_option\n"
        "   /- Nested comment with import sorry axiom -/\n"
        "   Still inside outer comment: set_option native_decide\n"
        "-/\n"
        "-- Line comment: import Foo sorry axiom native_decide set_option\n"
        "namespace CleanDemo\n"
        "def quoteChar : Char := '\"'\n"
        "def dashChar : Char := '-'\n"
        "def slashChar : Char := '/'\n"
        "def note : String := \"import sorry axiom native_decide set_option\"\n"
        "def no_sorry : Nat := 0\n"
        "def axiom_free : Nat := 1\n"
        "def my_set_option : Nat := 2\n"
        "def not_native_decide : Nat := 3\n"
        "def escapedLine : String := \"hello\\\nworld\"\n"
        "theorem zero_sorry : no_sorry = 0 := rfl\n"
        "lemma ok_lemma : axiom_free = 1 := rfl\n"
        "end CleanDemo\n";
    AudLeanOpts strict_opts = { .pure_init = true, .no_olean = true, .forbid = NULL, .deny_patterns = NULL };
    AudJson *r_clean = aud_lean_audit_buf(clean_src, "Clean.lean", false, &strict_opts);
    assert(r_clean && aud_jobj_bool(r_clean, "ok", false));
    assert(aud_jobj_int(r_clean, "violation_count", -1) == 0);
    assert(aud_jobj_int(r_clean, "theorem_count", -1) == 2);
    aud_jfree(r_clean);

    /* 2. Real violations in code: import, sorry, axiom, native_decide, set_option */
    const char *bad_src =
        "import Init.Data.Nat\n"
        "set_option maxHeartbeats 0\n"
        "axiom bad_ax : False\n"
        "theorem t1 : True := by sorry\n"
        "theorem t2 : 1 = 1 := by native_decide\n";
    AudJson *r_bad = aud_lean_audit_buf(bad_src, "Bad.lean", false, &strict_opts);
    assert(r_bad && !aud_jobj_bool(r_bad, "ok", true));
    assert(aud_jobj_int(r_bad, "violation_count", -1) == 5);
    AudJson *fnds = aud_jobj_get(r_bad, "findings");
    assert(json_arr_has_str_field(fnds, "rule", "import"));
    assert(json_arr_has_str_field(fnds, "rule", "set_option"));
    assert(json_arr_has_str_field(fnds, "rule", "axiom"));
    assert(json_arr_has_str_field(fnds, "rule", "sorry"));
    assert(json_arr_has_str_field(fnds, "rule", "native_decide"));
    aud_jfree(r_bad);

    /* 3. Without --pure-init, import is allowed (other forbidden tokens still caught) */
    const char *imp_only = "import Std\ntheorem ok : True := trivial\n";
    AudLeanOpts non_pure = { .pure_init = false, .no_olean = false, .forbid = NULL, .deny_patterns = NULL };
    AudJson *r_imp_ok = aud_lean_audit_buf(imp_only, "Imp.lean", false, &non_pure);
    assert(r_imp_ok && aud_jobj_bool(r_imp_ok, "ok", false));
    aud_jfree(r_imp_ok);
    AudJson *r_imp_fail = aud_lean_audit_buf(imp_only, "Imp.lean", false, &strict_opts);
    assert(r_imp_fail && !aud_jobj_bool(r_imp_fail, "ok", true));
    aud_jfree(r_imp_fail);

    /* 4. Comment lexer edge cases: `--` inside block comment must still close at `-/`;
          `/-` inside `--` line comment must NOT open a block comment. */
    const char *edge1 = "/- comment -- -/\ntheorem bad : True := by sorry\n";
    AudJson *r_e1 = aud_lean_audit_buf(edge1, "Edge1.lean", false, &strict_opts);
    assert(r_e1 && !aud_jobj_bool(r_e1, "ok", true));
    assert(aud_jobj_int(aud_jobj_get(r_e1, "findings")->u.arr.items[0], "line", 0) == 2);
    aud_jfree(r_e1);

    const char *edge2 = "-- line comment with /-\ntheorem bad : True := by sorry\n";
    AudJson *r_e2 = aud_lean_audit_buf(edge2, "Edge2.lean", false, &strict_opts);
    assert(r_e2 && !aud_jobj_bool(r_e2, "ok", true));
    assert(aud_jobj_int(aud_jobj_get(r_e2, "findings")->u.arr.items[0], "line", 0) == 2);
    aud_jfree(r_e2);

    /* 5. Escaped newline inside string literal preserves exact line number */
    const char *edge3 = "def s : String := \"a\\\nb\"\ntheorem bad : True := by sorry\n";
    AudJson *r_e3 = aud_lean_audit_buf(edge3, "Edge3.lean", false, &strict_opts);
    assert(r_e3 && !aud_jobj_bool(r_e3, "ok", true));
    assert(aud_jobj_int(aud_jobj_get(r_e3, "findings")->u.arr.items[0], "line", 0) == 3);
    aud_jfree(r_e3);

    /* 6. Unclosed block comment is flagged */
    const char *edge4 = "/- unclosed\ntheorem ok : True := trivial\n";
    AudJson *r_e4 = aud_lean_audit_buf(edge4, "Edge4.lean", false, &strict_opts);
    assert(r_e4 && !aud_jobj_bool(r_e4, "ok", true));
    assert(json_arr_has_str_field(aud_jobj_get(r_e4, "findings"), "rule", "unclosed_comment"));
    aud_jfree(r_e4);

    /* 7. Sibling .olean detection via --no-olean */
    char *ldir = aud_path_join(tmp, "lean_suite");
    must_write(ldir, "Clean.lean", clean_src);
    char *clean_path = aud_path_join(ldir, "Clean.lean");
    AudStrVec lpaths; aud_sv_init(&lpaths); aud_sv_push(&lpaths, clean_path);
    AudJson *r_no_ol = aud_lean_run(&lpaths, &strict_opts);
    assert(r_no_ol && aud_jobj_bool(r_no_ol, "ok", false));
    aud_jfree(r_no_ol);

    must_write(ldir, "Clean.olean", "dummy-olean");
    AudJson *r_has_ol = aud_lean_run(&lpaths, &strict_opts);
    assert(r_has_ol && !aud_jobj_bool(r_has_ol, "ok", true));
    AudJson *ol_file = aud_jobj_get(r_has_ol, "files")->u.arr.items[0];
    assert(aud_jobj_bool(ol_file, "olean_found", false));
    assert(json_arr_has_str_field(aud_jobj_get(ol_file, "findings"), "rule", "olean"));
    aud_jfree(r_has_ol);

    /* 8. --forbid substring scan checks FULL file (including comments & strings) + --deny-pattern regex */
    const char *hyg_src =
        "-- path: /fake/local/home/demo\n"
        "def tag : String := \"TOKEN_BETA\"\n"
        "def val : Nat := 42\n";
    AudStrVec forbid, deny;
    aud_sv_init(&forbid);
    aud_sv_init(&deny);
    aud_sv_push(&forbid, "/fake/local/home");
    aud_sv_push(&forbid, "TOKEN_BETA");
    aud_sv_push(&deny, "TOKEN_[A-Z]+");
    AudLeanOpts hyg_opts = { .pure_init = true, .no_olean = false, .forbid = &forbid, .deny_patterns = &deny };
    AudJson *r_hyg = aud_lean_audit_buf(hyg_src, "Hyg.lean", false, &hyg_opts);
    assert(r_hyg && !aud_jobj_bool(r_hyg, "ok", true));
    assert(aud_jobj_int(r_hyg, "violation_count", -1) == 3);
    assert(json_arr_has_str_field(aud_jobj_get(r_hyg, "findings"), "rule", "forbid"));
    assert(json_arr_has_str_field(aud_jobj_get(r_hyg, "findings"), "rule", "deny_pattern"));
    aud_jfree(r_hyg);
    aud_sv_free(&forbid);
    aud_sv_free(&deny);

    /* 9. CLI end-to-end tests: clean pass, --no-olean fail, --forbid csv fail, --json output, directory scan */
    must_write(ldir, "sub/OkOnly.lean", "theorem ok_only : True := trivial\n");
    char *sub_dir = aud_path_join(ldir, "sub");
    char *ok_only = aud_path_join(ldir, "sub/OkOnly.lean");
    must_write(ldir, "HygieneBad.lean", "-- secret: ALPHA_BAN\ndef x := 1\n");
    char *hyg_bad = aud_path_join(ldir, "HygieneBad.lean");

    AudStr out, err;
    int rc = -1;
    const char *cli_ok[] = {"./build/auditor", "lean", sub_dir, "--pure-init", "--no-olean", "--strict", "--json", NULL};
    assert(aud_exec(cli_ok, NULL, &out, &err, &rc) && rc == 0);
    AudJson *cli_j = aud_json_parse(out.data);
    assert(cli_j && aud_jobj_bool(cli_j, "ok", false) && aud_jobj_int(cli_j, "files_audited", 0) == 1);
    aud_jfree(cli_j);
    aud_sb_free(&out); aud_sb_free(&err);

    const char *cli_ol[] = {"./build/auditor", "lean", clean_path, "--pure-init", "--no-olean", "--strict", NULL};
    assert(aud_exec(cli_ol, NULL, &out, &err, &rc) && rc == 1);
    aud_sb_free(&out); aud_sb_free(&err);

    const char *cli_fb[] = {"./build/auditor", "lean", hyg_bad, "--forbid", " UNUSED_PAT , ALPHA_BAN ", "--strict", NULL};
    assert(aud_exec(cli_fb, NULL, &out, &err, &rc) && rc == 1);
    aud_sb_free(&out); aud_sb_free(&err);

    const char *cli_fb_ok[] = {"./build/auditor", "lean", ok_only, "--forbid", "UNUSED_PAT,ALPHA_BAN", "--strict", NULL};
    assert(aud_exec(cli_fb_ok, NULL, &out, &err, &rc) && rc == 0);
    aud_sb_free(&out); aud_sb_free(&err);

    const char *cli_help[] = {"./build/auditor", "lean", "--help", NULL};
    assert(aud_exec(cli_help, NULL, &out, &err, &rc) && rc == 0);
    aud_sb_free(&out); aud_sb_free(&err);

    free(hyg_bad);
    free(ok_only);
    free(sub_dir);
    aud_sv_free(&lpaths);
    free(clean_path);
    free(ldir);

    printf("  [PASS] lean\n");
}

static void test_refine(const char *tmp) {
    char *rdir = aud_path_join(tmp, "refine_test");
    aud_mkdir_p(rdir);

    const char *c_src =
        "#include <limits.h>\n"
        "#include <stdint.h>\n"
        "\n"
        "int32_t q16_add_sat(int32_t a, int32_t b) {\n"
        "    int64_t s = (int64_t)a + (int64_t)b;\n"
        "    if (s > 0x7FFFFFFFLL) return 0x7FFFFFFF;\n"
        "    if (s < -0x80000000LL) return (int32_t)(-0x80000000LL);\n"
        "    return (int32_t)s;\n"
        "}\n"
        "\n"
        "int32_t q16_sub_sat(int32_t a, int32_t b) {\n"
        "    int64_t s = (int64_t)a - (int64_t)b;\n"
        "    if (s > 0x7FFFFFFFLL) return 0x7FFFFFFF;\n"
        "    if (s < -0x80000000LL) return (int32_t)(-0x80000000LL);\n"
        "    return (int32_t)s;\n"
        "}\n"
        "\n"
        "int64_t ct_min_i64(int64_t a, int64_t b) {\n"
        "    return a < b ? a : b;\n"
        "}\n"
        "\n"
        "uint64_t ct_max_u64(uint64_t a, uint64_t b) {\n"
        "    return a > b ? a : b;\n"
        "}\n"
        "\n"
        "int32_t ct_abs_sat_i32(int32_t x) {\n"
        "    return x < 0 ? (x == INT32_MIN ? INT32_MAX : -x) : x;\n"
        "}\n"
        "\n"
        "uint64_t add_carry_u64(uint64_t a, uint64_t b, uint64_t cin) {\n"
        "    uint64_t s1 = a + b;\n"
        "    uint64_t c1 = (s1 < a) ? 1ULL : 0ULL;\n"
        "    uint64_t s2 = s1 + cin;\n"
        "    uint64_t c2 = (s2 < s1) ? 1ULL : 0ULL;\n"
        "    return c1 | c2;\n"
        "}\n"
        "\n"
        "uint64_t div_safe_u64(uint64_t a, uint64_t b) {\n"
        "    return a / b;\n"
        "}\n"
        "\n"
        "uint64_t popcount_loop_u8(uint64_t x) {\n"
        "    uint64_t m = x & 0xFFULL;\n"
        "    uint64_t cnt = 0;\n"
        "    for (int i = 0; i < 8; i++) {\n"
        "        cnt += (m >> i) & 1ULL;\n"
        "    }\n"
        "    return cnt;\n"
        "}\n"
        "\n"
        "int32_t q16_add_sat_buggy(int32_t a, int32_t b) {\n"
        "    int64_t s = (int64_t)a + (int64_t)b;\n"
        "    if (s > 0x7FFFFFFELL) return 0x7FFFFFFE;\n"
        "    if (s < -0x80000000LL) return (int32_t)(-0x80000000LL);\n"
        "    return (int32_t)s;\n"
        "}\n"
        "\n"
        "uint64_t abs_u64_postfix(int32_t x) {\n"
        "    return (uint64_t)(x < 0 ? (0U - (uint32_t)x) : (uint32_t)x);\n"
        "}\n"
        "\n"
        "uint64_t mul_u64_hi(uint64_t a, uint64_t b) {\n"
        "    __extension__ typedef unsigned __int128 u128_t;\n"
        "    return (uint64_t)(((u128_t)a * (u128_t)b) >> 64U);\n"
        "}\n"
        "\n"
        "uint32_t cfmm_check_inv(uint64_t x0, uint64_t y0, uint64_t x1, uint64_t y1) {\n"
        "    __extension__ typedef unsigned __int128 u128_t;\n"
        "    u128_t k0 = (u128_t)x0 * (u128_t)y0;\n"
        "    u128_t k1 = (u128_t)x1 * (u128_t)y1;\n"
        "    return (k1 >= k0) ? 1U : 0U;\n"
        "}\n";

    const char *lean_src =
        "-- Pure-Init Lean 4 specifications for Ring-0 GPR kernels\n"
        "def q16_add_sat (a b : Int32) : Int32 :=\n"
        "  let s : Int64 := a.toInt64 + b.toInt64\n"
        "  if s > 0x7FFFFFFF then 0x7FFFFFFF\n"
        "  else if s < -0x80000000 then -0x80000000\n"
        "  else s.toInt32\n"
        "\n"
        "def q16_sub_sat (a b : Int32) : Int32 :=\n"
        "  let s : Int64 := a.toInt64 - b.toInt64\n"
        "  if s > 0x7FFFFFFF then 0x7FFFFFFF\n"
        "  else if s < -0x80000000 then -0x80000000\n"
        "  else s.toInt32\n"
        "\n"
        "def ct_min_i64 (a b : Int64) : Int64 :=\n"
        "  if a < b then a else b\n"
        "\n"
        "def ct_max_u64 (a b : UInt64) : UInt64 :=\n"
        "  if a > b then a else b\n"
        "\n"
        "def ct_abs_sat_i32 (x : Int32) : Int32 :=\n"
        "  if x < 0 then\n"
        "    if x == -0x80000000 then 0x7FFFFFFF else -x\n"
        "  else x\n"
        "\n"
        "def add_carry_u64 (a b cin : UInt64) : UInt64 :=\n"
        "  let s1 := a + b\n"
        "  let c1 := if s1 < a then (1 : UInt64) else 0\n"
        "  let s2 := s1 + cin\n"
        "  let c2 := if s2 < s1 then (1 : UInt64) else 0\n"
        "  c1 ||| c2\n"
        "\n"
        "def div_safe_u64 (a b : UInt64) : UInt64 :=\n"
        "  a / b\n"
        "\n"
        "def popcount_loop_u8 (x : UInt64) : UInt64 :=\n"
        "  let b0 := (x >>> 0) &&& 1\n"
        "  let b1 := (x >>> 1) &&& 1\n"
        "  let b2 := (x >>> 2) &&& 1\n"
        "  let b3 := (x >>> 3) &&& 1\n"
        "  let b4 := (x >>> 4) &&& 1\n"
        "  let b5 := (x >>> 5) &&& 1\n"
        "  let b6 := (x >>> 6) &&& 1\n"
        "  let b7 := (x >>> 7) &&& 1\n"
        "  b0 + b1 + b2 + b3 + b4 + b5 + b6 + b7\n"
        "\n"
        "def abs_u64_postfix (x : Int32) : UInt64 :=\n"
        "  (if x < 0 then 0 - x.toUInt32 else x.toUInt32).toUInt64\n"
        "\n"
        "def mul_u64_hi (a b : UInt64) : UInt64 :=\n"
        "  ((BitVec.ofNat 128 a.toNat * BitVec.ofNat 128 b.toNat) >>> 64).toNat.toUInt64\n"
        "\n"
        "def cfmm_check_inv (x0 y0 x1 y1 : UInt64) : UInt32 :=\n"
        "  let k0 : BitVec 128 := BitVec.ofNat 128 x0.toNat * BitVec.ofNat 128 y0.toNat\n"
        "  let k1 : BitVec 128 := BitVec.ofNat 128 x1.toNat * BitVec.ofNat 128 y1.toNat\n"
        "  if k1 >= k0 then 1 else 0\n";

    must_write(rdir, "kernels.c", c_src);
    must_write(rdir, "specs.lean", lean_src);
    char *c_path = aud_path_join(rdir, "kernels.c");
    char *l_path = aud_path_join(rdir, "specs.lean");

    /* 1. Positive proofs (UNSAT / EQUIVALENT) at -O2 */
    static const char *const OK_FNS[] = {
        "q16_add_sat", "q16_sub_sat", "ct_min_i64", "ct_max_u64",
        "ct_abs_sat_i32", "add_carry_u64", "popcount_loop_u8",
        "abs_u64_postfix", "mul_u64_hi", "cfmm_check_inv", NULL
    };
    for (size_t i = 0; OK_FNS[i]; i++) {
        AudRefineOpts opts = {
            .c_path = c_path,
            .fn_name = OK_FNS[i],
            .spec_path = l_path,
            .spec_fn = OK_FNS[i],
            .opt_level = "O2",
            .timeout_ms = 10000u,
            .unroll_bound = 16u
        };
        AudJson *res = aud_refine_run(&opts);
        if (!res || !aud_jobj_bool(res, "ok", false) ||
            strcmp(aud_jobj_str(res, "status", ""), "EQUIVALENT") != 0) {
            fprintf(stderr, "REFINE FAIL for %s: status=%s err=%s\n",
                    OK_FNS[i],
                    res ? aud_jobj_str(res, "status", "?") : "null",
                    res ? aud_jobj_str(res, "error", "?") : "null");
            assert(0);
        }
        aud_jfree(res);
    }

    /* 2. Positive proof at -O1 with --pre precondition */
    AudStrVec pres;
    aud_sv_init(&pres);
    aud_sv_push(&pres, "b != 0");
    AudRefineOpts div_opts = {
        .c_path = c_path,
        .fn_name = "div_safe_u64",
        .spec_path = l_path,
        .spec_fn = "div_safe_u64",
        .opt_level = "O1",
        .preconditions = &pres,
        .timeout_ms = 10000u
    };
    AudJson *r_div = aud_refine_run(&div_opts);
    assert(r_div && aud_jobj_bool(r_div, "ok", false) &&
           strcmp(aud_jobj_str(r_div, "status", ""), "EQUIVALENT") == 0);
    aud_jfree(r_div);
    aud_sv_free(&pres);

    /* 3. Negative proof (SAT / MISMATCH with concrete counterexample) */
    AudRefineOpts bad_opts = {
        .c_path = c_path,
        .fn_name = "q16_add_sat_buggy",
        .spec_path = l_path,
        .spec_fn = "q16_add_sat",
        .opt_level = "O2",
        .timeout_ms = 10000u
    };
    AudJson *r_bad = aud_refine_run(&bad_opts);
    assert(r_bad && !aud_jobj_bool(r_bad, "ok", true));
    assert(strcmp(aud_jobj_str(r_bad, "status", ""), "MISMATCH") == 0);
    AudJson *ce = aud_jobj_get(r_bad, "counterexample");
    assert(ce && ce->kind == AUD_JSON_OBJ);
    assert(aud_jobj_get(ce, "inputs") && aud_jobj_get(ce, "c_ret") && aud_jobj_get(ce, "spec_ret"));
    assert(strcmp(aud_jobj_str(ce, "c_ret", ""), aud_jobj_str(ce, "spec_ret", "")) != 0);
    aud_jfree(r_bad);

    /* 4. CLI end-to-end: positive --strict --json (rc=0) & negative --strict (rc=1 + WITNESS) */
    AudStr out, err;
    int rc = -1;
    const char *cli_ok[] = {
        "./build/auditor", "refine", c_path, "--fn", "q16_add_sat",
        "--spec", l_path, "--opt", "O2", "--strict", "--json", NULL
    };
    assert(aud_exec(cli_ok, NULL, &out, &err, &rc) && rc == 0);
    AudJson *cj = aud_json_parse(out.data);
    assert(cj && aud_jobj_bool(cj, "ok", false) &&
           strcmp(aud_jobj_str(cj, "status", ""), "EQUIVALENT") == 0);
    aud_jfree(cj);
    aud_sb_free(&out); aud_sb_free(&err);

    const char *cli_bad[] = {
        "./build/auditor", "refine", c_path, "--fn", "q16_add_sat_buggy",
        "--spec", l_path, "--spec-fn", "q16_add_sat", "--strict", NULL
    };
    assert(aud_exec(cli_bad, NULL, &out, &err, &rc) && rc == 1);
    assert(strstr(out.data, "MISMATCH") != NULL && strstr(out.data, "[WITNESS]") != NULL);
    aud_sb_free(&out); aud_sb_free(&err);

    free(l_path);
    free(c_path);
    free(rdir);
    printf("  [PASS] refine\n");
}

int main(void) {
    char tmpl[] = "/tmp/aud_test_XXXXXX";
    char *tmp = mkdtemp(tmpl);
    assert(tmp != NULL);

    printf("[AUDITOR v%s C17 TEST SUITE]\n", AUD_VERSION);
    test_sha256();
    test_asm(tmp);
    test_ct();
    test_bug(tmp);
    test_gpu(tmp);
    test_wasm(tmp);
    test_lean(tmp);
    test_refine(tmp);
    test_mdl(tmp);
    test_mdl_history(tmp);
    test_phase_transition();
    test_mcp();
    test_scan(tmp);
    test_cli(tmp);

    rm_rf(tmp);
    printf("AUDITOR_C17_TESTS_PASS (14/14)\n");
    return 0;
}
