#ifndef AUDITOR_H
#define AUDITOR_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef AUD_WASM_FREESTANDING
#include <z3.h>
#endif

#define AUD_VERSION "4.1.0"
#define AUD_MAX_SOURCE_BYTES (512u * 1024u)
#define AUD_MAX_FILES_WALK 25000u

/* ---- Memory helpers (abort on OOM so static null-analysis proves non-null) ---- */
void *aud_xmalloc(size_t sz);
void *aud_xcalloc(size_t n, size_t sz);
void *aud_xrealloc(void *ptr, size_t sz);
#define AUD_APPEND(arr, n, val) ((arr) = aud_xrealloc((arr), ((n) + 1) * sizeof(*(arr))), (arr)[(n)++] = (val))
char *aud_xstrdup(const char *s);
char *aud_xstrndup(const char *s, size_t n);

/* ---- Growable string ---- */
typedef struct {
    char *data;
    size_t len;
    size_t cap;
} AudStr;

void aud_sb_init(AudStr *sb);
void aud_sb_free(AudStr *sb);
char *aud_sb_take(AudStr *sb);
void aud_sb_putc(AudStr *sb, char c);
void aud_sb_putsn(AudStr *sb, const char *s, size_t n);
void aud_sb_puts(AudStr *sb, const char *s);
void aud_sb_printf(AudStr *sb, const char *fmt, ...) __attribute__((format(printf, 2, 3)));
void aud_sb_trim(AudStr *sb);
char *aud_fmt(const char *fmt, ...) __attribute__((format(printf, 1, 2)));

/* ---- String vector ---- */
typedef struct {
    char **items;
    size_t len;
    size_t cap;
} AudStrVec;

void aud_sv_init(AudStrVec *v);
void aud_sv_free(AudStrVec *v);
void aud_sv_clear(AudStrVec *v);
void aud_sv_push(AudStrVec *v, const char *s);
void aud_sv_push_owned(AudStrVec *v, char *s);
void aud_sv_pushf(AudStrVec *v, const char *fmt, ...) __attribute__((format(printf, 2, 3)));
void aud_split_lines(const char *text, AudStrVec *out);
bool aud_sv_contains(const AudStrVec *v, const char *s);
void aud_sv_push_unique(AudStrVec *v, const char *s);
void aud_sv_sort(AudStrVec *v);
void aud_sv_sort_dedup(AudStrVec *v);
char *aud_sv_join(const AudStrVec *v, const char *sep);

/* ---- Pointer vector ---- */
typedef struct {
    void **items;
    size_t len;
    size_t cap;
} AudPtrVec;

void aud_pv_init(AudPtrVec *v);
void aud_pv_free(AudPtrVec *v, void (*dtor)(void *));
void aud_pv_push(AudPtrVec *v, void *p);

/* ---- Open-addressed string hash map ---- */
typedef struct {
    char *key;
    void *val;
    uint64_t hash;
    uint8_t state; /* 0=empty, 1=used, 2=tomb */
} AudMapSlot;

typedef struct {
    AudMapSlot *slots;
    size_t cap;
    size_t len;
    size_t tombs;
} AudMap;

void aud_map_init(AudMap *m);
void aud_map_free(AudMap *m, void (*val_dtor)(void *));
void *aud_map_get(const AudMap *m, const char *key);
bool aud_map_has(const AudMap *m, const char *key);
bool aud_map_set(AudMap *m, const char *key, void *val); /* returns true if newly inserted */
bool aud_map_del(AudMap *m, const char *key);
AudPtrVec *aud_map_bucket(AudMap *m, AudStrVec *keys, const char *key);
void aud_map_free_pv(AudMap *m, void (*item_free)(void *));

/* ---- JSON / TOML unified DOM ---- */
typedef enum {
    AUD_JSON_NULL = 0,
    AUD_JSON_BOOL,
    AUD_JSON_INT,
    AUD_JSON_DBL,
    AUD_JSON_STR,
    AUD_JSON_ARR,
    AUD_JSON_OBJ
} AudJsonKind;

typedef struct AudJson AudJson;

struct AudJson {
    AudJsonKind kind;
    union {
        bool bval;
        int64_t ival;
        double dval;
        char *sval;
        struct {
            AudJson **items;
            size_t len;
            size_t cap;
        } arr;
        struct {
            char **keys;
            AudJson **vals;
            size_t len;
            size_t cap;
        } obj;
    } u;
};

AudJson *aud_jnull(void);
AudJson *aud_jbool(bool b);
AudJson *aud_jint(int64_t v);
AudJson *aud_jdbl(double v);
AudJson *aud_jstr(const char *s);
AudJson *aud_jarr(void);
AudJson *aud_jobj(void);
void aud_jfree(AudJson *j);
AudJson *aud_jclone(const AudJson *j);
void aud_jarr_push(AudJson *arr, AudJson *item);
void aud_jobj_set(AudJson *obj, const char *key, AudJson *val);
void aud_jobj_del(AudJson *obj, const char *key);
AudJson *aud_jobj_get(const AudJson *obj, const char *key);
AudJson *aud_jarr_from_sv(const AudStrVec *v);
AudJson *aud_jpack(const char *spec, ...);
const char *aud_jobj_str(const AudJson *obj, const char *key, const char *def);
int64_t aud_jobj_int(const AudJson *obj, const char *key, int64_t def);
bool aud_jobj_bool(const AudJson *obj, const char *key, bool def);
AudJson *aud_json_parse(const char *text);
char *aud_json_dump(const AudJson *j, bool pretty, bool sort_keys);
AudJson *aud_toml_parse(const char *text);

/* ---- String, Path, File, Process, SHA-256, Threading ---- */
bool aud_starts_with(const char *s, const char *pfx);
bool aud_ends_with(const char *s, const char *sfx);
bool aud_contains_icase(const char *hay, const char *needle);
char *aud_trim_dup(const char *s);
char *aud_str_lower(const char *s);
char *aud_str_upper(const char *s);
size_t aud_line_at_offset(const char *s, size_t off);
bool aud_fnmatch(const char *pat, const char *str);
#ifndef AUD_WASM_FREESTANDING
bool aud_re_match(const char *ere, const char *str, bool icase);
bool aud_re_find(const char *ere, const char *str, bool icase, size_t *out_start, size_t *out_end);
#endif

void aud_sha256_hex(const void *data, size_t len, char out_hex[65]);
void aud_i128_str(__int128 v, char out[48]);
bool aud_ct_eq(const char *a, const char *b);
const char *aud_basename(const char *path);

#ifndef AUD_WASM_FREESTANDING
double aud_now_ms(void);
void aud_utc_iso(char out[32]);

char *aud_read_file(const char *path, size_t *out_len);
bool aud_write_file(const char *path, const void *data, size_t len);
bool aud_is_file(const char *path);
bool aud_is_dir(const char *path);
bool aud_mkdir_p(const char *path);
char *aud_realpath(const char *path);
char *aud_expand_user(const char *path);
char *aud_path_join(const char *a, const char *b);
char *aud_dirname(const char *path);
char *aud_norm_rel(const char *rel);

bool aud_exec(const char *const argv[], const char *cwd, AudStr *out_stdout, AudStr *out_stderr, int *out_code);
bool aud_exec_readonly(const char *const argv[], AudStr *out_stdout, int *out_code);
bool aud_exec_readonly_stdin(const char *const argv[], const void *stdin_data, size_t stdin_len,
                             AudStr *out_stdout, int *out_code);

typedef void (*AudWalkCb)(const char *full_path, const char *rel_path, bool is_dir, void *ctx);
void aud_walk_dir(const char *root, const char *const *skip_dirs, size_t max_depth, AudWalkCb cb, void *ctx);
void aud_collect_files_ext(const char *root, const char *const *skip_dirs, size_t max_depth,
                           const char *const *exts, bool sort_dedup, AudStrVec *out);
void aud_parallel_for(size_t count, void (*fn)(size_t idx, void *ctx), void *ctx, size_t max_threads);

/* ---- Z3 Wrapper (aud_z3.c) ---- */
typedef enum {
    AUD_Z3_UNSAT = 0,
    AUD_Z3_SAT = 1,
    AUD_Z3_UNKNOWN = 2
} AudZ3Status;

typedef struct {
    Z3_context ctx;
} AudZ3;

void aud_z3_init(AudZ3 *z);
void aud_z3_free(AudZ3 *z);
Z3_solver aud_z3_solver(AudZ3 *z, const char *logic, unsigned timeout_ms);
void aud_z3_solver_free(AudZ3 *z, Z3_solver s);
void aud_z3_assert(AudZ3 *z, Z3_solver s, Z3_ast e);
Z3_ast aud_z3_bool_const(AudZ3 *z, const char *name);
Z3_ast aud_z3_int_const(AudZ3 *z, const char *name);
Z3_ast aud_z3_bv_const(AudZ3 *z, const char *name, unsigned bits);
Z3_ast aud_z3_int64(AudZ3 *z, int64_t v);
Z3_ast aud_z3_int_str(AudZ3 *z, const char *dec);
Z3_ast aud_z3_bv_i64(AudZ3 *z, int64_t v, unsigned bits);
Z3_ast aud_z3_bv_u64(AudZ3 *z, uint64_t v, unsigned bits);
Z3_ast aud_z3_bv_str(AudZ3 *z, const char *dec, unsigned bits);
Z3_ast aud_z3_and(AudZ3 *z, const Z3_ast *args, unsigned n);
Z3_ast aud_z3_or(AudZ3 *z, const Z3_ast *args, unsigned n);
Z3_ast aud_z3_add(AudZ3 *z, const Z3_ast *args, unsigned n);
Z3_ast aud_z3_sub(AudZ3 *z, Z3_ast a, Z3_ast b);
Z3_ast aud_z3_mul(AudZ3 *z, const Z3_ast *args, unsigned n);
AudZ3Status aud_z3_check(AudZ3 *z, Z3_solver s);
bool aud_z3_eval_i64(AudZ3 *z, Z3_solver s, Z3_ast expr, int64_t *out);
char *aud_z3_eval_str(AudZ3 *z, Z3_solver s, Z3_ast expr);

/* ---- Facts, Datalog, Prover (aud_datalog.c) ---- */
typedef struct {
    bool is_git;
    char *head_sha;
    char *tree_sha;
    char *branch;
    size_t dirty_count;
    size_t untracked_source_count;
} AudGitMeta;

typedef struct {
    char *path;
    char *dir;
    char *lang;
    size_t size_bytes;
    char sha256[65];
} AudFileFact;

typedef struct {
    char *src_file;
    char *src_dir;
    char *target;
    char *target_dir;
    bool is_system;
    char *lang;
    size_t line;
} AudIncludeFact;

typedef struct {
    char *file;
    size_t theorems;
    size_t lemmas;
    size_t axioms;
    AudStrVec axiom_names;
    size_t *sorry_lines;
    size_t nsorry;
    size_t *native_decide_lines;
    size_t nnative;
    size_t *unsafe_axiom_lines;
    size_t nunsafe;
    AudStrVec kernel_escapes;
} AudLeanItemFact;

typedef struct {
    char *module;
    char *field;
    uint8_t kind;
} AudWasmImport;

typedef struct {
    char *path;
    bool valid;
    uint32_t version;
    size_t size_bytes;
    AudWasmImport *imports;
    size_t import_count;
    size_t export_count;
    size_t code_bytes;
    char *error;
} AudWasmArtifact;

typedef struct {
    char *repo;
    AudGitMeta git_meta;
    AudFileFact *files;
    size_t nfiles;
    AudIncludeFact *includes;
    size_t nincludes;
    AudLeanItemFact *lean_items;
    size_t nlean_items;
    AudWasmArtifact *wasm_artifacts;
    size_t nwasm;
    AudStrVec ring0_object_paths;
} AudFactBase;

typedef struct {
    char *proof_id;
    char *axis;
    char *status;
    char *engine;
    char *statement;
    AudJson *evidence;
    AudStrVec violations;
} AudProofRecord;

typedef struct {
    AudProofRecord *proofs;
    size_t nproofs;
    size_t proved;
    size_t violated;
    size_t not_applicable;
    size_t space_proved;
    size_t space_violated;
    size_t space_na;
} AudProverResult;

void aud_collect_git_meta(const char *repo, AudGitMeta *gm);
void aud_git_meta_free(AudGitMeta *gm);
AudFactBase *aud_extract_repo_facts(const char *repo, bool include_binaries, bool include_untracked);
void aud_fact_base_free(AudFactBase *fb);
AudJson *aud_fact_counts_json(const AudFactBase *fb);
AudJson *aud_git_meta_json(const AudGitMeta *gm);
AudProverResult *aud_run_static_proofs(const AudFactBase *fb);
void aud_prover_result_free(AudProverResult *pr);
AudJson *aud_prover_to_json(const AudProverResult *pr);
AudJson *aud_proof_to_json(const AudProofRecord *p);
AudProofRecord aud_make_proof(const char *id, const char *axis, const char *status,
                              const char *engine, const char *stmt, AudJson *ev,
                              const AudStrVec *viols);

bool aud_is_test_or_tool_path(const char *rel_path);
bool aud_is_hosted_libc_header(const char *h);
char *aud_strip_c_comments_and_strings(const char *text, bool keep_strings);
char *aud_strip_lean_comments(const char *text);

/* ---- Datalog engine ---- */
typedef struct {
    AudMap rels; /* rel_name -> AudStrVec* of '\x1f'-joined tuples */
    AudMap seen; /* "rel\x1ftuple" -> (void*)1 for O(1) deduplication */
} AudDatalog;

void aud_dl_init(AudDatalog *dl);
void aud_dl_free(AudDatalog *dl);
bool aud_dl_add(AudDatalog *dl, const char *rel, const char *tuple_joined);
const AudStrVec *aud_dl_get(const AudDatalog *dl, const char *rel);

/* ---- LLVM IR & C/C++ Frontend (aud_llvm_ir.c) ---- */
typedef struct {
    char *reg;
    bool is_ptr;
    bool has_int_width;
    uint32_t int_width;
    bool range_nonzero;
    bool is_nonnull;
    bool has_deref_bytes;
    size_t deref_bytes;
} AudLlvmParam;

typedef struct {
    char *label;
    AudStrVec insts;
    size_t *lines;       /* parallel to insts */
    char **files;        /* resolved DIFile per inst (NULL if unknown) */
    bool *is_system_loc; /* true if system/STL header */
    AudStrVec succs;
    AudStrVec preds;
} AudLlvmBlock;

typedef struct {
    char *name;
    char *demangled_name;
    char *header;
    bool exported;
    size_t func_line;
    char *func_file;
    bool func_is_system;
    AudLlvmParam *params;
    size_t nparams;
    AudStrVec raw_body;
    char func_sha256[65];
    AudStrVec call_targets;
    AudLlvmBlock *blocks;
    size_t nblocks;
    AudMap block_idx; /* label -> (void*)(idx + 1) */
} AudLlvmFunc;

typedef struct {
    char *name;
    uint64_t total_bytes;
    uint64_t align;
    uint64_t *field_offsets;
    size_t nfields;
} AudLlvmStructType;

typedef struct {
    AudLlvmFunc *funcs;
    size_t nfuncs;
    AudLlvmStructType *structs;
    size_t nstructs;
} AudLlvmModule;

typedef struct {
    AudStrVec includes;
    AudStrVec defines;
    char *std_flag;
} AudCompileFlags;

typedef struct {
    AudStrVec abs_paths;
    AudStrVec rel_paths;
    AudStrVec dedup_incs;
} AudCTargetInputs;

char *aud_find_clang(bool cpp);
AudMap *aud_load_compile_commands(const char *target);
void aud_compile_commands_free(AudMap *cc_map);
AudCTargetInputs aud_collect_c_targets(const char *target, const AudStrVec *extra_incs,
                                       const AudStrVec *subpaths, size_t max_files,
                                       bool include_cpp, bool include_tests);
void aud_c_targets_free(AudCTargetInputs *t);
bool aud_is_cpp_path(const char *path);
char *aud_compile_unit_to_ir(const char *clang, const char *clangxx, const char *unit_path,
                              const AudStrVec *dedup_incs, const AudCompileFlags *flags,
                              const AudStrVec *extra_defs, const char *opt_flag,
                              const char *out_ll, char **out_err);
AudLlvmModule *aud_parse_ir_module(const char *ir_text, const char *project_root);
void aud_llvm_module_free(AudLlvmModule *mod);
void aud_rpo_order(const AudLlvmFunc *fn, size_t *out_order, size_t *out_len);
char *aud_demangle_itanium(const char *mangled);
size_t aud_llvm_type_bytes(const char *ty_str, const AudLlvmModule *mod);
void aud_strip_ir_metadata(const char *line, AudStr *out);
void aud_split_top_commas(const char *text, AudStrVec *out);
bool aud_extract_balanced_parens(const char *text, size_t open_idx, AudStr *out, size_t *out_close);

/* ---- Bug Hunter & Threat Model (aud_bug_hunter.c) ---- */
typedef struct {
    bool check_nsw;
    bool exposed_only;
    bool include_cpp;
    bool include_tests;
    size_t max_files;
    const AudStrVec *extra_includes;
    const AudStrVec *extra_defines;
    const AudStrVec *subpaths;
    const char *threat_model_path;
} AudBugOpts;

AudJson *aud_hunt_bugs(const char *target, const AudBugOpts *opts);

/* ---- Constant-Time & Spectre-v1 Audit (aud_ct.c) ---- */
AudJson *aud_ct_run(const char *target, const AudStrVec *extra_incs, const AudStrVec *filter_fns);
AudJson *aud_ct_run_opt(const char *target, const AudStrVec *extra_incs, const AudStrVec *filter_fns, const char *opt_flag);
#endif /* !AUD_WASM_FREESTANDING */

/* ---- GPU Shader Audit (aud_gpu.c) ---- */
AudJson *aud_gpu_audit_buf(const char *src, const char *lang, const char *display_path);
#ifndef AUD_WASM_FREESTANDING
AudJson *aud_gpu_run(const char *target);
AudProofRecord aud_prove_gpu_warpdrf(const AudFactBase *fb);

/* ---- Assembly & Object File Auditor (aud_asm.c) ---- */
typedef struct {
    bool pure_gpr;
    bool zero_undef;
    bool has_max_stack;
    uint64_t max_stack_bytes;
    bool check_dups;
    bool check_convergence;
    const char *flow_core_dir;
    uint64_t jobs;
    bool check_cross_tu;
    uint64_t min_func_insns; /* 0 -> default 16u */
    uint64_t min_span_insns; /* 0 -> default 24u */
} AudAsmOpts;

AudJson *aud_asm_run(const AudStrVec *paths, const AudAsmOpts *opts);
#endif /* !AUD_WASM_FREESTANDING */

/* ---- Structural & History α-MDL Auditor (aud_mdl.c, self-contained C17) ---- */
typedef struct {
    const AudStrVec *roots;
    size_t top_pairs;
    size_t max_ncd_eval;
    bool strict;
} AudMdlOpts;

typedef struct {
    const AudStrVec *files;
    const char *shared_path;
    const char *lang;
    bool alpha;
} AudMdlGroupOpts;

typedef struct {
    const char *repo_path;
    size_t max_commits;
    size_t top_orphans;
} AudMdlHistoryOpts;

AudJson *aud_mdl_audit_mem(const char *const *names, const uint8_t *const *bufs,
                          const size_t *lens, size_t nfiles, bool intra);
#ifndef AUD_WASM_FREESTANDING
AudJson *aud_mdl_run(const AudMdlOpts *opts);
AudJson *aud_mdl_run_ex(const AudMdlOpts *opts, bool intra);
AudJson *aud_mdl_group_run(const AudMdlGroupOpts *opts);
AudJson *aud_mdl_history_run(const AudMdlHistoryOpts *opts);
#endif

/* ---- WebAssembly Binary & Bytecode Verifier (aud_wasm.c) ---- */
typedef struct {
    bool ring0;
    bool no_path_leaks;
    uint64_t max_bytes;
    uint32_t max_pages;
} AudWasmOpts;

AudJson *aud_wasm_inspect_buf(const uint8_t *data, size_t len, const char *display_path, const AudWasmOpts *opts);
#ifndef AUD_WASM_FREESTANDING
AudJson *aud_wasm_inspect_file(const char *path, const AudWasmOpts *opts);
AudJson *aud_wasm_run(const AudStrVec *paths, const AudWasmOpts *opts);
AudProofRecord aud_prove_wasm_freestanding(const AudFactBase *fb);

/* ---- Compression-to-NP Phase Transition Scanner (aud_phase.c) ---- */
AudJson *aud_phase_analyze_buf(const char *src, const char *display_name, unsigned z3_timeout_ms);
AudJson *aud_phase_check_h1_cycle3(unsigned timeout_ms);
int aud_cmd_phase(int argc, char **argv);

/* ---- Native Pure-C17 MCP Server (aud_mcp.c) ---- */
char *aud_mcp_handle_line(const char *line);
int aud_cmd_mcp(int argc, char **argv);
#endif

/* ---- Lean 4 Pure-Init & Hygiene Auditor (aud_lean.c) ---- */
typedef struct {
    bool pure_init;
    bool no_olean;
    const AudStrVec *forbid;
    const AudStrVec *deny_patterns;
} AudLeanOpts;

AudJson *aud_lean_audit_buf(const char *raw_src, const char *display_path,
                            bool olean_found, const AudLeanOpts *opts);
#ifndef AUD_WASM_FREESTANDING
AudJson *aud_lean_run(const AudStrVec *paths, const AudLeanOpts *opts);
int aud_cmd_lean(int argc, char **argv);

/* ---- Translation Validation: Pure-Init Lean 4 <-> LLVM SSA (aud_refine.c) ---- */
typedef struct {
    const char *c_path;
    const char *fn_name;
    const char *spec_path;
    const char *spec_fn;     /* optional; defaults to fn_name */
    const char *opt_level;   /* "O1" or "O2" (or "-O1"/"-O2"); default "O2" */
    const AudStrVec *preconditions;
    const AudStrVec *extra_includes;
    const AudStrVec *extra_defines;
    unsigned timeout_ms;     /* 0 -> default 10000 */
    unsigned unroll_bound;   /* 0 -> default 16 */
} AudRefineOpts;

AudJson *aud_refine_run(const AudRefineOpts *opts);
int aud_cmd_refine(int argc, char **argv);
#endif

#endif /* AUDITOR_H */
