#include "auditor.h"

#include <ctype.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <stdarg.h>
#include <sys/stat.h>
#include <sys/wait.h>
#include <unistd.h>

#define ASM_MAX_STDOUT (16u * 1024u * 1024u)
#define ASM_MAX_STDERR (256u * 1024u)
#define ASM_MAX_VIOLS_PER_FILE 32u

typedef enum {
    ASM_ARCH_UNKNOWN = 0,
    ASM_ARCH_ARM64,
    ASM_ARCH_X86_64
} AsmArch;

typedef struct {
    char *name;
    uint64_t addr;
    uint64_t instructions;
    uint64_t backward_branches;
    uint64_t csel_count;
    uint32_t *mnem_ids;
    size_t mnem_len;
    size_t mnem_cap;
    uint64_t mnem_seq_hash;
    int64_t func_iso_cluster_id;
} AsmFuncRep;

typedef struct {
    char *path;
    char *basename;
    char *arch;
    uint64_t size_bytes;
    char sha256[65];
    uint64_t functions;
    uint64_t instructions;
    uint64_t distinct_mnemonics;
    uint64_t backward_branches;
    uint64_t csel_count;
    uint64_t max_stack_bytes;
    uint64_t undef_count;
    uint64_t fp_simd_count;
    uint64_t div_count;
    uint64_t indirect_br_count;
    uint64_t pseudo_simd_count;
    uint64_t real_fp_count;
    uint64_t op_profile_hash;
    uint64_t op_vec[8];
    const char *convergence_tier;
    char *nearest_flow_core_pillar;
    uint64_t nearest_flow_core_cos_bps;
    bool novel_primitive_candidate;
    bool flow_core_candidate;
    bool ok;
    AudStrVec distinct_mnem_list;
    AudStrVec undef_symbols;
    AudStrVec violations;
    AsmFuncRep *funcs;
    size_t nfuncs;
    size_t funcs_cap;
} AsmFileRep;

static const char *resolve_objdump(void) {
    static const char *const kLlvmObjdump = "/opt/homebrew/opt/llvm/bin/llvm-objdump";
    if (access(kLlvmObjdump, X_OK) == 0) return kLlvmObjdump;
    return "objdump";
}

/* Safe argv fork/execvp + pipe with clean FD closing and bounded output buffers. */
static bool asm_run_tool(const char *const argv[], AudStr *out_stdout, AudStr *out_stderr,
                         int *out_code, bool *out_truncated) {
    if (out_stdout) aud_sb_init(out_stdout);
    if (out_stderr) aud_sb_init(out_stderr);
    if (out_code) *out_code = -1;
    if (out_truncated) *out_truncated = false;
    if (!argv || !argv[0]) return false;

    int out_p[2] = {-1, -1};
    int err_p[2] = {-1, -1};
    if (pipe(out_p) != 0 || pipe(err_p) != 0) {
        if (out_p[0] >= 0) { close(out_p[0]); close(out_p[1]); }
        if (err_p[0] >= 0) { close(err_p[0]); close(err_p[1]); }
        return false;
    }

    pid_t pid = fork();
    if (pid < 0) {
        close(out_p[0]); close(out_p[1]);
        close(err_p[0]); close(err_p[1]);
        return false;
    }

    if (pid == 0) {
        close(out_p[0]);
        close(err_p[0]);
        if (dup2(out_p[1], STDOUT_FILENO) < 0 || dup2(err_p[1], STDERR_FILENO) < 0) {
            _exit(126);
        }
        close(out_p[1]);
        close(err_p[1]);
        int devnull = open("/dev/null", O_RDONLY);
        if (devnull >= 0) {
            dup2(devnull, STDIN_FILENO);
            if (devnull != STDIN_FILENO) close(devnull);
        }
        execvp(argv[0], (char *const *)argv);
        _exit(127);
    }

    close(out_p[1]);
    close(err_p[1]);

    struct pollfd pfds[2] = {
        { .fd = out_p[0], .events = POLLIN },
        { .fd = err_p[0], .events = POLLIN },
    };
    size_t open_cnt = 2;
    char buf[8192];

    while (open_cnt > 0) {
        int pr = poll(pfds, 2, -1);
        if (pr < 0) {
            if (errno == EINTR) continue;
            break;
        }
        for (size_t i = 0; i < 2; i++) {
            if (pfds[i].fd < 0) continue;
            if (pfds[i].revents & (POLLIN | POLLHUP | POLLERR)) {
                ssize_t n = read(pfds[i].fd, buf, sizeof(buf));
                if (n > 0) {
                    size_t un = (size_t)n;
                    AudStr *dst = (i == 0) ? out_stdout : out_stderr;
                    size_t cap = (i == 0) ? ASM_MAX_STDOUT : ASM_MAX_STDERR;
                    if (dst) {
                        if (dst->len < cap) {
                            size_t room = cap - dst->len;
                            size_t take = un < room ? un : room;
                            aud_sb_putsn(dst, buf, take);
                            if (take < un && out_truncated) *out_truncated = true;
                        } else if (out_truncated) {
                            *out_truncated = true;
                        }
                    }
                } else if (n == 0 || (n < 0 && errno != EINTR)) {
                    close(pfds[i].fd);
                    pfds[i].fd = -1;
                    if (open_cnt > 0) open_cnt--;
                }
            }
        }
    }
    if (pfds[0].fd >= 0) close(pfds[0].fd);
    if (pfds[1].fd >= 0) close(pfds[1].fd);

    int st = 0;
    while (waitpid(pid, &st, 0) < 0 && errno == EINTR) {}
    if (out_code) {
        *out_code = WIFEXITED(st) ? WEXITSTATUS(st) : ((WTERMSIG(st) & 0x7f) + 128);
    }
    return true;
}

static bool is_hex_str(const char *s, size_t n) {
    if (n == 0) return false;
    for (size_t i = 0; i < n; i++) {
        if (!isxdigit((unsigned char)s[i])) return false;
    }
    return true;
}

static bool parse_u64_imm(const char *s, uint64_t *out) {
    if (!s || !*s) return false;
    while (*s && (isspace((unsigned char)*s) || *s == '#' || *s == '$')) s++;
    if (!isdigit((unsigned char)*s)) return false;
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 0);
    if (errno == ERANGE || end == s) return false;
    *out = (uint64_t)v;
    return true;
}

static bool parse_hex_addr_token(const char *s, uint64_t *out) {
    if (!s || !*s) return false;
    while (*s && isspace((unsigned char)*s)) s++;
    if (s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) s += 2;
    size_t n = 0;
    while (s[n] && isxdigit((unsigned char)s[n])) n++;
    if (n == 0) return false;
    for (size_t k = n; s[k]; k++) {
        if (!isspace((unsigned char)s[k])) return false;
    }
    errno = 0;
    char *end = NULL;
    unsigned long long v = strtoull(s, &end, 16);
    if (errno == ERANGE || end == s) return false;
    *out = (uint64_t)v;
    return true;
}

static void add_u64_sat(uint64_t *acc, uint64_t delta) {
    if (delta > UINT64_MAX - *acc) *acc = UINT64_MAX;
    else *acc += delta;
}

static void sub_u64_sat(uint64_t *acc, uint64_t delta) {
    *acc = (*acc > delta) ? (*acc - delta) : 0;
}

static bool is_arm64_fp_reg(const char *tok) {
    size_t len = strlen(tok);
    if (len < 2 || len > 4) return false;
    if (strcmp(tok, "fpcr") == 0 || strcmp(tok, "fpsr") == 0) return true;
    char c = tok[0];
    if (c != 'v' && c != 'd' && c != 's' && c != 'q' && c != 'h' && c != 'b' && c != 'z') {
        return false;
    }
    for (size_t i = 1; i < len; i++) {
        if (!isdigit((unsigned char)tok[i])) return false;
    }
    unsigned long idx = strtoul(tok + 1, NULL, 10);
    return idx <= 31ul;
}

static bool is_x86_fp_reg(const char *tok) {
    size_t len = strlen(tok);
    if (len >= 4 && (strncmp(tok, "xmm", 3) == 0 || strncmp(tok, "ymm", 3) == 0 || strncmp(tok, "zmm", 3) == 0)) {
        for (size_t i = 3; i < len; i++) {
            if (!isdigit((unsigned char)tok[i])) return false;
        }
        unsigned long idx = strtoul(tok + 3, NULL, 10);
        return idx <= 31ul;
    }
    if (len == 3 && strncmp(tok, "mm", 2) == 0 && tok[2] >= '0' && tok[2] <= '7') {
        return true;
    }
    return false;
}

static bool operands_have_fp_simd_reg(const char *ops_no_sym) {
    if (!ops_no_sym) return false;
    size_t n = strlen(ops_no_sym);
    size_t i = 0;
    while (i < n) {
        char c = ops_no_sym[i];
        if (isalnum((unsigned char)c) || c == '_') {
            size_t start = i;
            while (i < n && (isalnum((unsigned char)ops_no_sym[i]) || ops_no_sym[i] == '_')) i++;
            char prev = (start > 0) ? ops_no_sym[start - 1] : '\0';
            /* Skip immediates (#0x..., $0x...) and vector lane suffixes (.16b, .2d) and hex literals */
            bool skip = (prev == '#' || prev == '$' || prev == '.');
            size_t tlen = i - start;
            if (!skip && tlen >= 2 && tlen <= 5 && !isdigit((unsigned char)ops_no_sym[start])) {
                char buf[8];
                for (size_t k = 0; k < tlen; k++) {
                    buf[k] = (char)tolower((unsigned char)ops_no_sym[start + k]);
                }
                buf[tlen] = '\0';
                if (is_arm64_fp_reg(buf) || is_x86_fp_reg(buf)) return true;
            }
        } else {
            i++;
        }
    }
    return false;
}

static bool in_str_list(const char *s, const char *const *list) {
    for (size_t i = 0; list[i]; i++) {
        if (strcmp(s, list[i]) == 0) return true;
    }
    return false;
}

static bool is_fp_simd_mnemonic(const char *mnem, AsmArch arch) {
    static const char *const kFpPrefixes[] = {
        "fadd", "fsub", "fmul", "fdiv", "fnmul", "fmadd", "fmsub", "fnmadd", "fnmsub",
        "fcmp", "fccmp", "fcsel", "fmov", "fsqrt", "fabs", "fneg", "fmin", "fmax",
        "fcvt", "frint", "scvtf", "ucvtf", "movi", "mvni",
        "aese", "aesd", "aesmc", "aesimc", "aesenc", "aesdec", "aeskeygenassist",
        "sha1", "sha256", "sha512", "pmull", "pclmulqdq",
        "fld", "fst", "fild", "fist", "fcom", "fucom", "fxch", "fxsave", "fxrstor", "fninit", "fwait",
        "addss", "addsd", "addps", "addpd", "subss", "subsd", "subps", "subpd",
        "mulss", "mulsd", "mulps", "mulpd", "divss", "divsd", "divps", "divpd",
        "sqrtss", "sqrtsd", "sqrtps", "sqrtpd", "comiss", "comisd", "ucomiss", "ucomisd",
        "cvtsi2ss", "cvtsi2sd", "cvttss2si", "cvttsd2si", "cvtss2sd", "cvtsd2ss",
        "movss", "movaps", "movups", "movapd", "movupd", "movdqa", "movdqu",
        "pxor", "por", "pand", "padd", "psub", "pmul", "pshuf", "shufps", "shufpd",
        "vadd", "vsub", "vmul", "vdiv", "vmov", "vxor", "vpxor", "vpadd", "vpsub", "vpmul", "vaes", "vpclmul",
        NULL
    };
    static const char *const kArm64SimdExact[] = {
        "dup", "ins", "umov", "smov", "tbl", "tbx", "zip1", "zip2", "uzp1", "uzp2", "trn1", "trn2",
        NULL
    };

    /* Base mnemonic before '.' (except conditional branch b.eq etc.) */
    char base[64];
    size_t blen = 0;
    bool is_cond_b = (strncmp(mnem, "b.", 2) == 0);
    for (size_t i = 0; mnem[i] && blen + 1 < sizeof(base); i++) {
        if (!is_cond_b && mnem[i] == '.') break;
        base[blen++] = mnem[i];
    }
    base[blen] = '\0';

    if (is_cond_b) return false;

    /* ARM64 vector element suffix like .2d, .4s, .16b, .8h */
    const char *dot = strchr(mnem, '.');
    if (dot && dot[1]) {
        if (strcmp(dot, ".2d") == 0 || strcmp(dot, ".4s") == 0 || strcmp(dot, ".8h") == 0 ||
            strcmp(dot, ".16b") == 0 || strcmp(dot, ".2s") == 0 || strcmp(dot, ".4h") == 0 ||
            strcmp(dot, ".8b") == 0 || strcmp(dot, ".1d") == 0) {
            return true;
        }
    }

    for (size_t i = 0; kFpPrefixes[i]; i++) {
        size_t plen = strlen(kFpPrefixes[i]);
        if (strncmp(base, kFpPrefixes[i], plen) == 0) return true;
    }
    if (arch != ASM_ARCH_X86_64 && in_str_list(base, kArm64SimdExact)) return true;
    return false;
}

static bool is_pseudo_simd_zero_copy(const char *mnem, AsmArch arch) {
    if (!mnem || !*mnem) return false;
    if (arch == ASM_ARCH_X86_64) {
        static const char *const kX86Pseudo[] = {
            "movdqa", "movdqu", "movaps", "movups",
            "pxor", "xorps", "xorpd", "vpxor",
            "vmovdqa", "vmovdqu", "vmovaps", "vmovups", NULL
        };
        return in_str_list(mnem, kX86Pseudo);
    }
    static const char *const kArmPseudo[] = {
        "movi", "movi.2d", "movi.16b", "stp", "ldp", "str", "ldr", "stur", "ldur",
        "mov.16b", "orr.16b", "eor.16b", "and.16b", "bic.16b",
        "dup.4s", "dup.2d", "dup.16b", "ins", "umov", "fmov",
        "mov.b", "mov.d", "mov.s", "ext.16b", "tbl",
        "zip1", "zip2", "uzp1", "uzp2", NULL
    };
    return in_str_list(mnem, kArmPseudo);
}

static uint64_t fnv1a_step_u64(uint64_t h, const char *s) {
    if (!s) return h;
    for (size_t i = 0; s[i]; i++) {
        h ^= (uint8_t)s[i];
        h *= UINT64_C(1099511628211);
    }
    return h;
}

static uint64_t fnv1a_dec_u64(uint64_t h, uint64_t v) {
    char buf[32];
    snprintf(buf, sizeof(buf), "%llu", (unsigned long long)v);
    return fnv1a_step_u64(h, buf);
}

static uint32_t fnv1a_str_u32(const char *s) {
    uint32_t h = UINT32_C(2166136261);
    if (!s) return h;
    for (size_t i = 0; s[i]; i++) {
        h ^= (uint32_t)(uint8_t)s[i];
        h *= UINT32_C(16777619);
    }
    return h;
}

static uint64_t fnv1a_u32_step_u64(uint64_t h, uint32_t id) {
    for (uint32_t sh = 0; sh < 32u; sh += 8u) {
        h ^= (uint64_t)((id >> sh) & 0xffu);
        h *= UINT64_C(1099511628211);
    }
    return h;
}

static void push_func_rep(AsmFileRep *rep, const char *ns, size_t nlen, uint64_t addr) {
    if (rep->nfuncs == rep->funcs_cap) {
        size_t new_cap = (rep->funcs_cap == 0) ? 16u : rep->funcs_cap;
        if (rep->funcs_cap != 0) {
            if (rep->funcs_cap > (SIZE_MAX / 2u) / sizeof(AsmFuncRep)) return;
            new_cap = rep->funcs_cap * 2u;
        }
        rep->funcs = aud_xrealloc(rep->funcs, new_cap * sizeof(AsmFuncRep));
        rep->funcs_cap = new_cap;
    }
    AsmFuncRep *fn = &rep->funcs[rep->nfuncs++];
    memset(fn, 0, sizeof(*fn));
    fn->name = aud_xstrndup(ns, nlen);
    fn->addr = addr;
    fn->func_iso_cluster_id = -1;
}

static void push_func_mnem_id(AsmFuncRep *fn, uint32_t id) {
    if (fn->mnem_len == fn->mnem_cap) {
        size_t new_cap = (fn->mnem_cap == 0) ? 32u : fn->mnem_cap;
        if (fn->mnem_cap != 0) {
            if (fn->mnem_cap > (SIZE_MAX / 2u) / sizeof(uint32_t)) return;
            new_cap = fn->mnem_cap * 2u;
        }
        fn->mnem_ids = aud_xrealloc(fn->mnem_ids, new_cap * sizeof(uint32_t));
        fn->mnem_cap = new_cap;
    }
    fn->mnem_ids[fn->mnem_len++] = id;
}

static bool has_min_distinct_u32(const uint32_t *ids, size_t len, size_t min_distinct) {
    if (!ids || len < min_distinct || min_distinct > 8u) return false;
    uint32_t seen[8];
    size_t nseen = 0;
    for (size_t i = 0; i < len; i++) {
        uint32_t v = ids[i];
        bool found = false;
        for (size_t j = 0; j < nseen; j++) {
            if (seen[j] == v) { found = true; break; }
        }
        if (!found) {
            seen[nseen++] = v;
            if (nseen >= min_distinct) return true;
        }
    }
    return false;
}

static bool is_pure_gpr_rep(const AsmFileRep *r) {
    return r->fp_simd_count == 0 && r->div_count == 0 && r->indirect_br_count == 0;
}

typedef struct {
    size_t fi;
    size_t fn_idx;
} AsmFuncRef;

typedef struct {
    size_t fi;
    size_t fn_idx;
    size_t off;
} AsmWinRef;

typedef struct {
    size_t fi_a;
    size_t fn_a;
    size_t off_a;
    size_t fi_b;
    size_t fn_b;
    size_t off_b;
    uint64_t span_insns;
    uint64_t window_hash;
    const char *basename_a;
    const char *func_a;
    const char *basename_b;
    const char *func_b;
} AsmInlineSpan;

static int cmp_inline_span(const void *pa, const void *pb) {
    const AsmInlineSpan *a = (const AsmInlineSpan *)pa;
    const AsmInlineSpan *b = (const AsmInlineSpan *)pb;
    if (a->span_insns != b->span_insns) return (a->span_insns > b->span_insns) ? -1 : 1;
    int c = strcmp(a->basename_a, b->basename_a);
    if (c != 0) return c;
    c = strcmp(a->func_a, b->func_a);
    if (c != 0) return c;
    if (a->off_a != b->off_a) return (a->off_a < b->off_a) ? -1 : 1;
    c = strcmp(a->basename_b, b->basename_b);
    if (c != 0) return c;
    c = strcmp(a->func_b, b->func_b);
    if (c != 0) return c;
    if (a->off_b != b->off_b) return (a->off_b < b->off_b) ? -1 : 1;
    if (a->fi_a != b->fi_a) return (a->fi_a < b->fi_a) ? -1 : 1;
    if (a->fn_a != b->fn_a) return (a->fn_a < b->fn_a) ? -1 : 1;
    if (a->fi_b != b->fi_b) return (a->fi_b < b->fi_b) ? -1 : 1;
    if (a->fn_b != b->fn_b) return (a->fn_b < b->fn_b) ? -1 : 1;
    return 0;
}

static bool is_div_mnemonic(const char *mnem) {
    static const char *const kDivs[] = {
        "udiv", "sdiv", "div", "divb", "divw", "divl", "divq",
        "idiv", "idivb", "idivw", "idivl", "idivq", NULL
    };
    return in_str_list(mnem, kDivs);
}

static bool is_indirect_branch_or_call(const char *mnem, const char *ops_no_sym, AsmArch arch) {
    static const char *const kArmIndirect[] = {
        "br", "blr", "braa", "brab", "braaz", "brabz", "blraa", "blrab", "blraaz", "blrabz", NULL
    };
    if (in_str_list(mnem, kArmIndirect)) return true;
    if (arch == ASM_ARCH_X86_64 || (ops_no_sym && ops_no_sym[0] == '*')) {
        if (strcmp(mnem, "jmp") == 0 || strcmp(mnem, "jmpq") == 0 || strcmp(mnem, "jmpl") == 0 ||
            strcmp(mnem, "call") == 0 || strcmp(mnem, "callq") == 0 || strcmp(mnem, "calll") == 0) {
            if (!ops_no_sym || !*ops_no_sym) return false;
            const char *p = ops_no_sym;
            while (*p && isspace((unsigned char)*p)) p++;
            if (*p == '*') return true;
            /* Intel syntax indirect: register or [mem] or qword/dword ptr, not hex literal */
            if (*p == '[' || strncmp(p, "qword", 5) == 0 || strncmp(p, "dword", 5) == 0 ||
                isalpha((unsigned char)*p)) {
                return true;
            }
        }
    }
    return false;
}

static bool is_csel_mnemonic(const char *mnem) {
    static const char *const kArmCsel[] = {
        "csel", "csinc", "csinv", "csneg", "cset", "csetm", "cinc", "cinv", "cneg", NULL
    };
    if (in_str_list(mnem, kArmCsel)) return true;
    if (strncmp(mnem, "cmov", 4) == 0) return true;
    return false;
}

static bool is_direct_branch_mnemonic(const char *mnem, AsmArch arch) {
    if (strncmp(mnem, "b.", 2) == 0) return true;
    static const char *const kArmBr[] = { "b", "cbz", "cbnz", "tbz", "tbnz", NULL };
    if (in_str_list(mnem, kArmBr)) return true;
    if (arch == ASM_ARCH_X86_64 || arch == ASM_ARCH_UNKNOWN) {
        static const char *const kX86Br[] = {
            "jmp", "jmpq", "jmpl", "je", "jne", "jz", "jnz", "ja", "jae", "jb", "jbe",
            "jc", "jnc", "jg", "jge", "jl", "jle", "jo", "jno", "js", "jns", "jp", "jnp",
            "jpe", "jpo", "jcxz", "jecxz", "jrcxz", "loop", "loope", "loopne", "loopz", "loopnz", NULL
        };
        if (in_str_list(mnem, kX86Br)) return true;
    }
    return false;
}

static bool extract_branch_target(const char *ops_no_sym, uint64_t *out_target) {
    if (!ops_no_sym || !*ops_no_sym) return false;
    const char *comma = strrchr(ops_no_sym, ',');
    const char *cand = comma ? (comma + 1) : ops_no_sym;
    while (*cand && isspace((unsigned char)*cand)) cand++;
    if (*cand == '*') return false;
    return parse_hex_addr_token(cand, out_target);
}

enum {
    OP_CLS_MEM = 0,
    OP_CLS_ARITH = 1,
    OP_CLS_BITWISE = 2,
    OP_CLS_CSEL = 3,
    OP_CLS_CCMP = 4,
    OP_CLS_CTRL_FWD = 5,
    OP_CLS_CTRL_BWD = 6,
    OP_CLS_OTHER = 7
};

static size_t classify_op_class(const char *mnem, AsmArch arch, bool is_bwd, bool is_dir_br, bool is_ind_br) {
    if (is_bwd) return OP_CLS_CTRL_BWD;
    if (is_dir_br || is_ind_br) return OP_CLS_CTRL_FWD;
    if (is_csel_mnemonic(mnem)) return OP_CLS_CSEL;
    if (strcmp(mnem, "ccmp") == 0 || strcmp(mnem, "ccmn") == 0) return OP_CLS_CCMP;

    if (strncmp(mnem, "bl", 2) == 0 || strncmp(mnem, "ret", 3) == 0) {
        return OP_CLS_CTRL_FWD;
    }
    if (arch == ASM_ARCH_X86_64 && (strncmp(mnem, "call", 4) == 0 || mnem[0] == 'j')) {
        return OP_CLS_CTRL_FWD;
    }

    static const char *const kMemPfx[] = {
        "ldr", "ldp", "ldu", "lda", "ldx", "str", "stp", "stu", "stl", "stx",
        "cas", "swp", "push", "pop", "lea", NULL
    };
    for (size_t i = 0; kMemPfx[i]; i++) {
        if (strncmp(mnem, kMemPfx[i], strlen(kMemPfx[i])) == 0) return OP_CLS_MEM;
    }

    static const char *const kBitPfx[] = {
        "and", "orr", "orn", "eor", "eon", "bic", "tst", "lsl", "lsr", "asr", "ror",
        "bfm", "ubf", "sbf", "bfi", "bfx", "extr", "clz", "cls", "rbit", "rev",
        "shl", "shr", "sar", "xor", "not", "rol", NULL
    };
    for (size_t i = 0; kBitPfx[i]; i++) {
        if (strncmp(mnem, kBitPfx[i], strlen(kBitPfx[i])) == 0) return OP_CLS_BITWISE;
    }

    static const char *const kArithPfx[] = {
        "add", "sub", "adc", "sbc", "mul", "mad", "msu", "smu", "umu",
        "sdiv", "udiv", "neg", "ngc", "inc", "dec", "imu", "idi", "div", "cmp", "cmn", NULL
    };
    for (size_t i = 0; kArithPfx[i]; i++) {
        if (strncmp(mnem, kArithPfx[i], strlen(kArithPfx[i])) == 0) return OP_CLS_ARITH;
    }
    return OP_CLS_OTHER;
}

static uint64_t isqrt_u128(unsigned __int128 x) {
    if (x == 0) return 0;
    unsigned __int128 res = 0;
    unsigned __int128 bit = (unsigned __int128)1 << 126;
    while (bit > x) bit >>= 2;
    while (bit != 0) {
        if (x >= res + bit) {
            x -= res + bit;
            res = (res >> 1) + bit;
        } else {
            res >>= 1;
        }
        bit >>= 2;
    }
    return (uint64_t)res;
}

static uint64_t op_vec_cos_bps(const uint64_t a_in[8], const uint64_t b_in[8]) {
    uint64_t a[8], b[8];
    for (size_t i = 0; i < 8; i++) { a[i] = a_in[i]; b[i] = b_in[i]; }
    for (;;) {
        uint64_t mx = 0;
        for (size_t i = 0; i < 8; i++) {
            if (a[i] > mx) mx = a[i];
            if (b[i] > mx) mx = b[i];
        }
        if (mx <= UINT64_C(1048576)) break;
        for (size_t i = 0; i < 8; i++) { a[i] >>= 1; b[i] >>= 1; }
    }
    unsigned __int128 dot = 0, na = 0, nb = 0;
    for (size_t i = 0; i < 8; i++) {
        unsigned __int128 ai = a[i], bi = b[i];
        dot += ai * bi;
        na += ai * ai;
        nb += bi * bi;
    }
    if (na == 0 || nb == 0 || dot == 0) return 0;
    uint64_t denom = isqrt_u128(na * nb);
    if (denom == 0) return 0;
    unsigned __int128 val = (dot * UINT64_C(10000)) / denom;
    if (val > UINT64_C(10000)) val = UINT64_C(10000);
    return (uint64_t)val;
}

static bool parse_arm64_sp_imm(const char *ops_no_sym, uint64_t *out_bytes) {
    const char *p = ops_no_sym;
    while (*p && isspace((unsigned char)*p)) p++;
    if (strncmp(p, "sp", 2) != 0) return false;
    p += 2;
    while (*p && (isspace((unsigned char)*p) || *p == ',')) p++;
    if (strncmp(p, "sp", 2) != 0) return false;
    p += 2;
    while (*p && (isspace((unsigned char)*p) || *p == ',')) p++;
    if (*p != '#') return false;
    uint64_t imm = 0;
    if (!parse_u64_imm(p, &imm)) return false;

    const char *lsl = strstr(p, "lsl");
    if (lsl) {
        const char *sh = lsl + 3;
        while (*sh && isspace((unsigned char)*sh)) sh++;
        uint64_t shift = 0;
        if (parse_u64_imm(sh, &shift) && shift < 32u) {
            if (imm <= (UINT64_MAX >> shift)) imm <<= shift;
            else imm = UINT64_MAX;
        }
    }
    *out_bytes = imm;
    return true;
}

static bool parse_x86_rsp_imm(const char *ops_no_sym, uint64_t *out_bytes) {
    if (!ops_no_sym) return false;
    const char *comma = strchr(ops_no_sym, ',');
    if (!comma) return false;
    const char *lhs = ops_no_sym;
    const char *rhs = comma + 1;
    while (*lhs && isspace((unsigned char)*lhs)) lhs++;
    while (*rhs && isspace((unsigned char)*rhs)) rhs++;

    /* AT&T: $imm, %rsp */
    if (*lhs == '$' && (strncmp(rhs, "%rsp", 4) == 0 || strncmp(rhs, "%esp", 4) == 0)) {
        return parse_u64_imm(lhs, out_bytes);
    }
    /* Intel: rsp, imm */
    if (strncmp(lhs, "rsp", 3) == 0 || strncmp(lhs, "esp", 3) == 0) {
        return parse_u64_imm(rhs, out_bytes);
    }
    return false;
}

static void update_stack_depth(const char *mnem, const char *ops_no_sym, AsmArch arch,
                               uint64_t *cur_stack, uint64_t *fn_max_stack) {
    uint64_t imm = 0;
    if (strcmp(mnem, "sub") == 0 && parse_arm64_sp_imm(ops_no_sym, &imm)) {
        add_u64_sat(cur_stack, imm);
        if (*cur_stack > *fn_max_stack) *fn_max_stack = *cur_stack;
        return;
    }
    if (strcmp(mnem, "add") == 0 && parse_arm64_sp_imm(ops_no_sym, &imm)) {
        sub_u64_sat(cur_stack, imm);
        return;
    }
    if (strcmp(mnem, "stp") == 0 || strcmp(mnem, "str") == 0) {
        const char *neg = strstr(ops_no_sym, "[sp, #-");
        if (neg && strchr(neg, '!')) {
            if (parse_u64_imm(neg + 7, &imm)) {
                add_u64_sat(cur_stack, imm);
                if (*cur_stack > *fn_max_stack) *fn_max_stack = *cur_stack;
            }
        }
        return;
    }
    if (strcmp(mnem, "ldp") == 0 || strcmp(mnem, "ldr") == 0) {
        const char *post = strstr(ops_no_sym, "[sp], #");
        if (post && parse_u64_imm(post + 7, &imm)) {
            sub_u64_sat(cur_stack, imm);
        }
        return;
    }
    if (arch == ASM_ARCH_X86_64 || (ops_no_sym && strstr(ops_no_sym, "rsp") != NULL)) {
        if (strcmp(mnem, "sub") == 0 || strcmp(mnem, "subq") == 0 || strcmp(mnem, "subl") == 0) {
            if (parse_x86_rsp_imm(ops_no_sym, &imm)) {
                add_u64_sat(cur_stack, imm);
                if (*cur_stack > *fn_max_stack) *fn_max_stack = *cur_stack;
            }
            return;
        }
        if (strcmp(mnem, "add") == 0 || strcmp(mnem, "addq") == 0 || strcmp(mnem, "addl") == 0) {
            if (parse_x86_rsp_imm(ops_no_sym, &imm)) {
                sub_u64_sat(cur_stack, imm);
            }
            return;
        }
        if (strcmp(mnem, "push") == 0 || strcmp(mnem, "pushq") == 0) {
            add_u64_sat(cur_stack, 8u);
            if (*cur_stack > *fn_max_stack) *fn_max_stack = *cur_stack;
            return;
        }
        if (strcmp(mnem, "pop") == 0 || strcmp(mnem, "popq") == 0) {
            sub_u64_sat(cur_stack, 8u);
        }
    }
}

static char *strip_comments_and_syms(const char *raw_ops, AsmArch arch, bool strip_syms) {
    AudStr sb;
    aud_sb_init(&sb);
    size_t n = strlen(raw_ops);
    int angle_depth = 0;
    for (size_t i = 0; i < n; i++) {
        char c = raw_ops[i];
        char c1 = (i + 1 < n) ? raw_ops[i + 1] : '\0';
        if (c == ';' || (c == '/' && c1 == '/') || (c == '#' && c1 == '#')) break;
        if (arch == ASM_ARCH_X86_64 && c == '#') break;
        if (strip_syms) {
            if (c == '<') { angle_depth++; continue; }
            if (c == '>' && angle_depth > 0) { angle_depth--; continue; }
            if (angle_depth > 0) continue;
        }
        aud_sb_putc(&sb, c);
    }
    aud_sb_trim(&sb);
    return aud_sb_take(&sb);
}

static void record_file_viol(AsmFileRep *rep, const char *fmt, ...) {
    if (rep->violations.len >= ASM_MAX_VIOLS_PER_FILE) return;
    va_list ap;
    va_start(ap, fmt);
    char buf[512];
    vsnprintf(buf, sizeof(buf), fmt, ap);
    va_end(ap);
    aud_sv_push(&rep->violations, buf);
}

static void analyze_disassembly(const char *dis_text, AsmFileRep *rep, const AudAsmOpts *opts) {
    AsmArch arch = ASM_ARCH_UNKNOWN;
    AudMap file_mnems;
    aud_map_init(&file_mnems);

    bool in_func = false;
    size_t cur_func_idx = 0;
    uint64_t cur_func_addr = 0;
    uint64_t cur_stack = 0;
    uint64_t fn_max_stack = 0;

    AudStrVec lines;
    aud_split_lines(dis_text, &lines);

    for (size_t li = 0; li < lines.len; li++) {
        const char *ln = lines.items[li];
        const char *p = ln;
        while (*p && isspace((unsigned char)*p)) p++;
        if (!*p) continue;

        if (strstr(p, "file format") != NULL) {
            if (strstr(p, "x86-64") || strstr(p, "x86_64") || strstr(p, "i386")) {
                arch = ASM_ARCH_X86_64;
                free(rep->arch);
                rep->arch = aud_xstrdup("x86_64");
            } else if (strstr(p, "arm64") || strstr(p, "aarch64")) {
                arch = ASM_ARCH_ARM64;
                free(rep->arch);
                rep->arch = aud_xstrdup("arm64");
            }
            continue;
        }

        if (!isxdigit((unsigned char)*p)) continue;

        /* Function header: <hex_addr> <name>: */
        const char *hp = p;
        while (isxdigit((unsigned char)*hp)) hp++;
        if (*hp == ' ' || *hp == '\t') {
            const char *sp = hp;
            while (*sp == ' ' || *sp == '\t') sp++;
            size_t plen = strlen(p);
            if (*sp == '<' && plen >= 2 && p[plen - 1] == ':' && p[plen - 2] == '>') {
                errno = 0;
                char *end = NULL;
                unsigned long long faddr = strtoull(p, &end, 16);
                if (errno != ERANGE && end != p) {
                    const char *ns = sp + 1;
                    const char *ne = p + (plen - 2);
                    if (ne > ns && *ns == '_') ns++;
                    size_t nlen = (ne > ns) ? (size_t)(ne - ns) : 0;
                    push_func_rep(rep, ns, nlen, (uint64_t)faddr);
                    in_func = (rep->nfuncs > 0);
                    cur_func_idx = (rep->nfuncs > 0) ? (rep->nfuncs - 1u) : 0u;
                    cur_func_addr = (uint64_t)faddr;
                    cur_stack = 0;
                    fn_max_stack = 0;
                    rep->functions++;
                }
                continue;
            }
        }

        /* Instruction line: <hex_addr>: <raw bytes>\t<mnemonic> [operands] */
        if (*hp != ':') continue;
        errno = 0;
        char *addr_end = NULL;
        unsigned long long insn_addr_ull = strtoull(p, &addr_end, 16);
        if (errno == ERANGE || addr_end != hp) continue;
        uint64_t insn_addr = (uint64_t)insn_addr_ull;

        const char *after_colon = hp + 1;
        while (*after_colon == ' ') after_colon++;
        if (!*after_colon) continue;

        /* Advance past raw bytes column: prefer tab delimiter; else skip 2-byte / 4-byte hex words. */
        const char *tab = strchr(after_colon, '\t');
        const char *mp = NULL;
        if (tab) {
            mp = tab + 1;
        } else {
            mp = after_colon;
            while (*mp) {
                while (*mp == ' ') mp++;
                const char *tok_s = mp;
                while (*mp && !isspace((unsigned char)*mp)) mp++;
                size_t tlen = (size_t)(mp - tok_s);
                if ((tlen == 2 || tlen == 8) && is_hex_str(tok_s, tlen)) {
                    continue;
                }
                mp = tok_s;
                break;
            }
        }
        while (*mp && isspace((unsigned char)*mp)) mp++;
        if (!*mp) continue;

        const char *m_start = mp;
        while (*mp && !isspace((unsigned char)*mp)) mp++;
        size_t mlen = (size_t)(mp - m_start);
        if (mlen == 0 || mlen >= 64) continue;

        char mnem[64];
        for (size_t k = 0; k < mlen; k++) mnem[k] = (char)tolower((unsigned char)m_start[k]);
        mnem[mlen] = '\0';

        /* Skip assembler data pseudo-ops if any */
        if (mnem[0] == '.') continue;

        rep->instructions++;
        void *prev = aud_map_get(&file_mnems, mnem);
        uintptr_t mcnt = (uintptr_t)prev;
        if (mcnt == 0) {
            aud_sv_push(&rep->distinct_mnem_list, mnem);
            rep->distinct_mnemonics++;
        }
        if (mcnt < UINTPTR_MAX) mcnt++;
        aud_map_set(&file_mnems, mnem, (void *)mcnt);

        while (*mp && (*mp == ' ' || *mp == '\t')) mp++;
        char *ops_no_sym = strip_comments_and_syms(mp, arch, true);

        bool fp_hit = is_fp_simd_mnemonic(mnem, arch) || operands_have_fp_simd_reg(ops_no_sym);
        bool div_hit = !fp_hit && is_div_mnemonic(mnem);
        bool ind_hit = is_indirect_branch_or_call(mnem, ops_no_sym, arch);

        if (fp_hit) {
            rep->fp_simd_count++;
            if (is_pseudo_simd_zero_copy(mnem, arch)) {
                rep->pseudo_simd_count++;
            } else {
                rep->real_fp_count++;
            }
            if (opts->pure_gpr) {
                record_file_viol(rep, "%s:0x%llx FP/SIMD forbidden in Pure-GPR: %s %s",
                                 rep->basename, (unsigned long long)insn_addr, mnem, ops_no_sym);
            }
        }
        if (div_hit) {
            rep->div_count++;
            if (opts->pure_gpr) {
                record_file_viol(rep, "%s:0x%llx hardware division forbidden in Pure-GPR: %s %s",
                                 rep->basename, (unsigned long long)insn_addr, mnem, ops_no_sym);
            }
        }
        if (ind_hit) {
            rep->indirect_br_count++;
            if (opts->pure_gpr) {
                record_file_viol(rep, "%s:0x%llx indirect branch/call forbidden in Pure-GPR: %s %s",
                                 rep->basename, (unsigned long long)insn_addr, mnem, ops_no_sym);
            }
        }

        if (is_csel_mnemonic(mnem)) rep->csel_count++;

        bool is_dir_br = is_direct_branch_mnemonic(mnem, arch);
        bool is_bwd = false;
        if (in_func && is_dir_br) {
            uint64_t target_addr = 0;
            if (extract_branch_target(ops_no_sym, &target_addr) &&
                target_addr < insn_addr && target_addr >= cur_func_addr) {
                rep->backward_branches++;
                is_bwd = true;
            }
        }

        size_t ocls = classify_op_class(mnem, arch, is_bwd, is_dir_br, ind_hit);
        rep->op_vec[ocls]++;

        if (in_func && cur_func_idx < rep->nfuncs) {
            AsmFuncRep *fn = &rep->funcs[cur_func_idx];
            fn->instructions++;
            if (is_csel_mnemonic(mnem)) fn->csel_count++;
            if (is_bwd) fn->backward_branches++;
            push_func_mnem_id(fn, fnv1a_str_u32(mnem));
        }

        update_stack_depth(mnem, ops_no_sym, arch, &cur_stack, &fn_max_stack);
        if (fn_max_stack > rep->max_stack_bytes) rep->max_stack_bytes = fn_max_stack;

        free(ops_no_sym);
    }

    for (size_t fi = 0; fi < rep->nfuncs; fi++) {
        AsmFuncRep *fn = &rep->funcs[fi];
        uint64_t seq_h = UINT64_C(14695981039346656037);
        for (size_t k = 0; k < fn->mnem_len; k++) {
            seq_h = fnv1a_u32_step_u64(seq_h, fn->mnem_ids[k]);
        }
        fn->mnem_seq_hash = seq_h;
    }

    aud_sv_sort(&rep->distinct_mnem_list);
    uint64_t prof_hash = UINT64_C(14695981039346656037);
    for (size_t ki = 0; ki < rep->distinct_mnem_list.len; ki++) {
        const char *k = rep->distinct_mnem_list.items[ki];
        uint64_t cnt = (uint64_t)(uintptr_t)aud_map_get(&file_mnems, k);
        prof_hash = fnv1a_step_u64(prof_hash, k);
        prof_hash = fnv1a_step_u64(prof_hash, "=");
        prof_hash = fnv1a_dec_u64(prof_hash, cnt);
        prof_hash = fnv1a_step_u64(prof_hash, ";");
    }
    rep->op_profile_hash = prof_hash;

    aud_sv_free(&lines);
    aud_map_free(&file_mnems, NULL);
}

static void inspect_nm_undefs(const char *path, AsmFileRep *rep, bool *tool_ok) {
    const char *nm_argv[] = { "nm", "-u", path, NULL };
    AudStr nm_out, nm_err;
    int nm_rc = -1;
    bool trunc = false;
    if (!asm_run_tool(nm_argv, &nm_out, &nm_err, &nm_rc, &trunc) || nm_rc != 0) {
        *tool_ok = false;
        record_file_viol(rep, "%s: nm -u failed (rc=%d)", rep->basename, nm_rc);
        aud_sb_free(&nm_out);
        aud_sb_free(&nm_err);
        return;
    }

    AudStrVec lines;
    aud_split_lines(nm_out.data, &lines);
    for (size_t i = 0; i < lines.len; i++) {
        char *t = aud_trim_dup(lines.items[i]);
        const char *sym = t;
        /* Handle ELF "U sym" format if present */
        if (sym[0] == 'U' && isspace((unsigned char)sym[1])) {
            sym += 2;
            while (*sym && isspace((unsigned char)*sym)) sym++;
        }
        /* Strip single Mach-O leading underscore */
        if (*sym == '_') sym++;
        if (*sym) {
            aud_sv_push(&rep->undef_symbols, sym);
        }
        free(t);
    }
    rep->undef_count = (uint64_t)rep->undef_symbols.len;
    aud_sv_free(&lines);
    aud_sb_free(&nm_out);
    aud_sb_free(&nm_err);
}

static bool is_macho_ltmp_name(const char *s) {
    if (!s || strncmp(s, "ltmp", 4) != 0 || !isdigit((unsigned char)s[4])) return false;
    for (size_t i = 5; s[i]; i++) {
        if (!isdigit((unsigned char)s[i])) return false;
    }
    return true;
}

static void resolve_macho_ltmp_names(const char *path, AsmFileRep *rep) {
    bool has_ltmp = false;
    for (size_t i = 0; i < rep->nfuncs; i++) {
        if (is_macho_ltmp_name(rep->funcs[i].name)) {
            has_ltmp = true;
            break;
        }
    }
    if (!has_ltmp) return;

    const char *nm_argv[] = { "nm", "-n", path, NULL };
    AudStr nm_out, nm_err;
    int nm_rc = -1;
    bool trunc = false;
    if (!asm_run_tool(nm_argv, &nm_out, &nm_err, &nm_rc, &trunc) || nm_rc != 0) {
        aud_sb_free(&nm_out);
        aud_sb_free(&nm_err);
        return;
    }

    AudStrVec lines;
    aud_split_lines(nm_out.data, &lines);
    for (size_t i = 0; i < rep->nfuncs; i++) {
        AsmFuncRep *fn = &rep->funcs[i];
        if (!is_macho_ltmp_name(fn->name)) continue;
        const char *best = NULL;
        bool best_global = false;
        for (size_t li = 0; li < lines.len; li++) {
            const char *p = lines.items[li];
            while (*p && isspace((unsigned char)*p)) p++;
            if (!isxdigit((unsigned char)*p)) continue;
            errno = 0;
            char *end = NULL;
            unsigned long long saddr = strtoull(p, &end, 16);
            if (errno == ERANGE || end == p || (uint64_t)saddr != fn->addr) continue;
            while (*end == ' ' || *end == '\t') end++;
            char stype = *end;
            if (stype != 'T' && stype != 't') continue;
            end++;
            while (*end == ' ' || *end == '\t') end++;
            const char *sym = end;
            if (*sym == '_') sym++;
            if (!*sym || is_macho_ltmp_name(sym)) continue;
            bool is_global = (stype == 'T');
            if (!best || (is_global && !best_global)) {
                best = sym;
                best_global = is_global;
                if (best_global) break;
            }
        }
        if (best) {
            char *clean = aud_trim_dup(best);
            if (clean && *clean) {
                free(fn->name);
                fn->name = clean;
            } else {
                free(clean);
            }
        }
    }
    aud_sv_free(&lines);
    aud_sb_free(&nm_out);
    aud_sb_free(&nm_err);
}

static void free_file_rep(AsmFileRep *r) {
    free(r->path);
    free(r->basename);
    free(r->arch);
    free(r->nearest_flow_core_pillar);
    aud_sv_free(&r->distinct_mnem_list);
    aud_sv_free(&r->undef_symbols);
    aud_sv_free(&r->violations);
    for (size_t i = 0; i < r->nfuncs; i++) {
        free(r->funcs[i].name);
        free(r->funcs[i].mnem_ids);
    }
    free(r->funcs);
}

static void collect_asm_inputs(const AudStrVec *paths, AudStrVec *out_files, AudStrVec *out_errors) {
    aud_sv_init(out_files);
    aud_sv_init(out_errors);
    AudMap seen_real;
    aud_map_init(&seen_real);

    static const char *const kSkipDirs[] = { ".git", "node_modules", ".venv", "__pycache__", NULL };
    static const char *const kObjExts[] = { ".o", NULL };

    for (size_t i = 0; i < paths->len; i++) {
        const char *raw = paths->items[i];
        char *exp = aud_expand_user(raw);
        if (aud_is_dir(exp)) {
            AudStrVec rels;
            aud_collect_files_ext(exp, kSkipDirs, 0, kObjExts, true, &rels);
            for (size_t j = 0; j < rels.len; j++) {
                char *full = aud_path_join(exp, rels.items[j]);
                char *rp = aud_realpath(full);
                const char *key = rp ? rp : full;
                if (aud_map_set(&seen_real, key, (void *)1)) {
                    aud_sv_push(out_files, full);
                }
                free(rp);
                free(full);
            }
            aud_sv_free(&rels);
        } else if (aud_is_file(exp)) {
            char *rp = aud_realpath(exp);
            const char *key = rp ? rp : exp;
            if (aud_map_set(&seen_real, key, (void *)1)) {
                aud_sv_push(out_files, exp);
            }
            free(rp);
        } else {
            aud_sv_pushf(out_errors, "path not found: %s", raw);
        }
        free(exp);
    }

    aud_sv_sort(out_files);
    aud_map_free(&seen_real, NULL);
}

typedef struct {
    AsmFileRep *reps;
    const AudStrVec *files;
    const char *objdump_bin;
    const AudAsmOpts *eff;
} AsmWorkerCtx;

static void analyze_single_object(AsmFileRep *r, const char *path, const char *objdump_bin, const AudAsmOpts *eff) {
    r->path = aud_xstrdup(path);
    r->basename = aud_xstrdup(aud_basename(r->path));
    r->arch = aud_xstrdup("unknown");
    r->convergence_tier = "host_boundary";
    r->ok = true;
    aud_sv_init(&r->distinct_mnem_list);
    aud_sv_init(&r->undef_symbols);
    aud_sv_init(&r->violations);

    size_t flen = 0;
    char *fbytes = aud_read_file(r->path, &flen);
    if (!fbytes) {
        r->ok = false;
        record_file_viol(r, "%s: failed to read file", r->basename);
        return;
    }
    r->size_bytes = (uint64_t)flen;
    aud_sha256_hex(fbytes, flen, r->sha256);
    free(fbytes);

    const char *dis_argv[] = { objdump_bin, "-d", r->path, NULL };
    AudStr dis_out, dis_err;
    int dis_rc = -1;
    bool trunc = false;
    if (!asm_run_tool(dis_argv, &dis_out, &dis_err, &dis_rc, &trunc) || dis_rc != 0) {
        r->ok = false;
        record_file_viol(r, "%s: disassembler (%s -d) failed (rc=%d)", r->basename, objdump_bin, dis_rc);
        aud_sb_free(&dis_out);
        aud_sb_free(&dis_err);
        return;
    }
    if (trunc) {
        record_file_viol(r, "%s: disassembly output truncated at %u bytes", r->basename, ASM_MAX_STDOUT);
    }

    analyze_disassembly(dis_out.data, r, eff);
    aud_sb_free(&dis_out);
    aud_sb_free(&dis_err);

    bool nm_ok = true;
    inspect_nm_undefs(r->path, r, &nm_ok);
    if (!nm_ok) r->ok = false;
    resolve_macho_ltmp_names(r->path, r);

    if (eff->pure_gpr && (r->fp_simd_count > 0 || r->div_count > 0 || r->indirect_br_count > 0)) {
        r->ok = false;
    }
    if (eff->zero_undef && r->undef_count > 0) {
        r->ok = false;
        for (size_t ui = 0; ui < r->undef_symbols.len && ui < 10; ui++) {
            record_file_viol(r, "%s: undefined external symbol `%s`",
                             r->basename, r->undef_symbols.items[ui]);
        }
    }
    if (eff->has_max_stack && r->max_stack_bytes > eff->max_stack_bytes) {
        r->ok = false;
        record_file_viol(r, "%s: stack frame %llu bytes exceeds --max-stack %llu bytes",
                         r->basename, (unsigned long long)r->max_stack_bytes,
                         (unsigned long long)eff->max_stack_bytes);
    }

    r->flow_core_candidate = (r->real_fp_count == 0 && r->div_count == 0 &&
                              r->indirect_br_count == 0 && r->fp_simd_count > 0);
    if (r->fp_simd_count == 0 && r->div_count == 0 && r->indirect_br_count == 0) {
        r->convergence_tier = "pure_gpr";
    } else if (r->real_fp_count == 0 && r->div_count == 0 && (r->fp_simd_count > 0 || r->indirect_br_count > 0)) {
        r->convergence_tier = "flag_only";
    } else if (r->real_fp_count + r->div_count <= 5 && r->indirect_br_count == 0) {
        r->convergence_tier = "micro_refactor";
    } else {
        r->convergence_tier = "host_boundary";
    }
}

static void asm_par_worker(size_t idx, void *ctx) {
    AsmWorkerCtx *w = (AsmWorkerCtx *)ctx;
    analyze_single_object(&w->reps[idx], w->files->items[idx], w->objdump_bin, w->eff);
}

static bool is_flow_core_anchor_name(const char *base) {
    if (!base || !*base) return false;
    if (strncmp(base, "test_", 5) == 0 || strncmp(base, "core_cli", 8) == 0) return false;
    return true;
}

AudJson *aud_asm_run(const AudStrVec *paths, const AudAsmOpts *opts) {
    AudAsmOpts def_opts = {0};
    const AudAsmOpts *eff = opts ? opts : &def_opts;
    const char *objdump_bin = resolve_objdump();
    size_t jobs = (eff->jobs > 0) ? (size_t)eff->jobs : 4u;
    if (jobs > 8u) jobs = 8u;

    AudStrVec files, errors;
    collect_asm_inputs(paths, &files, &errors);

    AudMap global_mnems;
    aud_map_init(&global_mnems);

    size_t nf = files.len;
    AsmFileRep *reps = aud_xcalloc(nf ? nf : 1, sizeof(AsmFileRep));

    uint64_t total_funcs = 0;
    uint64_t total_insns = 0;
    uint64_t total_back_br = 0;
    uint64_t total_csel = 0;
    uint64_t max_stack = 0;
    uint64_t total_undef = 0;
    uint64_t total_fp = 0;
    uint64_t total_pseudo_simd = 0;
    uint64_t total_real_fp = 0;
    uint64_t total_div = 0;
    uint64_t total_ind = 0;
    uint64_t flow_core_candidate_count = 0;
    uint64_t tier_pure_gpr = 0;
    uint64_t tier_flag_only = 0;
    uint64_t tier_micro_refactor = 0;
    uint64_t tier_host_boundary = 0;
    bool all_ok = (errors.len == 0 && nf > 0);
    if (nf == 0 && errors.len == 0) {
        aud_sv_push(&errors, "no .o object files found in input path(s)");
    }

    AudStrVec all_viols;
    aud_sv_init(&all_viols);
    for (size_t i = 0; i < errors.len; i++) {
        aud_sv_push(&all_viols, errors.items[i]);
    }

    if (nf > 0) {
        AsmWorkerCtx wctx = { .reps = reps, .files = &files, .objdump_bin = objdump_bin, .eff = eff };
        aud_parallel_for(nf, asm_par_worker, &wctx, jobs);
    }

    for (size_t i = 0; i < nf; i++) {
        AsmFileRep *r = &reps[i];
        for (size_t mi = 0; mi < r->distinct_mnem_list.len; mi++) {
            aud_map_set(&global_mnems, r->distinct_mnem_list.items[mi], (void *)1);
        }
        if (!r->ok) all_ok = false;
        for (size_t vi = 0; vi < r->violations.len; vi++) {
            aud_sv_push(&all_viols, r->violations.items[vi]);
        }

        if (strcmp(r->convergence_tier, "pure_gpr") == 0) tier_pure_gpr++;
        else if (strcmp(r->convergence_tier, "flag_only") == 0) tier_flag_only++;
        else if (strcmp(r->convergence_tier, "micro_refactor") == 0) tier_micro_refactor++;
        else tier_host_boundary++;

        add_u64_sat(&total_funcs, r->functions);
        add_u64_sat(&total_insns, r->instructions);
        add_u64_sat(&total_back_br, r->backward_branches);
        add_u64_sat(&total_csel, r->csel_count);
        if (r->max_stack_bytes > max_stack) max_stack = r->max_stack_bytes;
        add_u64_sat(&total_undef, r->undef_count);
        add_u64_sat(&total_fp, r->fp_simd_count);
        add_u64_sat(&total_pseudo_simd, r->pseudo_simd_count);
        add_u64_sat(&total_real_fp, r->real_fp_count);
        add_u64_sat(&total_div, r->div_count);
        add_u64_sat(&total_ind, r->indirect_br_count);
    }

    /* Optional FLOW/core anchor comparison & novel discrete primitive detection */
    AudJson *novel_j = aud_jarr();
    uint64_t novel_primitive_count = 0;
    if (eff->flow_core_dir && *eff->flow_core_dir) {
        AudStrVec fc_paths, fc_files, fc_errs;
        aud_sv_init(&fc_paths);
        aud_sv_push(&fc_paths, eff->flow_core_dir);
        collect_asm_inputs(&fc_paths, &fc_files, &fc_errs);
        size_t ncore = fc_files.len;
        if (ncore > 0) {
            AsmFileRep *core_reps = aud_xcalloc(ncore, sizeof(AsmFileRep));
            AudAsmOpts core_opts = {0};
            AsmWorkerCtx fc_ctx = { .reps = core_reps, .files = &fc_files, .objdump_bin = objdump_bin, .eff = &core_opts };
            aud_parallel_for(ncore, asm_par_worker, &fc_ctx, jobs);

            for (size_t i = 0; i < nf; i++) {
                AsmFileRep *r = &reps[i];
                if (r->fp_simd_count != 0 || r->div_count != 0 || r->indirect_br_count != 0 || r->instructions == 0) {
                    continue;
                }
                const AsmFileRep *best = NULL;
                uint64_t best_cos = 0;
                for (size_t j = 0; j < ncore; j++) {
                    const AsmFileRep *anchor = &core_reps[j];
                    if (anchor->fp_simd_count != 0 || anchor->div_count != 0 ||
                        anchor->indirect_br_count != 0 || anchor->instructions == 0) {
                        continue;
                    }
                    if (!is_flow_core_anchor_name(anchor->basename)) continue;
                    uint64_t c = op_vec_cos_bps(r->op_vec, anchor->op_vec);
                    if (!best || c > best_cos) {
                        best = anchor;
                        best_cos = c;
                    }
                }
                if (best) {
                    r->nearest_flow_core_pillar = aud_xstrdup(best->basename);
                    r->nearest_flow_core_cos_bps = best_cos;
                    if (r->instructions >= 200u && best_cos < UINT64_C(7200)) {
                        r->novel_primitive_candidate = true;
                        novel_primitive_count++;
                        AudJson *nj = aud_jobj();
                        aud_jobj_set(nj, "path", aud_jstr(r->path));
                        aud_jobj_set(nj, "basename", aud_jstr(r->basename));
                        aud_jobj_set(nj, "instructions", aud_jint((int64_t)r->instructions));
                        aud_jobj_set(nj, "nearest_flow_core_pillar", aud_jstr(r->nearest_flow_core_pillar));
                        aud_jobj_set(nj, "nearest_flow_core_cos_bps", aud_jint((int64_t)r->nearest_flow_core_cos_bps));
                        AudJson *ov = aud_jarr();
                        for (size_t k = 0; k < 8; k++) aud_jarr_push(ov, aud_jint((int64_t)r->op_vec[k]));
                        aud_jobj_set(nj, "op_vec", ov);
                        aud_jarr_push(novel_j, nj);
                    }
                }
            }
            for (size_t j = 0; j < ncore; j++) free_file_rep(&core_reps[j]);
            free(core_reps);
        }
        aud_sv_free(&fc_errs);
        aud_sv_free(&fc_files);
        aud_sv_free(&fc_paths);
    }

    /* Pseudo-SIMD 1-flag convergence candidates (-mgeneral-regs-only) */
    AudJson *cand_j = aud_jarr();
    for (size_t i = 0; i < nf; i++) {
        AsmFileRep *r = &reps[i];
        if (!r->flow_core_candidate) continue;
        flow_core_candidate_count++;
        AudJson *cj = aud_jobj();
        aud_jobj_set(cj, "path", aud_jstr(r->path));
        aud_jobj_set(cj, "basename", aud_jstr(r->basename));
        aud_jobj_set(cj, "instructions", aud_jint((int64_t)r->instructions));
        aud_jobj_set(cj, "pseudo_simd_count", aud_jint((int64_t)r->pseudo_simd_count));
        aud_jobj_set(cj, "max_stack_bytes", aud_jint((int64_t)r->max_stack_bytes));
        aud_jarr_push(cand_j, cj);
    }
    if (eff->check_convergence && flow_core_candidate_count > 0) {
        all_ok = false;
        for (size_t i = 0; i < nf; i++) {
            if (reps[i].flow_core_candidate) {
                aud_sv_pushf(&all_viols,
                             "[FLOW-CONV] %s: pseudo-SIMD zero/copy only (%llu SIMD insns, 0 real FP, 0 div, 0 indirect_br) -- add -mgeneral-regs-only",
                             reps[i].basename, (unsigned long long)reps[i].pseudo_simd_count);
            }
        }
    }

    /* Cross-basename isomorphic Pure-GPR operator clusters */
    AudMap iso_buckets;
    AudStrVec iso_keys;
    aud_map_init(&iso_buckets);
    aud_sv_init(&iso_keys);
    for (size_t i = 0; i < nf; i++) {
        AsmFileRep *r = &reps[i];
        if (r->fp_simd_count == 0 && r->div_count == 0 && r->indirect_br_count == 0 && r->instructions > 0) {
            char keybuf[160];
            snprintf(keybuf, sizeof(keybuf), "%016llx:%llu:%llu:%llu:%llu",
                     (unsigned long long)r->op_profile_hash,
                     (unsigned long long)r->functions,
                     (unsigned long long)r->instructions,
                     (unsigned long long)r->csel_count,
                     (unsigned long long)r->backward_branches);
            AudPtrVec *b = aud_map_bucket(&iso_buckets, &iso_keys, keybuf);
            aud_pv_push(b, r);
        }
    }
    aud_sv_sort(&iso_keys);

    AudJson *iso_j = aud_jarr();
    uint64_t iso_cluster_count = 0;
    for (size_t i = 0; i < iso_keys.len; i++) {
        AudPtrVec *b = aud_map_get(&iso_buckets, iso_keys.items[i]);
        if (!b || b->len <= 1) continue;
        AsmFileRep *first = (AsmFileRep *)b->items[0];
        bool has_diff_basename = false;
        for (size_t k = 1; k < b->len; k++) {
            AsmFileRep *item = (AsmFileRep *)b->items[k];
            if (strcmp(item->basename, first->basename) != 0) {
                has_diff_basename = true;
                break;
            }
        }
        if (!has_diff_basename) continue;
        iso_cluster_count++;
        char hashhex[17];
        snprintf(hashhex, sizeof(hashhex), "%016llx", (unsigned long long)first->op_profile_hash);
        uint64_t clust_max_stk = 0;
        AudJson *ifiles = aud_jarr();
        for (size_t k = 0; k < b->len; k++) {
            AsmFileRep *item = (AsmFileRep *)b->items[k];
            if (item->max_stack_bytes > clust_max_stk) clust_max_stk = item->max_stack_bytes;
            AudJson *ij = aud_jobj();
            aud_jobj_set(ij, "path", aud_jstr(item->path));
            aud_jobj_set(ij, "basename", aud_jstr(item->basename));
            aud_jobj_set(ij, "size_bytes", aud_jint((int64_t)item->size_bytes));
            aud_jobj_set(ij, "sha256", aud_jstr(item->sha256));
            aud_jarr_push(ifiles, ij);
        }
        AudJson *ig = aud_jobj();
        aud_jobj_set(ig, "op_profile_hash", aud_jstr(hashhex));
        aud_jobj_set(ig, "count", aud_jint((int64_t)b->len));
        aud_jobj_set(ig, "functions", aud_jint((int64_t)first->functions));
        aud_jobj_set(ig, "instructions", aud_jint((int64_t)first->instructions));
        aud_jobj_set(ig, "csel_count", aud_jint((int64_t)first->csel_count));
        aud_jobj_set(ig, "backward_branches", aud_jint((int64_t)first->backward_branches));
        aud_jobj_set(ig, "max_stack_bytes", aud_jint((int64_t)clust_max_stk));
        aud_jobj_set(ig, "files", ifiles);
        aud_jarr_push(iso_j, ig);

        if (eff->check_convergence) {
            all_ok = false;
            aud_sv_pushf(&all_viols,
                         "[FLOW-CONV] isomorphic Pure-GPR cluster hash=%s (%zu distinct modules, funcs=%llu, insns=%llu)",
                         hashhex, b->len,
                         (unsigned long long)first->functions,
                         (unsigned long long)first->instructions);
        }
    }
    aud_map_free_pv(&iso_buckets, NULL);
    aud_sv_free(&iso_keys);

    /* Cross-TU function-level and inlined rolling-window Pure-GPR isomorphism */
    uint64_t min_func_insns = (eff->min_func_insns > 0) ? eff->min_func_insns : UINT64_C(16);
    uint64_t min_span_insns = (eff->min_span_insns > 0) ? eff->min_span_insns : UINT64_C(24);
    if (min_span_insns < UINT64_C(8)) min_span_insns = UINT64_C(8);

    AudMap func_iso_buckets;
    AudStrVec func_iso_keys;
    aud_map_init(&func_iso_buckets);
    aud_sv_init(&func_iso_keys);
    for (size_t i = 0; i < nf; i++) {
        AsmFileRep *r = &reps[i];
        if (!is_pure_gpr_rep(r)) continue;
        for (size_t j = 0; j < r->nfuncs; j++) {
            AsmFuncRep *fn = &r->funcs[j];
            if (fn->instructions < min_func_insns) continue;
            char fkey[160];
            snprintf(fkey, sizeof(fkey), "%016llx:%llu:%llu:%llu",
                     (unsigned long long)fn->mnem_seq_hash,
                     (unsigned long long)fn->instructions,
                     (unsigned long long)fn->backward_branches,
                     (unsigned long long)fn->csel_count);
            AudPtrVec *b = aud_map_bucket(&func_iso_buckets, &func_iso_keys, fkey);
            AsmFuncRef *ref = aud_xmalloc(sizeof(*ref));
            ref->fi = i;
            ref->fn_idx = j;
            aud_pv_push(b, ref);
        }
    }
    aud_sv_sort(&func_iso_keys);

    AudJson *func_iso_j = aud_jarr();
    uint64_t func_iso_cluster_count = 0;
    for (size_t i = 0; i < func_iso_keys.len; i++) {
        AudPtrVec *b = aud_map_get(&func_iso_buckets, func_iso_keys.items[i]);
        if (!b || b->len <= 1) continue;
        const AsmFuncRef *first_ref = (const AsmFuncRef *)b->items[0];
        const AsmFileRep *first_file = &reps[first_ref->fi];
        const AsmFuncRep *first_fn = &first_file->funcs[first_ref->fn_idx];
        const AsmFuncRef *second_ref = NULL;
        for (size_t k = 1; k < b->len; k++) {
            const AsmFuncRef *cand = (const AsmFuncRef *)b->items[k];
            if (strcmp(reps[cand->fi].basename, first_file->basename) != 0) {
                second_ref = cand;
                break;
            }
        }
        if (!second_ref) continue;

        int64_t cid = (func_iso_cluster_count < (uint64_t)INT64_MAX)
                          ? (int64_t)func_iso_cluster_count
                          : -1;
        func_iso_cluster_count++;
        char hashhex[17];
        snprintf(hashhex, sizeof(hashhex), "%016llx", (unsigned long long)first_fn->mnem_seq_hash);
        AudJson *occs = aud_jarr();
        for (size_t k = 0; k < b->len; k++) {
            const AsmFuncRef *ref = (const AsmFuncRef *)b->items[k];
            AsmFileRep *rf = &reps[ref->fi];
            AsmFuncRep *rfn = &rf->funcs[ref->fn_idx];
            if (cid >= 0) rfn->func_iso_cluster_id = cid;
            AudJson *oj = aud_jobj();
            aud_jobj_set(oj, "path", aud_jstr(rf->path));
            aud_jobj_set(oj, "basename", aud_jstr(rf->basename));
            aud_jobj_set(oj, "func", aud_jstr(rfn->name ? rfn->name : ""));
            aud_jarr_push(occs, oj);
        }
        AudJson *fg = aud_jobj();
        aud_jobj_set(fg, "mnem_seq_hash", aud_jstr(hashhex));
        aud_jobj_set(fg, "count", aud_jint((int64_t)b->len));
        aud_jobj_set(fg, "instructions", aud_jint((int64_t)first_fn->instructions));
        aud_jobj_set(fg, "backward_branches", aud_jint((int64_t)first_fn->backward_branches));
        aud_jobj_set(fg, "csel_count", aud_jint((int64_t)first_fn->csel_count));
        aud_jobj_set(fg, "occurrences", occs);
        aud_jarr_push(func_iso_j, fg);

        if (eff->check_cross_tu) {
            all_ok = false;
            const AsmFileRep *sf = &reps[second_ref->fi];
            const AsmFuncRep *sfn = &sf->funcs[second_ref->fn_idx];
            aud_sv_pushf(&all_viols,
                         "[CROSS-TU-FUNC] isomorphic Pure-GPR function hash=%s (%zu occurrences, insns=%llu, back_br=%llu, csel=%llu): %s:%s <-> %s:%s",
                         hashhex, b->len,
                         (unsigned long long)first_fn->instructions,
                         (unsigned long long)first_fn->backward_branches,
                         (unsigned long long)first_fn->csel_count,
                         first_file->basename, first_fn->name ? first_fn->name : "",
                         sf->basename, sfn->name ? sfn->name : "");
        }
    }
    aud_map_free_pv(&func_iso_buckets, free);
    aud_sv_free(&func_iso_keys);

    /* Check 2: Cross-TU inlined rolling-window sub-kernel clones */
    size_t win_len = (min_span_insns <= (uint64_t)SIZE_MAX) ? (size_t)min_span_insns : SIZE_MAX;
    AudMap win_buckets;
    AudStrVec win_keys;
    aud_map_init(&win_buckets);
    aud_sv_init(&win_keys);
    for (size_t i = 0; i < nf; i++) {
        AsmFileRep *r = &reps[i];
        if (!is_pure_gpr_rep(r)) continue;
        for (size_t j = 0; j < r->nfuncs; j++) {
            AsmFuncRep *fn = &r->funcs[j];
            if (!fn->mnem_ids || fn->mnem_len < win_len) continue;
            size_t last_off = fn->mnem_len - win_len;
            for (size_t off = 0; off <= last_off; off++) {
                if (!has_min_distinct_u32(fn->mnem_ids + off, win_len, 4u)) continue;
                uint64_t wh = UINT64_C(14695981039346656037);
                for (size_t k = 0; k < win_len; k++) {
                    wh = fnv1a_u32_step_u64(wh, fn->mnem_ids[off + k]);
                }
                char wkey[17];
                snprintf(wkey, sizeof(wkey), "%016llx", (unsigned long long)wh);
                AudPtrVec *b = aud_map_bucket(&win_buckets, &win_keys, wkey);
                if (b->len >= 32u) continue;
                AsmWinRef *wref = aud_xmalloc(sizeof(*wref));
                wref->fi = i;
                wref->fn_idx = j;
                wref->off = off;
                aud_pv_push(b, wref);
            }
        }
    }
    aud_sv_sort(&win_keys);

    AudMap seen_pairs;
    aud_map_init(&seen_pairs);
    AsmInlineSpan *spans = NULL;
    size_t nspans = 0;
    size_t spans_cap = 0;
    for (size_t i = 0; i < win_keys.len; i++) {
        AudPtrVec *b = aud_map_get(&win_buckets, win_keys.items[i]);
        if (!b || b->len < 2u) continue;
        uint64_t wh = (uint64_t)strtoull(win_keys.items[i], NULL, 16);
        for (size_t p = 0; p < b->len; p++) {
            const AsmWinRef *wa = (const AsmWinRef *)b->items[p];
            for (size_t q = p + 1u; q < b->len; q++) {
                const AsmWinRef *wb = (const AsmWinRef *)b->items[q];
                if (wa->fi >= wb->fi) continue;
                const AsmFileRep *fa_rep = &reps[wa->fi];
                const AsmFileRep *fb_rep = &reps[wb->fi];
                if (strcmp(fa_rep->basename, fb_rep->basename) == 0) continue;
                const AsmFuncRep *fa = &fa_rep->funcs[wa->fn_idx];
                const AsmFuncRep *fb = &fb_rep->funcs[wb->fn_idx];
                if (!fa->mnem_ids || !fb->mnem_ids) continue;
                if (fa->func_iso_cluster_id >= 0 &&
                    fa->func_iso_cluster_id == fb->func_iso_cluster_id) {
                    continue;
                }
                if (wa->off > 0 && wb->off > 0 &&
                    fa->mnem_ids[wa->off - 1u] == fb->mnem_ids[wb->off - 1u]) {
                    continue;
                }
                if (wa->off > fa->mnem_len - win_len || wb->off > fb->mnem_len - win_len) {
                    continue;
                }
                if (memcmp(fa->mnem_ids + wa->off, fb->mnem_ids + wb->off,
                           win_len * sizeof(uint32_t)) != 0) {
                    continue;
                }
                size_t len = win_len;
                size_t max_a = fa->mnem_len - wa->off;
                size_t max_b = fb->mnem_len - wb->off;
                size_t max_len = (max_a < max_b) ? max_a : max_b;
                while (len < max_len &&
                       fa->mnem_ids[wa->off + len] == fb->mnem_ids[wb->off + len]) {
                    len++;
                }
                if (!has_min_distinct_u32(fa->mnem_ids + wa->off, len, 4u)) continue;

                char pkey[160];
                snprintf(pkey, sizeof(pkey), "%zu:%zu:%zu:%zu:%zu:%zu",
                         wa->fi, wa->fn_idx, wa->off, wb->fi, wb->fn_idx, wb->off);
                if (!aud_map_set(&seen_pairs, pkey, (void *)1)) continue;

                if (nspans == spans_cap) {
                    size_t new_cap = (spans_cap == 0) ? 32u : spans_cap;
                    if (spans_cap != 0) {
                        if (spans_cap > (SIZE_MAX / 2u) / sizeof(AsmInlineSpan)) break;
                        new_cap = spans_cap * 2u;
                    }
                    spans = aud_xrealloc(spans, new_cap * sizeof(AsmInlineSpan));
                    spans_cap = new_cap;
                }
                AsmInlineSpan *sp = &spans[nspans++];
                sp->fi_a = wa->fi;
                sp->fn_a = wa->fn_idx;
                sp->off_a = wa->off;
                sp->fi_b = wb->fi;
                sp->fn_b = wb->fn_idx;
                sp->off_b = wb->off;
                sp->span_insns = (uint64_t)len;
                sp->window_hash = wh;
                sp->basename_a = fa_rep->basename;
                sp->func_a = fa->name ? fa->name : "";
                sp->basename_b = fb_rep->basename;
                sp->func_b = fb->name ? fb->name : "";
            }
        }
    }
    aud_map_free_pv(&win_buckets, free);
    aud_sv_free(&win_keys);
    aud_map_free(&seen_pairs, NULL);

    if (nspans > 1u && spans) {
        qsort(spans, nspans, sizeof(AsmInlineSpan), cmp_inline_span);
    }
    size_t emit_spans = (spans && nspans > 0u) ? ((nspans < 64u) ? nspans : 64u) : 0u;
    AudJson *inline_iso_j = aud_jarr();
    uint64_t inline_iso_span_count = (uint64_t)emit_spans;
    if (spans) {
        for (size_t i = 0; i < emit_spans; i++) {
            const AsmInlineSpan *sp = &spans[i];
            char hashhex[17];
            snprintf(hashhex, sizeof(hashhex), "%016llx", (unsigned long long)sp->window_hash);
            AudJson *sj = aud_jobj();
            aud_jobj_set(sj, "span_insns", aud_jint((int64_t)sp->span_insns));
            aud_jobj_set(sj, "window_hash", aud_jstr(hashhex));
            aud_jobj_set(sj, "file_a", aud_jstr(reps[sp->fi_a].path));
            aud_jobj_set(sj, "basename_a", aud_jstr(sp->basename_a));
            aud_jobj_set(sj, "func_a", aud_jstr(sp->func_a));
            aud_jobj_set(sj, "start_insn_a", aud_jint((int64_t)sp->off_a));
            aud_jobj_set(sj, "file_b", aud_jstr(reps[sp->fi_b].path));
            aud_jobj_set(sj, "basename_b", aud_jstr(sp->basename_b));
            aud_jobj_set(sj, "func_b", aud_jstr(sp->func_b));
            aud_jobj_set(sj, "start_insn_b", aud_jint((int64_t)sp->off_b));
            aud_jarr_push(inline_iso_j, sj);

            if (eff->check_cross_tu) {
                all_ok = false;
                aud_sv_pushf(&all_viols,
                             "[CROSS-TU-INLINE] %s:%s+%zu <-> %s:%s+%zu span=%llu insns (win=%s)",
                             sp->basename_a, sp->func_a, sp->off_a,
                             sp->basename_b, sp->func_b, sp->off_b,
                             (unsigned long long)sp->span_insns, hashhex);
            }
        }
    }
    free(spans);

    /* Duplicate .o basename check across inputs */
    AudMap dup_buckets;
    AudStrVec dup_keys;
    aud_map_init(&dup_buckets);
    aud_sv_init(&dup_keys);
    for (size_t i = 0; i < nf; i++) {
        AudPtrVec *b = aud_map_bucket(&dup_buckets, &dup_keys, reps[i].basename);
        aud_pv_push(b, &reps[i]);
    }
    aud_sv_sort(&dup_keys);

    AudJson *dups_j = aud_jarr();
    uint64_t dup_groups = 0;
    for (size_t i = 0; i < dup_keys.len; i++) {
        AudPtrVec *b = aud_map_get(&dup_buckets, dup_keys.items[i]);
        if (!b || b->len <= 1) continue;
        dup_groups++;
        AsmFileRep *first = (AsmFileRep *)b->items[0];
        bool size_mismatch = false;
        bool sha_mismatch = false;
        AudJson *dfiles = aud_jarr();
        for (size_t k = 0; k < b->len; k++) {
            AsmFileRep *item = (AsmFileRep *)b->items[k];
            if (item->size_bytes != first->size_bytes) size_mismatch = true;
            if (strcmp(item->sha256, first->sha256) != 0) sha_mismatch = true;
            AudJson *df = aud_jobj();
            aud_jobj_set(df, "path", aud_jstr(item->path));
            aud_jobj_set(df, "size_bytes", aud_jint((int64_t)item->size_bytes));
            aud_jobj_set(df, "sha256", aud_jstr(item->sha256));
            aud_jarr_push(dfiles, df);
        }
        AudJson *dg = aud_jobj();
        aud_jobj_set(dg, "basename", aud_jstr(dup_keys.items[i]));
        aud_jobj_set(dg, "count", aud_jint((int64_t)b->len));
        aud_jobj_set(dg, "size_mismatch", aud_jbool(size_mismatch));
        aud_jobj_set(dg, "sha256_mismatch", aud_jbool(sha_mismatch));
        aud_jobj_set(dg, "files", dfiles);
        aud_jarr_push(dups_j, dg);

        if (eff->check_dups) {
            all_ok = false;
            aud_sv_pushf(&all_viols, "duplicate object basename `%s` (%zu copies, size_mismatch=%s, sha256_mismatch=%s)",
                         dup_keys.items[i], b->len,
                         size_mismatch ? "true" : "false",
                         sha_mismatch ? "true" : "false");
        }
    }
    aud_map_free_pv(&dup_buckets, NULL);
    aud_sv_free(&dup_keys);

    AudJson *files_j = aud_jarr();
    for (size_t i = 0; i < nf; i++) {
        AsmFileRep *r = &reps[i];
        AudJson *fj = aud_jobj();
        aud_jobj_set(fj, "path", aud_jstr(r->path));
        aud_jobj_set(fj, "basename", aud_jstr(r->basename));
        aud_jobj_set(fj, "arch", aud_jstr(r->arch));
        aud_jobj_set(fj, "size_bytes", aud_jint((int64_t)r->size_bytes));
        aud_jobj_set(fj, "sha256", aud_jstr(r->sha256));
        aud_jobj_set(fj, "functions", aud_jint((int64_t)r->functions));
        aud_jobj_set(fj, "instructions", aud_jint((int64_t)r->instructions));
        aud_jobj_set(fj, "distinct_mnemonics", aud_jint((int64_t)r->distinct_mnemonics));
        aud_jobj_set(fj, "backward_branches", aud_jint((int64_t)r->backward_branches));
        aud_jobj_set(fj, "csel_count", aud_jint((int64_t)r->csel_count));
        aud_jobj_set(fj, "max_stack_bytes", aud_jint((int64_t)r->max_stack_bytes));
        aud_jobj_set(fj, "undef_count", aud_jint((int64_t)r->undef_count));
        aud_jobj_set(fj, "fp_simd_count", aud_jint((int64_t)r->fp_simd_count));
        aud_jobj_set(fj, "pseudo_simd_count", aud_jint((int64_t)r->pseudo_simd_count));
        aud_jobj_set(fj, "real_fp_count", aud_jint((int64_t)r->real_fp_count));
        aud_jobj_set(fj, "div_count", aud_jint((int64_t)r->div_count));
        aud_jobj_set(fj, "indirect_br_count", aud_jint((int64_t)r->indirect_br_count));
        char hashhex[17];
        snprintf(hashhex, sizeof(hashhex), "%016llx", (unsigned long long)r->op_profile_hash);
        aud_jobj_set(fj, "op_profile_hash", aud_jstr(hashhex));
        aud_jobj_set(fj, "convergence_tier", aud_jstr(r->convergence_tier ? r->convergence_tier : "host_boundary"));
        aud_jobj_set(fj, "flow_core_candidate", aud_jbool(r->flow_core_candidate));
        if (r->nearest_flow_core_pillar) {
            aud_jobj_set(fj, "nearest_flow_core_pillar", aud_jstr(r->nearest_flow_core_pillar));
            aud_jobj_set(fj, "nearest_flow_core_cos_bps", aud_jint((int64_t)r->nearest_flow_core_cos_bps));
            aud_jobj_set(fj, "novel_primitive_candidate", aud_jbool(r->novel_primitive_candidate));
        }
        AudJson *ov = aud_jarr();
        for (size_t k = 0; k < 8; k++) aud_jarr_push(ov, aud_jint((int64_t)r->op_vec[k]));
        aud_jobj_set(fj, "op_vec", ov);
        aud_jobj_set(fj, "ok", aud_jbool(r->ok));
        aud_jobj_set(fj, "undef_symbols", aud_jarr_from_sv(&r->undef_symbols));
        aud_jobj_set(fj, "violations", aud_jarr_from_sv(&r->violations));
        aud_jarr_push(files_j, fj);
    }

    AudJson *checks_j = aud_jobj();
    aud_jobj_set(checks_j, "pure_gpr", aud_jbool(eff->pure_gpr));
    aud_jobj_set(checks_j, "zero_undef", aud_jbool(eff->zero_undef));
    aud_jobj_set(checks_j, "max_stack", eff->has_max_stack ? aud_jint((int64_t)eff->max_stack_bytes) : aud_jnull());
    aud_jobj_set(checks_j, "check_dups", aud_jbool(eff->check_dups));
    aud_jobj_set(checks_j, "check_convergence", aud_jbool(eff->check_convergence));
    aud_jobj_set(checks_j, "check_cross_tu", aud_jbool(eff->check_cross_tu));
    aud_jobj_set(checks_j, "min_func_insns", aud_jint((int64_t)min_func_insns));
    aud_jobj_set(checks_j, "min_span_insns", aud_jint((int64_t)min_span_insns));
    aud_jobj_set(checks_j, "flow_core_dir", eff->flow_core_dir ? aud_jstr(eff->flow_core_dir) : aud_jnull());

    AudJson *tiers_j = aud_jobj();
    aud_jobj_set(tiers_j, "pure_gpr", aud_jint((int64_t)tier_pure_gpr));
    aud_jobj_set(tiers_j, "flag_only", aud_jint((int64_t)tier_flag_only));
    aud_jobj_set(tiers_j, "micro_refactor", aud_jint((int64_t)tier_micro_refactor));
    aud_jobj_set(tiers_j, "host_boundary", aud_jint((int64_t)tier_host_boundary));

    AudJson *res = aud_jobj();
    aud_jobj_set(res, "pure_static", aud_jbool(true));
    aud_jobj_set(res, "executed_target_code", aud_jbool(false));
    aud_jobj_set(res, "disassembler", aud_jstr(objdump_bin));
    aud_jobj_set(res, "checks", checks_j);
    aud_jobj_set(res, "files_analyzed", aud_jint((int64_t)nf));
    aud_jobj_set(res, "functions", aud_jint((int64_t)total_funcs));
    aud_jobj_set(res, "instructions", aud_jint((int64_t)total_insns));
    aud_jobj_set(res, "distinct_mnemonics", aud_jint((int64_t)global_mnems.len));
    aud_jobj_set(res, "backward_branches", aud_jint((int64_t)total_back_br));
    aud_jobj_set(res, "csel_count", aud_jint((int64_t)total_csel));
    aud_jobj_set(res, "max_stack_bytes", aud_jint((int64_t)max_stack));
    aud_jobj_set(res, "undef_count", aud_jint((int64_t)total_undef));
    aud_jobj_set(res, "fp_simd_count", aud_jint((int64_t)total_fp));
    aud_jobj_set(res, "pseudo_simd_count", aud_jint((int64_t)total_pseudo_simd));
    aud_jobj_set(res, "real_fp_count", aud_jint((int64_t)total_real_fp));
    aud_jobj_set(res, "div_count", aud_jint((int64_t)total_div));
    aud_jobj_set(res, "indirect_br_count", aud_jint((int64_t)total_ind));
    aud_jobj_set(res, "duplicate_count", aud_jint((int64_t)dup_groups));
    aud_jobj_set(res, "isomorphic_cluster_count", aud_jint((int64_t)iso_cluster_count));
    aud_jobj_set(res, "func_iso_cluster_count", aud_jint((int64_t)func_iso_cluster_count));
    aud_jobj_set(res, "inline_iso_span_count", aud_jint((int64_t)inline_iso_span_count));
    aud_jobj_set(res, "flow_core_candidate_count", aud_jint((int64_t)flow_core_candidate_count));
    aud_jobj_set(res, "novel_primitive_count", aud_jint((int64_t)novel_primitive_count));
    aud_jobj_set(res, "tier_counts", tiers_j);
    aud_jobj_set(res, "ok", aud_jbool(all_ok));
    aud_jobj_set(res, "violations", aud_jarr_from_sv(&all_viols));
    aud_jobj_set(res, "duplicates", dups_j);
    aud_jobj_set(res, "isomorphic_clusters", iso_j);
    aud_jobj_set(res, "func_iso_clusters", func_iso_j);
    aud_jobj_set(res, "inline_iso_spans", inline_iso_j);
    aud_jobj_set(res, "flow_core_candidates", cand_j);
    aud_jobj_set(res, "novel_primitives", novel_j);
    aud_jobj_set(res, "files", files_j);

    for (size_t i = 0; i < nf; i++) free_file_rep(&reps[i]);
    free(reps);
    aud_map_free(&global_mnems, NULL);
    aud_sv_free(&all_viols);
    aud_sv_free(&files);
    aud_sv_free(&errors);
    return res;
}
