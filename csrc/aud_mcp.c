#include "auditor.h"

#ifndef AUD_WASM_FREESTANDING

#include <stdio.h>
#include <stdlib.h>

static AudJson *mcp_error_resp(const AudJson *id, int code, const char *msg) {
    AudJson *resp = aud_jobj();
    aud_jobj_set(resp, "jsonrpc", aud_jstr("2.0"));
    aud_jobj_set(resp, "id", id ? aud_jclone(id) : aud_jnull());
    AudJson *err = aud_jobj();
    aud_jobj_set(err, "code", aud_jint((int64_t)code));
    aud_jobj_set(err, "message", aud_jstr(msg ? msg : "error"));
    aud_jobj_set(resp, "error", err);
    return resp;
}

static AudJson *mcp_result_resp(const AudJson *id, AudJson *result) {
    AudJson *resp = aud_jobj();
    aud_jobj_set(resp, "jsonrpc", aud_jstr("2.0"));
    aud_jobj_set(resp, "id", id ? aud_jclone(id) : aud_jnull());
    aud_jobj_set(resp, "result", result ? result : aud_jobj());
    return resp;
}

static AudJson *mcp_tool_text(AudJson *payload, bool is_error) {
    AudJson *res = aud_jobj();
    AudJson *content = aud_jarr();
    AudJson *item = aud_jobj();
    aud_jobj_set(item, "type", aud_jstr("text"));
    char *txt = payload ? aud_json_dump(payload, false, false) : aud_xstrdup("{}");
    aud_jobj_set(item, "text", aud_jstr(txt ? txt : "{}"));
    free(txt);
    aud_jarr_push(content, item);
    aud_jobj_set(res, "content", content);
    aud_jobj_set(res, "isError", aud_jbool(is_error));
    aud_jfree(payload);
    return res;
}

static AudJson *mcp_tool_err_msg(const char *msg) {
    AudJson *o = aud_jobj();
    aud_jobj_set(o, "error", aud_jstr(msg ? msg : "invalid arguments"));
    return mcp_tool_text(o, true);
}

static size_t clamp_offset(const AudJson *args) {
    int64_t v = args ? aud_jobj_int(args, "offset", 0) : 0;
    if (v <= 0) return 0u;
    return (size_t)v;
}

static size_t clamp_limit(const AudJson *args) {
    int64_t v = args ? aud_jobj_int(args, "limit", 20) : 20;
    if (v <= 0) return 20u;
    if (v > 100) return 100u;
    return (size_t)v;
}

static AudJson *paginate_array(const AudJson *arr, const char *tool_name,
                               const AudJson *base_args, size_t offset, size_t limit,
                               bool *out_has_more, AudJson **out_next_call) {
    AudJson *page = aud_jarr();
    size_t total = (arr && arr->kind == AUD_JSON_ARR) ? arr->u.arr.len : 0u;
    size_t start = (offset < total) ? offset : total;
    size_t end = start + limit;
    if (end > total || end < start) end = total;
    if (arr && arr->kind == AUD_JSON_ARR) {
        for (size_t i = start; i < end; i++) {
            aud_jarr_push(page, aud_jclone(arr->u.arr.items[i]));
        }
    }
    bool more = (end < total);
    if (out_has_more) *out_has_more = more;
    if (out_next_call) {
        if (more && tool_name) {
            AudJson *nc = aud_jobj();
            aud_jobj_set(nc, "tool", aud_jstr(tool_name));
            AudJson *nargs = base_args ? aud_jclone(base_args) : aud_jobj();
            aud_jobj_set(nargs, "offset", aud_jint((int64_t)end));
            aud_jobj_set(nargs, "limit", aud_jint((int64_t)limit));
            aud_jobj_set(nc, "arguments", nargs);
            *out_next_call = nc;
        } else {
            *out_next_call = aud_jnull();
        }
    }
    return page;
}

static AudJson *mk_prop_str(const char *desc) {
    AudJson *p = aud_jobj();
    aud_jobj_set(p, "type", aud_jstr("string"));
    aud_jobj_set(p, "description", aud_jstr(desc));
    return p;
}

static AudJson *mk_prop_int(const char *desc) {
    AudJson *p = aud_jobj();
    aud_jobj_set(p, "type", aud_jstr("integer"));
    aud_jobj_set(p, "description", aud_jstr(desc));
    return p;
}

static AudJson *mk_prop_bool(const char *desc) {
    AudJson *p = aud_jobj();
    aud_jobj_set(p, "type", aud_jstr("boolean"));
    aud_jobj_set(p, "description", aud_jstr(desc));
    return p;
}

static AudJson *build_tools_list(void) {
    AudJson *res = aud_jobj();
    AudJson *tools = aud_jarr();

    /* 1. auditor_phase_snippet */
    {
        AudJson *t = aud_jobj();
        aud_jobj_set(t, "name", aud_jstr("auditor_phase_snippet"));
        aud_jobj_set(t, "description",
                     aud_jstr("Analyze a C snippet for Compression-to-NP phase (carry-aware MC, stripped a-MDL, F2-Gauss vs Z3 QF_BV, provenance)."));
        AudJson *s = aud_jobj();
        aud_jobj_set(s, "type", aud_jstr("object"));
        AudJson *props = aud_jobj();
        aud_jobj_set(props, "src", mk_prop_str("C source snippet to analyze."));
        aud_jobj_set(props, "name", mk_prop_str("Optional display filename (default snippet.c)."));
        aud_jobj_set(props, "timeout_ms", mk_prop_int("Optional Z3 QF_BV timeout in ms (default 35)."));
        aud_jobj_set(s, "properties", props);
        AudJson *req = aud_jarr();
        aud_jarr_push(req, aud_jstr("src"));
        aud_jobj_set(s, "required", req);
        aud_jobj_set(t, "inputSchema", s);
        aud_jarr_push(tools, t);
    }

    /* 2. auditor_h1_probe */
    {
        AudJson *t = aud_jobj();
        aud_jobj_set(t, "name", aud_jstr("auditor_h1_probe"));
        aud_jobj_set(t, "description",
                     aud_jstr("Run the synthetic H^1 != 0 frustrated 3-cycle sheaf obstruction probe (locally SAT, globally UNSAT)."));
        AudJson *s = aud_jobj();
        aud_jobj_set(s, "type", aud_jstr("object"));
        AudJson *props = aud_jobj();
        aud_jobj_set(props, "timeout_ms", mk_prop_int("Optional Z3 timeout in ms (default 200)."));
        aud_jobj_set(s, "properties", props);
        aud_jobj_set(t, "inputSchema", s);
        aud_jarr_push(tools, t);
    }

    /* 3. auditor_bug_check */
    {
        AudJson *t = aud_jobj();
        aud_jobj_set(t, "name", aud_jstr("auditor_bug_check"));
        aud_jobj_set(t, "description",
                     aud_jstr("Run LLVM SSA + Z3 QF_BV bug hunt on a C/C++ file or directory with context-safe pagination."));
        AudJson *s = aud_jobj();
        aud_jobj_set(s, "type", aud_jstr("object"));
        AudJson *props = aud_jobj();
        aud_jobj_set(props, "path", mk_prop_str("Path to C/C++ file or directory."));
        aud_jobj_set(props, "check_nsw", mk_prop_bool("Enable signed NSW overflow checks (default true)."));
        aud_jobj_set(props, "offset", mk_prop_int("Pagination offset (default 0)."));
        aud_jobj_set(props, "limit", mk_prop_int("Page size, 1..100 (default 20)."));
        aud_jobj_set(s, "properties", props);
        AudJson *req = aud_jarr();
        aud_jarr_push(req, aud_jstr("path"));
        aud_jobj_set(s, "required", req);
        aud_jobj_set(t, "inputSchema", s);
        aud_jarr_push(tools, t);
    }

    /* 4. auditor_mdl_check */
    {
        AudJson *t = aud_jobj();
        aud_jobj_set(t, "name", aud_jstr("auditor_mdl_check"));
        aud_jobj_set(t, "description",
                     aud_jstr("Run structural a-MDL duplicate/clone detection on a directory with context-safe pagination."));
        AudJson *s = aud_jobj();
        aud_jobj_set(s, "type", aud_jstr("object"));
        AudJson *props = aud_jobj();
        aud_jobj_set(props, "path", mk_prop_str("Directory path to inspect."));
        aud_jobj_set(props, "intra", mk_prop_bool("Enable intra-repo clone detection (default true)."));
        aud_jobj_set(props, "offset", mk_prop_int("Pagination offset (default 0)."));
        aud_jobj_set(props, "limit", mk_prop_int("Page size, 1..100 (default 20)."));
        aud_jobj_set(s, "properties", props);
        AudJson *req = aud_jarr();
        aud_jarr_push(req, aud_jstr("path"));
        aud_jobj_set(s, "required", req);
        aud_jobj_set(t, "inputSchema", s);
        aud_jarr_push(tools, t);
    }

    /* 5. auditor_scan_repo */
    {
        AudJson *t = aud_jobj();
        aud_jobj_set(t, "name", aud_jstr("auditor_scan_repo"));
        aud_jobj_set(t, "description",
                     aud_jstr("Run 6-rule pure-static repository hygiene audit (with optional LLVM bug scan) and paginated proofs."));
        AudJson *s = aud_jobj();
        aud_jobj_set(s, "type", aud_jstr("object"));
        AudJson *props = aud_jobj();
        aud_jobj_set(props, "path", mk_prop_str("Repository directory path."));
        aud_jobj_set(props, "bugs", mk_prop_bool("Also run LLVM SSA bug hunter (default false)."));
        aud_jobj_set(props, "offset", mk_prop_int("Pagination offset (default 0)."));
        aud_jobj_set(props, "limit", mk_prop_int("Page size, 1..100 (default 20)."));
        aud_jobj_set(s, "properties", props);
        AudJson *req = aud_jarr();
        aud_jarr_push(req, aud_jstr("path"));
        aud_jobj_set(s, "required", req);
        aud_jobj_set(t, "inputSchema", s);
        aud_jarr_push(tools, t);
    }

    aud_jobj_set(res, "tools", tools);
    return res;
}

static AudJson *call_phase_snippet(const AudJson *args) {
    const char *src = args ? aud_jobj_str(args, "src", NULL) : NULL;
    if (!src || !*src) return mcp_tool_err_msg("missing required string argument: src");
    const char *name = args ? aud_jobj_str(args, "name", "snippet.c") : "snippet.c";
    int64_t tmo_i = args ? aud_jobj_int(args, "timeout_ms", 35) : 35;
    unsigned tmo = (tmo_i > 0 && tmo_i <= 10000) ? (unsigned)tmo_i : 35u;
    AudJson *out = aud_phase_analyze_buf(src, name, tmo);
    if (!out) return mcp_tool_err_msg("phase analysis failed");
    return mcp_tool_text(out, false);
}

static AudJson *call_h1_probe(const AudJson *args) {
    int64_t tmo_i = args ? aud_jobj_int(args, "timeout_ms", 200) : 200;
    unsigned tmo = (tmo_i > 0 && tmo_i <= 10000) ? (unsigned)tmo_i : 200u;
    AudJson *out = aud_phase_check_h1_cycle3(tmo);
    if (!out) return mcp_tool_err_msg("h1 probe failed");
    aud_jobj_set(out, "provenance", aud_jstr("z3_exact"));
    return mcp_tool_text(out, false);
}

static AudJson *call_bug_check(const AudJson *args) {
    const char *path = args ? aud_jobj_str(args, "path", NULL) : NULL;
    if (!path || !*path) return mcp_tool_err_msg("missing required string argument: path");
    bool check_nsw = args ? aud_jobj_bool(args, "check_nsw", true) : true;
    size_t offset = clamp_offset(args);
    size_t limit = clamp_limit(args);

    AudBugOpts opts;
    memset(&opts, 0, sizeof(opts));
    opts.check_nsw = check_nsw;
    AudJson *bj = aud_hunt_bugs(path, &opts);
    if (!bj) return mcp_tool_err_msg("aud_hunt_bugs failed");

    AudJson *fnds = aud_jobj_get(bj, "findings");
    size_t total = (fnds && fnds->kind == AUD_JSON_ARR) ? fnds->u.arr.len : 0u;
    bool has_more = false;
    AudJson *next_call = NULL;
    AudJson *page = paginate_array(fnds, "auditor_bug_check", args, offset, limit, &has_more, &next_call);

    AudJson *out = aud_jobj();
    aud_jobj_set(out, "provenance", aud_jstr("llvm_z3_exact"));
    aud_jobj_set(out, "path", aud_jstr(path));
    aud_jobj_set(out, "files_compiled", aud_jint(aud_jobj_int(bj, "files_compiled", 0)));
    aud_jobj_set(out, "files_skipped", aud_jint(aud_jobj_int(bj, "files_skipped", 0)));
    aud_jobj_set(out, "functions_analyzed", aud_jint(aud_jobj_int(bj, "functions_analyzed", 0)));
    aud_jobj_set(out, "total", aud_jint((int64_t)total));
    aud_jobj_set(out, "offset", aud_jint((int64_t)offset));
    aud_jobj_set(out, "limit", aud_jint((int64_t)limit));
    aud_jobj_set(out, "has_more", aud_jbool(has_more));
    aud_jobj_set(out, "next_call", next_call);
    aud_jobj_set(out, "findings", page);
    aud_jfree(bj);
    return mcp_tool_text(out, false);
}

static AudJson *call_mdl_check(const AudJson *args) {
    const char *path = args ? aud_jobj_str(args, "path", NULL) : NULL;
    if (!path || !*path) return mcp_tool_err_msg("missing required string argument: path");
    bool intra = args ? aud_jobj_bool(args, "intra", true) : true;
    size_t offset = clamp_offset(args);
    size_t limit = clamp_limit(args);

    AudStrVec roots;
    aud_sv_init(&roots);
    aud_sv_push(&roots, path);
    AudMdlOpts opts = {
        .roots = &roots,
        .top_pairs = 200u,
        .max_ncd_eval = 500u,
        .strict = false
    };
    AudJson *mj = aud_mdl_run_ex(&opts, intra);
    aud_sv_free(&roots);
    if (!mj) return mcp_tool_err_msg("aud_mdl_run_ex failed");

    AudJson *pairs = aud_jobj_get(mj, "pairs");
    size_t total = (pairs && pairs->kind == AUD_JSON_ARR) ? pairs->u.arr.len : 0u;
    bool has_more = false;
    AudJson *next_call = NULL;
    AudJson *page = paginate_array(pairs, "auditor_mdl_check", args, offset, limit, &has_more, &next_call);

    AudJson *out = aud_jobj();
    aud_jobj_set(out, "provenance", aud_jstr("alpha_mdl_exact"));
    aud_jobj_set(out, "path", aud_jstr(path));
    aud_jobj_set(out, "raw_bytes", aud_jint(aud_jobj_int(mj, "raw_bytes", 0)));
    aud_jobj_set(out, "fast_mdl_bytes", aud_jint(aud_jobj_int(mj, "fast_mdl_bytes", 0)));
    aud_jobj_set(out, "duplicate_pairs", aud_jint(aud_jobj_int(mj, "duplicate_pairs", 0)));
    aud_jobj_set(out, "total", aud_jint((int64_t)total));
    aud_jobj_set(out, "offset", aud_jint((int64_t)offset));
    aud_jobj_set(out, "limit", aud_jint((int64_t)limit));
    aud_jobj_set(out, "has_more", aud_jbool(has_more));
    aud_jobj_set(out, "next_call", next_call);
    aud_jobj_set(out, "pairs", page);
    aud_jfree(mj);
    return mcp_tool_text(out, false);
}

static AudJson *call_scan_repo(const AudJson *args) {
    const char *path = args ? aud_jobj_str(args, "path", NULL) : NULL;
    if (!path || !*path) return mcp_tool_err_msg("missing required string argument: path");
    bool bugs = args ? aud_jobj_bool(args, "bugs", false) : false;
    size_t offset = clamp_offset(args);
    size_t limit = clamp_limit(args);

    AudFactBase *fb = aud_extract_repo_facts(path, true, true);
    if (!fb) return mcp_tool_err_msg("aud_extract_repo_facts failed");
    AudProverResult *pr = aud_run_static_proofs(fb);
    if (!pr) {
        aud_fact_base_free(fb);
        return mcp_tool_err_msg("aud_run_static_proofs failed");
    }
    AudJson *pj = aud_prover_to_json(pr);
    AudJson *proofs = pj ? aud_jobj_get(pj, "proofs") : NULL;
    size_t total = (proofs && proofs->kind == AUD_JSON_ARR) ? proofs->u.arr.len : 0u;
    bool has_more = false;
    AudJson *next_call = NULL;
    AudJson *page = paginate_array(proofs, "auditor_scan_repo", args, offset, limit, &has_more, &next_call);

    AudJson *out = aud_jobj();
    aud_jobj_set(out, "provenance", aud_jstr(bugs ? "static_plus_llvm_z3" : "pure_static_exact"));
    aud_jobj_set(out, "repo_name", aud_jstr(aud_basename(path)));
    aud_jobj_set(out, "proved", aud_jint((int64_t)pr->proved));
    aud_jobj_set(out, "violated", aud_jint((int64_t)pr->violated));
    aud_jobj_set(out, "not_applicable", aud_jint((int64_t)pr->not_applicable));
    aud_jobj_set(out, "total", aud_jint((int64_t)total));
    aud_jobj_set(out, "offset", aud_jint((int64_t)offset));
    aud_jobj_set(out, "limit", aud_jint((int64_t)limit));
    aud_jobj_set(out, "has_more", aud_jbool(has_more));
    aud_jobj_set(out, "next_call", next_call);
    aud_jobj_set(out, "proofs", page);

    if (bugs) {
        AudBugOpts bopts;
        memset(&bopts, 0, sizeof(bopts));
        bopts.check_nsw = true;
        AudJson *bj = aud_hunt_bugs(path, &bopts);
        if (bj) {
            AudJson *fnds = aud_jobj_get(bj, "findings");
            aud_jobj_set(out, "bug_findings_count",
                         aud_jint((int64_t)((fnds && fnds->kind == AUD_JSON_ARR) ? fnds->u.arr.len : 0u)));
            aud_jfree(bj);
        }
    }

    aud_jfree(pj);
    aud_prover_result_free(pr);
    aud_fact_base_free(fb);
    return mcp_tool_text(out, false);
}

char *aud_mcp_handle_line(const char *line) {
    if (!line || !*line) return NULL;
    AudJson *req = aud_json_parse(line);
    if (!req || req->kind != AUD_JSON_OBJ) {
        aud_jfree(req);
        AudJson *err = mcp_error_resp(NULL, -32700, "Parse error");
        char *s = aud_json_dump(err, false, false);
        aud_jfree(err);
        return s;
    }

    const AudJson *id = aud_jobj_get(req, "id");
    const char *method = aud_jobj_str(req, "method", NULL);
    if (!method || !*method) {
        AudJson *err = mcp_error_resp(id, -32600, "Invalid Request: missing method");
        char *s = aud_json_dump(err, false, false);
        aud_jfree(err);
        aud_jfree(req);
        return s;
    }

    /* Notifications never receive a JSON-RPC response */
    if (aud_starts_with(method, "notifications/")) {
        aud_jfree(req);
        return NULL;
    }

    AudJson *resp = NULL;
    if (strcmp(method, "initialize") == 0) {
        AudJson *res = aud_jobj();
        aud_jobj_set(res, "protocolVersion", aud_jstr("2024-11-05"));
        AudJson *caps = aud_jobj();
        aud_jobj_set(caps, "tools", aud_jobj());
        aud_jobj_set(res, "capabilities", caps);
        AudJson *info = aud_jobj();
        aud_jobj_set(info, "name", aud_jstr("auditor"));
        aud_jobj_set(info, "version", aud_jstr(AUD_VERSION));
        aud_jobj_set(res, "serverInfo", info);
        resp = mcp_result_resp(id, res);
    } else if (strcmp(method, "ping") == 0) {
        resp = mcp_result_resp(id, aud_jobj());
    } else if (strcmp(method, "tools/list") == 0) {
        resp = mcp_result_resp(id, build_tools_list());
    } else if (strcmp(method, "tools/call") == 0) {
        AudJson *params = aud_jobj_get(req, "params");
        const char *name = (params && params->kind == AUD_JSON_OBJ)
            ? aud_jobj_str(params, "name", NULL) : NULL;
        AudJson *args = (params && params->kind == AUD_JSON_OBJ)
            ? aud_jobj_get(params, "arguments") : NULL;
        if (!name || !*name) {
            resp = mcp_error_resp(id, -32602, "Invalid params: missing tool name");
        } else if (strcmp(name, "auditor_phase_snippet") == 0) {
            resp = mcp_result_resp(id, call_phase_snippet(args));
        } else if (strcmp(name, "auditor_h1_probe") == 0) {
            resp = mcp_result_resp(id, call_h1_probe(args));
        } else if (strcmp(name, "auditor_bug_check") == 0) {
            resp = mcp_result_resp(id, call_bug_check(args));
        } else if (strcmp(name, "auditor_mdl_check") == 0) {
            resp = mcp_result_resp(id, call_mdl_check(args));
        } else if (strcmp(name, "auditor_scan_repo") == 0) {
            resp = mcp_result_resp(id, call_scan_repo(args));
        } else {
            resp = mcp_error_resp(id, -32601, "Method/tool not found");
        }
    } else {
        resp = mcp_error_resp(id, -32601, "Method not found");
    }

    char *out = aud_json_dump(resp, false, false);
    aud_jfree(resp);
    aud_jfree(req);
    return out;
}

int aud_cmd_mcp(int argc, char **argv) {
    for (int i = 2; i < argc; i++) {
        if (strcmp(argv[i], "-h") == 0 || strcmp(argv[i], "--help") == 0) {
            printf("Usage: auditor mcp\n"
                   "Run Auditor v%s as a pure-C17 stdio JSON-RPC 2.0 MCP server (2024-11-05).\n"
                   "Tools: auditor_phase_snippet, auditor_h1_probe, auditor_bug_check, auditor_mdl_check, auditor_scan_repo.\n",
                   AUD_VERSION);
            return 0;
        }
        fprintf(stderr, "error: unknown option %s\n", argv[i]);
        return 2;
    }

    AudStr line;
    aud_sb_init(&line);
    for (;;) {
        int ch = fgetc(stdin);
        if (ch == EOF) {
            if (line.len > 0u) {
                char *resp = aud_mcp_handle_line(line.data);
                if (resp) {
                    fputs(resp, stdout);
                    fputc('\n', stdout);
                    fflush(stdout);
                    free(resp);
                }
            }
            break;
        }
        if (ch == '\n') {
            if (line.len > 0u) {
                char *resp = aud_mcp_handle_line(line.data);
                if (resp) {
                    fputs(resp, stdout);
                    fputc('\n', stdout);
                    fflush(stdout);
                    free(resp);
                }
            }
            line.len = 0u;
            if (line.data) line.data[0] = '\0';
        } else if (ch != '\r') {
            aud_sb_putc(&line, (char)ch);
        }
    }
    aud_sb_free(&line);
    return 0;
}

#endif /* !AUD_WASM_FREESTANDING */
