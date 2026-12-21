//! Built-in JavaScript standard library and browser/DOM global type models.
//!
//! Dynamic runtime boundaries (`JSON.parse`, `eval`, `Proxy`) return explicit `Dynamic`
//! rather than surrendering to silent `any` (see `AGENTS.md` §1.3).

use std::collections::{BTreeMap, HashMap};
use std::sync::OnceLock;

use jscheck_types::{ClassId, Solver, Span, TypeId, TypeScheme};

use crate::dts::analyze_dts_source;
use crate::infer::BindingEntry;
use crate::module::ModuleSummary;

static DOM_LIB_SUMMARY: OnceLock<ModuleSummary> = OnceLock::new();

/// Built-in browser DOM & Web Platform API declarations compiled once from `libs/dom.d.ts`.
pub(crate) fn dom_lib_summary() -> &'static ModuleSummary {
    DOM_LIB_SUMMARY
        .get_or_init(|| analyze_dts_source(include_str!("libs/dom.d.ts"), "lib.dom.d.ts"))
}

fn insert_mono(globals: &mut HashMap<String, BindingEntry>, name: &str, ty: TypeId) {
    globals
        .entry(name.to_string())
        .or_insert(BindingEntry::Mono(ty));
}

fn insert_poly(globals: &mut HashMap<String, BindingEntry>, name: &str, body: TypeId) {
    globals
        .entry(name.to_string())
        .or_insert(BindingEntry::Poly(TypeScheme { level: 0, body }));
}

/// Populate core JavaScript global bindings into `globals` and `global_classes`.
pub(crate) fn populate_builtins(
    solver: &mut Solver,
    globals: &mut HashMap<String, BindingEntry>,
    global_classes: &mut HashMap<String, ClassId>,
) {
    let span = Span::default();
    let num = solver.arena.number();
    let str_ty = solver.arena.string();
    let bool_ty = solver.arena.boolean();
    let undef = solver.arena.undefined();
    let unknown = solver.arena.unknown();
    let dynamic = solver.arena.dynamic();
    let never = solver.arena.never();

    // Primitive coercion functions & numeric globals.
    let fn_to_str = solver.arena.func_with_rest(vec![], Some(unknown), str_ty);
    let fn_to_num = solver.arena.func_with_rest(vec![], Some(unknown), num);
    let fn_to_bool = solver.arena.func_with_rest(vec![], Some(unknown), bool_ty);
    let fn_to_undef = solver.arena.func_with_rest(vec![], Some(unknown), undef);
    let fn_to_dyn = solver.arena.func_with_rest(vec![], Some(unknown), dynamic);

    insert_mono(globals, "String", fn_to_str);
    insert_mono(globals, "Number", fn_to_num);
    insert_mono(globals, "Boolean", fn_to_bool);
    insert_mono(globals, "parseInt", fn_to_num);
    insert_mono(globals, "parseFloat", fn_to_num);
    insert_mono(globals, "isNaN", fn_to_bool);
    insert_mono(globals, "isFinite", fn_to_bool);
    insert_mono(globals, "NaN", num);
    insert_mono(globals, "Infinity", num);
    insert_mono(globals, "encodeURI", fn_to_str);
    insert_mono(globals, "decodeURI", fn_to_str);
    insert_mono(globals, "encodeURIComponent", fn_to_str);
    insert_mono(globals, "decodeURIComponent", fn_to_str);

    // Explicit Dynamic boundaries (`eval`, `Proxy`, `JSON.parse`).
    insert_mono(globals, "eval", fn_to_dyn);
    insert_mono(globals, "Proxy", fn_to_dyn);

    let mut json_fields = BTreeMap::new();
    json_fields.insert("parse".to_string(), fn_to_dyn);
    json_fields.insert("stringify".to_string(), fn_to_str);
    let json_obj = solver.arena.object(json_fields, false);
    insert_mono(globals, "JSON", json_obj);

    // Math
    let mut math_fields = BTreeMap::new();
    for constant in ["PI", "E", "LN2", "LN10", "SQRT2"] {
        math_fields.insert(constant.to_string(), num);
    }
    for method in [
        "abs", "acos", "asin", "atan", "atan2", "cbrt", "ceil", "clz32", "cos", "exp", "floor",
        "fround", "hypot", "imul", "log", "log10", "log2", "max", "min", "pow", "random", "round",
        "sign", "sin", "sqrt", "tan", "trunc",
    ] {
        math_fields.insert(method.to_string(), fn_to_num);
    }
    let math_obj = solver.arena.object(math_fields, false);
    insert_mono(globals, "Math", math_obj);

    // Object
    let str_arr = solver.arena.array(str_ty);
    let unknown_arr = solver.arena.array(unknown);
    let unknown_2d = solver.arena.array(unknown_arr);
    let (_, freeze_t) = solver.arena.fresh_var(1, span);
    let freeze_fn = solver.arena.func(vec![freeze_t], freeze_t);
    let mut obj_fields = BTreeMap::new();
    obj_fields.insert(
        "keys".to_string(),
        solver.arena.func(vec![unknown], str_arr),
    );
    obj_fields.insert(
        "values".to_string(),
        solver.arena.func(vec![unknown], unknown_arr),
    );
    obj_fields.insert(
        "entries".to_string(),
        solver.arena.func(vec![unknown], unknown_2d),
    );
    obj_fields.insert("assign".to_string(), fn_to_dyn);
    obj_fields.insert("freeze".to_string(), freeze_fn);
    obj_fields.insert("fromEntries".to_string(), fn_to_dyn);
    obj_fields.insert("hasOwn".to_string(), fn_to_bool);
    let obj_global = solver.arena.object(obj_fields, true);
    let obj_ctor = solver.arena.func_with_rest(vec![], Some(unknown), dynamic);
    let obj_inter = solver.arena.inter(vec![obj_ctor, obj_global]);
    insert_poly(globals, "Object", obj_inter);

    // Array constructor + static methods
    let mut arr_fields = BTreeMap::new();
    arr_fields.insert("isArray".to_string(), fn_to_bool);
    arr_fields.insert(
        "from".to_string(),
        solver
            .arena
            .func_with_rest(vec![], Some(unknown), unknown_arr),
    );
    let (_, of_t) = solver.arena.fresh_var(1, span);
    let of_arr = solver.arena.array(of_t);
    arr_fields.insert(
        "of".to_string(),
        solver.arena.func_with_rest(vec![], Some(of_t), of_arr),
    );
    let arr_global = solver.arena.object(arr_fields, true);
    let arr_ctor = solver
        .arena
        .func_with_rest(vec![], Some(unknown), unknown_arr);
    let arr_inter = solver.arena.inter(vec![arr_ctor, arr_global]);
    insert_poly(globals, "Array", arr_inter);

    // Promise constructor + static methods (`new Promise(...)`, `Promise.resolve`, `Promise.reject`, `Promise.all`)
    let (_, res_t) = solver.arena.fresh_var(1, span);
    let prom_res_t = solver.arena.promise(res_t);
    let resolve_fn = solver.arena.func(vec![res_t], prom_res_t);
    let prom_never = solver.arena.promise(never);
    let reject_fn = solver
        .arena
        .func_with_rest(vec![], Some(unknown), prom_never);
    let prom_unknown_arr = solver.arena.promise(unknown_arr);
    let all_fn = solver.arena.func(vec![unknown], prom_unknown_arr);
    let prom_unknown = solver.arena.promise(unknown);
    let mut promise_fields = BTreeMap::new();
    promise_fields.insert("resolve".to_string(), resolve_fn);
    promise_fields.insert("reject".to_string(), reject_fn);
    promise_fields.insert("all".to_string(), all_fn);
    promise_fields.insert("allSettled".to_string(), all_fn);
    promise_fields.insert(
        "race".to_string(),
        solver.arena.func(vec![unknown], prom_unknown),
    );
    promise_fields.insert(
        "any".to_string(),
        solver.arena.func(vec![unknown], prom_unknown),
    );
    let promise_global = solver.arena.object(promise_fields, true);
    let promise_ctor = solver
        .arena
        .func_with_rest(vec![], Some(unknown), prom_unknown);
    let promise_inter = solver.arena.inter(vec![promise_ctor, promise_global]);
    insert_poly(globals, "Promise", promise_inter);

    // Error class
    let error_cid = solver.arena.alloc_class("Error", None);
    global_classes
        .entry("Error".to_string())
        .or_insert(error_cid);
    let mut err_fields = BTreeMap::new();
    err_fields.insert("message".to_string(), str_ty);
    err_fields.insert("name".to_string(), str_ty);
    let str_or_undef = solver.arena.union(vec![str_ty, undef]);
    err_fields.insert("stack".to_string(), str_or_undef);
    let err_inst = solver.arena.class_instance(err_fields, error_cid);
    let err_ctor = solver.arena.func_with_rest(vec![], Some(unknown), err_inst);
    insert_mono(globals, "Error", err_ctor);

    // Map & Set constructors
    let map_cid = solver.arena.alloc_class("Map", None);
    global_classes.entry("Map".to_string()).or_insert(map_cid);
    let (_, map_k) = solver.arena.fresh_var(1, span);
    let (_, map_v) = solver.arena.fresh_var(1, span);
    let map_v_or_undef = solver.arena.union(vec![map_v, undef]);
    let mut map_fields = BTreeMap::new();
    map_fields.insert("size".to_string(), num);
    map_fields.insert(
        "get".to_string(),
        solver.arena.func(vec![map_k], map_v_or_undef),
    );
    map_fields.insert("has".to_string(), solver.arena.func(vec![map_k], bool_ty));
    map_fields.insert(
        "delete".to_string(),
        solver.arena.func(vec![map_k], bool_ty),
    );
    map_fields.insert("clear".to_string(), solver.arena.func(vec![], undef));
    let map_inst_placeholder = solver.arena.fresh_var(1, span).1;
    map_fields.insert(
        "set".to_string(),
        solver.arena.func(vec![map_k, map_v], map_inst_placeholder),
    );
    let map_keys_arr = solver.arena.array(map_k);
    let map_vals_arr = solver.arena.array(map_v);
    let map_entry_elem = solver.arena.union(vec![map_k, map_v]);
    let map_entry_arr = solver.arena.array(map_entry_elem);
    let map_entries_arr = solver.arena.array(map_entry_arr);
    let map_foreach_cb = solver
        .arena
        .func(vec![map_v, map_k, map_inst_placeholder], unknown);
    map_fields.insert("keys".to_string(), solver.arena.func(vec![], map_keys_arr));
    map_fields.insert(
        "values".to_string(),
        solver.arena.func(vec![], map_vals_arr),
    );
    map_fields.insert(
        "entries".to_string(),
        solver.arena.func(vec![], map_entries_arr),
    );
    map_fields.insert(
        "forEach".to_string(),
        solver.arena.func(vec![map_foreach_cb], undef),
    );
    let map_inst = solver.arena.class_instance(map_fields, map_cid);
    solver.constrain(map_inst, map_inst_placeholder, span);
    let map_ctor = solver.arena.func_with_rest(vec![], Some(unknown), map_inst);
    insert_poly(globals, "Map", map_ctor);

    let set_cid = solver.arena.alloc_class("Set", None);
    global_classes.entry("Set".to_string()).or_insert(set_cid);
    let (_, set_v) = solver.arena.fresh_var(1, span);
    let mut set_fields = BTreeMap::new();
    set_fields.insert("size".to_string(), num);
    set_fields.insert("has".to_string(), solver.arena.func(vec![set_v], bool_ty));
    set_fields.insert(
        "delete".to_string(),
        solver.arena.func(vec![set_v], bool_ty),
    );
    set_fields.insert("clear".to_string(), solver.arena.func(vec![], undef));
    let set_inst_placeholder = solver.arena.fresh_var(1, span).1;
    set_fields.insert(
        "add".to_string(),
        solver.arena.func(vec![set_v], set_inst_placeholder),
    );
    let set_vals_arr = solver.arena.array(set_v);
    let set_entries_arr = solver.arena.array(set_vals_arr);
    let set_foreach_cb = solver
        .arena
        .func(vec![set_v, set_v, set_inst_placeholder], unknown);
    set_fields.insert("keys".to_string(), solver.arena.func(vec![], set_vals_arr));
    set_fields.insert(
        "values".to_string(),
        solver.arena.func(vec![], set_vals_arr),
    );
    set_fields.insert(
        "entries".to_string(),
        solver.arena.func(vec![], set_entries_arr),
    );
    set_fields.insert(
        "forEach".to_string(),
        solver.arena.func(vec![set_foreach_cb], undef),
    );
    let set_inst = solver.arena.class_instance(set_fields, set_cid);
    solver.constrain(set_inst, set_inst_placeholder, span);
    let set_ctor = solver.arena.func_with_rest(vec![], Some(unknown), set_inst);
    insert_poly(globals, "Set", set_ctor);

    // Console & timers (shared across Node & browsers)
    let mut console_fields = BTreeMap::new();
    for m in [
        "log", "warn", "error", "info", "debug", "trace", "table", "dir", "time", "timeEnd",
        "assert", "clear",
    ] {
        console_fields.insert(m.to_string(), fn_to_undef);
    }
    let console_obj = solver.arena.object(console_fields, true);
    insert_mono(globals, "console", console_obj);
    insert_mono(globals, "setTimeout", fn_to_num);
    insert_mono(globals, "clearTimeout", fn_to_undef);
    insert_mono(globals, "setInterval", fn_to_num);
    insert_mono(globals, "clearInterval", fn_to_undef);

    // Fetch / Response (standard Web & Node 18+ API)
    let resp_cid = solver.arena.alloc_class("Response", None);
    global_classes
        .entry("Response".to_string())
        .or_insert(resp_cid);
    let null_ty = solver.arena.null();
    let str_or_null = solver.arena.union(vec![str_ty, null_ty]);
    let mut headers_fields = BTreeMap::new();
    headers_fields.insert(
        "get".to_string(),
        solver.arena.func(vec![str_ty], str_or_null),
    );
    headers_fields.insert("has".to_string(), solver.arena.func(vec![str_ty], bool_ty));
    headers_fields.insert("set".to_string(), fn_to_undef);
    headers_fields.insert("append".to_string(), fn_to_undef);
    headers_fields.insert("delete".to_string(), fn_to_undef);
    headers_fields.insert("forEach".to_string(), fn_to_undef);
    headers_fields.insert("keys".to_string(), solver.arena.func(vec![], str_arr));
    headers_fields.insert("values".to_string(), solver.arena.func(vec![], str_arr));
    let str_arr2 = solver.arena.array(str_arr);
    headers_fields.insert("entries".to_string(), solver.arena.func(vec![], str_arr2));
    let headers_obj = solver.arena.object(headers_fields, true);

    let mut resp_fields = BTreeMap::new();
    resp_fields.insert("ok".to_string(), bool_ty);
    resp_fields.insert("status".to_string(), num);
    resp_fields.insert("statusText".to_string(), str_ty);
    resp_fields.insert("url".to_string(), str_ty);
    resp_fields.insert("redirected".to_string(), bool_ty);
    resp_fields.insert("type".to_string(), str_ty);
    resp_fields.insert("bodyUsed".to_string(), bool_ty);
    resp_fields.insert("headers".to_string(), headers_obj);
    resp_fields.insert("body".to_string(), dynamic);
    let prom_str = solver.arena.promise(str_ty);
    let prom_dyn = solver.arena.promise(dynamic);
    resp_fields.insert("text".to_string(), solver.arena.func(vec![], prom_str));
    resp_fields.insert("json".to_string(), solver.arena.func(vec![], prom_dyn));
    resp_fields.insert(
        "arrayBuffer".to_string(),
        solver.arena.func(vec![], prom_dyn),
    );
    resp_fields.insert("blob".to_string(), solver.arena.func(vec![], prom_dyn));
    resp_fields.insert("bytes".to_string(), solver.arena.func(vec![], prom_dyn));
    resp_fields.insert("formData".to_string(), solver.arena.func(vec![], prom_dyn));
    let resp_placeholder = solver.arena.fresh_var(1, span).1;
    resp_fields.insert(
        "clone".to_string(),
        solver.arena.func(vec![], resp_placeholder),
    );
    let resp_inst = solver.arena.class_instance(resp_fields, resp_cid);
    solver.constrain(resp_inst, resp_placeholder, span);
    let prom_resp = solver.arena.promise(resp_inst);
    let fetch_fn = solver
        .arena
        .func_with_rest(vec![], Some(unknown), prom_resp);
    insert_mono(globals, "fetch", fetch_fn);
}
