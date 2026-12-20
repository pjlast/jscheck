//! Built-in JavaScript standard library and browser/DOM global type models.
//!
//! Dynamic runtime boundaries (`JSON.parse`, `eval`, `Proxy`) return explicit `Dynamic`
//! rather than surrendering to silent `any` (see `AGENTS.md` §1.3).

use std::collections::{BTreeMap, HashMap};

use jscheck_types::{ClassId, Solver, Span, TypeId, TypeScheme};

use crate::infer::BindingEntry;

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

/// Populate core JavaScript global bindings (and browser/DOM globals when `include_dom` is true)
/// into `globals` and `global_classes`.
pub(crate) fn populate_builtins(
    solver: &mut Solver,
    globals: &mut HashMap<String, BindingEntry>,
    global_classes: &mut HashMap<String, ClassId>,
    include_dom: bool,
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
    promise_fields.insert(
        "race".to_string(),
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
    let mut resp_fields = BTreeMap::new();
    resp_fields.insert("ok".to_string(), bool_ty);
    resp_fields.insert("status".to_string(), num);
    resp_fields.insert("statusText".to_string(), str_ty);
    resp_fields.insert("url".to_string(), str_ty);
    let prom_str = solver.arena.promise(str_ty);
    let prom_dyn = solver.arena.promise(dynamic);
    resp_fields.insert("text".to_string(), solver.arena.func(vec![], prom_str));
    resp_fields.insert("json".to_string(), solver.arena.func(vec![], prom_dyn));
    let resp_inst = solver.arena.class_instance(resp_fields, resp_cid);
    let prom_resp = solver.arena.promise(resp_inst);
    let fetch_fn = solver
        .arena
        .func_with_rest(vec![], Some(unknown), prom_resp);
    insert_mono(globals, "fetch", fetch_fn);

    if include_dom {
        populate_dom_globals(solver, globals, global_classes);
    }
}

fn populate_dom_globals(
    solver: &mut Solver,
    globals: &mut HashMap<String, BindingEntry>,
    global_classes: &mut HashMap<String, ClassId>,
) {
    let span = Span::default();
    let num = solver.arena.number();
    let str_ty = solver.arena.string();
    let bool_ty = solver.arena.boolean();
    let null_ty = solver.arena.null();
    let undef = solver.arena.undefined();
    let unknown = solver.arena.unknown();
    let dynamic = solver.arena.dynamic();

    let fn_to_num = solver.arena.func_with_rest(vec![], Some(unknown), num);
    let fn_to_undef = solver.arena.func_with_rest(vec![], Some(unknown), undef);
    let fn_to_bool = solver.arena.func_with_rest(vec![], Some(unknown), bool_ty);
    let str_or_null = solver.arena.union(vec![str_ty, null_ty]);
    let fn_to_str_or_null = solver
        .arena
        .func_with_rest(vec![], Some(unknown), str_or_null);

    let elem_cid = solver.arena.alloc_class("HTMLElement", None);
    global_classes
        .entry("HTMLElement".to_string())
        .or_insert(elem_cid);
    let event_cid = solver.arena.alloc_class("Event", None);
    global_classes
        .entry("Event".to_string())
        .or_insert(event_cid);

    let (_, elem_self_var) = solver.arena.fresh_var(0, span);
    let elem_or_null = solver.arena.union(vec![elem_self_var, null_ty]);
    let elem_arr = solver.arena.array(elem_self_var);

    // Event
    let mut event_fields = BTreeMap::new();
    event_fields.insert("type".to_string(), str_ty);
    event_fields.insert("target".to_string(), elem_or_null);
    event_fields.insert("currentTarget".to_string(), elem_or_null);
    event_fields.insert("preventDefault".to_string(), fn_to_undef);
    event_fields.insert("stopPropagation".to_string(), fn_to_undef);
    event_fields.insert("key".to_string(), str_ty);
    event_fields.insert("code".to_string(), str_ty);
    event_fields.insert("clientX".to_string(), num);
    event_fields.insert("clientY".to_string(), num);
    let event_inst = solver.arena.class_instance(event_fields, event_cid);
    let event_cb = solver.arena.func(vec![event_inst], unknown);
    let add_listener_fn = solver
        .arena
        .func_with_rest(vec![str_ty, event_cb], Some(unknown), undef);

    // classList
    let mut class_list_fields = BTreeMap::new();
    class_list_fields.insert("add".to_string(), fn_to_undef);
    class_list_fields.insert("remove".to_string(), fn_to_undef);
    class_list_fields.insert("toggle".to_string(), fn_to_bool);
    class_list_fields.insert("contains".to_string(), fn_to_bool);
    let class_list_obj = solver.arena.object(class_list_fields, false);

    // HTMLElement
    let mut elem_fields = BTreeMap::new();
    elem_fields.insert("id".to_string(), str_ty);
    elem_fields.insert("tagName".to_string(), str_ty);
    elem_fields.insert("className".to_string(), str_ty);
    elem_fields.insert("innerHTML".to_string(), str_ty);
    elem_fields.insert("innerText".to_string(), str_ty);
    elem_fields.insert("textContent".to_string(), str_or_null);
    elem_fields.insert("value".to_string(), str_ty);
    elem_fields.insert("href".to_string(), str_ty);
    elem_fields.insert("src".to_string(), str_ty);
    elem_fields.insert("disabled".to_string(), bool_ty);
    elem_fields.insert("checked".to_string(), bool_ty);
    elem_fields.insert("hidden".to_string(), bool_ty);
    elem_fields.insert("style".to_string(), dynamic);
    elem_fields.insert("dataset".to_string(), dynamic);
    elem_fields.insert("classList".to_string(), class_list_obj);
    elem_fields.insert("children".to_string(), elem_arr);
    elem_fields.insert("parentElement".to_string(), elem_or_null);
    elem_fields.insert("addEventListener".to_string(), add_listener_fn);
    elem_fields.insert("removeEventListener".to_string(), fn_to_undef);
    elem_fields.insert(
        "querySelector".to_string(),
        solver.arena.func(vec![str_ty], elem_or_null),
    );
    elem_fields.insert(
        "querySelectorAll".to_string(),
        solver.arena.func(vec![str_ty], elem_arr),
    );
    elem_fields.insert("getAttribute".to_string(), fn_to_str_or_null);
    elem_fields.insert("setAttribute".to_string(), fn_to_undef);
    elem_fields.insert("removeAttribute".to_string(), fn_to_undef);
    elem_fields.insert(
        "appendChild".to_string(),
        solver.arena.func(vec![unknown], elem_self_var),
    );
    elem_fields.insert("remove".to_string(), fn_to_undef);
    elem_fields.insert("focus".to_string(), fn_to_undef);
    elem_fields.insert("blur".to_string(), fn_to_undef);
    elem_fields.insert("click".to_string(), fn_to_undef);
    elem_fields.insert("width".to_string(), num);
    elem_fields.insert("height".to_string(), num);
    elem_fields.insert("clientWidth".to_string(), num);
    elem_fields.insert("clientHeight".to_string(), num);
    elem_fields.insert(
        "getContext".to_string(),
        solver.arena.func_with_rest(vec![], Some(unknown), dynamic),
    );

    // Keep `HTMLElement` open so tag-specific DOM APIs (`HTMLCanvasElement`, `HTMLVideoElement`,
    // `HTMLInputElement`, custom elements) never trigger false-positive `undefined` errors.
    let elem_inst = solver
        .arena
        .class_instance_open(elem_fields, elem_cid, true);
    solver.constrain(elem_inst, elem_self_var, span);

    // Storage (`localStorage` / `sessionStorage`)
    let mut storage_fields = BTreeMap::new();
    storage_fields.insert("getItem".to_string(), fn_to_str_or_null);
    storage_fields.insert("setItem".to_string(), fn_to_undef);
    storage_fields.insert("removeItem".to_string(), fn_to_undef);
    storage_fields.insert("clear".to_string(), fn_to_undef);
    storage_fields.insert("length".to_string(), num);
    let storage_obj = solver.arena.object(storage_fields, false);

    // Location
    let mut loc_fields = BTreeMap::new();
    for prop in [
        "href", "origin", "protocol", "host", "hostname", "port", "pathname", "search", "hash",
    ] {
        loc_fields.insert(prop.to_string(), str_ty);
    }
    loc_fields.insert("reload".to_string(), fn_to_undef);
    loc_fields.insert("assign".to_string(), fn_to_undef);
    loc_fields.insert("replace".to_string(), fn_to_undef);
    let loc_obj = solver.arena.object(loc_fields, false);

    // Document
    let mut doc_fields = BTreeMap::new();
    doc_fields.insert(
        "getElementById".to_string(),
        solver.arena.func(vec![str_ty], elem_or_null),
    );
    doc_fields.insert(
        "querySelector".to_string(),
        solver.arena.func(vec![str_ty], elem_or_null),
    );
    doc_fields.insert(
        "querySelectorAll".to_string(),
        solver.arena.func(vec![str_ty], elem_arr),
    );
    doc_fields.insert(
        "createElement".to_string(),
        solver.arena.func(vec![str_ty], elem_inst),
    );
    doc_fields.insert("body".to_string(), elem_inst);
    doc_fields.insert("head".to_string(), elem_inst);
    doc_fields.insert("documentElement".to_string(), elem_inst);
    doc_fields.insert("title".to_string(), str_ty);
    doc_fields.insert("cookie".to_string(), str_ty);
    doc_fields.insert("readyState".to_string(), str_ty);
    doc_fields.insert("addEventListener".to_string(), add_listener_fn);
    doc_fields.insert("removeEventListener".to_string(), fn_to_undef);
    let doc_obj = solver.arena.object(doc_fields, true);

    // Window
    let mut win_fields = BTreeMap::new();
    win_fields.insert("document".to_string(), doc_obj);
    win_fields.insert("location".to_string(), loc_obj);
    win_fields.insert("localStorage".to_string(), storage_obj);
    win_fields.insert("sessionStorage".to_string(), storage_obj);
    win_fields.insert("innerWidth".to_string(), num);
    win_fields.insert("innerHeight".to_string(), num);
    win_fields.insert("alert".to_string(), fn_to_undef);
    win_fields.insert("confirm".to_string(), fn_to_bool);
    win_fields.insert("prompt".to_string(), fn_to_str_or_null);
    win_fields.insert("addEventListener".to_string(), add_listener_fn);
    win_fields.insert("removeEventListener".to_string(), fn_to_undef);
    win_fields.insert("requestAnimationFrame".to_string(), fn_to_num);
    let win_obj = solver.arena.object(win_fields, true);

    globals
        .entry("document".to_string())
        .or_insert(BindingEntry::Mono(doc_obj));
    globals
        .entry("window".to_string())
        .or_insert(BindingEntry::Mono(win_obj));
    globals
        .entry("location".to_string())
        .or_insert(BindingEntry::Mono(loc_obj));
    globals
        .entry("localStorage".to_string())
        .or_insert(BindingEntry::Mono(storage_obj));
    globals
        .entry("sessionStorage".to_string())
        .or_insert(BindingEntry::Mono(storage_obj));
    globals
        .entry("alert".to_string())
        .or_insert(BindingEntry::Mono(fn_to_undef));
    globals
        .entry("confirm".to_string())
        .or_insert(BindingEntry::Mono(fn_to_bool));
    globals
        .entry("prompt".to_string())
        .or_insert(BindingEntry::Mono(fn_to_str_or_null));
    globals
        .entry("requestAnimationFrame".to_string())
        .or_insert(BindingEntry::Mono(fn_to_num));
}
