use crate::test_harness::{assert_inline, assert_inline_html};

#[test]
fn infers_primitive_literals_and_bindings() {
    assert_inline(
        r#"
const s = "hello";
//    ^? string

const n = 42;
//    ^? 42

const b = true;
//    ^? boolean

const z = null;
//    ^? null

const u = undefined;
//    ^? undefined

const big = 10n;
//    ^? bigint

const tpl = `hello ${s}`;
//    ^? string

let empty;
//  ^? undefined
"#,
    );
}

#[test]
fn resolves_variable_references_and_block_shadowing() {
    assert_inline(
        r#"
const x = "outer";
const copy = x;
//    ^? string
//           ^? string
{
  const x = 123;
  const inner = x;
  //    ^? 123
  //            ^? 123
}
const after = x;
//    ^? string
"#,
    );
}

#[test]
fn infers_array_literals_unions_spreads_and_indexing() {
    assert_inline(
        r#"
const nums = [1, 2, 3];
//    ^? (1 | 2 | 3)[]

const mixed = [1, "a", true];
//    ^? (string | boolean | 1)[]

const empty = [];
//    ^? unknown[]

const extended = [...nums, "end"];
//    ^? (string | 1 | 2 | 3)[]

const first = nums[0];
//    ^? 1 | 2 | 3
"#,
    );
}

#[test]
fn infers_object_literals_spreads_and_property_reads() {
    assert_inline(
        r#"
const user = { name: "Ada", age: 36 };
//    ^? { age: 36, name: string }

const name = user.name;
//    ^? string
//                ^? string

const viaKey = user["age"];
//    ^? 36

const missing = user.nonexistent;
//    ^? undefined

const nested = { profile: user, active: true };
const deepName = nested.profile.name;
//    ^? string

const updated = { ...user, age: "thirty-six", active: true };
//    ^? { active: boolean, age: string, name: string }
"#,
    );
}

#[test]
fn infers_polymorphic_wrap_and_isolates_call_sites() {
    assert_inline(
        r#"
function wrap(x) {
//       ^? <T>(T) => T[]
  return [x];
}

const a = wrap("hello");
//    ^? string[]

const b = wrap(42);
//    ^? 42[]

const c = wrap({ ok: true });
//    ^? { ok: boolean }[]
"#,
    );
}

#[test]
fn infers_arrow_functions_closures_and_higher_order_combinators() {
    assert_inline(
        r#"
const id = (x) => x;
//    ^? <T>(T) => T

const apply = (fn, x) => fn(x);
//    ^? <T, U>((T) => U, T) => U

const wrap = (x) => [x];
const wrapped = apply(wrap, "hi");
//    ^? string[]

const compose = (f, g) => (x) => f(g(x));
const doubleWrap = compose(wrap, wrap);
const nested = doubleWrap(7);
//    ^? 7[][]

const nestedStr = doubleWrap("ok");
//    ^? string[][]

function makeGetter(val) {
  return () => val;
}
const getNum = makeGetter(99);
const num = getNum();
//    ^? 99
"#,
    );
}

#[test]
fn infers_backward_usage_constraints_on_uncalled_functions() {
    assert_inline(
        r#"
export function greet(user) {
//              ^? <T>({ name: { toUpperCase: () => T } }) => T
//                    ^? { name: { toUpperCase: () => unknown } }
  return user.name.toUpperCase();
}

function summarize(item) {
//                 ^? { age: unknown, name: unknown }
  return [item.name, item.age];
}
"#,
    );
}

#[test]
fn supports_function_hoisting_and_object_methods() {
    assert_inline(
        r#"
const before = box("early");
//    ^? string[]

function box(v) {
  return [v];
}

const helpers = {
  pair(a, b) {
    return { first: a, second: b };
  },
};

const p = helpers.pair(1, "two");
//    ^? { first: 1, second: string }
"#,
    );
}

#[test]
fn infers_destructuring_defaults_rest_params_and_variadic_trace() {
    assert_inline(
        r#"
const user = { name: "Ada", age: 36, active: true };
const { name, age: years, ...restObj } = user;
//      ^? string
//                 ^? 36
//                           ^? { active: boolean }

const { missing = "fallback", age = "ignored" } = user;
//      ^? string
//                            ^? 36

const [first, second, ...tail] = [10, 20, 30];
//     ^? 10 | 20 | 30
//            ^? 10 | 20 | 30
//                       ^? (10 | 20 | 30)[]

function getName({ name }) {
//       ^? <T>({ name: T }) => T
  return name;
}
const n = getName({ name: "Grace", rank: 1 });
//    ^? string

function head([x]) {
//       ^? <T>(T[]) => T
  return x;
}
const h = head(["first", "second"]);
//    ^? string

function collect(...xs) {
//       ^? <T>(...T[]) => T[]
  return xs;
}
const nums = collect(1, 2, 3);
//    ^? (1 | 2 | 3)[]
const mixed = collect(1, "two");
//    ^? (string | 1)[]

function withDefault(x = 0) {
  return x;
}
// A provably non-`undefined` argument never triggers the default.
const defStr = withDefault("hi");
//    ^? string
const defNull = withDefault(null);
//    ^? null
// Explicit `undefined` and a missing argument do trigger the default.
const defUndef = withDefault(undefined);
//    ^? 0
const defOmitted = withDefault();
//    ^? 0
// A union containing `undefined` may trigger it, so both types flow.
const maybeStr = true ? undefined : "maybe";
const defMaybe = withDefault(maybeStr);
//    ^? string | 0
// An opaque argument stays open instead of acquiring the default.
const defOpaque = withDefault(unresolvedValue);
//    ^? unknown

// Variadic higher-order wrapper preserving polymorphism (TEST_CORPUS §1)!
function wrap(x) {
  return [x];
}
function trace(fn) {
  return (...args) => fn(...args);
}
const tracedWrap = trace(wrap);
const c = tracedWrap(true);
//    ^? boolean[]
const d = tracedWrap("hello");
//    ^? string[]
"#,
    );
}

#[test]
fn infers_deferred_polymorphic_add_and_operators() {
    assert_inline(
        r#"
function add(a, b) {
  return a + b;
}

const n = add(1, 2);
//    ^? 3

const s = add("foo", "bar");
//    ^? string

const mixed = add("count: ", 5);
//    ^? string

const big = add(1n, 2n);
//    ^? bigint

// Chained deferred `+` must instantiate transitively!
function add3(a, b, c) {
  return a + b + c;
}
const n3 = add3(1, 2, 3);
//    ^? 6
const s3 = add3(1, 2, "!");
//    ^? string

const diff = 10 - 3;
//    ^? number
const cmp = 1 < 2;
//    ^? boolean
const neg = !cmp;
//    ^? boolean
const tag = typeof n;
//    ^? string

const fallback1 = null ?? "default";
//    ^? string
const fallback2 = 42 ?? "default";
//    ^? 42
const orVal = undefined || true;
//    ^? boolean
"#,
    );
}

#[test]
fn infers_branches_ternary_switch_ssa_phi_and_never_propagation() {
    assert_inline(
        r#"
const runtimeFlag = 1 < 2;

function pick(flag) {
  if (flag) {
    return 1;
  } else {
    return "one";
  }
}
// With `LiteralBool` + `ConditionalFlow`, literal `true`/`false` prove the active branch,
// while an unknown runtime `boolean` (`1 < 2`) keeps both branches.
const p = pick(runtimeFlag);
//    ^? string | 1
const pTrue = pick(true);
//    ^? 1
const pFalse = pick(false);
//    ^? string

function maybe(flag) {
  if (flag) {
    return 1;
  }
}
const m = maybe(runtimeFlag);
//    ^? undefined | 1
const mTrue = maybe(true);
//    ^? 1

function fail() {
  throw "boom";
}
const dead = fail();
//    ^? never

function guardReturn(flag) {
  if (flag) {
    throw "bad";
  }
  return 42;
}
const ok = guardReturn(false);
//    ^? 42

const tern = true ? 1 : "hi";
//    ^? string | 1

// SSA-style phi merge across if/else reassignment
function phiMerge(flag) {
  let out = null;
  if (flag) {
    out = 10;
  } else {
    out = "ten";
  }
  return out;
}
const merged = phiMerge(runtimeFlag);
//    ^? string | 10
const mergedTrue = phiMerge(true);
//    ^? 10

// Exhaustive switch with default produces no spurious `undefined`
function switchTest(k) {
  switch (k) {
    case 1:
      return "a";
    case 2:
      return 2;
    default:
      return true;
  }
}
const sw = switchTest(1);
//    ^? string | boolean | 2
"#,
    );
}

#[test]
fn narrows_types_across_typeof_nullish_truthiness_in_and_is_array() {
    assert_inline(
        r#"
// typeof narrowing on a concrete union
const mixed = true ? "hi" : 42;
if (typeof mixed === "string") {
  const s = mixed;
  //    ^? string
} else {
  const n = mixed;
  //    ^? 42
}

// Early-return typeof guard narrows the remainder of the function!
function onlyString(v) {
  if (typeof v !== "string") {
    return "fallback";
  }
  const narrowed = v;
  //    ^? string
  return narrowed;
}
const r = onlyString(123);
//    ^? string

// Nullish narrowing (`!= null` strips both null and undefined)
const maybe = true ? "ok" : (false ? null : undefined);
if (maybe != null) {
  const present = maybe;
  //    ^? string
} else {
  const absent = maybe;
  //    ^? null | undefined
}

// Truthiness guard & compound `&&`
if (maybe) {
  const truthy = maybe;
  //    ^? string
}

// `"prop" in obj` narrowing on structural union
const shape = true ? { radius: 10 } : { width: 5, height: 8 };
if ("radius" in shape) {
  const rad = shape.radius;
  //    ^? 10
} else {
  const w = shape.width;
  //    ^? 5
}

// `Array.isArray(x)` narrowing
const arrOrStr = true ? [1, 2] : "hello";
if (Array.isArray(arrOrStr)) {
  const first = arrOrStr[0];
  //    ^? 1 | 2
} else {
  const strVal = arrOrStr;
  //    ^? string
}

// Ternary narrowing
const ternNarrow = typeof mixed === "number" ? mixed : 0;
//    ^? 0 | 42
"#,
    );
}

#[test]
fn supports_discriminated_unions_and_correlated_union_dispatch() {
    assert_inline(
        r#"
// Discriminated union narrowing (`msg.kind === "num"`)
const msg = true ? { kind: "num", val: 3.14 } : { kind: "str", val: "ok" };
if (msg.kind === "num") {
  const numVal = msg.val;
  //    ^? 3.14
} else {
  const strVal = msg.val;
  //    ^? string
}

// Correlated union dispatch (strict TypeScript rejects this, jscheck handles it!)
const handlers = {
  num: (x) => x + 1,
  str: (x) => x + "!",
};

function dispatch(m) {
  return handlers[m.kind](m.val);
  // @no-error
}

const r1 = dispatch({ kind: "num", val: 3.14 });
//    ^? 4.140000000000001

const r2 = dispatch({ kind: "str", val: "ok" });
//    ^? string

// Direct dispatch on a discriminated union without losing correlation!
const direct = handlers[msg.kind](msg.val);
//    ^? string | 4.140000000000001
// @no-error

// Dynamic computed key lookup on an object table
function lookup(obj, key) {
  return obj[key];
}
const looked = lookup({ a: 1, b: "two" }, "b");
//    ^? string
"#,
    );
}

#[test]
fn infers_loops_fixed_point_widening_and_for_of_for_in() {
    assert_inline(
        r#"
// for..of over typed array and string
const nums = [1, 2, 3];
for (const n of nums) {
  const doubled = n * 2;
  //    ^? number
  const item = n;
  //    ^? 1 | 2 | 3
}

for (const ch of "abc") {
  const letter = ch;
  //    ^? string
}

// for..in keys are always strings
const obj = { a: 1, b: 2 };
for (const k in obj) {
  const key = k;
  //    ^? string
}

// Loop-carried reassignment widens across iterations via fixed-point merge
function loopWiden(limit) {
  let val = 0;
  for (let i = 0; i < limit; i++) {
    val = "changed";
  }
  return val;
}
const widened = loopWiden(5);
//    ^? string | 0

// while loop narrowing on exit (`while (x != null)` leaves `x` narrowed to nullish)
const maybeNum = true ? 10 : null;
let cur = maybeNum;
while (cur != null) {
  const active = cur;
  //    ^? 10
  cur = null;
}
"#,
    );
}

#[test]
fn infers_direct_mutual_and_structurally_growing_recursion_safely() {
    assert_inline(
        r#"
// Direct numeric recursion
function fact(n) {
  return n <= 1 ? 1 : n * fact(n - 1);
}
const f = fact(5);
//    ^? number | 1

// Mutual recursion (TEST_CORPUS §5)
function isEven(n) {
  return n === 0 ? true : isOdd(n - 1);
}
function isOdd(n) {
  return n === 0 ? false : isEven(n - 1);
}
const even = isEven(4);
//    ^? boolean
const odd = isOdd(3);
//    ^? boolean

// Structurally growing recursion — MUST terminate via recursive type μT!
function nest(n) {
  return n <= 0 ? 0 : [nest(n - 1)];
}
const nested = nest(10);
//    ^? 0 | (μT. 0 | T[])[]
// @no-error
"#,
    );
}

#[test]
fn supports_reassignment_strong_updates_array_push_and_escape_widening() {
    assert_inline(
        r#"
// Sequential flow-sensitive local variable reassignment
let x = 1;
const before = x;
//    ^? 1
x = "now-string";
const after = x;
//    ^? string

// Local unescaped object literal — strong updates (TEST_CORPUS §6)
function makeUser(name) {
  const obj = {};
  obj.name = name;
  obj.active = true;
  return obj;
}
const u = makeUser("Ada");
//    ^? { active: boolean, name: string }

// Local unescaped strong overwrite replaces the field type
const local = { count: 1 };
local.count = "one";
const overwritten = local.count;
//    ^? string

// Local empty array evolution via `.push()` (TEST_CORPUS §6)
function collect() {
  const items = [];
  items.push(1);
  items.push(2);
  return items;
}
const nums = collect();
//    ^? (1 | 2)[]

// Escaped mutation across function call — weak update widens (TEST_CORPUS §6)
const shared = { x: 1 };
function mutate(o) {
  o.x = "changed";
}
mutate(shared);
const val = shared.x;
//    ^? string | 1

// Aliased local mutation — weak update widens both aliases
const orig = { flag: true };
const alias = orig;
alias.flag = 0;
const origFlag = orig.flag;
//    ^? boolean | 0
const aliasFlag = alias.flag;
//    ^? boolean | 0

// Polymorphic array push helper
function pushInto(arr, item) {
  arr.push(item);
}
const bag = [];
pushInto(bag, "a");
pushInto(bag, 10);
const bagRef = bag;
//    ^? (string | 10)[]
"#,
    );
}

#[test]
fn models_this_binding_for_methods_arrows_call_and_detached_functions() {
    assert_inline(
        r#"
// Method call binds `this` to the receiver object (TEST_CORPUS §7)
const counter = {
  value: 0,
  inc() {
    this.value += 1;
    return this.value;
  },
};
const n = counter.inc();
//    ^? 0 | 1 | 2

// Standalone function reading `this` shows `this:` constraint and works with `.call(obj)`
function getName() {
//       ^? <T>(this: { name: T }) => T
  return this.name;
}
const called = getName.call({ name: "Ada" });
//    ^? string

// Arrow function captures lexical `this` from enclosing method
const box = {
  label: "items",
  makeGetter() {
    return () => this.label;
  },
};
const getter = box.makeGetter();
const lbl = getter();
//    ^? string
"#,
    );

    // Detached method loses `this` (`undefined`), recording an InvalidPropertyAccess conflict!
    let res = crate::analyze_source(
        r#"
const counter = {
  value: 0,
  inc() {
    this.value += 1;
    return this.value;
  },
};
const detached = counter.inc;
detached();
"#,
        "detached.js",
    );
    assert!(
        res.type_conflicts.iter().any(|c| matches!(
            &c.reason,
            jscheck_types::ConflictReason::InvalidPropertyAccess { property } if property == "value"
        )),
        "expected InvalidPropertyAccess for `value` on detached `this`, got: {:?}",
        res.type_conflicts
    );
}

#[test]
fn supports_classes_constructors_inheritance_generics_and_instanceof_narrowing() {
    assert_inline(
        r#"
class Animal {
  legs = 4;
  constructor(name) {
    this.name = name;
  }
  getName() {
    return this.name;
  }
}

class Dog extends Animal {
  constructor(name, loud) {
    super(name);
    this.loud = loud;
  }
  bark() {
    return "woof";
  }
}

class Cat extends Animal {
  meow() {
    return "meow";
  }
}

const rex = new Dog("Rex", true);
//    ^? Dog
const rexName = rex.getName();
//    ^? string
const rexLegs = rex.legs;
//    ^? 4
const rexLoud = rex.loud;
//    ^? boolean
const sound = rex.bark();
//    ^? string

// Polymorphic class without any generic syntax!
class Box {
  constructor(value) {
    this.value = value;
  }
  unwrap() {
    return this.value;
  }
}
const strBox = new Box("hello");
//    ^? Box
const unwrappedStr = strBox.unwrap();
//    ^? string
const numBox = new Box(42);
const unwrappedNum = numBox.unwrap();
//    ^? 42

// `instanceof` narrowing across class hierarchy
const pet = true ? new Dog("Spot", false) : new Cat("Mittens");
if (pet instanceof Dog) {
  const b = pet.bark();
  //    ^? string
  const narrowDog = pet;
  //    ^? Dog
} else {
  const m = pet.meow();
  //    ^? string
  const narrowCat = pet;
  //    ^? Cat
}

if (pet instanceof Animal) {
  const anyName = pet.getName();
  //    ^? string
}
"#,
    );
}

#[test]
fn handles_dynamic_computed_keys_and_builtin_primitive_array_methods() {
    assert_inline(
        r#"
// Closed object with dynamic string key yields value union | undefined
const scores = { alice: 10, bob: 20 };
function getScore(k) {
  if (typeof k === "string") {
    return scores[k];
  }
  return 0;
}
const sc = getScore("anyone");
//    ^? undefined | 10 | 20

// Open/empty object with dynamic string key falls back explicitly to `Dynamic` (never `any`).
// With deferred conditional branch pruning, `typeof "k" === "string"` is provably always true,
// eliminating the dead `return null;` branch; non-string keys select `null` and unions keep both.
function readDynamic(obj, key) {
  if (typeof key === "string") {
    return obj[key];
  }
  return null;
}
const dynVal = readDynamic({}, "k");
//    ^? Dynamic
const nonStrVal = readDynamic({}, 123);
//    ^? null
const mixedKeyVal = readDynamic({}, true ? "k" : 123);
//    ^? null | Dynamic

// Built-in String, Number, and Array prototype methods (TEST_CORPUS §4 & §9)
function format(val) {
  if (typeof val === "string") {
    return val.toUpperCase();
  }
  if (typeof val === "number") {
    return val.toFixed(2);
  }
  return "";
}
const formatted = format(true ? "hi" : 3.14);
//    ^? string

const lengths = ["a", "bb", "ccc"].map((s) => s.length);
//    ^? number[]

const found = [10, 20, 30].find((n) => n > 15);
//    ^? undefined | 10 | 20 | 30

const joined = ["x", "y"].join(",");
//    ^? string
"#,
    );

    // Calling `greet({ name: 123 })` still catches calling missing `toUpperCase` (`undefined`)!
    let res = crate::analyze_source(
        r#"
function greet(user) {
  return user.name.toUpperCase();
}
greet({ name: 123 });
"#,
        "bad_greet.js",
    );
    assert!(
        res.type_conflicts
            .iter()
            .any(|c| matches!(&c.reason, jscheck_types::ConflictReason::NotCallable)),
        "expected NotCallable when calling missing `toUpperCase` (undefined) on number, got: {:?}",
        res.type_conflicts
    );
}

#[test]
fn guard_filter_prevents_false_conflicts_and_tracks_provenance_origins() {
    // `maybeRun(null)` MUST produce ZERO conflicts because `if (x)` filters out `null`!
    let clean = crate::analyze_source(
        r#"
function maybeRun(x) {
  if (x) {
    return x.run();
  }
  return null;
}
const r1 = maybeRun(null);
const r2 = maybeRun({ run: () => "ok" });
"#,
        "maybe_run.js",
    );
    assert!(
        clean.type_conflicts.is_empty(),
        "expected zero conflicts for guarded maybeRun(null), got: {:?}",
        clean.type_conflicts
    );

    // Calling a guaranteed number records both call-site span and origin span from `getPort`.
    let src = "function getPort() {\n  return 8080;\n}\nconst port = getPort();\nport();\n";
    let bad = crate::analyze_source(src, "port.js");
    assert_eq!(bad.type_conflicts.len(), 1);
    let conflict = &bad.type_conflicts[0];
    assert_eq!(conflict.reason, jscheck_types::ConflictReason::NotCallable);
    let origin = conflict
        .origin_span
        .expect("expected provenance origin span");
    assert!(
        origin.start < conflict.span.start,
        "expected origin span ({origin:?}) before failing call site ({:?})",
        conflict.span
    );
}

#[test]
fn emits_success_typing_errors_with_provenance_and_zero_false_positives() {
    // TEST_CORPUS §8: guaranteed runtime crashes produce errors with accurate spans.
    assert_inline(
        r#"
function getPort() {
  return 8080;
}
const port = getPort();
port();
// ^ @error: cannot call value of type `8080`

function findNothing() {
  return null;
}
const nothing = findNothing();
nothing.foo;
// ^ @error: cannot read property `foo` of `null`

function greet(user) {
  return user.name.toUpperCase();
}
greet({ name: 123 });
// @error: cannot call value of type `undefined`

const counter = {
  value: 0,
  inc() {
    this.value += 1;
    return this.value;
  },
};
const detached = counter.inc;
detached();
// @error: cannot read property `value` of `undefined`
"#,
    );

    // TEST_CORPUS §8: valid dynamic idioms MUST produce ZERO errors!
    assert_inline(
        r#"
function maybeRun(x) {
  if (x) {
    return x.run();
  }
  return null;
}
maybeRun(null);
// @no-error

// Union containing a callable branch might succeed at runtime — no hard error!
const maybeFn = true ? (() => 42) : null;
const res = maybeFn();
//    ^? 42
// @no-error

// Dynamic boundary never produces false-positive errors
function readDyn(obj, key) {
  if (typeof key === "string") {
    return obj[key];
  }
  return null;
}
const d = readDyn({}, "any");
const deep = d.anything.nested();
// @no-error

// Idiomatic JS duck-typing on primitives (`if (x && x.isStackTrace)` from Three.js `warn`)
// MUST produce ZERO errors because reading a missing property on a string evaluates to `undefined`.
function logMessage(arg) {
  if (arg && arg.isStackTrace) {
    return arg.getError("msg");
  }
  return String(arg);
}
logMessage("hello");
logMessage(42);
// @no-error

// Callable built-in constructors with static namespaces (`new Array`, `new Promise`, `Object`)
// AND late-initialized `let` variables populated by `init()` before callbacks run:
const buf = new Array(10);
const isArr = Array.isArray(buf);
const p = new Promise((resolve) => resolve(1));
const p2 = Promise.resolve(42);
let camera;
const readCam = () => camera.x;
function initCam() {
  camera = { x: 1 };
}
initCam();
const camX = readCam();
//    ^? 1

// Subclassing an external/unresolved base class keeps instances open (no false `undefined` errors
// on inherited members like `this.object.position` or `el.position.set(...)`):
class CustomWidget extends ExternalBase {
  constructor() {
    super();
    this.label = "ok";
  }
  update() {
    this.inheritedObj.position.set(1, 2, 3);
  }
}
const w = new CustomWidget();
const wLabel = w.label;
//    ^? string
w.update();
// @no-error

// Closure-captured mutable `let x = null;` initialized by `init()` before callbacks run:
let mesh = null;
function renderMesh() {
  mesh.dispose();
}
function initMesh() {
  mesh = { dispose() { return 1; } };
}
initMesh();
mesh.dispose();

// Short-circuit narrowing inside `&&` and `||`:
function checkTarget(rt) {
  if (rt !== null && rt.width > 0) {
    return rt.width;
  }
  return 0;
}
checkTarget(null);
checkTarget({ width: 512 });

function orGuard(rt) {
  if (!rt || rt.width > 0) {
    return true;
  }
  return false;
}
orGuard(null);
// @no-error
"#,
    );

    // Real null bugs on `let x = null;` MUST STILL BE CAUGHT!
    // 1. Synchronous null deref before any call/reassignment:
    assert_inline(
        r#"
let m = null;
m.dispose();
// ^ @error: cannot read property `dispose` of `null`
function initLater() {
  m = { dispose() {} };
}
"#,
    );

    // 2. Never-written `let x = null;` inside a function:
    assert_inline(
        r#"
let neverSet = null;
function crash() {
  neverSet.dispose();
  // ^ @error: cannot read property `dispose` of `null`
}
"#,
    );

    // 3. Incompatible write (`42`) into a `let x = null;` cell still catches non-callable call:
    let bad_cell = crate::analyze_source(
        r#"
let fnOrNull = null;
function run() {
  fnOrNull();
}
function initBad() {
  fnOrNull = 42;
}
"#,
        "bad_cell.js",
    );
    assert!(
        bad_cell
            .diagnostics
            .iter()
            .any(|d| d.message.contains("cannot call value of type")),
        "expected call error on null|number cell, got: {:?}",
        bad_cell.diagnostics
    );

    // HTML `<script>` Success-Typing error maps to exact host `.html` line & column!
    assert_inline_html(
        r#"<!doctype html>
<html>
  <body>
    <script>
      const count = 42;
      count();
      // ^ @error: cannot call value of type `42`
    </script>
  </body>
</html>
"#,
    );
}

#[test]
fn infers_stdlib_async_await_promises_dynamic_boundaries_and_dom_globals() {
    assert_inline(
        r#"
// Explicit Dynamic boundaries (TEST_CORPUS §8)
const raw = JSON.parse('{"a": 1}');
//    ^? Dynamic
const nested = raw.anything.deeply.nested;
// @no-error

const text = JSON.stringify({ a: 1 });
//    ^? string

const proxied = new Proxy({}, {});
//    ^? Dynamic

// Math & Object stdlib
const floored = Math.floor(Math.PI);
//    ^? number
const keys = Object.keys({ a: 1, b: 2 });
//    ^? string[]

// async / await & Promise<T>
async function loadNumber() {
  return 42;
}
const prom = loadNumber();
//    ^? Promise<42>

async function doubleLoaded() {
  const n = await loadNumber();
  //    ^? 42
  const resolved = await Promise.resolve("ok");
  //    ^? string
  return n * 2;
}
const doubledProm = doubleLoaded();
//    ^? Promise<number>

// Map & Set
const map = new Map();
map.set("key", 123);
const got = map.get("key");
//    ^? undefined | 123
"#,
    );

    // Browser / DOM globals inside `.html` `<script>` tags
    assert_inline_html(
        r#"<!doctype html>
<html>
  <body>
    <button id="save">Save</button>
    <script>
      const btn = document.getElementById("save");
      //    ^? null | HTMLElement
      if (btn) {
        const el = btn;
        //    ^? HTMLElement
        btn.addEventListener("click", async (ev) => {
          ev.preventDefault();
          const res = await fetch("/api/save");
          //    ^? Response
          const ok = res.ok;
          //    ^? boolean
          const data = await res.json();
          //    ^? Dynamic
          const bodyText = await res.text();
          //    ^? string
          console.log(ok, data, bodyText);
        });
      }
      const saved = localStorage.getItem("token");
      //    ^? string | null
      const canvas = document.createElement("canvas");
      const ctx = canvas.getContext("2d");
      //    ^? Dynamic
      const w = canvas.width;
      //    ^? number
    </script>
  </body>
</html>
"#,
    );
}

#[test]
fn terminates_cleanly_on_y_combinator_self_application() {
    assert_inline(
        r#"
const Y = (f) => ((x) => f((y) => x(x)(y)))((x) => f((y) => x(x)(y)));
// @no-error
"#,
    );
}

#[test]
fn shares_classic_script_scope_and_isolates_module_scripts_in_html() {
    assert_inline_html(
        r#"<!doctype html>
<html>
  <body>
    <script type="application/json">
      { "version": 1, "enabled": true }
    </script>

    <!-- Classic script #1 defines a polymorphic helper in document scope -->
    <script>
      function wrap(x) {
      //       ^? <T>(T) => T[]
        return [x];
      }
      const sharedVal = "from-script-1";
    </script>

    <!-- Classic script #2 sees `wrap` and `sharedVal` from script #1 -->
    <script>
      const items = wrap("hello");
      //    ^? string[]
      const nums = wrap(42);
      //    ^? 42[]
      const copy = sharedVal;
      //    ^? string
    </script>

    <!-- Module script can read globals but keeps its own bindings isolated -->
    <script type="module">
      const localOnly = 42;
      //    ^? 42
      const wrappedLocal = wrap(localOnly);
      //    ^? 42[]
    </script>

    <!-- Subsequent scripts MUST NOT see `localOnly` from the module script -->
    <script>
      const leaked = localOnly;
      //    ^? unknown
    </script>
  </body>
</html>
"#,
    );
}

#[test]
fn infers_polymorphic_functions_inside_html_script_tags() {
    assert_inline_html(
        r#"<!doctype html>
<html>
  <body>
    <script>
      function wrap(x) {
      //       ^? <T>(T) => T[]
        return [x];
      }
      const greeting = wrap("hello");
      //    ^? string[]
      const nums = wrap(42);
      //    ^? 42[]
    </script>
    <script type="module">
      export const port = 8080;
      //           ^? 8080
    </script>
  </body>
</html>
"#,
    );
}

#[test]
fn preserves_polymorphism_classes_and_reexports_across_esm_and_cjs_summaries() {
    use std::collections::HashMap;

    // 1. Analyze `utils.js` (ESM exports: polymorphic `wrap`, `mapValues`, class `Box`, default fn)
    let utils_src = r#"
export function wrap(x) {
  return [x];
}

export function mapValues(list, fn) {
  return list.map(fn);
}

export class Box {
  constructor(v) {
    this.value = v;
  }
  get() {
    return this.value;
  }
}

export default function add(a, b) {
  return a + b;
}
"#;
    let empty = HashMap::new();
    let (utils_res, utils_summary) =
        crate::analyze_module_with_imports(utils_src, "utils.js", &empty, false);
    assert!(utils_res.diagnostics.is_empty());
    assert!(utils_summary.has_default_export());
    assert_eq!(
        utils_summary.named_export_names(),
        vec!["Box", "mapValues", "wrap"]
    );

    // 2. Analyze `main.js` importing from `./utils.js` — polymorphism MUST stay isolated!
    let main_src = r#"
import add, { wrap, mapValues, Box } from "./utils.js";
import * as utils from "./utils.js";

const strs = wrap("hi");
const nums = wrap(42);
const lengths = mapValues(["a", "bb"], (s) => s.length);
const sumNum = add(1, 2);
const sumStr = add("a", 2);
const nsWrap = utils.wrap(true);
const b = new Box(99);
const bv = b.get();
const isBox = b instanceof Box;
"#;
    assert_eq!(
        crate::extract_js_specifiers(main_src, "main.js"),
        vec!["./utils.js"]
    );
    let mut imports = HashMap::new();
    imports.insert("./utils.js".to_string(), &utils_summary);
    let (main_res, _) = crate::analyze_module_with_imports(main_src, "main.js", &imports, false);
    assert!(
        main_res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        main_res.diagnostics
    );

    let ty_of = |name: &str| {
        main_res
            .bindings
            .iter()
            .find(|b| b.name == name)
            .map(|b| b.inferred_type.as_str())
            .unwrap_or("<missing>")
    };
    assert_eq!(ty_of("strs"), "string[]");
    assert_eq!(ty_of("nums"), "42[]");
    assert_eq!(ty_of("lengths"), "number[]");
    assert_eq!(ty_of("sumNum"), "3");
    assert_eq!(ty_of("sumStr"), "string");
    assert_eq!(ty_of("nsWrap"), "boolean[]");
    assert_eq!(ty_of("bv"), "99");
    assert_eq!(ty_of("isBox"), "boolean");

    // 3. CommonJS `exports.wrap` / `module.exports` + `require`
    let cjs_lib = r#"
function wrap(x) {
  return [x];
}
exports.wrap = wrap;
exports.answer = 42;
"#;
    let (cjs_lib_res, cjs_summary) =
        crate::analyze_module_with_imports(cjs_lib, "lib.cjs", &empty, false);
    assert!(cjs_lib_res.diagnostics.is_empty());

    let cjs_consumer = r#"
const { wrap, answer } = require("./lib.cjs");
const s = wrap("ok");
const n = wrap(1);
const a = answer;
const ext = require("unmodeled-pkg");
"#;
    assert_eq!(
        crate::extract_js_specifiers(cjs_consumer, "app.cjs"),
        vec!["./lib.cjs", "unmodeled-pkg"]
    );
    let mut cjs_imports = HashMap::new();
    cjs_imports.insert("./lib.cjs".to_string(), &cjs_summary);
    let (cjs_res, _) =
        crate::analyze_module_with_imports(cjs_consumer, "app.cjs", &cjs_imports, false);
    assert!(cjs_res.diagnostics.is_empty());
    let cjs_ty = |name: &str| {
        cjs_res
            .bindings
            .iter()
            .find(|b| b.name == name)
            .map(|b| b.inferred_type.as_str())
            .unwrap_or("<missing>")
    };
    assert_eq!(cjs_ty("s"), "string[]");
    assert_eq!(cjs_ty("n"), "1[]");
    assert_eq!(cjs_ty("a"), "42");
    assert_eq!(cjs_ty("ext"), "Dynamic");

    // 4. Summary fingerprint stability: internal refactor preserves fingerprint; export change mutates it.
    let utils_refactored = r#"
export function wrap(x) {
  const internalTmp = x;
  return [internalTmp];
}

export function mapValues(list, fn) {
  return list.map(fn);
}

export class Box {
  constructor(v) {
    this.value = v;
  }
  get() {
    return this.value;
  }
}

export default function add(a, b) {
  return a + b;
}
"#;
    let (_, refactored_summary) =
        crate::analyze_module_with_imports(utils_refactored, "utils.js", &empty, false);
    assert_eq!(utils_summary.fingerprint, refactored_summary.fingerprint);

    let utils_changed = format!("{utils_refactored}\nexport const version = \"2.0\";\n");
    let (_, changed_summary) =
        crate::analyze_module_with_imports(&utils_changed, "utils.js", &empty, false);
    assert_ne!(utils_summary.fingerprint, changed_summary.fingerprint);
}

#[test]
fn injects_external_html_classic_scripts_in_document_order_and_supports_module_imports() {
    use std::collections::HashMap;

    let empty = HashMap::new();
    let (_, helper_summary) = crate::analyze_module_with_imports(
        r#"
function wrap(x) {
  return [x];
}
const APP_NAME = "demo";
"#,
        "helpers.js",
        &empty,
        true,
    );
    let (_, mod_summary) = crate::analyze_module_with_imports(
        r#"
export function double(n) {
  return n + n;
}
"#,
        "math.mjs",
        &empty,
        true,
    );

    let html = r#"<!doctype html>
<html>
  <head>
    <script src="https://cdn.example.com/lib.js"></script>
    <script src="./helpers.js"></script>
  </head>
  <body>
    <script>
      const items = wrap("hello");
      const title = APP_NAME;
    </script>
    <script type="module">
      import { double } from "./math.mjs";
      const doubled = double(21);
      const fromClassic = wrap(10);
    </script>
  </body>
</html>"#;

    let mut ext = HashMap::new();
    ext.insert("./helpers.js".to_string(), &helper_summary);
    let mut mods = HashMap::new();
    mods.insert("./math.mjs".to_string(), &mod_summary);

    let res = crate::analyze_html_with_deps(html, &ext, &mods);
    assert!(
        res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
    let ty_of = |name: &str| {
        res.bindings
            .iter()
            .find(|b| b.name == name)
            .map(|b| b.inferred_type.as_str())
            .unwrap_or("<missing>")
    };
    assert_eq!(ty_of("items"), "string[]");
    assert_eq!(ty_of("title"), "string");
    assert_eq!(ty_of("doubled"), "42");
    assert_eq!(ty_of("fromClassic"), "10[]");
}

#[test]
fn supports_dynamic_first_jsdoc_boundary_hints_without_breaking_polymorphism() {
    assert_inline(
        r#"
/**
 * @typedef {Object} User
 * @property {number} id
 * @property {string} name
 * @prop {string} [nick]
 */

/** @type {User} */
const u = JSON.parse("{}");
const uid = u.id;
//    ^? number
const uname = u.name;
//    ^? string

/** @type {string[]} */
const tags = [];
const firstTag = tags[0];
//    ^? string

/**
 * @returns {User}
 */
function parseUser(raw) {
  return JSON.parse(raw);
}
const parsed = parseUser("{}");
const parsedName = parsed.name;
//    ^? string

// Inline parenthesized JSDoc cast refines Dynamic boundaries cleanly:
const castVal = /** @type {{ count: number }} */ (JSON.parse("{}"));
const castCount = castVal.count;
//    ^? number

// Vague `@param {*}` NEVER degrades inferred polymorphism:
/** @param {*} x */
function wrap(x) {
  return [x];
}
const sArr = wrap("hi");
//    ^? string[]
const nArr = wrap(42);
//    ^? 42[]

// Stale `@param {string}` NEVER pollutes call-site polymorphism or emits false errors:
/** @param {string} x */
function id(x) {
  return x;
}
const numId = id(99);
//    ^? 99

// Stale `@type {number}` on a concrete literal keeps the real runtime type `string` with 0 errors:
/** @type {number} */
const realStr = "hello";
//    ^? string

// Passing `null` to a function whose stale JSDoc says `@param {User}` (without `| null`)
// MUST emit zero false-positive errors when the body guards or doesn't crash on `null`:
/** @param {User} maybeUser */
function handleOptional(maybeUser) {
  if (maybeUser) return maybeUser.name;
  return "none";
}
const optRes = handleOptional(null);
//    ^? string

// Refining a `Proxy` / `Dynamic` boundary with `@type {BaseNode}` keeps the shape open so
// dynamic Proxy properties (like Three.js TSL `.xyz` swizzles) produce zero false positives:
class BaseNode {
  constructor() {
    this.kind = "node";
  }
}
/** @type {BaseNode} */
const proxied = new Proxy({}, {});
const nodeKind = proxied.kind;
//    ^? string
proxied.xyz.mul(2);
// @no-error
"#,
    );

    // Calling a non-callable property narrowed via JSDoc `@type` catches the real crash:
    assert_inline(
        r#"
/** @type {{ count: number }} */
const cfg = JSON.parse("{}");
cfg.count();
// ^ @error: cannot call value of type `number`
"#,
    );

    // HTML `<script>` DOM narrowing via `@type {HTMLCanvasElement}`:
    let html = r#"<!doctype html>
<script>
/** @type {HTMLCanvasElement} */
const canvas = document.getElementById("c");
const url = canvas.toDataURL();
const w = canvas.width;
</script>
"#;
    let res = crate::analyze_source(html, "canvas.html");
    assert!(
        res.diagnostics.is_empty(),
        "unexpected diagnostics: {:?}",
        res.diagnostics
    );
    let ty_of = |name: &str| {
        res.bindings
            .iter()
            .find(|b| b.name == name)
            .map(|b| b.inferred_type.as_str())
            .unwrap_or("<missing>")
    };
    assert_eq!(ty_of("url"), "string");
    assert_eq!(ty_of("w"), "number");
}

#[test]
fn supports_es5_prototype_methods_and_constructor_instantiation() {
    assert_inline(
        r#"
// 1. Classic ES5 constructor + `.prototype.method` + method chaining (`return this`) + polymorphism:
function Box(v) {
  this.value = v;
}
Box.prototype.get = function () {
  return this.value;
};
Box.prototype.self = function () {
  return this;
};

const nBox = new Box(42);
const nVal = nBox.self().get();
//    ^? 42

const sBox = new Box("hello");
const sVal = sBox.get();
//    ^? string

// 2. Whole-prototype object literal & `Object.assign(Fn.prototype, ...)`:
function Counter(start) {
  this.count = start;
}
Counter.prototype = {
  read() {
    return this.count;
  },
};
Object.assign(Counter.prototype, {
  label() {
    return "counter";
  },
});
const ctr = new Counter(10);
const ctrVal = ctr.read();
//    ^? 10
const ctrLbl = ctr.label();
//    ^? string

// 3. Namespace-qualified ES5 constructor (`TWEEN.Tween.prototype.to = ...`):
const TWEEN = {};
TWEEN.Tween = function (target) {
  this._target = target;
};
TWEEN.Tween.prototype.to = function (props, dur) {
  return this;
};
TWEEN.Tween.prototype.start = function () {
  return this;
};
const tw = new TWEEN.Tween({ x: 0 }).to({ x: 10 }, 500).start();
// @no-error
"#,
    );

    // Calling a non-callable value returned from an ES5 prototype method still catches the crash!
    assert_inline(
        r#"
function Holder(v) {
  this.v = v;
}
Holder.prototype.get = function () {
  return this.v;
};
const h = new Holder(123);
const out = h.get();
out();
// ^ @error: cannot call value of type `123`
"#,
    );
}

#[test]
fn supports_nested_and_branch_scoped_object_literal_strong_updates() {
    assert_inline(
        r#"
// 1. Branch-scoped strong updates after prior conditional branches (Three.js `Object3D.toJSON`):
function serialize(hasName, items) {
  const object = {};
  object.id = 1;
  if (hasName) {
    object.name = "node";
  }
  if (items.length > 0) {
    object.children = [];
    for (let i = 0; i < items.length; i++) {
      object.children.push(items[i]);
    }
    const first = object.children[0];
    return first;
  }
  return "empty";
}
const ser = serialize(true, ["a", "b"]);
//    ^? string

// 2. Nested object literal strong updates & dynamic computed key dictionary widening
//    (Three.js `BufferGeometry.toJSON` pattern `data.data.attributes[k] = ...`):
function buildGeo(key) {
  const data = { data: { attributes: {} } };
  data.data.index = [0, 1, 2];
  data.data.attributes[key] = { size: 3 };
  const idx = data.data.index;
  const attr = data.data.attributes.position;
  return idx;
}
const indices = buildGeo("position");
//    ^? (0 | 1 | 2)[]
// @no-error
"#,
    );
}

#[test]
fn supports_branch_assigned_default_and_property_nullish_narrowing() {
    assert_inline(
        r#"
// 1. Parameter default assignment `if (!end) end = start;` across nullish & valid calls:
function pickEnd(start, end) {
  if (!end) end = start;
  return end.x;
}
const p1 = pickEnd({ x: 10 }, null);
//    ^? 10
const p2 = pickEnd({ x: 10 }, { x: 20 });
//    ^? 20

// 2. Unreachable else branch when `if (!x)` is guaranteed true propagates sibling assignments:
let target = null;
let sibling = null;
if (!target) {
  target = { x: 1 };
  sibling = { ok: "yes" };
}
const tx = target.x;
//    ^? 1
const sok = sibling.ok;
//    ^? string

// 3. Property nullish/truthiness narrowing (`if (!obj.list) obj.list = [];` & `if (obj.user !== null)`):
const holder = { list: null };
if (!holder.list) {
  holder.list = [];
}
holder.list.push(7);
const firstItem = holder.list[0];
//    ^? 7

function greetUser(flag) {
  const rec = flag ? { user: { name: "Ada" } } : { user: null };
  if (rec.user !== null) {
    return rec.user.name;
  }
  return "anon";
}
const gn = greetUser(true);
//    ^? string

// 4. Nullish / logical-or default assignments (`??=` / `||=`):
let fallback = null;
fallback ??= { count: 5 };
const fc = fallback.count;
//    ^? 5

let opt = undefined;
opt ||= { label: "default" };
const ol = opt.label;
//    ^? string
// @no-error
"#,
    );
}

#[test]
fn infers_polymorphic_conditional_branch_return_types() {
    assert_inline(
        r#"
// 1. Classic if/else property truthiness guard (eliminates `null` when property is provably truthy)
function maybeReturn(o) {
  if (o.doSomething) {
    return o.doSomething();
  } else {
    return null;
  }
}

const withFn = { doSomething: () => 10 };
const yNum = maybeReturn(withFn);
//    ^? 10

const emptyObj = {};
const yNull = maybeReturn(emptyObj);
//    ^? null

const maybeCb = true ? () => 10 : null;
const yUnion = maybeReturn({ doSomething: maybeCb });
//    ^? null | 10

// 2. Early-return guard clause (positive and negated)
function earlyPos(o) {
  if (o.doSomething) {
    return o.doSomething();
  }
  return null;
}
const ep1 = earlyPos({ doSomething: () => "ok" });
//    ^? string
const ep2 = earlyPos({});
//    ^? null

function earlyNeg(o) {
  if (!o.doSomething) return null;
  return o.doSomething();
}
const en1 = earlyNeg({ doSomething: () => true });
//    ^? boolean
const en2 = earlyNeg({});
//    ^? null

// 3. Ternary expression and SSA phi-merged reassignment
const maybeTern = (o) => (o.doSomething ? o.doSomething() : null);
const t1 = maybeTern({ doSomething: () => 42 });
//    ^? 42
const t2 = maybeTern({});
//    ^? null

function maybePhi(o) {
  let res = null;
  if (o.doSomething) {
    res = o.doSomething();
  }
  return res;
}
const p1 = maybePhi({ doSomething: () => 99 });
//    ^? 99
const p2 = maybePhi({});
//    ^? null

// 4. Compound `&&` guard on same scrutinee (`if (o && o.doSomething)`)
function safeMaybeReturn(o) {
  if (o && o.doSomething) {
    return o.doSomething();
  }
  return null;
}
const s1 = safeMaybeReturn({ doSomething: () => 7 });
//    ^? 7
const s2 = safeMaybeReturn({});
//    ^? null
const s3 = safeMaybeReturn(null);
//    ^? null

// 5. Transitive polymorphic forwarding across wrappers & `typeof` guards
function forward(x) {
  return maybeReturn(x);
}
const f1 = forward({ doSomething: () => "hi" });
//    ^? string
const f2 = forward({});
//    ^? null

function lenOrSelf(v) {
  if (typeof v === "string") {
    return v.length;
  }
  return v;
}
const l1 = lenOrSelf("hello");
//    ^? number
const l2 = lenOrSelf(true);
//    ^? boolean
const l3 = lenOrSelf(true ? "hello" : false);
//    ^? number | boolean

// 6. Soundness: potentially-falsy `number` property MUST keep both branches!
function maybeCount(o) {
  if (o.count) {
    return o.count;
  }
  return null;
}
const mc = maybeCount({ count: 10 });
//    ^? 10

// 7. Soundness: aliased/escaped object whose field is weakly mutated to `null` MUST keep both branches!
function hasTag(o) {
  if (o.tag) {
    return 1;
  }
  return null;
}
const mutObj = { tag: "ok" };
const aliasObj = mutObj;
aliasObj.tag = null;
const ym = hasTag(mutObj);
//    ^? null | 1

// 8. Termination: cyclic self-referential object guard terminates cleanly!
const cyc = { self: null };
cyc.self = cyc;
function hasSelf(x) {
  if (x.self) {
    return 1;
  }
  return null;
}
const cycRes = hasSelf(cyc);
//    ^? null | 1

// 9. Composable `GuardKind::Prop` combinator: `typeof(o.property) === "string"`,
//    `Array.isArray(o.items)`, nested paths `o.meta.kind === "num"`, bare `mode === "fast"`.
function otherThing(o) {
  if (typeof (o.property) === "string") {
    return "hello";
  }
  return null;
}
const ot1 = otherThing({ doSomething: () => 10, property: "yay" });
//    ^? string
const ot2 = otherThing({ doSomething: () => 10, property: 42 });
//    ^? null
const ot3 = otherThing({});
//    ^? null

function callIfFn(o) {
  if (typeof o.doSomething === "function") {
    return o.doSomething();
  }
  return null;
}
const cf1 = callIfFn({ doSomething: () => 10 });
//    ^? 10
const cf2 = callIfFn({ doSomething: "nope" });
//    ^? null

function firstOrEmpty(o) {
  if (Array.isArray(o.items)) {
    return o.items[0];
  }
  return null;
}
const fa1 = firstOrEmpty({ items: ["a", "b"] });
//    ^? string
const fa2 = firstOrEmpty({ items: 123 });
//    ^? null

function checkNested(o) {
  if (o.meta.kind === "num") {
    return 1;
  }
  return "other";
}
const cn1 = checkNested({ meta: { kind: "num" } });
//    ^? 1
const cn2 = checkNested({ meta: { kind: "str" } });
//    ^? string

function pickMode(mode) {
  if (mode === "fast") {
    return 1;
  }
  return "slow";
}
const pm1 = pickMode("fast");
//    ^? 1
const pm2 = pickMode("normal");
//    ^? string
// @no-error
"#,
    );
}

#[test]
fn disjunctive_flag_guard_filters_concrete_leaves_in_then_branch() {
    // Regression (Three.js `NodeBuilder.generateConst`): a disjunctive
    // `isMatrix2 || isMatrix3 || isMatrix4` flag guard inside an `&&` chain
    // must filter concrete call-site leaves (string/number/bool) out of the
    // then-branch, so `value.elements` is not proved `undefined` there.
    assert_inline(
        r#"
function extractElements(value) {
  if (value && (value.isMatrix2 || value.isMatrix3 || value.isMatrix4)) {
    return value.elements.map((x) => x);
  }
  return null;
}
const m1 = extractElements({ isMatrix3: true, elements: [1, 2] });
//    ^? (1 | 2)[]
const m2 = extractElements({ isMatrix2: true, elements: ["a"] });
//    ^? string[]
const plain = extractElements({ elements: [1, 2] });
//    ^? null
const strArg = extractElements("not a matrix");
//    ^? null
const numArg = extractElements(0);
//    ^? null

// Multi-symbol `&&`: the `typeLength >= 4` conjunct must not prevent the
// disjunctive flag guard from filtering `value` (Three.js `generateConst`).
function generateConst(typeLength, value) {
  if (typeLength >= 4 && value && (value.isMatrix2 || value.isMatrix3 || value.isMatrix4)) {
    return value.elements.map((x) => x);
  }
  return null;
}
const gc1 = generateConst(4, { isMatrix4: true, elements: [1, 2, 3] });
//    ^? null | (1 | 2 | 3)[]
// Note: `typeLength >= 4` is not yet a guard kind (numbers have no literal
// refinement), so the multi-scrutinee flow cannot prune this call yet; the
// diagnostic is fixed via then-branch filtering, but return pruning for
// numeric comparisons needs literal numeric types first.
const gc2 = generateConst(4, "not a matrix");
//    ^? null
const gc3 = generateConst(4, 0);
//    ^? null

// Two extractable conjuncts on different scrutinees: the conjunction must
// prune both branches' returns (then iff *every* conjunct holds).
function gatedElements(value, other) {
  if (value && value.isMatrix2 && other.ready) {
    return value.elements.map((x) => x);
  }
  return null;
}
const g1 = gatedElements({ isMatrix2: true, elements: [1, 2] }, { ready: true });
//    ^? (1 | 2)[]
const g2 = gatedElements({ isMatrix2: true, elements: [1, 2] }, { ready: false });
//    ^? null
const g3 = gatedElements("not a matrix", { ready: true });
//    ^? null
// @no-error
"#,
    );
}

#[test]
fn infers_conditional_short_circuit_and_optional_chaining() {
    assert_inline(
        r#"
// 1. Polymorphic nullish coalescing (`??`)
const getCount = (o) => o.count ?? "none";
const gc1 = getCount({ count: 0 });
//    ^? 0
const gc2 = getCount({});
//    ^? string
const gc3 = getCount({ count: true ? 5 : null });
//    ^? string | 5

// 2. Polymorphic logical `&&` and `||`
const runAnd = (o) => o.doSomething && o.doSomething();
const ra1 = runAnd({ doSomething: () => 10 });
//    ^? 10
const ra2 = runAnd({});
//    ^? undefined
const ra3 = runAnd({ doSomething: true ? () => 10 : null });
//    ^? null | 10

const pickOr = (o) => o.fn || (() => "fallback");
const po1 = pickOr({ fn: () => 10 });
//    ^? () => 10
const po2 = pickOr({});
//    ^? () => string

// 3. Optional chaining (`?.`, `?.()`, `?.[k]`, and deep chains `o?.inner?.doSomething?.()`)
const runOpt = (o) => o.doSomething?.();
const ro1 = runOpt({ doSomething: () => 10 });
//    ^? 10
const ro2 = runOpt({});
//    ^? undefined
const ro3 = runOpt({ doSomething: true ? () => 10 : null });
//    ^? undefined | 10

const deepOpt = (o) => o?.inner?.doSomething?.();
const do1 = deepOpt({ inner: { doSomething: () => "ok" } });
//    ^? string
const do2 = deepOpt({ inner: {} });
//    ^? undefined
const do3 = deepOpt({ inner: null });
//    ^? undefined
const do4 = deepOpt(null);
//    ^? undefined
const do5 = deepOpt(true ? { inner: { doSomething: () => 99 } } : null);
//    ^? undefined | 99

// 4. Concrete-lhs fast path for `??`, `||`, `&&`, and `?.`
const bChain = 1 < 2 && 3 < 4 && 5 < 6;
//    ^? boolean
const cOrObj = { a: 1 } || "fallback";
//    ^? { a: 1 }
const cOrNull = null || "fallback";
//    ^? string
const cAndObj = { a: 1 } && 42;
//    ^? 42
const cAndNull = null && 42;
//    ^? null
const cCoalesce = 0 ?? "fallback";
//    ^? 0
const cOptObj = ({ v: "ok" })?.v;
//    ^? string
const cOptNull = null?.v;
//    ^? undefined

// 4. Short-circuiting across non-optional tail link (`o?.a.b` does NOT crash when `o` is null!)
const chainTail = (o) => o?.a.b;
const ct1 = chainTail({ a: { b: 42 } });
//    ^? 42
const ct2 = chainTail(null);
//    ^? undefined

// 5. Combined optional chaining + nullish coalescing
const optCoalesce = (o) => o?.doSomething?.() ?? "default";
const oc1 = optCoalesce({ doSomething: () => 7 });
//    ^? 7
const oc2 = optCoalesce({});
//    ^? string
const oc3 = optCoalesce(null);
//    ^? string
// @no-error
"#,
    );
}

#[test]
fn infers_instanceof_and_switch_conditional_pruning() {
    assert_inline(
        r#"
// 1. Polymorphic `instanceof` guard (including subclassing & property paths `o.pet instanceof Dog`)
class Animal {
  move() { return "step"; }
}
class Dog extends Animal {
  bark() { return "woof"; }
}
class Cat extends Animal {
  meow() { return 42; }
}

function speak(pet) {
  if (pet instanceof Dog) {
    return pet.bark();
  }
  if (pet instanceof Cat) {
    return pet.meow();
  }
  return null;
}

const sDog = speak(new Dog());
//    ^? string
const sCat = speak(new Cat());
//    ^? 42
const sPlain = speak({});
//    ^? null
const sUnion = speak(true ? new Dog() : new Cat());
//    ^? string | 42

function ownerBark(o) {
  if (o.pet instanceof Dog) {
    return o.pet.bark();
  }
  return null;
}
const ob1 = ownerBark({ pet: new Dog() });
//    ^? string
const ob2 = ownerBark({ pet: new Cat() });
//    ^? null

// 2. Discriminated `switch (msg.kind)` with per-case pruning and exhaustive union elimination!
function handleMsg(msg) {
  switch (msg.kind) {
    case "num":
      return msg.val + 1;
    case "str":
      return msg.val.toUpperCase();
    case "a":
    case "b":
      return true;
    default:
      return null;
  }
}

const h1 = handleMsg({ kind: "num", val: 10 });
//    ^? 11
const h2 = handleMsg({ kind: "str", val: "hi" });
//    ^? string
const h3 = handleMsg({ kind: "a" });
//    ^? boolean
const h4 = handleMsg({ kind: "other" });
//    ^? null
const h5 = handleMsg(true ? { kind: "num", val: 10 } : { kind: "str", val: "hi" });
//    ^? string | 11

// 3. `switch (typeof v)` conditional pruning!
function describeType(v) {
  switch (typeof v) {
    case "string":
      return v.length;
    case "boolean":
      return "bool";
    default:
      return null;
  }
}
const d1 = describeType("abc");
//    ^? number
const d2 = describeType(true);
//    ^? string
const d3 = describeType(99);
//    ^? null
// @no-error
"#,
    );
}

#[test]
fn infers_boolean_literal_discriminants_and_result_narrowing() {
    assert_inline(
        r#"
// 1. User-facing display still renders boolean literals cleanly as `boolean`
const flagTrue = true;
//    ^? boolean

// 2. Discriminated Result objects: `{ ok: true, value }` vs `{ ok: false, error }`
function unwrap(res) {
  if (res.ok) {
    return res.value;
  }
  return res.error;
}
const okVal = unwrap({ ok: true, value: 42 });
//    ^? 42
const errVal = unwrap({ ok: false, error: "boom" });
//    ^? string

// 3. Explicit `=== true` / `=== false` equality guards on boolean discriminants
function unwrapExplicit(res) {
  if (res.ok === true) {
    return res.value;
  }
  return res.error;
}
const ue1 = unwrapExplicit({ ok: true, value: "yay" });
//    ^? string
const ue2 = unwrapExplicit({ ok: false, error: 500 });
//    ^? 500

// 4. Concrete union narrowing on `{ ok: true, value } | { ok: false, error }`
const result = true ? { ok: true, value: 100 } : { ok: false, error: "fail" };
if (result.ok) {
  const v = result.value;
  //    ^? 100
} else {
  const e = result.error;
  //    ^? string
}
const both = unwrap(result);
//    ^? string | 100

// 5. Runtime non-literal `boolean` keeps both branches soundly
const dynOk = 1 < 2;
const dynRes = unwrap({ ok: dynOk, value: 10, error: "bad" });
//    ^? string | 10
// @no-error
"#,
    );
}

#[test]
fn infers_stored_typeof_temps_and_auto_inferred_predicate_functions() {
    assert_inline(
        r#"
// 1. Stored `const t = typeof o.property;` used in `if` and `switch`
function checkStored(o) {
  const t = typeof o.property;
  if (t === "string") {
    return o.property.toUpperCase();
  }
  return null;
}
const cs1 = checkStored({ property: "yay" });
//    ^? string
const cs2 = checkStored({ property: 42 });
//    ^? null

function switchStored(o) {
  const t = typeof o.val;
  switch (t) {
    case "string":
      return o.val.length;
    case "number":
      return o.val * 2;
    default:
      return null;
  }
}
const ss1 = switchStored({ val: "abc" });
//    ^? number
const ss2 = switchStored({ val: 21 });
//    ^? number
const ss3 = switchStored({ val: false });
//    ^? null

// 2. Auto-inferred type-guard predicate functions (zero `x is string` annotations!)
function isString(x) {
  return typeof x === "string";
}
const hasDoSomething = (o) => Boolean(o && typeof o.doSomething === "function");

function usePreds(v) {
  if (isString(v)) {
    return v.toUpperCase();
  }
  return 0;
}
const up1 = usePreds("hello");
//    ^? string
const up2 = usePreds(123);
//    ^? 0

function usePropPred(o) {
  if (isString(o.property)) {
    return o.property.toUpperCase();
  }
  return null;
}
const upp1 = usePropPred({ property: "yay" });
//    ^? string
const upp2 = usePropPred({});
//    ^? null

function runSafe(o) {
  if (hasDoSomething(o)) {
    return o.doSomething();
  }
  return null;
}
const rs1 = runSafe({ doSomething: () => 10 });
//    ^? 10
const rs2 = runSafe({});
//    ^? null
const rs3 = runSafe(null);
//    ^? null

// 3. Hoisted predicate function called before its declaration + negated predicate!
function earlyPred(o) {
  if (!isCallable(o)) return null;
  return o();
}
function isCallable(f) {
  return typeof f === "function";
}
const ep1 = earlyPred(() => "done");
//    ^? string
const ep2 = earlyPred(42);
//    ^? null
// @no-error
"#,
    );
}

#[test]
fn class_and_object_getters_setters_and_dynamic_prototype_extensions() {
    // 1. Class `set` and `get` accessors (including setter-only, getter-only, and getter+setter)
    //    must expose property cells rather than callable `Func` values.
    assert_inline(
        r#"
class Texture {
  constructor() {
    this._version = 0;
  }
  set needsUpdate(value) {
    if (value === true) this._version += 1;
  }
  get version() {
    return this._version;
  }
  set label(v) {
    this._label = v;
  }
  get label() {
    return "tex";
  }
}

const tex = new Texture();
tex.needsUpdate = true;
const ver = tex.version;
//    ^? 0
const lbl = tex.label;
//    ^? string
tex.label = "diffuse";

const obj = {
  set flag(v) {
    this._f = v;
  },
  get tag() {
    return "ok";
  },
};
obj.flag = true;
const tag = obj.tag;
//    ^? string

class Box {
  constructor(v) {
    this._v = v;
  }
  get value() {
    return this._v;
  }
}
const bs = new Box("hi").value;
//    ^? string
const bn = new Box(42).value;
//    ^? 42

// 2. Dynamic prototype extension opens that class & its subclasses without opening unrelated classes.
class BaseNode {
  constructor() {
    this.isNode = true;
  }
}
class SubNode extends BaseNode {}
const protoMixin = Object.create(Object.getPrototypeOf(BaseNode.prototype));
Object.setPrototypeOf(BaseNode.prototype, protoMixin);

const sn = new SubNode();
const chained = sn.lessThan(1).xyz();

class ClosedWidget {
  constructor() {
    this.id = 1;
  }
}
const w = new ClosedWidget();
w.missing();
// ^ @error: cannot call value of type `undefined`
"#,
    );

    // 3. Computed prototype writes (`Cls.prototype[k] = ...`) and `Object.defineProperty(Cls.prototype, ...)`
    assert_inline(
        r#"
class DynA {}
function register(k, fn) {
  DynA.prototype[k] = fn;
}
register("foo", () => 1);
const a = new DynA();
a.foo();

class DynB {}
Object.defineProperty(DynB.prototype, "bar", { value: () => 2 });
const b = new DynB();
b.bar();
// @no-error
"#,
    );
}

#[test]
fn resolves_this_constructor_cloning_and_object_prototype_methods() {
    assert_inline(
        r#"
class Vec3 {
  constructor(x, y, z) {
    this.x = x;
    this.y = y;
    this.z = z;
  }
  clone() {
    return new this.constructor(this.x, this.y, this.z);
  }
  lerp(other, t) {
    this.x += (other.x - this.x) * t;
    return this;
  }
}

class NamedVec3 extends Vec3 {
  constructor(x, y, z) {
    super(x, y, z);
    this.tag = "named";
  }
}

const v1 = new Vec3(1, 2, 3);
const v2 = v1.clone();
//    ^? Vec3
const v3 = v1.clone().lerp(v2, 0.5).clone();
//    ^? Vec3
const nv1 = new NamedVec3(1, 2, 3);
const nv2 = nv1.clone();
//    ^? NamedVec3
const s = v1.toString();
//    ^? string
const hasX = ({ x: 1 }).hasOwnProperty("x");
//    ^? boolean

// Nested sibling hoisted functions inside a constructor calling `.clone().lerp(...)`
class Poly {
  constructor(indices) {
    subdivide(1);
    function subdivide(detail) {
      const a = new Vec3(0, 0, 0);
      const b = new Vec3(1, 1, 1);
      for (let i = 0; i < indices.length; i += 1) {
        subdivideFace(a, b, detail);
      }
    }
    function subdivideFace(a, b, detail) {
      const mid = a.clone().lerp(b, 0.5);
      return mid.clone().lerp(b, detail);
    }
  }
}
const p = new Poly([0, 1]);

// Cycle safety: recursive `new this.constructor().boom()` must terminate cleanly.
class RecClone {
  boom() {
    return new this.constructor().boom();
  }
}
const rc = new RecClone().boom();
// @no-error
"#,
    );
}

#[test]
fn tracks_cross_method_post_init_fields_guarded_reset_and_circular_linked_lists() {
    // 1. Positive: post-init class field callback, guarded null/undefined reset, closure-assigned
    //    parameter, and circular doubly-linked list (earcut pattern) -> zero false positives.
    assert_inline(
        r#"
class BlurNode {
  constructor() {
    this._texture = null;
    this._renderTarget = null;
    this._onTextureDispose = () => {
      this._texture.removeEventListener("dispose", this._onTextureDispose);
      this._renderTarget.dispose();
    };
  }
  updateBefore(tex) {
    this._texture = tex;
    this._renderTarget = { dispose() {} };
  }
}

function makeManager() {
  let session = null;
  let boxMesh;
  function onSessionEnd() {
    session.removeEventListener("end", onSessionEnd);
    session = null;
  }
  function setSession(value) {
    session = value;
  }
  function initMesh() {
    boxMesh = { geometry: { dispose() {} }, material: { dispose() {} } };
  }
  function dispose() {
    if (boxMesh !== undefined) {
      boxMesh.geometry.dispose();
      boxMesh.material.dispose();
      boxMesh = undefined;
    }
  }
  return { onSessionEnd, setSession, initMesh, dispose };
}

function createNode(x, y) {
  return { x, y, prev: null, next: null };
}
function linkSelf(x, y) {
  const p = createNode(x, y);
  p.prev = p;
  p.next = p;
  return p;
}
const head = linkSelf(1, 2);
const nx = head.next.x;
//    ^? 1
// @no-error
"#,
    );

    // 2. Negative: fields/vars that are NEVER assigned a compatible non-null value MUST still error!
    assert_inline(
        r#"
class BrokenNode {
  constructor() {
    this._neverSet = null;
    this._bad = () => {
      this._neverSet.dispose();
      // ^ @error: cannot read property `dispose` of `null`
    };
  }
}

function alwaysNullObj() {
  const o = { a: null };
  return o.a.foo;
  //     ^ @error: cannot read property `foo` of `null`
}
"#,
    );
}

#[test]
fn narrows_unresolved_instanceof_guards_as_non_nullish() {
    assert_inline(
        r#"
class Source {
  constructor(data = null) {
    this.data = data;
  }
  getWidth() {
    const data = this.data;
    if (typeof HTMLVideoElement !== "undefined" && data instanceof HTMLVideoElement) {
      return data.videoWidth;
    } else if (typeof VideoFrame !== "undefined" && data instanceof VideoFrame) {
      return data.displayWidth;
    } else if (data !== null) {
      return data.width || 0;
    } else {
      return 0;
    }
  }
}

const empty = new Source();
const w0 = empty.getWidth();
const img = new Source({ width: 256 });
const w1 = img.getWidth();

// Concrete union: unresolved `instanceof` removes `null`/`undefined` on the `then` branch
// without falsely collapsing the `else` branch to `null`.
function checkUnresolved(v) {
  if (v instanceof CustomGlobal) {
    return v.tag;
  } else if (v !== null && v !== undefined) {
    return v.fallback;
  }
  return "none";
}
const r1 = checkUnresolved(null);
const r2 = checkUnresolved(undefined);
const r3 = checkUnresolved({ tag: "a", fallback: "b" });
// @no-error
"#,
    );
}

#[test]
fn default_initializer_does_not_inject_default_for_unknown_argument() {
    assert_inline(
        r#"
class DataTexture {
  constructor(data = null) {
    this.image = { data: data };
  }
}

function make(value) {
  const texture = new DataTexture(value.slice());
//        ^? DataTexture
  texture.image.data.set(1);
//              ^? unknown
  return texture;
}
// @no-error
"#,
    );
}

#[test]
fn models_promise_optional_then_handlers_map_set_iterators_and_array_string_methods() {
    assert_inline(
        r#"
// 1. Promise.then with 1 argument (omitted onRejected) & Response methods
const p1 = Promise.resolve(42).then((n) => n + 1);
//    ^? Promise<43>
const p2 = fetch("/api/data")
  .then((res) => {
    const len = res.headers.get("Content-Length");
    return res.blob();
  })
  .then((b) => b);
const p3 = Promise.all([p1]).then(() => "done");
//    ^? Promise<string>

// 2. Map & Set keys/values/entries/forEach preserve inferred element types
const m = new Map();
m.set("a", 10);
for (const k of m.keys()) {
  const ku = k.toUpperCase();
  //    ^? string
}
for (const v of m.values()) {
  const v2 = v + 1;
  //    ^? 11
}
const s = new Set();
s.add("hello");
for (const item of s.values()) {
  const len = item.length;
  //    ^? number
}

// 3. Array splice / fill / flatMap / reduce / at & String match / search
const arr = [1, 2, 3];
const removed = arr.splice(0, 1);
//    ^? (1 | 2 | 3)[]
const filled = Array(4).fill(0);
const itemAt = arr.at(-1);
//    ^? undefined | 1 | 2 | 3

const matchRes = "foo-123".match(/\d+/);
//    ^? null | string[]
const idx = "hello".search(/l/);
//    ^? number
// @no-error
"#,
    );
}

#[test]
fn infers_static_class_methods_properties_blocks_and_navigator_gpu() {
    assert_inline(
        r#"
let _ltcLib = null;

class RectLight {
  static version = 2;
  static {
    this.prototype.isRectLight = true;
  }
  static get kind() {
    return "rect";
  }
  static setLTC(lib) {
    _ltcLib = lib;
  }
  setup() {
    return _ltcLib.LTC_FLOAT_1;
  }
}

const ver = RectLight.version;
//    ^? 2
const k = RectLight.kind;
//    ^? string
const inst = new RectLight();

// Array.prototype.constructor (`new arr.constructor(n)`) preserves element type
function cloneArr(xs) {
  return new xs.constructor(xs.length);
}
const clonedNums = cloneArr([1, 2, 3]);
//    ^? (1 | 2 | 3)[]

// Self-referential object init inside a block (`WebGLBackground.js` pattern)
const entryCache = new Map();
function getEntry(key, tex) {
  let entry = entryCache.get(key);
  if (entry === undefined) {
    entry = {
      texture: null,
      onDispose: function () {
        entry.texture.removeEventListener("dispose", entry.onDispose);
      },
    };
    entryCache.set(key, entry);
  }
  entry.texture = tex;
  return entry;
}
// @no-error
"#,
    );

    assert_inline_html(
        r#"<script>
const fmt = navigator.gpu.getPreferredCanvasFormat();
//    ^? string
// @no-error
</script>"#,
    );
}

#[test]
fn preserves_non_null_narrowing_across_calls_when_only_block_assigned() {
    assert_inline(
        r#"
function updateController(grip, frame, space) {
  let gripPose = null;
  if (grip !== null && space) {
    gripPose = frame.getPose(space);
    if (gripPose !== null) {
      grip.applyMatrix(gripPose.transform);
      if (gripPose.linearVelocity) {
        grip.copyVel(gripPose.linearVelocity);
      } else {
        grip.hasLinear = false;
      }
      if (gripPose.angularVelocity) {
        grip.copyAng(gripPose.angularVelocity);
      }
    }
  }
}
// @no-error
"#,
    );
}

#[test]
fn narrows_this_property_guards_in_ternary_if_and_short_circuit() {
    assert_inline(
        r#"
class TexNode {
  constructor() {
    this.referenceNode = null;
    this._mergeable = true;
    this._value = 0;
  }
  get mergeable() {
    return this.referenceNode ? this.referenceNode.mergeable : this._mergeable;
  }
  get value() {
    return this.referenceNode ? this.referenceNode.value : this._value;
  }
  getBase() {
    if (!this.referenceNode) return this;
    return this.referenceNode.getBase();
  }
  hasNested() {
    return this.referenceNode && this.referenceNode.mergeable;
  }
}

const t = new TexNode();
const m = t.mergeable;
const b = t.getBase();
// @no-error
"#,
    );

    // Assigning `this.referenceNode = null` must invalidate earlier `this.referenceNode` narrowing.
    assert_inline(
        r#"
class InvalidateThis {
  constructor() {
    this.ref = null;
  }
  bad() {
    if (this.ref !== null) {
      this.ref = null;
      return this.ref.x;
    }
    return 0;
  }
}
new InvalidateThis().bad();
// ^ @error: cannot read property `x` of `null`
"#,
    );
}

#[test]
fn preserves_numeric_literal_types_and_folds_addition() {
    assert_inline(
        r#"
const int = 42;
//    ^? 42

const frac = 2.5;
//    ^? 2.5

const neg = -4;
//    ^? -4

const negZero = -0;
//    ^? 0

const overflow = 1e999;
//    ^? Infinity

const negOverflow = -1e999;
//    ^? -Infinity

const nanFold = 1e999 + -1e999;
//    ^? NaN

const infPlus = 1e999 + 1;
//    ^? Infinity

const summed = 1 + 2;
//    ^? 3

const summedFrac = 2 + 0.5;
//    ^? 2.5

const obj = { num: 4 };
//    ^? { num: 4 }

const fromObj = obj.num;
//    ^? 4
// @no-error
"#,
    );
}

#[test]
fn numeric_literals_do_not_pollute_polymorphic_callsites() {
    assert_inline(
        r#"
function wrap(x) {
  return x;
}

const one = wrap(1);
//    ^? 1

const two = wrap(2);
//    ^? 2

const unknown = wrap(1 + 2);
//    ^? 3

function addOne(x) {
  return x + 1;
}

const plus = addOne(41);
//    ^? 42
// @no-error
"#,
    );
}

#[test]
fn numeric_literals_survive_string_guard_branch_pruning() {
    assert_inline(
        r#"
function dependsOnString(str) {
  if (str === 'option1') {
    return 4;
  }
  if (str === 'option2') {
    return { num: 4 };
  }
  return null;
}

const a = dependsOnString('option1');
//    ^? 4

const b = dependsOnString('option2');
//    ^? { num: 4 }

const c = dependsOnString('other');
//    ^? null
// @no-error
"#,
    );
}

#[test]
fn numeric_literal_still_errors_when_called() {
    assert_inline(
        r#"
const n = 42;
n();
// @error: cannot call value of type `42`
"#,
    );
}

fn array_with_tail(prefix: &str, tail: &str) -> String {
    format!("[{prefix}, {tail}]")
}

fn repeat_prefix(entry: &str, count: usize) -> String {
    std::iter::repeat_n(entry, count)
        .collect::<Vec<_>>()
        .join(", ")
}

fn distinct_prefix(count: usize) -> String {
    (1..=count)
        .map(|n| n.to_string())
        .collect::<Vec<_>>()
        .join(", ")
}

fn choose_fixture(values: &str, call: &str, tail: &str) -> String {
    format!(
        r#"
function choose(n) {{
  if (n) return null;
  return {{ ok: 1 }};
}}
const values = {values};
{call}
{tail}
"#
    )
}

#[test]
fn truncated_64_leaf_guard_keeps_both_branches() {
    // Repeated and distinct prefixes: the unseen trailing `0` must keep
    // the else branch, with the exact union type at the call.
    for prefix in [repeat_prefix("1", 64), distinct_prefix(64)] {
        assert_inline(&choose_fixture(
            &array_with_tail(&prefix, "0"),
            "const result = choose(values[64]);\n//    ^? null | { ok: 1 }",
            "const access = result.ok;\n// @no-error",
        ));
    }
}

#[test]
fn complete_truthy_prefixes_still_prune_guard_and_error() {
    // 63 and exactly-64 truthy leaves (plain and `+ 1`): complete, so
    // the guard prunes and the `null` access is a genuine error.
    for (count, call) in [
        (63, "const access = choose(values[0]).ok;"),
        (64, "const access = choose(values[0]).ok;"),
        (64, "const access = choose(values[0] + 1).ok;"),
    ] {
        assert_inline(&choose_fixture(
            &format!("[{}]", distinct_prefix(count)),
            call,
            "// @error: cannot read property `ok` of `null`",
        ));
    }
}

#[test]
fn truncated_64_leaf_array_keeps_default_param_for_trailing_undefined() {
    assert_inline(&format!(
        r#"
function pick(x = () => {{}}) {{
  return x;
}}
const values = {};
const picked = pick(values[64]);
//    ^? 1 | (() => undefined)
picked();
// @no-error
"#,
        array_with_tail(&repeat_prefix("1", 64), "undefined")
    ));
}

#[test]
fn truncated_64_leaf_getprop_key_keeps_unseen_handler() {
    assert_inline(&format!(
        r#"
const table = {{ bad: 1, good: () => {{}} }};
const values = {};
const result = table[values[64]];
//    ^? 1 | Dynamic
result();
// @no-error
"#,
        array_with_tail(&repeat_prefix("'bad'", 64), "'good'")
    ));
}

#[test]
fn complete_getprop_key_still_errors_for_noncallable_handler() {
    assert_inline(
        r#"
const table = { bad: 1, good: () => {} };
const result = table["bad"];
result();
// @error: cannot call value of type `1`
"#,
    );
}

#[test]
fn truncated_64_leaf_add_keeps_falsy_sum_branch() {
    assert_inline(&choose_fixture(
        &array_with_tail(&distinct_prefix(64), "-1"),
        "const access = choose(values[64] + 1).ok;",
        "// @no-error",
    ));
}

#[test]
fn truncated_64_leaf_prop_guard_keeps_both_branches() {
    assert_inline(&format!(
        r#"
function check(o) {{
  if (o.flag) return null;
  return {{ ok: 1 }};
}}
const flags = {};
const obj = {{ flag: flags[64] }};
const result = check(obj);
//    ^? null | {{ ok: 1 }}
const access = result.ok;
//    ^? 1
// @no-error
"#,
        array_with_tail(&distinct_prefix(64), "0")
    ));
}

#[test]
fn default_param_isolation_across_call_sites() {
    assert_inline(
        r#"
function pick(x = () => {}) {
  return x;
}
pick(undefined)();
// @no-error
const bad = pick(1);
bad();
// @error: cannot call value of type `1`
"#,
    );
}

#[test]
fn truncated_64_leaf_correlated_call_keeps_unseen_handler() {
    assert_inline(&format!(
        r#"
const handlers = {{ bad: x => 1, good: x => () => {{}} }};
const variants = {};
const item = variants[64];
const result = handlers[item.tag](item.v);
result();
// @no-error
"#,
        array_with_tail(
            &repeat_prefix("{ tag: 'bad', v: 1 }", 64),
            "{ tag: 'good', v: 0 }"
        )
    ));
}

#[test]
fn truncated_64_leaf_array_push_widens_unseen_array() {
    assert_inline(&format!(
        r#"
const last = [1];
const arrays = {};
const dest = arrays[64];
dest.push(() => {{}});
const result = last[1];
result();
// @no-error
"#,
        array_with_tail(&repeat_prefix("[1]", 64), "last")
    ));
}

#[test]
fn truncated_64_leaf_weak_write_widens_unseen_target() {
    // The 65th target (`last`) is beyond the proof cap, but the weak
    // write through `update` must still widen its field cell.
    assert_inline(&format!(
        r#"
function update(item) {{
  item.f = () => {{}};
}}
const last = {{ f: 1 }};
const targets = {};
update(targets[64]);
const result = last.f;
result();
// @no-error
"#,
        array_with_tail(&repeat_prefix("{ f: 1 }", 64), "last")
    ));
}

#[test]
fn wrapped_getprop_truncation_widens_through_return_var() {
    // The truncation fallback must propagate along the already-attached
    // Var -> Var upper bound from `lookup`'s return var to the call site.
    assert_inline(&format!(
        r#"
const t = {{ bad: 1, good: () => {{}} }};
function lookup(k) {{
  return t[k];
}}
const ks = {};
const result = lookup(ks[64]);
//    ^? 1 | Dynamic
result();
// @no-error
"#,
        array_with_tail(&repeat_prefix("'bad'", 64), "'good'")
    ));
}

#[test]
fn wrapped_dispatch_truncation_widens_through_return_var() {
    assert_inline(&format!(
        r#"
const t = {{ bad: x => 1, good: x => () => {{}} }};
function lookup(item) {{
  return t[item.key](item.val);
}}
const ks = {};
const result = lookup(ks[64]);
//    ^? 1 | Dynamic
result();
// @no-error
"#,
        array_with_tail(
            &repeat_prefix("{ key: 'bad', val: 1 }", 64),
            "{ key: 'good', val: 0 }"
        )
    ));
}

#[test]
fn wrapped_add_truncation_keeps_falsy_branch_through_wrapper() {
    assert_inline(&format!(
        r#"
function choose(n) {{
  if (n) return null;
  return {{ ok: 1 }};
}}
function sum(i) {{
  return i + 1;
}}
const xs = {};
const result = choose(sum(xs[64]));
//    ^? null | {{ ok: 1 }}
const access = result.ok;
// @no-error
"#,
        array_with_tail(&repeat_prefix("1", 64), "-1")
    ));
}

#[test]
fn guarded_callback_beyond_64_leaves_is_forwarded() {
    // GuardFilter forwarding is uncapped: the 65th callback must reach
    // the result (exact type, no Dynamic fallback).
    for guard in ["if (x) return x;", "if (x !== undefined) return x;"] {
        assert_inline(&format!(
            r#"
function pass(x) {{{guard} return 1;}}
const xs = {};
const result = pass(xs[64]);
//    ^? 1 | (() => undefined)
result();
// @no-error
"#,
            array_with_tail(&repeat_prefix("1", 64), "() => {}")
        ));
    }
}

#[test]
fn default_param_beyond_64_leaves_keeps_non_undefined_value() {
    // A non-`undefined` 65th value must be forwarded precisely (no
    // blanket default, no Dynamic), so `toFixed` stays callable.
    assert_inline(&format!(
        r#"
function pick(x = null) {{
  return x;
}}
const values = {};
const result = pick(values[64]);
//    ^? 1 | 2
result.toFixed();
// @no-error
"#,
        array_with_tail(&repeat_prefix("1", 64), "2")
    ));
}
