# Golden Test Corpus

This document defines the canonical JavaScript test cases that measure whether `jscheck` achieves its mission. Each case uses the inline expectation notation (`// ^?` for inferred hover types, `// @error` for guaranteed Success-Typing errors, `// @no-error` for dynamic idioms that **must not** trigger false positives).

As phases in [`ROADMAP.md`](./ROADMAP.md) are completed, migrate these cases directly into automated integration test fixtures.

---

## 1. Polymorphic Functions Without Annotations (Phase 1)

```js
function wrap(x) {
  return [x];
}
// wrap: <T>(x: T) => T[]

const a = wrap("hello");
//    ^? string[]

const b = wrap(42);
//    ^? number[]

// Isolation check: calling wrap(42) must NOT pollute `a` into `(string | number)[]`.
```

```js
// Higher-order generic wrapper (something strict TypeScript struggles to type!)
function trace(fn) {
  return (...args) => fn(...args);
}

const tracedWrap = trace(wrap);
const c = tracedWrap(true);
//    ^? boolean[]
```

---

## 2. Backward / Usage-Based Inference on Uncalled Functions (Phase 1)

```js
export function greet(user) {
  //                  ^? { name: { toUpperCase: () => T } }
  return user.name.toUpperCase();
}
```

```js
// Calling greet with a bad shape must catch the mismatch via provenance
greet({ name: 123 });
//            ^^^ @error: property `toUpperCase` does not exist on `number`
```

---

## 3. Dynamic Operator Polymorphism (Phase 2)

```js
function add(a, b) {
  return a + b;
}

const n = add(1, 2);
//    ^? number

const s = add("foo", "bar");
//    ^? string

const mixed = add("count: ", 5);
//    ^? string
```

---

## 4. Control-Flow Narrowing & Correlated Unions (Phase 2)

```js
function format(val) {
  if (typeof val === "string") {
    return val.toUpperCase(); // val narrowed to string
  }
  if (typeof val === "number") {
    return val.toFixed(2); // val narrowed to number
  }
  return "";
}

const out = format(Math.random() > 0.5 ? "hi" : 3.14);
//    ^? string
```

```js
// Correlated union dispatch (rejected by strict TypeScript, valid dynamic JS!)
const handlers = {
  num: (x) => x.toFixed(2),
  str: (x) => x.toUpperCase(),
};

function dispatch(msg) {
  return handlers[msg.kind](msg.val);
  // @no-error
}

const r1 = dispatch({ kind: "num", val: 3.14 });
//    ^? string

const r2 = dispatch({ kind: "str", val: "ok" });
//    ^? string
```

---

## 5. Recursion & Termination Safety (Phase 2)

```js
// Direct recursion — must infer cleanly without infinite loop
function fact(n) {
  return n <= 1 ? 1 : n * fact(n - 1);
}

const f = fact(5);
//    ^? number
```

```js
// Structurally growing recursion — MUST terminate via widening (recursive type μT)
function nest(n) {
  return n <= 0 ? 0 : [nest(n - 1)];
}

const nested = nest(10);
//    ^? number | μT. (number | T)[]   (exact syntax may be simplified, must terminate!)
```

```js
// Untyped Y-combinator self-application — MUST terminate and not panic
const Y = (f) => ((x) => f((y) => x(x)(y)))((x) => f((y) => x(x)(y)));
// @no-error (must not stack overflow or hang!)
```

---

## 6. Imperative Mutation & Aliasing (Phase 3)

```js
// Local unescaped object literal — strong updates
function makeUser(name) {
  const obj = {};
  obj.name = name;
  obj.active = true;
  return obj;
}

const u = makeUser("Ada");
//    ^? { name: string, active: boolean }
```

```js
// Local empty array evolution
function collect() {
  const items = [];
  items.push(1);
  items.push(2);
  return items;
}

const nums = collect();
//    ^? number[]
```

```js
// Escaped / aliased mutation — weak update (must widen, not lie)
const shared = { x: 1 };
function mutate(o) {
  o.x = "changed";
}
mutate(shared);
const val = shared.x;
//    ^? number | string
```

---

## 7. `this` Binding Sensitivity (Phase 3)

```js
const counter = {
  value: 0,
  inc() {
    this.value += 1;
    return this.value;
  },
};

const n = counter.inc();
//    ^? number

// Detached method call loses `this` (strict mode `this === undefined`)
const detached = counter.inc;
detached();
// @error: cannot read property `value` of `undefined`
```

---

## 8. Success Typing: Guaranteed Crashes vs. Valid Dynamic Idioms (Phase 4)

```js
// MUST ERROR: guaranteed runtime crash
function getPort() {
  return 8080;
}
const port = getPort();
port();
// ^ @error: cannot call value of type `number` (origin: getPort)
```

```js
// MUST ERROR: guaranteed null dereference
function findNothing() {
  return null;
}
const x = findNothing();
x.foo;
// ^ @error: cannot read property `foo` of `null`
```

```js
// MUST NOT ERROR: might succeed at runtime (Success Typing principle)
function maybeRun(x) {
  if (x) {
    return x.run();
  }
  return null;
}
maybeRun(null);
// @no-error (the `if (x)` guard protects `.run()`)
```

```js
// MUST NOT ERROR: a default initializer must not invent a null flow for an opaque argument
class DataTexture {
  constructor(data = null) {
    this.image = { data: data };
  }
}
function make(value) {
  const texture = new DataTexture(value.slice());
  texture.image.data.set(1);
}
// @no-error (the argument may be undefined at runtime, but `unknown` is not a provable `null`)
```

```js
// MUST NOT ERROR: exhausting the deferred queue must not drop an escaped weak property write
const entry = { renderTarget: null };
function setTarget(o, value) {
  o.renderTarget = value; // escaped alias: weak update
}
setTarget(entry, producer()); // `producer()` may return any runtime value
return entry.renderTarget.texture;
// @no-error (the field was widened by the weak write; it is not provably `null`)
```

---

## 9. Multi-File & Standard Library (Phase 5)

```js
// utils.js
export function mapValues(list, fn) {
  return list.map(fn);
}

// main.js
import { mapValues } from "./utils.js";

const lengths = mapValues(["a", "bb", "ccc"], (s) => s.length);
//    ^? number[]
```

---

## 10. HTML Embedded `<script>` Tags (Phase 0 / Phase 1 / Phase 5)

```html
<!doctype html>
<html>
  <body>
    <!-- Non-JS script tag MUST be ignored (no syntax errors) -->
    <script type="application/json">
      { "version": 1, "enabled": true }
    </script>

    <!-- Classic script #1 defines a polymorphic helper in document scope -->
    <script>
      function wrap(x) {
        return [x];
      }
    </script>

    <!-- Classic script #2 sees `wrap` from script #1 with exact HTML line/col spans -->
    <script>
      const items = wrap("hello");
      //    ^? string[]
    </script>

    <!-- Module script has its own isolated scope -->
    <script type="module">
      const localOnly = 42;
      //    ^? number
    </script>
  </body>
</html>
```
