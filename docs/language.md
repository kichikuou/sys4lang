# System 4 Language Manual

This manual describes the System 4 programming language (JAF) as accepted by `sys4c` and produced by `sys4dc`. It is intended for developers reading, editing, and compiling decompiled System 4 projects supported by `sys4lang`.

Because AliceSoft has only released an official SDK for AIN v4, the source syntax for language features introduced in AIN v5 and later is specific to `sys4lang` and does not necessarily match the original compiler's syntax.

System 4 uses a C-like syntax. Familiarity with basic C-family syntax is assumed; this manual focuses on the features and semantics specific to System 4.

For CLI usage and `.pje` project workflows, see [README.md](../README.md) and [docs/patch.md](patch.md).

## Contents

1. [AIN Versions](#1-ain-versions)
2. [Source Files and Lexical Basics](#2-source-files-and-lexical-basics)
3. [Types, Values, and References](#3-types-values-and-references)
4. [Expressions and Operators](#4-expressions-and-operators)
5. [Statements and Control Flow](#5-statements-and-control-flow)
6. [Arrays](#6-arrays)
7. [Functions, Delegates, and Lambdas](#7-functions-delegates-and-lambdas)
8. [Classes and Structs](#8-classes-and-structs)
9. [Interfaces (v12+)](#9-interfaces-v12)
10. [Enums (v12+)](#10-enums-v12)
11. [Templates (v12+)](#11-templates-v12)
12. [HLLs and Built-in Libraries](#12-hlls-and-built-in-libraries)

---

## 1. AIN Versions

`sys4lang` supports System 4 games from AIN v0 through v12. Language features vary significantly across engine generations:

| AIN Version | Example Titles | Key Language Changes |
| --- | --- | --- |
| v0–v4 | Rance VI | Core language: `int`, `float`, `bool` (v4+), `string`, `array@T@N`, `struct`/`class`, `ref`, `functype`, scenario functions (`#Name`), `system.*` syscalls |
| v5 | Sengoku Rance | `globalgroup`, `lint` |
| v6 | Rance Quest | |
| v6.10 | Pastel Chime 3 | `delegate` introduced |
| v6.20 | Rance IX | `functype` removed |
| v7 | Tsumamigui 3 | |
| v8 | Heartful Maman | Lambdas (`this` access only), HLL-backed `Int`/`Float`/`String` methods, method/lambda callbacks for `Array.Sort`/`Array.Find` |
| v11 | Beat Valkyrie Ixseal | `array<T>` (1D nestable, `array<ref T>`), array literals, `foreach`/`foreach_r`, properties, `event`, `?.`/`??`, function overloading, lambda variable capture, HLL-backed `Array` and `system`; `lint`, `string(x)`, `jump`/`jumps` removed |
| v12 | Rance X | Templates, `interface`/`implements`, `is`, `as`, `var`, `enum`, `static` methods, member/property initializers, constructor arguments, property/event hooks, `[save_name]` attributes, `DG_Func`, HLL-backed `Delegate` |

Throughout this manual, version tags mark features that do not apply to every AIN version:

* `(v5+)`, `(v6.10+)` — available from that version onward
* `(pre-v11)`, `(pre-v6.20)` — available only in earlier versions

---

## 2. Source Files and Lexical Basics

### Files and Encoding

A System 4 project consists of `.jaf` source files and `.hll` native library declaration files. There is no preprocessor and no `#include` directive: all `.jaf` files in a project share a single global namespace, and functions, globals, and types can be referenced across files regardless of declaration order.

Two exceptions to order-independence apply:

* Out-of-class method definitions (`void Foo::Bar()`) must appear after the declaration of `Foo`.
* Local variables can only be referenced after their declaration.

Source files may be encoded in UTF-8 or Shift_JIS (configured in the `.pje` file or with `--input-encoding`).

### Comments, Identifiers, and Keywords

* Comments follow C syntax (`//` and non-nesting `/* ... */`).
* Identifiers may contain ASCII letters, digits, `_`, and non-ASCII (e.g., Japanese) characters, and cannot start with a digit.
* Keywords added in later AIN versions remain ordinary identifiers in earlier versions (`foreach`, `foreach_r`, `event` were added in v11; `static`, `interface`, `implements`, `is`, `as`, `var` in v12).
* `true` and `false` are **not** keywords; projects typically define them as constants (e.g., `const bool true = 1; const bool false = 0;`).

### Type Argument Delimiters `(v12+)`

Two lexical rules affect `<` and `>` in generic types:

1. **No space before `<` `(v12+)`:** An identifier immediately followed by `<` starts a template type-argument list. Put spaces around the less-than operator: `a < b`, not `a<b`.
2. **Space between closing `> >`:** `>>` is always lexed as right-shift. Write nested closing brackets with a space: `array<array<int> >`.

### Literals and Built-in Macros

Integer (`42`, `0x2A`, `0b101010`, `0o52`), float (`1.5`, `1e-3`), character (`'a'`), and string (`"hello"`) literals follow C conventions, including adjacent string concatenation (`"a" "b"`).

Single-quoted text `'...'` has two meanings depending on position:

* In an **expression**, it is a single-character literal of type `int`.
* At the **statement** level, it is a [message statement](#message-statements-and-scenario-jumps) displaying game dialogue text.

Built-in macros expand to `string` literals: `__FILE__`, `__LINE__`, `__DATE__` (`YYYY/MM/DD`), and `__TIME__` (`HH:MM:SS`).

### Qualified Names

Top-level globals, functions, classes, interfaces, enums, and delegates may contain `::` in their names (e.g., `ns::Count`, `ns::Point`). There is no `namespace` block syntax; `::` is simply part of the name and must always be written in full when referencing it.

When the prefix of a function name matches a declared class, `Class::Method` defines a method of that class.

### Global Variables, `globalgroup`, and `const`

Global variables are declared at file scope:

```c
int g_score = 100;
string g_name = "Alice";
```

* In **pre-v12**, global initializers must be constant expressions (or `NULL` / another global for `ref T`).
* In **v12+**, global initializers may be arbitrary expressions, evaluated in declaration order before `main()`.

`globalgroup` `(v5+)` groups global variables for save-file serialization (`system.GroupSave` / `system.GroupLoad`):

```c
globalgroup SaveData {
    int g_chapter;
    string g_location;
}
```

`const` declares compile-time constants of type `int`, `bool`, `float`, or `string` at global, class, or local scope. Constants take no runtime storage. In a multi-variable `const int` declaration, omitted initializers auto-increment from the previous value (starting at `0` if the first is omitted):

```c
const int RED = 1, GREEN, BLUE;  // 1, 2, 3
```

### Entry Points and Special Functions

* `int main()` is the program entry point (must take no parameters and return `int`).
* `void message(int nMsgNum, int nNumofMsg, string szText)` is called automatically by message statements `'...'`.

---

## 3. Types, Values, and References

### Type Overview

Every variable without an initializer is automatically initialized to its type's default value (including local variables inside loops, which re-initialize on each iteration):

| Type | Description | Default Value |
| --- | --- | --- |
| `int` | 32-bit signed integer | `0` |
| `lint` `(v5–v8)` | Non-negative 32-bit saturating integer clamped to `0`..`2147483647` | `0` |
| `bool` `(v4+)` | Boolean (`0` or `1`) | `0` |
| `float` | 32-bit floating-point number | `0.0` |
| `string` | Character string | `""` |
| `array@T` / `array<T>` | Dynamically resizable array | Empty array |
| `class` / `struct` | User-defined composite type | New instance |
| `enum` `(v12+)` | Named integer enumeration | `0` |
| `functype` `(pre-v6.20)` | Function pointer (accepts `NULL`) | `0` (`NULL`) |
| `delegate` `(v6.10+)` | Multicast callback list (`NULL` represents empty) | Empty delegate |
| `ref T` | Reference to a variable or instance of type `T` | `NULL` |
| `ref I` `(v12+)` | Interface reference | `NULL` |
| `void` | Function return type only | — |

### Value Types vs. References (`=` and `<-`)

All non-`ref` types have **value semantics**: declaring a variable creates an independent value (which cannot be `NULL`, except `functype` and empty `delegate`), and assigning or passing it by value copies it.

`ref T` is a **reference** to another variable or instance (or `NULL`). System 4 uses two separate constructs for assignment:

* **`=` (expression)** copies a **value**. For classes, arrays, and strings, it performs a deep copy so the two variables remain independent. When the left side is a `ref T` variable, `=` writes into the **referred-to** target without changing what the reference points to.
* **`<-` (statement)** rebinds a **`ref T` variable** to point to a different target (or `NULL`).

```c
struct Point { int x; int y; };

void Example()
{
    Point a;
    Point b;
    ref Point r = a;    // Initialization of a ref binds it to a
    b.x = 1;

    a = b;              // Deep copy: a.x becomes 1; a and b remain independent
    b.x = 2;            // a.x is still 1

    r = b;              // Copies b into a (the target of r); r still points to a
    r <- b;             // Rebinds r to point to b; a is unchanged
    r <- NULL;          // Clears r so it points to nothing
}
```

Key rules:

* When copying a struct with `=`, value members are deep-copied recursively, while `ref` members still point to the same target.
* Writing `r = NULL` is a compile error because `=` copies a value. Always use `r <- NULL`.
* For interface references (`ref I`), `=` is disallowed because interfaces have no value type; always use `<-`.
* Dereferencing a `NULL` reference (reading a member, calling a method, or using it as a value) is undefined behavior at runtime.

### `ref T` Details

* Nested references (`ref ref T`) are not allowed.
* Passing an argument to a `ref T` parameter lets the callee modify the caller's variable. In `v11+`, non-lvalue expressions (such as `n + 1`) may also be passed via a compiler-generated temporary.
* Returning `ref T` returns a reference to the target. In `v11+`, calls returning `ref T` can be used as lvalues (`Find(a).x = 5;`).
* Memory is managed automatically via reference counting: instances created with `new C` stay alive as long as at least one `ref` refers to them.

### Equality (`==`) vs. Reference Identity (`===`)

* `==` and `!=` compare **values** (numbers and `string`). Classes, arrays, delegates, and interface references cannot be compared with `==`.
* `===` and `!==` compare **reference identity**: whether two references point to the same variable/object, or whether a reference is `NULL`:

```c
bool Same(ref Point a, ref Point b)
{
    return a === b;
}

bool IsEmpty(ref Point p)
{
    return p === NULL;
}
```

### Numeric Conversions and Casts

Numeric types (`int`, `lint`, `bool`, `float`, and `enum`) convert implicitly in assignments, arguments, return values, and expressions, except that there is **no conversion between `bool` and `float`** and `float` does not convert to `enum`.

Explicit casts use function-call syntax `T(expr)`:

```c
int i = int(3.9);           // 3 (truncates toward zero)
float f = float(i) / 2;     // 1.5
bool b = bool(i);           // 1 (0 if zero, 1 otherwise)
```

* In **pre-v11**, `string(n)` and `string(x)` convert numbers to `string`.
* In **v11+**, `string(x)` is a compile error; use `n.String()` or `x.String(decimals)` instead.
* In **v12+**, `T(expr)` also casts [enums](#10-enums-v12). Interface and class casts use the [`as` operator](#downcasting-and-var).

---

## 4. Expressions and Operators

### Operator Precedence

Listed from highest to lowest precedence. Binary operands and call arguments evaluate left-to-right.

| Precedence | Operators | Associativity |
| --- | --- | --- |
| Postfix | `a.b`  `a?.b`  `a[i]`  `f(x)`  `x++`  `x--`  `new T`  `T(x)` | Left |
| Prefix | `++x`  `--x`  `+x`  `-x`  `~x`  `!x` | Right |
| Multiplicative | `*`  `/`  `%` | Left |
| Additive | `+`  `-` | Left |
| Shift | `<<`  `>>` | Left |
| Relational | `<`  `>`  `<=`  `>=`  `as` | Left |
| Equality / Identity | `==`  `!=`  `===`  `!==` | Left |
| Bitwise AND | `&` | Left |
| Bitwise XOR | `^` | Left |
| Bitwise OR | `\|` | Left |
| Logical AND | `&&` | Left |
| Logical OR | `\|\|` | Left |
| Conditional / Coalescing | `? :`  `??` | Right |
| Assignment | `=`  `+=`  `-=`  `*=`  `/=`  `%=`  `\|=`  `^=`  `&=`  `<<=`  `>>=` | Right |
| Comma | `,` | Left |

### Notes on Operators

* **`string` operators:**
  * `s + t` and `s += t` concatenate two `string` values (numbers do not auto-convert).
  * `s % v` formats `s` by substituting a printf-style placeholder with `v` (a number or `string`): `"hp=%d" % hp`, `"x=%.2f" % x`.
  * `s[i]` accesses the character code (`int`, indexed by character rather than byte) at index `i` and can be assigned (`s[0] = 'A'`).
  * `==`, `!=`, `<`, `>`, `<=`, `>=` compare strings lexicographically.
* **`new`:** `new C` allocates a new object of class `C` and returns `ref C`. In v12+, `new C(args)` invokes a matching constructor.
* **`&name`:** Takes the address of a function (for `functype`, `delegate`, or `hll_func`), or a class member (`&Class::field`) for `Array.SortBy` in pre-v11.
* **Bare function call statement:** A function name alone as a statement (`Reset;`) is shorthand for calling it with no arguments (`Reset();`).

### Null-Conditional (`?.`) and Null-Coalescing (`??`) `(v11+)`

`?.` evaluates member access only if the left-hand reference is non-`NULL`; otherwise the chain short-circuits:

```c
int v = node?.next?.value ?? 0;       // 0 if node or node.next is NULL
string s = node?.GetName() ?? "";     // GetName() is skipped if node is NULL
ref Node nxt = node?.next;            // NULL if node is NULL
node?.Reset();                        // Reset() is skipped if node is NULL
```

* Accessing a class, array, or `ref` member through `?.` produces a `ref` (`NULL` when short-circuited).
* Accessing a numeric, `string`, or delegate member through `?.` produces an optional value (`option<T>`, also returned by `Enum::Parse` in v12+) that cannot be assigned directly to `T`. Unwrap it with `??` (`a?.x ?? b?.x ?? 0`) or test it with `=== NULL` / `!== NULL`.

Assignments through `?.` also execute only when the receiver is non-`NULL`:

```c
node?.value = 10;
node?.count += 1;
node?.next <- other;
node?.Changed += &OnChanged;
```

---

## 5. Statements and Control Flow

### Standard Control Flow

`if`/`else`, `while`, `do ... while`, `for`, `switch`/`case`/`default`, `break`, `continue`, `goto`, labels (`Label:`), and `return` work much like C, with a few System 4 specifics:

* **Conditions** in `if`, `while`, `do`, and `for` must have an integer type (`int`, `bool`, `lint`, `enum`). `float`, `string`, and `ref T` cannot be used directly as conditions.
* **`switch`** supports integer types (including `enum`) **and `string`**:

```c
switch (command) {
case "open":
    Open();
    break;
case "close":
    Close();
    break;
default:
    break;
}
```

* **Scoping quirks:** Only `{ }` introduces a block scope. Variables declared in a `for (int i = 0; ...)` header or inside a `switch` body belong to the **enclosing** block and remain visible after the statement. Redeclaring a variable with the same name in the same block shadows the earlier declaration.
* **Implicit return values:** Reaching the end of a non-`void` function without executing `return` returns the type's default value for numeric types (`0`), `string` (`""`), and references (`NULL`). Reaching the end of a function returning a class or array by value is undefined behavior.

### `foreach` and `foreach_r` `(v11+)`

`foreach` iterates over an array from first element to last; `foreach_r` iterates in reverse:

```c
foreach (item : items) {
    item.price = 0;       // modifies the array element in place
}

foreach (item, i : items) {
    // i is the int index (0, 1, ...)
}

foreach_r (item : items) {
    // iterates from last index down to 0
}
```

* The element variable (`item`) and optional index variable (`i`) are declared implicitly for the loop body.
* `item` refers directly to the current array element (so assigning to `item` or its fields modifies the element in place).

### Reference Assignment (`<-`) and Swap (`<=>`)

* `lhs <- rhs;` rebinds a `ref` variable. It is a statement, not an expression.
* `a <=> b;` swaps the values of two lvalues of the same value type (not references or delegates).

### `assert`

`assert(expr);` evaluates `expr`; if it is `0`, the runtime reports the expression text, file name, and line number and aborts.

### Message Statements and Scenario Jumps

A single-quoted string at statement level displays dialogue text by invoking `message(nMsgNum, nNumofMsg, szText)`:

```c
void Scene()
{
    'Hello, world!'
}
```

In **pre-v11** games, scenario control flow also supports scenario functions (see [Scenario Functions](#scenario-functions-pre-v11)) with `jump` and `jumps`:

```c
jump Chapter2;         // transfer control to scenario function #Chapter2()
jumps nextSceneName;   // transfer control dynamically by string name
```

`jump` and `jumps` are not supported in AIN v11 and later.

---

## 6. Arrays

Arrays are dynamically resizable value types. Assigning or passing an array by value copies the entire array; use `ref array<T>` (or `ref array@T`) to pass an array by reference.

### Array Type Syntax

System 4 has two array syntaxes:

| Syntax | Standard For | Description |
| --- | --- | --- |
| `array@T` / `array@T@N` | pre-v11 | `array@T` is 1D; `array@T@2` is a 2D array (`N` dimensions). |
| `array<T>` | v11+ | Nest as `array<array<T> >` for multidimensional arrays. |

`sys4c` accepts both syntaxes in all AIN versions, though the underlying array representation changed in AIN v11:

* In **pre-v11**, arrays are fixed-rank rectangular arrays (both `array@int@2` and `array<array<int> >` compile to a rank-2 rectangular array, allocated with `Alloc(rows, cols)` and queried with `Numof(dim)`). Arrays of references (`array<ref T>`) are not supported.
* In **v11+**, every `array<T>` is a 1D array, so `array<array<T> >` is an array of arrays (rows can have different lengths). Arrays of references (`array<ref T>`, including `array<ref I>` for interfaces in v12+) are supported.

### Declaring and Initializing Arrays

```c
array<int> empty;                   // 0 elements
array<int> fixed[10];               // 10 elements initialized to 0
array<array<int> > grid[3][4];      // 3x4 grid
array@int@2 rectGrid[3][4];         // 2D array (pre-v11 syntax)
```

Dimension sizes in `a[n]` can be any integer expression, and cannot be combined with an `=` initializer.

**Array literals `(v11+)`:**

```c
array<int> nums = [1, 2, 3];
array<float> vals = [1, 2.5];             // 1 converts to float
array<string> none = [];                  // empty array
array<array<int> > rows = [[1, 2], [3]];
array<ref Node> nodes = [head, NULL];
```

### Indexing and Common Methods

`a[i]` returns a reference to element `i` (lvalue). Out-of-bounds array indexing halts execution with a runtime error. For `array<ref T>`, use `a[i] <- target;` to rebind an element.

Common array methods (in pre-v11, these are VM built-ins; in v11+, they come from the project's `Array.hll` and available methods depend on that file):

| Method | Description |
| --- | --- |
| `a.Alloc(n, ...)` | Resize array to `n` elements (multiple args for multidimensional arrays in pre-v11), resetting contents |
| `a.Realloc(n)` | Resize 1D array to `n` elements, preserving existing elements |
| `a.Free()` | Remove all elements (length becomes `0`) |
| `a.Numof([dim])` | Number of elements (in pre-v11, `dim` is 1-based dimension index; optional for 1D) |
| `a.Empty()` | Returns non-zero if length is `0` |
| `a.PushBack(val)` / `a.PopBack()` | Append or remove the last element |
| `a.Insert(idx, val)` / `a.Erase(idx)` | Insert or remove element at `idx` |
| `a.Copy(dstIdx, src, srcIdx, len)` | Copy elements from another array |
| `a.Fill(idx, len, val)` | Fill a range with `val` |
| `a.Reverse()` | Reverse elements in place |
| `a.Sort([cmp])` | Sort elements; optional comparator (`&cmp` in pre-v8 returning `int`, method/lambda returning `bool` in v8+ / `hll_func` in v11+) |
| `a.SortBy(&S::field)` | `(pre-v11)` Sort an `array@S` by an `int`, `lint`, or `string` member of struct `S` |
| `a.Find(begin, end, key, [cmp])` | `(pre-v11)` Find index of `key` in `[begin, end)` (in v11+, signature depends on `Array.hll`) |

---

## 7. Functions, Delegates, and Lambdas

### Function Definitions and Parameters

```c
int Add(int a, int b = 10, int c = 100)
{
    return a + b + c;
}
```

* Omitting the return type defaults to `void`. Parameterless functions can be written `()` or `(void)`.
* There are no top-level forward declarations (prototypes); functions can be called before their definition.
* **Default arguments** must be constant expressions or `NULL`, and need not be trailing. Callers can omit trailing arguments or leave middle positions blank:

```c
Add(1);          // Add(1, 10, 100)
Add(1, , 200);   // Add(1, 10, 200)
```

For class methods, default values must be written in the class declaration, not in the out-of-class definition.

### Function Overloading `(v11+)`

In AIN v11+, functions, methods, constructors, and HLL functions may share the same name if their parameter types differ:

```c
void Log(int n) {}
void Log(string s) {}
```

Overloads cannot differ **only** in return type or in whether a parameter is `ref` (`void F(int)` and `void F(ref int)` conflict).

### Scenario Functions `(pre-v11)`

Prefixing a top-level function with `#` defines a scenario function (no return type, no parameters):

```c
#Chapter1()
{
    'Welcome to Chapter 1.'
    jump Chapter2;
}
```

Scenario functions are entered via `jump` / `jumps` and cannot contain `return`. They are only usable with `jump`/`jumps` in AIN versions prior to v11.

### Function Pointers: `functype` `(pre-v6.20)`

Before AIN v6.20, function callbacks use `functype`:

```c
functype int Callback(int x);

int Double(int x) { return x * 2; }

void Run()
{
    Callback cb = &Double;   // or cb = "Double" for dynamic lookup, or NULL
    int r = cb(5);
}
```

Two `functype` types with identical signatures are interchangeable. `functype` was removed in AIN v6.20 in favor of `delegate`.

### Delegates `(v6.10+)`

A `delegate` holds a **list** of callbacks (free functions, bound object methods, or lambdas) with a matching signature:

```c
delegate int Calc(int n);

int Twice(int n) { return n * 2; }

class Scaler {
public:
    int factor;
    int Apply(int n) { return n * factor; }
};

void Run(ref Scaler s)
{
    Calc c = &Twice;                    // free function requires &
    c += s.Apply;                       // bound method (selects matching overload)
    c += (int n) => int { return n + 1; };  // lambda (v8+)
    c -= s.Apply;                       // remove callback
    int result = c(10);                 // calls each registered callback in order
    c = NULL;                           // clear delegate
}
```

* Signatures must match **exactly** (no implicit conversions). Distinct `delegate` declarations are distinct types even if their signatures match.
* Dynamic lookup by function name string (`c = "Twice"`) is also supported.
* Calling `c(args)` invokes every registered callback in order and returns the result of the **last** one (or the return type's default value if the delegate is empty).
* Standard delegate methods: `Numof()`, `Exist(cb)`, `Erase(cb)`, `Clear()`.

#### `DG_Func` `(v12+)`

AIN v12 provides a built-in delegate template `DG_Func<A1, ..., An, R>` where the **last** type argument is the return type:

```c
DG_Func<int> getOne = () => int { return 1; };
DG_Func<int, string, void> log = (int n, string s) => void {};
```

### Lambdas `(v8+)`

```c
(param1, param2, ...) => ReturnType { statements... }
```

* The return type is **required** (cannot be omitted).
* Lambdas can be assigned to a `delegate`, passed to `Array.Sort`/`Array.Find` `(v8+)`, or passed to an `hll_func` parameter `(v11+)`.
* Inside non-static methods, lambdas can access `this` and class members `(v8+)`.
* In **v11+**, lambdas also capture enclosing function parameters and local variables **by reference**. Modifying a captured variable inside a lambda modifies the original variable, and captured variables stay alive as long as the delegate holding the lambda exists.

```c
// Local variable capture requires v11+; DG_Func requires v12+ (declare a delegate type in v11)
int Sum(ref array<int> nums)
{
    int total = 0;
    DG_Func<int, void> add = (int x) => void { total += x; };
    foreach (n : nums) add(n);
    return total;
}
```

---

## 8. Classes and Structs

### Declarations and Access Control

`class` and `struct` define the same kind of type. The only difference is the default member visibility: `class` starts `private:`, whereas `struct` starts `public:`.

```c
class Counter {
public:
    int Get() { return m_count; }
    void Add(int n);
private:
    int m_count;
};

void Counter::Add(int n)
{
    m_count += n;
}
```

* System 4 has **no class inheritance**. Polymorphism is achieved through [interfaces](#9-interfaces-v12) `(v12+)`.
* `private` members can only be accessed from within the same class.
* Inside non-static methods, members can be accessed directly by name or via `this.name`. `this` has type `ref C` and cannot be rebound.
* Out-of-class method definitions (`void Counter::Add(int n)`) must appear after the class declaration.

### Member Variables, Initializers, and Attributes

Member variables are initialized to their type's default value when an object is created. Fixed-size array members (`array<int> buf[8];`) and `const` members are allowed in all versions.

In **v12+**, member variables can have arbitrary initializers, which execute in declaration order before the constructor body (and may reference earlier members or methods):

```c
class Config {
public:
    int width = 640;
    int height = width * 3 / 4;
    string label = "default";
};
```

**`[save_name("...")]` attribute `(v12+)`:** Sets the serialization name used when saving/loading globals, member variables, auto-properties, or events. Passing `[save_name("")]` on a global variable excludes it from save data:

```c
[save_name("")] ref int g_tempRef;

class SaveEntry {
public:
    [save_name("hp")] int m_hp;
};
```

### Constructors and Destructors

```c
class Buffer {
public:
    Buffer();
    Buffer(int size);       // parameterized constructors (v12+)
    ~Buffer();
    array<int> data;
};

Buffer::Buffer() { data.Alloc(16); }
Buffer::Buffer(int size) { data.Alloc(size); }
Buffer::~Buffer() {}
```

* Constructors share the class name and have no return type; destructors are named `~ClassName()` and take no parameters.
* A constructor runs automatically when an instance is created (at variable declaration or `new`); the destructor runs automatically when the instance is no longer referenced (for example, when a local variable leaves its `{ }` block).
* In **v12+**, constructors may take parameters and be overloaded, invoked via `new ClassName(args)`. If a class only defines parameterized constructors, it cannot be default-constructed (`ClassName x;` and `new ClassName` are compile errors).

### Static Methods `(v12+)`

```c
class MathUtil {
public:
    static int Twice(int x) { return x * 2; }
    static ref MathUtil Create();
};

ref MathUtil MathUtil::Create()
{
    return new MathUtil;
}
```

* Static methods have no `this` and cannot access instance members directly.
* Always call static methods with `ClassName::Method(...)`, even from inside the same class (`obj.Method()` is an error).
* There are no static member variables; use qualified globals (`ClassName::g_count`) instead.

### Properties `(v11+)`

Properties look like member variables at the call site but invoke `get` and `set` accessors (`set` receives an implicit parameter named `value`):

```c
class Rect {
public:
    int Width { get; set; }                      // auto-implemented
    int Height { get; set; } = 10;               // with initializer (v12+)
    int Area { get { return Width * Height; } }  // computed (read-only)
    int Scale {
        get { return m_scale; }
        set { m_scale = value > 0 ? value : 1; }
    }
private:
    int m_scale;
};
```

* **Auto-implemented properties** (`{ get; set; }`, `{ get; }`, `{ set; }`) generate a hidden backing field automatically.
* **Object properties** (classes, arrays, delegates) return a reference to the underlying object from `get`, so `rect.Tags.PushBack(1)` mutates the property's array directly.
* **`ref` properties** (`ref Node Next { get; set; }`) are rebound using `obj.Next <- other;` (not `=`).

### Events `(v11+)`

An `event` wraps a delegate member so external callers can subscribe (`+=`) and unsubscribe (`-=`) without overwriting or reading the delegate directly:

```c
delegate void Handler(int code);

class Button {
public:
    event Handler Clicked;                        // direct (no accessors)
    event Handler Changed { add; remove; }        // auto-implemented accessors
    event Handler Pressed {                       // custom accessors
        add { m_pressed += value; }
        remove { m_pressed -= value; }
    }
    void Fire() { Clicked(1); Changed(2); m_pressed(3); }
private:
    Handler m_pressed;
};
```

* Outside the declaring class, an event only allows `+=` and `-=`; invoking (`obj.E(args)`), querying (`obj.E.Numof()`), assigning with `=`, and reading the delegate value are disallowed.
* Inside the declaring class, events without accessors and auto-implemented events expose their backing field for invocation (`Changed(2)`) and queries (`Changed.Numof()`); custom-accessor events have no backing field and delegate storage to another member.

### Property and Event Hooks `(v12+)`

Auto-implemented properties and events support hooks that run immediately before or after the backing field is updated:

| Hook | Applies To | Runs When | Implicit Local Variable |
| --- | --- | --- | --- |
| `preset { ... }` | Property | Just before `set` writes the backing field | `newValue` (modifiable; alters what gets stored) |
| `postset { ... }` | Property | Just after `set` writes the backing field | `oldValue` (copy of previous value) |
| `post { ... }` | Event | Just after `add` or `remove` updates the backing field | None |

Inside a hook for property/event `P`, referencing `P` or `this.P` accesses the backing field directly without re-triggering accessors or hooks:

```c
class Model {
public:
    int Count {
        get; set;
        preset { if (newValue < 0) newValue = 0; }
        postset { if (oldValue != Count) m_dirty = 1; }
    }
    event Handler Changed {
        add; remove;
        post { m_dirty = 1; }
    }
private:
    int m_dirty;
};
```

---

## 9. Interfaces `(v12+)`

### Declaring and Implementing Interfaces

An `interface` declares methods, properties (without accessor bodies), and events that implementing classes must provide:

```c
interface IShape {
    int Area();
    string Name { get; }
};

class Rect implements IShape {
public:
    int w;
    int h;
    int Area() { return w * h; }
    string Name { get { return "rect"; } }
};
```

* A class may implement multiple interfaces: `class C implements I1, I2 { ... };`.
* Interfaces cannot have member variables, method bodies, or inherit from other interfaces.

### Interface References (`ref I`)

Interfaces have no value type—they are always used as **interface references** written `ref I`:

```c
Rect r;
ref IShape s = r;               // implicit upcast (no copy)
ref IShape t;                   // NULL
t <- s;                         // rebind with <- (t = s is an error)
int a = s.Area();               // dynamically dispatched to Rect::Area
array<ref IShape> shapes;
shapes.PushBack(r);
```

* Compare interface references with `===` / `!==` (never `==`).
* Assigning with `=` is always a compile error; use `<-`.

### Downcasting and `var`

Cast an interface reference to a class `C` or another interface `J` using `e as C` or `e as J` (and upcast an implementing class `c` to an interface `I` with `c as I`). If the runtime type matches, it returns a `ref C` (or `ref J`) pointing to the same object; otherwise it returns `NULL`.

`var` declares a local reference variable initialized from an `as` cast of an interface reference (and **only** from such a cast):

```c
void Process(ref IShape s)
{
    var r = s as Rect;          // points to s's object if Rect, else NULL
    if (r !== NULL) {
        r.w = 10;
    }
    var named = s as INamed;    // equivalent to: ref INamed named = s as INamed;
}
```

### `is` Pattern Matching

Use `is` inside an `if` condition to cast and bind in one step:

```c
int WidthOf(ref IShape s)
{
    if (s is Rect r) {
        return r.w;             // r is in scope only in the then-branch
    }
    return 0;
}

int WidthOrZero(ref IShape s)
{
    if (!(s is Rect r))         // cannot have an else clause
        return 0;
    return r.w;                 // r remains in scope until end of enclosing block
}
```

`e is T x` and `!(e is T x)` can only appear as the entire condition of an `if` statement (combining with `&&` or `||` is a syntax error).

---

## 10. Enums `(v12+)`

Named `enum` types declare a set of integer constants scoped under the enum's name:

```c
enum Color { Red, Green = 5, Blue };   // 0, 5, 6
enum ns::Sign { Minus = -1, Zero, Plus };
```

* Enum values must always be qualified (`Color::Red`).
* Enums are integer types: they convert implicitly to and from `int`, work in `switch`/`case`, and can be explicitly cast with `n as Color`.

### Generated Enum Functions

The compiler automatically generates the following functions for every enum `E`:

| Call | Return Type | Behavior |
| --- | --- | --- |
| `e.String()` | `string` | Name of enumerator `e`, or `""` if none matches |
| `E::Parse(s)` | `option<E>` | Enumerator matching name `s`, or absent |
| `E::Parse(n)` | `option<E>` | Value `n` if defined in `E`, or absent |
| `E::GetList()` | `array<E>` | All enumerators in declaration order |
| `E::IsExist(n)` | `bool` | Whether `n` is a defined value of `E` |
| `E::Numof()` | `int` | Number of enumerators |

```c
Color c = Color::Parse(input) ?? Color::Red;
string name = c.String();
```

---

## 11. Templates `(v12+)`

Classes, structs, functions, methods, and delegates can be parameterized by types. Type arguments must **always be specified explicitly** (there is no template argument deduction).

### Class Templates

```c
class Pair<T1, T2> {
public:
    Pair(T1 a, T2 b);
    T1 First() { return m_first; }
    T2 Second();
    T1 m_first;
    T2 m_second;
};

Pair<T1, T2>::Pair(T1 a, T2 b) { m_first = a; m_second = b; }
B Pair<A, B>::Second() { return m_second; }

void Example()
{
    Pair<string, int> p = new Pair<string, int>("age", 20);
    int age = p.Second();
}
```

### Function, Method, and Delegate Templates

```c
T PickFirst<T>(T a, T b) { return a; }

class Registry {
public:
    void Store<T>(T value);
    static T Zero<T>() { T x; return x; }
};

void Registry::Store<T>(T value) {}

delegate void Handler<T>(ref T target);

void Example()
{
    int n = PickFirst<int>(1, 2);
    Registry reg;
    reg.Store<string>("ok");
    int z = Registry::Zero<int>();
    Handler<int> h;
}
```

### Template Notes

* Remember the lexical rules: no space before `<` (`Id<int>(1)`), and a space between closing `> >` (`Pair<int, array<int> >`).
* Limitations: no specialization, no method templates inside class templates, and static methods on class templates cannot be called.

---

## 12. HLLs and Built-in Libraries

### Native Library Declarations (`.hll`)

HLLs are native functions implemented by the game engine. Each library has a `.hll` file containing function prototypes (without bodies):

```c
// Math.hll
int Min(int a, int b);
int Max(int a, int b);
float Max(float a, float b);
```

Functions are called as `LibraryName.FuncName(args)` (e.g., `Math.Max(1, 2)`). In v11+, HLL functions may be overloaded.

> **Important:** Do not reorder or remove declarations in existing `.hll` files from a decompiled game—the engine looks up library functions by declaration index.

### `system.*` Functions

Engine utility functions are accessed under `system`:

* In **pre-v11**, `system.*` calls compile to VM syscalls. Commonly used functions include `system.Exit(code)`, `system.Output(text)`, `system.MsgBox(text)`, `system.Error(text)`, `system.Sleep(ms)`, `system.Peek()`, `system.GetTime()`, `system.GlobalSave(key, file)`, `system.GlobalLoad(key, file)`, `system.ResumeSave(key, file, res)`, `system.ResumeLoad(key, file)`, `system.GroupSave(...)`, `system.GroupLoad(...)`, `system.ExistFile(file)`, and `system.ExistSaveFile(file)`.
* In **v11+**, `system` is provided as an ordinary HLL (`system.hll`).

### Built-in Methods on Primitive and Built-in Types

Methods on `int`, `float`, `string`, `array`, and `delegate` work across versions, but their backing implementation gradually moved from VM instructions to HLLs:

* In **pre-v8**, built-in methods compile directly to VM instructions. Common methods include:
  * **`int` / `float`:** `n.String()`, `x.String([decimals])`
  * **`string`:** `s.Int()`, `s.Length()`, `s.LengthByte()`, `s.Empty()`, `s.Find(key)`, `s.GetPart(idx, len)`, `s.PushBack(ch)`, `s.PopBack()`, `s.Erase(idx)`
  * **`array`:** see [Section 6](#indexing-and-common-methods)
  * **`delegate`:** `d.Numof()`, `d.Exist(cb)`, `d.Erase(cb)`, `d.Clear()`
* Starting in **v8**, built-in methods map to HLL functions (passing the receiver as the first `ref` parameter `self`) whenever the corresponding `.hll` file is present in the project, falling back to VM instructions otherwise:
  * **v8+:** `Int.hll`, `Float.hll`, `String.hll`
  * **v11+:** `Array.hll` (and `system.hll`)
  * **v12+:** `Delegate.hll`

When backed by an HLL, the available methods depend on what that `.hll` file declares.

### Special HLL Parameter Types

`.hll` files may use placeholder types that are not valid in normal `.jaf` code:

| HLL Type | Meaning |
| --- | --- |
| `hll_param` | Replaced by the receiver array's element type `T` in `Array.hll` |
| `hll_func` | Accepts a callback (`obj.M`, lambda, `&func`, or function-name string); signatures are not type-checked |
| `array` | Matches any array type |
| `struct` | Matches any class/struct type |
| `unknown_functype` / `unknown_delegate` | Matches any `functype` / `delegate` type |
