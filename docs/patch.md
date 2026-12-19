# Patching an AIN

`sys4c patch` compiles one or more JAF files and applies their declarations to
an existing AIN. Use it to:

- [replace or add functions and methods](#functions-and-methods);
- [add members or interfaces to existing classes](#classes);
- [add types](#types);
- [add globals and global groups](#globals);
- change array sizes of [global](#globals) and [member](#classes) variables;
  and
- change [initial values of global variables](#globals).

## When to use it

### Keep saved games compatible

In System4, there are two ways to save a game:

- `system.GlobalSave` saves only the values of global variables. It is used in
  titles such as Sengoku Rance and Rance Quest.
- `system.ResumeSave` saves a snapshot of the virtual machine. This snapshot
  includes the addresses of the code currently being executed as well as the
  call stack. This feature is used, for example, in Rance 6 and Rance 9.

When a project created with `sys4dc` is recompiled using `sys4c build`, the new
AIN behaves the same as the original, but its bytecode is not identical. The
code addresses in a ResumeSave made with the original AIN do not point to the
same code in the new AIN, so the rebuilt game cannot load that save.

`sys4c patch` does not rebuild the AIN. It keeps the code that is already in
the AIN, and adds the new code after it. The patched game can load ResumeSaves
made with the original AIN, with the conditions in
[Saved games and when changes take effect](#saved-games-and-when-changes-take-effect).
If you are modifying a game that uses ResumeSave and need to maintain
compatibility with existing save data, use `sys4c patch`.

### Distribute a small change

A small change, such as a quality-of-life fix, can be distributed as a
standalone JAF file. The patch file contains only the items that the change
needs, not the full decompiled project. Users can apply it to their own AIN, so
it is easy to combine with other mods.

## Quick start

You need an AIN and a PJE project. If needed, create the project with
`sys4dc -o src game.ain`.

### Edit a file in the project

Open a JAF file in the decompiled project, edit a function—for example, change
`return value;` in `src/score.jaf` to:

```c
int calculate_score(int value)
{
    return value * 2;  // Patched: double the score
}
```

Then pass that file to `sys4c patch`:

```sh
sys4c patch src/game.pje src/score.jaf -o game-patched.ain
```

Only the files you pass are compiled; the rest of the project is read only for
declarations.

### Or write a standalone patch file

You can also put only your changes in a separate JAF file outside the PJE. For
example, create `fixes.jaf`:

```c
int calculate_score(int value)
{
    return adjust_score(value);
}

int adjust_score(int value)
{
    return value * 2;
}
```

Run:

```sh
sys4c patch src/game.pje fixes.jaf -o game-patched.ain
```

Without `-o`, `sys4c patch` overwrites the AIN specified by the project. In that
case, keep a backup of the original AIN.

## How patch files work

`sys4c patch` takes a PJE project followed by one or more JAF files:

```sh
sys4c patch src/game.pje file1.jaf [file2.jaf ...] -o game-patched.ain
```

Every function definition, type, and global variable in the passed files is
applied to the base AIN.

Each passed file can be either:

- **A file in the project**: useful when editing the decompiled project
  directly. Everything defined in that file is compiled and applied.
- **A separate file outside the project**: does not need to be added to the
  PJE. Any declaration in it replaces the declaration of the same name in
  unselected project files. Useful for keeping a mod's changes in one place
  without editing the decompiled project.

Two patch files cannot contain the same item. For example, defining the same
function or class in two patch files is an error.

## What you can change

### Functions and methods

If the base AIN does not already contain a given function or method, it is
added. Otherwise, it is replaced. The return type, as well as the number and
types of parameters, of the replacement function must match those of the
original AIN.

In AIN version 11 and later, a function matches one in the base AIN if it has
the same name and parameter types. If its parameter types differ from all
functions of the same name in the base AIN, it is added as a new overload. The
return type must match.

To replace an existing method, you only need its definition (for example,
`int Foo::baz(int n) { ... }`); the class definition does not need to be in
the patch file. When adding a new method, it must be declared in its class
(see [Classes](#classes)).

### Classes

Including a class definition in a patch file appends its new members and new
interfaces, and applies the array sizes of its members.

Existing members must keep their name, type, and order; new members must come
after them. Existing interfaces must keep their order; new interfaces must come
after them. Do not remove an existing constructor (to make it do nothing,
replace it with one that has an empty body).

An auto-implemented property or an event without accessors has a hidden backing
member. Adding such a property or event to an existing class adds a member, so
the same rules apply.

For example, suppose the project contains:

```c
class Foo {
public:
    int x;
    array@int arr[16];

    int baz(int n);
};
```

To add a member `y`, add a method `bar`, and resize `arr`:

```c
class Foo {
public:
    int x;
    array@int arr[32];
    int y;

    int baz(int n);
    void bar();
};

void Foo::bar()
{
    x += y;
}
```

How to apply this depends on your workflow:

- **When editing the decompiled project**: `sys4dc` puts all class definitions
  in `classes.jaf`. Do not pass `classes.jaf` as a patch file, as that applies
  every class in the project. Instead, move `class Foo { ... };` from
  `classes.jaf` into the implementation file where its methods are defined
  (above its method definitions), edit it there, and patch that file.
  If a class's methods are split across multiple files, move the class to the
  first file that defines one of its methods (or earlier in the PJE).
- **When using a separate patch file**: copy the whole `class Foo { ... };`
  declaration from `classes.jaf` into your patch file and edit it there. The
  class in the patch file replaces the class in the project as a whole.

When adding a constructor to a class, include both the class definition and the
constructor definition in the patch.

### Templates

A class template, method template, or function template in a patch file
replaces that template and recompiles all of its existing instantiations in the
base AIN. If patched code uses a new set of type arguments, the patch adds it
automatically.

### Types

New classes, structs, interfaces, enums, function types, and delegate types can
be added in a patch file. Existing interfaces, function types, and delegate
types cannot be changed.

When you add values to an existing enum, put the updated enum in a patch file
so its generated functions (such as `String` and `Parse`) are recompiled with
the new values. Add new values at the end: existing code in the base AIN keeps
the old number of each value.

### Globals

If any patch file declares global variables or global groups, `sys4c patch`
adds new global groups, appends new globals, and updates the initial values and
array sizes of all globals.

Existing globals must keep their name, type, order, and group. New globals must
come after every existing global.

- **When editing the decompiled project**: edit `globals.jaf` directly and pass
  `globals.jaf` to `sys4c patch`. Do not move existing globals out of
  `globals.jaf`, because global variables are matched by declaration order. New
  globals can be appended to `globals.jaf` or declared in another patch file.
- **When using a separate patch file**: a global with the same name as one in
  the project replaces it (and must be in the same global group); new globals
  are appended after the project globals. For example, if the project contains
  `int score = 0;`, a patch file containing:

  ```c
  int score = 10;
  ```

  changes the initial value of `score`.

## Saved games and when changes take effect

A patch does not change the code that is already in the base AIN. A change
takes effect only in the code that the patch adds.

A save may resume in the middle of a function. After the game loads a save,
the functions in its call stack continue to run the code of the base AIN until
they return. Only new calls run the replaced code. For example, for a save made
inside `main -> scene -> system.ResumeSave`, a change to `scene` takes effect
when `main` calls `scene` again.

`system.ResumeLoad` rejects a save if a function in its call stack has a
different CRC value, which is calculated from the code. With `--keep-crc`,
replaced functions keep their CRC values, so the game can load such saves.

A changed array size applies only to arrays created after the change. Objects
and arrays in existing saves keep their old sizes and values.

A changed constant or default argument value applies only to the code that the
patch compiles. Code in the base AIN keeps the old values.

## Workflows

### Patch a patched AIN

To make changes on top of an AIN that is already patched, decompile it with
`sys4dc` into a new directory, and patch it with the new project:

```sh
sys4dc -o src2 game-patched.ain
sys4c patch src2/game-patched.pje more-fixes.jaf -o game-patched-2.ain
```

### Debug information

With `--debug-info`, `sys4c patch` reads `debug_info.json` next to the PJE and
updates it with mappings for the appended code.

The command updates `debug_info.json` in place, even when `-o` writes the AIN
to a new file. After that, the JSON belongs to the patched AIN, not to the
original. If you run the command with `--debug-info` on the original AIN
again, it stops with an error.

## Reference

### Command line

```sh
sys4c patch PROJECT FILE... [OPTION...]
```

| Argument or option | Description |
| --- | --- |
| `PROJECT` | The PJE file |
| `FILE` | A JAF file to apply (in the project or standalone); one or more required |
| `--base-ain FILE` | The AIN to patch |
| `-o FILE`, `--output FILE` | The output AIN |
| `--keep-crc` | Keep the CRC values of the replaced functions |
| `--debug-info` | Read and update `debug_info.json` |

`--base-ain` and `-o` default to the AIN specified by the PJE's `OutputDir` and
`CodeName`.

`FILE` paths are relative to the current directory. All JAF files use the
encoding specified by the PJE.

### Limits

- AIN versions 1 to 12 are supported. Scenario-label bodies and scenario jumps
  cannot be patched in AIN version 1.
- HLL libraries and HLL functions cannot be added or changed.
- Repeated patches increase the file size because old code and strings remain.
