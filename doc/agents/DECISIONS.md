# Decisions

This file states the owner's normative design decisions for Millipede, each with its reason,
together with the experiment's purpose, compiler architecture, trust boundary, and repository
layout. Operational rules and feature notes live in `doc/decisions.md` and `doc/decisions/`.

## Purpose

Millipede is an experiment in the design of low-level programming languages. It consists of a small
systems language embedded in Lean 4, a modular compiler to relocatable objects, a verified linker
that joins objects into executables, and proofs in Lean that the compiler and linker are correct.

The experiment tests three hypotheses:

1. A highly restricted language can eliminate classes of bugs statically while still expressing
   useful programs.
2. A verified implementation can ensure that a program is compiled as written, down to the bytes of
   the executable.
3. Embedding the language in a proof assistant makes proofs of the functional correctness of
   programs practical.

The project makes no claim that its programs withstand attackers in general, because its theorems
say only that compiled code behaves as its source does under the trusted models.

## The language

1. Programs are sequential. Concurrency multiplies the proof effort and the attack surface.
2. The language has no heap, no recursion, no unbounded loop other than the reactor's, no stored
   references, no closures, no global variables, no exceptions, and no undefined behaviour. A
   function calls only functions defined before it. A program declared with `mp program` holds one
   persistent root value in `main`'s frame, builds it once with `init`, and runs `step`
   repeatedly, while `init` may take capability tokens granting authority to call extern classes.
3. Modules, generics, and interfaces are written in Lean. Generic code is ordinary Lean under
   `variable` binders and is proved once for every value of its variables, and an instance is an
   application. There is no template mechanism and no run-time dispatch.
4. Arenas are typed and built on one storage primitive, `Slots`. Pool and bump arenas are library
   code written in Millipede. A type may not contain itself, so linked structures live in arenas.
5. Typestate changes only on owned values, and a protocol that spans reactor steps is stated as
   the refinement of a machine.
6. Units are declared dimension tags with scales, erased before Core. There is no dimension
   algebra and no unit polymorphism.
7. A partial operation has a plain form, which carries an obligation and compiles to the plain
   instruction, and a `?` form, which is checked and returns a `Result`. Plain `+ - *` carry the
   obligation that the result fits, `+% -% *%` wrap, and `+? -? *?` are checked.
8. Arithmetic on sizes, indices, and budgets uses the obligated or the checked forms, and wrapping
   there is audited.
9. A size has its own type `usize`, separate from `UInt64`, with only the arithmetic whose result
   does not depend on the width of a word. Code that needs 64-bit sizes says
   `requires Word.max = 2^64 - 1`, and the compiler refuses a target whose width is not proved.
10. Integers are `UInt8`, `UInt32`, `UInt64`, `Int32`, and `Int64`, besides `usize`. A signed type
    is distinct to the checker but shares the word representation, its two's-complement pattern, so
    signedness is erased below Core into the choice of operation, as C and LLVM do. A narrow type
    is held in a word in a canonical form, zero-extended when unsigned and sign-extended when
    signed. System calls answer `Int64`, so an error reads `r < 0`. `Unit`, pairs, fixed-size
    arrays `Arr T n`, `deriving Data` structures with C-like layout, and enums with a tag and at
    most one payload field complete the types. Ghost fields exist only for proofs and take no
    space. `Result` and any aggregate holding a linear field are linear.
11. A byte array may be written as a literal: `"text"` for UTF-8, `#b"…"` for raw bytes, and
    `#x"…"` for hex. A literal is sugar for the array of its bytes and adds nothing to Core.
    There is no string type.
12. Bodies are written in the spelling of Lean's `do` notation, with Millipede's meaning: one loop
    form over a range, `break`, `continue`, early `return`, `let mut`, and place assignment.
    Unbounded loops, try, `←`, and `for` over anything but a range, an array's elements, or a
    generator are refused with a message.
13. `mp def` builds the Core term and proves that its meaning is the Lean function. Terms are not
    extracted from elaborated Lean.
14. An interface or contract that shows a buffer and a set of indices is phrased with slices.
    Cursors only narrow.
15. A borrow of two places, `let (x, y) := &mut (a[i], a[j])`, gives two ordinary references and
    carries the obligation that the places differ.
16. Parsers of untrusted input are derived from format descriptions. Information-flow labels and
    format descriptions are part of the language's design, and they may be built after the
    compiler's skeleton is complete.

## Separate compilation

17. The compiler compiles one module at a time and has no whole-program mode. Every proof covers
    modules compiled separately and linked.
18. A caller's compile and every proof about the caller see a callee only through its signature,
    its contract, and its declared cost and stack bounds. No body crosses a module boundary. The
    only exceptions are opt-in `inline`, whose body the interface carries, and generic instances.
    An accessor is a kind of `inline`: its declaration carries the place it names, which callers
    substitute at each use, so an edit of an accessor rebuilds its importers.
19. Calls are treated uniformly. A call to a function of the same module is compiled and proved
    exactly as a call to an import, and inlining within a module works exactly as inlining across
    modules. A private function is the one difference: its callers are all in its module, so the
    compiler may inline it without the `inline` mark, since no interface changes.
20. Generic instances are found by scanning the whole program at source level, deduplicated, and
    emitted in the module that defines the generic function.
21. Cost and stack bounds are inferred when not written, and the programmer may write them. A
    bound is a linear function of input magnitudes rather than only a constant number. The default
    purpose is to rule out denial of service, and tight bounds are an option for real-time
    programs.
22. The goals of separate compilation are fast rebuilds, then a theorem about images linked from
    separately compiled objects, and in the end meaningful interoperation with C. Libraries
    without source are not a goal.
23. A module hides everything it does not export. A function, type, or constant is private to its
    module unless declared `public`, following Lean's module system, and a private function has no
    visible declaration and no exported symbol. Core terms, normal forms, and proofs stay
    `private`, while only public declarations, theorem statements, and the bodies of public
    `inline` functions are `public`; a private `inline` function publishes nothing. No file, tool,
    or convention makes a module's declarations public wholesale, because an interface that holds
    every helper's contract rebuilds every importer on every change.

## Calling convention and code shape

24. Every call, internal or external, uses the standard C calling convention. It is a fixed
    reference: every deviation from it is a defect, and a conformance test against gcc or clang
    finds them.
25. The calling convention is a function of the callee's type alone. Changing a body never
    changes how it is called. A callee that takes the address of a parameter copies it into a
    local at entry so the convention stays fixed.
26. Parameters are word-form scalars, references, or slices. A reference is a machine pointer and
    never a copy in and out. A slice crosses a call as a pointer and a length, two words. A
    by-value aggregate wider than one word is refused everywhere, inside a module too, and the
    caller is told to pass it by reference instead.
27. Results of small numbers of words may return in registers, with larger values through a hidden
    result pointer passed by the caller, again following the C platform ABI.
28. Arguments beyond the platform's conventional register word count go on the stack as in C,
    for word-form values only. Passing structures by value, floating point, and varargs are not
    implemented.
29. The generated code looks like a C compiler's: frames on the machine stack addressed from the
    stack pointer, a frame-pointer chain on every function, no hidden arguments, and no stubs.
30. Register allocation is mandatory. A checker validates each allocation, and when it refuses,
    the compile fails. There is no path without allocation.
31. Code is position independent and never writable.
32. Code quality within two times `gcc -O1` is the goal and four times is acceptable early. C is
    the reference for performance rather than a model for design.

## C interoperation

33. A C function is declared with `mp extern c "sym" name (params) : T`, with an optional `cost`
    over its parameters and an optional `stack` in bytes. Both are trusted and listed in the
    ledger. Without `stack` a program has no proved stack bound, and without `cost` the call is
    unbounded.
34. A call to C is one trace event, like a system call, answered by the environment's oracle. C's
    own state and effects hide behind the oracle. The trusted assumption is conformance to the C
    convention: the C function returns, keeps the callee-saved registers, writes only memory
    passed to it, and stays within its declared cost and stack.
35. Relocatable objects are linked by Millipede's own linker, which is also verified.

## Targets and platforms

36. Cover Linux x86 (32-bit), x86-64, arm32 and arm64, risc-v 32 and 64, macOS arm64, and
    Windows x86-64.
37. Linux programs make raw system calls. macOS goes through libSystem and Windows through
    kernel32.
38. Debug information is frame pointers for backtraces and profiling, DWARF line tables, and
    type entries for structures, fields, and arrays. There are no unwind tables. Keep debug
    info fairly minimal.
39. Floating point and SIMD are out of scope, with SIMD deferred for later consideration. Backend
    code is endian-agnostic.

## Proofs and trust

40. The world model is the weakest assumption by default, and anything stronger is a ledger entry.
41. The project uses Lean's core library and Std, without Mathlib.
42. The burden of proof written by hand is a signal of where the library or automation needs
    work rather than a gate.
43. A callee's contract states what a caller can rely on and check: the caller proves the
    callee's precondition at each call, including that its pointer arguments are valid, and the
    callee touches only memory it was passed.
44. A slice's length is public, whatever the label of its elements. Cutting a slice requires public
    bounds, so a length computed from a secret needs an explicit release. Sizes are public in
    practice, as a packet's length is on the wire, and the one place a secret length leaks, as in
    the timing of a MAC over secretly padded data, is then the place the program must say so.
45. The compiler pipeline runs Core, checks and Core passes, `lower` to Flat, `linearize` to Lin,
    checked branch, optimisation, and register-allocation passes, `select` to Asm, `encode` to
    Obj, object emission for ELF, Mach-O, or PE, and verified linking. Stages below `lower` sit
    behind a target-agnostic backend interface so targets supply ISA, OS, and loader models plus
    selectors without duplicating backend algorithms or proofs. Each target proves its decoder
    inverse to its encoder.
46. Every pass from Core to Lin is proved by simulation for every stack placement given by a
    stack oracle, so selection can take the placement the machine stack gives. The build checks
    compiled stack and cost numbers against the declared bounds so callers rely on checked facts.
47. The headline correctness theorem holds for every oracle and guarantees four properties of the
    linked executable on the target machine model: it never gets stuck, its finite extern-call
    trace prefixes match the source reactor's, its stack pointer stays within the static bound,
    and each reactor step runs within the instruction bound when C externs declare theirs. Each
    module is proved to realise each export on its own, assuming only its imports realise theirs,
    so the theorem covers calls from C as well as calls from other modules, and the linker
    composes modules in order.
48. A declaration specifies every result word and every caller-visible output byte, with padding
    written as zero, so compiled writes never depend on where a frame sits in memory.
49. The trusted base consists of Lean's kernel and compiler, the target ISA, system-call, and
    loader models, the declared contracts and bounds of C externs, and any system linker used for
    external C objects. Every linked executable writes a ledger naming its externs, trusted
    models, theorem, and bounds. Aggressive optimisations beyond the proved passes, big-endian
    targets, and changes to Lean's kernel are out of scope.

## Repository layout

The table below lists the top-level directories of the repository and their responsibilities.

| directory | contents |
|---|---|
| `Millipede/Core/` | Core term language, types, layout, source semantics, cost, and stack |
| `Millipede/Translate/` | typed terms and translation soundness connecting Lean functions to Core |
| `Millipede/Meta/` | elaborators for `mp def`, `mp program`, `mp guard`, `mp codec`, generics, and proof automation |
| `Millipede/Compile/` | checks, Core passes, `lower`, Flat, `linearize`, Lin, labels, and their proofs |
| `Millipede/Backend/` | target-generic backend, pipeline optimisations, register allocation, checker, and selection |
| `Millipede/Target/` | per-target ISA, system-call, and loader models, selectors, and OS proofs |
| `Millipede/Object/` | relocatable objects, ELF/Mach-O/PE writers, DWARF debug info, and verified linkers |
| `Millipede/Link/` | compositional realisation theorems and the headline theorems |
| `Millipede/Lib/` | standard library written in Millipede: arenas, containers, codecs, I/O, crypto, UTF-8, paths |
| `Millipede/Examples/` | verified example programs (`Ssh`, `Wg`, `Gzip`, `Lz4`) and feature demos |
| `Millipede/Tests/` | unit, axiom, elaboration, and program tests, each shown to catch a seeded bug |
| `scripts/` | gate, differential, conformance, benchmark, audit, and agent support scripts |
| `doc/` | agent rules, design decisions, status, open claims, plans, and human manuals |
