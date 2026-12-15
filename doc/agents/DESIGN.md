# Millipede design

This document describes Millipede as it is to be built, in the present
tense, so every statement here is a requirement of the rewrite. It
covers the language, how programs are embedded in Lean, how modules
are compiled one at a time, the stages of the compiler, the theorem
that states the compiler correct, and the layout of the
repository. The decisions behind the design are listed in
`DECISIONS.md`, the rules for writing and working in `STYLE.md` and
`WORKING.md`.

## Purpose

Millipede is an experiment in the design of low-level programming
languages. It consists of a small language embedded in Lean 4, a
compiler from that language to x64 Linux relocatable objects, a linker
that joins the objects of a program into an executable, and a proof in
Lean that the compiler and linker are correct.

Automated tools driven by language models may come to find most of the
bugs a program ships with, which makes it worth having languages that
rule out whole classes of bugs before a program runs. Language models
may also do much of the routine work of writing proofs, which would
make verified compilers and proved programs cheaper to build than they
have been. The experiment tests three hypotheses that follow from
these two observations:

1. A highly restricted language can eliminate classes of bugs
   statically while still expressing useful programs.
2. A verified implementation can ensure that a program is compiled as
   written, down to the bytes of the executable.
3. Embedding the language in a proof assistant makes proofs of the
   functional correctness of programs practical.

A further question runs through all three, which is how much of the
work an implementor that is a language model can do. The project makes
no claim that its programs withstand attackers in general, because its
theorems say only that compiled code behaves as its source does under
the trusted models.

## The language

A Millipede program is a reactor, which holds one persistent value
called the root, builds it once with a function `init`, and then calls
a function `step` on it again and again. Apart from the reactor's
repetition of `step`, every loop is bounded. A program has no heap, no
recursion, no stored references, no closures, no global variables, no
exceptions, no undefined behaviour, no implicit conversions and no
dynamic code, and it is sequential. A function is written with `mp
def` in the notation of Lean's `do` blocks, and Lean checks it and
gives it a meaning as an ordinary Lean function.

### Types

The scalar types are `UInt64`, `UInt32`, `UInt8`, `Int64`, `Int32`, `Bool`
and `usize`. A `usize` is a size, a length, an index or an offset, which is
held in a machine word like a `UInt64`. `Int64` is a signed word: it is
a different type from `UInt64` to the checker, but it shares the word's
representation, its two's-complement bits, so signedness is erased below
Core into the choice of operation, a signed comparison, division or
right shift, as C compilers and LLVM do. A narrow type is held in a word
in a canonical form, zero-extended for an unsigned type and sign-extended
for `Int32`, and a word passed to or returned from a function holds the
value's number, its bits zero-extended. `Unit`, pairs
and fixed-size arrays `Arr T n`
complete the built-in types. A Lean structure or enum becomes usable
when it is declared with `deriving Data`, which fixes its layout in
memory the way a C compiler lays out a structure. An enum is laid out
as a tag followed by the payload of its constructor, and each
constructor takes at most one field.

A `usize` is a size, a length, an index or an offset, and it is held
in a 64-bit word like a `UInt64`, but it is a different type, and a
size and a word never mix in one operation. It has only the arithmetic
whose result does not depend on the width of a word, which is `+`, `-`
and `*` with the obligation that the result is at most `Word.max`, `/`
and `%` with a nonzero divisor, and the comparisons. `Word.max` is the
largest size of the target, `2^32 - 1` or `2^64 - 1`, and a proof
knows only that it is one of the two, so a function that needs 64-bit
sizes states `requires Word.max = 2^64 - 1`. A program that calls such
a function is proved safe only for 64-bit sizes, and the compiler
refuses it for a target with 32-bit sizes. A numeral is a size where a
size is expected, and it must be below `2^32`.

A size converts to a word with `x.toUInt64` and to a byte with
`x.toUInt8`, which carries the obligation that the size is
below 256. A word or a byte converts to a size with `x.toUsize`, which
for a word carries the obligation that it is at most `Word.max`. An
index, the bounds of a slice, a slice's length and a loop's counter
are sizes, except that a counter is a word when the loop's lower bound
is one. A program that indexes with a word writes `a[k.toUsize]`.


A type may not contain itself, so the nodes of a list or a tree are
kept in an arena, a library value that holds many values of one type,
and linked by indices. A field may hold ghost data, which exists only
for proofs and takes no space. A quantity `Q u` is a word tagged with
a unit `u`, and Lean checks that the units of an expression agree.

A type is linear when each of its values must be used exactly once on
every path through a function. A value of type `Result ε α`, which is
either `ok a` or `err e`, is linear, so an error cannot be ignored,
and a structure or enum with a linear field is linear.

### Statements and loops

A body is an expression or a block of statements: `let`, `let mut`,
assignment to a variable or to a place such as `p.f` or `a[i]`, `if`,
`match` over an enum or over numerals, calls, `return`, and loops. The
main loop form is `for i in lo...<hi do body` or `for i in lo...=hi do
body`. Its upper bound is a size expression known before the program
runs, which is a literal, a `Nat` constant, the length of a slice, a
combination of these, or `min e N` for a bound known only at run time.
`break` and `continue` act on the innermost loop. Every function
therefore terminates, and because no function can call itself, the
stack a program needs has a static bound.

An additional form of loop exists `for x in arr` which desugars to
a bounded loop over the indices of the array. There is also a form
of loop and accessor that yields place aliases using inline functions.

A function may call only functions defined before it. A function may
be generic over types, sizes and implementations of interfaces
declared as Lean `variable`s, and it is then checked and proved once
for every value of them.

### Partial operations and contracts

A partial operation is one that is not defined for every input, such
as an array index or an addition that may not fit. Its plain form
performs no test and carries an obligation, a statement that the
operation is defined at that point, which must be proved before the
program is compiled.  Its `?` form tests at run time and returns a
`Result`. The wrapping forms `+% -% *%` are defined everywhere.

A function states a precondition with `requires` and a postcondition
with `ensures`, and together they are its contract. A proof about a
caller uses the contract of each callee instead of its body, and a
call adds the callee's precondition to the caller's obligations. In a
contract a word reads as the natural number it stands for, and `wrap`
states arithmetic modulo the width of a word.

### Places, references and borrowing

A place is a variable or a part of one, named by a path such as `p.f`
or `a[i]`. Reading a place copies a value that is not linear and moves
one that is. A shared reference `&p` allows reading a place and an
exclusive reference `&mut p` allows reading and writing it. A
reference is created by passing it to a reference parameter or by
binding it with `let`, and it cannot be stored in a field or returned,
so it never outlives the call or block that created it, and the
language needs no lifetimes.

A borrow checker examines every function before it is accepted. While
`&mut p` is live, a place that overlaps `p` is used only through the
reference, and while `&p` is live, overlapping places are not
written. Two fields of a structure do not overlap. Two elements of an
array are borrowed at once with `let (x, y) := &mut (a[i], a[j])`,
which carries the obligation that the indices differ; similar "dual
borrows" are possible on other places besides arrays and carry similar
obligations of disjointness.

A slice is a reference to a run of consecutive elements of an array,
written `&a[lo...<hi]`, whose length `s.len` may be known only at run
time. A cursor is a local view of a slice that only narrows.

In the Lean function that `mp def` defines, an exclusive reference
parameter becomes an extra result, and a postcondition names its final
value with a primed version of the input value, like `p` becoming
`p'`. The compiled code passes a pointer instead, modifying the source
memory directly through the pointer, and the compiler's theorem shows
that both give the same result.

### Arenas

`Slots T n` is a row of `n` cells, each of which is empty or full, and
it is the only storage primitive. A pool arena is library code over
`Slots` that hands out linear keys and takes them back, and a bump
arena hands out cells in order and is reset as a whole. A program
usually keeps its arenas in its root, and an arena's exhaustion is
either handled or proved impossible.

### Programs and the world

A program is declared with `mp program`, which names the type of the
root, the functions `init` and `step`, and an invariant of the root
that `init` establishes and `step` preserves. A value lives either in
the frame of a call or in the root, which is kept in the frame of the
executable's entry function `main` for the whole run.

A program reaches the world only through extern calls, which are
either direct system calls or C functions declared with `mp extern
c`. An `init` may take capability tokens, which are the program's
authority to call the externs of a class. 

## The embedding

A Millipede function exists in Lean in two forms. The first is a Core
term, a value of an inductive type, which the compiler translates and
which theorems about cost and memory inspect.  The second is an
ordinary Lean function, its normal form (derived by partially
evaluating the denotation function on the Core term), which proofs
about the program are about. For each function a theorem checked by
Lean's kernel says that the meaning of the term is that function.

`mp def` builds the Core term directly while it elaborates the body,
rather than extracting it from elaborated Lean. For a function `f` it
generates the term, the normal form, the theorem relating them, the
statement of its obligations `f.SafeGoal`, and the statement of its
contract.  When the function is defined, `mp def` tries to prove
both. It runs an interval analysis whose soundness is proved once for
every term, then tactics that split the obligations by branch and
loop, and last an automation tactic that uses the callees'
contracts. What is left is reported with the goal, and the programmer
proves it with `mp prove`. Proving is set up to use `vcgen`, and
similar lean machinery like `grind` and `simp`.

A call in a Core term names its callee and carries only the callee's
signature. The meaning of a term is defined over an environment that
gives each callee a meaning, and the obligations of a caller are
proved for every environment whose callees meet their
contracts. Safety and contracts are therefore stated relative to the
callees' contracts from the start, so a caller's proof never unfolds a
callee.

The meaning of a term is given with respect to an oracle and a
world. An oracle is a function that answers every extern call, given
the events that came before it, and the world records those events. An
event is the record of one extern call, which holds its name, its word
arguments, the bytes it reads, its result and the bytes it writes.

## Modules and declarations

A Lean module that declares Millipede functions is a Millipede module,
and the compiler compiles one module at a time. Each module compiles
to one relocatable object, which refers to the functions of other
modules by symbol.

A module hides what it does not export. A function is private to its
module unless it is declared `public`, which is the default of Lean's
module system, and a private function has no declaration an importer
can see and no symbol the linker exports. Only the declarations of
public functions form the module's interface, so a module's author
chooses its interface, and an edit of a private function, its contract
included, never rebuilds an importer.

A declaration describes one exported function to its callers. It holds
the function's name, its parameter and result types, the calling
convention those types give, its contract, and its declared or
inferred bounds on cost and stack. An importer's compile and every
proof about the importer read the declarations of the functions it
calls and nothing else of them, with two exceptions. A function marked
`inline` publishes its body in its declaration, and an importer may
substitute that body at a call. A generic function is compiled once
for each instance its callers use. The calling convention is computed
from the types, so an edit of a body never changes how the function is
called. An edit that keeps a function's contract and bounds rebuilds
only its own module, unless the function is marked `inline` or is
generic.

A call to a function of the same module is compiled and proved exactly
as a call to an import. Each function is compiled as its own part,
which calls the other functions of its module by symbol, so the parts
of one module compose by the same rule as the modules of a
program. Inlining works the same way within and across modules. The
body a public `inline` function publishes is the exporter's own, and the
build checks the body's cost against the declared bound. A private
`inline` function publishes nothing, so its body is substituted only
within its own module.

Each module's object lists the instances of generic functions that it
calls. The driver collects those lists, removes duplicates, and
compiles each instance once, in the module that defines the generic
function, under a name made of the function's name and a key for each
argument.

Lean's module system keeps the Core term, the normal form and every
proof of a function private, and makes public the declaration of a
public function and the statements of its theorems. The body of a
public `inline` function is public because its declaration holds it.
An importer is rebuilt only when that public part changes, and Lean
imports whole modules, so an importer depends on every public
declaration of a module it imports, not only on those it calls. A
small interface is therefore what keeps rebuilds small.

## The compiler

The compiler is a Lean function from a module to a relocatable
object. It either returns the object or refuses the module with a
message that names the construct it cannot compile. The objects of a
program are joined either by Millipede's verified linker which
understands enough to form executables using both Millipede objects
and external C-based static or dynamic libraries.

### Stages

A module passes through the following stages:

```
Core ──checks──▶ Core ──Core passes──▶ Core ──lower──▶ Flat ──linearize──▶ Lin
  ──branch──▶ Lin ──allocate──▶ Lin ──select──▶ Asm ──encode──▶ Obj ──write──▶ ELF object
```

The checks run the borrow checker, the signature rules such as the
refusal of a by-value aggregate parameter wider than one word, and the
check of each structure's certificate, a proof that its field
accessors and constructors agree with its layout in memory. The Core
passes are a short fixed list of proved rewrites, among them the
inliner.

`lower` translates Core to Flat. It lays out every value in byte
memory according to its type, turns references into pointers, compiles
a `match` into a test of the tag, and erases ghost data.  A small
value that is never borrowed is kept in frame slots instead of memory,
as decided from what the borrow checker computes. Flat has untyped
machine words of the target's width in numbered frame slots,
byte-addressed memory and structured control.

`linearize` translates Flat to Lin, which has labels, jumps and
numbered functions. The branch pass then turns a test of a slot
holding a condition into a compare and conditional jump. Register
allocation rewrites a Lin program into another in which each frame
slot is replaced by a location, which is a machine register or a stack
slot. An ordinary allocator proposes the rewrite and a checker
validates it one instruction at a time, so only the checker is proved,
and when the checker refuses, the compile fails. The branch pass is
validated by a checker in the same way.

`select` translates Lin to the instructions of the target, choosing
for each Lin instruction a machine sequence from a fixed set of
patterns. The encoder gives the bytes of each instruction, choosing
the shortest form of each immediate and displacement. A decoder is
proved inverse to the encoder, which backs the encoder's
correctness. The object holds sections, symbols and relocations
independent of the file format, and the writer gives its ELF bytes.

The stages after `lower` form a backend, one per target, and the
targets share the stages before it, with the width of a word as a
target parameter. The backend is written against an instruction-set
and platform-generic layer, so that adding a target supplies its
models and its selector without changing the passes before it.

### The calling convention

Every call uses the target's C calling convention, and the convention
follows from the callee's type alone. A word-form value is a scalar, a
pointer, a length, or an aggregate of at most one word, and every
argument word is word-form.

A callee whose body takes the address of a parameter copies the
parameter into a local at entry, as a C compiler does, so the
convention does not change.

### Frames and code shape

The generated code looks like a C compiler's. Each activation has a
frame on the machine stack, addressed from the stack pointer, which
holds its spilled locations, the preserved registers it saves, and a
data block for its values in memory. Every function keeps the
frame-pointer chain, so a debugger or profiler walks the stack without
unwind tables. Code is position independent and never writable.

### Optimisation

The compiler favours code that is simple to prove over code that is
small or fast. Its optimisations are the inliner, the promotion of
small values to frame slots inside `lower`, the branch pass, register
allocation, and the choice of patterns in selection and of encodings
in the encoder, each of them proved. Code quality is measured against
`gcc -O1` on a corpus of example programs.

## The correctness theorem

The theorem is stated about the bytes the compiler and linker give for
a program, and it holds for every oracle. A program's run on the
target's machine model, from the state the loader model gives for
those bytes, has four properties:

- it never gets stuck, so it never faults, never meets an instruction
  it cannot decode, and never makes a system call the model does not
  support;
- every finite prefix of its trace of extern calls is a prefix of the
  source program's trace, and the other way round;
- its stack pointer stays within a bound computed from the program;
- each reactor step runs within an instruction bound computed from the source.

The two bounds exist when every C function the program calls declares
its cost and stack. These properties hold for every input, under the
trusted base, so memory safety, the integrity of control flow and the
resource bounds follow from them.

### Composition

The theorem is proved in the same shape as the compiler. For each
module, every part the build accepts is proved to realise the
declarations of its exports, assuming only that the functions it
imports realise theirs. To realise a declaration is to behave at the
machine level, under the C convention, as its contract says, within
its declared cost and stack. Because the theorem is about each export
on its own, it covers a call from C code as well as a call from
another module. The linker's theorem composes the modules of a program
in order, each import resolving to an export of an earlier module, so
each import's assumption is discharged by that module's theorem. A C
function that the program calls enters the composition as an import
whose realisation is trusted, which is the assumption that it follows
the C convention and its declared contract.

### Proof structure

Each pass from Core to Lin is proved by a simulation between the
semantics of its source and target forms. Every pass holds for every
placement of the stack, given by a stack oracle, so that selection can
take the placement the machine's own stack gives. Register allocation
and the branch pass are proved by translation validation, in which a
checker is proved sound and the compile fails when it refuses. Stack
and cost bounds are checked by the build, which compares the compiled
numbers with the declared ones, so the bound a caller relies on is a
checked fact.

A declaration states exactly what a call leaves behind. Its contract
gives the result words, and for each byte the caller can see
afterwards it gives the value, which is the encoding of the result or
of the final value of a `&mut` parameter, with padding written as
zero. A contract that left some bytes unspecified would require a
proof that the code's writes to those bytes do not depend on where its
frame sits, so the compiler writes them and the contract states them.

## Resources

Every program has static bounds on the time and stack each reactor
step uses, when its C functions declare theirs. A bound is computed
from the program's syntax and stated as a linear function in named
quantities, such as the length of an input. A number appears only when
a closed program, one whose generic variables have all been given, is
evaluated for a report. The target's cost model gives the instructions
each source construct may take, and its frame model gives the stack
one call occupies. A system call is charged the kernel's declared
cost, and a C function its declared cost, both trusted.

## Targets

A target is a Lean value that bundles an instruction-set model, a
model of the system calls on that instruction set, an object format
with a loader model, a cost model and a frame model. An
instruction-set model gives an instruction type, a register file, an
encoder, a decoder and the effect of executing one instruction. One
machine step fetches the bytes at the program counter from executable
memory, decodes them and executes the instruction.

Targets cover 32 and 64 bit variants of x86, arm and risc-v; and
linux, macos and windows OS interfaces. Though macos only needs to
handle arm64, and windows only x86-64. Whevever possible the backend
is written against target-agnostic interfaces and then the target
should provide specifics to allow target-agnostic backend code to
function without too much repetition of algorithms or proofs.

## Trust and evidence

The theorem rests on a trusted base, which is the models of the
instruction sets, of the Linux system calls and of the ELF loader,
Lean's kernel, Lean's compiler, which runs the compiler, the system
linker when C objects are linked, and the declared contracts of C
functions. The world model assumes only what every run of the real
system satisfies, and anything stronger is listed in the ledger, a
text file the compiler writes next to each executable. The ledger
names the program, the system calls and C functions it calls, the
trusted models with the evidence for each, the theorem that covers the
bytes, and the stack and instruction bounds.

Tests back each trusted model. The instruction-set model is compared
with qemu and the host processor on generated and seeded cases, the
encoder with `objdump`, the object writer with the system tools, and
the calling convention with gcc-compiled C in both directions. Example
programs, among them an HTTP server, run on input corpora and are
compared with references.

## Repository layout

The library has a target size of about 50,000 lines of Lean. Programs
written in Millipede, such as the library of arenas, the HTTP server
and the benchmarks, live outside the compiler's library.

| directory | contents |
|---|---|
| `Core/` | the Core term language, types, layout, the source semantics, cost and stack |
| `Meta/` | the elaborators for `mp def`, `mp program`, interfaces and generic instances, and the automation |
| `Compile/` | the checks, the Core passes, `lower`, Flat, `linearize`, Lin and their proofs |
| `Backend/` | the generic backend layer, the branch pass, register allocation and its checker, selection |
| `Target/` | each target's instruction-set, system-call and loader models and its selector |
| `Object/` | objects, the ELF/PE/MachO writers and verified linkers |
| `Link/` | the compositional theorem and the headline |
| `Lib/` | the arena and slice library, written in Millipede |
| `Examples/` | example programs, among them the HTTP server |
| `Tests/` | tests, each shown to catch a seeded bug |
| `scripts/` | the gate, the differential and conformance tests, measurements |
| `doc/` | the design by topic, the decision log, the status and the open claims |

The project leaves out an optimising compiler beyond its few proved
passes, unwind tables, threads, a heap, garbage collection, stored
references, closures, floating point, SIMD, big-endian targets and
changes to Lean's kernel.
