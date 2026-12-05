# The compiler

Millipede's compiler turns a program into an executable file for one of the targets described in
[targets.md](targets.md). It is a Lean function, `compile p t`, which either returns the bytes of
the file or refuses the program with a message. This document describes the stages of the compiler
in the order they run, what each stage is proved to do, and how those proofs combine into the
correctness theorem stated in [trust.md](trust.md).

The compiler sees only closed, first-order terms. Generic code, modules and size parameters are
written in Lean and are applied before the compiler runs. A Core term may also call a function
by its signature alone, whose body a library supplies, but `lower` accepts only calls that carry
their callee's body, so only the Core inliner reads such a library.

## The pipeline

A program passes through the following stages:

```
Program ──checks──▶ Program ──Core passes──▶ Program ──lower──▶ Flat ──linearize──▶ Lin
   ──allocate──▶ Lin ──select──▶ Asm ──budget check──▶ Asm ──assemble──▶ Obj ──link──▶ Image
   ──write──▶ bytes ──load──▶ machine state ──run──▶ events
```

The stages up to `write` are the compiler. Loading and running are models of what the system and
the processor do with the file, where the correctness theorem makes its claims. The compiler
stops at the first stage that fails.

The stages after `lower` are grouped as a backend, one per target, so that the targets share
everything before it. The backends of different targets differ in the registers that
allocation may use, in selection, the budget check, the assembler and the linker settings. A target also fixes the width of a size,
and the driver refuses a unit whose program is not proved safe at that width.

The compiler is split at the same place into a frontend and a backend. The frontend runs the
checks, the Core passes and `lower`, and it gives the Flat program as a table of functions. The
backend compiles each module's functions from that table and holds no Lean function or proof, so
`ModUnit.writeAll` writes a module's front to a build unit and `mpc`, which does not load the
frontend, compiles the unit.

## Representations and passes

A program takes the following forms on its way from the source to the linked image. Each form
from Flat down has its own semantics, which the proof of each pass relates to the one above.

| representation | what it holds |
|---|---|
| Core (`Exp`) | typed terms with places, references and obligations; the source |
| Flat | untyped 64-bit words in numbered frame slots, byte-addressed memory, structured control |
| Lin | Flat with labels and jumps, and with numbered functions called by index |
| Asm | the instructions of one target, with symbolic labels and symbol references |
| Obj | sections of bytes, symbols and relocations, independent of the file format |
| Image | loadable segments with addresses and permissions, an entry point and a stack size |

The checks come first. The compiler runs the borrow checker on the program, and it checks that
every field accessor, constructor and variant test of a structure or enum carries a certificate,
a proof that its Lean functions agree with the data layout. A program that fails either check is
refused. The Core optimisation passes then rewrite the program, as described below.

`lower` translates Core to Flat. It lays out every value in byte memory according to its type,
turns references into pointers, compiles a `match` into a test of the tag, and erases ghost data
and proofs. A small value that is never borrowed is kept in frame slots instead of memory. On a
scrutinee in memory, the other arm of a `case` takes the rest of the value as it takes a payload,
so a rest that fits in frame slots is loaded into them. The root lives in `main`'s data block, and a
reactor step that hands back its parameter runs on it in place. A constructor of at least 64 bytes that fills an array with a
literal, such as `Vector.replicate n 0`, or that takes a large variable from memory, is written by
a loop of 8-byte stores or copies, whose iterations charge the tick `words` so that the clock still
equals Core's step count. `lower` refuses the constructs it cannot lower, each with a
message naming the construct.

Each activation of a Flat or Lin run, which is `main` or one call, owns a data block whose size
is its function's declared data size. The block holds the activation's values that live in
memory, the copies of its calls' arguments and its calls' results, and `main`'s block holds the
root at offset 0. The lowered code of every function starts with the instruction `block BP`, which
writes the base of the running activation's block into the frame slot `BP`, so every address the
code forms is `BP` plus an offset, or a pointer read from memory. Each variable sits at a static
offset in its block, which the lowering allocates by a watermark.

The semantics places the blocks. The state records the blocks of all live activations together
with a stack oracle and a count of the calls made so far. At a call, the oracle's entry for the
current count gives a gap and the block's initial bytes, so the callee's block lies that gap below
the caller's and starts with the bytes a real stack would hold there. The state also holds lent blocks, ranges that another program lends for the whole run, and these
are empty in every run the compiler's theorems cover today. A load, store or extern buffer of Lin
that lies inside no live or lent block gets stuck, while Flat has no such check.
Every pass from Core to Lin holds for every oracle and every initial bytes of the root's block, and
selection takes the oracle that the machine's own stack gives, so a Lin address is the machine
address.

`hoist` turns a Flat program, which carries a callee's code at every call site, into a table with
one function for each distinct callee, in which a call names a function of the table. Two calls
share a function when their callees have the same name, frame, body and return operands, so a
function called from many sites has one body that every caller enters. A function keeps its
callee's name when no other function of the table carries it, and otherwise it is named `n#h`,
where `h` is a hash of the function and its callees. `linearize` translates the table to Lin. Structured control
becomes labels and jumps, and each function of the table becomes a Lin function with a fixed frame
size. A callee always has a smaller index than its caller, so a Lin program has no recursion and its
stack depth has a static bound.

A program made by `mp program` comes with a table of its named functions, a proof that their names
are distinct, and a proof that every call site of a name in the table carries the table's body.
 The frontend lowers a call to such a function by looking up its key, which is the
callee's name with the tail mode, parameter locations, watermark, frame and return operands of the
site, and lowers the body only for a new key. The result is the table that `hoist` makes, so a
callee reached along many call paths is lowered once. The Core passes run on such a program
through the same table: each pass rewrites every function of the table once, and the rewritten
program is lowered from the table of rewritten bodies.

A call of an instance of a generic definition carries the instance in its name. The name of `g`
at the arguments `a₁ … aₖ` is `g$k₁$…$kₖ`, where a natural number's key is its numeral, a
constant's key is its name, another closed argument's key is a hash of its term, and a proof has
no key. An instance therefore has the same name in every module and every program, and each
instance is a function of the table.

Every call uses the standard C calling convention of the target, in which each parameter is one
argument word. A one-word scalar that the callee never addresses is passed as its value. A
reference or slice is passed as the address of its place, so the callee reads and writes the
caller's memory directly and nothing is copied when the call begins or ends, and a slice's length
is a hidden parameter of its own. Any other owned value, such as a structure or an array, is copied by
the caller into a temporary of the caller's block and passed as the temporary's address, so the
callee reads the copy and the caller's variable is not shared with it.

A result of a call without reference parameters that fits in frame slots is returned in
registers. A call with reference parameters returns a result of one or two words that fits in
frame slots in registers too, and any other result that has bytes through a hidden result pointer,
the address of a buffer in the caller's block, which the caller passes as the
first argument word. The callee computes the result in its own block and copies it through the
pointer when it returns. A call that needs more than six argument words is refused, because the
lowering never passes arguments on the stack. A one-byte parameter keeps only its low byte at the callee's entry,
because a C caller may leave the bits above it unspecified.

A borrow of two elements `let (x, y) := &mut (a[i], a[j])` binds two references, each the address
of its element, so the body reads and writes both elements in place and passes each reference to
a callee as one argument word. Every reference parameter is therefore one address, the calling
convention follows from the callee alone, and the callee is lowered once whatever places its
callers pass.

A program can also be compiled module by module. Each Lean module that declares functions of the
program becomes a module unit, and its backend compile reads only the signatures of the functions
it calls in other modules. A signature holds the number of words returned, the frames before and
after register allocation, the parameters' locations, the locations live at entry, a bound on
the instructions that run from the entry, rounded up so that a small change of the callee keeps it.
A module names other modules' functions by symbol and compiles to one object for each of its
functions and one for its constant buffers, so its objects depend only on its own functions and the
signatures it imports. A function with a data block is compiled only in a whole program, because the linker computes the
stack bound of a program from each function's frame and callees alone. The linker checks that every module was compiled against
the signatures the others export, and the compiler checks that the program the modules make
together refines the linearized program. The link keeps only the objects of functions that the
entry reaches, so a library function that nothing calls takes no space in the executable.

The link of modules is proved for x64 Linux when each module is compiled from its own source
program. Each import must resolve to an earlier module's export compiled from the Core function
that the importer's added function of that name holds, and the entry module's optimized program
must call each added function with that function's body. The linked file is then sound (`SoundFor`) for
the entry module's source program, and the same holds for the image that the
linker returns, whose link facts follow from the linker's own checks. The driver does not check
the second premise, which holds without added functions, so the proof covers a split of one
program whose modules import only when both premises are given.

An instance of a generic function is compiled in the module that defines the generic function,
and when it calls no other function of that module it has a unit of its own in that module's
directory. Each instance unit is written once, however many units call it. The driver starts from
the instances that the modules' units call, adds those that the instances found call, and repeats
until no new instance appears, writing the list of instance units with the units that call each.
A generic function's body is private to its module like any other, so an edit of it rebuilds only
that Lean module and compiles only that function's instance units again.

Register allocation rewrites a Lin program into another Lin program in which each frame slot is
replaced by a location. The first `k` locations of each frame are machine registers and the rest
are frame slots. An allocator proposes the rewrite, and a checker validates it one instruction at
a time; when the checker refuses, the program is left unchanged. Only the checker is proved, so
the allocator can be ordinary code. Of the register locations, the first `k` are in registers a
call preserves and the next `c` in registers a call destroys (caller-saved); the allocator gives a
caller-saved register only to a value live across no call, and the selector refuses a program in
which a caller-saved location is live after a call that does not define it (`Live.clobOk`). The allocator first tries, for a value, the register that its next use or definition needs, such
as the result register of a call or the argument register of a system call. The
number `k` is an option whose default each target gives, and `c` covers every caller-saved
register. Calls on the Linux targets follow the standard C calling convention, in which the
caller passes the arguments in registers and each callee saves the preserved registers it writes,
so the allocator gives parameter `i` the argument location `k + i` and the selector refuses a
program in which a function reads at entry a location that is not an argument its callers pass.
A parameter still needed after an instruction that destroys its argument register is copied at
its function's entry, and that copy selects to one move. Two values that copies make equal may
share a location, so the copies that the lowering emits select to no code. Before allocation, an operation by a right
identity, such as `bor` by 0 or `mul` by 1, becomes a move, which steps exactly alike.

The branch pass runs next. A test of a slot that holds a condition becomes `jcmp`, a branch on
the comparisons the condition was computed from. A slot known to hold a constant is replaced by
the constant where it is an operand, and a jump goes past the jumps sure to be taken from its
target, and past ticks and moves or operations whose results are written again before they are
read, so the failed test of a `&&` jumps past the join. A checker validates what the pass knows at each position, as it validates an
allocation, and the allocator then drops every move or operation whose value is never used. A loop test such as `i < 64 && i < len` therefore selects to compares and conditional jumps
(`mpc --no-branches` turns the pass off).

`select` translates Lin to Asm. Each Lin instruction becomes a fixed block of machine
instructions. An operand in a register location is used in place, and any other operand is
loaded into a scratch register. If the selector refuses a program with caller-saved locations, it
selects it again with preserved ones only, and then with slot locations only. A load or store
uses the ISA's form of a register plus a displacement, such as `[a + off]` on x64.

A function's frame on x64 holds, from `rsp` up, its slots and the words where it saves preserved
registers, then its data block, then padding and the return address. The slots and the block
together are rounded so that `rsp` is a multiple of 16 at every call, and `block x` is selected as
`lea x, [rsp + 8 * dataOff]`, where `dataOff` is the number of words of slots and saves.
A forward jump whose target the code reaches by falling through ticks, moves of a
location to itself and other such jumps is selected as no code (`mpc --no-jumps` turns this
off). A system call is selected as the target's trap, which on Linux is one instruction and on other
platforms may be a call of a routine that calls library code.

The budget check, described under cost and stack bounds below, refuses a program whose selected
code may run more instructions in a reactor step than the target's cost model allows.

`assemble` encodes the instructions into a `.text` section and the constant data into a
`.rodata` section. It resolves the jumps
inside a function itself and leaves a relocation for every reference to another function or to
data. Each function and data item gets a symbol, and the object of a whole program exports only its
entry function. `link`
takes a list of objects, places their sections at addresses, resolves each name first among the
symbols of the object that refers to it and then among the global symbols of all objects, applies
the relocations, and sets the entry point and the stack size. `write` serialises the image in the
target's format, a static ELF file on Linux.

## Proof method

Each representation from Flat down to the machine is given a semantics of one shape, `Sem`. A
`Sem` is a deterministic state machine whose step function takes the oracle as an argument, and
each of its states records the events observed so far and a counter of the work done. A machine
that has called `exit` steps to itself, so a run is infinite unless it gets stuck.

Correctness of a pass is a forward simulation. Every step of the source is matched by zero or
more steps of the target, with a relation between their states preserved, and a decreasing
measure ensures that the target cannot match infinitely many source steps with no steps of its
own. Forward simulations compose, and a forward simulation of a source that never gets stuck
yields a target that never gets stuck and has the same trace. Every semantics here is
deterministic, so no backward simulation is needed.

Each simulation also relates the work counters, which is how the instruction bound reaches the
machine. Flat and Lin count work in ticks, one per Core construct, weighted by the cost model, so
the Flat counter equals the step count of Core's instrumented semantics exactly. A Lin-to-Lin
pass is a refinement in which the rewritten program takes at most one step for each step of the
source and advances its counter by no more than the source's step does.

The proof of each stage is as follows:

- The Core passes preserve the meaning and the safety of the program and never raise its cost or
  stack bound. The relation between the optimised and the source program carries all four
  clauses of the theorem back to the source.
- `lower` is proved by a memory refinement: the Flat run of a lowered term produces the same
  world as Core, advances the counter by exactly Core's steps, leaves the bytes of the result at
  its destination, and leaves untouched every byte the term may not write. The borrow checker's
  guarantees make pointers safe here. While a mutable borrow is live, the bytes of the lender's
  storage may differ from the lender's value in the source, and the checker ensures that nothing
  uses the lender until the borrow ends.
- `linearize` is a forward simulation in which Flat and Lin states have equal frames, memory,
  worlds and counters.
- An allocation that the checker accepts runs in lock-step with the program it came from.
- A rewrite of the branch pass that its checker accepts refines the program it came from. The
  two step alike wherever the checked facts hold, and after a threaded jump the source takes the
  jumps it skipped alone, which a decreasing index counts.
- The same checker validates the live sets of the allocated program by running on the program
  against itself, which gives a lock-step simulation whose states need to agree only on live
  locations (`RegAlloc.Live.flex`). Selection relates the machine to some state related to the Lin
  state in this way, so a register whose value is dead may hold anything.
- `select` is proved once for every instruction set. Each target supplies the relation between
  a Lin state and a machine state and proves that each Lin step is matched by the instructions of
  its block, and the shared proof turns that into a simulation of the whole program.
- The assembler, the linker and the ELF writer are proved by laws rather than simulations.
  Decoding the linked text at a function's address yields that function's instructions, and the
  loader model reads the written file back to the image's initial state.

These pieces are put together once for every backend. A backend proves its laws, which are the
ELF round trip and the simulation, start state and budget of its selected code, and the shared
composition gives the full statement for that backend's target.

## Core optimisation passes

Five passes rewrite Core terms before lowering. They run in a fixed order, and the list is
repeated for two rounds so that a later pass can use what an earlier one exposed.

- `inline` replaces a call by the callee's body, with the arguments substituted, when the callee
  uses its parameters only as plain values and never as places, and when the result needs no
  more frame slots than the call's arguments and result. A larger body of at most 256 nodes is also
  inlined when it needs no more slots than the callee's frame. Every constructor in a tail
  position of the body must also have a first component no wider than its value, so that the
  inlined body takes no more steps than the call. A call that passes one `&mut` argument and owned
  atoms for the others becomes a mutable borrow of the argument's place whose body is the callee's
  body, each tail constructor replaced by the pair of the result and the parameter's last value.
  The pass leaves called each function that a function of another Lean module calls, unless the
  function is declared `mp def inline`, so a body edit of any other function changes only its own
  module's code. When the pass leaves a call of an `inline` function of another module in place,
  module compilation gives the caller's module a private copy of the callee, which the caller
  calls, so the caller's object does not call the callee's module for it.
  A module compiled on its own inlines a call exactly when its callee is declared `inline`, whose
  interface then carries the callee's body. The importing module places that body's callees among
  its imports, and a call of the module's own `inline` function goes through the same interface, so
  own and imported callees are inlined alike.
- `fold` replaces a `let` of a constant by the constant in the rest of the term, and replaces an
  `if`, `match` or `case` on a constant by the branch it takes. A constant is a literal, a
  primitive of literals, or a constructor of literals whose value may be copied and is at most 32
  words. A `let` whose variable is written stays as it is.
- `dce` drops a `let` whose variable is unused and whose bound term has no effect, meaning no
  extern call, no write and nothing linear.
- `strength` replaces unsigned division and remainder by a power of two with a shift and a mask.
- `shortc` turns `a || b` and `a && b`, where `b` calls and writes nothing, into a conditional
  that computes `b` only when `a` does not decide the result.

Each pass is proved to keep the meaning of every term for every oracle, and to keep every
obligation of the result implied by those of the input, and never to add steps to a run. The
static cost and stack bounds are not proved per pass, so each pass's result is kept only when its
bounds are no larger than its input's.

The compiler applies the same checks to the optimised program as to the source. If the optimised
program is refused, the compiler tries again with fewer passes, down to none, so an optimisation
never makes an accepted program refused. The test suites turn this fallback off. The gains are
measured in [../measurements.md](../measurements.md).

## Cost and stack bounds

The cost model `costModel` of a target gives a number of instructions for each kind of Core construct.
The source program's bound for a reactor step is computed from the syntax of `init` or `step`.
A conditional costs as much as its more expensive branch, and a loop costs its full number of
iterations, as [resources.md](resources.md) describes.

The budget check ensures that the machine code stays within this bound. It takes a
potential, a number for each code position that says how many instructions may still run from
there before later ticks pay for them. The check confirms, one Lin instruction at a time, that
each step pays for its machine instructions out of the potential and the weight of its tick. The
compiler computes the potential with an untrusted fixed-point iteration, then checks it, and
refuses the program if the check fails. A proof shows that a potential that passes the check
bounds the instructions of every reactor step by the steps that the source takes in it. No Core
pass adds steps to a run, so this holds for every option set.

The stack bound needs no check. A theorem shows, for every frame model, that the static stack
bound of the Lin program is at most the source bound `p.stackOwn frameModel` described in
[resources.md](resources.md). The linker asks for the stack bound of the selected program after
register allocation, which the writer records in the file, and the machine stays within that
size.

## The shape of the generated code

The compiler emits position-independent code only. Every reference from code to code or to data
is relative to the program counter, so a linked image needs no relocation when it is loaded, and
the loader models stay simple.

Every call of a Millipede function or of a C function uses the target's standard C calling
convention, which [targets.md](targets.md) describes with each target. The shared selection layer uses an ISA's immediate forms where it has
them, such as x64's sign-extended 32-bit immediates and arm64's `add`, `sub` and `cmp` with an
immediate below 4096 and stores of zero from `xzr`.
