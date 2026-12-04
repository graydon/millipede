# Resources

Every Millipede program has static bounds on the time and space each reactor step can use. A
bound is computed from the program's syntax before it runs, and a theorem shows that no run
exceeds it, whatever the input. This document describes the quantities that are bounded, how the
bounds are stated, and what kinds of statement a program can make about its resources.

## Quantities

A bound is stated in terms of named quantities, and a number appears only when a closed program
is evaluated for a report. The table lists the quantities.

| quantity | meaning |
|---|---|
| `size T` | the bytes a value of type `T` occupies, from its layout |
| size expression | a capacity or loop bound: a literal, a `Nat` constant, a slice's length `s.len`, or arithmetic of these |
| `Exp.cost costModel hb e` | the steps of term `e`, under a cost model `costModel`, with its value delivered in mode `hb` |
| `Exp.stackBytes frameModel e` | the stack used by the calls inside `e`, under a frame model `frameModel` |
| `Exp.ownData e` | the bytes of the data block of an activation that runs `e` |
| `Program.stackOwn frameModel` | the stack bound of a program, frames and data blocks together |
| `Program.footprint` | the bytes of the root plus the values bound at once by `init` or `step` |

A cost model `costModel` holds one number for each kind of construct, such as a primitive operation, a
call or a loop iteration. A construct that copies a value also pays a number per 64-bit word of
it, so copying a wide value costs in proportion to its width. Each scalar counts as one word, so a
byte array of 64 elements counts 64. The cost of a term is computed from its syntax. A conditional
costs as much as its more expensive branch, and a loop costs its full number of iterations.

Only copies that the compiled code makes are charged. A conditional, `match` or `case` writes the
value of its arm where its own value goes, so it pays no words for its result; a `match` or `case`
pays for the scrutinee whose payload it copies into the arm. A borrow, and a call with reference
arguments, pass addresses and pay a constant per reference. A function with `&mut` parameters
returns their final values together with its result, a mutable borrow's body returns the borrowed
value, and a loop body returns the variables it writes together with its accumulator. The compiled
code leaves these values where they are, so the constructor at the end of such a body pays only
for its first component. This is the mode `split` of `Exp.cost costModel hb e`. The reactor step pays no
words for handing back its root when every tail of the step is the root's variable, which is the
mode `whole`; otherwise it is charged as a copy, mode `copy`, like `init`.

A frame model `frameModel` gives the bytes of stack that a call with `w` frame slots occupies. The stack
bound of a term is the frame of the term itself plus the deepest chain of calls inside it, which
is finite because there is no recursion. Each frame is charged 16 scratch slots, because the
compiler uses that many in every frame. A binder of at most four words takes that many frame
slots, binders that are not live together share them, and intermediate results and larger values
take none, because a larger value lives in the activation's data block. A callee's parameter
takes the slots of a binder of its type and at least one, so a parameter passed by reference has a
slot for the address of its referent.

Every activation keeps the values that live in memory in a data block in its own stack frame, and
`Exp.ownData e` is the size of that block for an activation that runs `e`: its values in memory and
the copies of its calls' arguments and results. The stack bound of a program, `p.stackOwn
frameModel`, is the frame of `main`, `main`'s data block rounded up to whole words, and the deepest
chain of calls, where each callee is charged its frame and its whole block rounded up to whole
words. `main`'s block holds the root, so the bound covers the root and every value in memory. The bound is looser than `p.stackBytes
frameModel`, the bound of frames alone, by the data blocks, because it covers the values that a
separate data region used to hold, and `stackBytes_le_stackOwn` proves the order.

The reactor semantics counts the steps of the path a step takes, `p.stepSteps oracle costModel k`, and
`p.stepCost` bounds them. `Exp.CostWithin e costModel hb C` says that every run of `e` from an environment
`env` takes at most `C env` steps, and a call is charged its callee's contract at its arguments.
The static cost is such a contract, and a function may be given a smaller one that depends on its
arguments. `mp cost f ≤ C := proof` proves the cost contract `f.cost`, in which `C` may mention
the parameters of `f`, the cost model and `result`, and a caller cites it for the steps of a call.
`scan` of the HTTP server has one, by the bytes from `lo` to `hi`.

A module that calls `f` from another module charges each call what `f`'s interface declares, so it
reads no body. `mp def f` infers the ceiling, the static cost of `f` with each callee charged its
own ceiling, and rounds it up to a grid, so that an edit of `f`'s body that stays below the next
grid point keeps the interface. A bound written as `mp cost f ≤ C := proof` before `mp def f`, linear
in `f`'s word parameters and array lengths, becomes the interface's charge at the arguments, and a
call is charged the smaller of the two. The interface bounds stack bytes the same way.

The kernel's work for a system call is outside the machine model, so each target's cost model
declares it as `costModel.sys`, a trusted bound for each extern symbol that is a function of the call's
event and may have any shape. `read` and `write` cost 4,000 instructions plus 1 per byte the call
moves, and `exit` costs 4,000, because the process the kernel tears down has a size fixed by the
image. A symbol without a declared bound is unbounded, and the backends accept only the three
symbols above. The machine's work is its instructions plus the declared cost of the system calls
it has made, and `SoundFor` bounds the work of reactor step `k` by `p.stepCost k oracle t.costModel` plus
the declared cost of the calls that step makes.

A bound on each reactor step does not stop a peer that sends one byte per `read` from buying a
whole buffer's work per byte. `Program.Amplification p costModel A C` bounds the work of a run, the
program's own steps plus the kernel's declared cost of its calls, by `A` per byte its extern calls
move plus `C` per call, and it requires every extern called to have a declared bound. So a program
whose system calls make the kernel do more than a constant per call and per byte moved cannot meet
it. `Program.amplification_of_potential` proves it from a potential on the root that pays for each
step's own steps beyond what its bytes and calls pay, together with a bound on the kernel's cost of
one call. The HTTP server's bound of 10,000 steps per byte and 10,000 per call is stated but not
proved, and tests check it after every step of four runs.

A caller's bound can charge its callees without reading their terms. A cost summary `σ` maps a
call's site name to a charge, which is a function of the callee's parameter types and so of its
size arguments, and `Exp.costSum costModel σ hb e` is the static cost with each summarised call charged
that number in place of its body's cost. When every summarised call stays within its charge, which
a callee's cost contract shows, `Exp.exec_steps_le_costSum` bounds every run of `e` that meets
its obligations by `e.costSum costModel σ`. The proof of a caller's bound therefore needs only the
statements of its callees' contracts, so an edit of a callee's body that keeps its contract does
not rebuild the modules that prove its callers' bounds.

Theorems about the source hold for every cost model and every frame model. Each target supplies
its own `costModel` and `frameModel`, which turn steps into machine instructions and frames into bytes. For the
stack, a theorem shows that the compiled code stays within the source bound for every `frameModel`. The
source bound charges a frame its scratch slots and its small binders, while the compiled code also
keeps values in registers. The compiler therefore computes a second, smaller bound from the
selected code and asks the kernel for exactly that much stack, and a theorem shows that the
machine stays within it and that it is at most the source bound. For instructions, the compiler
checks each program's selected code against the target's `costModel` and refuses a program that exceeds
it, as described in [compiler.md](compiler.md).

Each weight of `X64.costModel` and `A64.costModel` is the most machine instructions that the selected code of its
construct takes, in every register-allocation setting the compiler offers. Allocation off is the
dearest: every value is then in memory, and one load or store of a data block takes 6 or 7
instructions. The weights fitted from the test programs carry a margin of 10%. They pay for the
following, as x64 / arm64 instruction counts before the margin:

| weight | x64 / arm64 | pays for |
|---|---:|---|
| `word` | 32 / 29 | one iteration of the loop that fills or copies a value of 64 bytes or more, 8 bytes per iteration; a straight copy of a word takes at most 14 |
| `iter` | 64 / 59 | a loop's counter step, back jump, counter test, the counter's copy into its variable and the condition's flag and branches, counter and flag in memory |
| `loop` | 14 / 11 | entering a loop: the accumulator and counter set-up and the first test |
| `prim` | 32 / 32 | a primitive, up to two operands read through references (two loads each) |
| `div` | 41 / 33 | a division or remainder with operands as for `prim`; x64's remainder sequence, with its guard against a zero divisor, is 10 instructions, arm64's 2 |
| `mem`, `place` | 25 / 24, 4 / 4 | a read, assignment, `put`, `take` or guard, and each place selector |
| `ref` | 36 / 35 | a borrow or a reference argument: the place's address and its store |
| `call` | 13 / 16 | a call's sequence beyond the words and references it passes |
| `ext` | 16 / 17 | an extern call: argument loads, the system call and the result's store |
| `ite` | 10 / 9 | the condition's load and branch and the join jump |
| `ctor` | 12 / 8 | the tag and payload stores of a constructor that leaves a loop early |
| `atom`, `let_` | 4 / 4, 3 / 2 | an atom beyond its words; a `let` beginning a reactor step pays the step loop's test |
| `match_` | 0 / 0 | its tag test and branch are paid by the words of the scrutinee it copies |

`word` and `iter` are exact counts of fixed instruction sequences and carry no margin. The cost of
a primitive depends on where its operands are: 4 instructions with both in registers, 32 through
references with allocation off, and the weight is the latter.

## Three kinds of statement

The first kind is computed and proved automatically for every term. The cost, the stack bound
and the footprint are computed from syntax. An instrumented semantics follows the path a run
actually takes and counts its steps, and `Exp.exec_sound` shows that the steps are at most the
cost on every run.

The second kind relates the resources of the operations of an interface, such as a bound on the
cost of `alloc` in terms of the arena's size. These relations are not built. An interface states
only contracts, and a module's hypotheses on its parameters are checked at each instance by
`decide`.

The third kind is a specification of one program, stated as a contract or an invariant over the
state, and proved like any other contract. An allocator's contract can say how many cells are in
use before and after an operation, and a program's root invariant can relate the cells in use to
the capacity of the arena. Such an invariant is what discharges the obligation of each allocation
that must not fail. A function whose signature has no `&mut p` cannot change `p`, so its
contract need not mention it.

## Reports

For a closed program, the command `#mp_report` prints the evaluated figures: the bytes of the
root, the footprint, the entry function's data block, the stack bound and the instructions allowed per
reactor step on each target, and the size of the compiled image. The stack bound is also written
into the image, as the stack size the program asks the kernel for.

## Planned

The design also calls for statements about the step counter of a run, such as a time bound that
depends on the length of the input, and for amortised bounds with a potential function. Neither
is built. See [../open-claims.md](../open-claims.md).

## Where this lives

| item | location |
|---|---|
| `CostModel`, `Exp.cost`, `Exp.exec`, `Exp.exec_sound` | Millipede/Core/Cost.lean |
| `FrameModel`, `Exp.stackBytes`, `Exp.ownData`, `Exp.stackOwn`, `Exp.footprint` | Millipede/Core/Stack.lean |
| `Exp.CostWithin`, `Exp.costSum`, `Exp.exec_steps_le_costSum` | Millipede/Core/CostContract.lean, Millipede/Core/CostSum.lean |
| `Program.stackOwn`, `Program.mainData`, `Program.footprint`, `Program.stepCost` | Millipede/Core/Program.lean |
| the machine's stack within the image's request, `ModuleStack.Statement` (open) | Millipede/Top/ModuleBounds.lean |
| `#mp_report` | Millipede/Meta/Report.lean |
| figures for the example programs | [../measurements.md](../measurements.md) |
