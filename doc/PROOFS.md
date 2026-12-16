# The proofs of the Millipede compiler

This document is a guide to the proofs that the Millipede compiler and linker are correct. It
explains what the headline theorem says, what it rests on, how the proofs of the passes fit together
and which statements are still open. It follows the argument and leaves out most lemmas, and it
names the file that holds each step.

Millipede is an experiment with three hypotheses, set out in `doc/agents/DESIGN.md`. The proofs
described here test the second one, that a verified implementation can ensure that a program is
compiled as written, down to the bytes of the executable. The elaborator's proofs bear on the third,
that embedding the language in a proof assistant makes proofs about programs practical. Every
theorem named below is in the library and checked by Lean's kernel, and every open statement is a
definition of type `Prop` without a proof, listed in `doc/claims/` with what blocks it.

A program is written in Lean with the command `mp def`, which builds for each function a term of
Core, Millipede's own term language, whose meaning `Core.Exp.eval` gives. The compiler takes one
module of Core functions at a time through the following stages:

```
Core ──checks──▶ Core ──inline──▶ Core ──lower──▶ Flat ──linearize──▶ Lin
  ──branch, allocate──▶ Lin over registers ──select──▶ instructions ──assemble──▶ object
```

Flat has untyped words in numbered frame slots, byte memory and structured control, and Lin has the
same words and memory with labels and jumps. Each level has a semantics, and each pass is proved
against the semantics of its source and its target. The linker joins the objects of a program with a
small entry routine, the reactor's code, into an executable.

## The headline theorem

The headline theorem is `Millipede.Link.Headline.Statement` in `Millipede/Link/Headline.lean`. It
takes a target and says that for every program the target compiles and links, the executable behaves
as the program does. A target, `Target` in `Millipede/Backend/Toolchain.lean`, is a pair of the
compiler's toolchain and a machine model, and `X64.linux` in `Millipede/Target/X64/Toolchain.lean`
is the target of x86-64 Linux.

The statement quantifies over a program's source meanings, its compiled units, its entry, the build
the linker gives, an oracle, a configuration of the loader, the state the loader gives and the
source reactor's first state. When these meet `Headline.Assumptions`, the machine's run has the four
properties that `Headline.Holds` lists:

- the machine never gets stuck, so it never faults, never meets bytes it cannot decode and never
  makes a system call the model does not support;
- every finite prefix of the machine's trace of events is a prefix of the source reactor's trace,
  and the other way round;
- at every state the machine reaches, its stack pointer lies within the stack bound below the top of
  the stack;
- a source run of `n` reactor steps is matched by a machine run of at most `n` times the step bound
  in instructions, with the same trace.

The stack bound and the step bound are numbers that `linkUnits` computes from the declarations of
`init` and `step` and from the reactor's own code. The last two properties hold when the build gives
such a bound, which it does when those declarations bound their stack and cost.

`Headline.Assumptions` holds the following facts about one run:

- the program's modules are compiled one at a time, as `Separate` says;
- `linkUnits` links their units into the build;
- the reactor's first state is the one the type of the program's root gives;
- the source meets `SourceObligations`, the obligations of its functions and its invariant;
- the target's loader model loads the executable;
- the loader's stack region holds the stack bound.

The assumptions say nothing about the passes of the compiler, so a theorem that proves
`Headline.Statement` proves the compiler correct for every program that meets them.

### Events, the oracle and the source reactor

A program reaches the world only through extern calls, which are system calls and calls of C
functions. An event, `Event` in `Millipede/Core/World.lean`, records one extern call: what is
called, its argument words, the bytes it reads, and the answer, which is a result word and the bytes
it writes. A world is the list of events so far, and an oracle answers each call given the world
before it. Every semantics in the library is built for one oracle, and the headline holds for every
oracle, so it says nothing about what the kernel or a C function actually answers.

The source side of the headline is the reactor, `Reactor.semantics` in
`Millipede/Link/Program.lean`. A program holds one value, the root, which starts as the value whose
bytes are all zero. The reactor calls `init` on the root once and then `step` again and again, and
each of its steps is one whole call, given by the Core meanings of the program's functions. A step
emits the events of its call up to and including the first that ends the process, which
`Reactor.cutAtExit` finds, and after such an event the reactor has ended.

The machine side is the target's machine model run from the state its loader model gives. For x86-64
Linux the semantics is `X64.link.semantics`, whose step is one step of `X64.step` and whose events
are the ones a step appends to the machine's world. The machine starts at `X64.startState`, with
`rip` at the entry, `rsp` at the top of the stack and every other register and flag undefined.

### What it means to simulate the reactor

A forward simulation, `Sim.ForwardSim` in `Millipede/Link/Simulation.lean`, relates the states of
two semantics by a relation `Match`. Each source step from a matched pair is answered by a run of
the target that emits the same events and ends in a matched pair, and the target takes at least one
step or a well-founded index decreases, so the target cannot stall while the source runs on.

The machine simulates the reactor when such a simulation exists and starts matched, which is what
`BoundedSim` in `Millipede/Link/Compose.lean` says, together with the bounds. Each reactor step is
answered within the step bound, and the stack pointer stays within the stack bound at every matched
state and along every answer.

A simulation in one direction gives the four properties in both directions because the machine is
deterministic, `LinkTarget.semantics_deterministic`, and the source reactor never gets stuck,
`SourceObligations.safe`. `ForwardSim.catchUp` shows that whatever a deterministic target has done,
the source can run far enough for the target to reach a matched state by going on. From it,
`ForwardSim.safe` proves that the machine never gets stuck, `ForwardSim.prefixTraces_iff` that the
prefixes of the traces agree, `ForwardSim.BoundedBy.costRun` the step bound and
`ForwardSim.KeepsAlong.holds` the stack bound. `Compose.holds` joins these into the four
properties of `Headline.Holds` for one run whose machine is deterministic and simulates the
reactor, `BoundedSim`.

### What the composition needs of a target

The composition of the link is stated once, over a `LinkTarget` of `Link/Target.lean`, for every
target of Linux. A `LinkTarget` extends the `Backend.SelTarget` that `Backend.select_correct` is
proved for, so the machine, its step function, its registers and its `Realises` are the selector's,
and it adds the link's data: the `TextLayout` of its objects, the reactor's instructions
`reactorInstrs`, the bytes of stack `stubStack` and instructions `stubSteps` of the reactor's own
frame, and how the loader starts the machine, `loadEnv` and `start`. `LinkTarget.toolchain`,
`LinkTarget.machineModel` and `LinkTarget.target` derive from it.

`LinkTarget.Facts` is the proof a target gives: selection correctness `SelectCorrect`, that an
ended process takes no step and a step adds at most one event that ends the process when Linux's
`exit` does in `stepEvents`, the loaded machine bounds `loadEnv_*`, that a run keeps the code
placed by `codeKept`, the assembler and linker facts `offset_zero`, `relocs` and `patch_eq`, and
that function alignment is positive, divides the page size and is a multiple of the target's code
alignment by `fnAlign_pos`, `fnAlign_dvd_page` and `codeAlign_dvd`. The link places code at
aligned addresses for every target, because `placeFns` aligns each function's offset, `placeRun`
aligns each section, and the loader refuses a bias that is not page aligned by `FnAt.aligned` and
`Elf.load_bias_aligned`. Every theorem of `Link/` from `flat_realises` to `programBuilt` is stated
for a `LinkTarget` and takes `Facts`. What stays per target is the run of the reactor's own
instructions and the facts. x86-64 has `Target/X64/ReactorRun.lean`, which proves `X64.reactorRun :
ReactorRun X64.link`, and `Target/X64/LinkFacts.lean`, which proves `X64.link_facts :
X64.link.Facts`. AArch64 has `Target/A64/ReactorRun.lean`, which proves `A64.reactorRun :
ReactorRun A64.link`, and `Target/A64/LinkFacts.lean`, which proves `A64.link_facts :
A64.link.Facts`. RISC-V 64 has `Target/RV64/ReactorRun.lean`, which proves `RV64.reactorRun :
ReactorRun RV64.link`, and `Target/RV64/LinkFacts.lean`, which proves `RV64.link_facts :
RV64.link.Facts`. Each target's `link` is defined in its `Toolchain.lean`, and its `linuxToolchain`
and `linux` are its `toolchain` and `target`.

### The theorems for the three Linux targets

`Link.Compose.link_headline` in `Millipede/Link/Built.lean` proves `Headline.Statement L.target`
for a `LinkTarget` `L` from `L.Facts` and a proof that the machine simulates the reactor given
`ReactorCode.Holds L`. `Link.Compose.x64_headline` in `Millipede/Target/X64/ReactorRun.lean` is
its instance, `Headline.Statement X64.linux`, `Link.Compose.a64_headline` in
`Millipede/Target/A64/ReactorRun.lean` is `Headline.Statement A64.linux`, and
`Link.Compose.rv64_headline` in `Millipede/Target/RV64/ReactorRun.lean` is
`Headline.Statement RV64.linux`, each with no hypothesis. The last two depend on the axioms that `bv_decide` adds for the encoding lemmas of
their targets, which `Tests/Axioms.lean` lists in full. The proof is the following chain:

```
L.Facts
   │  reactorCode_holds                  (Link/Built.lean)
   ▼
ReactorCode.Holds L      the reactor's code and the code of init and step are placed and realise
   │  reactorSim                         (Link/Reactor.lean, from ReactorRun L)
   ▼
ReactorSim L  +  LinkTarget.semantics_deterministic
   │  Compose.holds                      (Link/Compose.lean)
   ▼
Headline.Holds, for each run          Compose.link_run  (Link/Built.lean)
   │  HeadlineRun.CLinked.of_noC          HeadlineRun.CLinked.of_table, from L.CFacts
   ▼                                      ▼
Headline.Statement L.target           Headline.CStatement L   (Link/CHeadline.lean)
```

A run, `HeadlineRun`, carries the C units it links and the entries its machine holds, and
`HeadlineRun.CLinked` is what the chain needs of that machine. A run without C has it from
`L.Facts`, and a run with C from the table's hypotheses and `L.CFacts`, so one proof gives both
headlines.

`ReactorCode.Holds` says that for every run the headline is about, the build and the loader place
the reactor's own code at the entry, patched to reach `init` and `step`, and that the code of `init`
and `step` realises their Core meanings within their declared stack and cost. To realise a meaning
is to behave at the machine level, under the C convention, as the meaning says. `reactorSim` builds
the simulation from this, and `reactorCode_holds` proves this from the theorems of the passes and
from `programBuilt`, that the link and the loader place each module and the reactor.

That compiled code keeps the cost its declaration states is `Link.FnBuild.coreWithin`, described
in its own section below. That a checked function gives results of
its types is proved by `TypeSound.fn_fits` and `TypeSound.fn_refFree`, which the section on the
checks describes.

`Tests/Axioms.lean` prints the axioms of `Compose.x64_headline`, `Compose.x64_cheadline` and the
main theorems beneath them, and the build fails if the list differs from `propext`,
`Classical.choice` and `Quot.sound`. It prints those of the AArch64 and RISC-V 64 headlines too,
which also rest on the axioms `bv_decide` adds for the lemmas on the encodings of their
instructions, twelve for AArch64.

## The trusted base

The headline is a theorem about models, so what it guarantees for a real run depends on the models
being faithful. The trusted base is the following list, and nothing outside it is assumed without
proof:

- Lean's kernel, which checks every proof, and the three axioms of Lean's standard library;
- Lean's compiler, which runs the compiler, since the theorem is about the function
  `Driver.compileUnit` and the build runs its compiled code;
- the machine model of the target;
- the model of the operating system's system calls;
- the loader model of the object format;
- the declared contracts, costs and stacks of the C functions a program calls.

The theorems about a program's traces add one assumption of their own, that the oracle answers as
the contracts of the program's externs say, and the guarantee of the label check trusts the labels
of a function that releases a secret.

The x86-64 machine model is `Millipede/Target/X64/Sem.lean`. One step fetches the bytes at `rip`
from executable memory, decodes one instruction of the subset and executes it. A step is stuck when
the bytes are not executable or not an instruction of the subset, when an access leaves the
accessible memory, when an instruction reads an undefined register or flag, and on a division by
zero. A register or flag is undefined where the processor leaves it unspecified or the model does
not track it, so code that never gets stuck never depends on such a value. The AArch64 and RISC-V
models in `Target/A64/Sem.lean` and `Target/RV64/Sem.lean` follow the same rules.

A system call is one step of the machine. On x86-64 Linux the step reads the buffers that
`SyscallSpec.linux` of `Millipede/Compile/Syscall.lean` names for the call's number, asks the
oracle, writes the answer's bytes and appends one event, as `X64.linuxSyscall` of
`Target/X64/Syscall.lean` defines it. Every level of the compiler names a system call by its x86-64
Linux number, so a trace means the same on every target, and the AArch64 and RISC-V models record
the event under that number. On Windows the model of kernel32's entry points is `X64.windowsStep` in
`Target/X64/Windows.lean`, and on macOS the model of libSystem's is `A64.macosStep` in
`Target/A64/Macos.lean`.

The loader model of an object format gives the state a process starts in. For ELF it is in
`Millipede/Object/ElfLoad.lean`, which maps each loadable segment at its address plus the load bias
with the permissions its program header gives, and checks the stack the configuration asks for.

A call of a C function is one step of the machine model, which makes one extern call against the
oracle. It rests on the trusted assumption of `DECISIONS.md` 31, that the function returns, keeps
the callee-saved registers, writes only the memory its signature passes and stays within its
declared cost and stack, and `cCallMeaning` of `Compile/CCall.lean` is what such a
call does. The assumption is stated once for every target as `ProgramCode.CFn` of
`Link/Realise.lean`: the machine's environment marks the address of the function's symbol as the
entry of a C function made from its signature by `LinkTarget.cMade` and `cCall`, its call realises
Core's extern call of it up to the bytes above a narrow result as `Lower.RealisesC`, and its stack
holds its return address. `Pending.CCall.Statement` is the claim that the model's call agrees with
Core's. It is proved by `Lower.Sim.cCallMeaning_realises` of `Compile/CCallProof.lean`, which
follows the parameters one at a time over references, slices of any element, the hidden result
pointer and results of one or two words, and for each target by `Compose.x64_ccall`,
`Compose.a64_ccall` and `Compose.rv64_ccall` through `Pending.CCall.of_table`, so that
`CFn.of_claim` leaves the table of C entries, the trusted loader's, as the only assumption;
`Tests/CCallRealises.lean` evaluates its conclusion on calls with a hidden result pointer, an
exclusive reference, a byte slice and a result wider than its type. The cost and stack
of a C function are what its `mp extern c` declaration says with its `cost` and `stack` clauses,
and they are trusted too: the ledger lists them. The x86-64 machine
environment of a loaded program, `X64.machEnv`, has no entries of C functions; `X64.withC` gives one
the entries of the C functions a program links, and `LinkTarget.semanticsC` is the machine with
them. A C function is an external symbol, as the design has it: Millipede's linker never parses or
relocates a C compiler's objects, and the system linker, as in `scripts/test-abi.sh`, combines
the objects, a step the ledger lists as trusted. The theorem sees C through a table of addresses
supplied from outside and two hypotheses, that the machine holds `CEntry.ofSig` of each function
there as `cEntries` at the build's addresses `Build.cAddress`, and takes conformance to the C
convention, `DECISIONS.md` 31, as the machine model's one step. That the addresses are apart from
Millipede's code is a check of the link, `Build.cAddress_apart`. A C function is either an object
the linker places or given with its address, `LinkOptions.cSymbols`, which the resolution starts
from as an export. This keeps the verified linker to Millipede's own objects, and C code is
trusted anyway.
`Headline.CStatement` is the headline under them, proved for x86-64, AArch64 and RISC-V 64 by
`Compose.x64_cheadline`, `Compose.a64_cheadline` and `Compose.rv64_cheadline`.
`Steps.noC` shows that a program linked from Millipede units alone calls no C, and
`Steps.cDefined` is the fact with C units among the linked ones.
`Tests/CLink.lean` runs a program that calls C on the machine model, with a stand-in object placed
by `linkUnits` for the system linker's C object.

The meaning of a call of C, `cCallMeaning`, and the entry it is made from, `CEntry.ofSig`, are the
same for every target. A target adds a machine step that calls an entry of its environment, with
its own argument and result registers; `SelTarget.cCall`, which finds the entry at an address and
gives it `cCallMeaning`; the pattern `ccall_step` of its selector; `LinkTarget.cMade`, which says
that the entry at an address is `CEntry.ofSig` of a symbol and a signature; and the two facts
`cCall_appends` and `cCall_keepsRegions` of `LinkTarget.Facts`, which `cCallMeaning_outcome`
proves. x86-64's are `X64.callC`, `X64.target` and `X64.link`, and those of AArch64 and RISC-V 64 are
`A64.callC` and `RV64.callC`, with `A64.target`, `RV64.target`, `A64.link` and `RV64.link`.

AArch64 and RISC-V 64 call C in one step, a `bl` or a `jal ra` to the address of an entry of
`Backend.MachEnv.cEntries`. The step passes the argument words in `x0` to `x7` or `a0` to `a7` and
then from `sp` up, asks `cCallMeaning` of the entry on the machine's memory, and returns to the
next instruction with the result words in `x0` and `x1` or `a0` and `a1`. It clobbers the
caller-saved registers, `x0` to `x18`, `x30` and the flags or `ra`, `t0` to `t6` and `a0` to `a7`,
and keeps `sp`, `x19` to `x29` or `s0` to `s11`. `A64.ccall_step` and `RV64.ccall_step`
prove that the selector's call matches it, from `SelTarget.cCallMeaning_view` and
`ExitOk.of_cCall` of `Backend/FixedCCall.lean`, which hold for every target whose call keeps no
return address on the stack. The step is one machine step, as `ccall_step` states. A function whose result goes
through a hidden pointer is an entry too. On A64 `callC` takes the pointer from `x8` and the other
words from `x0`, on RV64 from `a0` as the first word, and on both it gives no result word back.
A Millipede function whose result goes through a hidden pointer takes its words in the same
registers, because the register convention gives the argument registers of each kind,
`RegConv.argRegs`, from `hiddenArgs`: `x8` and then `x0` to `x7` on A64, `a0` to `a7` on RV64,
and none on x86-64, where the kind changes no register. `SelTarget.ArgsAt`, `EntryOk`, `Realises`
and `RealisesWithin` take the kind. A Lin function records its own kind in `hiddenResult` and lists,
in `hiddenCalls`, the symbols it calls at such a signature, C or Millipede; `lower` computes both
through `Lower.hiddenCalls`, and Linearize and the backend keep them. The entry pattern and the
allocator's hints read the function's own kind. For a listed callee the selector emits
`selectCallHidden`, which moves the words to those registers and the stack and calls, refusing a
destination live after the call. `SelTarget.hcall_runs` and the hidden case of `call_pattern` prove
it from the law `hccall_step` for a C entry, which `A64.hccall_step` and `RV64.hccall_step` prove
with `ExitOk.of_cCallHidden`, and from `call_runs` at the hidden kind for a Millipede callee. The
premise `CalleesRealise.hiddenAt` asks that the listed callees at C entries be exactly those whose
entry returns through a hidden pointer, and `FnBuild.calleesWithin` proves it from
`FnFacts.externs` and the fact `cHidden_made` of `LinkTarget.Facts`. In `Link/`, `CodeSite` carries
the kind, which `ProgramCode.site` takes from the symbol's declared signature. What the models
trust beyond `DECISIONS.md` 31 is that compiled C keeps each convention. `scripts/test-abi.sh` checks it in both directions against gcc on x86-64 and AArch64 and clang on
RISC-V, including 64-bit sign-extension checks for 32-bit scalars on RISC-V, and
`Tests/CCallTargets.lean` runs a selected call on each model.

`bv_decide` is allowed only for lemmas about instruction encodings, and only the AArch64 and RISC-V
encoders use it, in their `RoundTrip.lean` and `RoundTripReloc.lean`. Their round trips therefore
also rest on the axioms that `bv_decide` adds, which trust Lean's compiler to run its proof checker,
and so do `A64.select_correct` and `RV64.select_correct`, whose proofs that a patched call field
holds the call's encoding use them, and `Compose.a64_headline`, which rests on `A64.select_correct`.
The x86-64 headline does not depend on them.

Tests back each model, and `scripts/gate.sh` runs them. `scripts/test-x64-exec.sh` compares the
x86-64 semantics with the host processor and with `qemu-x86_64` on generated code,
`scripts/test-x64-encode.sh` compares the encoder with `objdump`, `scripts/test-elf.sh` reads the
object files back with `readelf` and `objdump`, and `scripts/test-abi.sh` runs compiled code against
gcc-compiled C in both directions. Each of them also catches bugs seeded into what it checks.

## The composition, one module at a time

The compiler works one module at a time, and the proof has the same shape. Each module is proved to
realise the declarations of its exports, assuming only that the functions it imports realise theirs,
and the link composes the modules in order.

### Realising a meaning on the machine

`Backend.SelTarget.Realises` in `Backend/SelTarget.lean` is the basic statement about a piece of
machine code. It says that the code at an address realises a meaning using some bytes of stack.
From every entry state under the C convention, `EntryOk`, in which the code is placed and no byte is
undefined, and for every outcome the meaning gives, the machine runs to one of two ends:

- `ExitOk`, a return to the return address with the stack pointer popped, the frame pointer and
  the callee-saved registers as at entry, the result words in the result registers, the outcome's events, and every byte
  outside the call's stack as the outcome says, except bytes the caller hides, which keep their
  values;
- `ExitedEarly`, the end of the process at an `exit` system call, after a prefix of the
  outcome's events.

In both cases `SpWithin` holds, so the stack pointer never goes below the bytes of stack the
statement allows.

The meaning reads memory as Lin sees it, with the call's own stack hidden, so the caller's memory
says nothing about the callee's frame and the theorem holds for every placement of the stack.

`RealisesCore` in `Millipede/Link/CoreChain.lean` lifts this to a Core meaning. It says that from
every such entry whose words and memory represent Core argument values, as `Lower.callView` reads
them, when the Core function gives back a result, the machine returns with an outcome that
represents the result, or ends the process on the way. A value is represented in memory by its
encoding, `Core.Ty.encode`, a reference by the address of its target's encoding, and a slice by an
address and a length. `Core.Layout.roundTrip` in `Core/LayoutProofs.lean` proves that an encoding
takes exactly its type's size and decodes back to the value.

### The canonical call environment

A compiled function calls other functions by symbol, and its Flat and Lin meanings take the meaning
of each call from a call environment. The composition needs one environment that the machine code of
every callee realises and that realises every callee's Core meaning, and `canonicalCalls` in
`Millipede/Link/Canonical.lean` is that environment. For a call of a symbol it reads the Core
arguments back from the words and memory, runs the symbol's Core meaning, and builds the outcome the
Core result determines, with the final values of exclusive references and slices and the result
written where they go and nothing else changed.

Two theorems of `Millipede/Link/CanonicalRealise.lean` connect the environment to both sides of a
call. `canonical_realises` is the caller's side, that the canonical environment realises the Core
meaning of every callee whose results are representable, as `Lower.Statement` assumes of a
function's callees, and it rests on `canonical_represents`. `realisesCore_canonical` is the callee's
side, that code which realises a Core meaning also realises the canonical meaning of its symbol, as
selection assumes of a callee. It rests on `represents_agree` in `Millipede/Link/Determined.lean`,
which shows that every outcome representing one Core result holds the same bytes everywhere a caller
can see, so the machine's outcome and the canonical one agree there.

### One function

A `ProgramCode` in `Millipede/Link/Realise.lean` is the setting of the theorems of a program's
modules: the machine, the placed code, and for each symbol its address, stack, cost, signature and
Core meaning. `ProgramCode.Realises` says what it is for a symbol to realise its declaration, and
lists seven facts:

- its code realises its canonical meaning within its stack and its cost;
- no C entry sits at its address;
- its stack holds at least its return address;
- its Core meaning gives back what fits its signature;
- its Core meaning only appends events;
- its Core meaning gives back no reference when passed none;
- when it declares a cost in the sizes of its arguments, its code realises its canonical meaning,
  narrowed to calls within any static bounds, within the most that cost gives at them.

A symbol a function's code calls is a `ProgramCode.Callee`: a symbol that realises its declaration,
or a C function, `ProgramCode.CFn`. The program's call environment, `ProgramCode.calls`, gives a
symbol at the entry of a C function what the machine's call of the entry means, and any other
symbol its canonical meaning, by `calls_of_noC`.

`FnBuild` records what the build gives for one function: its source, its form after the inliner,
after `lower` and after register allocation, its address, its declaration, and the facts that tie
them to the program's placement. `FnBuild.realises` proves that the function realises its
declaration when every function its body calls realises its own, and each C function it calls,
which its code may call too, is the program's by `FnFacts.externs`. It joins the passes of one
function as the following picture shows:

```
Core f ──Inline.statement──▶ Core f′ ──Lower.statement──▶ Flat ──Linearize.correct──▶ Lin
       ──Backend.runFn_sound──▶ Lin over registers ──SelectCorrect──▶ machine code

flat_realises        = Linearize.correct + Backend.runFn_sound + SelectCorrect    (Link/Compose.lean)
core_realises        = Lower.statement + flat_realises                            (Link/CoreChain.lean)
core_realises_within = core_realises + SelectCorrectWithin + Lin.tickSpan
                       + Lin.callBound                                            (Link/CostSteps.lean)
FnBuild.coreWithin   = core_realises_within + the declared cost                   (Link/Realise.lean)
FnBuild.realises     = Inline.statement + FnBuild.coreWithin + realisesCore_canonical
                       + TypeSound.fn_fits, fn_refFree                            (Link/Realise.lean)
```

`flat_realises` proves that the machine code of a compiled Flat function realises its Flat meaning
when its callees realise theirs. `core_realises` adds `lower` and proves `RealisesCore` for the
function after the inliner. Lower's view of memory is the caller's, in which nothing covers the
stack below the caller, and Flat runs on that memory with the bytes of the callee's data block taken
from the machine, so the two memories agree everywhere the caller's memory covers.
`FnBuild.realises` then relates the function after the inliner to its source by `Inline.statement`,
turns the realisation into one of the canonical meaning, with the cost bound of
`FnBuild.coreWithin`, and takes what fits its signature and no reference from
`TypeSound.fn_fits` and `TypeSound.fn_refFree`. `MeaningFits.representable` of `Link/Fits.lean`
turns what fits into the representable results `canonical_realises` asks of a callee.

### One module

`UnitBuild` is the build of one module: its compile, its functions in order as `FnBuild`s, and the
fact that the body of each function calls only a function before it or a declaration the module is
compiled against, and its code only those or the C functions its term names. `UnitBuild.realises` proves that every function of the
module realises its declaration when the declarations the module is compiled against are realised.
Its proof is `realise_parts` of `Millipede/Link/Modules.lean`, an induction over the module's
functions in which each function's premises are discharged by the functions before it and by the
imports. `unitBuilt` of `Millipede/Link/UnitBuilt.lean` proves that the compile of a concrete module
whose functions have distinct names gives its `UnitBuild`, in a setting that places the module as
`UnitPlaced` says, gives its symbols their meanings, and gives each C function the unit calls the
stack `Driver.cStack`, the return address that `Driver.bounds` charges for a callee with no
declaration; a C function that declares its stack has one, `Driver.cDecl`, among the declarations
the module is compiled against, and its stack is `Driver.cStack` and the declared bytes. It reads
the compile one
function at a time: `Compiled.at_` finds each function's stages at its position, because the
inliner, `lower` and the backend keep the order and the names of the functions, and `fnBuild_at`
builds its `FnBuild` from them and from what the compile checked. Three checks of the compile carry
facts that would otherwise need a proof about `lower`: the code calls only what the term calls, a
body an import publishes calls only declared functions, and each data block's alignment divides 16.
`UnitBuild.fnFacts` gives each function what the compile checked, namely that it passes the
checks again after the inliner, that each C function it calls is the program's, which
`UnitLinked.externs` gives, and that the model of each of its system calls agrees with Core's, by
`Driver.linuxAgrees_sound` of `Link/Compiled.lean`. The link of a program of Millipede modules
gives `UnitLinked.externs` vacuously, because no unit calls C.

### The program

`Separate` in `Millipede/Link/Program.lean` describes a program compiled one module at a time, in
which each module is compiled by `Driver.compileUnit` against declarations of earlier units only,
and each instance of a generic function by `Driver.compileInstance` in the earlier unit of its
generic function, as `CompileStep.Compiles` says, and the source meanings are extended by the
module's or the instance's functions. Nothing in it joins the bodies of several modules.
`StepFacts` in `Millipede/Link/StepFacts.lean` says what both kinds of compile give the link. `Separate.steps` in `Millipede/Link/Steps.lean` lists the compiles in link order.
When the units declare distinct symbols, which `linkUnits` checks, it also shows that each
function's symbol means the function in the meanings of the whole program.

`realise_steps` in `Millipede/Link/Built.lean` proves that every function of every compile that is
not generic realises its declaration, by induction on a compile's position in link order:

```
module 1  ──UnitBuild.realises──▶  exports of module 1 realised
                                        │  discharge the imports of later modules
module 2  ──UnitBuild.realises──▶  exports of module 2 realised
   ⋮                                    │
module n  ──UnitBuild.realises──▶  exports of module n realised, init and step among them
```

The declarations a compile imports are exports of earlier units, whose functions realise their
declarations by the induction hypothesis, and `unitBuilt` gives the `UnitBuild` of each compile. `ProgramBuilt.entryCode` then gives the code of `init` and `step` that `ReactorCode`
asks for, and `reactorCode_holds` assembles the rest from `programBuilt`.

The instances of generic functions are compiles like the modules', so the headline covers them.
`Driver.withInstances` places the instances of one generic module in an order in which each follows
the instances it calls, as `Separate` asks. A compiled instance calls its callees under their
instance symbols, and `Core.Fn.meaning_renameCalls` proves that renaming the calls of a body keeps
its meaning in the environment that looks up the renamed symbols. `Driver.compileInstance_ok` proves
that a compiled instance has the symbol and signature its declaration gives, and the compile checks
the declaration computed from the instance's code against the generic one, so no claim states the
cost of an instance. The generic declaration states more stack and cost than the code needs, and
`RealisesCoreAt.mono_cost` and `SelTarget.RealisesWithin.mono_need` carry a realisation to the
larger bounds. A module's compile in `Separate` must be `CompileStep.separable`, so a module that
defines both generic functions and others, or calls an instance at an argument that is still a
placeholder, is outside the theorem.

### Why the proofs are modular

Each step of this composition assumes only facts about the symbols it calls and concludes the same
fact about its own symbol. A function's theorem reads no callee's body except the bodies of the
`inline` functions it calls, which their declarations publish, and a module's theorem never reads an
importer. The canonical environment means that no theorem quantifies over the code of other modules.

### The source side

The headline assumes of the source only `SourceObligations` in `Millipede/Link/Headline.lean`. It
says that each function of each module realises its spec against the specs of the functions its body
calls, as `Sources` and `FnsRealize` build them by the same fold over modules as `Separate`, and
that `init` establishes an invariant of the root that `step` preserves. `Core.Fn.Realizes` in
`Millipede/Core/Contract.lean` is the statement that a function's meaning meets its own spec in
every environment that meets its callees' specs, and `Core.Fn.realizes_of` gives it from `Fn.Safe`,
`Fn.Satisfies` and `Fn.Typed`. `SourceObligations.safe` proves from these that the source reactor
never gets stuck under any oracle.

`mp def` proves `Fn.Safe` and `Fn.Satisfies` of each function, as the next section describes, and
when `init` and `step` have normal forms, `mp program` states that `init` establishes the invariant
and `step` preserves it. `mp def` does not prove `Fn.Typed`, and no theorem yet assembles a
program's `SourceObligations` from what the commands prove. `Tests/NonVacuous.lean` proves them by
hand for the program `bumper`, whose `step` calls a function of its own module and sees it only
through its spec.

## The elaborator's proofs

A Millipede function exists in Lean in two forms. `mp def f` builds the Core term `f.core`, a value
of an inductive type that the compiler translates, and the normal form `f`, an ordinary Lean
function into `Option` that gives `none` where an obligation fails. Proofs about programs are about
normal forms. The commands are in `Millipede/Meta/Command.lean`.

### The agreement of the two forms

`f.Agrees` says what it is for a Core meaning to agree with the normal form: wherever `f` gives a
result on some arguments, the meaning gives the encoding of that result on the encodings of the
arguments and leaves the world as it was. `f.DenoteEq` says that the meaning of `f.core` agrees with
`f` in every environment in which each callee `g` agrees with its own normal form, `g.Agrees`. `mp
def` proves it as `f.denote_eq` and reports an error when it cannot.

`mp def` proves it through the body's typed term, which it writes next to the Core term, in
`Millipede/Meta/Translate.lean`. Typed terms cover straight-line code over scalars, structures with
or without ghost data, refinements, enums and `Result`, `if`s, `match`es, loops, reference
parameters, slices, cursors and their parameters, calls of functions, of instances of generic
functions and of externs that take one argument by reference, or several places without elements,
and the bodies of generic functions, whose terms take the types and sizes, each type's `Data` and
what they fit as parameters. A body that no typed term covers has no normal form, and `mp def`
refuses it. The term's erasure is `f.core` and the partial evaluation of its denotation is the
normal form, both by definition, and `Typed.Exp.agrees` of
`Millipede/Translate/Sound.lean`, proved once by induction on typed terms, is `f.denote_eq` at the
term. It reads each callee only through the premise `g.Agrees`, and it proves a loop by
`Loop.eval_agrees`. A `match` is a chain of arms, one per constructor in the order of their tags,
whose denotation is a Lean `match` that `Ctor.split` relates to Core's choice of arm. The denotation of an effectful body threads the world and makes each call of
the world with `Effect.call`, which `Effect.call_some` relates to Core's call, and
`Typed.Exp.agreesFx` is its `f.denote_eq`. `Loop.eval_agrees` of `Millipede/Meta/Loop.lean` proves
a loop by induction on the number of iterations, given that each iteration of the normal form
agrees with one of the Core loop. The normal form of a loop, `Loop.run`, mirrors the Core loop step
for step, including the test of its static bound.

### Contracts and safety

`f.coreSpec` is the function's spec over Core values: its signature, its precondition, and a
postcondition that says the result is the normal form's wherever there is one, together with the
`ensures` clause. `f.SafeGoal` is `Core.Fn.Safe` of `f.core` against the specs of its callees, and
`f.Contract` is `Core.Fn.Satisfies`. `mp def` proves `f.spec`, a Hoare triple about the normal form,
with `vcgen` and `grind`, and from it and `f.denote_eq` proves `f.safe` and `f.contract`.

Each callee's spec gives the agreement that `f.denote_eq` needs. The postcondition of `g.coreSpec`
says that a call gives the normal form's result, and `g.pre_of_isSome` says that where the normal
form `g` gives a result its precondition held, because the normal form of a function with a
`requires` clause tests it first. A caller therefore cites a callee only through its contract,
whether the callee is in the same module or imported.

The interval analysis of `Millipede/Core/Interval.lean` gives each
variable a range of numbers and proves a function safe when the facts it needs are such ranges. Its
soundness, `Core.Exp.check_sound`, is proved once for every term, and `Core.Fn.safe_of_check` turns
a successful analysis into `Fn.Safe`.

A function that calls an extern has a normal form unless it is generic, and one without a trace
contract gets `ensures True`, so its safety follows from `f.spec` and `f.denote_eq` as any
function's does. The normal form of an effectful function is `f ctx world xs`, over the context of a Core run and
the world. It makes each call with `Effect.call` of `Millipede/Meta/Effect.lean`, which
is Core's own call with its results read as Lean values, so the normal form never reads a callee's
body.

### The seal on bodies

`checkSealed` in `Millipede/Meta/Command.lean` checks each proof that `mp def` or `mp prove` makes
again in the kernel, in an environment where the bodies of the module's other functions are opaque
constants. A proof may cite another function only through the contract theorems `mp` made for it or
through statements that hold by definition with the bodies sealed. Any other route to another
function's body is refused, whether the function is local or imported.

Because of the seal, an edit of a body that keeps the function's contract cannot invalidate a
caller's proof, so the proofs about programs are modular in the same way as the compile. Lean's
module system keeps `f.core`, the normal form's body and every proof private, so such an edit also
leaves the module's public part unchanged and rebuilds no importer.

### Generic functions and costs

The Core statements of a generic function hold for every value of its parameters and are about the
Core term of the instance at those values, so one proof of `f.denote_eq`, `f.safe` and `f.contract`
covers every instance, and a caller cites them at the arguments of the instance it calls. `mp def`
also states `f.CostLe`, that the cost bound inferred from the Core term with each callee's declared
cost is at most the declared `f.cost`, and proves it by `decide` as `f.cost_le`.

### Failure atomicity

A function marked `mp def atomic` returns a `Result`, and its `err` leaves each exclusive parameter
as it was, so a caller's proof of an invariant needs only the `ok` path. `mp def` states the clause
alone as `f.atomic`, proves it first and conjoins it to the postcondition, so a caller's `vcgen`
sees it with no new lemma, and `Atomic.post_and` proves `f.spec` from the `ensures` clause and
`f.atomic`. The check of `Meta/Atomic.lean`, a dataflow pass over the typed body, refuses a write
that may precede an `err` and gives `vcgen` an invariant for each loop. The kernel checks
`f.atomic`, so a wrong check would leave it unproved. An effectful function may be atomic too, and
its clause speaks of memory alone, since an event already made stays made. An exclusive slice gives
back an array of its length, and a caller may lend a cut slice `buf[a...<b]` to an atomic callee and
see the buffer unchanged on failure. A cursor cannot be lent to an atomic function.

### Relations across steps

A guard is a reflexive and transitive relation on a type, declared with `mp guard` as an instance
of `Guarded`, and a structure is guarded field by field, with `frozen` fields related by equality.
A function lent a place of a guarded type publishes `f.keeps`, that the place's final value is
related to its first, and proves it over the normal form by one run of `vcgen` over a triple of
partial correctness, whose loop invariant `Guard.Tracks.holds` relates every carried value to the
lent place. The proof reads a pure callee through `Guard.triple_of_spec`, whose postcondition is
the callee's postcondition and relation, so a later call's precondition may follow from what an
earlier call ensures. An effectful function's `keeps` holds whatever the world answers, and a
generic function's holds for every value of its parameters. A program whose root is guarded
publishes `p.StepKeeps`, proved from `step.keeps`, and `Runs.rel` and `Runs.recall` carry the
relation, and any predicate it keeps, along every run of steps. The relation alone crosses a join
or a loop in such a proof, so a precondition after an `if` or inside a loop must follow from the
relation or from the call's own arguments.

## The checks and the borrow checker

The checks run before any pass, and their results are premises of the proofs of the inliner and of
`lower`. `Check.fn` of `Millipede/Compile/Check.lean` checks types and signatures: every term has
the type its context expects, every signature has a word convention, every call names a function
defined before it or imported at its declared signature, and only places that a `let` of the body
binds or that an exclusive reference reaches are assigned. `Borrow.fn` of
`Millipede/Compile/Borrow.lean` checks linearity and borrowing.

The borrow checker's guarantee is `Borrow.NoAlias.Statement` in `Compile/BorrowSound.lean`. Core's
evaluator gives only a run's outcome, so `visits` lists the points of a run, each a term and the
state it is evaluated in. The statement says that at every visit of a run of a checked function,
from arguments without references and with callees that give back no reference when passed none, two
facts hold:

- every reference in the store points at a cell older than its own, and so at a live variable,
  because a cell is freed only after every younger one;
- each call is passed exclusive references and slices that overlap no other argument passed by
  reference.

`Borrow.NoAlias.statement` in `Compile/BorrowSoundParts.lean` proves it. The proof keeps an
invariant, `Ghost.inv` of `Compile/BorrowSoundInv.lean`, which ties the checker's state at a term to
the state of the run. The checker's state is a `Ghost`, which holds the variables in scope, the
loans of the variables that hold references and the variables used later. The invariant says that
every reference a variable holds is covered by one of its loans, and that when two live variables
hold references that touch and either is exclusive, one has a loan on the other.
`Borrow.NoAlias.preserved` shows that every visit keeps the invariant, one term at a time by
`keeps_all`, and `statement_of_preserved` of `Compile/BorrowSoundGood.lean` derives the guarantee.

Two further theorems sit beside it. `Borrow.NoAlias.valueNoEscape` proves that the value of every
term points below the term's own cells, so a `let` that drops its variable leaves no reference to
it, and `Borrow.NoAlias.callArgs` proves that every call passes a reference for each reference
parameter and values without references for the rest.

`TypeSound.fn_fits` of `Compile/TypeSoundFn.lean` proves that a checked function passed what fits
its parameters gives back a result and final values that fit their types, as
`TypeSound.MeaningFits` says, when its callees do at the signatures it calls them at. A value fits
a type when it encodes at it. `TypeSound.exp_ok` of `Compile/TypeSoundExp.lean` shows that a run
of a term keeps every cell of the store of its variable's type, `TypeSound.StoreOk`, and finishes
with a value of the term's type, reading the type of a reference's target through the store.
`TypeSound.fn_refFree` of `Compile/TypeSoundRefFree.lean` proves that such a function gives back
no reference when passed none, from the borrow checker's invariant at its end: the target cells
hold none, and a value it finishes with or returns, at a visit of `return` that `ret_from` finds,
has the shape of its result type, which holds none. Both take only the function's own checks and
facts of its callees.

`TypeSound.fn_typed` of `Compile/TypeSoundVisits.lean` proves that every visit of such a run is
typed, so its term is checked in a scope whose types the store holds. At a typed visit every slice
lies within its array by `TypeSound.Typed.within`, an argument variable for a slice parameter holds
a slice by `TypeSound.Typed.call_slice`, and a call passes what fits its parameters by
`TypeSound.Typed.passed`. `LabelSound` uses those three facts to give every slice a public length.

`Tests/BorrowHoles.lean` evaluates the statement on runs of refused functions, each of which breaks
it, and of accepted ones, which keep it, and `Tests/BorrowHolesRandom.lean` checks it at every visit
of runs of random accepted functions.

## The label check and noninterference

A function may label its parameters, result and variables from a lattice such as `Secret` and
`Public`, and the label check makes sure that nothing secret flows to anything public. The
elaborator checks labels on the typed body and publishes them in the function's declaration. Core
carries each function's labels and the labels of its callees as published, `Fn.labels` and
`Decl.labels`, so the compile checks them again over Core. `LabelCheck.module` of
`Compile/LabelCheck.lean` runs after the checks of types and borrows and before the inliner,
compares each function's record of its callees with their declarations, and checks the body against
those labels alone, once for each instantiation of the function's label variables. A function that
releases a secret with `declassify` or `endorse` is not checked, and its labels are trusted as an
extern's are.

The guarantee is `LabelSound.Statement` in `Compile/LabelSound.lean`, proved by
`LabelSound.statement` of `Compile/LabelSoundFn.lean`. A function whose label, type and borrow
checks succeed noninterferes at every instantiation of its label variables, when its callees
noninterfere and give back what fits at each call site's signature, keep the world when their
labels say they do not reach it, and give back values without references. Two runs whose arguments
fit the parameter types and agree on their public parts and on the length of every slice, from
worlds that agree on public events and against oracles that give equal answers to equal public
calls, give the same public events, the same result when it is public and the same public final
values. Every slice's length is therefore public whatever its elements' label. This is the
standard form of noninterference, in which the two runs agree on the shapes of secret values.
`LabelSound.run` shows that one run keeps the labels the check gives each cell and changes no
public cell and no event under a secret condition, and `LabelSound.lock` that two runs under a
public condition and whose visits are typed end in stores that agree on their public cells and on
the lengths of any slices their cells hold.

The headline gives the machine the source's traces under every oracle, so the machine makes the
events whose public part the theorem fixes. No theorem yet joins the guarantees of a program's
functions into one about the program's traces. Constant-time mode refuses secret branch
conditions, indices and operands of instructions whose latency varies, and it has no theorem, so
`Tests/MetaLabels.lean` instead compares the step counts of Core runs on pairs of secrets.

## The inliner

The inliner of `Millipede/Compile/Inline.lean` replaces a call of a function that `Inline.canInline`
accepts by a substitute built from the function's body. `Inline.canInline` accepts a function marked
`inline` and any concrete private function of the same module whose body is substitutable and holds
at most `Inline.autoInlineLimit` Core nodes, which bounds expansion linearly while leaving module
interfaces unchanged.

A call passes a reference parameter the value its reference points at and writes the final value
back when the callee returns, and the substitute does the same. It binds each reference argument and
a copy of the value it points at, runs the body on parameters that borrow the copies, and assigns
each exclusive copy back through its reference in parameter order. The substitute therefore keeps the
call's meaning even when two arguments name one place, and whether it is right depends only on the
callee.

`Inline.Statement` says that inlining keeps the result, the final values and the events of every
function that passes the checks. Its premises, `Inline.Premises`, are that the function and the
inlinable functions `Inline.callees` names pass the checks, that the environment gives each of those
its body's meaning, and that its callees give back no reference when passed none. The arguments must
hold no reference either.

`Inline.statement` in `Compile/InlineCall.lean` proves `Inline.Statement` by
`Inline.statement_of_call` of `Compile/InlineProofs.lean`, from a theorem about single calls,
`Inline.call_statement`. `Inline.substitute_callee` establishes that every substituted callee comes
from `Inline.callees`, and `UnitBuilt.visible_cases` proves that every body `Inline.visible` offers
is either an imported `inline` body or an earlier function of the same module. `inlineExp_eval`
follows the run of the body and the run of the inlined body side by side, and `Borrow.NoAlias.callArgs`
supplies the fact that each call passes references where the callee takes them. `Inline.Call.Statement`
says that the substitute for a call of a checked function runs as the call does, to the same signal,
cells and world, when the function, like its callees, gives back no reference when passed none.

The substitute's bindings lay out the callee's entry cells above the references and the caller's
cells, so the callee's body runs there as it runs in the call, moved up the store.
`Inline.eval_embed` in `Compile/InlineFrame.lean` says that a term whose calls pass values without
references runs the same way when its cells sit on the caller's cells, with every reference and
slice they hold moved by `Embed.path` and any slice parameter mapped onto the caller's array. The
values a call passes and gets back hold no reference, so they do not move, and every call sees what
it saw before. `Borrow.NoAlias.callArgs` gives this fact for the callee's own run. In
`Compile/InlineCall.lean`, `bindRefs_runs`, `bindCopies_runs` and `bindParams_runs` follow the
bindings, and `writeBacks_runs` follows the assignments of the copies back through the references
against `Core.State.writeBack`.

## Lowering

`lower` of `Millipede/Compile/Lower.lean` translates Core to Flat. It lays out every value in byte
memory according to its type, turns references into addresses, compiles a `match` into a test of the
tag and keeps a small value that is never borrowed in frame slots.

### The statement

`Lower.Statement` in `Millipede/Compile/LowerCorrect.lean` is a forward simulation stated at the
boundary of a call, which is where Core and Flat meet. When argument words and memory represent Core
argument values and the Core function gives back a result, the lowered function returns words and
memory that represent the result and the final values of its exclusive references and slices, with
the same events. The statement takes the free stack as a parameter, a set of addresses no region of
the caller's memory may cover, and it holds for every placement of the function's data block there.

Outside the free stack the lowered code writes only the targets of its exclusive references and
slices and its hidden result buffer, so what a call leaves there is determined by its result and
final values, and `Lower.Realises` packs these conditions with the ones on results. `Lower.Premises`
holds what the statement assumes of one function. Its data block is aligned and lies in the free
stack below `2 ^ bits`, the Flat context has Core's width and oracle, its callees and the C
functions it calls realise their Core meanings, the target's model of each of its system calls
agrees with Core's, it passes the checks, and its callees give back no reference when passed none.

`Lower.statement` in `Compile/LowerSim.lean` proves the statement, and it rests on no open claim.

### The simulation of a term

The proof follows one call through the body term by term, keeping a relation `Inv` between the Core
state and the Flat state, defined in `Compile/LowerSimInv.lean`. `Inv` gives every cell of the Core
store a home, which is a slot, two slots or bytes of the data block for a variable and the address
the caller passed for a parameter's target. It also says the following:

- each cell's home holds its Core value, with references held as addresses;
- the cells that may be written share no byte with another cell;
- the cells' spans are readable and below `2 ^ bits`;
- outside the free stack and the exclusive spans, memory is the caller's;
- the events are Core's;
- every reference points at an older cell, so leaving a scope leaves no reference to it.

`ExpSim` says that a term's lowered code simulates it. From states related by `Inv` and the other
premises that `Before` bundles, when the Core term finishes, the Flat code finishes the same way,
which `Finish` describes. A term that finishes normally leaves its value at its destination, a
`break` or `continue` branches to the right label, and a `return` returns words that represent the
value. In every case `Inv` holds afterwards. When the code does not return, `Keeps` says what it
left alone, which is every slot of no writable cell but a reference's and every data-block byte of
no cell, other than the destination's. `DestOk` says that a destination's storage is fresh and lies
in the data block. `Before` also carries the borrow checker's guarantee at every visit of the term's
run, which is how the lowering proof learns that exclusive arguments are apart and that references
point down.

`expSim` proves `ExpSim` for every term by structural induction, with one theorem per construct. The
constructs and their theorems are these:

- atoms and arithmetic, by `atom_sim`, `bin_sim`, `un_sim` and `checked_sim`;
- structures, arrays and enum constructors, by `mk_sim` and `ctor_sim`;
- places, by `read_sim`, `len_sim`, `borrow_sim`, `borrow2_sim` and `slice_sim`, which rest on
  `resolvePlace_found`, the fact that the code of a resolved place leaves the address of its home;
- control, by `seq_sim`, `ite_sim`, `brk_sim`, `cont_sim`, `ret_sim`, `switch_sim`, `matchEnum_sim`
  and `loop_sim`;
- `let`, by `letIn_sim`, whose value holds no reference to its variable by `valueNoEscape`;
- assignment, by `assign_sim`, which runs the right side into a temporary, resolves the place after
  it as Core does, and copies the temporary to the place's home;
- calls of Millipede functions, C functions and system calls, by `call_sim`.

`call_sim` reaches a callee only through the premise that it realises its Core meaning, and
`syscall_perform` shows that the target's model of a system call, when it agrees with Core's view
and answers from Core's oracle, makes Core's event. `fn_sim` of `Compile/LowerSimFn.lean` turns a
body that simulates into a function that realises its Core meaning. It starts from the relation that
`Entry.Ok.paramsInv` builds at entry and returns the result through `emitReturn_ends`. The whole
proof spreads over the files `Compile/LowerSim*.lean`.

### Signed integers and literal indices

Core holds an `Int64` as the number of its two's-complement bit pattern, below `2^64`, and
`Scalar.toInt` of `Core/Value.lean` reads the integer that the number stands for. Core's
`BinOp.apply` computes a signed type's arithmetic, division, remainder, right shift and ordering
comparisons on these integers by `BinOp.applySigned`, and reads the numbers as natural numbers for
every other operation. `binOpOf` of `Compile/Lower.lean` erases the type by its choice of Flat
operation. For an `Int64` it picks `sdiv`, `srem`, `sar`, `slt` or `sle` where an unsigned type has
`udiv`, `urem`, `shr`, `ult` or `ule`, and the word's addition, subtraction and multiplication serve
both, so no Flat value or slot carries a sign.

`Lower.binWord_signed` of `Compile/LowerScalar.lean` proves that on a 64-bit target the Flat code
of each signed operation, run on the words of two `Int64`s, leaves the word of Core's result. The
plain arithmetic wraps as the word does, and the division, remainder, shift and comparisons read
the words as the integers that `toInt_ofNat_i64` gives them. `binWord_correct` covers every binary
operation and rests on `binWord_signed` for the signed ones. A `UInt32` is unsigned and wraps by a
mask of 32 bits as a byte wraps by one of 8, and `un_reaches` proves that a conversion that keeps
the integer is a move and one that wraps masks the word to the target's size. In the translation
from the normal form to Core, `Typed.binK_some_i64` of `Translate/SoundScalar.lean` proves that the
normal form's binary operations on Lean's `Int64` agree with Core's on their numbers, and
`unK_conv` and `unK_convW` prove the same of the conversions.

`resolvePlace` resolves an element of an array in memory at a literal index to a fixed offset past
the array's address, as it resolves a field, so the element needs no address computed at run time.
`Lower.Sim.found_index` of `Compile/LowerSimPlace.lean` proves that the code of an indexed place
leaves the address of the element's home, which for a literal index is the array's address plus
the index times the element's size, and its sibling `found_field` proves the same of a field.

## Linearize and the Lin semantics

`linearize` of `Millipede/Compile/Linearize.lean` translates Flat to Lin, a list of instructions
over locations with labels and jumps. The semantics of Lin, `Millipede/Compile/LinSem.lean`, runs
one instruction at a time over the word at every location, the byte memory and the world. After a
call every location the setting marks as clobbered holds a junk word, which models the caller-saved
registers.

`Linearize.correct` in `Compile/LinearizeCorrect.lean` proves that when a Flat function returns, its
linearized code returns the same result words, memory, events and cost. The proof is a forward
simulation in which a Flat state corresponds to the Lin state with the same slots, memory and world,
and every jump finds its label because the labels are distinct.

## The branch pass, the optimiser and register allocation

The branch pass and register allocation are proved by translation validation. An unproved pass proposes its output, a checker
proved sound compares it with the input, and the compile fails when the checker refuses.

The branch pass turns a test of a slot that holds a comparison into a compare and conditional jump.
`checkBranch` of `Millipede/Backend/BranchCheck.lean` accepts only output in which each instruction
is the old one or the jump that the fusion makes of it and the comparison before it.
`BranchCheck.runs_iff` proves that the new function runs exactly as the old one, because a fused
jump is reached only from the comparison before it.

The register allocator proposes a location for each frame slot, and `checkAlloc` of
`Backend/AllocCheck.lean` validates it one instruction at a time. It asks that the slots an
instruction reads are live before it, unless the instruction is a dead definition it drops, that
liveness is closed under the flow of the code, that a written slot shares its location with no
other live slot, and that a slot live across a call sits where calls keep it. The allocator takes
its liveness from the code without its dead definitions, so that it also drops what only they read.
`AllocCheck.sound` proves that the new function returns whatever the old one
returns, by a simulation, `AllocCheck.run_sim`, in which each location holds the word of every live
slot assigned to it.

Between the two, the optimiser runs its passes over each function, `Backend.passes`, with
`Opt.optimise` of `Backend/Pipeline/Opt.lean`. A pass is either proved, with a theorem that the
rewritten function returns whatever the old one returns, or validated, with a checker of its output
and a theorem that whatever the checker accepts returns the same. The optimiser keeps a pass's code
when its checker accepts it and it satisfies its tick and growth flags, where `keepsTicks` enforces
equal syntactic nonzero `tick` sequences, `grows` permits code lengthening, and `maxGrowth` caps
added instructions; otherwise it leaves the function unchanged, so a refusal costs speed and never
fails the compile. `Opt.optimise_keeps` proves that the optimised function returns whatever the
function returns, from the theorem of each pass, and `Opt.optimise_header` that only the code
changes. The backend takes the target's `RegConv` and the width of its words, and the passes compute
at that width for the flags `conv` sets.

The first pass, `ConstFold.foldCode` of `Backend/Pipeline/ConstFold.lean`, folds constants. It
walks the code with the slots known to hold a constant, turns a `bin` of known operands into a
`mov` of the word `BinOp.eval` gives at the backend's width, puts small constants in place of the
slots operands read, and turns a conditional jump on known operands into `jmp` or `tick 0`. At a label it
keeps the facts that hold on every jump to it and on the instruction falling into it, when every
such jump comes earlier, and `ConstFold.hintsOk` checks those facts before the pass uses them.
`ConstFold.foldFn_keeps` proves that the folded function returns whatever the old one returns,
because where the facts hold each rewritten instruction steps as the old one, `step_fold`, and
each step keeps the facts, `holds_step`. Allocation drops the `mov`s whose slots are no longer read.

Loop unrolling, `unrollCode` in `Backend/Pipeline/UnrollCore.lean`, runs next to expand small
constant-bound loops with `count ≤ 16`, non-tick body size at most 64, per-loop expansion at most
640 and total added instructions at most 1024 before a second pass of `ConstFold` folds the
per-iteration counter expressions. It rejects bodies containing `.call` instructions or inner backward
jumps, renames internal body labels per iteration, and sets `keepsTicks := false` because repeating
the loop body repeats its syntactic `tick` instructions. `checkUnroll` validates isolation, label
freshness and iteration shape, and `Unroll.checkUnroll_sound` in `Backend/Pipeline/Unroll.lean`
proves by a whole-loop simulation `Rel` that accepted code preserves every return and exact
charged `tick` cost.

After the second constant fold, `propagateCopies` of `Backend/Pipeline/CopyProp.lean` propagates
copies. After `mov d s`, until either slot is written or a call runs, an instruction that reads `d`
reads `s` instead. An unproved forward pass, `analyseCopies`, finds the copies that hold before each
instruction, meeting at a label those of its predecessors when they all come earlier, and
`checkCopies` checks that the copies before each instruction hold after each instruction that may
run before it. The pass rewrites only when the check accepts. `propagateCopies_keeps` proves that
the new function returns whatever the old one returns, because from a state where the copies hold
the new code steps exactly as the old one, `step_copies`, and each step keeps the copies of the
instruction it reaches, `hold_next`. The pass changes only operands, so the code keeps its length,
labels and ticks, and allocation drops the moves it leaves dead.

Next, `dropDeadStores` of `Backend/Pipeline/DeadStore.lean` replaces a store by `tick 0`
when a later store of the same width through the same address operand and offset writes the same
bytes, with only stores, ticks and instructions that set other locations between them. An inline
callee that returns a structure zeroes its slot before storing every field, and these are the stores
it drops. A `tick 0` selects to no instruction, so the code keeps its indices and labels, and
`dropDeadStoresFn_runs` proves that the new function returns whatever the old one returns, by a
simulation in which the memories differ only in bytes that a store still ahead overwrites.

Next, `Licm.licmCode` of `Backend/Pipeline/Licm.lean` hoists pure instructions `mov`, `bin` and
`frameAddr` out of loops before their header labels. An unproved loop finder and fixpoint planner
propose one loop slice at a time from innermost to outermost, and `LicmCheck.checkStep` of
`Backend/Pipeline/LicmCheck.lean` checks valid liveness, loop isolation, absence of calls, header
deadness of hoisted destinations and invariance of operands, falling back to the input code on
refusal. `LicmSound.checkStep_keeps` and `checkStep_ranked` of `Backend/Pipeline/LicmSound.lean`
prove by a forward simulation `SimState` and a scaled ranking function that each accepted step keeps
returns, `Ranked`, code length and nonzero ticks, giving `licmFn_keeps` and `licmFn_ranked`.

For a target whose `RegConv` has `indexed`, which are x86-64 and AArch64, `fuseIndexPass` of
`Backend/Pipeline/IndexAddr.lean` runs last. Its `fuseIndex` replaces a load or store through a
location `t` by `loadIdx` or `storeIdx` of a base, an index and a scale, when the instructions just
before it compute `u := index * 2^scale; t := base + u` or `t := base + index`. It keeps those
instructions, so the code keeps its indices and labels, and the allocator drops them when `t` and
`u` are dead. `fuseIndexFn_runs` proves that the function runs exactly as before, by an invariant,
`Inv`: at an index with no label the word the instruction before wrote is still there, and so is a
product two instructions back, because a run reaches such an index only from the one before it.

For a target whose `RegConv` leaves `indexed` false, which is RISC-V, `Strength.pass`
of `Backend/Pipeline/Strength.lean` runs instead. Its `Strength.reduceCode` reduces the address
of an array element in a loop, `t := base + i * size`, to a slot computed before the loop and
stepped by `c * size` before each step `i := i + c`, and replaces the multiply and add in the loop
by `tick 0`. The pass is unproved and `Strength.check` validates it. `unpad` lines the new code up
with the old and pads the old with `tick 0` where the pass inserted an instruction, and
`padded_keeps` in `Backend/Pipeline/Pad.lean` proves that padding keeps what a function returns,
over `step_same`, one instruction run from two states that agree on its reads. The padded and the
new code are then compared index by index under a dataflow of the slots whose words may differ and
of facts `dst = base + (idx + add) * scale` of each run, and `Strength.check_sound` proves that
whatever the checker accepts returns what the function returns, by `lockstep_keeps` over
`post_sound`, with the facts kept by `transfer_holds`.

The allocator itself is unproved, since `checkAlloc` validates its output. It prefers the location
of a move's other side, the register a call or a return passes a slot in, and the location of an
operand an operation reads into its destination, which spares a two-address machine its copy. When
colouring the slots in order spills, it also colours them by uses per instruction live across,
weighted by the loops they sit in, keeps that colouring's choice of the slots to spill, and proposes
whichever of the two spills the uses of less weight.

`Backend.runFn_sound` in `Backend/Pipeline.lean` joins the branch pass, the optimiser and the
allocation, for every target, under any two settings that agree but for junk words and the
registers a call destroys.

## Selection

Selection is written once, `Backend.SelKit.select`, and each target gives it a `SelKit` of pieces:
its moves, the code of a binary operation, an address, a load, a store, a conditional jump, the
setup of a system call, the prologue and the epilogue. What selection achieves is also stated once,
`Backend.SelTarget.SelectCorrect` in `Backend/SelTarget.lean`. When the selector accepts a Lin
function and the assembler assembles it, the patched bytes placed at an aligned address in
executable memory realise the function's Lin meaning on the target's machine model, under the C
convention and for every placement of the stack, when the symbols its calls name realise theirs.

`Backend.select_correct` in `Backend/SelCompose.lean` proves `SelectCorrect` once for every target
that proves two structures of facts about itself:

- `SelTarget.Laws`, the facts of its machine model and registers that the proof uses, such as that
  setting the next address changes nothing else;
- `SelTarget.Patterns`, each piece of its selector run on its model, such as that a binary
  operation's code puts the operation's value in its destination and changes only scratch registers.

The proof follows Lin's run from entry to return. `selectEntry` of `SelEntry.lean` runs the
prologue, and `run_composes` answers one Lin instruction at a time with `selectStep`,
`call_pattern`, `syscall_pattern` or `selectReturn`, keeping the machine in agreement with Lin at
the start of each pattern. A callee is reached only through what `CalleesRealise` says of it.

x86-64 proves its laws and patterns as `X64.Sel.laws` and `X64.Sel.patterns`, with
`X64.Sel.loadIdx_runs` and `X64.Sel.storeIdx_runs` of `Target/X64/SelOkIdx.lean` for indexed loads
and stores, and `X64.select_correct` in `Target/X64/SelProof.lean` is the generic theorem for
`X64.target`, which the linker's proofs read. AArch64 proves `A64.loadIdx_runs` and
`A64.storeIdx_runs` in `Target/A64/SelPatternsIdx.lean` for register-offset accesses and their
`addrIdx` fallback, and AArch64 and RISC-V prove `A64.select_correct` and `RV64.select_correct`
the same way. No open claim states what selection achieves.

The x86-64 patterns of an ALU operation and of a multiplication compute in the destination's
register when the destination is a register that the right operand does not read, and in `r11`
otherwise. A multiplication by an immediate power of two, or an unsigned division or remainder by
one, is a shift or a mask, which `eval_powerOfTwo` proves equal to Lin's operation. `selectQuick`
of `Target/X64/Kit.lean` gives a shorter pattern in three more cases. A mask of `0xffffffff` is the
32-bit move, whose result is zero-extended. A product with a power of two on the left is a shift of
the right operand. A commutative operation whose right operand is the destination's register swaps
its operands. `X64.Sel.quick_runs` in `Target/X64/SelOk.lean` proves that each of these puts Lin's
value in the destination, from `bin_low32`, `bin_shift` and `bin_alu`, and `binQuick_runs` proves
it for every binary operation, whichever pattern is chosen.

Each target has a pattern for each signed operation. On x86-64, `cmp_flags_signed` proves that
`cmp`'s flags give the signed comparisons, and `bin_div` proves the pattern of `idiv`. That pattern
first multiplies both operands by -1 when the divisor is -1, which `sign_fix` proves, so `idiv`
never faults and the quotient of the smallest integer by -1 wraps as Lin's does. On AArch64,
`A64.lt_ofCompare` and `le_ofCompare` prove that the `lt` and `le` conditions after a compare are
the signed comparisons, and `sub_sdiv_mul` that a signed remainder follows from `sdiv`. RISC-V
selects its own signed instructions. The branch pass fuses no signed comparison into a jump, so a
signed comparison is computed into a slot and the jump tests the slot.

## The assembler and the encoders

The x86-64 encoder gives the bytes of each instruction, choosing the shortest form of each immediate
and displacement, and a decoder is proved inverse to it. `X64.decode_encode` in
`Target/X64/RoundTrip.lean` proves that the decoder reads back every instruction the encoder
accepts, followed by any bytes, with the length of its encoding. `X64.assemble_holds` in
`Target/X64/Asm.lean` proves that the bytes of an assembled function hold its instructions at the
offsets it lists. `X64.assembledRuns` in `Target/X64/AsmRuns.lean` joins them, so the machine
running the patched bytes of a placed function steps from each instruction's offset as the
instruction list says, which turns selection's proof about instruction lists into a fact about bytes
in memory.

AArch64 and RISC-V encode each instruction as one 32-bit word, and `A64.decode_encode` and
`RV64.decode_encode` prove their round trips, with `decode_encodeBytes` for the four bytes followed
by any others. The lemmas on the packing of each shape are proved by `bv_decide`.

## Objects, the linker and the loader

An object format, `ObjectFormat` in `Millipede/Object/Format.lean`, bundles the writer and reader of
relocatable files, the linker, the writer of executables and the trusted loader model.
`ObjectFormat.Verified` holds three facts that each format proves:

- reading back the relocatable file written for a faithful object gives the object in the writer's
  form;
- the loader starts the executable written for a linked image in the state `Loader.Loaded.ofImage`
  gives, with each segment mapped at its address plus the load bias;
- every state the loader gives places the stack as `Loader.StackPlaced` says.

ELF proves them as `ObjectFormat.elf_verified` in `Object/ElfReadProofs.lean`, Mach-O as
`ObjectFormat.macho_verified` in `Object/MachOLoadProofs.lean` and PE/COFF as
`ObjectFormat.pe_verified` in `Object/PeLoadProofs.lean`. The ELF loader's part rests on
`Elf.load_executableBytes` of `Object/ElfLoadProofs.lean`.

The linker's theorems are in `Object/LinkProofs.lean`. `Linker.link_section` says that in the
image the linker gives, a segment of each placed section's kind holds the section's bytes patched by
its fixes at the section's address. `Linker.resolve_find` says that the address the link gives a
global symbol or an import is that of the export of the symbol's name, and
`Linker.window_patchAll` reads one function's part of patched bytes as that part patched by the
fixes inside it.

`Link.programBuilt` in `Link/Placed.lean` joins these with the loader to give every run what
`ProgramBuilt` lists. `Backend.placeObject_fn` says where the object of assembled functions holds
each of them. `Link.LoadedLink.fn_placed` follows a function's bytes from that object through the
link into a segment of code, which `Loader.placeBytes_at` reads from the loaded memory at the
function's symbol's address, and shows that the fields the linker writes are the ones
`X64.patchedBytes` writes, because the load bias moves a symbol and a field's place alike. The code
of the program is every part of each segment of code, which `LoadedLink.textCode_in` shows lies in
executable memory that no writable mapping overlaps, by `Elf.load_mappings`. On Linux the link
refuses `init` and `step` without bounded stacks when no unit calls C, so their stacks fit the
stack bound, which the loader's region holds.

## The reactor's code

The reactor's code, `X64.reactorInstrs` in `Target/X64/Toolchain.lean`, is Millipede's own and
assembled by Millipede's assembler. It sets up a frame, reserves the root and sets it to zero, calls
`init`, and then calls `step` in a loop. `Target/X64/ReactorRun.lean` runs it on the machine model.
`X64.prologue_state` runs the prologue as a piece of plain instructions, and `X64.reactor_enter`
runs the move of the root's address and a call into the callee's entry, under the C convention
that `ReactorCode.Entered` states. `stepN_events` of
`Link/Machine.lean` shows that the process ends at the first event that ends it, as the source
reactor cuts a call's events.

`reactorSim` in `Link/Reactor.lean` builds the simulation for every `LinkTarget` from a
`ReactorRun L`, which says what the target proves about running its own reactor. Its `Match`
relates the reactor before `init` with the state the loader gives, the reactor between calls of
`step` with the machine at the loop's address and the root in the reactor's frame, and an ended
reactor with an ended machine. Each reactor step is answered by the reactor's own instructions and
the callee's run, which `RealisesCore` of `init` or `step` gives, in `call_answers`.

A `ReactorRun L` holds the address of the loop and the address `step` returns to, the number of
instructions between that return and the loop, that the frame holds the root, and four proofs:
`start` of `StartOk`, that the loader starts the machine with the process running, no event and the
stack pointer at the top; `initEnters` of `InitEnters`, that the reactor's prologue and call enter
`init`; `stepEnters` of `StepEnters`, that from the loop the reactor enters `step`; and
`stepReturns` of `StepReturns`, that after `step` returns the reactor reaches the loop. They are
stated for the generic `ReactorCode.InFrame` and `ReactorCode.Entered`. `X64.reactorRun` in
`Target/X64/ReactorRun.lean` builds them from `X64.prologue_state`, counted by
`SelTarget.RunsIn.machine_le` from `X64.Sel.oneStep`, and from `X64.reactor_enter`, which is the
target's `call_step` read at the reactor's code by `ReactorCode.call_enters`.
`RV64.reactorRun` in `Target/RV64/ReactorRun.lean` builds them from its own stub's runs: the
prologue `reactor_prologue`, which runs the instructions that zero the registers, push the frame
record, reserve the root and zero it, counted by `SelTarget.RunsIn.machine_le` from
`RV64.oneStep`, the call `reactor_enter` of `init` or `step`, which is the target's `call_step` read
at the reactor's code by `ReactorCode.call_enters` of `Link/ReactorCall.lean`, and the jump back
to the loop `j_step` of `Target/RV64/SelLaws.lean`. A target of another machine proves its own
stub's runs and states them so.

`Target/A64/ReactorRun.lean` does this for AArch64, whose stub is straight-line code: a `movz` of
zero into every register but `sp`, the frame record and the reservation of the root, which are the
head of the prologue `A64.enter_runs` already runs for a frame of that size, stores of zero over the
root, a move of the root's address into `x0`, and `bl init`, then the loop of the same move, `bl
step` and `b` back to the label. `A64.prologue_runs` runs the prologue as one piece of plain
instructions, which `SelTarget.RunsIn.machine_le` of `Backend/SelCount.lean` turns into a run of the
machine of at most as many steps as the piece has instructions, from `A64.oneStep`, that each
plain instruction of the target takes at most one machine step. `ReactorCode.call_entered` enters a
callee with `A64.call_step`, and `A64.stepReturns` takes the jump back with `A64.codeStep`.

## Cost and stack bounds

A function's declared stack is its frame and the largest declared stack of its callees, which
`Driver.bounds` of `Millipede/Compile/Driver.lean` computes. A function's code realises its meaning
within `need` bytes of stack, `SpWithin`, and `FnBuild` records that `need`, which is
`stackNeed` of its allocated code, is its symbol's declared stack. The linker adds the reactor's
frame to the larger stack of `init` and `step`, and on Linux refuses `init` and `step` without
bounded stacks when no unit calls C. A C function that declares its cost and stack with
`mp extern c` bounds its callers by them, so a program whose C functions all declare both has
bounded stacks. The stack bound of the headline is therefore proved from the
realisation of each function, with `programBuilt`, which reads these numbers off the link.

A function's declared cost is `Driver.costFactor` times twice the length of its selected code, plus
what `Lin.callBound` finds its callees may cost, rounded up to a power of two by `Driver.bounds`.
The factor is `(ticks + 1) * span + 1`, where `ticks` is `Lower.tickBound` of the function and
`span` is `Lin.tickSpan` of its allocated code. A callee called outside every cycle of the allocated
code adds its charge once, and the callees called on cycles add at most the sum of their charges for
each of the `ticks` units of cost, so declared costs add along a chain of calls and multiply only
where a loop calls a function. A callee's charge, `Driver.chargedCost`, is its declared cost, a C
function's being what its `cost` clause declares, or its cost in the sizes of its arguments at the
static bounds of what the calls pass, when that is less. It is a generous bound meant to rule out
denial of service: an attacker must not be able to amplify the machine work of a program beyond a
number the build computes and checks. The compile refuses a function some cycle of whose allocated
code charges no cost, and one whose selected code is longer than its cost model allows for one pass
over its body, by `Driver.checkCodeLength`.

`Core.Exp.eval_steps_le` in `Core/Cost.lean` proves that a Core run takes at most `Exp.stepBound`
steps. Every node of a lowered term charges one unit of cost, and each iteration of the loops that
copy or zero an aggregate wider than 64 bytes charges one more, so that every cycle of the code
charges cost. `Lower.statement` proves that the Flat run of a lowered function charges at most
`Lower.tickBound`, `(work + 1) * (stepBound + 2)` with `work` the iterations of all the
function's copy and zero loops, `Flat.Fn.work`. `Lower.Sim.Inv.cost` keeps the cost Flat has
charged within `work + 1` units for each step Core has counted, because a node's own copies run
at most `work` iterations. An assignment copies after its right side runs, so the proof follows
the right side from a state charged `work` units more, which changes nothing else because a Flat
run never reads its cost.

`Backend.select_correct_within` bounds the machine steps of a run of `n` instructions of Lin that
charges `cost` units by `(n + 1)` times twice the selected code, plus the steps of the callees,
for every target from its laws. The callees' steps are bounded by a potential of the Lin code,
`Lin.CallsBounded`, which falls along each instruction by at least the cost of its callee and rises
by at most `perTick` for each unit of cost it charges, so they are at most the potential at the
entry and `perTick` for each unit of cost. `Lin.callBound` computes such a potential, with
`perTick` at most the sum of the costs of the callees called on cycles, and
`Lin.callBound_bounded` proves that the check it makes is sound. `Lin.tickSpan_ranked` and `Lin.Fn.runs_bounded` bound `n` by
`(cost + 1) * span`, and `Link.core_realises_within` joins these with `Lower.statement` into
`Link.machineBound`. `Link.FnBuild.coreWithin` reads the declaration back with
`Driver.declare_bound` and proves that the code of a function realises its meaning within its
declared cost, so the step bound of the headline is proved and rests on no claim.

A function's cost may also depend on the sizes of its arguments, where a size is a scalar's number
or an array's or slice's length. `Core.Exp.sized` bounds the steps of a term by a `Core.SizeLin`,
a constant and a coefficient for each argument's size, from facts that a variable is no larger
than an argument, so a loop over a slice parameter counts its length rather than its static bound.
`Core.Fn.steps_le_sized` proves the bound of a function's body, `Lower.statement` bounds the units
of cost of a call by `Lower.tickBoundAt`, the smaller of the static bound and this one at the
call's arguments, and the driver declares `Core.Decl.sizeCost`, which
`Link.FnBuild.coreWithinSized` proves the function's code keeps. The CRC-32 of
`Examples/Net/Udp.lean` declares `2^30` steps, and `32768 + 16384 * s.len` in the sizes.

A caller charges such a callee at the static bounds of what its calls pass, `Core.Fn.allowed`, which
a literal, a variable whose bound is a constant or a slice that ends at one gives. The headline
keeps one number per symbol, so the bound in the sizes reaches one level of calls.
`Core.Fn.meaning_restrict` proves that a function means the same in a program whose callees are
narrowed to calls within those bounds, `FnBuild.charged`, where each narrowed callee costs its
charge by `ProgramCode.Realises.sized`, and `FnBuild.coreWithinBy` proves the function's code within
its declared cost there. The coefficient for each element is large, because each step of Lin is
bounded by twice the whole selected code, and the `cost` clause of `mp def` is still checked apart
from the driver's declaration.

The declared cost and stack of a C function are trusted, and `Driver.cFunctions` lists them for the
ledger of an executable, with `undeclared` for a C function that declares less than both.
`Tests/MetaCExtern.lean` checks the declared cost and stack of callers of C functions and the
ledger's list.

## Properties of a program's traces

The headline says that every finite prefix of the machine's trace is a prefix of the source
reactor's, so a property that every prefix of the source's traces has, the machine's traces have
too, with no proof about any pass. `Headline.Holds.prefixTraces_of` in `Link/Traces.lean` states
this, and the theorems of this section are about the source and reach the machine through it.

An event budget bounds the events of one class that a call emits, as a function's `events` clause
declares and its declaration publishes. `mp def` proves each function's check against its callees'
budgets as `f.events_le`, and `Link.Checked.keeps` of `Link/Events.lean` proves from these checks
that every function of a program keeps its budgets. `Headline.events_within` carries the bound to
the machine, since every trace of the machine is a prefix of the trace of some `n` reactor steps of
the source, and so holds at most `n` times a step's budget of events of the class. It assumes one
classification of externs for the whole program, which the elaborator does not yet check across
modules.

An extern's contract, `mp extern … ensures Q`, is an assumption about the world that no theorem of
the compiler takes as a fact about every oracle. It defines `f.Assumption`, that an event of `f`
answers as `Q` says, and a caller reads `Q` only where its events meet it. A program's `p.Assumed`
joins the assumptions of its externs, and the ledger that `mp build` writes beside the executable
lists each contract. The trace invariant of `mp program … trace T` relates the root to the trace so
far, and its obligations, `p.TraceObligations`, say that `init` establishes it and `step` preserves
it, each by its contract and under `p.Assumed`. `Link.TraceObligations.ofReactor` reads these
obligations over Core values, and `Headline.Holds.prefixTraces_of_invariant` gives the invariant's
property of every prefix of the machine's trace, when the oracle meets the assumptions,
`Link.OracleMeets`, and the sources meet `SourceObligations`.

A protocol is a deterministic `Trace.Monitor` whose acceptance is closed under prefixes, and a
program conforms when its trace invariant says that the monitor accepts the trace from a state
the root determines, `Trace.Monitor.Conforms`. The contracts of a reactor's functions state how
each call moves the monitor, and `monitor_step` of `Meta/MonitorStep.lean` rewrites a run of the
monitor over known events into one step per event, so `grind` proves those contracts.

## Functional correctness of the examples

Several examples prove what they compute, beyond safety and the movement of data.
`Examples.Kv.kv_conforms` of `Examples/Kv/KvServer.lean` proves that every prefix of the trace of
the compiled key-value server is accepted by its protocol's monitor, whatever the client sends: the
server answers each request with one response, and after it closes it only exits. The theorem
assumes the headline's conclusion for the program, its `SourceObligations`, that the contracts of
its `init` and `step` are those of `kvInit` and `kvStep`, that the source reactor starts, and that
the oracle meets the program's assumptions, `kv.Assumed`, which include the contract of
`readByte`. `Examples.Lru.lru_refines` of `Examples/Lru/LruServer.lean` proves
that from `init`, the LRU cache server answers every sequence of requests as a list model of
capacity 16 that evicts the least recently used key, `Examples/Lru/LruModel.lean`, with 0 for a miss.
The server makes no extern call, so this theorem is about the normal form of its step rather than
about a trace.

`Examples.Kv.kv_serves` of `Examples/Kv/KvServes.lean` goes further than `kv_conforms`: under the
same hypotheses, every prefix of the server's trace writes the greeting and then the responses of a
model of the store, `Examples/Kv/KvModel.lean`, to the frames it has read, in order. The contracts of
the store, the parser and the server state each step in the model's terms, a second monitor whose
state is the model and the bytes still owed carries them over the trace, and one induction turns a
run of that monitor into the statement over the stream. `Examples.Kv.kv_session` of
`Examples/Kv/KvSession.lean` joins the server's conformance to that of the client of
`Examples/Kv/KvClient.lean`, both projected from one global protocol, by `Monitor.project_coupled`:
over a channel that delivers each direction in order, the bytes the two exchange merge into a
transcript the global protocol accepts.

The contracts of the AEAD's `aeadSeal` and `aeadOpen` in `Examples/Crypto/Aead.lean` state that they
compute RFC 8439's sealing and opening, `Examples/Crypto/Rfc8439.lean`, and `Aead.aeadSeal_opens` of
`Examples/Crypto/AeadProof.lean` that what `aeadSeal` writes opens to its plaintext. The contract of
LZ4's `decodeBlock` in `Examples/Lz4/Lz4Decode.lean` says that it computes exactly the decompression
of a list-level specification of the block format, `Examples/Lz4/Lz4Spec.lean`, and that of
`encodeBlock` in `Examples/Lz4/Lz4Encode.lean` that it writes a block whenever its output has the room
of liblz4's `compressBound`, and that the block parses to sequences that keep the format's rules
for the end of a block, `Spec.WellFormed`, and decode to its input. `Lz4.encode_decode` of
`Examples/Lz4/Lz4RoundTrip.lean` says that decoding what the encoder writes gives back its input. BLAKE2s's
compression in `Examples/Crypto/Blake2s.lean` computes RFC 7693's, and the field operations of
`Examples/Crypto/Field25519.lean` compute modulo `2^255 - 19`, while the loops over blocks and the X25519
ladder are tested against Python and OpenSSL rather than proved.

DEFLATE and gzip are specified as RFC 1951 and 1952 read them: `Examples/Gzip/DeflateSpec.lean` decodes
a stream of bits, least significant first, into stored, fixed and dynamic blocks over canonical
Huffman codes, and `Examples/Gzip/GzipSpec.lean` reads a member's header, its DEFLATE body and its
trailer and checks the CRC-32 and length. `Tests/Programs/Deflate.lean` checks the specification by
kernel evaluation on streams that zlib wrote, one of each kind of block and one gzip member. On the
writing side `Deflate.Spec.inflate_stream` of `Examples/Gzip/DeflateEncodeProof.lean` proves that a
stream of fixed and stored blocks, as a compressor writes them, whose copies reach back only into
what is already out, decodes by the specification to what its tokens expand to, with the bits after
it left over. It rests on `decodeSymbol_symbolBits`, that the canonical code of a symbol decodes
to that symbol when no shorter code starts it, on `decodeSymbol_fixedLit` and
`decodeSymbol_fixedDist` for the fixed codes, and on `blocks_fixed` and `blocks_stored` for one
block each. The contracts of `BitOut.put` and `BitOut.flush` in `Lib/BitCursor.lean` say which
bytes they append, as a number read least significant byte first, and `Deflate.BitAppends` of
`Examples/Gzip/DeflateWriteProof.lean` restates them as appending bits to the stream that the bytes
written and the bits held make. The contract of `Deflate.putSymbol` states with it that the symbol
written through the fixed table is the specification's code for it, and that of `Deflate.putCopy`
that, with the tables that `tables` fills, `TablesOk`, a copy is written as the specification's
`tokenBits` of it: its length symbol and extra bits, then its distance symbol and extra bits.

`Deflate.fixedBlock` drives the hash-table search `fixedSearch` and tail loop `fixedTail` to append a
valid fixed-Huffman block expanding to the input slice. `Deflate.storedBlock` appends an uncompressed
stored block expanding to the same bytes, and `Deflate.packBlock` joins both paths into a single
specification contract. `Deflate.finishStream` closes the stream with an empty final fixed block,
byte-alignment padding, and the eight-byte trailer of CRC-32 and byte count.

`Examples/Gzip/GzipEncodeProof.lean` proves `Deflate.crc32_of_crcFold` from the linearity of one CRC
bit step over XOR, equating the table-driven CRC-32 of `Examples/Net/Udp.lean` to `Deflate.Spec.crc32`.
From `Deflate.Spec.inflate_stream`, `Deflate.member_of_gzipStream` shows that the ten-byte header, a
`BodyOk` sequence of blocks, and `finishStream`'s trailer satisfy `Deflate.Spec.MemberWellFormed`
and decode by `Deflate.Spec.gunzip` to the input bytes.

In `Examples/Gzip/GzipTool.lean`, `Deflate.gzip_traceObligations` and `Deflate.gzip_encodes` prove the
prefix-closed trace property `GzipTraceOk`. Every running prefix extends to a gzip stream decoding
past standard input read so far, and every trace reaching exit decodes by `Deflate.Spec.gunzip` to
standard input.

On the decoding side `Examples/Gzip/Huffman.lean` proves `Deflate.fromLengths`,
`Deflate.Huffman.search_correct` and `Deflate.Huffman.decode_correct` against RFC 1951 canonical
decoding `Deflate.Spec.decodeSymbol`. `Deflate.fromLengths` checks `Deflate.Spec.fits` to populate
tables satisfying `Deflate.Models`, `Huffman.search` matches the canonical code in a 15-bit prefix,
and `Huffman.decode` advances the bit cursor by one symbol or clears `ok` when none matches.
`Examples/Gzip/Inflate.lean` proves `Deflate.inflate` against an abstract `Deflate.Phase` machine whose
transitions preserve `Deflate.StateInv` and `Deflate.Phase.eval`, and whose `Deflate.Phase.measure`
decreases strictly on every non-terminal step. `Examples/Gzip/InflateProof.lean` drives `Deflate.start`
and `Deflate.inflate` in `Deflate.runSliding` with a sliding window, and
`Deflate.inflate_runSliding_correct` proves it agrees with `Deflate.Spec.inflate` on every byte
slice. The equivalence lemmas `Deflate.inflate_runSliding_some_iff` and
`Deflate.inflate_runSliding_none_iff` establish both matching outputs and matching rejection, while
`Deflate.inflate_run_sound` and `Deflate.inflate_run_correct` prove the fixed-window driver
`Deflate.run` up to `98046` bytes. The gzip member reader `readMember` in `Examples/Gzip/Gzip.lean`
remains proved safe rather than against `Deflate.Spec`.

`Examples.Wg.wg_conforms` of `Examples/Wg/Wg.lean` proves that every prefix of the trace of the
compiled WireGuard endpoint `wg` is accepted by the monitor `protocol` of `Examples/Wg/WgProto.lean`,
whatever the network sends, under hypotheses of the same kind as `kv_conforms`. `wg` keeps up to
16 peers, each in a numbered slot of a table. A session is the pair of keys that one handshake
derives, and the program writes a line to standard output as it starts one. The monitor keeps a
state for each slot, and it reads a datagram sent by its type, its counter and the slot of the
peer it goes to, and a datagram received by its type alone. It accepts a session as initiator only
after an initiation sent and then a datagram of a response's type received, and a session as
responder only after a response sent and then a datagram of a transport message's type received,
each at most once for each handshake message sent. It accepts a transport message only in a
session, and the counters of one session must strictly increase from 0 and stay below
`rejectAfterMessages`, the limit of the WireGuard paper, so no nonce repeats under a session's keys.

The contracts of `wgInit` and `wgStep` state the monitor's run over the events of each call, from
the state that `phaseOf` reads of the root before the call to the state it reads after, and
`wg_traceObligations` proves the program's trace invariant from them. A function that serves one
peer states the run of that peer's own monitor, `peerMon`, which `run_lift` and `view_lift` carry to
a run of `protocol` that moves that peer alone. The contract of `sealData` in
`Examples/Wg/WgTransport.lean` says that a transport message begins with the header that holds its
counter, which is what the monitor reads.

Two more functions of `wg` have contracts that state what they compute. `lookup` in
`Examples/Wg/WgRoute.lean` finds the peer to which a packet's address is routed. Its contract,
proved as `lookup.contract`, says that the result is the peer of the network of the table that
holds the address with the longest prefix, the first in the table when several have that length,
and `noPeer` when no network holds the address. The loop over the table keeps `Scanned`, the best
entry among those scanned, which `scanned_take` and `scanned_skip` preserve, and `Longest.unique`
proves that the longest match is unique. The window of `Examples/Wg/WgReplay.lean` records the
counters of a session received. The contract of its `fresh` says that it accepts exactly the
counters that the window does not block, and that of `mark` that the counter it records is blocked
afterwards and that every counter blocked before stays blocked, so the window refuses a counter
once it has been marked. `wg` checks a transport message's counter with `fresh` before it opens the
message and marks it after, and no theorem states that it does.

The rest of `wg` beyond the primitives above is tested rather than proved. `wg` runs against
boringtun, an implementation of WireGuard, which tests its handshake, its cookies, its sealing and
opening of transport messages, the masks of the networks it reads from its configuration and the
addresses it reads from packets. The
cookies' HChaCha20 and XChaCha20-Poly1305 are also tested against the vectors of
draft-irtf-cfrg-xchacha-03.

## Open claims

The library defines each statement it needs as a definition ending in `Statement` of type `Prop`,
lists each one in `doc/claims/` with what blocks it, and `scripts/audit.sh` checks that the list and
the library name the same nine. Five are proved and stay definitions: `Lower.Statement` by
`Lower.statement`, `Borrow.NoAlias.Statement` by `Borrow.NoAlias.statement`, `Inline.Statement` by
`Inline.statement`, `Inline.Call.Statement` by `Inline.call_statement` and `LabelSound.Statement` by
`LabelSound.statement`. Three are stated for every target and proved for x86-64, AArch64 and RISC-V
64 Linux: `Link.Headline.Statement`, `Link.Headline.CStatement` and `Link.Pending.CCall.Statement`.

One claim is open. `X64.RuntimeCall.Statement` in `Target/X64/Windows.lean` says that the runtime
every Windows executable carries, which turns `read`, `write` and `exit` into calls of kernel32,
runs to the event of the system call and returns as the System V convention says. It is blocked by
a proof that runs the runtime's instructions on `X64.windowsStep`, and it does not bear on the
headlines for Linux.

The headline also has limits that no claim states. A C function enters it as an entry of the
machine whose call is one step, so the theorem says nothing of the C code's own instructions. A
function that calls a C function that declares less than both its cost and its stack has unbounded
bounds by `Driver.bounds`, so such a program has no stack or step bound. The headline does not
cover a module that defines both generic functions and others. A program's `SourceObligations` are
not yet assembled from what `mp def` proves, so the theorems about a program's traces take them as
a hypothesis. No theorem joins the label guarantees of a program's functions, and constant time
has no theorem.

## Statements that were false

Several statements turned out false when they were evaluated on examples, which
`doc/agents/WORKING.md` requires before any proof is attempted. Each was fixed by changing the
checks, the compiler or the statement, and the counterexamples stay in the tests, where each acts as
a seeded bug for the change that fixed it.

`Tests/LowerSimCounter.lean` keeps five programs on which `Lower.Statement` failed. On `dangle` a
reference outlives the variable it borrows, so Core returns a reference where the signature promises
a `UInt64`, and no words represent it. The borrow checker now refuses a reference that outlives its
variable. On `late` the right side of an assignment changes the index of the assigned place, and
Core resolved the place after the right side while the lowered code resolved it before. `lower` now
resolves the place after the right side as Core does, and the type checker refuses an assignment
nested in the right side of another. On `fromPair` and `repoint` two exclusive references to one
place reach one call, where Core passes two copies and the lowered code passes one address twice.
The checks now refuse both. On `alias` the hidden result pointer of a call was the address of a
variable the call also receives by reference, and `lower` now always passes a fresh buffer and
copies it into the destination after the call, as a C compiler does when the destination may alias
an argument.

Two more failures of `Lower.Statement` came from addresses. It failed for a reference whose target
straddled `2 ^ 64`, because the lowered code's address arithmetic wraps there and Core's does not,
so `Lower.callView` and `Lower.Premises` now require that the memory passed to a call and the data
block end below `2 ^ bits`. It failed for a function with an empty data block placed inside a
caller's region, and for any block over an empty region, because the free stack says nothing of an
address no byte occupies. A function's entry is now stuck only when a region of the caller's memory
shares an address with its data block.

`Inline.Statement` was false twice. It was first shown false while the borrow checker accepted a
call passed two exclusive references to one place. The substitute now copies in and out exactly as a
call does, so it keeps the call's meaning even then, and `fromPair` and `repoint` of
`Tests/FrontInline.lean` check it. It failed again on `pickLast` of the same file, where an argument
of an array type held a slice. Core's evaluator follows a slice held in an array when the body
indexes it, so the substitute, which runs the callee's body higher in the store, read another cell
than the call did. The statement now assumes that arguments hold no reference and that callees give
back none when passed none, and the link derives the first from the encodings of the arguments.

`f.denote_eq` would have been false for a loop whose normal form did not test the loop's static
bound, because a loop over more counter values than its bound returned in the normal form while the
Core term was stuck. The normal form of a loop now tests the bound as the Core term does.

`Tests/BorrowHoles.lean` keeps states that a weaker invariant of the borrow checker's proof admits,
at which a borrow, a read, a `let` or an enum `match` breaks the guarantee. The invariant
`Ghost.inv` therefore refuses some states that no run reaches, and in exchange each term keeps it on
its own.

`LabelSound.Statement` was false for a check that took a slice's length to be public while
an extern answered into later parameters, because the bytes of the answer are placed at offsets
that the earlier slices' lengths set, so a secret length moved what a public final value read. The
statement now asks that the two runs' slices have equal lengths, `ShapeAgree`, and the check
refuses a slice cut at a secret bound, while the type check's invariant keeps every array at its
declared length so every slice's length is public.

`Headline.CStatement` as first written was false in three ways. It took any table of C addresses
rather than the build's, it asked only that the stack region hold the stack bound, which a program
that calls C may lack, and it allowed two entries at one address. Each was fixed in the statement,
and `Tests/CLink.lean` runs a table one byte off to a different trace.

A generic declaration's cost was false as a bound on the instances of the examples `generic` and
`stack`, so the compile now checks each instance's code against the declaration.

## A map from theorem to file

The table lists the theorems and claims named above, in the order of the pipeline, with the file
under `Millipede/` that holds each.

| theorem or claim | file | what it says |
|---|---|---|
| `Link.Headline.Statement` | `Link/Headline.lean` | the headline, for a target |
| `Link.Compose.link_run` | `Link/Built.lean` | the four properties for one run, with or without C, from `Facts` and `ReactorSim` |
| `Link.Compose.link_headline` | `Link/Built.lean` | the headline for a `LinkTarget`, the runs without C |
| `Link.Compose.link_cheadline`, `LinkTarget.CFacts` | `Link/CHeadline.lean` | the headline with C for a `LinkTarget`, from what it proves of C entries |
| `Link.Compose.x64_cheadline`, `X64.link_cfacts` | `Target/X64/CHeadline.lean` | the headline with C for x86-64 Linux |
| `Link.Compose.a64_cheadline`, `A64.link_cfacts` | `Target/A64/CHeadline.lean` | the headline with C for AArch64 Linux |
| `Link.Compose.rv64_cheadline`, `RV64.link_cfacts` | `Target/RV64/CHeadline.lean` | the headline with C for RISC-V 64 Linux |
| `Link.Compose.x64_headline` | `Target/X64/ReactorRun.lean` | the headline for x86-64 Linux |
| `Link.Compose.a64_headline` | `Target/A64/ReactorRun.lean` | the headline for AArch64 Linux |
| `X64.link_facts` | `Target/X64/LinkFacts.lean` | what the composition needs of x86-64 |
| `A64.link_facts` | `Target/A64/LinkFacts.lean` | what the composition needs of AArch64 |
| `Link.Compose.holds` | `Link/Compose.lean` | the four properties from a simulation and determinism |
| `Link.reactorSim` | `Link/Reactor.lean` | the machine simulates the reactor, for a `LinkTarget` and its `ReactorRun` |
| `X64.reactorRun` | `Target/X64/ReactorRun.lean` | x86-64 runs its own reactor |
| `A64.reactorRun` | `Target/A64/ReactorRun.lean` | AArch64 runs its own reactor |
| `Link.Compose.rv64_headline` | `Target/RV64/ReactorRun.lean` | the headline for RISC-V 64 Linux |
| `RV64.link_facts` | `Target/RV64/LinkFacts.lean` | what the composition needs of RISC-V 64 |
| `RV64.reactorRun` | `Target/RV64/ReactorRun.lean` | RISC-V 64 runs its own reactor |
| `Link.reactorCode_holds` | `Link/Built.lean` | the reactor and `init` and `step` are placed and realise, for a `LinkTarget` |
| `Sim.ForwardSim.prefixTraces_iff`, `safe` | `Link/Simulation.lean` | traces and safety from a simulation |
| `Link.LinkTarget.semantics_deterministic` | `Link/Compose.lean` | a machine that is a step function is deterministic |
| `Link.SourceObligations.safe` | `Link/Headline.lean` | the source reactor never gets stuck |
| `Core.Fn.realizes_of` | `Core/Contract.lean` | safety, contract and types give a function's spec |
| `Link.realise_steps` | `Link/Built.lean` | the modules compose in link order |
| `Link.unitBuilt`, `fnBuild_at` | `Link/UnitBuilt.lean` | the compile of a module builds its functions |
| `Link.Separate.steps`, `Steps.noC`, `Steps.cDefined` | `Link/Steps.lean` | the compiles of a program, and which units define the C they call |
| `Headline.CStatement`, `cEntries`, `Build.cAddress_apart` | `Link/CTable.lean` | the headline with C, stated, the table of entries, and the C functions apart from Millipede's |
| `Lower.Sim.cCallMeaning_realises`, `Link.Compose.x64_ccall`, `a64_ccall`, `rv64_ccall` | `Compile/CCallProof.lean`, `Target/*/ReactorRun.lean` | the machine's call of C is Core's extern call, proved |
| `Link.ProgramCode.CFn`, `Callee`, `CFn.of_claim` | `Link/Realise.lean` | a C function of the program, the trusted assumption of `DECISIONS.md` 31 |
| `Link.FnBuild.realises`, `UnitBuild.realises` | `Link/Realise.lean` | a function and a module realise their declarations, calling C functions that are the program's |
| `Link.Tests.CCallRealises` | `Tests/CCallRealises.lean` | the conclusion of `Pending.CCall.Statement` on calls of C |
| `Tests.CCallTargets` | `Tests/CCallTargets.lean` | a selected call of C with stack words, run on the AArch64 and RISC-V 64 models |
| `Link.realise_parts` | `Link/Modules.lean` | parts compose in order |
| `Link.core_realises` | `Link/CoreChain.lean` | Core to the machine for one function |
| `Link.core_realises_within`, `FnBuild.coreWithin` | `Link/CostSteps.lean`, `Link/Realise.lean` | a function's code keeps its declared cost |
| `Link.flat_realises` | `Link/Compose.lean` | Flat to the machine for one function |
| `Link.canonical_realises`, `realisesCore_canonical` | `Link/CanonicalRealise.lean` | the canonical environment on both sides of a call |
| `Link.represents_agree` | `Link/Determined.lean` | what a call leaves is determined |
| `Core.Layout.roundTrip` | `Core/LayoutProofs.lean` | an encoding decodes back to its value |
| `Core.Exp.check_sound`, `Fn.safe_of_check` | `Core/Interval.lean` | the interval analysis is sound |
| `Core.Exp.eval_steps_le` | `Core/Cost.lean` | a Core run stays within its step bound |
| `Typed.Exp.agrees`, `Loop.eval_agrees` | `Translate/Sound.lean`, `Meta/Loop.lean` | `f.denote_eq` of every body |
| `checkSealed` | `Meta/Command.lean` | proofs see other functions only through contracts |
| `Borrow.NoAlias.statement` | `Compile/BorrowSoundParts.lean` | the borrow checker is sound |
| `TypeSound.fn_fits`, `exp_ok` | `Compile/TypeSoundFn.lean`, `Compile/TypeSoundExp.lean` | checked functions give values of their types |
| `TypeSound.fn_typed`, `Typed.within`, `Typed.call_slice` | `Compile/TypeSoundVisits.lean` | every visit of a checked run is typed, slice arguments hold slices, and slices lie within their arrays |
| `TypeSound.fn_refFree` | `Compile/TypeSoundRefFree.lean` | checked functions give back no reference |
| `TypeSound.MeaningFits.representable` | `Link/Fits.lean` | what fits a signature is representable |
| `Borrow.NoAlias.Ghost.inv` | `Compile/BorrowSoundInv.lean` | the invariant of that proof |
| `Inline.statement`, `call_statement` | `Compile/InlineCall.lean` | the inliner keeps meanings |
| `Inline.eval_embed` | `Compile/InlineFrame.lean` | a run embedded in the caller's store runs the same way |
| `Lower.statement` | `Compile/LowerSim.lean` | `lower` keeps meanings and charges at most `Lower.tickBound` |
| `Lower.Sim.ExpSim`, `Inv` | `Compile/LowerSimInv.lean` | the simulation relation of `lower` |
| `Lower.Sim.fn_sim` | `Compile/LowerSimFn.lean` | a simulating body gives a realising function |
| `Lower.binWord_signed`, `binWord_correct` | `Compile/LowerScalar.lean` | the Flat code of a scalar operation, signed or not |
| `Typed.binK_some_i64`, `unK_conv`, `unK_convW` | `Translate/SoundScalar.lean` | the normal form's `Int64` operations and the conversions |
| `Lower.Sim.found_index` | `Compile/LowerSimPlace.lean` | an indexed place, with a literal index as an offset |
| `Linearize.correct` | `Compile/LinearizeCorrect.lean` | `linearize` keeps returns |
| `Backend.BranchCheck.runs_iff` | `Backend/BranchCheck.lean` | the branch checker is sound |
| `Backend.AllocCheck.sound` | `Backend/AllocCheck.lean` | the allocation checker is sound |
| `Backend.Opt.optimise_keeps` | `Backend/Pipeline/Opt.lean` | the optimiser keeps returns, pass by pass |
| `Backend.ConstFold.foldFn_keeps` | `Backend/Pipeline/ConstFold.lean` | constant folding keeps returns |
| `Backend.Unroll.checkUnroll_sound` | `Backend/Pipeline/Unroll.lean` | loop unrolling keeps returns and exact tick cost |
| `Backend.propagateCopies_keeps` | `Backend/Pipeline/CopyProp.lean` | copy propagation keeps returns |
| `Backend.dropDeadStoresFn_runs` | `Backend/Pipeline/DeadStore.lean` | dropping dead stores keeps returns |
| `Backend.Licm.licmFn_keeps`, `licmFn_ranked` | `Backend/Pipeline/Licm.lean` | loop-invariant code motion keeps returns and ranking |
| `Backend.fuseIndexFn_runs` | `Backend/Pipeline/IndexAddr.lean` | indexing element accesses keeps runs |
| `Backend.padded_keeps` | `Backend/Pipeline/Pad.lean` | padding code with `tick 0` keeps returns |
| `Backend.Strength.check_sound` | `Backend/Pipeline/StrengthSound.lean` | what the strength checker accepts keeps returns |
| `X64.Sel.loadIdx_runs`, `storeIdx_runs` | `Target/X64/SelOkIdx.lean` | x86-64's indexed loads and stores |
| `A64.loadIdx_runs`, `storeIdx_runs` | `Target/A64/SelPatternsIdx.lean` | AArch64's register-offset loads and stores |
| `Backend.runFn_sound` | `Backend/Pipeline.lean` | the backend's passes keep returns |
| `Backend.select_correct` | `Backend/SelCompose.lean` | selection, for every target |
| `X64.select_correct` | `Target/X64/SelProof.lean` | selection for x86-64 |
| `X64.Sel.binQuick_runs`, `quick_runs` | `Target/X64/SelOk.lean` | x86-64's patterns of binary operations |
| `X64.Sel.bin_div`, `sign_fix` | `Target/X64/SelOkDiv.lean` | x86-64's division, signed or not |
| `A64.select_correct`, `RV64.select_correct` | `Target/A64/SelProof.lean`, `Target/RV64/SelProof.lean` | selection for AArch64 and RISC-V |
| `X64.decode_encode` | `Target/X64/RoundTrip.lean` | the x86-64 decoder inverts the encoder |
| `X64.assemble_holds`, `assembledRuns` | `Target/X64/Asm.lean`, `Target/X64/AsmRuns.lean` | assembled bytes run as their instructions |
| `A64.decode_encode`, `RV64.decode_encode` | `Target/A64/RoundTrip.lean`, `Target/RV64/RoundTrip.lean` | the 32-bit round trips |
| `Linker.link_section`, `resolve_find` | `Object/LinkProofs.lean` | the image holds each section patched at its address |
| `Link.programBuilt`, `LoadedLink.fn_placed` | `Link/Placed.lean` | the link and the loader place the modules and the reactor |
| `Elf.load_executableBytes` | `Object/ElfLoadProofs.lean` | the ELF loader maps the image |
| `ObjectFormat.elf_verified`, `macho_verified`, `pe_verified` | `Object/ElfReadProofs.lean`, `Object/MachOLoadProofs.lean`, `Object/PeLoadProofs.lean` | each format is verified |
| `X64.prologue_state`, `X64.reactor_enter` | `Target/X64/ReactorRun.lean` | the reactor's code runs |
| `Link.stepN_events` | `Link/Machine.lean` | the process ends at its first exit, for a `LinkTarget` |
| `Driver.compileInstance_ok`, `Core.Fn.meaning_renameCalls` | `Compile/InstanceProofs.lean`, `Core/Rename.lean` | a compiled instance has its declaration, and renaming calls keeps a body's meaning |
| `Core.Fn.steps_le_sized`, `Link.FnBuild.coreWithinSized` | `Core/CostSizedProofs.lean`, `Link/Realise.lean` | a function's cost in the sizes of its arguments |
| `Core.Fn.meaning_restrict`, `Link.FnBuild.coreWithinBy` | `Core/CostCalls.lean`, `Link/Realise.lean` | callees charged at the bounds of what calls pass |
| `LabelSound.statement`, `run`, `lock` | `Compile/LabelSoundFn.lean`, `Compile/LabelSoundRun.lean`, `Compile/LabelSoundLock.lean` | the label check gives noninterference |
| `Link.Checked.keeps`, `Link.Headline.events_within` | `Link/Events.lean` | event budgets, kept on the machine |
| `Link.Headline.Holds.prefixTraces_of`, `prefixTraces_of_invariant`, `TraceObligations.ofReactor` | `Link/Traces.lean` | trace properties and invariants reach the machine |
| `Guard.triple_of_spec`, `Runs.rel`, `Runs.recall` | `Meta/Guard.lean` | relations across calls and steps |
| `Atomic.post_and`, `Atomic.keeps` | `Meta/AtomicRules.lean` | failure atomicity in a caller's proof |
| `Examples.Kv.kv_conforms` | `Examples/Kv/KvServer.lean` | the key-value server conforms to its protocol |
| `Examples.Lru.lru_refines` | `Examples/Lru/LruServer.lean` | the LRU cache server refines its model |
| `Examples.Kv.kv_serves` | `Examples/Kv/KvServes.lean` | the key-value server answers as its model |
| `Trace.Monitor.project_coupled` | `Meta/TwoParty.lean` | two conforming parties agree on the bytes |
| `Examples.Aead.aeadSeal_opens` | `Examples/Crypto/AeadProof.lean` | the AEAD meets RFC 8439 and round-trips |
| `Examples.Deflate.gzip_encodes`, `gzip_traceObligations` | `Examples/Gzip/GzipTool.lean` | every emitted stream of the gzip reactor decodes under RFC 1952 |
| `Examples.Lz4.encode_decode` | `Examples/Lz4/Lz4RoundTrip.lean` | the LZ4 block codec round-trips |
| `Examples.Wg.wg_conforms`, `wg_traceObligations` | `Examples/Wg/Wg.lean` | the WireGuard endpoint conforms to its monitor |
| `Examples.Wg.lookup.contract`, `Longest.unique` | `Examples/Wg/WgRoute.lean` | routing by the longest prefix |
| `Examples.Wg.fresh.contract`, `mark.contract` | `Examples/Wg/WgReplay.lean` | the window refuses a counter once marked |
| `Examples.Deflate.Huffman.search_correct`, `Huffman.decode_correct` | `Examples/Gzip/Huffman.lean` | canonical Huffman lookup and stream decoding match `Spec.decodeSymbol` |
| `Examples.Deflate.inflate_runSliding_correct`, `inflate_runSliding_some_iff`, `inflate_runSliding_none_iff` | `Examples/Gzip/InflateProof.lean` | the DEFLATE decoder matches `Deflate.Spec.inflate` on every byte slice |
| `X64.RuntimeCall.Statement` | `Target/X64/Windows.lean` | open: the Windows runtime |

