# Status

The headline theorem is stated as `Millipede.Link.Headline.Statement`, and for x86-64 Linux
`Millipede.Link.Compose.x64_headline` proves it from the open claims below. The compiler builds
every stage of DESIGN.md, and the reactor's entry code is `X64.reactorInstrs`, assembled by
Millipede's own assembler.

The compiler works one module at a time. `Millipede.Driver.compileUnit` compiles one module
against the declarations of the functions it imports, `Millipede.Core.Decl`, and gives a
`CompiledUnit`, the module's object and the declarations of its exports.
`Millipede.Link.linkUnits` links units, reading their objects and interfaces only, and takes the
program's stack and step bounds from the declarations of `init` and `step`. The source meaning of
a program is extended one module at a time by `Millipede.Link.moduleEnv`, and
`Millipede.Link.Separate` relates the two. `scripts/test-e2e.sh` compiles four Core programs,
one of them of three modules, to executables, links each with Millipede's linker and with
`gcc -nostdlib`, runs them on the host and compares their exit status and output with the
source's behaviour in `Millipede/Tests/E2EPrograms.lean`. The same file checks that an edit of a
body that keeps the module's declarations leaves an importer's object byte-identical, and that a
call at a signature other than its declaration's is refused.

## Targets

The compiler builds for three targets, x86-64 Linux, AArch64 Linux and RISC-V 64 Linux, from the
same Core modules, each module compiled on its own for the target `Millipede.toolchainNamed?`
names. The backend's generic layer in `Millipede/Backend/` holds the toolchain record, register
allocation, the frame layout, the parallel move, the form table of a 32-bit encoding, the Linux
system-call model and the placement of functions in an object, and each target gives its
registers, selector, encoder and models. The headline theorem is proved for x86-64 only. For
AArch64 and RISC-V the encoder is proved inverse to the decoder by `Millipede.A64.decode_encode`
and `Millipede.RV64.decode_encode`, selection is the open claim
`Millipede.A64.SelectCorrect.Statement` of `doc/claims/a64.md` and
`Millipede.RV64.SelectCorrect.Statement` of `doc/claims/rv64.md`, and `scripts/test-a64.sh` and
`scripts/test-rv64.sh` run the programs of the end-to-end test under qemu against their x86-64
runs and compare the encoder with an external assembler.

## Open assumptions of the headline

`Compose.x64_headline` rests on the five claims `Millipede.Link.PassClaims` bundles. Two are
claims of the passes.

- `Millipede.Lower.Statement` says that `lower` keeps the meaning of each function it accepts.
  Its evidence is `Millipede/Tests/FrontLowerCorrect.lean`.
- `Millipede.Inline.Statement` says that the inliner keeps the meaning of every function.

Three are claims of the composition, which `doc/claims/link.md` lists with what blocks them.

- `Millipede.Link.Pending.Cost.Statement` says that the code of a function takes at most the
  instructions its declaration bounds a call by, when its callees keep theirs. Its evidence is
  the runs of the machine model in `Millipede/Tests/E2EPrograms.lean`.
- `Millipede.Link.Pending.Typed.Statement` says that the source meaning of each exported
  function gives results whose encodings fit the spans and words a call passes them in.
- `Millipede.Link.Pending.Built.Statement` says that the build and the loader give, for each
  module in link order, its functions compiled and placed at their symbols' addresses with the
  stacks and costs of their declarations, and the reactor's code at the entry. Its evidence is
  `scripts/test-e2e.sh` and `Millipede/Tests/NonVacuous.lean`, which checks the reactor's data
  on `countdown`, `bumper` and `multi` and the premises of `Millipede.Link.core_realises` at a
  call of `countdown_step`.

The composition from these is proved. `Millipede.Link.UnitBuild.realises` is the theorem of one
module: the code of each of its functions realises its symbol's meaning in the canonical call
environment, `Millipede.Link.canonicalCalls`, within its declared stack and cost, when the symbols
the module imports realise theirs. Its step for one function joins `Millipede.Inline.Statement`,
`Millipede.Link.core_realises`, which rests on `Millipede.Lower.Statement` and
`Millipede.X64.select_correct`, and the cost claim. `Millipede.Link.canonical_realises` and
`Millipede.Link.realisesCore_canonical` show that the canonical environment realises the Core
meanings a caller assumes and is realised by the code of each callee, because every outcome
that represents a Core result agrees with the canonical one where a caller can see, by
`Millipede.Link.represents_agree`. `Millipede.Link.realise_units` composes the theorems of the
modules in link order, and `Millipede.Link.reactorCode_holds` gives from it the code of `init`
and `step` that `Millipede.Link.reactorSim` needs to prove that the machine simulates the source
reactor. The reactor's own code is proved on the machine model: `Millipede.Link.prologue_runs`
runs the prologue of `X64.reactorInstrs` from the state Linux starts the program in,
`Millipede.Link.call_enters` runs a call into the callee's entry, and
`Millipede.Link.stepN_events` shows that the process ends at the first event that ends it, as the
source reactor cuts a call's events.

The passes from Flat to the machine carry no open claim: `Millipede.X64.select_correct` proves
that the selected and assembled code of a Lin function realises the function's Lin meaning on the
machine, C and system calls included, and `Millipede.Link.flat_realises` joins it with
`Millipede.Linearize.correct` and `Millipede.Backend.runFn_sound`.

## Gaps

The step bound is a generous bound against denial of service rather than a count. Each
function's declared cost is `Core.Fn.costBound` under `X64.costModel`, chosen by the widest type
the function itself names, with each callee's declared cost in place of its name, rounded up to a power
of two. The compile of a module refuses it when the selected code of some function is longer
than the model allows for one pass over its body. The link adds the reactor's own instructions
to the costs of `init` and `step` and rounds up to a power of two. A declared stack is the
function's frame and the largest declared stack of its callees, not rounded. A function that
calls C, directly or through a callee, has a declaration marked unbounded, and a program whose
`init` or `step` is unbounded has no stack or step bound. The x86-64 target starts its machine
with no entries of C functions, so a program that calls C is stuck at the call. The link refuses
a root whose starting value is not written as zero bytes or which cannot pass by reference, and
an image whose numbers do not fit an ELF executable's fields.

`Core.Exp.loop` takes its static bound `limit` as a number, so it cannot express a loop bounded
by the runtime length of a slice, which DESIGN.md allows. Cost bounds linear in the size of an
input are blocked for the same reason.

A generic function is compiled once for each instance a program calls, by
`Millipede.Driver.withInstances` at the link, from the body the unit of its module holds. The
units of instances are not covered by `Millipede.Link.Separate`, which compiles every unit with
`Driver.compileUnit`, and the Core statements of generic functions and their callers are not
stated, so a program that calls an instance is built only as `unproved`. The evidence is
`Millipede/Tests/Generic.lean`, which runs such a program on the machine model, and the program
`generic` of `scripts/test-multimodule.sh`.

## Checks

`scripts/gate.sh` builds the library and its tests, runs every `scripts/test-*.sh`, runs the
audit and records the line counts of `scripts/loc.sh`. `scripts/audit.sh` fails on `sorry`,
`admit`, `axiom`, `native_decide` and on `bv_decide` outside a target's encoding lemmas. It also
fails on a claim missing from `doc/claims`, and on a change of the axioms that
`Millipede/Tests/Axioms.lean` records for the theorems the headline rests on.
