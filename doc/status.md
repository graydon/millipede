# Status

The headline theorem is stated as `Millipede.Link.Headline.Statement`, and for x86-64 Linux
`Millipede.Link.Compose.x64_headline` proves it from the open claim below. The compiler builds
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

The compiler builds for two targets, x86-64 Linux and AArch64 Linux, from the same Core modules,
each module compiled on its own for the target `Millipede.toolchainNamed?` names. The backend's
generic layer in `Millipede/Backend/` holds the toolchain record, register allocation, the frame
layout, the parallel move and the placement of functions in an object, and each target gives its
registers, selector, encoder and models. The headline theorem is proved for x86-64 only. For
AArch64 the encoder is proved inverse to the decoder by `Millipede.A64.decode_encode`, selection
is the open claim `Millipede.A64.SelectCorrect.Statement` of `doc/claims/a64.md`, and
`scripts/test-a64.sh` runs the programs of the end-to-end test under qemu-aarch64 against their
x86-64 runs and compares the encoder with the GNU assembler.

## Open assumptions of the headline

`Compose.x64_headline` rests on one claim of the composition, which `doc/claims/link.md` lists.

- `Millipede.Link.Pending.ReactorCode.Statement` says that the build and the loader place the
  reactor's code at the entry, patched to reach `init` and `step`, and place the code of `init`
  and `step`, which realises their Core meanings within the stack and step bounds. Its evidence
  is `scripts/test-e2e.sh`, the runs of the machine model in `Millipede/Tests/E2EPrograms.lean`,
  and `Millipede/Tests/NonVacuous.lean`, which checks every premise but the two realisations on
  `countdown`, `bumper` and `multi`.

`Millipede.Link.reactorSim` proves from it that the machine simulates the source reactor. The
reactor's own code is proved on the machine model: `Millipede.Link.prologue_runs` runs the
prologue of `X64.reactorInstrs` from the state Linux starts the program in,
`Millipede.Link.call_enters` runs a call into the callee's entry, and
`Millipede.Link.stepN_events` shows that the process ends at the first event that ends it, as the
source reactor cuts a call's events.

The claims of the passes the realisations of `init` and `step` are to be proved from are the
following.

- `Millipede.Lower.Statement` says that `lower` keeps the meaning of each function it accepts.
  Its evidence is `Millipede/Tests/FrontLowerCorrect.lean`.
- `Millipede.Inline.Statement` says that the inliner keeps the meaning of every function.

The passes from Flat to the machine carry no open claim: `Millipede.X64.select_correct` proves
that the selected and assembled code of a Lin function realises the function's Lin meaning on the
machine, C and system calls included. `Millipede.Link.flat_realises` joins
`Millipede.Linearize.correct`, `Millipede.Backend.runFn_sound` and `Millipede.X64.SelectCorrect`, and `Millipede.Link.core_realises` joins `Millipede.Lower.Statement`
with it, so the machine code of a compiled Core function realises its Core meaning when its
callees realise theirs in the call environment, `Millipede.Link.canonicalCalls` being the one in
which the functions of a program are to be composed with `Millipede.Link.realise_modules`. That
composition fails as the claims stand: `Lower.Statement` fixes only the value bytes of a result
narrower than its words, while `X64.SelectCorrect` asks a callee's code for the exact words of
the environment. No claim of the passes bounds the instructions of a call, so the step bound
needs a claim of its own.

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

## Checks

`scripts/gate.sh` builds the library and its tests, runs every `scripts/test-*.sh`, runs the
audit and records the line counts of `scripts/loc.sh`. `scripts/audit.sh` fails on `sorry`,
`admit`, `axiom`, `native_decide` and on `bv_decide` outside a target's encoding lemmas. It also
fails on a claim missing from `doc/claims`, and on a change of the axioms that
`Millipede/Tests/Axioms.lean` records for the theorems the headline rests on.
