# Status

The headline theorem is stated as `Millipede.Link.Headline.Statement`, and for x86-64 Linux
`Millipede.Link.Compose.x64_headline` proves it from the open claims below. The compiler builds
every stage of DESIGN.md. `scripts/test-e2e.sh` compiles two Core programs to executables, links
each with Millipede's linker and with `gcc -nostdlib`, runs them on the host and compares their
exit status and output with the source's behaviour in `Millipede/Tests/E2EPrograms.lean`.

## Open assumptions of the headline

`Compose.x64_headline` rests on two claims of the composition, which `doc/claims/link.md` lists.
Each is to be proved from the claims of the passes beneath it.

- `Millipede.Link.Pending.ReactorSim.Statement` says that the machine simulates the source
  reactor and answers each reactor step within the step bound. Its evidence is
  `scripts/test-e2e.sh` and the runs of the machine model in `Millipede/Tests/E2EPrograms.lean`,
  which end with the source's events.
- `Millipede.Link.Pending.Stack.Statement` says that the machine keeps its stack pointer within
  the stack bound the build computes. Its evidence is the same runs of the machine model, whose
  stack pointer stays within the build's stack bound.

The claims of the passes that the first of these will be proved from are the following.

- `Millipede.Lower.Statement` says that `lower` keeps the meaning of each function it accepts.
  Its evidence is `Millipede/Tests/FrontLowerCorrect.lean`.
- `Millipede.X64.Select.Statement` says that the selected and assembled code of a Lin function
  realises the function's Lin meaning on the machine. Its evidence is
  `Millipede/Tests/SelectExample.lean` and `scripts/test-select.sh`.
- `Millipede.X64.AssembledRuns.Statement` says that the machine runs assembled bytes as their
  instruction list runs. Its evidence is `scripts/test-x64-exec.sh`.
- `Millipede.Loader.load_executableBytes.Statement` says that loading the executable the writer
  gives for an image maps the image's segments. Its evidence is `Millipede/Tests/Object.lean`.

The passes between `lower` and selection carry no open claim. `Millipede.Link.flat_realises`
joins `Millipede.Linearize.correct`, `Millipede.Backend.runFn_sound` and
`Millipede.X64.Select.Statement`, so the machine code of a compiled Flat function realises the
function's Flat meaning when its callees realise theirs. `Millipede.Link.realise_modules` composes
such theorems over the functions of a program in link order, and the proof of
`Millipede.Link.Pending.ReactorSim.Statement` will apply it.

## Gaps

The build computes no step bound yet, because the cost model of the target is not built, so the
field `steps` of `Millipede.Link.Headline.Holds` constrains no run. The x86-64 target starts its
machine with no entries of C functions, so a program that calls C is stuck at the call.

`Core.Exp.loop` takes its static bound `limit` as a number, so it cannot express a loop bounded
by the runtime length of a slice, which DESIGN.md allows. Cost bounds linear in the size of an
input are blocked for the same reason.

## Checks

`scripts/gate.sh` builds the library and its tests, runs every `scripts/test-*.sh`, runs the
audit and records the line counts of `scripts/loc.sh`. `scripts/audit.sh` fails on `sorry`,
`admit`, `axiom`, `native_decide` and on `bv_decide` outside a target's encoding lemmas. It also
fails on a claim missing from `doc/claims`, and on a change of the axioms that
`Millipede/Tests/Axioms.lean` records for the theorems the headline rests on.
