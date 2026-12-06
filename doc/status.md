# Status

The headline theorem is stated as `Millipede.Link.Headline.Statement`, and for x86-64 Linux
`Millipede.Link.Compose.x64_headline` proves it from the open claims below. The compiler builds
every stage of DESIGN.md, and the reactor's entry code is `X64.reactorInstrs`, assembled by
Millipede's own assembler. `scripts/test-e2e.sh` compiles two Core programs to executables, links
each with Millipede's linker and with `gcc -nostdlib`, runs them on the host and compares their
exit status and output with the source's behaviour in `Millipede/Tests/E2EPrograms.lean`.

## Open assumptions of the headline

`Compose.x64_headline` rests on one claim of the composition, which `doc/claims/link.md` lists.
It is to be proved from the claims of the passes beneath it.

- `Millipede.Link.Pending.ReactorSim.Statement` says that the machine simulates the source
  reactor, answers each reactor step within the step bound and keeps its stack pointer within
  the stack bound. Its evidence is `scripts/test-e2e.sh` and the runs of the machine model in
  `Millipede/Tests/E2EPrograms.lean`, which end with the source's events within both bounds.

The claims of the passes it will be proved from are the following.

- `Millipede.Lower.Statement` says that `lower` keeps the meaning of each function it accepts.
  Its evidence is `Millipede/Tests/FrontLowerCorrect.lean`.
- `Millipede.X64.Select.Statement` says that the selected and assembled code of a Lin function
  realises the function's Lin meaning on the machine. Its evidence is
  `Millipede/Tests/SelectExample.lean` and `scripts/test-select.sh`.
- `Millipede.Loader.load_executableBytes.Statement` says that loading the executable the writer
  gives for an image maps the image's segments. Its evidence is `Millipede/Tests/Object.lean`.

The passes between `lower` and selection carry no open claim. `Millipede.Link.flat_realises`
joins `Millipede.Linearize.correct`, `Millipede.Backend.runFn_sound` and
`Millipede.X64.Select.Statement`, so the machine code of a compiled Flat function realises the
function's Flat meaning when its callees realise theirs. `Millipede.Link.realise_modules` composes
such theorems over the functions of a program in link order, and the proof of
`Millipede.Link.Pending.ReactorSim.Statement` will apply it. `Millipede.Link.core_realises` joins
`Millipede.Lower.Statement` with `flat_realises`, so the machine code of a compiled Core function
realises its Core meaning when its callees realise theirs, and `Millipede.Link.canonicalCalls` is
the call environment in which the functions of a program are to be composed.

## Gaps

The step bound is a generous bound against denial of service rather than a count. The build
takes `X64.costModel`'s instructions per Core node times `Core.Fn.costBound`, adds the reactor's
own instructions, rounds up to a power of two, and refuses a program whose selected code for
some function is longer than the model allows for one pass over its body. The bound is not yet
part of a function's declaration. The x86-64 target starts its machine with no entries of C
functions, so a program that calls C is stuck at the call.

`Core.Exp.loop` takes its static bound `limit` as a number, so it cannot express a loop bounded
by the runtime length of a slice, which DESIGN.md allows. Cost bounds linear in the size of an
input are blocked for the same reason.

## Checks

`scripts/gate.sh` builds the library and its tests, runs every `scripts/test-*.sh`, runs the
audit and records the line counts of `scripts/loc.sh`. `scripts/audit.sh` fails on `sorry`,
`admit`, `axiom`, `native_decide` and on `bv_decide` outside a target's encoding lemmas. It also
fails on a claim missing from `doc/claims`, and on a change of the axioms that
`Millipede/Tests/Axioms.lean` records for the theorems the headline rests on.
