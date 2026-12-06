# Open claims of instruction selection

The area of `Millipede/Target/X64/Frame.lean`, `Patterns.lean`, `SelLive.lean`, `Emit.lean`,
`SelRun.lean`, `SelMoves.lean`, `SelMovesRun.lean`, `SelLemmas.lean`, `SelSim.lean` and
`SelectCorrect.lean` has six
open claims. `Millipede.X64.Select.Statement` is the area's result, and the other five are its
pieces. `Millipede.Tests.SelectExample` evaluates the premises and the conclusion of the result on
two compiled functions, one of which calls C. `Millipede.Tests.SelectSim` runs eleven sample
functions in lockstep with Lin and evaluates the conclusions of the pieces after every step.
`scripts/test-select.sh` runs twelve selected functions natively against C. The proved parts are
`Millipede.X64.parallelMoveGo_correct` and `parallelMove_correct`, `movesCode_regs`, which runs
moves between registers on the machine, `codeSteps_straight`, which runs straight-line pieces of
a pattern, the arithmetic lemmas of `SelLemmas.lean`, and `Millipede.X64.assembledRuns`, which
the x86-64 area proves.

- `Millipede.X64.Select.Statement`: the patched bytes of a selected and assembled Lin function realise its Lin meaning on the machine model under the C convention, for every placement of the stack, when its callees realise theirs. Blocked by the four pieces below, which give it by `Millipede.X64.select_of_pieces`.
- `Millipede.X64.SelectStep.Statement`: the pattern of a Lin instruction that neither calls nor returns runs in `stepCode` from a state that agrees with Lin to one that agrees after Lin's step. Blocked by moves to and from spill slots on the machine, which need lemmas about loads and stores of disjoint stack words and the machine's record of undefined bytes, and by a proof for each pattern built on `SelLemmas.lean` and the liveness check.
- `Millipede.X64.SelectEntry.Statement`: the prologue runs from an entry under the C convention to a state that agrees with Lin's entry. Blocked by the same lemmas about moves and stack words, and by the pushes of the saved registers.
- `Millipede.X64.SelectCall.Statement`: the pattern of a call or a system call runs on the machine from an agreeing state to one that agrees after Lin's call, or ends the process at an `exit`. Blocked by the same lemmas, by a proof that the callee's realisation keeps the frame, and by the check that no register a call destroys is live after it.
- `Millipede.X64.SelectReturn.Statement`: the pattern of a return runs the epilogue and returns as `ExitOk` says. Blocked by the same lemmas and by the pops of the saved registers.
- `Millipede.X64.SelectCompose.Statement`: the four pieces give `Millipede.X64.Select.Statement`. Proved as `Millipede.X64.select_of_pieces` in `SelCompose.lean`, which runs each pattern on the machine with `CodeStepsIn.machine` of `SelRunsIn.lean`.
