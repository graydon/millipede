# Open claims of instruction selection

Instruction selection has no open claims. `Millipede.Backend.select_correct` proves, once for
every target, that `Backend.SelTarget.Laws` and `Backend.SelTarget.Patterns` give
`Backend.SelTarget.SelectCorrect`: the patched bytes of a selected and assembled Lin function realise
its Lin meaning on the target's machine model under the C convention, for every placement of the
stack, when the symbols its own calls name realise theirs. The proof, in `Millipede/Backend/` from
`SelSim.lean` to `SelCompose.lean`, joins `selectEntry`, `selectStep`, `call_pattern` and
`selectReturn` with `run_composes`, and reaches a callee only through what `CalleesRealise` says
of it. A target proves its `Laws`, the facts of its machine model and registers, and its
`Patterns`, each piece of its selector run on the model.

`Millipede.X64.select_correct` proves `Millipede.X64.SelectCorrect`, the statement the linker's
proofs use, from the generic theorem for `X64.target` through `X64.realises_iff`. A symbol at the
entry of a C function realises its meaning when Lin's call environment gives what
`Millipede.X64.cCallMeaning` gives, the call that the machine model makes in one step and trusts
the C function to keep. `Millipede.A64.select_correct` and `Millipede.RV64.select_correct` prove
the same for AArch64 and RISC-V.

`Millipede.Tests.SelectExample` evaluates the premises and the conclusion of `SelectCorrect` on
two compiled functions, one of which calls C, and `scripts/test-select.sh` runs twelve selected
functions natively against C.
