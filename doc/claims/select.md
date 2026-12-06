# Open claims of instruction selection

The area of `Millipede/Target/X64/Frame.lean`, `Patterns.lean`, `SelLive.lean`, `Emit.lean`,
`SelRun.lean` and `SelectCorrect.lean` has one open claim. `Millipede.Tests.SelectExample`
evaluates its premises and conclusion on two compiled functions, one of which
calls C, and `scripts/test-select.sh` runs twelve selected functions natively against C.

- `Millipede.X64.Select.Statement`: the patched bytes of a selected and assembled Lin function realise its Lin meaning on the machine model under the C convention, for every placement of the stack, when its callees realise theirs. Blocked by the proofs of the patterns against Lin's instructions, of which `Millipede.Tests.Select` checks every binary operation and parallel move on small domains and `Millipede/Target/X64/SelLemmas.lean` proves the arithmetic and the register case of the ALU pattern, by the proof of the parallel move and the liveness invariant.
