# Open claims of instruction selection

Instruction selection, in `Millipede/Target/X64/` from `Patterns.lean` to `SelCompose.lean`, has
no open claims. `Millipede.X64.select_correct` proves `Millipede.X64.SelectCorrect`: the patched
bytes of a selected and assembled Lin function realise its Lin meaning on the machine model under
the C convention, for every placement of the stack, when the symbols its own `call` instructions
name realise theirs. A symbol at the entry of a C function realises its meaning when Lin's call
environment gives what `Millipede.X64.cCallMeaning` gives, the call that the machine model makes
in one step and trusts the C function to keep.

The proof joins `selectEntry`, `selectStep`, `select_call` and `selectReturn` with `run_composes`.
`select_call` rests on `call_pattern` and `syscall_pattern`, which reach a callee only through
what `CalleesRealise` says of it. `Millipede.Tests.SelectExample` evaluates the premises and the
conclusion of `SelectCorrect` on two compiled functions, one of which calls C,
`Millipede.Tests.SelectSim` runs twelve sample functions in lockstep with Lin and checks agreement
after every step and the C clause of `CalleesRealise` at every call, and `scripts/test-select.sh`
runs twelve selected functions natively against C.
