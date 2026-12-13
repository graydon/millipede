# Next steps for the headline theorem

This file lists the work that stands between the headline theorems and an unconditional result, in
the order it should be done, for whoever resumes it. `doc/claims/` names each open claim and what
blocks it, and `doc/PROOFS.md` describes what is proved.

## The cost claim

`Link.Pending.Cost.Statement` is the one assumption in `PassClaims` that the headlines for x86-64,
AArch64 and RISC-V 64 rest on. The machine side of the bound is proved for every target:
`Backend.select_correct_within` bounds the machine steps of selected code by
`(n+1) * (2*length + limit)` for a Lin run of `n` steps, and `Link.core_realises_within` joins it
with `Lower.statement`'s bound on Flat cost. What remains is that the declared bound does not yet
use it.

- `Driver.bounds` should declare `factor * 2 * length` plus `factor` times each callee's declared
  cost, with `factor = (stepBound + 1) * span + 1`, and `Driver.checkCodeLength` should require
  that `Lin.tickSpan` exists. This change was written and tested once, and `doc/claims/link.md`
  describes it.
- It is blocked by the copy and zero loops that `Lower.wordLoop` emits for aggregates wider than
  64 bytes, which charge no cost, so `Lin.tickSpan` fails on any function that names such an
  array. Either those loops charge cost by the words they copy, with `Lower.Sim.Inv.cost`
  proved again under that model, or the check is given a bound for them it can read.

The bound exists to rule out denial of service, as DECISIONS.md 19 says, so a generous bound that
is simple to prove is preferred to a tight one.

## Programs that call C

The layers below the link handle C calls on every target. The C conformance assumption is
`Link.ProgramCode.CFn`, and `mp extern c` takes `cost` and `stack` clauses that bound its callers
and that the ledger lists.

`Link.Pending.CCall.Statement` is proved for x86-64, AArch64 and RISC-V 64 by
`Link.Compose.x64_ccall`, `a64_ccall` and `rv64_ccall`, from `Lower.Sim.cCallMeaning_realises`,
and the headline for a program that calls C, `Link.Headline.CStatement`, by
`Link.Compose.x64_cheadline`, `a64_cheadline` and `rv64_cheadline`.

- On AArch64 a Millipede function whose result goes through a hidden pointer takes the pointer as
  its first word and passes it so to a callee, where AAPCS64 passes it in `x8` and the other words
  from `x0`. C cannot call such a function, and a C function imported as a Millipede function at
  such a signature gets its words in the wrong registers. RISC-V and x86-64 conform. The fix makes
  the argument registers a function of the callee's signature. `Lin.Fn` records whether its
  result goes through a hidden pointer, from `lower`, and the kit gives the argument registers of
  each kind, `x8` and then `x0` to `x7` for a hidden result on AArch64, which `kit.hidden` already
  names. `SelTarget.ArgsAt`, `EntryOk`, `Realises` and `RealisesWithin` take the callee's kind, the
  entry pattern and the allocator's hints read the function's own, and a call of any symbol at a
  hidden-result signature uses the pattern `selectCallHidden`, whose proof then also covers a
  Millipede callee that realises its meaning under that kind and whose result word the caller
  never reads. `ProgramCode.Realises` takes the kind from the symbol's declared signature. The
  cases that `scripts/abi/Gen.lean` leaves out on AArch64 then come back, with the seed
  `hidden-pointer` on `mp_y_triple` as on RISC-V.
- `linkUnits` takes C functions at given addresses, `cSymbols`, but `mp build` has no syntax to
  give them. Nothing places C code at a fixed address of an executable that Millipede's linker
  writes, so such syntax waits for a use that a test can run, such as routines in a boot ROM.
- `Pending.Cost.Statement` takes `∀ sym ∈ fn.sourceCalls, program.Realises sym` besides the
  callees of `fn.calls`, which `FnBuild.calleesWithin` needs to show that no symbol the body
  calls as a function is a C entry with a hidden result.
