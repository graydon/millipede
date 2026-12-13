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
and that the ledger lists. The headlines still cover only programs that call no C.

`Link.Pending.CCall.Statement` is proved for x86-64, AArch64 and RISC-V 64 by
`Link.Compose.x64_ccall`, `a64_ccall` and `rv64_ccall`, from `Lower.Sim.cCallMeaning_realises`. The headline for a program that calls C is stated as
`Link.Headline.CStatement` in `Link/CTable.lean` and is not proved.

- Prove `Headline.CStatement` by running `Compose.link_headline` over the machine environment
  `withC env entries` in place of `loadEnv`. `ProgramCode.noC` then comes from `CApart`, and the
  fields `made`, `entry` and `stackRoom` of `ProgramCode.CFn` come from `CLinked`,
  `Steps.cDefined` and the C function's declared `stack`. `Headline.Statement` should then follow
  as the case with no C.
- Let `linkUnits` leave C symbols unresolved, with absolute addresses given in `LinkOptions`.
  Today a C function must be a unit that declares nothing, linked in the same call, which
  `Tests/CLink.lean` uses as a stand-in for the system linker. That means changing
  `Linker.resolve` and its proofs in `LinkProofs`.
- A call of an imported Millipede function at a signature with a hidden result keeps the word
  convention on AArch64 and RISC-V, which differs from AAPCS64 and the RISC-V convention. That
  is right for a Millipede callee, and wrong for a C function imported that way. `mp_y_triple`
  and `mp_y_hidden8` of `Tests/AbiCases.lean` are left out of the fixed-width harness for this
  reason. A call through `extern c` follows the platform's convention.
- `Pending.Cost.Statement` takes `∀ sym ∈ fn.sourceCalls, program.Realises sym` besides the
  callees of `fn.calls`, which `FnBuild.calleesWithin` needs to show that no symbol the body
  calls as a function is a C entry with a hidden result.

## Cleanup

- `Link/Stub.lean` keeps three definitions that duplicate the generic ones of `ReactorRun`, joined
  by lemmas in `Target/X64/ReactorRun.lean`. Restating the x86-64 stub proof over `ReactorCode`
  removes them.
- `Backend/SelCount.lean`'s `OneStep` does not fit RISC-V, where a taken long branch is two steps,
  so RISC-V proves its plain runs with a local `machine_exact`. Stating `OneStep` for plain steps
  only would let both targets share it.
