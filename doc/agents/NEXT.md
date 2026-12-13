# Next steps for the headline theorem

This file lists the work that stands between the headline theorems and an unconditional result, in
the order it should be done, for whoever resumes it. `doc/claims/` names each open claim and what
blocks it, and `doc/PROOFS.md` describes what is proved.

## Tighter cost bounds

The headlines for x86-64, AArch64 and RISC-V 64 rest on no open claim of the passes, and the step
bound they keep is generous. A function's declared cost is `Driver.costFactor` times twice its
selected code plus `Driver.costFactor` times each callee's declared cost, because
`Backend.select_correct_within` charges the largest callee's cost for every step of Lin rather than
for every call. A chain of calls therefore multiplies the factors of its functions.

- State in `Backend.SelTarget.SelectCorrectWithin` that a run makes at most as many calls as it
  takes steps of Lin, and charge each call its callee's cost once. A call is a Core node that
  charges a unit of cost, so the calls of a run are at most `Lower.tickBound`, and the declared
  cost would add the callees' costs times that bound instead of multiplying them by the factor.
- An instance of a generic function declares the cost its generic declaration computes under the
  cost model, and the compile checks the instance's cost under that model, `Driver.modelCost`, not
  under the bound its code keeps. A generic declaration of the code's bound needs a bound on the
  span and length of every instance's code.
- The `cost` clause of `mp def` and the elaborator's `f.cost` are checked against
  `Core.Fn.costBound` under the cost model, while the declaration the driver gives the function,
  which the headline's step bound uses, is the bound its code keeps. The reference manual's
  section on declared cost describes the first, and the two should become one.

## Programs that call C

The layers below the link handle C calls on every target. The C conformance assumption is
`Link.ProgramCode.CFn`, and `mp extern c` takes `cost` and `stack` clauses that bound its callers
and that the ledger lists.

`Link.Pending.CCall.Statement` is proved for x86-64, AArch64 and RISC-V 64 by
`Link.Compose.x64_ccall`, `a64_ccall` and `rv64_ccall`, from `Lower.Sim.cCallMeaning_realises`,
and the headline for a program that calls C, `Link.Headline.CStatement`, by
`Link.Compose.x64_cheadline`. `Compose.link_cheadline` proves it for any Linux target that proves
`LinkTarget.CFacts`.

- Prove `LinkTarget.CFacts` for AArch64 and RISC-V, whose `Pending.CCall.Statement` is proved;
  the rest of `X64.link_cfacts` is a lookup by address.
- `linkUnits` takes C functions at given addresses, `cSymbols`, but `mp build` has no syntax to
  give them, so a program built from Lean still links its C functions as objects.
- A call of an imported Millipede function at a signature with a hidden result keeps the word
  convention on AArch64 and RISC-V, which differs from AAPCS64 and the RISC-V convention. That
  is right for a Millipede callee, and wrong for a C function imported that way. `mp_y_triple`
  and `mp_y_hidden8` of `Tests/AbiCases.lean` are left out of the fixed-width harness for this
  reason. A call through `extern c` follows the platform's convention.
