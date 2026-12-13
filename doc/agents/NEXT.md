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
and that the ledger lists. The headlines still cover only programs that call no C.

`Link.Pending.CCall.Statement` is proved for x86-64 by `Link.Compose.x64_ccall`, from
`Lower.Sim.cCallMeaning_realises`. The headline for a program that calls C is stated as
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
- Prove `Pending.CCall.Statement` for AArch64 and RISC-V with `Pending.CCall.of_ofSig`, which
  should be short now that both machines call C.
- A C function that returns through a hidden result pointer cannot be called on AArch64 or
  RISC-V, because AAPCS64 passes that pointer in `x8` and the RISC-V convention does not return
  it, while Millipede's word convention passes it as the first argument and expects it back.
  `doc/claims/abi.md` records the gap.

## Cleanup

- `Link/Stub.lean` keeps three definitions that duplicate the generic ones of `ReactorRun`, joined
  by lemmas in `Target/X64/ReactorRun.lean`. Restating the x86-64 stub proof over `ReactorCode`
  removes them.
- `Backend/SelCount.lean`'s `OneStep` does not fit RISC-V, where a taken long branch is two steps,
  so RISC-V proves its plain runs with a local `machine_exact`. Stating `OneStep` for plain steps
  only would let both targets share it.
