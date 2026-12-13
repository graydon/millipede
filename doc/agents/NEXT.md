# Next steps for the headline theorem

This file lists the work that stands between the headline theorems and an unconditional result, in
the order it should be done, for whoever resumes it. `doc/claims/` names each open claim and what
blocks it, and `doc/PROOFS.md` describes what is proved.

## Tighter cost bounds

The headlines for x86-64, AArch64 and RISC-V 64 rest on no open claim of the passes, and the step
bound they keep is generous. A function's declared cost is `Driver.costFactor` times twice its
selected code, plus the declared cost of each callee called outside every cycle of its code once,
plus the sum of the costs of the callees called on cycles for each unit of cost the function may
charge, by `Lin.callBound`. Costs add along a chain of calls and multiply where a loop calls a
function, which a real run does too.

- A callee called in a loop is paid for each unit of cost the whole function charges, not for each
  iteration of its loop, so a function that does much work besides a short loop overstates the
  loop's calls. A rise per unit of cost for each loop would need the loops in Lin's code.
- The units of cost come from `Lower.tickBound`, in which a loop over a slice counts the large
  constant that bounds such loops, so a function with such a loop declares a cost that means
  little. Symbolic loop limits would make the bound linear in the input's length.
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
