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
  constant that bounds such loops, so the declared cost of a function with such a loop means
  little. `Core.Decl.sizeCost` is a second bound, linear in the sizes of the arguments, which
  `Link.FnBuild.coreWithinSized` proves a function's code keeps; the CRC-32 of
  `Examples/Udp.lean` declares 2^31 steps, and `32768 + 32768 * s.len` in the sizes. The
  headline's step bound still uses the numbers: `RealisesWithin`, `CalleesWithin` and
  `Lin.callBound` take one number per symbol, so a caller charges a callee its declared cost.
  Carrying `sizeCost` through them needs the sizes of a callee's arguments at each call site, and
  `ProgramCode.Realises` and the headline's bound need the sizes of the entry's arguments.
- `Core.Exp.sized` counts a loop by an argument's size only when its upper bound, or the variable
  its first test compares the counter with, is no larger than an argument, and its body's bound
  does not itself grow with the sizes. The second form, `for i in 0...<min s.len n`, also needs a
  body that calls nothing and assigns no such variable. A loop of that form that calls a
  function, a loop nested in a loop over a slice and a loop over a slice held in a field still
  count their static bound.
- A generic declaration estimates its instances' code from the cost model, so the instances of
  the examples that call nothing declare 100 to 1,600 times their code's cost, and an instance
  whose code exceeds the estimates, such as one with copy loops, is refused. Bounds on the span
  and length of each node's code, which the lowering knows, would make the estimate tighter and
  sound.
- The `cost` clause of `mp def` and the elaborator's `f.cost` are checked against
  `Core.Fn.costBound` under the cost model, while the declaration the driver gives the function,
  which the headline's step bound uses, is the bound its code keeps. The reference manual's
  section on declared cost describes the first, and the two should become one: the clause could
  be checked against `Core.Decl.sizeCost`, once the elaborator sees the driver's declaration and a
  clause's named quantities map to argument sizes.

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
  such a signature gets its words in the wrong registers, while RISC-V and x86-64 conform. The fix
  makes the argument registers a function of the callee's signature. `Lin.Fn` records whether its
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
