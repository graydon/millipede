# Next steps

This file lists the work that stands between the headline theorems and an unconditional or tighter
result, and the gaps that the proofs of programs meet, for whoever resumes it. `doc/claims/` names
each open claim and what blocks it, and `doc/PROOFS.md` describes what is proved.

## Tighter cost bounds

The headlines and C headlines for all 6 targets (x86-64, AArch64, RISC-V 64, and RISC-V 32 on Linux, arm64 macOS, and x86-64 Windows) rest on no open claim of the passes, and the step bound they keep is generous. A function's declared cost is
`2 * length + (ticks + 1) * span * (2 * maxInstrLen) + calls.entry + calls.perTick * ticks`,
counting twice the selected code's length for the prologue, `(ticks + 1) * span` steps of Lin at
twice the longest selected pattern `maxInstrLen` each, plus the charge of each callee called outside
every cycle of its code once, plus the sum of the charges of the callees called on cycles for each
unit of cost the function may charge, by `Lin.callBound`. A callee's charge is its declared cost,
or its cost in the sizes of its
arguments at the static bounds of what the calls pass when that is less, `Driver.chargedCost`.

- The `cost` clause of `mp def` and the elaborator's `f.cost` are checked against
  `Core.Fn.costBound` under the cost model, while the headline's step bound uses the declaration
  the driver computes from the code. The two should become one: the clause could be checked
  against `Core.Decl.sizeCost`, once the elaborator sees the driver's declaration and a clause's
  named quantities map to argument sizes.
- The coefficient for each unit of cost, 32768 for each element of the CRC-32 of
  `Examples/Net/Udp.lean`, is `Link.machineBound`'s `span · 2 · length`, because `Backend.SelStep`'s
  `Reaches` bounds each step of Lin by twice the whole selected code. A bound for each Lin
  instruction from the code it selects to would replace the code's length by the longest
  instruction's, and would make a function of straight-line code, such as the 2^29 steps of
  `crcTab.make`, cost a multiple of its length rather than its square.
- A callee called in a loop is paid for each unit of cost the whole function charges, not for each
  iteration of its loop, so a function that does much work besides a short loop overstates the
  loop's calls. A rise per unit of cost for each loop would need the loops in Lin's code.
- A slice that ends at a parameter or at a number read from input passes no static bound, so its
  call is charged the callee's declared cost, and a caller declares only a number, so the bound in
  the sizes reaches one level of calls. Carrying it further needs a caller's cost in its arguments'
  sizes to include its callees' charges at sizes linear in its own, though the headline's bound
  needs nothing more, since a reactor's entry passes only its root.
- `Core.Exp.sized` counts a loop by an argument's size only when its bound is no larger than an
  argument and its body's bound does not grow with the sizes. A loop of the form
  `for i in 0...<min s.len n` that passes a call something exclusive, a loop nested in a loop over
  a slice, and a loop over a slice held in a field still count their static bound.
- A generic declaration estimates its instances' code from the cost model, so the instances of the
  examples that call nothing declare 100 to 1,600 times their code's cost, and an instance whose
  code exceeds the estimates is refused. Bounds on the span and length of each node's code, which
  the lowering knows, would make the estimate tighter and sound.

## Programs that call C

The C headline (`Link.Headline.CStatement` on Linux and arm64 macOS, and `X64.windowsCStatement` on x86-64 Windows) is proved for all 6 verified targets. `linkUnits`
takes C functions at given addresses, `cSymbols`, but `mp build` has no syntax to give them, since
nothing places C code at a fixed address of an executable that Millipede's linker writes. Such
syntax waits for a use that a test can run, such as routines in a boot ROM.

## Proofs of programs

The elaborator proves what it can of each function automatically, and the following gaps stop it
or force a proof by hand in the examples.

- Generic effectful functions publish no `keeps`, while concrete loop relation/world tracking
  (`Loop.runAuto` / `mp_auto_loops`) is now handled automatically.
- `mp def` adds `x < 2 ^ 32` to the precondition for each size passed by value, and a structure
  that holds a size bounds it in a ghost field. An invariant that every value of a run fits its
  type, carried through `Exp.sound`, would remove both.
- The label check over Core sees no types, and so gives a slice of a secret local array a secret
  length. A function that lends one passes the check only when it releases, and is then trusted.
  Seeing such a slice as fixed needs the array's length kept across whole writes and the calls that
  lend it.
- Constant time is checked at the source and tested on pairs of secrets, and no theorem states it.
  A statement over Core's steps and addresses comes first, and carrying it to the machine needs
  every pass to preserve a leakage trace.
- A generic serialiser can serialise a `T` only by copying `T`s, and a sticky writer takes bytes
  only, so a library such as DEFLATE needs interfaces, or generic `inline` functions, to write
  values of a type parameter.

## Open language and library ideas

- **Core constructs without surface syntax:** `Ty.slots` (needed for generational handles `Handle b`). (`Exp.borrow2` is now exposed in surface syntax via `let (x, y) := &mut (a[i], a[j])` and disjoint call-site borrows.)
- **Proof-shaped library/type candidates:** folding cursors (`FoldCursor`), branded slice indices
  (`Ix s`), arena-branded keys (`Key .brand`), wrapping sequence numbers (`Seq w`), affine clock
  points and differences (`At c u`), permutation-only slices (`&perm [T]`), enum-indexed `Table E T`,
  scoped acquisition (`with`/`onError`), and saturating `+|` / `-|` operators.
- **Language and checker open items:** runtime refinement check `?` returning `Result`, capability
  token ledger and per-function trace theorem, cross-module extern event-class agreement check,
  and the open owner decision on default linearity for user types.
