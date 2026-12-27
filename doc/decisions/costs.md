# Declared costs

These notes cover how a function's declared cost is computed from its code and how callees are
charged. The standing rule on cost and stack bounds is in `doc/decisions.md`, under "Budgets", and
`doc/REFERENCE.md` describes the forms under "Resource bounds".

## The cost of a function's own code

- The loops that copy or zero an aggregate wider than 64 bytes charge one unit of cost per word, so
  every cycle of a function's code charges cost and `Lin.tickSpan` exists for every function `lower`
  accepts. The compile refuses a function without it.
- `Lower.statement` bounds a run's units of cost by `Lower.tickBound`, `(work + 1) * (stepBound +
  2)`, with `work` the words of all the function's copy and zero loops, `Flat.Fn.work`. The sum is
  cruder than the most one node copies, but it needs no argument about which types a node copies.
- The cost model is `16 + 16 * words` instructions a node and 64 at entry. A word keeps 16 because a
  literal of bytes takes two instructions per byte. `checkCodeLength` checks code against the model,
  because a generic declaration estimates its instances' code by it.
- `Exp.loop` takes a number as its static limit, so a loop bounded by a slice's run-time length has
  `sizeMax` as its limit in the static bound. The bound in the sizes below is what tightens it.

## Callees charged by how often they can be called

- A declared cost is `2 * length + (ticks + 1) * span * (2 * maxInstrLen) + calls.entry +
  calls.perTick * ticks` (computed by `Driver.bounds` and bounded by `Link.machineBound`),
  counting `2 * length` for the prologue and `(ticks + 1) * span` steps of Lin at `2 * maxInstrLen`
  each, plus the callees' entry and per-tick charges. Costs add along a chain of calls rather than
  multiply.
- `Backend.SelectCorrectWithin` bounds the callees' steps by a potential of the Lin code,
  `Lin.CallsBounded`, which falls along each instruction by at least its callee's cost and rises by
  at most `perTick` per unit of cost charged and `perStep`. A potential needs no knowledge of loops,
  because a run reaches an instruction on no cycle at most once and every cycle charges cost.
- `Lin.callBound` computes the potential by relaxing longest paths, trying as `perTick` the sum of
  the costs of callees on cycles divided by 32 down to 1 and keeping the least the check accepts.
  None of it is trusted: `Lin.checkCalls` checks the potential, `Lin.callBound_bounded` proves the
  check sound, and the compile refuses a function whose potential fails.
- A callee's symbolic terms are multiplied by `tickBound + 1`, since a run reaches an instruction at
  most once between two units of cost.
- `FnBuild.coreWithin` takes as hypotheses that the functions a body calls realise their
  declarations, because the proof needs that and not merely that each callee is Millipede's or C's.
- The generic declaration estimates each quantity of the code from the body: the length by the cost
  model's allowance for one pass, the span by one node and an entry, the units of cost by
  `Lower.tickBound` with no copy loop, and the calls by each callee's cost, again per unit for a
  call in a loop. The whole is doubled, because an instance's own declaration rounds up to a power
  of two, which the instances of `SortedVec` exceeded without it. An instance whose code exceeds the
  estimate is refused. Generic declarations therefore overstate: the instances of `generic` and
  `stack` that call nothing declare 100 to 1,600 times their code's cost.

## Cost in the sizes of the arguments

- `Core.Exp.sized` bounds the steps of a Core term by a `Core.SizeLin`, a constant plus a
  coefficient per argument's size, where `Core.Val.size` is a scalar's number or an array's or
  slice's length. `Core.Fn.steps_le_sized` proves it of a body, `Lower.tickBoundAt` takes the
  smaller of the static bound and this one at a call's arguments, and the driver declares
  `Core.Decl.sizeCost`, which `Link.FnBuild.coreWithinSized` proves the code keeps.
- The analysis tracks facts that bound a variable by a `Core.SizeLin`. A parameter's cell has one, a
  `let` of a known variable or its length inherits one, and a constant is one. A loop whose upper
  bound is known, or which tests `min e n` with a known snapshot of `e`, counts that size times its
  body. A loop whose body's bound grows with the sizes counts its static bound, so bounds stay
  linear and a nested loop over a slice is counted statically.
- A fact survives a term that calls nothing, assigns no known variable whole and writes nothing
  behind a reference, `Core.Exp.keeps`; element and field writes keep sizes. A call that passes
  nothing exclusive keeps the facts too.
- The headline keeps one number per symbol. `RealisesWithin`, `CalleesWithin` and `Lin.callBound`
  take a callee's cost as a number, and the sized bound reaches only one function's realisation,
  `RealisesCoreAt`. A declaration has `sizeCost` only when its cost is a number.
- A caller charges a callee with `sizeCost` that cost at the static bounds of what its calls pass,
  when that is less than the declared cost. `Core.Exp.sites` lists each call with a static bound on
  each value it passes; a reference passes the value it names and has none.
  `Core.Fn.meaning_restrict` proves a function means the same in an environment narrowed to its
  sites' bounds, for arguments without references, and `Core.PassOk` asks a known cell to hold no
  reference, since a slice parameter passed one would pass the value it names; `FnBuild.charged`
  charges the narrowed callees, and `ProgramCode.Realises.sized` is the callee's side. `DeclCovers`
  asks a unit's `sizeCost` to be no less than the function's.
- For `Udp.crc32`, the coefficient `16384` per unit of cost equals `span · 2 · length`, rounded
  by the formula rather than by rounding up the total. `doc/agents/NEXT.md` says what would
  tighten it, and why the `cost` clause of `mp def` stays separate from the driver's declaration.
- In `Examples/Net/CrcRecords.lean`, `recordCrc` passes `Udp.crc32` a 64-byte slice, which is
  charged `16384 * 66` instructions instead of `crc32`'s `2^30` declared cost, so `recordCrc`
  declares `2^30`, most of it from `crcTab.make`'s `2^29` to build the table at each call, and
  `recordsStep` declares `2^31`.
