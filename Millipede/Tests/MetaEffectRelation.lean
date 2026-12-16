module

public import Millipede.Meta

/-!
# Relations and atomicity of effectful, generic and slice functions

`observe` is lent guarded counters and calls the world through an extern, a join and a loop that
carries the world, and `mp def` proves its `keeps` over the effectful normal form. `observeTwice`
calls it three times, and its proof reads the callee's relation from the callee's postcondition.
`ticker` is a program whose step calls the world, so it publishes `ticker.StepKeeps`, which the
example after it reads across every step of a run with `Runs.rel`.

`advanceTwice` calls an effectful function twice, and the proof of its `keeps` reads the second
call's precondition from the first call's postcondition, and the admission of the cursor the first
call gives back, which holds a `usize`, from the callee's signature. `twoLaps` reads the
precondition of its second effectful call from the postcondition of a pure callee. `advanceJoin`
moves the cursor after a join whose branches move it, and `advanceLoop` moves it in a loop whose
`invariant` clause bounds its position and counts the events since the loop began, so both
proofs read each move's precondition from what the join or the clause carries.

`claim` is atomic and asks the world before it validates, so on `err` its table is as it was while
the world has advanced, and `claimAll` validates in a loop that calls the world before it calls
`claim` last. `raiseAll` is generic over a length and publishes `keeps` for every length, which
`raiseRow` reads at length 2, and `fillIf` is atomic for every element type and length, which
`fillFour` reads at one instance. `putAt` and `zeroIfSmall` are atomic over an exclusive slice,
whose clause says the array it gives back is the slice's own elements.

The refusals name the write before an `err` in an effectful function, a slice lent to an atomic
callee, and a write through a slice lent to a function that is not atomic. `#mp_open` confirms
that every theorem of the module is proved.

The suite catches a seeded bug: when `withClause` left the relation out of an effectful function's
postcondition, `observeTwice.keeps` and `rootStep.keeps` were left unproved and the build failed.
When `bindJoin_tracks` dropped the hypothesis that names the join's result, `advanceJoin.keeps`
was left unproved and the build failed.
-/

set_option experimental.vcgen true

namespace MetaEffectRelation

open Millipede

mp extern c "mp_tick" tick (x : UInt64) stack 32 cost 64 : UInt64

/-- A counter that only rises. This is data. -/
public structure Tally where
  val : UInt64
  deriving Data

mp def Tally.raise (m : &mut Tally) (v : UInt64)
    ensures m.val.toNat ≤ m'.val.toNat ∧ v ≤ m'.val.toNat : Unit := do
  if m.val < v then
    m.val := v

mp guard Tally ops [Tally.raise] rel fun a b => a.val.toNat ≤ b.val.toNat

/-- A counter and a word. This is data. -/
public structure Counters where
  hits : Tally
  misses : UInt64
  deriving Data

mp guard Counters

-- an effectful function lent the counters, through an extern, a join and a loop that carries
-- the world
mp def observe (c : &mut Counters) : Unit := do
  let v := tick 0
  Tally.raise (&mut c.hits) v
  if v == 3 then
    c.misses := c.misses +% 1
  let w := tick 1
  for _ in 0...<4 do
    let u := tick w
    Tally.raise (&mut c.hits) u

#check (observe.keeps : ∀ ctx, ctx.env.Meets ctx.width observe.specs → ∀ world c,
  observe.sig.admitsArgs ctx.width [Data.toVal c] = true → observe.Pre c →
  ∀ r, observe ctx world c = some r → Guarded.rel c r.2.1)

-- an effectful caller reads the relation of an effectful callee from its postcondition, across
-- a join that calls the world
mp def observeTwice (c : &mut Counters) : Unit := do
  observe (&mut c)
  if c.misses == 2 then
    observe (&mut c)
  observe (&mut c)

#check (observeTwice.keeps)
#check (observeTwice.spec)

/-! ## Contracts in the relation -/

/-- A position among eight, with a counter that only rises. This is data. -/
public structure Cursor where
  hits : Tally
  pos : usize
  deriving Data

mp guard Cursor

-- move the position on by one, while it is below eight, after asking the world
mp def advance (c : &mut Cursor) requires c.pos ≤ 8 ensures c'.pos ≤ 8 ∧ events.length = 1 :
    Unit := do
  let v := tick 0
  Tally.raise (&mut c.hits) v
  if c.pos < 8 then
    c.pos := c.pos + 1

-- the second move's precondition comes from the first's postcondition, and the cursor it is
-- passed, which holds a size, is admitted because the first call gave it back
mp def advanceTwice (c : &mut Cursor) requires c.pos ≤ 8 ensures c'.pos ≤ 8 : Unit := do
  advance (&mut c)
  advance (&mut c)

#check (advanceTwice.keeps)
#check (advanceTwice.spec)

-- the last move's precondition holds after a join whose branches move, as both branches'
-- calls ensure, and the cursor each branch gives back is admitted
mp def advanceJoin (c : &mut Cursor) (twice : Bool) requires c.pos ≤ 8 ensures c'.pos ≤ 8 :
    Unit := do
  if twice then
    advance (&mut c)
    advance (&mut c)
  else
    advance (&mut c)
  advance (&mut c)

#check (advanceJoin.keeps)
#check (advanceJoin.spec)

-- each move's precondition comes from the loop's clause, which the proof of the relation carries
-- too, and the clause counts the events since the loop began
mp def advanceLoop (c : &mut Cursor) requires c.pos ≤ 8
    ensures c'.pos ≤ 8 ∧ events.length ≤ 5 : Unit := do
  for _ in 0...<4 invariant pref _ => c'.pos ≤ 8 ∧ events.length = pref.length do
    advance (&mut c)
  advance (&mut c)

#check (advanceLoop.keeps)
#check (advanceLoop.spec)

/-- A lap counter beside a counter that only rises. This is data. -/
public structure Gauge where
  hits : Tally
  lap : UInt64
  deriving Data

mp guard Gauge

-- run one lap from the start, after asking the world
mp def lap (g : &mut Gauge) requires g.lap = 0 ensures g'.lap = 1 : Unit := do
  let v := tick 1
  Tally.raise (&mut g.hits) v
  g.lap := 1

-- put the lap counter back at the start
mp def restart (g : &mut Gauge) ensures g'.lap = 0 : Unit := do
  g.lap := 0

-- the second lap's precondition comes from the postcondition of the pure `restart`
mp def twoLaps (g : &mut Gauge) requires g.lap = 0 ensures g'.lap = 1 : Unit := do
  lap (&mut g)
  restart (&mut g)
  lap (&mut g)

#check (twoLaps.keeps)
#check (twoLaps.spec)

/-! ## A program whose step calls the world -/

/-- The root of a ticker. This is data. -/
public structure Root where
  limit : UInt64
  counts : Counters
  deriving Data

mp guard Root frozen [limit]

public mp def rootInit (r : &mut Root) : Unit := do
  r.limit := 10
  let _ := tick 2

public mp def rootStep (r : &mut Root) : Unit := do
  if r.counts.misses < r.limit then
    observe (&mut r.counts)

mp program ticker (root : Root) init rootInit step rootStep invariant fun r => r.limit = 10

#check (ticker.step_keeps : ticker.StepKeeps)

-- the frozen field keeps its value, and the counter only rises, across steps that call the world
example (ctx : Core.Ctx) (meets : ctx.env.Meets ctx.width rootStep.specs) (a b : Root × World)
    (h : Runs (rootStep ctx) (Guard.Ready rootStep.sig rootStep.Pre ctx.width) a b) :
    b.1.limit = a.1.limit ∧ a.1.counts.hits.val ≤ b.1.counts.hits.val := by
  have rel := h.rel (ticker.step_keeps ctx meets)
  simp only [Root.guarded_rel, Counters.guarded_rel, Tally.guarded_rel] at rel
  exact ⟨rel.1.symm, UInt64.le_iff_toNat_le.mpr rel.2⟩

/-! ## Failure atomicity of effectful functions -/

/-- A small table. This is data. -/
public structure Cells where
  vals : Arr UInt64 4
  used : Arr Bool 4
  deriving Data

-- ask the world for a slot, and fill it only when the answer names a free one; on `err` the
-- table is as it was, though the world has advanced by the call
mp def atomic claim (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  let k := tick v
  if k ≥ 4 then return err ()
  let i := k.toUsize
  if c.used[i] then return err ()
  c.used[i] := true
  c.vals[i] := v
  return ok ()

#check (claim.atomic)
#check (claim.spec)

-- an atomic caller of an effectful atomic function, which validates in a loop that calls the
-- world before it commits
mp def atomic claimAll (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  for _ in 0...<2 do
    let k := tick v
    if k == 0 then return err ()
  match claim (&mut c) v with
  | err e => return err e
  | ok _ =>
    c.vals[0] := v
    return ok ()

#check (claimAll.atomic)
#check (claimAll.spec)

/-! ## Refusals -/

/-- error: `MetaEffectRelation.late` is marked `atomic`, but `return err ()`, which may give `err`, can follow the assignment to `c.vals[0]`; validate before the first write, and call an atomic function last or `match` on its result -/
#guard_msgs in
public mp def atomic late (c : &mut Cells) (v : UInt64) : Result Unit Unit := do
  c.vals[0] := v
  let k := tick v
  if k == 0 then return err ()
  return ok ()

-- the length of a row
variable {n : Nat}

-- a generic function lent a row of tallies, whose `keeps` holds for every length
mp def raiseAll (a : &mut (Arr Tally n)) (v : UInt64) : Unit := do
  for i in 0...<n do
    Tally.raise (&mut a[i]) v

#check (raiseAll.keeps)

/-- A row of tallies. This is data. -/
public structure Row where
  ts : Arr Tally 2
  deriving Data

mp guard Row

-- a caller lends its row to an instance of it
mp def raiseRow (r : &mut Row) : Unit := do
  raiseAll (&mut r.ts) 7
  raiseAll (&mut r.ts) 9

#check (raiseRow.keeps)

-- the type of the elements of a row
variable {T : Type}

-- a generic atomic function: it fills the row only when the flag allows it
mp def atomic fillIf (a : &mut (Arr T n)) (x : T) (ok_ : Bool) : Result Unit Unit := do
  if !ok_ then return err ()
  for i in 0...<n do
    a[i] := x
  return ok ()

#check (fillIf.atomic)
#check (fillIf.spec)

-- an atomic caller of an instance of it
mp def atomic fillFour (a : &mut (Arr UInt64 4)) (v : UInt64) : Result Unit Unit := do
  if v == 0 then return err ()
  fillIf (&mut a) v true

#check (fillFour.atomic)

/-! ## Failure atomicity of exclusive slices -/

-- write one element of a slice after checking the index
mp def atomic putAt (s : &mut [UInt64]) (i : usize) (v : UInt64) : Result Unit Unit := do
  if i ≥ s.len then return err ()
  s[i] := v
  return ok ()

#check (putAt.atomic)

-- check every element in a loop before writing any
mp def atomic zeroIfSmall (s : &mut [UInt64]) (bound : UInt64) : Result Unit Unit := do
  for i in 0...<min s.len 8 do
    if s[i] > bound then return err ()
  for i in 0...<min s.len 8 do
    s[i] := 0
  return ok ()

#check (zeroIfSmall.atomic)

-- a slice lent to an atomic callee is given back unchanged on `err`, which leaves the array as
-- it was
mp def atomic putMiddle (a : &mut Arr UInt64 4) (v : UInt64) : Result Unit Unit :=
  zeroIfSmall (&mut a[1...<3]) v

#check (putMiddle.atomic)

public mp def zeroSlice (s : &mut [UInt64]) : Unit := do
  for i in 0...<min s.len 8 do
    s[i] := 0

-- a call that lends a slice of an exclusive parameter writes it
/-- error: `MetaEffectRelation.zeroThenCheck` is marked `atomic`, but `return err ()`, which may give `err`, can follow the call of `MetaEffectRelation.zeroSlice`, which writes `a`; validate before the first write, and call an atomic function last or `match` on its result -/
#guard_msgs in
public mp def atomic zeroThenCheck (a : &mut Arr UInt64 4) (v : UInt64) : Result Unit Unit := do
  zeroSlice (&mut a[0...<2])
  if v == 0 then return err ()
  return ok ()

/-- info: every theorem of this module's functions is proved -/
#guard_msgs in
#mp_open

end MetaEffectRelation
