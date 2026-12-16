module

public import Millipede.Meta

/-!
# Tests of guarded places

A counter and a budget, which copy `Millipede.Lib.Mono` because a test does not import the
library's programs, a transition field, a write-once cell and a frozen field are each written the
ways their guards allow, and `mp def` proves `f.keeps` of each function lent one, through loops and
calls. Each refusal below is a seeded breach of a rule: deleting its check from
`Meta/Relation.lean` or `Meta/Keeps.lean` makes its `#guard_msgs` fail. A move that the transition
relation does not allow, or a fill of a cell that may be full, leaves the specification unproved,
and deleting the `require` that `guardedAssign?` puts before such an assignment makes that
`#guard_msgs` fail too. The suite caught a bug while it was written: `mp guard` declared
`Quota.guarded_rel` in the current namespace a second time, as
`MetaRelation.MetaRelation.Quota.guarded_rel`, so the example that spends a quota could not name
it.
-/

set_option experimental.vcgen true

namespace MetaRelation

open Millipede

/-- A counter that only rises. This is data. -/
public structure Tally where
  val : UInt64
  deriving Data

mp def Tally.incr (m : &mut Tally) requires m.val < 18446744073709551615
    ensures m'.val.toNat = m.val.toNat + 1 : Unit := do
  m.val := m.val + 1

mp def Tally.raise (m : &mut Tally) (v : UInt64)
    ensures m.val.toNat ≤ m'.val.toNat ∧ v ≤ m'.val.toNat : Unit := do
  if m.val < v then
    m.val := v

mp guard Tally ops [Tally.incr, Tally.raise] rel fun a b => a.val.toNat ≤ b.val.toNat

/-- A quota that only falls. This is data. -/
public structure Quota where
  left : UInt64
  deriving Data

mp def Quota.spend (b : &mut Quota) (k : UInt64) requires k ≤ b.left.toNat
    ensures b'.left.toNat + k = b.left.toNat : Unit := do
  b.left := b.left - k

mp guard Quota ops [Quota.spend] rel fun a b => b.left.toNat ≤ a.left.toNat

/-- A pair of counters and a word. This is data. -/
public structure Counters where
  hits : Tally
  peak : Tally
  misses : UInt64
  deriving Data

mp guard Counters

-- a loop that counts, through calls of the counter's operations
mp def count (c : &mut Counters) (n : UInt64) : Unit := do
  for _ in 0...<8 do
    if c.hits.val < 1000 then
      Tally.incr (&mut c.hits)
    c.misses := c.misses +% n
  Tally.raise (&mut c.peak) c.hits.val

#check (count.keeps : ∀ c n r, count c n = some r → Guarded.rel c r.2)

-- a caller lent the counters keeps them through `count`
mp def countTwice (c : &mut Counters) : Unit := do
  count (&mut c) 1
  count (&mut c) 2

#check (countTwice.keeps : ∀ c r, countTwice c = some r → Guarded.rel c r.2)

-- a quota spent in a loop only falls
mp def spendAll (b : &mut Quota) : Unit := do
  for _ in 0...<4 do
    if 2 ≤ b.left then
      Quota.spend (&mut b) 2

example (b : Quota) (r : Unit × Quota) (h : spendAll b = some r) : r.2.left ≤ b.left := by
  have := spendAll.keeps b r h
  simp only [Quota.guarded_rel] at this
  exact UInt64.le_iff_toNat_le.mpr this

-- two places lent at once, each tracked across the joins of the two `if`s
mp def both (m : &mut Tally) (b : &mut Quota) (k : UInt64) : Unit := do
  if k ≤ b.left then
    Quota.spend (&mut b) k
  if m.val < 1000 then
    Tally.incr (&mut m)

#check (both.keeps : ∀ m b k r, both m b k = some r →
  Guarded.rel m r.2.1 ∧ Guarded.rel b r.2.2)

/-- A door. This is data. -/
public inductive Door where
  | shut
  | ajar
  | gone
  deriving Data

/-- The moves of a door. -/
public inductive Door.Step : Door → Door → Prop where
  | open_ : Step .shut .ajar
  | close : Step .ajar .shut
  | remove : Step .ajar .gone

mp guard Door step Door.Step

/-- A room with a door. This is data. -/
public structure Room where
  door : Door
  visits : UInt64
  deriving Data

mp guard Room

-- each move is decided in the arm that fixes the door's state
mp def swing (r : &mut Room) : Unit := do
  match r.door with
  | .shut => r.door := .ajar
  | .ajar => r.door := .shut
  | .gone => r.visits := r.visits +% 1

#check (swing.keeps : ∀ r res, swing r = some res → Guarded.rel r res.2)
#check (swing.spec)

-- a move the relation does not allow leaves the specification unproved
#guard_msgs (drop warning) in
public mp def slam (r : &mut Room) : Unit := do
  match r.door with
  | .shut => r.door := .gone
  | _ => return

/-- error: Unknown constant `MetaRelation.slam.spec` -/
#guard_msgs in
#check slam.spec

/-- A cell that is filled once. This is data. -/
public inductive Peer where
  | unknown
  | at_ (addr : UInt64)
  deriving Data

mp guard Peer once

/-- A connection's view of its peer. This is data. -/
public structure Link where
  peer : Peer
  deriving Data

mp guard Link

mp def learn (l : &mut Link) (addr : UInt64) : Unit := do
  match l.peer with
  | .unknown => l.peer := .at_ addr
  | .at_ _ => return

#check (learn.spec)
#check (learn.keeps : ∀ l a r, learn l a = some r → Guarded.rel l r.2)

-- a cell that may be full is not filled
#guard_msgs (drop warning) in
public mp def overwrite (l : &mut Link) (addr : UInt64) : Unit := do
  l.peer := .at_ addr

/-- error: Unknown constant `MetaRelation.overwrite.spec` -/
#guard_msgs in
#check overwrite.spec

/-! ## Refusals -/

/-- error: `c.hits.val` lies inside `c.hits` of type MetaRelation.Tally, which changes only through the operations its guard lists -/
#guard_msgs in
mp def poke (c : &mut Counters) : Unit := do
  c.hits.val := 0

/-- error: `c` holds guarded data, so it is never written whole; its guarded parts change only by their guards' means -/
#guard_msgs in
mp def replaceAll (c : &mut Counters) (d : Counters) : Unit := do
  c := d

/-- A gauge whose `drop` is not among its guard's operations. This is data. -/
public structure Gauge where
  level : UInt64
  deriving Data

mp def Gauge.lift (g : &mut Gauge) requires g.level < 100
    ensures g'.level.toNat = g.level.toNat + 1 :
    Unit := do
  g.level := g.level + 1

public mp def Gauge.drop (g : &mut Gauge) : Unit := do
  g.level := 0

public mp def Gauge.read (g : Gauge) : UInt64 := g.level

/-- error: `MetaRelation.Gauge.read` is not lent a `MetaRelation.Gauge` by `&mut`, or has effects -/
#guard_msgs in
mp guard Gauge ops [Gauge.read] rel fun a b => a.level.toNat ≤ b.level.toNat

-- an operation whose contract does not imply the relation is refused, and the guard with it
#guard_msgs (drop error) in
mp guard Gauge ops [Gauge.lift, Gauge.drop] rel fun a b => a.level.toNat ≤ b.level.toNat

mp guard Gauge ops [Gauge.lift] rel fun a b => a.level.toNat ≤ b.level.toNat

/-- error: `g` holds guarded data, but `MetaRelation.Gauge.drop` publishes no relation for it: it is not one of the operations of the guard of MetaRelation.Gauge, and its declaration has no `keeps` -/
#guard_msgs in
mp def sneak (g : &mut Gauge) : Unit := Gauge.drop (&mut g)

/-! ## Frozen fields -/

/-- A root with a frozen setting. This is data. -/
public structure Root where
  limit : UInt64
  ticks : Tally
  deriving Data

mp guard Root frozen [limit]

mp def setLimit (r : &mut Root) : Unit := do
  r.limit := 10

public mp def rootInit (r : &mut Root) : Unit := setLimit (&mut r)

public mp def rootStep (r : &mut Root) : Unit := do
  if r.ticks.val < r.limit then
    Tally.incr (&mut r.ticks)

mp program ticker (root : Root) init rootInit step rootStep invariant fun r => r.limit = 10

#check (ticker.step_keeps : ticker.StepKeeps)

-- a frozen field keeps the value `init` gave it at every later step
example (a b : Root) (h : Steps rootStep a b) : b.limit = a.limit :=
  ((h.rel ticker.step_keeps).1).symm

/-- error: `MetaRelation.rootInit` writes a frozen field, directly or through a callee, which only `init` and the functions it calls may do -/
#guard_msgs in
mp program badTicker (root : Root) init rootInit step rootInit invariant fun _ => True

end MetaRelation
