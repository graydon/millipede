module

public import Millipede.Meta

/-!
# A table of sessions

`Sessions.Table` is the table of open sessions of a server, which maps a session's key to its value
in eight slots. A key lives in the slot its low three bits name, so the invariant `Table.Inv` says
that every used slot holds a key of its own slot, and a key is found without a search.

`insert`, `update` and `remove` are marked `atomic`. Each validates the request against the table
first and returns `err` before it writes anything, so `mp def` checks that shape and publishes
`∀ e, result = err e → t' = t` in each declaration. Their `ensures` clauses then speak of the
successful path alone: a call that gives `ok` keeps the invariant. `evict` cannot fail, and
`lookup` only reads. `SessionServer` composes them in another module.
-/

set_option experimental.vcgen true

namespace Millipede.Examples.Sessions

/-- The table: the key and value of each slot, and whether the slot is used. This is data. -/
public structure Table where
  /-- the key of each used slot -/
  keys : Arr UInt64 8
  /-- the value of each used slot -/
  vals : Arr UInt64 8
  /-- whether each slot holds a session -/
  used : Arr Bool 8
  deriving Data

/-- Every used slot holds a key whose low three bits name the slot. -/
@[expose] public def Table.Inv (t : Table) : Prop :=
  ∀ i < 8, t.used[i]? = some true → (t.keys[i]?).map (·.toNat % 8) = some i

/-- A table whose values change keeps the invariant. -/
@[grind ←] public theorem Table.Inv.vals {t : Table} {vals : Arr UInt64 8} (h : t.Inv) :
    Table.Inv { keys := t.keys, vals, used := t.used } := h

/-- A table that frees a slot keeps the invariant. -/
@[grind ←] public theorem Table.Inv.free {t : Table} {vals : Arr UInt64 8} {i : Nat}
    {hi : i < 8} (h : t.Inv) :
    Table.Inv { keys := t.keys, vals, used := t.used.set i false hi } := by
  intro j hj hu
  -- the freed slot is not used, and every other slot is as it was
  by_cases hji : i = j
  · simp [hji] at hu
  · simp only [Vector.getElem?_set_ne hi hji] at hu
    exact h j hj hu

/-- A table that fills a slot with a key of that slot keeps the invariant. -/
@[grind ←] public theorem Table.Inv.fill {t : Table} {vals : Arr UInt64 8} {i : Nat}
    {k : UInt64} {hi : i < 8} (h : t.Inv) (hslot : k.toNat % 8 = i) :
    Table.Inv { keys := t.keys.set i k hi, vals, used := t.used.set i true hi } := by
  intro j hj hu
  -- the filled slot holds `k`, and every other slot is as it was
  by_cases hji : i = j
  · simp [← hji, hslot]
  · simp only [Vector.getElem?_set_ne hi hji] at hu ⊢
    exact h j hj hu

-- the slot of a key
mp def slot (k : UInt64) ensures result = k % 8 : usize := (k % 8).toUsize

-- open a session under the key `k` with the value `v`, which fails when the key's slot is used
public mp def atomic insert (t : &mut Table) (k v : UInt64)
    ensures result = ok () → t.Inv → t'.Inv : Result Unit Unit := do
  let i := slot k
  if t.used[i] then return err ()
  t.used[i] := true
  t.keys[i] := k
  t.vals[i] := v
  return ok ()

-- give the session of key `k` the value `v`, which fails when it is not open
public mp def atomic update (t : &mut Table) (k v : UInt64)
    ensures result = ok () → t.Inv → t'.Inv : Result Unit Unit := do
  let i := slot k
  if !t.used[i] || t.keys[i] != k then return err ()
  t.vals[i] := v
  return ok ()

-- close the session of key `k`, which fails when it is not open
public mp def atomic remove (t : &mut Table) (k : UInt64)
    ensures result = ok () → t.Inv → t'.Inv : Result Unit Unit := do
  let i := slot k
  if !t.used[i] || t.keys[i] != k then return err ()
  t.used[i] := false
  return ok ()

-- close the session of key `k` if it is open
public mp def evict (t : &mut Table) (k : UInt64) ensures t.Inv → t'.Inv : Unit := do
  let i := slot k
  if t.used[i] && t.keys[i] == k then
    t.used[i] := false

-- the value of the session of key `k`, or `err` when it is not open
public mp def lookup (t : &Table) (k : UInt64) : Result Unit UInt64 := do
  let i := slot k
  if !t.used[i] || t.keys[i] != k then return err ()
  return ok t.vals[i]

end Millipede.Examples.Sessions

mp unit
