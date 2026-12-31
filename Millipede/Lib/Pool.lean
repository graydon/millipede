module

public import Millipede.Meta

/-!
# The pool arena

A pool arena hands out cells and takes them back. `Pool8` is a pool of eight words, which holds
the cells and a flag for each cell that says whether it is full. A key is the index of a full
cell, and `Pool8.Owns p k` says that the cell of key `k` in the pool `p` is full.

- `alloc` stores a word in the lowest empty cell and returns `ok` with its key, or `err` when
  every cell is full, so exhaustion is handled by the caller.
- `get` reads the cell of a key and `free` empties it and returns its word, and both carry the
  obligation `Owns p k`, so they make no test when the program runs.

A key is an ordinary size, and the contracts keep the keys apart: `alloc` returns a key whose
cell it made full, and `free` ensures that the cell of its key is no longer full, so a use of a
key after `free` fails its obligation.
-/

set_option experimental.vcgen true

namespace Millipede.Lib

/-- A pool arena of eight words: the cells and whether each one is full. This is data. -/
public structure Pool8 where
  /-- the cells, of which those flagged full hold values -/
  cells : Arr UInt64 8
  /-- whether each cell is full -/
  full : Arr Bool 8
  deriving Data

namespace Pool8

/-- The cell of key `k` in the pool `p` is full. -/
@[expose]
public def Owns (p : Pool8) (k : Nat) : Prop :=
  p.full[k]? = some true

/-- What `alloc` leaves when it hands out key `k` from `p`, giving `q`: the cell of `k` is full
and holds `v`, and every other cell is as full as it was. This is proof-only evidence. -/
public structure AllocOk (p : Pool8) (v : UInt64) (k : Nat) (q : Pool8) : Prop where
  /-- the handed-out key is a valid cell index -/
  lt : k < 8
  /-- the handed-out cell is full in the resulting pool -/
  owns : q.Owns k
  /-- the handed-out cell stores `v` -/
  cell : q.cells[k]? = some v
  /-- every other cell keeps its occupancy from `p` -/
  frame : ∀ j, j ≠ k → (q.Owns j ↔ p.Owns j)

set_option mp.autoProve false in
public mp def alloc (p : &mut Pool8) (v : UInt64) ensures
  (∀ k,
      result = ok k →
        k < 8 ∧
          p'.Owns k ∧ (p'.cells[k]?).map (·.toNat) = some v ∧ ∀ j, j ≠ k → (p'.Owns j ↔ p.Owns j)) ∧
    (result = err () → p' = p ∧ ∀ j < 8, p.Owns j) :
  Result Unit usize := do
  -- the cells before the counter are full, until a key is found
  for i in 0...<8
      invariant pref _ =>
      (result = none → p' = p ∧ ∀ j < pref.length, p.Owns j) ∧
        ∀ r, result = some r → ∃ k, r = ok k ∧ AllocOk p v k p' do
    if !p.full[i] then
      p.full[i] := true
      p.cells[i] := v
      return ok i
  return err ()

/-- A key handed out with `AllocOk` meets `alloc`'s postcondition, unpacking its fields directly. -/
public theorem alloc_post_ok {p q : Pool8} {v : UInt64} {k : Nat} (h : AllocOk p v k q) :
    alloc.Post p v (ok k) q := by
  have hlt := h.lt
  have hown := h.owns
  have hcell := h.cell
  have hframe := h.frame
  simp_all [alloc.Post, Owns]

/-- An `err` that leaves a pool whose cells are all full meets `alloc`'s postcondition, because the
success branch is vacuous. -/
public theorem alloc_post_err {p : Pool8} {v : UInt64} (h : ∀ j < 8, p.Owns j) :
    alloc.Post p v (err ()) p := by simp_all [alloc.Post]

/-- Unfold `AllocOk` into its four component facts for simplification. -/
private theorem allocOk_iff {p q : Pool8} {v : UInt64} {k : Nat} :
    AllocOk p v k q ↔
      k < 8 ∧ q.Owns k ∧ q.cells[k]? = some v ∧ ∀ j, j ≠ k → (q.Owns j ↔ p.Owns j) := by
  constructor
  · intro h
    exact ⟨h.lt, h.owns, h.cell, h.frame⟩
  · intro h
    obtain ⟨hlt, hown, hrest⟩ := h
    obtain ⟨hcell, hframe⟩ := hrest
    exact ⟨hlt, hown, hcell, hframe⟩

mp prove alloc by
  mp_vcgen
  -- after the loop: a key found meets the postcondition, and no key means every cell was full
  case loop_exit.i =>
    obtain ⟨k, rfl, hok⟩ := hinv.2.2 _ ‹_›
    exact alloc_post_ok hok
  case loop_exit.i =>
    obtain ⟨rfl, hall⟩ := hinv.2.1 ‹_›
    exact alloc_post_err fun j hj => hall j (by simpa [Range.toList] using hj)
  -- an iteration finds the first empty cell, or counts one more full cell
  mp_case loop_step =>
    have := Range.split_usize hsplit
    simp_all [allocOk_iff, Owns, Vector.getElem?_set]
    grind
  all_goals grind

public mp def get (p : &Pool8) (k : usize) requires k < 8 ∧ p.Owns k ensures
  (p.cells[k]?).map (·.toNat) = some result : UInt64 := p.cells[k]

set_option mp.autoProve false in
public mp def free (p : &mut Pool8) (k : usize) requires k < 8 ∧ p.Owns k ensures
  (p.cells[k]?).map (·.toNat) = some result ∧ ¬p'.Owns k ∧ (∀ j, j ≠ k → (p'.Owns j ↔ p.Owns j)) :
  UInt64 := do
  p.full[k] := false
  p.cells[k]

mp prove free by
  mp_vcgen
  -- only the flag of `k` changes, to `false`
  all_goals simp_all [free.Pre, free.Post, Owns, Vector.getElem?_set]
  intro j hj
  simp [Ne.symm hj]

end Pool8

end Millipede.Lib

mp unit
