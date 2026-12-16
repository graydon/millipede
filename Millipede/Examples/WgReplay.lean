module

public import Millipede.Meta

/-!
# A sliding window of the counters received

A receiver of WireGuard's transport messages accepts each counter at most once, so that a replayed
message is refused, while it still accepts messages that arrive out of order. `Window` holds the
counters accepted as RFC 6479 does: `next` is one past the largest counter accepted, and `seen`
holds a mark for each of the last `windowSize` counters below `next`, the counter `c` at the slot
`c % windowSize`. A counter more than `windowSize` below `next` is too old and refused, so the
slots of the counters still in the window are distinct, and moving `next` forward clears the slots
of the counters it passes over rather than shifting the marks.

`fresh` checks a counter before its message is opened and `mark` records it after the message
holds. `Window.Blocked w c` says that `w` refuses `c`. The contract of `fresh` says that it accepts
exactly the counters that are not blocked, and that of `mark` says that the counter marked is
blocked afterwards and that every counter blocked before stays blocked. A counter is therefore
accepted at most once: after `mark` records it, every later window blocks it, and `fresh` refuses
it. `clearFrom`'s contract says which slots a move keeps, and `keeps_after_move` carries it to
`mark`'s.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede

/-- The number of counters below the largest accepted that the window remembers. -/
public abbrev windowSize : Nat := 2048

/-- A window of the counters accepted. This is data. -/
public structure Window where
  /-- one past the largest counter accepted, or 0 before any -/
  next : UInt64
  /-- a byte for each counter of the window, at the counter modulo `windowSize`: not 0 when the
  counter was accepted -/
  seen : Arr UInt8 2048
  deriving Data

/-- The slot of the counter `c`. -/
@[expose] public def Window.slot (w : Window) (c : Nat) : UInt8 :=
  w.seen[c % windowSize]'(Nat.mod_lt _ (by decide))

/-- The window refuses the counter `c`: it is below `next`, and too old to be in the window or
marked in it. -/
@[expose] public def Window.Blocked (w : Window) (c : Nat) : Prop :=
  c < w.next.toNat ∧ (c + windowSize < w.next.toNat ∨ w.slot c ≠ 0)

attribute [local grind =] Window.Blocked Window.slot in
-- Whether the counter `c` is not blocked, so that its message may be opened.
public mp def fresh (w : &Window) (c : UInt64) ensures (result = true ↔ ¬ w.Blocked c) : Bool := do
  if c ≥ w.next then
    return true
  if w.next - c > 2048 then
    return false
  return w.seen[(c % 2048).toUsize] == 0

-- Clear the slots of the `gap` counters from `w.next` on, at most `windowSize` of them, which leave
-- the window when it moves forward past them.
set_option mp.autoProve false in
public mp def clearFrom (w : &mut Window) (gap : usize) requires gap ≤ 2048
    ensures w'.next = w.next ∧ ∀ d, d < w.next.toNat → w.next.toNat + gap ≤ d + windowSize →
      w'.slot d = w.slot d : Unit := do
  let base := (w.next % 2048).toUsize
  for k in 0...<min gap 2048 invariant pref _ => w'.next = w.next ∧
      ∀ d, d < w.next.toNat → w.next.toNat + min pref.length gap ≤ d + windowSize →
        w'.slot d = w.slot d do
    w.seen[(base + k) % 2048] := 0

/-- Two counters less than `windowSize` apart have different slots. -/
theorem mod_ne_of_near {a b : Nat} (lt : a < b) (near : b < a + windowSize) :
    a % windowSize ≠ b % windowSize := by
  simp only [windowSize] at *
  omega

mp prove clearFrom by
  mp_vcgen
  -- the slot cleared at step `k` is that of `w.next + k`, less than `windowSize` above every
  -- counter the clause keeps
  mp_case loop_step =>
    have := Range.split_usize hsplit
    grind [Window.slot, Vector.getElem_set, mod_ne_of_near]
  mp_case loop_exit =>
    simp only [clearFrom.Post, clearFrom.Pre, length_range_usize, windowSize] at *
    refine ⟨hinv.1, fun d lt near => hinv.2 d lt (by omega)⟩
  all_goals grind [Window.slot, clearFrom.Pre]

-- Record the counter `c`, below the largest counter a message may carry: mark it, after moving the
-- window forward past the counters below it when `c` is past it.
set_option mp.autoProve false in
public mp def mark (w : &mut Window) (c : UInt64) requires c + 1 < 2 ^ 64
    ensures w'.Blocked c ∧ ∀ d, w.Blocked d → w'.Blocked d : Unit := do
  if c < w.next then
    w.seen[(c % 2048).toUsize] := 1
    return
  let gap : usize := if c - w.next ≥ 2048 then 2048 else (c - w.next).toUsize
  clearFrom (&mut w) gap
  w.seen[(c % 2048).toUsize] := 1
  w.next := c + 1

/-- A counter blocked before the window moves from `next` forward to `c + 1` stays blocked: it is too old, or it keeps its mark, because the slots cleared on the
way are those of the counters from `next` to `c`, each less than `windowSize` above it. -/
theorem keeps_after_move {next c : Nat} {old mid : Vector UInt8 2048} (le : next ≤ c)
    (kept : ∀ d, d < next → next + (c - next) ≤ d + 2048 → mid[d % 2048] = old[d % 2048])
    (h : c % 2048 < 2048) : ∀ d, d < next ∧ (d + 2048 < next ∨ old[d % 2048] ≠ 0) →
      d < c + 1 ∧ (d + 2048 < c + 1 ∨ (mid.set (c % 2048) 1 h)[d % 2048] ≠ 0) := by
  intro d ⟨hd, hold⟩
  refine ⟨by omega, Decidable.or_iff_not_imp_left.mpr fun hc => ?_⟩
  rcases hold with hold | hold
  · omega
  · rw [Vector.getElem_set]
    split
    · simp
    · rw [kept d hd (by omega)]
      exact hold

mp prove mark by
  mp_vcgen
  -- the words become numbers; a counter below `next` keeps its slot, or is too old once the
  -- window moves past it
  all_goals simp only [mark.Post, mark.Pre, clearFrom.Pre, clearFrom.Post, Window.Blocked,
    Window.slot, windowSize, UInt64.le_iff_toNat_le, UInt64.lt_iff_toNat_lt, Scalar.toNat_u64,
    Scalar.bound_u64, decide_eq_true_eq, UInt64.toNat_mod, UInt64.toNat_add, UInt64.toNat_sub,
    UInt64.reduceToNat] at *
  all_goals have := UInt64.toNat_lt c; have := UInt64.toNat_lt w.next
  all_goals try rw [show (c.toNat + 1) % 2 ^ 64 = c.toNat + 1 by omega] at *
  all_goals try rw [show (2 ^ 64 - w.next.toNat + c.toNat) % 2 ^ 64 = c.toNat - w.next.toNat by
    omega] at *
  all_goals first
    | grind [Vector.getElem_set]
    | exact ⟨by simp, keeps_after_move ‹_› h_clearFrom.2 _⟩

end Millipede.Examples.Wg

mp unit
