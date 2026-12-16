module

public import Millipede.Meta
public import Millipede.Core.Contract

/-!
# Small example programs

The functions of this module are small Millipede programs with proved contracts. The module
ends with `mp unit`, which compiles it alone. `scripts/test-examples.sh` links its object with a
C harness, runs each function on a corpus and compares each result with the one a reference in
`scripts/examples/reference.py` gives, and `scripts/bench.sh` times each one against the same
function written in C.

- `kindOf` finds the position of a character code in a table of three opening brackets.
- `capped` runs a loop whose bound is known only at run time and capped at five.
- `checksum` folds an array of sixteen words, which the caller lends it by reference, into a
  checksum of two running sums.
- `isqrt` is a bounded binary search for the integer square root of a word.
- `countAbove` counts the bytes above a threshold in a fixed buffer of 64 bytes, lent by
  reference.
-/

set_option experimental.vcgen true

namespace Millipede.Examples

public mp def kindOf (c : UInt64) ensures result ≤ 3 : UInt64 := do
  let openers : Arr UInt64 3 := #v[40, 91, 123]
  for i in (0 : UInt64)...<3 do
    if openers[i.toUsize] == c then return i
  return 3

mp prove kindOf by
  intro c
  vcgen [kindOf, kindOf.Pre, kindOf.Post] invariants
    · fun _ _ (s : Option UInt64 × PUnit) => ∀ v, s.1 = some v → v.toNat ≤ 3
  <;> grind [kindOf.Pre, kindOf.Post, Range.bounds_of_split, sizeMax]

public mp def capped (n : UInt64) : UInt64 := do
  let mut n := n
  let mut c := 0
  for i in 0...<min n 5 do
    n := n +% 1
    c := c +% 1
  c *% 100 +% n

/-- Two sums below 65521 pack into a word below `2^32`, the second shifted above the first. -/
public theorem checksum_pack {s1 s2 : UInt64} (h1 : s1.toNat < 65521)
    (h2 : s2.toNat < 65521) : (s2 <<< 16 ||| s1).toNat < 4294967296 := by
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft]
  refine Nat.or_lt_two_pow (n := 32) ?_ (by omega)
  simp only [Nat.shiftLeft_eq]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by simp; omega)

public mp def checksum (a : &(Arr UInt64 16)) ensures result < 4294967296 : UInt64 := do
  let mut s1 : UInt64 := 0
  let mut s2 : UInt64 := 0
  for i in 0...<16 do
    s1 := (s1 +% a[i]) % 65521
    s2 := (s2 +% s1) % 65521
  (s2 <<< 16) ||| s1

mp prove checksum by
  intro a
  vcgen [checksum, checksum.Pre, checksum.Post] invariants
    · fun _ _ (s : Option Empty × UInt64 × UInt64) => s.2.1.toNat < 65521 ∧ s.2.2.toNat < 65521
  -- the sums stay below the modulus, and the packed result below `2^32`
  all_goals try (rename_i h _; exact checksum_pack h.1 h.2)
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [UInt64.toNat_mod]
  all_goals omega

/-- The invariant of the search in `isqrt` after `done` halvings, over natural numbers: `lo` is
a root from below and `hi` one from above, `lo < hi ≤ 2^32`, and the gap between them is at most
`2^(32 - done)`. -/
@[expose] public def IsqrtInv (x lo hi done : Nat) : Prop :=
  lo * lo ≤ x ∧ x < hi * hi ∧ lo < hi ∧ hi ≤ 2 ^ 32 ∧ hi - lo ≤ 2 ^ (32 - done)

theorem IsqrtInv.mid_lt {x lo hi done : Nat} (h : IsqrtInv x lo hi done) :
    lo + (hi - lo) / 2 < 2 ^ 32 := by
  unfold IsqrtInv at h; omega

theorem IsqrtInv.mid_sq_lt {x lo hi done : Nat} (h : IsqrtInv x lo hi done) :
    (lo + (hi - lo) / 2) * (lo + (hi - lo) / 2) < 2 ^ 64 := by
  have := h.mid_lt
  have := Nat.mul_lt_mul'' this this
  omega

theorem IsqrtInv.step_fits {x lo hi done : Nat} (h : IsqrtInv x lo hi done) (hdone : done < 32)
    (hfits : (lo + (hi - lo) / 2) * (lo + (hi - lo) / 2) ≤ x) :
    IsqrtInv x (lo + (hi - lo) / 2) hi (done + 1) := by
  unfold IsqrtInv at *
  have hpow : 2 ^ (32 - done) = 2 * 2 ^ (32 - (done + 1)) := by
    rw [← Nat.pow_succ']; congr 1; omega
  omega

theorem IsqrtInv.step_over {x lo hi done : Nat} (h : IsqrtInv x lo hi done) (hdone : done < 32)
    (hover : ¬ (lo + (hi - lo) / 2) * (lo + (hi - lo) / 2) ≤ x) :
    IsqrtInv x lo (lo + (hi - lo) / 2) (done + 1) := by
  unfold IsqrtInv at *
  have hpow : 2 ^ (32 - done) = 2 * 2 ^ (32 - (done + 1)) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hlt : lo < lo + (hi - lo) / 2 := by
    false_or_by_contra
    have : lo + (hi - lo) / 2 = lo := by omega
    rw [this] at hover; omega
  omega

theorem IsqrtInv.done {x lo hi : Nat} (h : IsqrtInv x lo hi 32) :
    lo * lo ≤ x ∧ x < (lo + 1) * (lo + 1) := by
  unfold IsqrtInv at h
  have : hi = lo + 1 := by simp at h; omega
  subst this; omega

/-- A word below `2^32` squares without wrapping. -/
theorem sq_toNat_of_lt {m : UInt64} (hm : m.toNat < 2 ^ 32) :
    (m * m).toNat = m.toNat * m.toNat := by
  rw [UInt64.toNat_mul]
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mul_lt_mul'' hm hm) (by decide))

/-- The obligations and the step of one round of `isqrt`'s search, over words. While the
invariant holds, the gap is not negative, the midpoint and its square do not overflow, and the
round keeps the invariant with one more halving done. -/
theorem IsqrtInv.round {x lo hi : UInt64} {done : Nat}
    (h : IsqrtInv x.toNat lo.toNat hi.toNat done) :
    lo.toNat ≤ hi.toNat ∧ lo.toNat + ((hi - lo) / 2).toNat < 2 ^ 64 ∧
      (lo + (hi - lo) / 2).toNat * (lo + (hi - lo) / 2).toNat < 2 ^ 64 ∧
      (done < 32 →
        ((lo + (hi - lo) / 2) * (lo + (hi - lo) / 2) ≤ x →
          IsqrtInv x.toNat (lo + (hi - lo) / 2).toNat hi.toNat (done + 1)) ∧
        (¬ (lo + (hi - lo) / 2) * (lo + (hi - lo) / 2) ≤ x →
          IsqrtInv x.toNat lo.toNat (lo + (hi - lo) / 2).toNat (done + 1))) := by
  -- read the midpoint and its square as natural numbers, then use the lemmas over `Nat`
  have hmidlt := h.mid_lt
  have hle : lo.toNat ≤ hi.toNat := by unfold IsqrtInv at h; omega
  have hgap : ((hi - lo) / 2).toNat = (hi.toNat - lo.toNat) / 2 := by
    simp [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hle)]
  have hmid : (lo + (hi - lo) / 2).toNat = lo.toNat + (hi.toNat - lo.toNat) / 2 := by
    rw [UInt64.toNat_add, hgap]
    exact Nat.mod_eq_of_lt (by omega)
  have hsq := sq_toNat_of_lt (m := lo + (hi - lo) / 2) (by omega)
  refine ⟨hle, by omega, by rw [hmid]; exact h.mid_sq_lt, fun hdone => ?_⟩
  constructor
  · intro hfits
    have hfits' := UInt64.le_iff_toNat_le.mp hfits
    rw [hsq, hmid] at hfits'
    rw [hmid]
    exact h.step_fits hdone hfits'
  · intro hfits
    have hover : ¬ (lo.toNat + (hi.toNat - lo.toNat) / 2) * (lo.toNat + (hi.toNat - lo.toNat) / 2) ≤
        x.toNat := by
      rw [← hmid, ← hsq]; exact fun hle' => hfits (UInt64.le_iff_toNat_le.mpr hle')
    rw [hmid]
    exact h.step_over hdone hover

public mp def isqrt (x : UInt64) ensures result * result ≤ x ∧ x < (result + 1) * (result + 1) :
    UInt64 := do
  let mut lo : UInt64 := 0
  let mut hi : UInt64 := 4294967296
  for _ in 0...<32 do
    let mid := lo + (hi - lo) / 2
    if mid * mid ≤ x then
      lo := mid
    else
      hi := mid
  lo

mp prove isqrt by
  intro x
  vcgen [isqrt, isqrt.Pre, isqrt.Post] invariants
    · fun pref _ (s : Option Empty × UInt64 × UInt64) =>
        IsqrtInv x.toNat s.2.1.toNat s.2.2.toNat pref.length
  case vc1 => simp [IsqrtInv]; exact x.toNat_lt
  case vc2 h => exact IsqrtInv.done (by simpa [Range.toList] using h)
  -- the loop runs within its static bound
  all_goals try (simp at *; done)
  all_goals
    have hlen := Range.split_usize ‹_ = _ ++ _ :: _›
    simp only [Scalar.toNat_u64, Scalar.bound_u64, decide_eq_true_eq] at *
    obtain ⟨hle, hsum, hsq, hstep⟩ := IsqrtInv.round ‹IsqrtInv _ _ _ _›
  -- the invariant is kept, and every obligation's failing branch contradicts the round's facts
  all_goals try simp only [List.length_append, List.length_singleton]
  case vc3 => exact (hstep (by omega)).1 ‹_›
  case vc4 => exact (hstep (by omega)).2 ‹_›
  all_goals exfalso
  all_goals first | contradiction | simp at *

public mp def countAbove (buf : &(Arr UInt8 64)) (t : UInt8) ensures result ≤ 64 : UInt64 := do
  let mut n : UInt64 := 0
  for i in 0...<64 do
    if buf[i] > t then n := n + 1
  n

mp prove countAbove by
  intro buf t
  vcgen [countAbove, countAbove.Pre, countAbove.Post] invariants
    · fun pref _ (s : Option Empty × UInt64) => s.2.toNat ≤ pref.length
  -- the count grows at most by one per byte, and the loop has done `pref.length` bytes
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals simp_all [countAbove.Post, Range.toList]
  all_goals omega

end Millipede.Examples

mp unit
