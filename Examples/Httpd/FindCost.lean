module

public import Examples.Httpd.InBuf
public import Millipede.Meta.Cost
meta import Millipede.Meta.Cost
-- The cost theorems read the body of the function they bound.
import all Examples.Httpd.InBuf

@[expose] public section

/-!
# The cost of the search for the end of a header block

The static cost of `findEnd` charges its loop for the whole capacity of the slice. Its loop stops at
the first CR LF CR LF, so its cost contract charges the loop's count `r + 2`, where `r` is the index
it returns, and a caller that searches only the bytes it has not searched before is charged for
those bytes. `findAt costModel m` is the static cost of a search whose loop runs `m` times, which
grows by the same amount with each byte.
-/

namespace Httpd

open Millipede

/-- `findEnd` stops at its result: a run takes at most the steps that the static cost charges the
same term with its loop's count `r + 2`, where `r` is the index of the first CR LF CR LF or the
length of the slice. -/
theorem findEnd.costFirst (N : Nat) (hN : N < 2 ^ 32) (costModel : CostModel) (oracle : Oracle)
    (sl : UInt64) (s : Slots UInt8 N) (w : World)
    (h : sl.toNat ≤ N ∧ ∀ k, k < sl.toNat → s.isFull k = true) :
    ((findEnd.exp N hN).exec oracle .nil costModel .nil .copy (.cons sl (.cons s .nil)) w).steps ≤
      ((findEnd.exp N hN).withCount ((findEnd N hN s sl).run.fst.toNat + 2)).cost costModel .nil .copy := by
  have hp := findEnd.post N hN s sl h
  generalize (findEnd N hN s sl).run.fst = r at hp
  have hsl := sl.toNat_lt
  delta findEnd.exp
  simp only [Exp.withCount]
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.loop_steps_le_count _ _ _ _ _ _ _ _ _ _ _ _
    (fun i (st : Ty.unit.carrier × (Ty.tup [.bool, .u64]).carrier) => st.2.1 = false →
      i ≤ sl.toNat ∧ ∀ j, j < i → ¬ crlf2At s sl.toNat j) ?_ ?_ ?_
  · intro _; exact ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  · intro i st w hP hc
    obtain ⟨u, d, x, uu⟩ := st
    cases d
    · simp only [forall_const] at hP
      simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote] at hc
      have hi : i < sl.toNat := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hc; exact hc
      have m : ∀ k, k < 4 → (i + k) % 18446744073709551616 = i + k := fun k hk => Nat.mod_eq_of_lt (by omega)
      have hsub : (3 < sl - UInt64.ofNat i) ↔ 3 < sl.toNat - i := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hc), UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega)]; simp
      have hu : ∀ (b c : UInt8), b.toUInt64 = c.toUInt64 ↔ b = c := fun b c => by
        constructor
        · intro h; exact UInt8.toNat_inj.mp (by simpa using congrArg UInt64.toNat h)
        · intro h; rw [h]
      simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote, Place.get,
        Nat.mod_eq_of_lt (show i < 2^64 by omega), m 1 (by decide), m 2 (by decide), m 3 (by decide), hsub]
      have h13 : (13 : UInt64) = (13 : UInt8).toUInt64 := rfl
      have h10 : (10 : UInt64) = (10 : UInt8).toUInt64 := rfl
      simp only [h13, h10, hu, crlf2At, show (default : UInt8) = 0 from rfl] at hP ⊢
      have hstep : ∀ j, j < i + 1 → j ≠ i ∨ ¬(i + 4 ≤ sl.toNat ∧ (s.cell i).getD 0 = 13 ∧
          (s.cell (i + 1)).getD 0 = 10 ∧ (s.cell (i + 2)).getD 0 = 13 ∧ (s.cell (i + 3)).getD 0 = 10) →
          ¬(j + 4 ≤ sl.toNat ∧ (s.cell j).getD 0 = 13 ∧
          (s.cell (j + 1)).getD 0 = 10 ∧ (s.cell (j + 2)).getD 0 = 13 ∧ (s.cell (j + 3)).getD 0 = 10) := by
        intro j hj hor
        by_cases hji : j = i
        · subst hji; rcases hor with h | h; exact absurd rfl h; exact h
        · exact hP.2 j (by omega)
      by_cases a : 3 < sl.toNat - i <;> by_cases b0 : (s.cell i).getD 0 = 13 <;>
        by_cases b1 : (s.cell (i + 1)).getD 0 = 10 <;> by_cases b2 : (s.cell (i + 2)).getD 0 = 13 <;>
        by_cases b3 : (s.cell (i + 3)).getD 0 = 10 <;> simp only [a, b0, b1, b2, b3, decide_true, decide_false] <;>
        intro hf <;>
        first
        | (simp [Place.set, Env.set_here, Env.set_there] at hf; done)
        | exact ⟨by omega, fun j hj => hstep j hj (Or.inr fun ⟨h1, h2, h3, h4, h5⟩ => by first | omega | contradiction)⟩
    · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote] at hc
  · intro i st w hP hm
    obtain ⟨u, d, x, uu⟩ := st
    cases d
    · simp only [forall_const] at hP
      simp only [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote, Env.get]
      have hr : r.toNat = sl.toNat := by
        by_cases hrs : r.toNat < sl.toNat
        · exact absurd (hp.2.1 hrs) (hP.2 r.toNat (by omega))
        · omega
      have : ¬ (UInt64.ofNat i < sl) := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']
        have := Nat.mod_le i (2 ^ 64)
        omega
      simp [this]
    · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote]

/-- `findEnd` searches at most its slice: a run takes at most the steps that the static cost charges
the same term with its loop's count `sl + 1`, whatever the bytes. -/
theorem findEnd.costWithin (N : Nat) (hN : N < 2 ^ 32) (costModel : CostModel) (oracle : Oracle)
    (sl : UInt64) (s : Slots UInt8 N) (w : World) :
    ((findEnd.exp N hN).exec oracle .nil costModel .nil .copy (.cons sl (.cons s .nil)) w).steps ≤
      ((findEnd.exp N hN).withCount (sl.toNat + 1)).cost costModel .nil .copy := by
  have hsl := sl.toNat_lt
  delta findEnd.exp
  simp only [Exp.withCount]
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.loop_steps_le_count _ _ _ _ _ _ _ _ _ _ _ _
    (fun i (st : Ty.unit.carrier × (Ty.tup [.bool, .u64]).carrier) => st.2.1 = false → i ≤ sl.toNat)
    (fun _ => Nat.zero_le _) ?_ ?_
  · intro i st w hP hc
    obtain ⟨u, d, x, uu⟩ := st
    cases d
    · simp only [forall_const] at hP
      simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote] at hc
      have hi : i < sl.toNat := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)] at hc; exact hc
      intro _; omega
    · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote] at hc
  · intro i st w hP hm
    obtain ⟨u, d, x, uu⟩ := st
    cases d
    · simp only [forall_const] at hP
      simp only [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote, Env.get]
      have : ¬ (UInt64.ofNat i < sl) := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']
        have := Nat.mod_le i (2 ^ 64)
        omega
      simp [this]
    · simp [Exp.denote, Carry.set, Args.denote, Prim.denote, Atom.denote]

/-- `findEnd`'s cost contract: a run searches the slice up to its result. -/
mp cost findEnd ≤ ((findEnd.exp N hN).withCount (result.1.toNat + 2)).cost costModel .nil .copy := by
  intro N hN costModel oracle w s sl h
  simp only [findEnd.exp_denote]
  exact findEnd.costFirst N hN costModel oracle sl s w (by simpa [findEnd.req] using h)

/-- The static cost of a search for the end of a header block whose loop runs `m` times, which does
not depend on the capacity of the slice. -/
def findAt (costModel : CostModel) (m : Nat) : Nat := ((findEnd.exp 0 (by decide)).withCount m).cost costModel .nil .copy

theorem findAt_eq (N : Nat) (hN : N < 2 ^ 32) (costModel : CostModel) (m : Nat) :
    ((findEnd.exp N hN).withCount m).cost costModel .nil .copy = findAt costModel m := (rfl)

/-- The cost of a search grows by the same amount with each byte. -/
theorem findAt_lin (costModel : CostModel) (m : Nat) : findAt costModel m = findAt costModel 0 + m * (findAt costModel 1 - findAt costModel 0) := by
  have h : findAt costModel m + m * findAt costModel 0 = findAt costModel 0 + m * findAt costModel 1 := by
    delta findAt findEnd.exp
    simp only [Exp.withCount, Exp.cost, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.mul_add]
    omega
  have := Nat.mul_le_mul_left m (Exp.withCount_cost_mono (calleeCosts := .nil) costModel (Nat.zero_le 1) .copy (findEnd.exp 0 (by decide)))
  rw [Nat.mul_sub]
  simp only [findAt] at *
  omega

end Httpd
