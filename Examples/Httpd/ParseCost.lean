module

public import Examples.Httpd.HeaderCost
meta import Examples.Httpd.HeaderCost
-- The cost theorems read the bodies of the functions they bound.
import all Examples.Httpd.Bytes
import all Examples.Httpd.Headers

@[expose] public section

/-!
# The cost of reading the header block

`hdrStep` searches for the CR that ends the line at `p` and reads the line with `hdrLineAt`, so
its contract charges seven searches of the line and its CR LF. `parseHeaders` calls `hdrStep` in a
loop, and each line it reads takes at least three bytes, so its steps are bounded by a potential
proportional to the bytes left in the block.
-/

namespace Httpd

open Millipede

set_option maxHeartbeats 1000000 in
/-- `hdrStep` searches the line at `p` at most seven times, where `i` is the CR that ends it. -/
theorem hdrStep.costLe (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (ω : Oracle)
    (w : World) (s : Slots UInt8 N) (sl p hb : UInt64) (hd : Hd) (done : Bool)
    (h1 : p.toNat ≤ hb.toNat) (h2 : hb.toNat ≤ sl.toNat) (h3 : sl.toNat ≤ N)
    (h4 : ∀ k, k < sl.toNat → s.isFull k = true) (hbm : Hb) :
    ((hdrStep.exp N hN).exec ω κ hbm
        (.cons done (.cons hd (.cons hb (.cons p (.cons sl (.cons s .nil)))))) w).steps ≤
      (hdrStep.exp N hN).costOv κ
        (scanOv κ ((scan N hN s sl p hb (.byte 13) true).run.fst.toNat - p.toNat + 2)) hbm := by
  have e1 : Cls.byte.ctor.build (Env.cons 13 Env.nil) = Cls.byte 13 := rfl
  cost_unfold [hdrStep.exp, scan.exp_denote, hdrLineAt.exp_denote, e1]
  have p1 := scan.post N hN s sl p hb (.byte 13) true ⟨⟨h1, h2⟩, h3, h4⟩
  have s1 := scan.cost N hN κ ω w s sl p hb (.byte 13) true ⟨⟨h1, h2⟩, h3, h4⟩
  simp only [scan.exp_denote, scanAt_eq] at s1
  generalize (scan N hN s sl p hb (.byte 13) true).run.fst = i at *
  have hl := hdrLineAt.costLe N hN κ ω w s sl p i hd p1.1 (by omega) h3 h4 .split
  simp only [scanOv] at *
  cost_close

/-- `hdrStep` returns `p`, or the position after the CR LF at `i`, the first CR from `p`, when `i > p`. -/
theorem hdrStep.res (N : Nat) (hN : N < 2 ^ 32) (s : Slots UInt8 N) (sl p hb : UInt64) (hd : Hd) (done : Bool)
    (h1 : p.toNat ≤ hb.toNat) (h2 : hb.toNat ≤ sl.toNat) (h3 : sl.toNat ≤ N)
    (h4 : ∀ k, k < sl.toNat → s.isFull k = true) :
    (hdrStep N hN s sl p hb hd done).run.fst = p ∨
      (p.toNat < (scan N hN s sl p hb (.byte 13) true).run.fst.toNat ∧
        (hdrStep N hN s sl p hb hd done).run.fst.toNat =
          (scan N hN s sl p hb (.byte 13) true).run.fst.toNat + 2) := by
  have p1 := scan.post N hN s sl p hb (.byte 13) true ⟨⟨h1, h2⟩, h3, h4⟩
  simp only [hdrStep]
  generalize (scan N hN s sl p hb (.byte 13) true) = x at *
  simp only [Id.run_bind]
  split
  · simp
  split
  · split
    · simp
    · right
      rename_i hg _ hne
      simp only [Id.run_bind, Id.run_pure]
      have := hb.toNat_lt
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr p1.2.1),
        UInt64.toNat_one] at hg
      have : x.run.fst.toNat ≠ p.toNat := fun h => hne (UInt64.toNat_inj.mp h)
      refine ⟨by omega, ?_⟩
      rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by simp; omega)]; simp
  · simp

/-- The cost of a search grows by the same amount with each byte. -/
theorem scanAt_lin' (κ : CostModel) (m : Nat) : scanAt κ m + m * scanAt κ 0 = scanAt κ 0 + m * scanAt κ 1 := by
  simp only [scanAt, scan.exp, Exp.withCount, Exp.cost, Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.mul_add]
  omega
theorem scanAt_lin (κ : CostModel) (m : Nat) : scanAt κ m = scanAt κ 0 + m * (scanAt κ 1 - scanAt κ 0) := by
  have := scanAt_lin' κ m
  have := scanAt_mono κ (Nat.zero_le 1)
  rw [Nat.mul_sub]
  have := Nat.mul_le_mul_left m this
  omega

/-- `hdrStep`'s charge of a line of `m` bytes, as a constant and seven searches of `m` bytes. -/
theorem hdrStep_costOv_lin (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (hbm : Hb) (m : Nat) :
    (hdrStep.exp N hN).costOv κ (scanOv κ m) hbm ≤ (hdrStep.exp N hN).costOv κ (scanOv κ 0) hbm +
      (hdrStep.exp N hN).occ "Httpd.scan" * (m * (scanAt κ 1 - scanAt κ 0)) := by
  simp only [scanOv]
  rw [scanAt_lin κ m]
  exact Exp.costOv_ovAt_add κ _ _ _ hbm _

end Httpd
