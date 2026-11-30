module

public import Examples.Httpd.HeaderCost
meta import Examples.Httpd.CostLib
-- The cost theorems read the bodies of the functions they bound, and cite the contracts of the
-- functions of Examples/Httpd/Bytes.lean without their bodies.
import all Examples.Httpd.Headers

@[expose] public section

/-!
# The cost of reading the header block

`hdrStep` searches for the CR that ends the line at `p` and reads the line with `hdrLineAt`, so
its searches pass each byte of the line at most three times. `parseHeaders` calls `hdrStep` in a
loop, and each line it reads takes at least three bytes, so its steps are bounded by a potential
proportional to the bytes left in the block.
-/

namespace Httpd

open Millipede

set_option maxHeartbeats 1000000 in
/-- `hdrStep` passes each byte of the line at `p` at most three times in its searches and once in
its comparisons, where `i` is the CR that ends the line. -/
theorem hdrStep.costX64 (N : Nat) (hN : N < 2 ^ 32) (oracle : Oracle)
    (w : World) (s : Slots UInt8 N) (sl p hb : UInt64) (hd : Hd) (done : Bool)
    (h1 : p.toNat ≤ hb.toNat) (h2 : hb.toNat ≤ sl.toNat) (h3 : sl.toNat ≤ N)
    (h4 : ∀ k, k < sl.toNat → s.isFull k = true) (hbm : Hb) :
    ((hdrStep.exp N hN).exec oracle .nil X64.costModel .nil hbm
        (.cons done (.cons hd (.cons hb (.cons p (.cons sl (.cons s .nil)))))) w).steps ≤
      (hdrStep.exp N hN).costSum X64.costModel .nil hdrOv hbm +
        1572 * (3 * ((scan N hN s sl p hb (.byte 13) true).run.fst.toNat - p.toNat) + 12) +
        1435 * ((scan N hN s sl p hb (.byte 13) true).run.fst.toNat - p.toNat) := by
  have e1 : Cls.byte.ctor.build (Env.cons 13 Env.nil) = Cls.byte 13 := rfl
  cost_unfold [hdrStep.exp, scan.exp_denote, hdrLineAt.exp_denote, e1, hdrOv]
  have s1 := scan_x64 N hN oracle .copy true (.byte 13) hb p sl s w h1 h2 h3 h4 rfl
  generalize (scan N hN s sl p hb (.byte 13) true).run.fst = i at *
  have hl := hdrLineAt.costX64 N hN oracle w s sl p i hd s1.2.1 (by omega) h3 h4 .split
  simp only [hdrOv, ovAts] at *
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

end Httpd
