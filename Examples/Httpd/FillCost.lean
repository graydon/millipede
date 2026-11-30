module

public import Examples.Httpd.InBuf
public import Millipede.Meta.Cost
meta import Millipede.Meta.Cost
meta import Examples.Httpd.CostLib
-- The cost theorems read the bodies of the functions they bound.
import all Examples.Httpd.InBuf

@[expose] public section

/-!
# The cost of reading into the input buffer

`InBuf.compact` moves the bytes from `start` to `len` to the front of the buffer and stops after
the last of them, so its cost contract charges its loop the count `len - start + 1`, one iteration
for each byte it moves and one that stops. `InBuf.fill` compacts at most once before its `read`,
so its contract charges that call as a compaction of the bytes not yet used.
-/

namespace Httpd

open Millipede

/-- `InBuf.compact` stops after the bytes not yet used: a run takes at most the steps that the
static cost charges the same term with its loop's count `len - start + 1`. -/
theorem InBuf.compact.costWithin (cap : Nat) (hcap : cap < 2 ^ 32) (costModel : CostModel) (oracle : Oracle)
    (b : InBuf cap) (w : World) (h : b.start.toNat ≤ b.len.toNat) (hb : Hb) :
    ((InBuf.compact.exp cap hcap).exec oracle .nil costModel .nil hb (.cons b .nil) w).steps ≤
      ((InBuf.compact.exp cap hcap).withCount ((b.len - b.start).toNat + 1)).cost costModel .nil hb := by
  have hl := b.len.toNat_lt
  have hsub : (b.len - b.start).toNat = b.len.toNat - b.start.toNat :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h)
  have el : (InBuf.len.lens cap).get b = b.len := rfl
  have es : (InBuf.start.lens cap).get b = b.start := rfl
  delta InBuf.compact.exp
  simp only [Exp.withCount]
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.let_steps_le_cost _ _ _ _ _ _ _ _ ?_
  refine Exp.loop_steps_le_count _ _ _ _ _ _ _ _ _ _ _ ((b.len - b.start).toNat)
    (fun i _ => i ≤ (b.len - b.start).toNat) (Nat.zero_le _) ?_ ?_
  · intro i st w hP hc
    simp only [Exp.denote, Args.denote, Prim.denote, Atom.denote, Env.get, Carry.set, Place.get, Env.set_here, Env.set_there, el, es,
      decide_eq_true_eq, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat'] at hc
    rw [Nat.mod_eq_of_lt (a := i) (by omega)] at hc
    omega
  · intro i st w hP hm
    simp only [Exp.denote, Args.denote, Prim.denote, Atom.denote, Env.get, Carry.set, Place.get, Env.set_here, Env.set_there, el, es,
      decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (a := i) (by omega)]
    omega

/-- `InBuf.fill` compacts the bytes not yet used at most once. -/
theorem InBuf.fill.costLe (cap : Nat) (hcap : cap < 2 ^ 32) (costModel : CostModel) (oracle : Oracle)
    (b : InBuf cap) (w : World) (h : b.start.toNat ≤ b.len.toNat) :
    ((InBuf.fill.exp cap hcap).exec oracle .nil costModel .nil .copy (.cons b .nil) w).steps ≤
      (InBuf.fill.exp cap hcap).costSum costModel .nil (ovAt "Httpd.InBuf.compact"
        (((InBuf.compact.exp cap hcap).withCount ((b.len - b.start).toNat + 1)).cost costModel .nil .split)) .copy := by
  cost_unfold [InBuf.fill.exp, InBuf.compact.exp_denote]
  have := InBuf.compact.costWithin cap hcap costModel oracle b w h .split
  cost_close

/-- `InBuf.fill`'s cost contract: one compaction of the bytes not yet used. -/
mp cost InBuf.fill ≤ (InBuf.fill.exp cap hcap).costSum costModel .nil (ovAt "Httpd.InBuf.compact"
    (((InBuf.compact.exp cap hcap).withCount ((b.len - b.start).toNat + 1)).cost costModel .nil .split)) .copy := by
  intro cap hcap costModel oracle w b h
  simp only [InBuf.fill.req, Env.get, InBuf.Inv] at h
  exact InBuf.fill.costLe cap hcap costModel oracle b w h.1

end Httpd
