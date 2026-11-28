module

public import Examples.Httpd.LineCost
meta import Examples.Httpd.CostLib
-- The cost theorems read the bodies of the functions they bound, and cite the contracts of the
-- functions of Examples/Httpd/Bytes.lean without their bodies.
import all Examples.Httpd.ReqLine
import all Examples.Httpd.Bytes
import all Examples.Httpd.Headers

@[expose] public section

/-!
# The cost of the checks of the request line and of a decimal value

`methodOk` searches the method `[0, i)` and `targetOk` the target `[i + 1, j)`, so each bound
charges its search as one of the request line's bytes and the rest of the function its static cost.
`scanCharge` is a cost contract of `scan` in a form that `Exp.callRef_steps_le` takes, which charges a
search the bytes from `lo` to `hi`. `decAt` reads the digits of `[lo, hi)` one at a time and stops
at `hi`, so its contract charges its loop the count `hi - lo + 1`. `versionAt`, `methodAt` and `RL.err` make no search.
-/

namespace Httpd

open Millipede

/-- `versionAt` makes no search. -/
@[simp] theorem versionAt_costSum (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (c : Nat) (hb : Hb) :
    (versionAt.exp N hN).costSum κ .nil (ovAt "Httpd.scan" c) hb = (versionAt.exp N hN).cost κ .nil hb :=
  Exp.costSum_at_of_mentions _ _ _ _ _ _ (by
    simp only [versionAt.exp, Exp.mentions, siteBase, instName, tHTTP.exp, eqAt_mentions]; simp)

/-- `methodAt` makes no search. -/
@[simp] theorem methodAt_costSum (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (c : Nat) (hb : Hb) :
    (methodAt.exp N hN).costSum κ .nil (ovAt "Httpd.scan" c) hb = (methodAt.exp N hN).cost κ .nil hb :=
  Exp.costSum_at_of_mentions _ _ _ _ _ _ (by
    simp only [methodAt.exp, Exp.mentions, siteBase, instName, tGET.exp, tHEAD.exp, tPOST.exp,
      eqAt_mentions]; simp)

/-- `RL.err` makes no search. -/
@[simp] theorem RL.err_costSum (κ : CostModel) (c : Nat) (hb : Hb) :
    RL.err.exp.costSum κ .nil (ovAt "Httpd.scan" c) hb = RL.err.exp.cost κ .nil hb :=
  Exp.costSum_at_of_mentions _ _ _ _ _ _ rfl

/-- A search charged as one of the bytes from `lo` to `hi` when `lo ≤ hi`. -/
def scanCharge (κ : CostModel) (N : Nat) (hN : N < 2 ^ 32) :
    Env [Ty.bool, (⟨Cls⟩ : Ty), Ty.u64, Ty.u64, Ty.usize, (⟨UInt8⟩ : Ty).view N] → Nat :=
  fun env => if (env.get Mem.here.there.there.there).toNat ≤ (env.get Mem.here.there.there).toNat then
    scanAt κ ((env.get Mem.here.there.there).toNat - (env.get Mem.here.there.there.there).toNat + 2)
    else (scan.exp N hN).cost κ .nil .copy

theorem scan.costCharge (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) :
    (scan.exp N hN).CostWithin .nil κ .nil .copy (scanCharge κ N hN) := by
  intro ω env w
  match env with
  | .cons want (.cons k (.cons hi (.cons lo rest))) =>
    by_cases hl : lo.toNat ≤ hi.toNat
    · simp only [scanCharge, Env.get, hl, ite_true]
      rw [← scanAt_eq N hN]; exact scan.costWithin N hN κ ω want k hi lo rest w hl
    · simp only [scanCharge, Env.get, hl, ite_false]
      exact Exp.exec_steps_le (S := .nil) (C := .nil) ω κ _ _ w

/-- `methodOk` searches `[0, i)` once. -/
theorem methodOk.costLe (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (ω : Oracle) (w : World)
    (s : Slots UInt8 N) (sl i : UInt64) (m : Nat) (hm : i.toNat + 2 ≤ m) (hb : Hb) :
    ((methodOk.exp N hN).exec ω .nil κ .nil hb (.cons i (.cons sl (.cons s .nil))) w).steps ≤
      (methodOk.exp N hN).costSum κ .nil (scanOv κ m) hb := by
  have e1 : Cls.tchar.ctor.build (Env.cons () Env.nil) = Cls.tchar := rfl
  cost_unfold [methodOk.exp, scan.exp_denote, e1]
  have s1 := scan_steps_le N hN κ ω .copy false .tchar i 0 sl s w (m := m) (by simp) (by simp; omega) rfl
  cost_close

/-- `targetOk` searches `[i + 1, j)` once. -/
theorem targetOk.costLe (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (ω : Oracle) (w : World)
    (s : Slots UInt8 N) (sl i j : UInt64) (m : Nat) (hij : i.toNat < j.toNat) (hm : j.toNat + 2 ≤ m)
    (hb : Hb) :
    ((targetOk.exp N hN).exec ω .nil κ .nil hb (.cons j (.cons i (.cons sl (.cons s .nil)))) w).steps ≤
      (targetOk.exp N hN).costSum κ .nil (scanOv κ m) hb := by
  have e1 : Cls.vchar.ctor.build (Env.cons () Env.nil) = Cls.vchar := rfl
  cost_unfold [targetOk.exp, scan.exp_denote, e1]
  have s1 := scan_steps_le N hN κ ω .copy false .vchar j (i + 1) sl s w (m := m)
    (by rw [toNat_add_one_of_lt hij]; omega) (by rw [toNat_add_one_of_lt hij]; omega) rfl
  cost_close

/-- `decAt` reads the digits from `lo` and stops at `hi`: a run takes at most the steps that the
static cost charges the same term with its loop's count `hi - lo + 1`. -/
theorem decAt.costWithin (N : Nat) (hN : N < 2 ^ 32) (κ : CostModel) (ω : Oracle)
    (hi lo : UInt64) (rest : Env [Ty.usize, (⟨UInt8⟩ : Ty).view N]) (w : World)
    (h : lo.toNat ≤ hi.toNat) :
    ((decAt.exp N hN).exec ω .nil κ .nil .copy (.cons hi (.cons lo rest)) w).steps ≤
      ((decAt.exp N hN).withCount (hi.toNat - lo.toNat + 1)).cost κ .nil .copy := by
  delta decAt.exp
  simp only [Exp.withCount]
  have hhi := hi.toNat_lt
  refine Exp.loop_steps_le_count _ _ _ _ _ _ _ _ _ _ _ (hi.toNat - lo.toNat)
    (fun i _ => i ≤ hi.toNat - lo.toNat) (Nat.zero_le _) ?_ ?_
  · intro i st w hP hc
    simp only [Exp.denote, Args.denote, Prim.denote, Atom.denote, Env.get, Carry.set, decide_eq_true_eq,
      UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_ofNat'] at hc
    rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)] at hc
    omega
  · intro i st w hP hm
    simp only [Exp.denote, Args.denote, Prim.denote, Atom.denote, Env.get, Carry.set, decide_eq_false_iff_not,
      UInt64.lt_iff_toNat_lt, UInt64.toNat_add, UInt64.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (a := i) (by omega), Nat.mod_eq_of_lt (by omega)]
    omega


/-- `decAt`'s cost contract: its loop reads the digits from `lo` up to `hi`. -/
mp cost decAt ≤ ((decAt.exp N hN).withCount (hi.toNat - lo.toNat + 1)).cost κ .nil .copy := by
  intro N hN κ ω w s sl lo hi h
  simp only [decAt.req, Env.get] at h
  exact decAt.costWithin N hN κ ω hi lo _ w h.1.1

end Httpd
