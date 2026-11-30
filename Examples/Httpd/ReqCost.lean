module

public import Examples.Httpd.LineCost
public import Examples.Httpd.Content
meta import Examples.Httpd.CostLib
-- The cost theorems read the bodies of the functions they bound, and cite the contracts of the
-- functions of Examples/Httpd/Bytes.lean without their bodies.
import all Examples.Httpd.ReqLine
import all Examples.Httpd.Headers
import all Examples.Httpd.Content

@[expose] public section

/-!
# The cost of the request line, the route and a decimal value

`methodOk` searches the method `[0, i)` and `targetOk` the target `[i + 1, j)`, so each bound
charges its search as one of the request line's bytes and the rest of the function its static cost.
`parseReqLine` makes four searches of the line `[0, le)`, two itself and one in each of `methodOk`
and `targetOk`, and `routeAt` makes one search of the target `[tlo, thi)`, so their contracts charge
each search as one of that many bytes. Their proofs follow a run only through the calls that
search, one construct at a time, and charge the rest of the term its static cost, which keeps the
paths of the comparisons that follow from being split. `decAt` reads the digits of `[lo, hi)` one
at a time and stops at `hi`, so its contract charges its loop the count `hi - lo + 1`.
-/

namespace Httpd

open Millipede

/-- `methodOk` searches `[0, i)` once. -/
theorem methodOk.costLe (N : Nat) (hN : N < 2 ^ 32) (costModel : CostModel) (oracle : Oracle) (w : World)
    (s : Slots UInt8 N) (sl i : UInt64) (m : Nat) (hm : i.toNat + 2 ≤ m) (hb : Hb) :
    ((methodOk.exp N hN).exec oracle .nil costModel .nil hb (.cons i (.cons sl (.cons s .nil))) w).steps ≤
      (methodOk.exp N hN).costSum costModel .nil (scanOv costModel m) hb := by
  have e1 : Cls.tchar.ctor.build (Env.cons () Env.nil) = Cls.tchar := rfl
  cost_unfold [methodOk.exp, scan.exp_denote, e1]
  have s1 := scan_steps_le N hN costModel oracle .copy false .tchar i 0 sl s w (m := m) (by simp) (by simp; omega) rfl
  cost_close

/-- `targetOk` searches `[i + 1, j)` once. -/
theorem targetOk.costLe (N : Nat) (hN : N < 2 ^ 32) (costModel : CostModel) (oracle : Oracle) (w : World)
    (s : Slots UInt8 N) (sl i j : UInt64) (m : Nat) (hij : i.toNat < j.toNat) (hm : j.toNat + 2 ≤ m)
    (hb : Hb) :
    ((targetOk.exp N hN).exec oracle .nil costModel .nil hb (.cons j (.cons i (.cons sl (.cons s .nil)))) w).steps ≤
      (targetOk.exp N hN).costSum costModel .nil (scanOv costModel m) hb := by
  have e1 : Cls.vchar.ctor.build (Env.cons () Env.nil) = Cls.vchar := rfl
  cost_unfold [targetOk.exp, scan.exp_denote, e1]
  have s1 := scan_steps_le N hN costModel oracle .copy false .vchar j (i + 1) sl s w (m := m)
    (by rw [toNat_add_one_of_lt hij]; omega) (by rw [toNat_add_one_of_lt hij]; omega) rfl
  cost_close

/-- `parseReqLine` searches the line `[0, le)` four times. -/
theorem parseReqLine.costLe (N : Nat) (hN : N < 2 ^ 32) (costModel : CostModel) (oracle : Oracle) (w : World)
    (s : Slots UInt8 N) (sl le : UInt64) (h1 : le.toNat ≤ sl.toNat) (h2 : sl.toNat ≤ N)
    (h3 : ∀ k, k < sl.toNat → s.isFull k = true) (hb : Hb) :
    ((parseReqLine.exp N hN).exec oracle .nil costModel .nil hb (.cons le (.cons sl (.cons s .nil))) w).steps ≤
      (parseReqLine.exp N hN).costSum costModel .nil (scanOv costModel (le.toNat + 2)) hb := by
  have e1 : Cls.byte.ctor.build (Env.cons 32 Env.nil) = Cls.byte 32 := rfl
  have nm : ∀ b, siteBase (instName b [natKey N]) = siteBase b := fun b => siteBase_instName b _
  delta parseReqLine.exp
  refine Exp.let_steps_le_costSum _ _ _ _ _ _ _ _ (Exp.steps_le_costSum_at _ _ _ _ _ _ _ rfl _ _) ?_
  refine Exp.callRefB_steps_le_costSum_at _ _ _ _ _ _ _ _ _ _ _ _ _ (nm _) ?_ ?_
  · simp only [RArgs.denote, Atom.denote, Env.get, Place.get]
    exact scan_steps_le N hN costModel oracle _ true _ le 0 sl s w (by simp) (by simp) rfl
  simp only [Exp.exec_val, Exp.exec_world, scan.exp_denote, RArgs.denote, RArgs.writeBack, Atom.denote,
    Env.get, Exp.denote, Args.denote, Place.get, e1]
  have p1 := scan.post N hN s sl 0 le (.byte 32) true ⟨⟨by simp, h1⟩, h2, h3⟩
  generalize (scan N hN s sl 0 le (.byte 32) true).run.fst = i at *
  refine Exp.let_steps_le_costSum _ _ _ _ _ _ _ _ (Exp.steps_le_costSum_at _ _ _ _ _ _ _ rfl _ _) ?_
  refine Exp.ite_steps_le_costSum _ _ _ _ _ _ _ _ _
    (fun _ => Exp.steps_le_costSum_at _ _ _ _ _ _ _ rfl _ _) (fun hi => ?_)
  simp only [Atom.denote, Env.get, Exp.denote, Prim.denote, Args.denote, decide_eq_false_iff_not,
    UInt64.le_iff_toNat_le, Nat.not_le] at hi
  refine Exp.let_steps_le_costSum _ _ _ _ _ _ _ _ (Exp.steps_le_costSum_at _ _ _ _ _ _ _ rfl _ _) ?_
  refine Exp.let_steps_le_costSum _ _ _ _ _ _ _ _ (Exp.steps_le_costSum_at _ _ _ _ _ _ _ rfl _ _) ?_
  refine Exp.callRefB_steps_le_costSum_at _ _ _ _ _ _ _ _ _ _ _ _ _ (nm _) ?_ ?_
  · simp only [RArgs.denote, Atom.denote, Env.get, Place.get, Exp.denote, Prim.denote, Args.denote]
    exact scan_steps_le N hN costModel oracle _ true _ le (i + 1) sl s w (by rw [toNat_add_one_of_lt hi]; omega)
      (by omega) rfl
  simp only [Exp.exec_val, Exp.exec_world, scan.exp_denote, RArgs.denote, RArgs.writeBack, Atom.denote,
    Env.get, Exp.denote, Args.denote, Place.get, Prim.denote, e1]
  have p2 := scan.post N hN s sl (i + 1) le (.byte 32) true
    ⟨⟨by rw [toNat_add_one_of_lt hi]; omega, h1⟩, h2, h3⟩
  generalize (scan N hN s sl (i + 1) le (.byte 32) true).run.fst = j at *
  rw [toNat_add_one_of_lt hi] at p2
  refine Exp.let_steps_le_costSum _ _ _ _ _ _ _ _ (Exp.steps_le_costSum_at _ _ _ _ _ _ _ rfl _ _) ?_
  refine Exp.ite_steps_le_costSum _ _ _ _ _ _ _ _ _
    (fun _ => Exp.steps_le_costSum_at _ _ _ _ _ _ _ rfl _ _) (fun hj => ?_)
  simp only [Atom.denote, Env.get, Exp.denote, Prim.denote, Args.denote, decide_eq_false_iff_not,
    UInt64.le_iff_toNat_le, Nat.not_le] at hj
  refine Exp.let_steps_le_costSum _ _ _ _ _ _ _ _
    (Exp.callRefB_steps_le_costSum_body _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [nm]; simp [siteBase])
      ?_ (Exp.steps_le_costSum_at _ _ _ _ _ _ _ rfl _ _)) ?_
  · simp only [RArgs.denote, Atom.denote, Env.get, Place.get]
    exact methodOk.costLe N hN costModel oracle _ s sl i _ (by omega) _
  refine Exp.ite_steps_le_costSum _ _ _ _ _ _ _ _ _
    (fun _ => Exp.steps_le_costSum_at _ _ _ _ _ _ _ rfl _ _) (fun _ => ?_)
  refine Exp.let_steps_le_costSum _ _ _ _ _ _ _ _
    (Exp.callRefB_steps_le_costSum_body _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [nm]; simp [siteBase])
      ?_ (Exp.steps_le_costSum_at _ _ _ _ _ _ _ rfl _ _)) ?_
  · simp only [RArgs.denote, Atom.denote, Env.get, Place.get]
    exact targetOk.costLe N hN costModel oracle _ s sl i j _ (by omega) (by omega) _
  refine Exp.ite_steps_le_costSum _ _ _ _ _ _ _ _ _
    (fun _ => Exp.steps_le_costSum_at _ _ _ _ _ _ _ rfl _ _) (fun _ => ?_)
  refine Exp.steps_le_costSum_at _ _ _ _ _ _ _ ?_ _ _
  simp only [Exp.mentions, siteBase_instName, versionAt.exp, methodAt.exp, tHTTP.exp, tGET.exp, tHEAD.exp,
    tPOST.exp, eqAt_mentions, RL.err.exp]
  simp [siteBase]

/-- `routeAt` searches the target `[tlo, thi)` once. -/
theorem routeAt.costLe (N : Nat) (hN : N < 2 ^ 32) (costModel : CostModel) (oracle : Oracle) (w : World)
    (s : Slots UInt8 N) (sl tlo thi : UInt64) (h : tlo.toNat ≤ thi.toNat) (hb : Hb) :
    ((routeAt.exp N hN).exec oracle .nil costModel .nil hb (.cons thi (.cons tlo (.cons sl (.cons s .nil)))) w).steps ≤
      (routeAt.exp N hN).costSum costModel .nil (scanOv costModel (thi.toNat - tlo.toNat + 2)) hb := by
  delta routeAt.exp
  refine Exp.let_steps_le_costSum _ _ _ _ _ _ _ _ (Exp.steps_le_costSum_at _ _ _ _ _ _ _ rfl _ _) ?_
  refine Exp.callRefB_steps_le_costSum_at _ _ _ _ _ _ _ _ _ _ _ _ _ (siteBase_instName _ _) ?_
    (Exp.steps_le_costSum_at _ _ _ _ _ _ _ ?_ _ _)
  · simp only [RArgs.denote, Atom.denote, Env.get, Place.get]
    exact scan_steps_le N hN costModel oracle _ true _ thi tlo sl s w h (Nat.le_refl _) rfl
  · simp only [Exp.mentions, siteBase_instName, eqAt_mentions, pRoot.exp, pIndex.exp, pHello.exp,
      pStyle.exp, pCount.exp]
    simp [siteBase]

/-- `parseReqLine`'s cost contract: four searches of the line `[0, le)`. -/
mp cost parseReqLine ≤ (parseReqLine.exp N hN).costSum costModel .nil (scanOv costModel (le.toNat + 2)) .copy := by
  intro N hN costModel oracle w s sl le h
  simp only [parseReqLine.req, Env.get] at h
  exact parseReqLine.costLe N hN costModel oracle w s sl le h.1 h.2.1 h.2.2 .copy

/-- `routeAt`'s cost contract: one search of the target `[tlo, thi)`. -/
mp cost routeAt ≤ (routeAt.exp N hN).costSum costModel .nil (scanOv costModel (thi.toNat - tlo.toNat + 2)) .copy := by
  intro N hN costModel oracle w s sl tlo thi h
  simp only [routeAt.req, Env.get] at h
  exact routeAt.costLe N hN costModel oracle w s sl tlo thi h.1.1 .copy

/-- `decAt` reads the digits from `lo` and stops at `hi`: a run takes at most the steps that the
static cost charges the same term with its loop's count `hi - lo + 1`. -/
theorem decAt.costWithin (N : Nat) (hN : N < 2 ^ 32) (costModel : CostModel) (oracle : Oracle)
    (hi lo : UInt64) (rest : Env [Ty.usize, (⟨UInt8⟩ : Ty).view N]) (w : World)
    (h : lo.toNat ≤ hi.toNat) :
    ((decAt.exp N hN).exec oracle .nil costModel .nil .copy (.cons hi (.cons lo rest)) w).steps ≤
      ((decAt.exp N hN).withCount (hi.toNat - lo.toNat + 1)).cost costModel .nil .copy := by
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
mp cost decAt ≤ ((decAt.exp N hN).withCount (hi.toNat - lo.toNat + 1)).cost costModel .nil .copy := by
  intro N hN costModel oracle w s sl lo hi h
  simp only [decAt.req, Env.get] at h
  exact decAt.costWithin N hN costModel oracle hi lo _ w h.1.1

end Httpd
