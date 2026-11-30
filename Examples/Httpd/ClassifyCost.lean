module

public import Examples.Httpd.HeadersCost
public import Examples.Httpd.Content
public import Millipede.Target.X64.Select
-- The bounds read the bodies of the functions they bound, and cite the costs of the functions of
-- Examples/Httpd/Bytes.lean without their bodies.
import all Examples.Httpd.ReqLine
import all Examples.Httpd.Headers
import all Examples.Httpd.Content

@[expose] public section

/-!
# The costs of the parsers that `classify` calls

`classify` calls `scan`, `parseReqLine`, `routeAt` and `parseHeaders`, which read the bytes of a
request. This module bounds each run of the first three by its static cost under `X64.costModel`,
and a run of `parseHeaders` that meets its precondition on a buffer of 1024 bytes by
`parseHeaders.costLe`, each with a number computed here once. The step bound of
Examples/Httpd/StepCost.lean charges each call that number without reading the callee's term.
-/

namespace Httpd

open Millipede

set_option maxRecDepth 100000

theorem scan.steps_x64 (oracle : Oracle) :
    ∀ env w, ((scan.exp 1024 (by decide)).exec oracle .nil X64.costModel .nil .copy env w).steps ≤ 1609939 :=
  fun env w => Nat.le_trans (Exp.exec_steps_le oracle X64.costModel _ env w)
    (Nat.le_of_eq (by rw [scan_cost, scanAt_x64]))

theorem parseReqLine.steps_x64 (oracle : Oracle) :
    ∀ env w, ((parseReqLine.exp 1024 (by decide)).exec oracle .nil X64.costModel .nil .copy env w).steps ≤ 6471443 :=
  fun env w => Nat.le_trans (Exp.exec_steps_le oracle X64.costModel _ env w) (by
    simp only [Exp.cost, parseReqLine.exp, methodOk.exp, targetOk.exp, versionAt.exp, methodAt.exp,
      tHTTP.exp, tGET.exp, tHEAD.exp, tPOST.exp, RL.err.exp, Hb.of, List.isEmpty_nil, Bool.not_true,
      Bool.false_eq_true, ite_false, scan_cost, scanAt_x64, eqAt_cost_x64]
    decide)

theorem routeAt.steps_x64 (oracle : Oracle) :
    ∀ env w, ((routeAt.exp 1024 (by decide)).exec oracle .nil X64.costModel .nil .copy env w).steps ≤ 1670036 :=
  fun env w => Nat.le_trans (Exp.exec_steps_le oracle X64.costModel _ env w) (by
    simp only [Exp.cost, routeAt.exp, pRoot.exp, pIndex.exp, pHello.exp, pStyle.exp, pCount.exp, Hb.of,
      List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ite_false, scan_cost, scanAt_x64, eqAt_cost_x64]
    decide)

/-- The constants of `parseHeaders`'s bound on a buffer of 1024 bytes under `X64.costModel`. -/
theorem phBase_x64 : phBase 1024 (by decide) X64.costModel = 1760 := by decide
theorem lineA_x64 : lineA 1024 (by decide) = 19738 := by decide
theorem lineB_x64 : lineB = 6151 := rfl
theorem phK_x64 : phK 1024 (by decide) = 13317 := by
  simp only [phK, phBase_x64, lineA_x64, lineB_x64]

/-- Under `X64.costModel`, a run of `parseHeaders` on a slice of the input buffer that meets its
precondition takes at most 13,672,168 steps. -/
theorem parseHeaders.steps_x64 (oracle : Oracle) :
    ∀ env w, parseHeaders.req 1024 (by decide) env →
      ((parseHeaders.exp 1024 (by decide)).exec oracle .nil X64.costModel .nil .copy env w).steps ≤ 13672168 := by
  intro env w h
  match env, h with
  | .cons hb (.cons p0 (.cons sl (.cons s .nil))), h =>
    simp only [parseHeaders.req, Env.get] at h
    have := parseHeaders.costLe 1024 (by decide) oracle w s sl p0 hb h.1.1 h.1.2 h.2.1 h.2.2
    rw [phBase_x64, lineA_x64, lineB_x64, phK_x64] at this
    have := Nat.mul_le_mul_left 13317 (show hb.toNat - p0.toNat ≤ 1024 by omega)
    omega

end Httpd
