module

public import Examples.Httpd.HeadersCost
public import Examples.Httpd.Content
public import Millipede.Target.X64.Select
-- The bounds read the bodies of the functions they bound and of their callees.
import all Examples.Httpd.Bytes
import all Examples.Httpd.Text
import all Examples.Httpd.ParseSteps
import all Examples.Httpd.ReqLine
import all Examples.Httpd.Headers
import all Examples.Httpd.Content

@[expose] public section

/-!
# The costs of the parsers that `classify` calls

`classify` calls `scan`, `parseReqLine`, `routeAt` and `parseHeaders`, which read the bytes of a
request. This module bounds each run of the first three by its static cost under `X64.κ`, and a run
of `parseHeaders` that meets its precondition on a buffer of 1024 bytes by `parseHeaders.costLe`,
each with a number computed here once. The step bound of Examples/Httpd/StepCost.lean charges each
call that number without reading the callee's term.
-/

namespace Httpd

open Millipede

set_option maxRecDepth 100000

theorem scan.steps_x64 (ω : Oracle) :
    ∀ env w, ((scan.exp 1024 (by decide)).exec ω .nil X64.κ .nil .copy env w).steps ≤ 4009156 :=
  fun env w => Nat.le_trans (Exp.exec_steps_le ω X64.κ _ env w) (by decide)

theorem parseReqLine.steps_x64 (ω : Oracle) :
    ∀ env w, ((parseReqLine.exp 1024 (by decide)).exec ω .nil X64.κ .nil .copy env w).steps ≤ 16068246 :=
  fun env w => Nat.le_trans (Exp.exec_steps_le ω X64.κ _ env w) (by decide)

theorem routeAt.steps_x64 (ω : Oracle) :
    ∀ env w, ((routeAt.exp 1024 (by decide)).exec ω .nil X64.κ .nil .copy env w).steps ≤ 4069178 :=
  fun env w => Nat.le_trans (Exp.exec_steps_le ω X64.κ _ env w) (by decide)

/-- The constants of `parseHeaders`'s bound on a buffer of 1024 bytes under `X64.κ`. -/
theorem phBase_x64 : phBase 1024 (by decide) X64.κ = 1740 := by decide
theorem lineA_x64 : lineA 1024 (by decide) X64.κ = 73621 := by decide
theorem lineB_x64 : lineB 1024 (by decide) X64.κ = 27405 := by decide
theorem phK_x64 : phK 1024 (by decide) X64.κ = 52526 := by
  simp only [phK, phBase_x64, lineA_x64, lineB_x64]

/-- Under `X64.κ`, a run of `parseHeaders` on a slice of the input buffer that meets its
precondition takes at most 53,918,535 steps. -/
theorem parseHeaders.steps_x64 (ω : Oracle) :
    ∀ env w, parseHeaders.req 1024 (by decide) env →
      ((parseHeaders.exp 1024 (by decide)).exec ω .nil X64.κ .nil .copy env w).steps ≤ 53918535 := by
  intro env w h
  match env, h with
  | .cons hb (.cons p0 (.cons sl (.cons s .nil))), h =>
    simp only [parseHeaders.req, Env.get] at h
    have := parseHeaders.costLe 1024 (by decide) X64.κ ω w s sl p0 hb h.1.1 h.1.2 h.2.1 h.2.2
    rw [phBase_x64, lineA_x64, lineB_x64, phK_x64] at this
    have := Nat.mul_le_mul_left 52526 (show hb.toNat - p0.toNat ≤ 1024 by omega)
    omega

end Httpd
