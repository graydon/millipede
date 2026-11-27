module

public import Examples.Httpd.HeadersCost
public import Examples.Httpd.Main
public import Examples.Httpd.CostCalls
public import Millipede.Top.PathBound
meta import Examples.Httpd.HeadersCost
meta import Examples.Httpd.Main
meta import Examples.Httpd.CostCalls
meta import Millipede.Top.PathBound
-- The cost theorems read the bodies of the functions they bound.
import all Examples.Httpd.Bytes
import all Examples.Httpd.Text
import all Examples.Httpd.OutBuf
import all Examples.Httpd.InBuf
import all Examples.Httpd.Decimal
import all Examples.Httpd.ParseSteps
import all Examples.Httpd.ReqLine
import all Examples.Httpd.Headers
import all Examples.Httpd.Content
import all Examples.Httpd.Response
import all Examples.Httpd.Server

@[expose] public section

/-!
# The step bound of the server

A reactor step of the server reads the header block at most once, with one call of `parseHeaders`
inside `classify`, and on a buffer of 1024 bytes `parseHeaders.costLe` bounds that call by
53,343,975 steps under `X64.κ`. Every other part of the step is charged its static cost. Since the
server is safe, every call of `parseHeaders` meets its precondition, so `Exp.exec_steps_le_costOv`
bounds the step by its static cost with that call charged 53,343,975, which is 79,468,406 steps.
`httpd.stepBound` states the round bound of 100,000,000, and `httpd.machineBound` carries it to
the instructions that the x64 Linux image runs in each reactor step.
-/

namespace Httpd

open Millipede

/-- The constants of `parseHeaders`'s bound on a buffer of 1024 bytes under `X64.κ`. -/
theorem phBase_x64 : phBase 1024 (by decide) X64.κ = 1740 := by decide
theorem lineA_x64 : lineA 1024 (by decide) X64.κ = 73621 := by decide
theorem lineB_x64 : lineB 1024 (by decide) X64.κ = 26845 := by decide
theorem phK_x64 : phK 1024 (by decide) X64.κ = 51966 := by
  simp only [phK, phBase_x64, lineA_x64, lineB_x64]

/-- Under `X64.κ`, a run of `parseHeaders` on a slice of the input buffer that meets its
precondition takes at most 53,343,975 steps. -/
theorem parseHeaders_x64 (ω : Oracle) (env : Env [Ty.u64, Ty.u64, Ty.u64, (⟨UInt8⟩ : Ty).view 1024])
    (w : World) (h : parseHeaders.req 1024 (by decide) env) :
    ((parseHeaders.exp 1024 (by decide)).exec ω X64.κ .copy env w).steps ≤ 53343975 := by
  match env, h with
  | .cons hb (.cons p0 (.cons sl (.cons s .nil))), h =>
    simp only [parseHeaders.req, Env.get] at h
    have := parseHeaders.costLe 1024 (by decide) X64.κ ω w s sl p0 hb h.1.1 h.1.2 h.2.1 h.2.2
    rw [phBase_x64, lineA_x64, lineB_x64, phK_x64] at this
    have := Nat.mul_le_mul_left 51966 (show hb.toNat - p0.toNat ≤ 1024 by omega)
    omega

/-- The functions of a step other than `parseHeaders` that make no call of it. -/
theorem noPH_findEnd (ω : Oracle) (κ : CostModel) (c : Nat) :
    (findEnd.exp 1024 (by decide)).CallsWithin ω κ "Httpd.parseHeaders" c :=
  Exp.callsWithin_of_mentions _ _ _ _ _ (by decide)
theorem noPH_scan (ω : Oracle) (κ : CostModel) (c : Nat) :
    (scan.exp 1024 (by decide)).CallsWithin ω κ "Httpd.parseHeaders" c :=
  Exp.callsWithin_of_mentions _ _ _ _ _ (by decide)
theorem noPH_parseReqLine (ω : Oracle) (κ : CostModel) (c : Nat) :
    (parseReqLine.exp 1024 (by decide)).CallsWithin ω κ "Httpd.parseHeaders" c :=
  Exp.callsWithin_of_mentions _ _ _ _ _ (by decide)
theorem noPH_routeAt (ω : Oracle) (κ : CostModel) (c : Nat) :
    (routeAt.exp 1024 (by decide)).CallsWithin ω κ "Httpd.parseHeaders" c :=
  Exp.callsWithin_of_mentions _ _ _ _ _ (by decide)
theorem noPH_refuse (ω : Oracle) (κ : CostModel) (c : Nat) :
    Dec.refuse.exp.CallsWithin ω κ "Httpd.parseHeaders" c :=
  Exp.callsWithin_of_mentions _ _ _ _ _ (by decide)
theorem noPH_more (ω : Oracle) (κ : CostModel) (c : Nat) :
    Dec.more.exp.CallsWithin ω κ "Httpd.parseHeaders" c :=
  Exp.callsWithin_of_mentions _ _ _ _ _ (by decide)
theorem noPH_apply (ω : Oracle) (κ : CostModel) (c : Nat) :
    apply.exp.CallsWithin ω κ "Httpd.parseHeaders" c :=
  Exp.callsWithin_of_mentions _ _ _ _ _ (by decide)
theorem noPH_writeOut (ω : Oracle) (κ : CostModel) (c : Nat) :
    writeOut.exp.CallsWithin ω κ "Httpd.parseHeaders" c :=
  Exp.callsWithin_of_mentions _ _ _ _ _ (by decide)
theorem noPH_writeLog (ω : Oracle) (κ : CostModel) (c : Nat) :
    writeLog.exp.CallsWithin ω κ "Httpd.parseHeaders" c :=
  Exp.callsWithin_of_mentions _ _ _ _ _ (by decide)
theorem noPH_fill (ω : Oracle) (κ : CostModel) (c : Nat) :
    (InBuf.fill.exp 1024 (by decide)).CallsWithin ω κ "Httpd.parseHeaders" c :=
  Exp.callsWithin_of_mentions _ _ _ _ _ (by decide)

/-- Unfolds `Exp.CallsWithin` over a term down to the functions it calls, with the facts given. -/
macro "calls_unfold" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [Millipede.Exp.CallsWithin, Millipede.siteBase, String.reduceToList,
    Char.reduceBNe, Bool.and_self, Bool.and_true, List.takeWhile_cons_of_pos,
    List.takeWhile_cons_of_neg, List.takeWhile_nil, String.ofList_cons, String.reduceSingleton,
    String.ofList_nil, String.append_empty, String.reduceAppend, String.reduceEq, ite_false,
    ite_true, and_true, true_and, Bool.false_eq_true, not_false_eq_true, Millipede.Hb.of,
    List.isEmpty_nil, List.isEmpty_cons, Bool.not_true, Bool.not_false, $ls,*])

/-- `classify` calls `parseHeaders` once, on a slice of the input buffer. -/
theorem classify_calls (ω : Oracle) :
    classify.exp.CallsWithin ω X64.κ "Httpd.parseHeaders" 53343975 := by
  calls_unfold [classify.exp, noPH_findEnd, noPH_scan, noPH_parseReqLine, noPH_routeAt,
    noPH_refuse, noPH_more]
  exact parseHeaders_x64 ω

/-- `serveNext` calls `parseHeaders` through `classify`. -/
theorem serveNext_calls (ω : Oracle) :
    serveNext.exp.CallsWithin ω X64.κ "Httpd.parseHeaders" 53343975 := by
  calls_unfold [serveNext.exp, classify_calls, noPH_apply, noPH_writeOut, noPH_fill]

/-- A reactor step calls `parseHeaders` through `serveNext`. -/
theorem step_calls (ω : Oracle) :
    httpd.step.CallsWithin ω X64.κ "Httpd.parseHeaders" 53343975 := by
  calls_unfold [httpd, stepR.exp, serveNext_calls, noPH_writeOut, noPH_writeLog]

set_option maxRecDepth 100000 in
/-- The server's reactor steps each take at most 100,000,000 steps of the source semantics under
`X64.κ`, for every oracle: each step makes at most one call of `parseHeaders`, which takes at most
53,343,975 steps, and the rest of the step at most its static cost. -/
theorem httpd.stepBound (ω : Oracle) (k : Nat) : httpd.stepSteps ω X64.κ (k + 1) ≤ 100000000 := by
  have := Exp.exec_steps_le_costOv ω X64.κ "Httpd.parseHeaders" 53343975 httpd.step (step_calls ω)
    httpd.stepHb _ _ ((httpd.safe ω).2 k)
  exact Nat.le_trans this (by decide)

/-- On x64 Linux, the image of the server runs at most 100,000,000 instructions in each reactor
step, and at most the static cost of `init` before the first. -/
theorem httpd.machineBound (b : ByteArray) (hb : compile httpd x64Linux = .ok b) :
    ∃ s₀, x64Linux.fmt.load b.data.toList = some s₀ ∧ ∀ ω : Oracle,
      (Machine.run x64Linux s₀ ω).StepsWithin (httpd.events ω)
        (fun k => if k = 0 then httpd.init.cost X64.κ .copy else 100000000) :=
  compile_path httpd b _ hb httpd.safe fun ω k => by
    cases k with
    | zero => exact Program.stepSteps_le_stepCost httpd ω X64.κ 0
    | succ k => exact httpd.stepBound ω k

end Httpd
