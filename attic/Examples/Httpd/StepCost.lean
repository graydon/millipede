module

public import Examples.Httpd.ClassifyCost
public import Examples.Httpd.ServeCost
public import Examples.Httpd.Main
public import Millipede.Top.PathBound
-- The bound reads the bodies of the step and of the two functions it inlines.
import all Examples.Httpd.Server
import all Examples.Httpd.Main

@[expose] public section

/-!
# The step bound of the server

A reactor step of the server runs `stepR`, which calls `serveNext`, which calls `classify`. The
summary `stepσ` charges every other call that these three make the bound proved for its callee in
Examples/Httpd/ServeCost.lean or Examples/Httpd/ClassifyCost.lean, so the static cost
`httpd.step.costSum` reads the terms of the three functions only. A call of `parseHeaders` is
charged 13,672,168 steps, which bounds the calls that meet its precondition. Since the server is
safe, every call meets its callee's precondition, so `Exp.exec_steps_le_costSum` bounds each step by
that static cost, which is 25,726,583 steps. `httpd.stepBound` states the round bound of
100,000,000, and `httpd.machineBound` carries it to the instructions that the x64 Linux image runs
in each reactor step.
-/

namespace Httpd

open Millipede

/-- The charge of each call that `stepR`, `serveNext` and `classify` make, except those of
`serveNext` and `classify`, which the step's cost reads in place. -/
def stepσ : CostSummary := fun n =>
  if n = "Httpd.writeOut" then some fun _ => 848
  else if n = "Httpd.writeLog" then some fun _ => 970
  else if n = "Httpd.readMore" then some fun _ => 470188
  else if n = "Httpd.serveDec" then some fun _ => 349542
  else if n = "Httpd.findEnd$1024" then some fun _ => 1825997
  else if n = "Httpd.Dec.refuse" then some fun _ => 320
  else if n = "Httpd.Dec.more" then some fun _ => 370
  else if n = "Httpd.scan$1024" then some fun _ => 1609939
  else if n = "Httpd.parseReqLine$1024" then some fun _ => 6471443
  else if n = "Httpd.routeAt$1024" then some fun _ => 1670036
  else if n = "Httpd.parseHeaders$1024" then some fun _ => 13672168
  else none

/-- Every call that `stepσ` charges stays within its charge. -/
theorem step_calls (oracle : Oracle) : httpd.step.SumWithin oracle .nil X64.costModel .nil stepσ := by
  simp only [httpd, stepR.exp, serveNext.exp, classify.exp, Exp.SumWithin, stepσ, String.reduceEq,
    ↓reduceIte, Bool.false_eq_true, Hb.of, List.isEmpty_nil, List.isEmpty_cons, Bool.not_true,
    Bool.not_false, and_true, true_and, writeOut.steps_x64, writeLog.steps_x64, readMore.steps_x64,
    serveDec.steps_x64, findEnd.steps_x64, Dec.refuse.steps_x64, Dec.more.steps_x64,
    scan.steps_x64, parseReqLine.steps_x64, routeAt.steps_x64, implies_true]
  exact fun env w h => parseHeaders.steps_x64 oracle env w h.2

/-- A reactor step of a safe program takes at most the step's static cost under a summary that
every call stays within. Stated for every program, so that its proof does not unfold a step. -/
theorem Program.stepSteps_le_costSum (p : Program) (hp : p.Safe) (oracle : Oracle) (costModel : CostModel)
    (summary : CostSummary) (h : p.step.SumWithin oracle .nil costModel .nil summary) (k : Nat) :
    p.stepSteps oracle costModel (k + 1) ≤ p.step.costSum costModel .nil summary p.stepHb :=
  Exp.exec_steps_le_costSum oracle costModel summary p.step h p.stepHb _ _ ((hp oracle).2 k)

/-- The step's static cost under `stepσ`. -/
theorem step_costSum : httpd.step.costSum X64.costModel .nil stepσ httpd.stepHb = 25726583 := by
  decide +kernel

/-- The server's reactor steps each take at most 100,000,000 steps of the source semantics under
`X64.costModel`, for every oracle. -/
theorem httpd.stepBound (oracle : Oracle) (k : Nat) : httpd.stepSteps oracle X64.costModel (k + 1) ≤ 100000000 :=
  Nat.le_trans (Program.stepSteps_le_costSum httpd httpd.safe oracle X64.costModel stepσ (step_calls oracle) k)
    (step_costSum ▸ (by decide))

/-- On x64 Linux, the image of the server runs at most 100,000,000 instructions in each reactor
step, and at most the static cost of `init` before the first. -/
theorem httpd.machineBound (b : ByteArray) (hb : compile httpd x64Linux = .ok b) :
    ∃ s₀, x64Linux.fmt.load b.data.toList = some s₀ ∧ ∀ oracle : Oracle,
      (Machine.run x64Linux s₀ oracle).StepsWithin (httpd.events oracle)
        (fun k => if k = 0 then httpd.init.cost X64.costModel .nil .copy else 100000000) :=
  compile_path httpd b _ hb httpd.safe fun oracle k => by
    cases k with
    | zero => exact Program.stepSteps_le_stepCost httpd oracle X64.costModel 0
    | succ k => exact httpd.stepBound oracle k

end Httpd
