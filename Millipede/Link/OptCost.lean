module

public import Millipede.Link.IfaceExport
public import Millipede.Top.ModFrontL

@[expose] public section

/-!
# The charge of an export in the optimised module

A module is compiled after the library optimiser has rewritten its own functions, while the
charge that an export declares is checked against the source module. `ExportCostOk.optimize` says
that an export that runs within its declared charge in the source module does so in the optimised
module too, when every local pass never adds steps and never raises a static step bound. Each
optimised body takes at most the steps of its source body, and every optimised member's charge
is at most its source member's, so the run of the export's body in the optimised module takes at
most the steps of its run in the source module. `ExportCostOk.optimizeL` instantiates it for the
optimiser that `Mod.buildL` runs.

## Theorem map

`ExportCostOk.optimize` rests on `FLib.optimize_body_steps` (Opt/Lib.lean), which combines
`LibOpt.body_steps`, `FLib.optimize_sem` and `FLib.optimize_cost`. `ExportCostOk.optimizeL` adds
`Config.passesAt_stepsOk` and `Config.passesAt_costOk` (Opt/CostLe.lean) at the x64 cost model.
-/

namespace Millipede.Comp.X64

open Millipede Opt

/-- An export runs within its declared charge in the module optimised by `lo` when it does in the
source module, if every local pass of `lo` never adds steps and never raises a static step bound
under the x64 cost model. -/
theorem ExportCostOk.optimize (lo : LibOpt) (hS : ∀ P ∈ lo.passes, P.StepsOk Millipede.X64.costModel)
    (hC : ∀ P ∈ lo.passes, P.CostOk Millipede.X64.costModel) {m : ModSrcI} {e : ExportI m.ownSigs}
    (h : ExportCostOk m e) : ExportCostOk (m.optimize lo) e := by
  obtain ⟨B, hB, hle⟩ := h
  obtain ⟨B', hB', hsteps⟩ := FLib.optimize_body_steps lo _ hS hC m.own e.mem B hB
  exact ⟨B', hB', fun oracle calleeSems hm env w hr =>
    Nat.le_trans (hsteps oracle calleeSems _ _ env w) (hle oracle calleeSems hm env w hr)⟩

/-- An export runs within its declared charge in the module that `Mod.buildL` compiles under
options `o`, optimised by `Mod.libOptL o`, when it does in the source module. -/
theorem ExportCostOk.optimizeL (o : Compile.Options) {m : ModSrcI} {e : ExportI m.ownSigs}
    (h : ExportCostOk m e) : ExportCostOk (m.optimize (Mod.libOptL o)) e :=
  ExportCostOk.optimize _ (Config.passesAt_stepsOk o.opt _ (by decide) []) (Config.passesAt_costOk o.opt _ (by decide) []) h

end Millipede.Comp.X64
