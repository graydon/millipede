module

public import Millipede.Top.Compile
public import Millipede.Compile.LowerStack
public import Millipede.Compile.LinearizeLower
public import Millipede.Target.X64.SelectCall
public import Millipede.Target.SelLower

@[expose] public section

/-!
# The pipeline on x64 Linux

This module follows a lowered program through the x64 backend, which linearizes it with `main`'s
block of `p.mainData` bytes, selects instructions and checks the budget. `run_of_init` says that
from any start satisfying `Init`, the x64 machine running the selected code has the source
program's trace, never gets stuck, keeps its stack within the bound of the selected program and
runs each reactor step within the steps the source semantics takes in it. It is the shared
theorems of the selection at x64's package `pkg`.
-/

namespace Millipede.X64

open Sel (wa)

set_option allowUnsafeReducibility true in
attribute [local reducible] isa

/-- From any `Init` state, the x64 machine running the selected code of a lowered program never gets
stuck, produces the source program's events, keeps its stack within the bound of the selected
program and runs each reactor step within `p.stepSteps oracle costModel k` instructions. `P'` is any
lock-step refinement `L` of the linearized program by the Lin passes before selection, the
selected code passes the budget check. -/
theorem run_of_init {k c : Nat} {mb : Sel.Flags} (hk : KC k c) {p : Program} {fp : Flat.Prog}
    (hl : Flat.lower p = .ok fp) (hH : Flat.MemHyp p) {P' : Lin.Prog}
    (L : RegAlloc.Lock (Lin.linearize fp p.mainData) P' k c) {A : Asm.Prog arch}
    (hsel : select k c P' mb = .ok A) {C : Sel.Cert}
    (hb : Sel.budgetOk (counts k c mb (RegAlloc.Live.of P')) costModel P' C = true)
    {symTab : String → Option UInt64} {lo N : Nat} {m₀ : State}
    (hI : Init k c P' A symTab lo N m₀) (oracle : Oracle) :
    let m := Machine.run x64Linux m₀ oracle
    m.NeverStuck ∧ TraceEq m.trace (p.events oracle) ∧ m.StackWithin (P'.stackBytes (frameModel.words k c)) ∧
      m.StepsWithin (p.events oracle) (fun k => p.stepSteps oracle costModel k) := by
  have hS : (pkg k c mb P' A symTab lo N).Laws := pkg_laws hk hsel (L.wf (Lin.lower_linearize_wf hl p.mainData)) hI.bound
    (Nat.lt_of_le_of_lt hI.region.top (by decide))
  obtain ⟨h1, h2, h3⟩ := Sel.select_lower_sound (S' := pkg k c mb _ A symTab lo N) costModel laws hl hH L hS hI oracle trivial
  refine ⟨h1, h2, fun n s hn => ?_, Machine.Exec.StepsWithin.of_instrs _ <| Sel.select_lower_cost (S' := pkg k c mb _ A symTab lo N) hl hH L hS hb
    hI oracle trivial⟩
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp hn
  show (m₀.regs.gpr .rsp - t.1.regs.gpr .rsp).toNat ≤ _
  rw [hI.sp]
  exact h3 n t ht

end Millipede.X64
