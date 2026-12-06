module

public import Millipede.Backend.BranchCheck
public import Millipede.Backend.RegAlloc
public import Millipede.Backend.X64Regs

/-!
# The backend's passes over Lin

`Backend.run` takes a Lin module over frame slots to a Lin module over the locations of x86-64,
which the selector translates to machine instructions. For each function it runs the branch pass
and checks it with `checkBranch`, then proposes an allocation with `allocate` and checks it with
`checkAlloc`, and last checks that every location is one the selector accepts. A refusal of any
check refuses the module with a message that names the function.

`Backend.runFn_sound` says that what a function returns under the semantics of Lin over slots,
its result through the backend returns under the semantics of Lin over locations, when the two
settings agree but for the junk words and the registers a call destroys. It joins
`BranchCheck.runs_iff` and `AllocCheck.sound`, so it rests on no open claim.
-/

@[expose] public section

namespace Millipede.Backend

open Millipede.Lin
open Millipede.X64 (Reg)

/-- The locations a function over locations names, its parameters included. -/
def locsOf {L : Type} (fn : Fn L) : List L :=
  fn.params ++ fn.code.flatMap fun instr => usesOf instr ++ defsOf instr

/-- Check that every location of an allocated function is one the allocator may assign. -/
def checkAssignable {R : Type} [DecidableEq R] [Repr R] (conv : RegConv R) (fn : Fn (Loc R)) :
    Except String Unit :=
  match (locsOf fn).find? fun loc => !conv.assignable fn.stackSlots loc with
  | some loc => .error s!"{fn.name} uses the location {repr loc}, which may not be assigned"
  | none => .ok ()

/-- The backend's passes over Lin on one function: the branch pass, register allocation and
their checks. -/
def runFn (fn : Fn Nat) : Except String (Fn (Loc Reg)) := do
  let branched : Fn Nat := branchFn fn
  checkBranch fn branched
  let allocated ← checkAlloc x64Regs.callClobbers branched (allocate x64Regs branched)
  checkAssignable x64Regs allocated
  return allocated

/-- The backend's passes over Lin on a module. -/
def run (mod : Module Nat) : Except String (Module (Loc Reg)) := do
  let fns ← mod.fns.mapM fun fn =>
    match runFn fn with
    | .ok fn' => .ok fn'
    | .error msg => .error s!"{fn.name}: {msg}"
  return { name := mod.name, fns, externs := mod.externs }

/-- When the backend accepts a function, whatever the function returns under the setting `src`
of Lin over slots, the function it gives returns under the setting `dst` of Lin over the
registers of x86-64, for every pair of settings that agree but for the junk words and the
caller-saved registers a call destroys. The branch pass keeps every run, by `BranchCheck.runs_iff`,
and the allocation keeps every return, by `AllocCheck.sound`. -/
theorem runFn_sound {width : Nat} (pos : 0 < width) {fn : Fn Nat} {fn' : Fn (Loc Reg)}
    (ok : runFn fn = .ok fn') {src : Setting Nat width} {dst : Setting (Loc Reg) width}
    (agree : SettingsAgree x64Regs.callClobbers src dst) {args : List (Word width)}
    {mem : Memory} {world : World} {out : Returned width}
    (runs : fn.Runs src args mem world out) : fn'.Runs dst args mem world out := by
  simp only [runFn, bind, Except.bind, pure, Except.pure] at ok
  split at ok
  · simp at ok
  · rename_i branchOk
    split at ok
    · simp at ok
    · rename_i allocated allocOk
      split at ok
      · simp at ok
      · simp only [Except.ok.injEq] at ok
        subst ok
        exact AllocCheck.sound allocOk agree
          ((BranchCheck.runs_iff pos branchOk src args mem world out).mpr runs)

end Millipede.Backend
