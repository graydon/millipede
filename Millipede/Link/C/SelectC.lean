module

public import Millipede.Object.ModuleC
public import Millipede.Link.ModuleView

@[expose] public section

/-!
# The selector of a module that calls C functions

A module that calls C functions is selected by `Mod.x64TgtC` on the platform `Mod.cPlatMod`, which
differs from `Compile.cPlat` only at a call of a C function: there it checks the module's alignment
`Mod.alignOkMod` where `cPlat` checks the whole-program alignment `X64.alignOk`. The proofs of a C call
(`ccallSim`) speak of the selection on `cPlat`, so this file relates the two.

Theorem map. `selInstrC_eq` says the two selectors give every instruction of a view the same block
when the view passes both checks, and `selFnC_eq` lifts it to a function by `selFn_congr`.
-/

namespace Millipede.Comp.X64

/-- The selector of `x64TgtC o` gives each instruction of function `i` of the view `V` the block
that the selector on `cPlat` gives it, when `V` passes both `alignOkMod` and `alignOk`. -/
theorem selInstrC_eq (o : Compile.Options) (lvo : Option RegAlloc.LiveSets) {V : Lin.Prog}
    (hal : Mod.alignOkMod V = true ∧ Millipede.X64.alignOk V = true) (frs rls : Array Nat) {i : Nat}
    {fn : Lin.Fn}
    (hv : V.funs[i]? = some fn) (pc : Nat) (ins : Lin.Instr) :
    ((Mod.x64TgtC o).selFast lvo V (Sel.ticksOf V) V.funs.toArray frs rls).instr V i pc fn ins =
      Millipede.X64.selInstr (Compile.x64K o) (Compile.x64C o) o.sel lvo V i pc fn ins Compile.cPlat := by
  -- `x64TgtC` selects on `cPlatMod`, which differs from `cPlat` only in the alignment check of a C call
  refine (Millipede.X64.selInstrArr_eq (Compile.x64K o) (Compile.x64C o) o.sel lvo hv pc ins
    Mod.cPlatMod).trans ?_
  cases ins with
  | ext sym nr x args cs =>
    cases cs with
    | none => rfl
    | some n =>
      simp only [Millipede.X64.selInstr, Mod.cPlatMod, Compile.cPlat, Compile.cPlatOf, hal.1, hal.2,
        ite_true]
  | _ => rfl

/-- The selector of `x64TgtC o` selects each function of the view `V` as the selector on `cPlat`
does, when `V` passes both `alignOkMod` and `alignOk`. -/
theorem selFnC_eq (o : Compile.Options) (lvo : Option RegAlloc.LiveSets) {V : Lin.Prog}
    (hal : Mod.alignOkMod V = true ∧ Millipede.X64.alignOk V = true) (frs rls : Array Nat) (ms : String)
    {i : Nat} {fn : Lin.Fn} (hv : V.funs[i]? = some fn) :
    Sel.selFn ((Mod.x64TgtC o).selFast lvo V (Sel.ticksOf V) V.funs.toArray frs rls) V i fn =
      Sel.selFn (Millipede.X64.selector (Compile.x64K o) (Compile.x64C o) o.sel lvo Compile.cPlat ms V)
        V i fn :=
  Mod.selFn_congr (fun pc ins => selInstrC_eq o lvo hal frs rls hv pc ins) rfl rfl

end Millipede.Comp.X64
