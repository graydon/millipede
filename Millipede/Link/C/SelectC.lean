module

public import Millipede.Object.ModuleC
public import Millipede.Link.ModuleView

@[expose] public section

/-!
# The selector of a module that calls C functions

A module that calls C functions is selected by `Mod.x64TgtC`, which is the selector of the platform
`Compile.cPlat` except at a call of a C function: there it checks the module's alignment
`Mod.alignOkMod` where the whole-program selector checks `X64.alignOk`. The proofs of a C call
(`ccallSim`) speak of the selection on `cPlat`, so this file relates the two.

Theorem map. `selInstrC_eq` says the two selectors give every instruction of a view the same block
when the view passes both checks, and `selFnC_eq` lifts it to a function by `selFn_congr`.
`countC_cCall` shows that the instruction count of `x64TgtC` charges a call of a C function nothing
when the view fails `alignOk`, which every library module whose root function returns does, so the
budget check of such a module leaves out the call's block.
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
  have harr := Millipede.X64.selInstrArr_eq (Compile.x64K o) (Compile.x64C o) o.sel lvo hv pc ins
    Compile.cPlat
  cases ins with
  | ext sym nr x args cs =>
    cases cs with
    | none => exact harr
    | some n =>
      show (if Mod.alignOkMod V then _ else _) = _
      rw [hal.1]
      simp only [Millipede.X64.selInstr, hal.2]
      rfl
  | _ => exact harr

/-- The selector of `x64TgtC o` selects each function of the view `V` as the selector on `cPlat`
does, when `V` passes both `alignOkMod` and `alignOk`. -/
theorem selFnC_eq (o : Compile.Options) (lvo : Option RegAlloc.LiveSets) {V : Lin.Prog}
    (hal : Mod.alignOkMod V = true ∧ Millipede.X64.alignOk V = true) (frs rls : Array Nat) (ms : String)
    {i : Nat} {fn : Lin.Fn} (hv : V.funs[i]? = some fn) :
    Sel.selFn ((Mod.x64TgtC o).selFast lvo V (Sel.ticksOf V) V.funs.toArray frs rls) V i fn =
      Sel.selFn (Millipede.X64.selector (Compile.x64K o) (Compile.x64C o) o.sel lvo Compile.cPlat ms V)
        V i fn :=
  Mod.selFn_congr (fun pc ins => selInstrC_eq o lvo hal frs rls hv pc ins) rfl rfl

/-- The instruction count of `x64TgtC o` charges a call of a C function nothing in a view that
fails `alignOk`, because the count is that of the selector on `cPlat`, which refuses the call
there. -/
theorem countC_cCall (o : Compile.Options) (lvo : Option RegAlloc.LiveSets) {V : Lin.Prog}
    (hal : Millipede.X64.alignOk V = false) (i pc : Nat) (fn : Lin.Fn) (sym : String) (nr : Bool)
    (x : Nat) (args : List Flat.ExtArg) (n : Nat) (hsym : sym ≠ "exit" ∧ sym ≠ "write" ∧ sym ≠ "read") :
    ((Mod.x64TgtC o).counts lvo).ins V i pc fn (.ext sym nr x args (some n)) = 0 := by
  obtain ⟨h1, h2, h3⟩ := hsym
  simp only [Mod.x64TgtC, Millipede.X64.counts, Millipede.X64.instrs]
  split
  · rename_i heq
    simp only [Millipede.X64.selInstr, hal, Bool.false_eq_true, ite_false] at heq
    split at heq <;> cases heq
  · rfl

end Millipede.Comp.X64
