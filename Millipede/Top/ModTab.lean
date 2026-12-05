module

public import Millipede.Top.Modules

@[expose] public section

/-!
# Programs over a table of named functions

A program made by `mp program` carries at each call site the closed body of its callee, so a
callee reached along many paths is lowered once per path when the program is lowered by itself.
A table of the program's named functions that agrees with every call site (`Program.Coh`) lets the
frontend check, optimise and lower each function once. `Mod.ProgTab p` is such a table for program
`p`, and `Mod.optimizedL` runs the Core passes and the lowering over it, which the targets other
than x64 Linux use to compile a program as one module.

The headline theorems are `Mod.optimizedL_prog` and `Mod.optimizedL_lowered`, which say that the
program and the lowering that `Mod.optimizedL` gives are those of `Mod.optimized` and
`Compile.lowerAt`, so a table changes the time the build takes and never its result. They rest on
`Compile.lowerAtT_eq`, `Compile.lowerAtSt_eq`, `Opt.Config.optimizeT_prog` and
`Opt.OptSt.progT_eq`, which reads a program after `inline` from its table.
-/

namespace Millipede

/-- Data with evidence: a table of the named functions of program `p`, in which `T` is the data
and the other two fields are proofs. -/
structure Mod.ProgTab (p : Program) where
  /-- the functions, each under its name with its closed body -/
  T : FnTable
  /-- every call site of `p` calls the function of `T` of its name with that function's body -/
  coh : p.Coh T
  /-- no two functions of `T` have one name -/
  distinct : T.Distinct

/-- The table of the closed program of a library program. The compiler lowers the closed program
`l.lp.closed` rather than `p`, because the closed program shares the body of each callee among its
call sites in memory, while a program written out as a term may hold a copy of the body at each. -/
def Compile.Lib.progTab {p : Program} (l : Compile.Lib p) : Mod.ProgTab l.lp.closed :=
  ⟨l.T, l.coh, l.T_distinct⟩

/-- The program of an optimiser state, read from the table of bodies after `inline` when the state
waits for `fold` and has one, so that the program is not rebuilt with a copy of each inlined body
at every call path. -/
def Opt.OptSt.progT {costModel : CostModel} {frameModel : FrameModel} :
    Opt.OptSt costModel frameModel → Program
  | .inl ip => match ip.tab0 with
    | some tp => tp.1.prog
    | none => Opt.inlProg ip.nl ip.tp.prog
  | s => s.prog

theorem Opt.OptSt.progT_eq {costModel : CostModel} {frameModel : FrameModel}
    (s : Opt.OptSt costModel frameModel) : s.progT = s.prog := by
  cases s with
  | inl ip =>
    simp only [Opt.OptSt.progT, Opt.OptSt.prog]
    split
    · rename_i tp _; exact tp.2
    · rfl
  | _ => rfl

/-- Data with evidence: a program after the Core passes with its lowered form, and a table of its
named functions when the passes left it in the table of the source. -/
structure Mod.OptLowered where
  /-- the program after the Core passes -/
  prog : Program
  /-- its lowered form, or the refusal of the checks before lowering -/
  lowered : Except String Compile.Lowered
  /-- a table that agrees with every call site of `prog`, when there is one -/
  tab : Option {T : FnTable // prog.Coh T} := none

/-- `Mod.optimized` with its lowering, computed over the table `tab` when there is one. Over a
table, a program that fails the checks or runs no pass is lowered by `Compile.lowerAtT`, and one
that runs the passes with no imports is optimised and lowered with each function of the table
visited once (`Opt.Config.optimizeT`). The passes that keep imports have no table form, so a
program with imports is optimised and lowered as a whole. -/
def Mod.optimizedL (o : Compile.Options) (t : Target) (p : Program) (imports : List String) :
    Option (Mod.ProgTab p) → Mod.OptLowered
  | none => let q := Mod.optimized o t p imports; ⟨q, Compile.lowerAt q, none⟩
  | some tab =>
    if !Compile.checksT tab.T p || o.opt.passes.isEmpty then
      ⟨p, Compile.lowerAtT tab.T p, some ⟨tab.T, tab.coh⟩⟩
    else if imports.isEmpty then
      let st := o.opt.optimizeT t.costModel t.frameModel p tab.T tab.coh tab.distinct
      ⟨st.progT, Compile.lowerAtSt st, none⟩
    else let q := Mod.optimized o t p imports; ⟨q, Compile.lowerAt q, none⟩

/-- The program of `Mod.optimizedL` is that of `Mod.optimized`, with or without a table. -/
theorem Mod.optimizedL_prog (o : Compile.Options) (t : Target) (p : Program) (imports : List String)
    (tab : Option (Mod.ProgTab p)) :
    (Mod.optimizedL o t p imports tab).prog = Mod.optimized o t p imports := by
  cases tab with
  | none => rfl
  | some tab =>
    -- the table's checks are the program's, and the optimiser over a table optimises the program
    simp only [Mod.optimizedL, Compile.checksT_eq tab.coh, Mod.optimized]
    by_cases hc : Compile.checks p = true <;> by_cases hp : o.opt.passes.isEmpty = true
    all_goals first
      | simp [hc, hp, Opt.Config.optimize]; done
      | skip
    simp only [hc, hp, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    split
    · rename_i hi; simp only [List.isEmpty_iff] at hi; subst hi
      rw [Opt.OptSt.progT_eq, Opt.Config.optimizeT_prog]
    · simp [hc]

/-- The lowering of `Mod.optimizedL` is `Compile.lowerAt` of the program of `Mod.optimized`, with
or without a table. -/
theorem Mod.optimizedL_lowered (o : Compile.Options) (t : Target) (p : Program)
    (imports : List String) (tab : Option (Mod.ProgTab p)) :
    (Mod.optimizedL o t p imports tab).lowered = Compile.lowerAt (Mod.optimized o t p imports) := by
  rw [← Mod.optimizedL_prog o t p imports tab]
  cases tab with
  | none => rfl
  | some tab =>
    -- each branch lowers its program by a form equal to `Compile.lowerAt`
    simp only [Mod.optimizedL]
    split
    · exact Compile.lowerAtT_eq tab.coh
    · split
      · exact (Compile.lowerAtSt_eq _).trans (by rw [Opt.OptSt.progT_eq])
      · rfl

end Millipede
