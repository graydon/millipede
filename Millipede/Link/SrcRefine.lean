module

public import Millipede.Link.SrcDom

@[expose] public section

/-!
# Refinement of an imported function by its compiled export

An importing module is compiled against the Core function `f` that its added functions name for an
import, while the exporting module may compile an optimised function `g` in its place. The link is
sound when `g` refines `f` (`FnDef.Refines`): both have the same name, parameters and result type,
`g` gives the same result as `f`, is safe wherever `f` is and takes no more steps there, and a Core
call of `g` charges no more stack than one of `f`.

Theorem map:
- `FnDef.Refines.refl` and `FnDef.Refines.trans`: refinement is a preorder.
- `FnDef.Refines.name`, `FnDef.Refines.params`, `FnDef.Refines.ret`: the two functions agree on
  their names and types.
- `ImpSrc.of_refine`: the contract of an import compiled from `g` is one for `f`.
- `refines_of_stackRefines`: a function of the optimised program refines its source definition
  when the compile's check `Mod.checkExportStack` relates the two, from `optKeepsBodies`.
- `exportRefines` proves `ExportRefines.Statement`: an export's Core function refines the source
  definition of its name in the exporting module's program, the same function for an added
  function and by `refines_of_stackRefines` for a lowered one.
- `compile_exportRefines`: every export of a successful `compileModular` for x64 Linux has an
  optimised definition that refines its source definition, from `Mod.compile_exportRefinesStack`
  and `refines_of_stackRefines`. `optKeepsBodies` says that the
  Core passes keep the bodies of the functions a coherent program calls (`FnTable.KeepsBodies`),
  from `Mod.optimized_coreDefs_siteLe`; `FnTable.KeepsBodies.resultDef` reads it through
  `Mod.resultDef` and `BodyLaws.of_le` converts the passes' laws. `Exp.wordParam_lt` bounds a word
  parameter's number by the parameters.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The body `b'` keeps the meaning of the body `b` of the same parameters and result type: from
every environment it gives `b`'s value and world, and it is safe wherever `b` is and there takes at
most `b`'s steps under the x64 cost model. These are the laws of an optimised body. This is
proof-only evidence. -/
structure BodyLaws {ps : List Ty} {r : Ty} (b b' : Exp [] ps r) : Prop where
  /-- `b'` gives `b`'s value and world -/
  denote : ∀ oracle env w, b'.denote oracle .nil env w = b.denote oracle .nil env w
  /-- `b'` is safe wherever `b` is -/
  safe : ∀ oracle env w, b.safe oracle .nil env w → b'.safe oracle .nil env w
  /-- where `b` is safe, `b'` takes at most `b`'s steps -/
  steps : ∀ oracle env w, b.safe oracle .nil env w →
    (b'.exec oracle .nil Millipede.X64.costModel .nil .copy env w).steps ≤
      (b.exec oracle .nil Millipede.X64.costModel .nil .copy env w).steps

/-- The body `b'` refines the body `b`: it keeps `b`'s meaning (`BodyLaws`), and it keeps in frame
slots and returns in words whatever `b` does, so a caller compiled against `b` passes and reads
its words where `b'` expects them. This is proof-only evidence. -/
structure BodyRefines {ps : List Ty} {r : Ty} (b b' : Exp [] ps r) : Prop extends BodyLaws b b' where
  /-- a parameter that `b'` keeps in a frame slot `b` keeps in one too -/
  wordParam : ∀ i, b'.wordParam i = true → b.wordParam i = true
  /-- when `b'` returns its result in words, so does `b` -/
  wordRet : b'.wordRet = true → b.wordRet = true

theorem BodyRefines.refl {ps : List Ty} {r : Ty} (b : Exp [] ps r) : BodyRefines b b :=
  ⟨⟨fun _ _ _ => rfl, fun _ _ _ h => h, fun _ _ _ _ => Nat.le_refl _⟩, fun _ h => h, id⟩

theorem BodyRefines.trans {ps : List Ty} {r : Ty} {b₁ b₂ b₃ : Exp [] ps r}
    (h₁ : BodyRefines b₁ b₂) (h₂ : BodyRefines b₂ b₃) : BodyRefines b₁ b₃ :=
  ⟨⟨fun o e w => (h₂.denote o e w).trans (h₁.denote o e w),
    fun o e w h => h₂.safe o e w (h₁.safe o e w h),
    fun o e w h => Nat.le_trans (h₂.steps o e w (h₁.safe o e w h)) (h₁.steps o e w h)⟩,
    fun i h => h₁.wordParam i (h₂.wordParam i h), fun h => h₁.wordRet (h₂.wordRet h)⟩

/-- The function `g` refines the function `f`: it is `f` with a body that refines `f`'s
(`BodyRefines`), and a Core call of it charges at most the stack of one of `f` under the x64 Linux
frame model. This is proof-only evidence. -/
structure _root_.Millipede.FnDef.Refines (f g : FnDef) : Prop where
  /-- `g` is `f` with a body that refines `f`'s -/
  body : ∃ b : Exp [] f.params f.ret, g = ⟨f.name, f.params, f.ret, b⟩ ∧ BodyRefines f.body b
  /-- a call of `g` charges at most the stack of a call of `f` -/
  stack : g.coreStack x64Linux.frameModel ≤ f.coreStack x64Linux.frameModel

theorem _root_.Millipede.FnDef.Refines.refl (f : FnDef) : f.Refines f :=
  ⟨⟨f.body, rfl, BodyRefines.refl _⟩, Nat.le_refl _⟩

theorem _root_.Millipede.FnDef.Refines.trans {f g h : FnDef} (h₁ : f.Refines g) (h₂ : g.Refines h) :
    f.Refines h := by
  obtain ⟨⟨b, rfl, hb⟩, s₁⟩ := h₁
  obtain ⟨⟨b', rfl, hb'⟩, s₂⟩ := h₂
  exact ⟨⟨b', rfl, hb.trans hb'⟩, Nat.le_trans s₂ s₁⟩

theorem _root_.Millipede.FnDef.Refines.name {f g : FnDef} (R : f.Refines g) : g.name = f.name := by
  obtain ⟨⟨b, rfl, -⟩, -⟩ := R; rfl

theorem _root_.Millipede.FnDef.Refines.params {f g : FnDef} (R : f.Refines g) :
    g.params = f.params := by
  obtain ⟨⟨b, rfl, -⟩, -⟩ := R; rfl

theorem _root_.Millipede.FnDef.Refines.ret {f g : FnDef} (R : f.Refines g) : g.ret = f.ret := by
  obtain ⟨⟨b, rfl, -⟩, -⟩ := R; rfl

/-- An import whose contract holds for a source with function `g` has a contract for a source with
any function `f` that `g` refines, with the same parameter kinds. Safety of `f` gives safety of `g`,
where `g` gives `f`'s result within `f`'s steps, and `g`'s parameters and result are words where
`f`'s are. -/
theorem ImpSrc.of_refine {k : Nat} {src : ExportSrc} {im : Imp} {f : FnDef} (hI : ImpSrc k src im)
    (R : f.Refines src.fn) : ∃ src₀ : ExportSrc, src₀.fn = f ∧ ImpSrc k src₀ im := by
  obtain ⟨fn, kinds, req⟩ := src
  obtain ⟨⟨b, hg, hb⟩, -⟩ := R
  simp only at hg
  subst hg
  refine ⟨⟨f, kinds, fun _ => True⟩, rfl, ⟨⟨hI.slot.byValue, fun i hi => hb.wordParam i
    (hI.slot.inSlots i hi), hb.wordRet hI.slot.wordRet⟩, ?_, ?_, ?_⟩⟩
  · -- the precondition: `f`'s safety gives `g`'s
    rintro oracle ws h w vs ⟨env, hd, hs⟩ hA
    exact hI.pre oracle ws h w vs ⟨env, hd, hb.safe _ _ _ hs⟩ hA
  · -- the outcome: `g`'s result is `f`'s
    intro oracle ws h w vs env hA hd hs hw
    obtain ⟨h1, h2, h3⟩ := hI.core oracle ws h w vs env hA hd (hb.safe _ _ _ hs) hw
    exact ⟨h1.trans (by rw [hb.denote]), fun hr => by
      have := h2 hr; rw [hb.denote] at this; exact this, h3⟩
  · -- the cost: `g`'s steps are within `f`'s
    intro oracle ws h w vs env hA hd hs
    exact Nat.le_trans (hI.cost oracle ws h w vs env hA hd (hb.safe _ _ _ hs)) (hb.steps _ _ _ hs)


/-- A parameter that a body keeps in a frame slot is one of its parameters. -/
theorem _root_.Millipede.Exp.wordParam_lt {ps : List Ty} {t : Ty} {body : Exp [] ps t} {j : Nat}
    (h : body.wordParam j = true) : j < ps.length := by
  -- past the parameters the type is `unit`, which is not a word
  apply Classical.byContradiction; intro hj
  simp [Exp.wordParam, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)] at h
  exact absurd h.1.2 (by decide)

/-- A body that keeps another's meaning under the x64 cost model (`Opt.BodyLe`) meets its laws. -/
theorem BodyLaws.of_le {ps : List Ty} {r : Ty} {b b' : Exp [] ps r}
    (h : Opt.BodyLe Millipede.X64.costModel b b') : BodyLaws b b' :=
  ⟨h.denote, h.safe, fun oracle env w _ => h.steps oracle .copy env w⟩

/-- The optimised table `T'` keeps the functions of the source table `T`: every name that both
define names in `T'` the source function with a body that keeps its meaning (`BodyLaws`). This is
proof-only evidence. -/
def _root_.Millipede.FnTable.KeepsBodies (T T' : FnTable) : Prop :=
  ∀ n f0 fe, T.get? n = some f0 → T'.get? n = some fe →
    ∃ b : Exp [] f0.params f0.ret, fe = ⟨f0.name, f0.params, f0.ret, b⟩ ∧ BodyLaws f0.body b

/-- Tables that keep bodies give the same relation between the definitions that `Mod.resultDef`
reads for a name that both tables define under its own name, or both only as a private copy. -/
theorem _root_.Millipede.FnTable.KeepsBodies.resultDef {T T' : FnTable} (hk : T.KeepsBodies T')
    {n : String} {f0 fe : FnDef} (hkey : (T.get? n).isSome = (T'.get? n).isSome)
    (h0 : Mod.resultDef T n = some f0) (he : Mod.resultDef T' n = some fe) :
    ∃ b : Exp [] f0.params f0.ret, fe = ⟨f0.name, f0.params, f0.ret, b⟩ ∧ BodyLaws f0.body b := by
  simp only [Mod.resultDef] at h0 he
  cases h1 : T.get? n <;> cases h2 : T'.get? n <;> simp [h1, h2] at h0 he hkey
  · exact hk _ _ _ h0 he
  · subst h0 he; exact hk _ _ _ h1 h2

/-- The Core passes that `compileModular` runs on a program `p` with the added functions `extras`
for x64 Linux keep the functions that `p` calls (`FnTable.KeepsBodies`), when `p` calls each added
function and each function it reaches with that function's body. An added function is the same
on both sides, and every other function that the optimised program calls is a call site whose
body keeps the meaning of the source function of its name (`Mod.optimized_coreDefs_siteLe`). -/
theorem optKeepsBodies (o : Compile.Options) {extras : FnTable} {p : Program}
    (hcoh : p.Coh (extras ++ Mod.coreDefs p)) :
    FnTable.KeepsBodies (extras ++ Mod.coreDefs p)
      (extras ++ Mod.coreDefs (Mod.optimized o x64Linux p (extras.map (·.name)))) := by
  intro n f0 fe h0 he
  simp only [FnTable.get?, List.find?_append] at h0 he
  cases hx : extras.find? (·.name == n) with
  | some g =>
    -- an added function is read on both sides
    simp only [hx, Option.some_or, Option.some.injEq] at h0 he
    subst h0 he
    exact ⟨_, rfl, (BodyRefines.refl _).toBodyLaws⟩
  | none =>
    -- another function is a call site of the optimised program, which refines the source table
    simp only [hx, Option.none_or] at h0 he
    have hn : fe.name = n := by simpa using List.find?_some he
    obtain ⟨b0, rfl, hb⟩ := Mod.optimized_coreDefs_siteLe o x64Linux (by decide) hcoh _ fe
      (List.mem_of_find?_eq_some he) f0
      (by rw [hn]; simp only [FnTable.get?, List.find?_append, hx, Option.none_or]; exact h0)
    exact ⟨fe.body, rfl, BodyLaws.of_le hb⟩

/-- A function `fe` of the optimised program refines the function `f0` of the source program of the
same name when the compile's check `Mod.checkExportStack` relates them (`Mod.StackRefines`) and both
tables define the name alike, given that `p` calls each added function and each function it reaches
with that function's body. The check gives the stack and the words, `optKeepsBodies` the body. -/
theorem refines_of_stackRefines (o : Compile.Options) {extras : FnTable} {p : Program}
    (hcoh : p.Coh (extras ++ Mod.coreDefs p)) {n : String} {f0 fe : FnDef}
    (h0 : Mod.resultDef (extras ++ Mod.coreDefs p) n = some f0)
    (he : Mod.resultDef (extras ++ Mod.coreDefs (Mod.optimized o x64Linux p (extras.map (·.name)))) n =
      some fe)
    (R : Mod.StackRefines x64Linux.frameModel f0 fe)
    (hkey : ((extras ++ Mod.coreDefs p).get? n).isSome =
      ((extras ++ Mod.coreDefs (Mod.optimized o x64Linux p (extras.map (·.name)))).get? n).isSome) :
    f0.Refines fe := by
  obtain ⟨b', rfl, L⟩ := (optKeepsBodies o hcoh).resultDef hkey h0 he
  exact ⟨⟨b', rfl, BodyRefines.mk L (fun i hi => R.wordParam i (Exp.wordParam_lt hi) hi) R.wordRet⟩,
    R.stack⟩

/-- An export's Core function refines the source definition of its name in the exporting module's
program. The link reads the import's function in the importer from this fact, so an export compiled
from an optimised function stands for the function that the importer was compiled against. -/
def ExportRefines.Statement : Prop :=
  ∀ (x : ExportSite) (k : Nat) (src : ExportSrc) (entry : RegAlloc.LocMap) (f : FnDef),
    x.Ok k src entry → Mod.resultDef (x.extras ++ Mod.coreDefs x.p) src.fn.name = some f →
    f.Refines src.fn

/-- `ExportRefines.Statement` holds. An added function is its own source definition, which refines
itself. A lowered function is related to its source definition by the compile's check
`Mod.checkExportStack` (`refines_of_stackRefines`). -/
theorem exportRefines : ExportRefines.Statement := by
  intro x k src entry f ok hf
  cases ok.source with
  | added hx =>
    rw [resultDef_append_of_get hx] at hf; cases hf; exact FnDef.Refines.refl _
  | lowered hn hg _ _ hcoh hstack _ =>
    -- the optimised table reads `src.fn` under its name
    have he : Mod.resultDef (x.extras ++ Mod.coreDefs
        (Mod.optimized x.o x64Linux x.p (x.extras.map (·.name)))) src.fn.name = some src.fn := by
      simp only [Mod.resultDef, FnTable.get?, List.find?_append] at hn hg ⊢
      rw [hn, Option.none_or, hg]; rfl
    obtain ⟨f0, fe, h0, he', R⟩ := Mod.checkExportStack_ok hstack _ (List.mem_singleton_self _)
    rw [hf] at h0; cases h0
    rw [he] at he'; cases he'
    exact refines_of_stackRefines x.o hcoh hf he R
      (Mod.checkExportStack_keys hstack _ (List.mem_singleton_self _))

/-- Every function that a successful `compileModular` for x64 Linux exports from one of its modules
has a source definition `f0` in program `p` and an optimised definition `fe` that refines it
(`FnDef.Refines`), when `p` calls each added function and each function it reaches with that
function's body. A module that imports the function was compiled against `f0`, so the export
stands for it. The stack and the word parameters and result come from the compile's check
(`Mod.compile_exportRefinesStack`), and the value, safety and steps from `optKeepsBodies`. -/
theorem compile_exportRefines {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {b : ByteArray}
    (h : compileModular o modOf top extras p x64Linux = .ok b)
    (hcoh : p.Coh (extras ++ Mod.coreDefs p)) :
    ∃ srcs, Mod.driverSplit o modOf top extras p x64Linux = .ok srcs ∧
      ∀ s ∈ srcs, ∀ f ∈ s.fns, ∃ f0 fe,
        Mod.resultDef (extras ++ Mod.coreDefs p) f.name = some f0 ∧
        Mod.resultDef (extras ++ Mod.coreDefs (Mod.optimized o x64Linux p (extras.map (·.name))))
          f.name = some fe ∧ f0.Refines fe := by
  obtain ⟨srcs, hd, hs⟩ := Mod.compile_exportRefinesStack h
  refine ⟨srcs, hd, fun s hs' f hf => ?_⟩
  -- the check gives the stack and words, the passes' laws the body
  obtain ⟨f0, fe, h0, he, R, hkey⟩ := hs s hs' f hf
  exact ⟨f0, fe, h0, he, refines_of_stackRefines o hcoh h0 he R hkey⟩

end Millipede.Comp.X64
