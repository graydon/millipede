module


public import Millipede.Link.SrcImps
public import Millipede.Link.ExportCode

@[expose] public section

/-!
# Facts for the safety precondition's domain of an export

An export's domain `Part.Dom` asks that the open call of the export in the module's allocated view
answers from a frame holding its argument words in their argument registers. A C caller passes
one word per parameter, so the facts here count C's argument words of an export whose parameters
are words, and they name what an import is: the compiled export of an added function of the
driver, with the facts of its exporting module's own compile.

Theorem map:
- `paramWords_length_all`: a call passes one word for each parameter that is a word parameter.
- `cArgWords_length_ones` and `SafePre.cArgWords_length`: a slot-word export entered under
  `SafePre` has one C word per parameter, from `KindsFit.length_le`.
- `cArgWords_length_le`: C's argument words of the parameters are at most the parameters' words.
- `ExportSite.Ok` states the facts of an exporting module's own compile, and `ImpsFromSrc` states
  what an import is: a compiled export with the contract of the added function its signature
  names.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Mod

/-- A call passes one word for each parameter from the `j`th on when every one of them is a word
parameter. -/
theorem paramWords_length_all (wp : Nat → Bool) : ∀ (ps : List Ty) (j : Nat),
    (∀ i, i < ps.length → wp (j + i) = true) → (paramWords wp ps j).length = ps.length
  | [], _, _ => rfl
  | _ :: ts, j, h => by
    have ih := paramWords_length_all wp ts (j + 1) fun i hi => by
      have := h (i + 1) (by simp; omega); rwa [show j + (i + 1) = j + 1 + i by omega] at this
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero] at h0
    simp [paramWords, ih, h0]

/-- Parameters of one word each, given at least one word apiece, pass one C argument word apiece. -/
theorem cArgWords_length_ones : ∀ (ks : List ParamKind) (ws : List UInt64),
    (∀ k ∈ ks, k.words = 1) → ks.length ≤ ws.length → (cArgWords ks ws).length = ks.length
  | [], _, _, _ => rfl
  | k :: ks, ws, h1, hl => by
    have hk := h1 k (by simp)
    have := cArgWords_length_ones ks (ws.drop k.words) (fun k' hk' => h1 k' (by simp [hk'])) (by
      simp only [List.length_cons] at hl; simp only [List.length_drop]; omega)
    simp only [List.length_cons] at hl
    rw [hk] at this
    simp only [cArgWords, List.length_append, List.length_take, hk, this, List.length_cons]
    omega

/-- An export whose parameters are words kept in frame slots, entered under its safety
precondition, has one C argument word per parameter: the denoted arguments give at least one word
per parameter (`KindsFit.length_le`), and each parameter passes one of them. -/
theorem SafePre.cArgWords_length {src : ExportSrc} {oracle : Oracle}
    {ws : List UInt64} {h : Heap} {w : World} (pre : SafePre src oracle ws h w) (slots : src.SlotWords) :
    (cArgWords src.kinds ws).length = src.fn.params.length := by
  have hlen : src.kinds.length = src.fn.params.length := by rw [slots.byValue]; simp [wordKinds]
  have h1 : ∀ k ∈ src.kinds, k.words = 1 := by
    rw [slots.byValue]; intro k hk; simp [wordKinds] at hk; rw [← hk.2]; rfl
  obtain ⟨env, hd, -⟩ := pre.entry
  -- the kinds' words, one each, fit in the words the precondition reads
  have hfit := (ArgsDenote.kindsFit env _ _ hd).length_le
  have hsum : (src.kinds.map ParamKind.words).sum = src.kinds.length := by
    have hone : ∀ l : List ParamKind, (l.map fun _ => 1).sum = l.length := fun l => by
      induction l <;> simp_all; omega
    rw [List.map_congr_left h1, hone]
  rw [hsum, List.length_take] at hfit
  rw [cArgWords_length_ones _ _ h1 (by omega), hlen]

/-- C's argument words of parameters of kinds `ks` are at most as many as the parameters' words. -/
theorem cArgWords_length_le : ∀ (ks : List ParamKind) (ws : List UInt64),
    (cArgWords ks ws).length ≤ (ks.map ParamKind.words).sum
  | [], _ => by simp [cArgWords]
  | k :: ks, ws => by
    have := cArgWords_length_le ks (ws.drop k.words)
    simp only [cArgWords, List.length_append, List.length_take, List.map_cons, List.sum_cons]
    omega

/-- An export of a module compiled on its own (data): the driver's inputs `o`, `modOf`, `top`,
`extras` and source program `p`, the modules `parts` it splits `p` into, the module `part` among
them, and the number `j` and signature `sig` of the export. -/
structure ExportSite where
  /-- the compile options -/
  o : Compile.Options
  /-- the module of each function -/
  modOf : String → String
  /-- the entry function's name -/
  top : String
  /-- the added functions, which hold the export's Core function -/
  extras : FnTable
  /-- the source program the module is compiled from -/
  p : Program
  /-- the modules the driver splits `p` into -/
  parts : List Part
  /-- the module that holds the export -/
  part : Part
  /-- the export's number among the module's exports -/
  j : Nat
  /-- the signature the module records for the export -/
  sig : Mod.Sig

/-- Where the driver at `x` takes the function `f` that an export compiles from (proof-only
evidence). An added function is compiled as it is. Any other export is a function of the optimised
program, which the driver lowers, and it comes with the facts `ExportCode` of the driver's lowering
and the facts that relate it to its source definition: the program calls each function with that
function's body, the compile's check `Mod.checkExportStack` accepts the export, and the export's
block holds the block of its source definition, by value and by reference, which an importer
compiled against that definition sets up for each call. `ExportLowered.Statement` says that the
driver's lowering gives the facts `ExportCode`. -/
inductive ExportFn (x : ExportSite) (f : FnDef) : Prop
  /-- `f` is an added function of the driver -/
  | added (get : x.extras.get? f.name = some f)
  /-- `f` is the optimised program's function of its name, which no added function has -/
  | lowered (none : x.extras.get? f.name = none)
      (get : (Mod.coreDefs (Mod.optimized x.o x64Linux x.p (x.extras.map (·.name)))).get? f.name = some f)
      (code : ExportCode x.o x.modOf x.top x.extras x.p f)
      (refs : ∀ n ∈ f.body.refCallees x.extras, ∃ g ∈ x.extras, n ∈ g.body.refCallees x.extras)
      (coh : x.p.Coh (x.extras ++ Mod.coreDefs x.p))
      (stack : Mod.checkExportStack x64Linux.frameModel (x.extras ++ Mod.coreDefs x.p)
        (x.extras ++ Mod.coreDefs (Mod.optimized x.o x64Linux x.p (x.extras.map (·.name)))) [f.name] = .ok ())
      (frame : ∀ f0, Mod.resultDef (x.extras ++ Mod.coreDefs x.p) f.name = some f0 → f0.BlockFits f)

/-- The export at `x` is the compiled export of the function `src.fn`,
in a module whose frames start at slot `k`, and its signature's entry map is `entry`. These are
the facts of the exporting module's own compile that an importer relies on. This is proof-only
evidence. -/
structure ExportSite.Ok (x : ExportSite) (k : Nat) (src : ExportSrc) (entry : RegAlloc.LocMap) :
    Prop where
  /-- the driver splits `x.p` into the modules `x.parts` -/
  split : Mod.driverSplit x.o x.modOf x.top x.extras x.p x64Linux = .ok (x.parts.map (·.s))
  /-- the module is one of them -/
  mem : x.part ∈ x.parts
  /-- the module's compile ran its passes and checks -/
  run : ModRun (x64Tgt x.part.o) x.part.o x.part.s x.part.out x.part.passes
  /-- its frames start at slot `k` -/
  slot : x.part.k = k
  /-- `src.fn` is an added function of the driver or a function it lowers -/
  source : ExportFn x src.fn
  /-- the added functions are coherent -/
  coh : x.extras.Coh
  /-- the module records `x.sig` for its `j`th export -/
  exp : x.part.out.exports[x.j]? = some x.sig
  /-- the export is named by `src.fn` -/
  name : x.sig.name = src.fn.name
  /-- the export's entry map is `entry` -/
  entry : x.sig.entry = entry

/-- Every name that the reference calls of the export's function call is called by reference in an
added function, so the driver's check keeps it from being an import of the module. -/
theorem ExportFn.refs {x : ExportSite} {f : FnDef} :
    ExportFn x f → ∀ n ∈ f.body.refCallees x.extras, ∃ g ∈ x.extras, n ∈ g.body.refCallees x.extras
  | .added hx => fun _ hn => ⟨f, List.mem_of_find?_eq_some hx, hn⟩
  | .lowered _ _ _ refs _ _ _ => refs

/-- A table whose functions `T₁` come first reads a function of `T₁` by its name through
`Mod.resultDef`. -/
theorem resultDef_append_of_get {T₁ T₂ : FnTable} {n : String} {f : FnDef} (h : T₁.get? n = some f) :
    Mod.resultDef (T₁ ++ T₂) n = some f := by
  simp only [Mod.resultDef, FnTable.get?, List.find?_append] at h ⊢
  rw [h]; rfl

/-- The block of the export's function holds the block of the source definition of its name. -/
theorem ExportFn.frame {x : ExportSite} {f : FnDef} :
    ExportFn x f → ∀ f0, Mod.resultDef (x.extras ++ Mod.coreDefs x.p) f.name = some f0 → f0.BlockFits f
  | .added hx => fun f0 h0 => by
    rw [resultDef_append_of_get hx] at h0; cases h0; exact FnDef.BlockFits.refl _
  | .lowered _ _ _ _ _ _ frame => frame

/-- Every import `g` of a module whose frames start at slot `k`, whose signature is `sigs[g]`, is
the compiled export of the added function of `extras` that the signature names. Its precondition
follows from that function's safety precondition and its outcome is one the function gives
(`ImpSrc`). This is proof-only evidence. -/
def ImpsFromSrc (k : Nat) (extras : FnTable) (sigs : List Mod.Sig) (I : List Imp) : Prop :=
  ∀ (g : Nat) (im : Imp) (sg : Mod.Sig), I[g]? = some im → sigs[g]? = some sg →
    ∃ src : ExportSrc, extras.get? sg.name = some src.fn ∧ ImpSrc k src im

end Millipede.Comp.X64
