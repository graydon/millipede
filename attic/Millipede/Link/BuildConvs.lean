module

public import Millipede.Link.Headline
public import Millipede.Link.SrcConvHook

@[expose] public section

/-!
# Contracts of the conventions that a module compiled alone records

`Mod.build` records for each export the convention its code follows (`RefDef.conv`, `FnDef.conv`):
a slice parameter is the address of its first cell, and the word of the length parameter that
follows it counts the cells it lends; an owned parameter that the function keeps in no frame slot
is the address of a copy that the caller makes; and a result without a word form comes back through
the result pointer. Two open statements say that the code meets these conventions.
`BuildConvs.Statement` is the export side: every export of a built module meets the contract of
an `ExportConv` with the recorded kinds and result way. `importConvHook.Statement` is the import
side: the hook of such an import answers at every call site, also one that passes a slice parameter
a view of some of its cells, which `importRefHook` proves only for call sites with whole views and
parameter kinds without slices or copies. Both need the source-level denotation of a slice
parameter (`ParamDenotes` in Millipede/Link/SrcPre.lean) to read the slice's length from the
following parameter's word.
-/

namespace Millipede

open Comp.X64 Flat

/-- Every export of a module that `Mod.build` compiled, in every link where the module's imports
meet the contracts of its interface definitions, has an export in the module's meaning whose
contract is that of a convention with the kinds and the result way its signature records. -/
def BuildConvs.Statement : Prop :=
  ∀ (o : Compile.Options) (m : ModSrc) (sigs : String → Option Mod.Sig) (out : Mod.Out),
    Mod.build o m sigs = .ok out →
    ∃ P : Part, P.out = out ∧ P.Compiled ∧
      ∀ imps : List Export, ImportsMeet P.k m imps →
        ∀ sg ∈ out.exports, ∃ e ∈ (moduleOf P imps).exps, e.name = sg.name ∧
          ∃ x : ExportConv, x.src.kinds = sg.kinds ∧ x.way = sg.ret ∧ ImpSrcC P.k x (e.imp P.k)

/-- The hook of an import that meets the contract of a reference function under the convention its
signature records (`RModes.convKinds`), whose declared result comes back in one or two words,
answers for the function's body at every call site with arguments of the signature's modes
(`RefHookSoundAt`), also one that passes a slice parameter a view of some of its cells. -/
def importConvHook.Statement : Prop :=
  ∀ (k : Nat) (src : ExportSrc) {ps os : List Ty} {r : Ty} (name : String)
    (body : Exp [] ps (.pair r (.tup os))) (hfn : src.fn = ⟨name, ps, .pair r (.tup os), body⟩)
    (modes : RModes ps os) (im : Imp) (E : RegAlloc.LocMap) (n : Nat) (run : RunSetting),
    modes.convKinds body.wordParam 0 = src.kinds →
    ImpSrcC k (.ofRef src (show src.fn.ret = .pair r (.tup os) by rw [hfn]) .words) im → im.ReadsAt E n →
    (∀ p ∈ E, EntryPin k ps.length p) → ps.length ≤ 6 → Flat.refWordRet r = true →
    run.costModel = Millipede.X64.costModel →
    ∀ {varTypes : List Ty} (args : RArgs varTypes ps os), args.rmodes = modes →
      Flat.RefHookSoundAt run body args ((im.before E).hook run.oracle)

end Millipede
