module

public import Millipede.Link.IfaceImp

@[expose] public section

/-!
# The compiled part of a member meets its contracts wherever it is placed

A part that `Mod.buildPart` compiled calls each import at the signature it recorded for the
import's name, and machine imports that stand for the module's imports (`ImpsAt`) have the shapes
of those signatures, references included. Read at the position of each signature, that shape is the
one the part's export contracts are proved under, so a part without the entry function meets its
contracts wherever a link places it.

## Theorem map

- `ImpShapeI.toImpShape`: a machine import with the shape of the signature at position `g` can stand for
  import `g` (`ImpShape`).
- `ImpsAt.shapes`: each machine import of `ImpsAt` stands for the import at its position, from
  `ImpShapeI.toImpShape` and the names of `ImpsAt`.
- `PartBuilt.placed`: a built part without the entry function meets `ModulePlaced`, from
  `Part.modulePlaced` and `ImpsAt.shapes`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- A machine function with the shape of signature `sg` can stand for import `g` of a compiled
module whose `g`-th recorded signature is `sg`. -/
theorem ImpShapeI.toImpShape {k c : Nat} {sg : Mod.Sig} {e : Export} (S : ImpShapeI k c sg e) {out : Mod.Out}
    {g : Nat} (hsg : out.imports[g]? = some sg) : ImpShape k c out g e := by
  refine ⟨⟨sg, hsg, S.name, S.rets⟩, S.fits, S.onLent, S.preOnLent, S.keeps, S.retsLen, ?_, ?_, ?_,
    ?_, ?_, ?_, S.overLe, ?_⟩ <;> intro sg' h <;> rw [hsg] at h <;> cases h
  exact S.reads
  exact S.stack
  exact S.stackLe
  exact S.fit
  exact S.entryLive
  exact S.liveMapped
  exact S.pot

/-- Each machine import of `ImpsAt` can stand for the import of the compiled part at its position,
since it carries the name of the signature there and has the shape of every signature of its name. -/
theorem ImpsAt.shapes {m : ModSrcI} {P : Part} {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)}
    {imps : List Export} (hI : ImpsAt m P calleeSems imps) :
    ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e := by
  intro g e he
  have hlen : imps.length = P.out.imports.length := by simpa using congrArg List.length hI.names
  have hg : g < P.out.imports.length := hlen ▸ (List.getElem?_eq_some_iff.1 he).1
  have hsg := List.getElem?_eq_getElem hg
  have hn : P.out.imports[g].name = e.name := by
    simpa [he, hsg] using (congrArg (·[g]?) hI.names).symm
  exact (hI.shaped e (List.mem_of_getElem? he) _ (List.getElem_mem hg) hn).toImpShape hsg

/-- A part that a module's compile built, without the entry function, meets its contracts wherever
a link places it, with any machine imports that stand for the module's imports. -/
theorem PartBuilt.placed {o : Compile.Options} {m : ModSrcI} {sigs : String → Option Mod.Sig}
    {out : Mod.Out} {P : Part} (B : PartBuilt o m sigs out P)
    {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)} {imps : List Export}
    (hI : ImpsAt m P calleeSems imps) (ht : P.s.top = none) : ModulePlaced P imps :=
  Part.modulePlaced B.compiled ht (by simpa using congrArg List.length hI.names) hI.shapes

end Millipede.Comp.X64
