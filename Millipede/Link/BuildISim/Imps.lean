module

public import Millipede.Link.BuildISim.PassView
public import Millipede.Link.SrcPre
public import Millipede.Link.ModuleOf
public import Millipede.Link.BuildISim.PassOpen

@[expose] public section

/-!
# The imports of a module's view before allocation

Register allocation moves the argument words of each call of an import to the locations of the
callee's entry map, so an import of the allocated view reads its words where that map puts them.
When an import reads its words only there (`Imp.ReadsAt`), the same import seen before allocation
reads the words of its call placed by the map and is lent the ranges they give (`Imp.before`), and
allocation moves the arguments from it to the allocated import (`Alloc.ImpMoved`). This gives the imports of a module's view before
the passes from the module's own imports. An export that the link gives a module for an import
reads its words only there, because it reads only words its signature marks live at entry and
the compile checks that each such location is one of the entry map's (`Mod.entryMapped`).

Theorem map:
- `movedArgs_agree`: the words placed by an entry map agree with every list that the map relates to
  the call's words.
- `Imp.before_moved`: an import that reads only at its entry map's locations is moved from
  `Imp.before`, by `movedArgs_agree` and the fields of `Imp.ReadsAt`.
- `argWords_congr`, `ImpShape.readsAt` and `impsReadSig_of`: an export that can stand for an
  import reads its words only at the import signature's entry-map locations (`ImpShape.reads`,
  `ImpShape.liveMapped`) and returns the signature's count of words under its precondition.
- `impsBefore_moved`: the imports `impsBefore` are moved to the imports, function by function.
- `Part.impsBefore_moved`: the same for a compiled module's view before the passes, whose import
  entry maps and return counts are those of the imports' signatures.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Mod

open Classical in
/-- The argument words of a call before allocation placed as the entry map `E` moves them: some
list that agrees with `vs` under `E` when one exists, and `vs` itself otherwise. This is data,
chosen classically, which only proofs read. -/
noncomputable def movedArgs (E : RegAlloc.LocMap) (vs : List UInt64) : List UInt64 :=
  if hex : ∃ vs', RegAlloc.Agree E (Frame.ofList vs) (Frame.ofList vs') then Classical.choose hex
  else vs

/-- The words that the entry map `E` places hold, at the map's locations, the words of every list
that `E` relates to the call's words `vs`. -/
theorem movedArgs_agree {E : RegAlloc.LocMap} {vs vs' : List UInt64}
    (h : RegAlloc.Agree E (Frame.ofList vs) (Frame.ofList vs')) : LocsAgree E (movedArgs E vs) vs' := by
  have hex : ∃ vs', RegAlloc.Agree E (Frame.ofList vs) (Frame.ofList vs') := ⟨vs', h⟩
  intro p hp
  have hc := Classical.choose_spec hex p hp
  simp only [movedArgs, hex, ↓reduceDIte]
  rw [hc, h p hp]

/-- The import `im` of the allocated program seen before allocation: it runs `im` on the call's
words placed by the entry map `E`, and is lent the ranges that `im` is lent on those words. This is data, which only proofs read. -/
noncomputable def Imp.before (E : RegAlloc.LocMap) (im : Imp) : Imp where
  mean oracle vs h w := im.mean oracle (movedArgs E vs) h w
  cost oracle vs h w := im.cost oracle (movedArgs E vs) h w
  stack := im.stack
  pre oracle vs h w := im.pre oracle (movedArgs E vs) h w
  data vs := im.data (movedArgs E vs)
  shared vs := im.shared (movedArgs E vs)

/-- An import that reads its words only at the locations of its entry map `E` and returns `n`
words is the allocation's move of the import `Imp.before E` it makes. -/
theorem Imp.before_moved {E : RegAlloc.LocMap} {n : Nat} {im : Imp} (hr : im.ReadsAt E n) :
    Alloc.ImpMoved E n (im.before E) im := by
  intro oracle vs vs' h w hA
  have hl := movedArgs_agree hA
  exact ⟨(hr.mean _ _ _ _ _ hl).symm, (hr.cost _ _ _ _ _ hl).symm, hr.pre _ _ _ _ _ hl,
    fun hw hp => hr.rets _ _ _ _ hw hp, (hr.lends _ _ hl).1.symm, (hr.lends _ _ hl).2.symm⟩

/-- The imports before allocation of the imports `I` of an allocation with entry maps `maps`. This
is data, which only proofs read. -/
noncomputable def impsBefore (maps : Array (Array RegAlloc.LocMap)) (I : List Imp) : List Imp :=
  I.mapIdx fun g im => im.before (RegAlloc.mapOf maps g 0)

/-- Allocation with entry maps `maps` moves the arguments of the imports `impsBefore maps I` to give
the imports `I`, when each of them reads its words only at its entry map's locations and returns as
many words as program `P` says. -/
theorem impsBefore_moved {P : Lin.Prog} {maps : Array (Array RegAlloc.LocMap)} {I : List Imp}
    (hr : ∀ (g : Nat) (im : Imp), I[g]? = some im → im.ReadsAt (RegAlloc.mapOf maps g 0) (RegAlloc.retLen P g)) :
    Alloc.ImpsMoved P maps (impsBefore maps I) I where
  none g h := by simpa [Imp.ofList, impsBefore] using h
  some g im h := by
    simp only [Imp.ofList, impsBefore, List.getElem?_mapIdx] at h
    cases hI : I[g]? with
    | none => simp [hI] at h
    | some im' =>
      simp only [hI, Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨im', hI, Imp.before_moved (hr g im' hI)⟩

/-- The contract's argument words of a call of signature `sg` are the same for two lists of Lin
words that agree at the locations of an entry map `E` holding every location the signature reads. -/
theorem argWords_congr {k : Nat} {sg : Sig} {E : RegAlloc.LocMap} {vs vs' : List UInt64}
    (hE : ∀ j, j < sg.args → sg.reads j = true → ∃ p ∈ E, p.2 = k + Compile.x64Args.getD j 0)
    (h : LocsAgree E vs vs') : argWords k sg vs = argWords k sg vs' := by
  apply List.ext_getElem (by simp [argWords_length])
  intro j h1 h2
  rw [argWords_getElem, argWords_getElem]
  split
  · rename_i hr
    obtain ⟨p, hp, hpx⟩ := hE j (by simpa [argWords_length] using h1) hr
    have hq := h p hp
    rw [hpx] at hq
    simpa [Frame.ofList] using hq
  · rfl

/-- An export that can stand for import `g` of a compiled module reads its argument words only at the
locations of the import signature's entry map and returns the signature's count of words. It reads
only the words its signature marks, which lie in the signature's live set (`ImpShape.reads`), whose
locations are those of the entry map (`ImpShape.liveMapped`); its count of returned words is the
signature's (`ImpShape.retsLen`). -/
theorem ImpShape.readsAt {k c : Nat} {out : Mod.Out} {g : Nat} {e : Export} {sg : Mod.Sig}
    (hs : ImpShape k c out g e) (hsg : out.imports[g]? = some sg) :
    (e.imp k).ReadsAt sg.entry sg.rets := by
  have hE : ∀ j, j < e.sig.args → e.sig.reads j = true →
      ∃ p ∈ sg.entry, p.2 = k + Compile.x64Args.getD j 0 :=
    fun j hj hr => hs.liveMapped sg hsg _ (hs.reads sg hsg j hj hr)
  refine ⟨fun oracle vs vs' h w hA => ?_, fun oracle vs vs' h w hA => ?_,
    fun oracle vs vs' h w hA hp => ?_, fun oracle vs h w hw hp _ => ?_,
    fun vs vs' hA => by simp only [Export.imp, argWords_congr hE hA, and_self]⟩
  · simp only [Export.imp, argWords_congr hE hA]
  · simp only [Export.imp, argWords_congr hE hA]
  · simpa only [Export.imp, argWords_congr hE hA] using hp
  · obtain ⟨sg', hsg', -, hr⟩ := hs.sig
    rw [hsg] at hsg'; cases hsg'
    rw [← hr]
    exact hs.retsLen _ _ _ _ (argWords_length ..) hw hp

/-- Exports that can stand for the imports of a compiled module read their argument words where the
imports' signatures' entry maps put them, as imports of the module's open semantics. -/
theorem impsReadSig_of {k c : Nat} {out : Mod.Out} {imps : List Export}
    (hshape : ∀ g e, imps[g]? = some e → ImpShape k c out g e) :
    ImpsReadSig out.imports (imps.map (Export.imp k)) := by
  intro g im sg him hsg
  simp only [List.getElem?_map, Option.map_eq_some_iff] at him
  obtain ⟨e, he, rfl⟩ := him
  exact (hshape g e he).readsAt hsg

/-- In a compiled module's view before the passes, allocation moves the arguments of the imports
`impsBefore` to give the module's imports `I`, when each import reads its words where its
signature's entry map puts them. The allocation's entry map of an import is its signature's, and
the import's stub returns the signature's count of words. -/
theorem Part.impsBefore_moved {P : Part} (run : ModRun (x64Tgt P.o) P.o P.s P.out P.passes) {I : List Imp}
    (hlen : I.length = P.base) (hr : ImpsReadSig P.out.imports I) :
    Alloc.ImpsMoved P.viewPre P.passes.maps (impsBefore P.passes.maps I) I := by
  refine X64.impsBefore_moved fun g im hg => ?_
  have hlt : g < P.base := hlen ▸ (List.getElem?_eq_some_iff.1 hg).1
  obtain ⟨sg, hsg⟩ : ∃ sg, P.out.imports[g]? = some sg := ⟨_, List.getElem?_eq_getElem hlt⟩
  -- the allocation's entry map of an import is its signature's
  have hmap : RegAlloc.mapOf P.passes.maps g 0 = sg.entry := by
    obtain ⟨rs, hm, -⟩ := (Part.facts run).maps
    simp [hm, RegAlloc.mapOf, Mod.mapsOf, Array.getElem?_append, hlt]
    rw [List.getElem?_eq_getElem hlt] at hsg; cases hsg; rfl
  -- the import's stub returns the signature's count of words
  have hret : RegAlloc.retLen P.viewPre g = sg.rets := by
    rw [List.getElem?_eq_getElem hlt] at hsg; cases hsg
    simp [RegAlloc.retLen, Part.viewPre, Mod.view_get, hlt, Mod.stubAt, Mod.stubOf]
  rw [hmap, hret]
  exact hr g im sg hg hsg

end Millipede.Comp.X64
