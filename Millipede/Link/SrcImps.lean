module

public import Millipede.Link.SrcLock

@[expose] public section

/-!
# The imports of a module's view before allocation

Register allocation moves the argument words of each call of an import to the locations of the
callee's entry map, so an import of the allocated view reads its words where that map puts them.
When an import reads its words only there (`Imp.ReadsAt`), the same import seen before allocation
reads the words of its call placed by the map (`Imp.before`), and allocation moves the arguments
from it to the allocated import (`Alloc.ImpMoved`). This gives the imports of a module's view before
the passes from the module's own imports.

Theorem map:
- `movedArgs_agree`: the words placed by an entry map agree with every list that the map relates to
  the call's words.
- `Imp.before_moved`: an import that reads only at its entry map's locations is moved from
  `Imp.before`, by `movedArgs_agree` and the fields of `Imp.ReadsAt`.
- `impsBefore_moved`: the imports `impsBefore` are moved to the imports, function by function.
- `Part.impsBefore_moved`: the same for a compiled module's view before the passes, whose import
  entry maps and return counts are those of the imports' signatures.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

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
words placed by the entry map `E`. This is data, which only proofs read. -/
noncomputable def Imp.before (E : RegAlloc.LocMap) (im : Imp) : Imp where
  mean oracle D vs h w := im.mean oracle D (movedArgs E vs) h w
  cost oracle D vs h w := im.cost oracle D (movedArgs E vs) h w
  stack := im.stack
  pre oracle D vs h w := im.pre oracle D (movedArgs E vs) h w

/-- An import that reads its words only at the locations of its entry map `E` and returns `n`
words is the allocation's move of the import `Imp.before E` it makes. -/
theorem Imp.before_moved {E : RegAlloc.LocMap} {n : Nat} {im : Imp} (hr : im.ReadsAt E n) :
    Alloc.ImpMoved E n (im.before E) im := by
  intro oracle D vs vs' h w hA
  have hl := movedArgs_agree hA
  exact ⟨(hr.mean _ _ _ _ _ _ hl).symm, (hr.cost _ _ _ _ _ _ hl).symm, hr.pre _ _ _ _ _ _ hl,
    hr.rets _ _ _ _ _⟩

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

/-- In a compiled module's view before the passes, allocation moves the arguments of the imports
`impsBefore` to give the module's imports `I`, when each import reads its words where its
signature's entry map puts them. The allocation's entry map of an import is its signature's, and
the import's stub returns the signature's count of words. -/
theorem Part.impsBefore_moved {P : Part} (hC : P.Compiled) (M : Nat) {I : List Imp}
    (hlen : I.length = P.base) (hr : ImpsReadSig P.out.imports I) :
    Alloc.ImpsMoved (P.viewPre M) P.passes.maps (impsBefore P.passes.maps I) I := by
  refine X64.impsBefore_moved fun g im hg => ?_
  have hlt : g < P.base := hlen ▸ (List.getElem?_eq_some_iff.1 hg).1
  obtain ⟨sg, hsg⟩ : ∃ sg, P.out.imports[g]? = some sg := ⟨_, List.getElem?_eq_getElem hlt⟩
  -- the allocation's entry map of an import is its signature's
  have hmap : RegAlloc.mapOf P.passes.maps g 0 = sg.entry := by
    obtain ⟨rs, hm, -⟩ := hC.facts.maps
    simp [hm, RegAlloc.mapOf, Mod.mapsOf, Array.getElem?_append, hlt]
    rw [List.getElem?_eq_getElem hlt] at hsg; cases hsg; rfl
  -- the import's stub returns the signature's count of words
  have hret : RegAlloc.retLen (P.viewPre M) g = sg.rets := by
    rw [List.getElem?_eq_getElem hlt] at hsg; cases hsg
    simp [RegAlloc.retLen, Part.viewPre, Mod.view_get, hlt, Mod.stubAt, Mod.stubOf]
  rw [hmap, hret]
  exact hr g im sg hg hsg

end Millipede.Comp.X64
