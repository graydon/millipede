module

public import Millipede.Link.BuildISim.Member
public import Millipede.Link.BuildISim.Hook

@[expose] public section

/-!
# The hooks of a member's imports

A member's open Flat run calls each import by signature, with the call's words from slot `FR` on
being C's argument words. The view before the passes runs import `g` as `Imp.before` of the
allocation's entry map, which moves the call's words to the locations that map names, while the
proofs of a call by signature (`ImpIface.sigHook`, `refSigHook`) speak of `Imp.bySig`, which reads
the same words from C's argument registers. An import's signature is the one its type gives, so
its entry map pins argument word `j` to argument register `j` (`x64Entry`), and both forms put the
same words at every location the import reads: their hooks are equal.

## Theorem map

- `argFrame_agree`: an entry map within `x64Entry` relates the call's words to `argFrame`.
- `Imp.before_hook_eq`: an import that reads only at such a map has equal hooks before and by
  signature, from `argFrame_agree`, `movedArgs_agree` and `Imp.ReadsAt`.
- `Part.impsPre_hook`: import `g` of `Part.impsPre` has the hook of `Imp.bySig` of the `g`-th
  machine import, from `Imp.before_hook_eq`, the allocation's entry maps of imports
  (`Part.facts`), the type-derived import signatures (`PartBuilt.sigs`) and `ImpShape.readsAt`.
- `Part.calleeImps_hook`: the headline. The hooks of `Part.calleeImps` at a callee named by import
  `i` are the hook of `Imp.bySig` of machine import `i`, the only machine import of that name,
  from `Part.impsPre_hook`, the order of the compile's imports and their distinct names.
-/

namespace Millipede.Comp.X64

open Millipede.Flat Millipede.Mod

/-- Each pair of the x64 entry map places argument word `j`, one of C's six argument words, in slot
`FR + j` at the location of argument register `j`. -/
theorem x64Entry_arg {k q : Nat} {p : Nat × Nat} (h : p ∈ x64Entry k q) :
    Flat.FR ≤ p.1 ∧ p.1 - Flat.FR < 6 ∧ p.2 = k + Compile.x64Args.getD (p.1 - Flat.FR) 0 := by
  obtain ⟨h1, -, h3⟩ := x64Entry_mem h
  refine ⟨h1, ?_, h3⟩
  simp only [x64Entry, Compile.abiPins, List.mem_map, List.mem_filter, List.mem_range] at h
  obtain ⟨⟨y, x⟩, ⟨⟨j, hj, he⟩, hc⟩, rfl⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have h6 : j < Compile.x64Args.length := by
    false_or_by_contra
    simp_all [List.getD_eq_getElem?_getD]
  simpa [Compile.x64Args] using h6

/-- An entry map whose pairs are among those of the x64 entry map relates the call's words `vs` to
the words `argFrame` places from slot `FR` on in C's argument registers. -/
theorem argFrame_agree {k q : Nat} {E : RegAlloc.LocMap} (hE : ∀ p ∈ E, p ∈ x64Entry k q)
    (vs : List UInt64) : RegAlloc.Agree E (Frame.ofList vs) (Frame.ofList (argFrame k (vs.drop Flat.FR))) := by
  intro p hp
  obtain ⟨h1, h6, h2⟩ := x64Entry_arg (hE p hp)
  have hinv : ∀ j, j < 6 → ([4, 5, 3, 0, 1, 2] : List Nat).getD (Compile.x64Args.getD j 0) 0 = j ∧
      Compile.x64Args.getD j 0 < 6 := by decide
  obtain ⟨hi, ha⟩ := hinv _ h6
  have hlt : k + Compile.x64Args.getD (p.1 - Flat.FR) 0 < k + 6 := by omega
  rw [h2]
  generalize Compile.x64Args.getD (p.1 - Flat.FR) 0 = a at hi hlt
  have hi' : ([4, 5, 3, 0, 1, 2] : List Nat)[a]?.getD 0 = p.1 - Flat.FR := by
    simpa [List.getD_eq_getElem?_getD] using hi
  simp only [Frame.ofList, argFrame, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hlt, Option.map_some, Option.getD_some, Nat.add_sub_cancel_left, hi',
    List.getElem?_drop]
  congr 2; omega

/-- An import that reads its words only at the locations of an entry map within the x64 entry map
has the same hook before allocation (`Imp.before`) as by signature (`Imp.bySig`): both put the
call's argument words at every location it reads. -/
theorem Imp.before_hook_eq {k q n : Nat} {E : RegAlloc.LocMap} {im : Imp} (hr : im.ReadsAt E n)
    (hE : ∀ p ∈ E, p ∈ x64Entry k q) (oracle : Oracle) :
    (im.before E).hook oracle = (im.bySig k).hook oracle := by
  have hl : ∀ vs, LocsAgree E (movedArgs E vs) (argFrame k (vs.drop Flat.FR)) :=
    fun vs => movedArgs_agree (argFrame_agree hE vs)
  simp only [Imp.hook, Imp.before, Imp.bySig, CallHook.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> funext vs h w
  · rw [hr.mean oracle _ _ h w (hl vs)]
  · exact hr.cost oracle _ _ h w (hl vs)
  · exact propext ⟨hr.pre oracle _ _ h w (hl vs), hr.pre oracle _ _ h w (fun p hp => (hl vs p hp).symm)⟩

/-- In a built part, import `g` of the view before the passes (`Part.impsPre`) has the hook of
the `g`-th machine import `e` called by signature. -/
theorem Part.impsPre_hook {o : Compile.Options} {m : ModSrcI} {out : Mod.Out} {P : Part}
    (B : PartBuilt o m out P) {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)}
    {imps : List Export} (hI : ImpsAt m P calleeSems imps) {g : Nat} {e : Export}
    (he : imps[g]? = some e) (oracle : Oracle) :
    ((P.impsPre imps)[g]?).map (Imp.hook oracle) = some (((e.imp P.k).bySig P.k).hook oracle) := by
  have hlen : imps.length = P.base := by simpa using congrArg List.length hI.names
  have hlt : g < P.base := hlen ▸ (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨sg, hsg⟩ : ∃ sg, P.out.imports[g]? = some sg := ⟨_, List.getElem?_eq_getElem hlt⟩
  -- the allocation's entry map of an import is its signature's, which its type gives
  have hmap : RegAlloc.mapOf P.passes.maps g 0 = sg.entry := by
    obtain ⟨rs, hm, -⟩ := (Part.facts B.compiled.run).maps
    simp [hm, RegAlloc.mapOf, Mod.mapsOf, Array.getElem?_append, hlt]
    rw [List.getElem?_eq_getElem hlt] at hsg; cases hsg; rfl
  have hsig := B.sigs sg (B.out ▸ List.mem_of_getElem? hsg)
  simp only [Tgt.importSigs, Option.map_eq_some_iff] at hsig
  obtain ⟨d, -, hd⟩ := hsig
  have hE : ∀ p ∈ sg.entry, p ∈ x64Entry P.k d.2.1.argWords := by
    have hk : P.k = Compile.x64K o := by simp [Part.k, B.opts]
    intro p hp; subst hd; rw [hk]; simpa [Tgt.sigOf, x64Tgt] using hp
  have hr : (e.imp P.k).ReadsAt sg.entry sg.rets := impsReadSig_of hI.shapes g _ sg (by simp [he]) hsg
  simp only [Part.impsPre, impsBefore, List.getElem?_mapIdx, List.getElem?_map, he, Option.map_some,
    hmap, Imp.before_hook_eq hr hE]

/-- Among a list of pairs whose first components have distinct names, the first pair whose first
component has the name of position `i` is the pair at `i`. -/
theorem find?_zip_name {α β : Type _} (name : α → String) :
    ∀ (as : List α) (bs : List β) (i : Nat) (a : α), (as.map name).Nodup → as[i]? = some a →
      i < bs.length → (as.zip bs).find? (fun x => name x.1 == name a) = (as.zip bs)[i]?
  | [], _, _, _, _, ha, _ => by simp at ha
  | _ :: _, [], _, _, _, _, hb => by simp at hb
  | x :: as, y :: bs, 0, a, _, ha, _ => by simp_all
  | x :: as, y :: bs, i + 1, a, hn, ha, hb => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    have hx : (name x == name a) = false := by
      simp only [beq_eq_false_iff_ne]
      exact fun h => hn.1 ⟨a, List.mem_of_getElem? (by simpa using ha), h.symm⟩
    simp only [List.zip_cons_cons, List.find?_cons, hx, List.getElem?_cons_succ]
    exact find?_zip_name name as bs i a hn.2 (by simpa using ha) (by simpa using hb)

/-- In a built part of module `m`, a callee named by import `i` of `m` is hooked, in the open Flat
run of the member's body (`Part.calleeImps`), by the machine import `e` at position `i` called by
signature (`Imp.bySig`), and `e` is the only machine import of that name. -/
theorem Part.calleeImps_hook {o : Compile.Options} {m : ModSrcI} {out : Mod.Out} {P : Part}
    (B : PartBuilt o m out P) {calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports)}
    {imps : List Export} (hI : ImpsAt m P calleeSems imps) {i : Nat} {x : IfaceConv}
    (hx : m.imports[i]? = some x) :
    ∃ e, imps[i]? = some e ∧ e.name = x.decl.name ∧ (∀ e' ∈ imps, e'.name = x.decl.name → e' = e) ∧
      ∀ (c : Flat.Callee) (oracle : Oracle), c.name = x.decl.name →
        Imp.hooks oracle (P.calleeImps m imps) c = some (((e.imp P.k).bySig P.k).hook oracle) := by
  -- the machine imports carry the module's import names, in order, and they are distinct
  obtain ⟨m', hm', hf⟩ := Mod.front_ok B.front
  obtain ⟨tab, F⟩ := Mod.frontOf_shape hf
  have hnames : imps.map (·.name) = m.imports.map (·.decl.name) := by
    rw [hI.names, B.compiled.run.names, F.imports]
    rcases hm' with rfl | rfl <;> rfl
  have hnd : (m.imports.map (·.decl.name)).Nodup := by
    have := F.nodup
    rcases hm' with rfl | rfl <;> exact (List.nodup_append.1 this).2.1
  have hlen : imps.length = m.imports.length := by simpa using congrArg List.length hnames
  have hi : i < imps.length := hlen ▸ (List.getElem?_eq_some_iff.1 hx).1
  obtain ⟨e, he⟩ : ∃ e, imps[i]? = some e := ⟨_, List.getElem?_eq_getElem hi⟩
  have hen : e.name = x.decl.name := by
    have := congrArg (·[i]?) hnames
    simpa [he, hx] using this
  refine ⟨e, he, hen, fun e' he' hn' => ?_, fun c oracle hc => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he'
    have hji : j = i := by
      rw [← hnames] at hnd
      have hP := List.pairwise_iff_getElem.1 hnd
      have heq : imps[j].name = imps[i].name := by
        rw [hn', ← hen]; simpa [List.getElem?_eq_getElem hi] using (congrArg (Option.map (·.name)) he).symm
      rcases Nat.lt_trichotomy j i with h | h | h
      · have := hP j i (by simpa using hj) (by simpa using hi) h
        rw [List.getElem_map, List.getElem_map] at this; exact absurd heq this
      · exact h
      · have := hP i j (by simpa using hi) (by simpa using hj) h
        rw [List.getElem_map, List.getElem_map] at this; exact absurd heq.symm this
    subst hji; simpa [List.getElem?_eq_getElem hj] using he
  · -- the callee's name finds position `i` among the import functions
    have hpre := Part.impsPre_hook B hI he oracle
    have hplen : (P.impsPre imps).length = imps.length := by simp [Part.impsPre, impsBefore]
    have hfn : m.importFns[i]? = some (importFn ⟨x.decl.name, x.decl.conv⟩ x.decl.fsig.params x.res) := by
      simp [ModSrcI.importFns, hx]
    have hfnd : (m.importFns.map (·.name)).Nodup := by
      simpa [ModSrcI.importFns, importFn, Function.comp_def] using hnd
    have hf := find?_zip_name (·.name) m.importFns (P.impsPre imps) i _ hfnd hfn (by omega)
    simp only [importFn] at hf
    simp only [Imp.hooks, Part.calleeImps, hc, hf] at hpre ⊢
    cases hp : (P.impsPre imps)[i]? with
    | none => simp [hp] at hpre
    | some im =>
      simp only [hp, Option.map_some, Option.some.injEq] at hpre
      simp [List.getElem?_zipWith, List.zip, hfn, hp, hpre]

end Millipede.Comp.X64
