module

public import Millipede.Link.ModuleAbi

@[expose] public section

/-!
# The shape of each import in a link of compiled modules

A compiled module is compiled against signatures of the functions it imports, and the link gives
each import the contract that the exporting module's compile gives the function of that name.
When both modules were compiled under the same options and the linker found the import's
signature equal to the export's, that contract has every property of `ImpShape` that the proof of
the importing module reads. `Part.impShape_exp` proves this for one export, and
`modulesOf_shapes` for every import of every module that `modulesOf` builds from compiled
modules in link order.

Each property but one comes from what the exporter's compile ran and checked. The remaining one
says that the export's meaning reads only the bytes it owns, which holds of compiled code because
the open Lin call accesses memory only within its data region and each import it calls reads only
its own memory need inside that region. It is stated as the open `ExportOnOwned.Statement`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- What the link theorems read of a compiled module beyond its compile (proof-only evidence).
The compile ran under the standard convention, and its selection gave `P.sel`. Every location live
at an export's entry is the pinned location of one of its argument words, and it holds the base
slot exactly when it is the location of the last word. Each export has between one and six
argument words, and the module's code passes its imports region bases as `PassesBaseM` states. -/
structure Part.Compiled (P : Part) : Prop where
  abi : P.o.abi = true
  run : ModRun (x64Tgt P.o) P.o P.s P.out P.ps
  sel : P.Selected
  live : ∀ j x, x ∈ RegAlloc.liveAt P.ps.lv (P.base + j) 0 →
    ∃ i, i < P.ar j ∧ x = P.k + Compile.x64Args.getD i 0
  baseAt : ∀ j x, x ∈ RegAlloc.liveAt P.ps.lv (P.base + j) 0 →
    ((Flat.BP, x) ∈ RegAlloc.mapOf P.ps.maps (P.base + j) 0 ↔
      x = P.k + Compile.x64Args.getD (P.ar j - 1) 0)
  ar : ∀ j fn, P.ps.p[j]? = some fn → P.exported j fn = true → 0 < P.ar j ∧ P.ar j ≤ 6
  passes : P.PassesBaseM

/-- The meaning of each export of a compiled module leaves the bytes it does not own as they
were: the answer keeps every byte outside the export's memory need from the region base, and so
does the meaning of an entry without an answer. -/
theorem Part.exp_keeps (P : Part) (imps : List Export) (j : Nat) (fn : Lin.Fn) :
    (P.exp imps j fn).Keeps := by
  intro ω b vs h w y hy
  have hy' : ¬ (y - b).toNat < P.memAt j := fun hlt => hy (Or.inl hlt)
  simp only [Part.exp, Answers.mean, answerOf]
  split
  · rename_i hx
    obtain ⟨f, o', -, -, ho⟩ := Classical.choose_spec hx
    rw [ho]
    simp [Outcome.keep, hy']
  · rfl

/-- The frame of each own function of a compiled module fits x64's limit, which the selector
checked when it selected the function. -/
theorem Part.frame_lt {P : Part} (hs : P.Selected) {j : Nat} {fn : Lin.Fn}
    (hj : P.ps.p[j]? = some fn) : fn.frame < 2 ^ 24 := by
  have hl : P.sel.length = P.ps.p.length := (length_mapM_ok hs).trans List.length_zipIdx
  obtain ⟨r, hr⟩ : ∃ r, P.sel[j]? = some r := ⟨_, List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 hj).1; omega)⟩
  obtain ⟨x, hx, hf⟩ := mapM_ok_get hs j r hr
  simp only [List.getElem?_zipIdx, hj, Option.map_some, Option.some.injEq] at hx
  subst hx
  unfold Sel.selFn at hf
  split at hf
  · rename_i hok
    exact ((Millipede.X64.fnOk_iff (mb := P.o.selX64) (lvo := some P.ps.lv) (pl := {}) (ms := "")
      (Ps := viewP P.out P.ps)).1 hok).1.1
  · cases hf

/-- The symbol of a compiled module's own function is the name of its exported signature. -/
theorem Part.name_eq {P : Part} {j : Nat} {sg : Mod.Sig}
    (hsg : P.out.exports[j]? = some sg) : P.name j = sg.name := by
  have hj := (List.getElem?_eq_some_iff.1 hsg).1
  show fwdName _ _ _ (Sel.fnSym (P.out.imports.length + j)) = _
  rw [fwdName_fnSym (by simp; omega), List.getElem_toArray,
    List.getElem_append_right (by simp), List.getElem_map]
  simp only [List.length_map, Nat.add_sub_cancel_left]
  rw [(List.getElem?_eq_some_iff.1 hsg).2]

/-- Each export of a compiled module can stand for an import of another module compiled under the
same options against the export's own signature, when the export's meaning reads only the bytes it
owns. The signature records the frame, returned words, entry map, live set, memory need and
potential that the exporter's compile computed, and the export's contract takes its stack, words
read and region base from the same computation. -/
theorem Part.impShape_exp {P : Part} (C : P.Compiled) {imps : List Export} (hI : imps.length = P.base)
    {j : Nat} {fn : Lin.Fn} (hj : P.ps.p[j]? = some fn) (hex : P.exported j fn = true)
    (hon : (P.exp imps j fn).OnOwned) {out : Mod.Out} {g : Nat} {sg : Mod.Sig}
    (hg : out.imports[g]? = some sg) (hsg : P.out.exports[j]? = some sg) :
    ImpShape P.k (Compile.x64C P.o) out g (P.exp imps j fn) := by
  have M := C.run
  have hsg' := hsg
  rw [M.exports] at hsg'
  obtain ⟨-, -, fp, -, -, hp, -, hfr, hrets, hent, hlv⟩ := expsOf_get hsg'
  rw [hj] at hp; cases hp
  have hpot := expsOf_pot hsg'
  have hr2 : fn.ret.length ≤ 2 := by
    simp only [Part.exported, Bool.and_eq_true, decide_eq_true_eq] at hex; exact hex.1.1
  obtain ⟨h0, h6⟩ := C.ar j fn hj hex
  have hmem : P.memAt j = sg.memNeed := by simp [Part.memAt, hsg]
  have hsame : ∀ sg', out.imports[g]? = some sg' → sg' = sg := fun sg' h => by
    rw [hg] at h; cases h; rfl
  refine
    { sig := ⟨sg, hg, Part.name_eq hsg, hrets.symm⟩
      fits := ⟨h6, hr2⟩
      pos := h0
      base := rfl
      noData := fun _ => rfl
      low := fun b r hr => by
        simp only [Part.exp, Part.sig, List.mem_singleton] at hr
        subst hr; exact Nat.le_refl _
      onOwned := hon
      keeps := P.exp_keeps imps j fn
      memNeed := fun sg' h => by rw [hsame sg' h]; exact hmem
      baseAt := fun sg' h hr => by
        rw [hsame sg' h, hent]
        have hx : P.k + Compile.x64Args.getD (P.ar j - 1) 0 ∈ RegAlloc.liveAt P.ps.lv (P.base + j) 0 := by
          simpa [Part.exp, Part.sig] using hr
        exact (C.baseAt j _ hx).2 rfl
      reads := fun sg' h i _ hr => by
        rw [hsame sg' h, hlv]
        simpa [Part.exp, Part.sig] using hr
      stack := fun sg' h => by
        rw [hsame sg' h, hfr]
        have hst := (P.sig_stack hI hj).1
        simp only [Part.exp]
        rw [hst, Lin.fnNeed]
        exact Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      fit := fun sg' h => by
        rw [hsame sg' h, hfr, hrets]; exact ⟨Part.frame_lt C.sel hj, hr2⟩
      entryLive := fun sg' h x hx => by
        rw [hsame sg' h, hlv] at hx
        obtain ⟨-, -, -, -, -, hargs⟩ := M.emit_inv
        have hA := argsFn_of (by simpa [x64Tgt, C.abi] using hargs) hj
        simp only [argsFn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hA
        exact hA.1 x hx
      pot := fun sg' h v hv => by
        rw [hsame sg' h] at hv ⊢
        rw [hpot] at hv
        obtain ⟨v₀, -, rfl⟩ := Option.map_eq_some_iff.1 hv
        exact resFuel_le_sigPot _ v₀ }

/-- The meaning of each export of a compiled module reads only the bytes it owns and writes only
those, when its imports can stand for the module's signatures. The open Lin call of an export
accesses memory only within its data region, which is the export's memory need from the region
base; each import it calls reads and writes only its own memory need, which `PassesBaseM` places
inside that region; and two frames that agree on the argument words agree on every location live
at the export's entry, so the open call's outcome and clock depend on nothing else. -/
def ExportOnOwned.Statement : Prop :=
  ∀ (P : Part) (imps : List Export), P.Compiled → imps.length = P.base →
    (∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e) →
    ∀ j fn, P.ps.p[j]? = some fn → P.exported j fn = true → (P.exp imps j fn).OnOwned

/-! ## Every import of a link of compiled modules -/

/-- Any import signature and any export signature of the compiled modules `ps` that carry one name
are equal. The linker checks this of the modules it links, which export each name at most once. -/
def SigsAgree (ps : List Part) : Prop :=
  ∀ P ∈ ps, ∀ P' ∈ ps, ∀ sg ∈ P.out.imports, ∀ sg' ∈ P'.out.exports, sg'.name = sg.name → sg' = sg

/-- Export `e` is the export of an own function of a module among `all`, built with as many
imports as that module has, and its meaning reads only the bytes it owns (proof-only). -/
def ExpOf (all : List Part) (e : Export) : Prop :=
  ∃ P ∈ all, ∃ (imps : List Export) (j : Nat) (fn : Lin.Fn), P.ps.p[j]? = some fn ∧
    P.exported j fn = true ∧ imps.length = P.base ∧ e = P.exp imps j fn ∧ e.OnOwned

/-- An export of a module among `all` that carries the name of an import signature of a module
among `all` can stand for that import, when every module of `all` is compiled under options `o`
and their signatures agree. -/
theorem impShape_of_expOf {all : List Part} {o : Compile.Options} (C : ∀ P ∈ all, P.Compiled)
    (ho : ∀ P ∈ all, P.o = o) (hag : SigsAgree all) {P : Part} (hP : P ∈ all) {g : Nat}
    {sg : Mod.Sig} (hg : P.out.imports[g]? = some sg) {e : Export} (he : ExpOf all e)
    (hn : e.name = sg.name) : ImpShape P.k (Compile.x64C P.o) P.out g e := by
  obtain ⟨P', hP', imps, j, fn, hj, hex, hI, rfl, hon⟩ := he
  have M := (C P' hP').run
  have hlen : P'.out.exports.length = P'.ps.p.length := by
    have L := (PassFacts.of M.passes).lengths
    rw [M.exports]
    simp only [expsOf, List.length_map, List.length_zipIdx, List.length_zip]
    omega
  obtain ⟨sg', hsg'⟩ : ∃ sg', P'.out.exports[j]? = some sg' :=
    ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hj).1; omega)⟩
  have heq : sg' = sg := hag P hP P' hP' sg (List.mem_of_getElem? hg) sg' (List.mem_of_getElem? hsg')
    (by rw [← Part.name_eq hsg']; exact hn)
  subst heq
  have h := Part.impShape_exp (C P' hP') hI hj hex hon hg hsg'
  show ImpShape (Compile.x64K P.o) (Compile.x64C P.o) P.out g _
  rw [ho P hP, ← ho P' hP']
  exact h

/-- Every module that `modulesOf` builds from compiled modules has, for each of its imports, a
contract that can stand for the signature its compile read, when the modules are compiled under
one set of options, their imports resolve, their signatures agree as the linker checks, and every
contract among the initial `avail` is an export of one of them. Each module is the module of one
of the compiled modules with as many imports as that compile read. -/
theorem modulesOf_shapes {all : List Part} {o : Compile.Options} (C : ∀ P ∈ all, P.Compiled)
    (ho : ∀ P ∈ all, P.o = o) (hag : SigsAgree all) (hon : ExportOnOwned.Statement) :
    ∀ (avail : List Export) (ps : List Part), (∀ P ∈ ps, P ∈ all) → (∀ e ∈ avail, ExpOf all e) →
      Resolves avail ps →
      ∀ M ∈ modulesOf avail ps, ∃ P ∈ ps, M = moduleOf P M.imps ∧ M.imps.length = P.base ∧
        ∀ g e, M.imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e
  | _, [], _, _, _ => by simp [modulesOf]
  | avail, P :: ps, hsub, hav, ⟨hi, hr⟩ => by
    have hP := hsub P List.mem_cons_self
    have hshape : ∀ g e, (P.out.imports.map (resolve avail))[g]? = some e →
        ImpShape P.k (Compile.x64C P.o) P.out g e := by
      intro g e he
      simp only [List.getElem?_map, Option.map_eq_some_iff] at he
      obtain ⟨sg, hsg, rfl⟩ := he
      obtain ⟨hmem, hn⟩ := resolve_mem (hi sg (List.mem_of_getElem? hsg))
      exact impShape_of_expOf C ho hag hP hsg (hav _ hmem) hn
    have hlen : (P.out.imports.map (resolve avail)).length = P.base := by simp
    intro M hM
    simp only [modulesOf, List.mem_cons] at hM
    rcases hM with rfl | hM
    · exact ⟨P, List.mem_cons_self, rfl, hlen, hshape⟩
    · refine (modulesOf_shapes C ho hag hon _ ps (fun Q hQ => hsub Q (List.mem_cons_of_mem _ hQ))
        (fun e he => ?_) hr M hM).imp fun Q ⟨hQ, h⟩ => ⟨List.mem_cons_of_mem _ hQ, h⟩
      rcases List.mem_append.1 he with he | he
      · exact hav e he
      · simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter] at he
        obtain ⟨⟨fn, j⟩, ⟨hx, hex⟩, rfl⟩ := he
        have hj : P.ps.p[j]? = some fn := by simpa using List.mem_zipIdx_iff_getElem?.1 hx
        exact ⟨P, hP, _, j, fn, hj, hex, hlen, rfl,
          hon P _ (C P hP) hlen hshape j fn hj hex⟩

end Millipede.Comp.X64
