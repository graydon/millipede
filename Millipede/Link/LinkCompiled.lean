module

public import Millipede.Link.LinkShape

@[expose] public section

/-!
# The link of separately compiled x64 modules

Modules compiled one at a time for x64 Linux, each against the signatures that the modules before
it export, are linked into an executable. `topImps_shape` gives each import of the module holding
the entry function a contract that can stand for its signature, from `impShape_of_expOf` and
`availOf_expOf`. `link_sound_entry` proves that the executable runs the program that the module
holding the entry function runs.

The link places each module as `Part.Placed` asks. Its own functions sit at distinct addresses
(`Part.ownDistinct`), and the own code of different modules lies in disjoint places
(`link_sites_sep`, from `Part.site_fn`). `link_quiet` goes along the link order with
`Part.exps_quiet` and gives each import whose symbol is defined a run outside its importer's code. `link_avail_holds` then gives every available contract from `Part.exps_hold`
along the link order (`link_holds`), from which `link_sound_entry` follows.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The contracts available after the compiled modules `ps`, in link order after the contracts
`avail`: those of `avail` and the exports
of each module of `ps`, as `modulesOf` builds them. -/
noncomputable def availOf : List Export → List Part → List Export
  | avail, [] => avail
  | avail, P :: ps => availOf (avail ++ (moduleOf P (P.out.imports.map (resolve avail))).exps) ps

/-- A module whose imports are among the contracts available after resolving compiled modules
comes after them in link order. -/
theorem ordered_append : ∀ (avail : List Export) (ps : List Part)
    (N : Module), Resolves avail ps →
    (∀ e ∈ N.imps, e ∈ availOf avail ps) → Ordered avail (modulesOf avail ps ++ [N])
  | avail, [], N, _, h => ⟨h, trivial⟩
  | avail, P :: ps, N, ⟨hi, hr⟩, h => by
    refine ⟨fun e he => ?_, ordered_append _ ps N hr h⟩
    simp only [moduleOf, List.mem_map] at he
    obtain ⟨sg, hsg, rfl⟩ := he
    exact (resolve_mem (hi sg hsg)).1

/-- Every contract available after compiled modules among `all` is an export of one of them, when
the contracts available before are, when the modules are compiled under one set of options, their
imports resolve and their signatures agree as the linker checks. -/
theorem availOf_expOf {all : List Part} {o : Compile.Options} (C : ∀ P ∈ all, P.Compiled)
    (ho : ∀ P ∈ all, P.o = o) (hag : SigsAgree all) :
    ∀ (avail : List Export) (ps : List Part), (∀ P ∈ ps, P ∈ all ∧ P.s.top = none) →
      (∀ e ∈ avail, ExpOf all e) →
      Resolves avail ps → ∀ e ∈ availOf avail ps, ExpOf all e
  | _, [], _, hav, _ => hav
  | avail, P :: ps, hsub, hav, ⟨hi, hr⟩ => by
    obtain ⟨hP, ht⟩ := hsub P List.mem_cons_self
    have hlen : (P.out.imports.map (resolve avail)).length = P.base := by simp
    have hshape : ∀ g e, (P.out.imports.map (resolve avail))[g]? = some e →
        ImpShape P.k (Compile.x64C P.o) P.out g e := by
      intro g e he
      simp only [List.getElem?_map, Option.map_eq_some_iff] at he
      obtain ⟨sg, hsg, rfl⟩ := he
      obtain ⟨hmem, hn⟩ := resolve_mem (hi sg (List.mem_of_getElem? hsg))
      exact impShape_of_expOf C ho hag hP hsg (hav _ hmem) hn
    refine availOf_expOf C ho hag _ ps (fun Q hQ => hsub Q (List.mem_cons_of_mem _ hQ))
      (fun e he => ?_) hr
    rcases List.mem_append.1 he with he | he
    · exact hav e he
    · simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter] at he
      obtain ⟨⟨fn, j⟩, ⟨hx, hex⟩, rfl⟩ := he
      have hj : P.passes.p[j]? = some fn := by simpa using List.mem_zipIdx_iff_getElem?.1 hx
      exact ⟨P, hP, _, j, fn, hj, hex, hlen, rfl, (C P hP).words ht j,
        Part.expsRead (C P hP) _ j fn ((C P hP).words ht j) hlen hshape hj hex, hshape⟩

/-- A quiet run that passes no state of `avoid` passes no state of a smaller predicate `avoid'`. -/
theorem QuietAt.mono {addr : UInt64} {Ctx : Memory → Prop}
    {avoid avoid' : MState Millipede.X64.Regs → Bool} {e : Export} (h : QuietAt addr Ctx avoid e)
    (hsub : ∀ t, avoid' t = true → avoid t = true) : QuietAt addr Ctx avoid' e := by
  obtain ⟨hs, hs0, hq⟩ := h
  refine ⟨hs, fun x hx => ?_, fun oracle args s hc hp hpre => ?_⟩
  · cases h' : avoid' x
    · rfl
    · exact absurd (hs0 x hx) (by simp [hsub _ h'])
  obtain ⟨n, s', c, hr, hb, hav⟩ := hq oracle args s hc hp hpre
  refine ⟨n, s', c, hr, hb, fun i t hi ht => ?_⟩
  cases h' : avoid' t.1
  · rfl
  · exact absurd (hav i t hi ht) (by simp [hsub _ h'])

/-- `QuietHolds` for `avoid` gives it for a smaller predicate `avoid'`. -/
theorem QuietHolds.mono {symTab : String → Option UInt64} {Ctx : Memory → Prop}
    {avoid avoid' : MState Millipede.X64.Regs → Bool} {e : Export}
    (h : QuietHolds symTab Ctx avoid e) (hsub : ∀ t, avoid' t = true → avoid t = true) :
    QuietHolds symTab Ctx avoid' e :=
  fun a ha => (h a ha).mono hsub

/-- The addresses in the code of an own function of compiled module `P`, placed at the symbols of
`symTab`. -/
noncomputable def Part.site (symTab : String → Option UInt64) (P : Part) (x : UInt64) : Bool :=
  Sel.ownSite (viewP P.out P.passes) P.selProg (P.symAt symTab) x

/-- The addresses in the code of an own function of a module of `ps`. -/
noncomputable def sitesOf (symTab : String → Option UInt64) (ps : List Part) (x : UInt64) : Bool :=
  ps.any fun P => P.site symTab x

/-- A function of positive size of a compiled module's selected program is its own function `j`,
because an import's stub has no code. -/
theorem Part.selProg_own (T : Part) {i : Nat} {f : Asm.Fn Millipede.X64.arch}
    (hf : T.selProg.funs[i]? = some f) (hs : 0 < Asm.seqSize Millipede.X64.arch f.code) :
    ∃ j r, i = T.base + j ∧ T.sel[j]? = some r ∧ f = r.1 := by
  rcases Nat.lt_or_ge i T.base with hi | hi
  · rw [Part.selProg, List.getElem?_append_left (by simpa using hi)] at hf
    simp only [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.some.injEq] at hf
    subst hf
    have hb : (T.stubFn i).blocks = [] := rfl
    simp [Asm.Fn.code, T.stubFn_entry, hb, Asm.seqSize] at hs
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [Part.selProg, List.getElem?_append_right (by simp)] at hf
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, List.getElem?_map,
      Option.map_eq_some_iff] at hf
    obtain ⟨r, hr, rfl⟩ := hf
    exact ⟨j, r, rfl, hr, rfl⟩

/-- The selected own function `j` of a compiled module appears in the module's code renamed to
`T.name j`, which is also the symbol that `Part.symAt` gives its selected name. -/
theorem Part.ren_mem {T : Part} (hs : T.Selected) {j : Nat} {r : SelFn} (hr : T.sel[j]? = some r) :
    renFn Millipede.X64.SI.ren (fwdOf T.s T.out) r.1 ∈ T.asm.funs ∧
      (renFn Millipede.X64.SI.ren (fwdOf T.s T.out) r.1).name = T.name j ∧
      ∀ symTab : String → Option UInt64, T.symAt symTab r.1.name = symTab (T.name j) := by
  refine ⟨?_, by simp [renFn, Part.name, Part.sel_name hs hr],
    fun _ => by simp [Part.symAt, Part.name, Part.sel_name hs hr]⟩
  simp only [Part.asm, renP, List.map_map, List.mem_map]
  exact ⟨r, List.mem_of_getElem? hr, rfl⟩

/-- A compiled module selects as many own functions as it exports. -/
theorem Part.sel_length {T : Part} (C : T.CompiledI) : T.sel.length = T.out.exports.length := by
  have L := (PassFacts.of C.run.passes).lengths
  have hsl : T.sel.length = T.passes.p.length := (length_mapM_ok C.sel).trans List.length_zipIdx
  rw [hsl, C.run.exports.choose_spec]
  simp only [expsOf, List.length_map, List.length_zipIdx, List.length_zip]
  omega

/-- The selected own function `j` of a compiled module has an export `j`. -/
theorem Part.export_of_sel {T : Part} (C : T.CompiledI) {j : Nat} {r : SelFn}
    (hr : T.sel[j]? = some r) : ∃ sg, T.out.exports[j]? = some sg :=
  ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hr).1; rw [← Part.sel_length C]; exact this)⟩

/-- The name of a selected own function of a compiled module is one of its exported names. -/
theorem Part.name_mem {T : Part} (C : T.CompiledI) {j : Nat} {r : SelFn} (hr : T.sel[j]? = some r) :
    T.name j ∈ T.out.exports.map (·.name) := by
  obtain ⟨sg, hsg⟩ := Part.export_of_sel C hr
  rw [Part.name_eq hsg]
  exact List.mem_map_of_mem (List.mem_of_getElem? hsg)

/-- An address in the code of an own function of compiled module `T` lies within the code of the
function `T.name j` of the module's code, at the address its symbol names. -/
theorem Part.site_fn {T : Part} (hs : T.Selected) {symTab : String → Option UInt64}
    {x : UInt64} (h : T.site symTab x = true) :
    ∃ j r, T.sel[j]? = some r ∧ ∃ a, symTab (T.name j) = some a ∧
      (x - a).toNat < Asm.seqSize Millipede.X64.arch
        (renFn Millipede.X64.SI.ren (fwdOf T.s T.out) r.1).code := by
  simp only [Part.site, Sel.ownSite, List.any_eq_true] at h
  obtain ⟨g, hg, hga⟩ := h
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (List.mem_of_mem_take hg)
  obtain ⟨a, ha, hlt⟩ : ∃ a, T.symAt symTab g.name = some a ∧
      (x - a).toNat < Asm.seqSize Millipede.X64.arch g.code := by
    cases h' : T.symAt symTab g.name <;> simp_all
  obtain ⟨j, r, -, hr, rfl⟩ := T.selProg_own hi (by omega)
  refine ⟨j, r, hr, a, by rw [← (Part.ren_mem hs hr).2.2 symTab]; exact ha, ?_⟩
  rw [Mod.x64_renFn_size]; exact hlt

/-- The own code of compiled modules linked in order lies in disjoint places: no address is in
the code of two of them. The own functions of the modules have distinct names, and the link places
functions with distinct names at disjoint ranges (`Asm.link_fn_disjoint`) that fit below `2^64`. -/
theorem link_sites_sep {A : Asm.Prog Millipede.X64.arch} {objs : List Obj} {cfg : Link.Config}
    {img : Image} (hA : Asm.ObjectsOf Millipede.X64.asm A objs) (hk : Link.link cfg objs = .ok img) :
    ∀ qs : List Part, (∀ P ∈ qs, P.CompiledI) →
      (∀ P ∈ qs, ∀ f ∈ P.asm.funs, ∀ a,
        Link.defAddr (Link.layout cfg objs) objs f.name = some a → f ∈ A.funs) →
      (qs.flatMap fun P => P.out.exports.map (·.name)).Nodup →
      qs.Pairwise fun P Q => ∀ x, P.site (Link.defAddr (Link.layout cfg objs) objs) x = true →
        Q.site (Link.defAddr (Link.layout cfg objs) objs) x = false
  | [], _, _, _ => List.Pairwise.nil
  | P :: qs, hs, hfuns, hnd => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    refine List.Pairwise.cons (fun Q hQ x hP => ?_)
      (link_sites_sep hA hk qs (fun Q hQ => hs Q (List.mem_cons_of_mem _ hQ))
        (fun Q hQ => hfuns Q (List.mem_cons_of_mem _ hQ)) hnd.2.1)
    cases hQt : Q.site _ x
    · rfl
    exfalso
    obtain ⟨j, r, hr, a, ha, hpa⟩ := Part.site_fn (hs P List.mem_cons_self).sel hP
    obtain ⟨j', r', hr', b, hb, hpb⟩ := Part.site_fn (hs Q (List.mem_cons_of_mem _ hQ)).sel hQt
    obtain ⟨hm, hn, -⟩ := Part.ren_mem (hs P List.mem_cons_self).sel hr
    obtain ⟨hm', hn', -⟩ := Part.ren_mem (hs Q (List.mem_cons_of_mem _ hQ)).sel hr'
    have hne : P.name j ≠ Q.name j' := fun he =>
      hnd.2.2 _ (Part.name_mem (hs P List.mem_cons_self) hr) _
        (List.mem_flatMap.2 ⟨Q, hQ, Part.name_mem (hs Q (List.mem_cons_of_mem _ hQ)) hr'⟩) he
    have hf := hfuns P List.mem_cons_self _ hm a (by rw [hn]; exact ha)
    have hg := hfuns Q (List.mem_cons_of_mem _ hQ) _ hm' b (by rw [hn']; exact hb)
    have hd := Asm.link_fn_disjoint Millipede.X64.asmLaws hA hk hf hg (by rw [hn, hn']; exact hne)
      (by rw [hn]; exact ha) (by rw [hn']; exact hb)
    have h1 := Asm.link_fn_fits Millipede.X64.asmLaws hA hk hf (by rw [hn]; exact ha)
    have h2 := Asm.link_fn_fits Millipede.X64.asmLaws hA hk hg (by rw [hn']; exact hb)
    rw [UInt64.toNat_sub] at hpa hpb
    have := x.toNat_lt
    have := a.toNat_lt
    have := b.toNat_lt
    omega

/-- A compiled module without the entry function meets the contract with its open Lin meanings
under every choice of imports that stand for its signatures (`Part.abiFor_of`). -/
theorem Part.abi {P : Part} (C : P.Compiled) (ht : P.s.top = none) : P.Abi :=
  fun _ hI hshape => Part.abiFor_of C.run C.sel ht C.cg C.live hI hshape

/-- The imports that compiled module `P` resolves among the contracts `avail` stand for its
signatures, when every contract of `avail` is an export of a module among `all` and each signature
of `P` names one of them. -/
theorem resolve_shapes {all : List Part} {o : Compile.Options} (C : ∀ P ∈ all, P.Compiled)
    (ho : ∀ P ∈ all, P.o = o) (hag : SigsAgree all) {P : Part} (hP : P ∈ all)
    {avail : List Export} (hav : ∀ e ∈ avail, ExpOf all e)
    (hi : ∀ sg ∈ P.out.imports, ∃ e ∈ avail, e.name = sg.name) :
    ∀ g e, (P.out.imports.map (resolve avail))[g]? = some e →
      ImpShape P.k (Compile.x64C P.o) P.out g e := by
  intro g e he
  simp only [List.getElem?_map, Option.map_eq_some_iff] at he
  obtain ⟨sg, hsg, rfl⟩ := he
  obtain ⟨hmem, hn⟩ := resolve_mem (hi sg (List.mem_of_getElem? hsg))
  exact impShape_of_expOf C ho hag hP hsg (hav _ hmem) hn

/-- In a link of compiled modules `ps` in link order followed by the modules `later`, whose own
code lies in disjoint places and each of whose own functions sit at distinct addresses, every
import of a module of `ps` whose symbol is defined meets its contract with a run that executes none
of that module's code, when the contracts `avail` available before them do so for the code of all
of these modules, and every contract available after them runs outside the code of `later`. The
proof goes along the link order. At module `P` the contracts available run
outside the code of `P` and every module after it, and `Part.exps_quiet` then gives `P`'s exports
runs outside the code of the modules after `P`, because `P`'s own code lies outside theirs. -/
theorem link_quiet {all : List Part} {o : Compile.Options}
    (C : ∀ P ∈ all, P.Compiled) (ho : ∀ P ∈ all, P.o = o)
    (hag : SigsAgree all) {symTab : String → Option UInt64} {Ctx : Memory → Prop}
    (hst : Stable Ctx) (hre : Restricts Ctx) (later : List Part) :
    ∀ (avail : List Export) (ps : List Part), (∀ P ∈ ps, P ∈ all ∧ P.s.top = none) →
      (∀ m, Ctx m → ∀ P ∈ ps, P.asm.Loaded symTab m ∧ m.WxorX) →
      (∀ P ∈ ps, Sel.OwnDistinct (viewP P.out P.passes) P.selProg (P.symAt symTab)) →
      (ps ++ later).Pairwise (fun P Q => ∀ x, P.site symTab x = true → Q.site symTab x = false) →
      (∀ e ∈ avail, ExpOf all e) → Resolves avail ps →
      (∀ e ∈ avail, QuietHolds symTab Ctx (fun t => sitesOf symTab (ps ++ later) t.regs.rip) e) →
      (∀ N ∈ modulesOf avail ps, ∃ P ∈ ps, N = moduleOf P N.imps ∧ N.imps.length = P.base ∧
        (∀ g e, N.imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e) ∧
        ∀ e ∈ N.imps, QuietHolds symTab Ctx (fun t => P.site symTab t.regs.rip) e) ∧
      ∀ e ∈ availOf avail ps, QuietHolds symTab Ctx (fun t => sitesOf symTab later t.regs.rip) e
  | _, [], _, _, _, _, _, _, hqa => ⟨by simp [modulesOf], by simpa [availOf] using hqa⟩
  | avail, P :: ps, hsub, hl, hdist, hsep, hav, ⟨hi, hr⟩, hqa => by
    obtain ⟨hP, ht⟩ := hsub P List.mem_cons_self
    have hsep' := List.pairwise_cons.1 hsep
    -- `P`'s code lies outside that of every later module
    have hout : ∀ x, P.site symTab x = true → sitesOf symTab (ps ++ later) x = false := by
      intro x h
      simp only [sitesOf, List.any_eq_false]
      intro Q hQ hQx
      simp [hsep'.1 Q hQ x h] at hQx
    have hmono : ∀ x, sitesOf symTab (ps ++ later) x = true →
        sitesOf symTab ((P :: ps) ++ later) x = true := by
      intro x h; simp only [sitesOf, List.any_eq_true] at h ⊢
      obtain ⟨Q, hQ, hQx⟩ := h; exact ⟨Q, List.mem_cons_of_mem _ hQ, hQx⟩
    let imps := P.out.imports.map (resolve avail)
    have himps : ∀ e ∈ imps, e ∈ avail := fun e he => by
      simp only [imps, List.mem_map] at he
      obtain ⟨sg, hsg, rfl⟩ := he; exact (resolve_mem (hi sg hsg)).1
    have hshape := resolve_shapes C ho hag hP hav hi
    -- the exports of `P` run outside the code of the later modules
    have hexp : ∀ e ∈ (moduleOf P imps).exps,
        QuietHolds symTab Ctx (fun t => sitesOf symTab (ps ++ later) t.regs.rip) e :=
      Part.exps_quiet (sitesOf symTab (ps ++ later)) (C P hP).run (C P hP).sel ht (C P hP).cg
        (C P hP).live (C P hP).ar (List.length_map _) hshape hst hre
        (fun m h => hl m h P List.mem_cons_self) (hdist P List.mem_cons_self) hout
        fun e he => (hqa e (himps e he)).mono fun t h => by
          simp only [sitesOf, Part.site, List.cons_append, List.any_cons, Bool.or_eq_true] at h ⊢
          exact h.symm
    -- the modules after `P`, with `P`'s exports available
    have IH := link_quiet C ho hag hst hre later _ ps
        (fun Q hQ => hsub Q (List.mem_cons_of_mem _ hQ))
        (fun m h Q hQ => hl m h Q (List.mem_cons_of_mem _ hQ))
        (fun Q hQ => hdist Q (List.mem_cons_of_mem _ hQ)) hsep'.2
        (fun e he => (List.mem_append.1 he).elim (hav e) fun he => by
          simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter] at he
          obtain ⟨⟨fn, j⟩, ⟨hx, hex⟩, rfl⟩ := he
          have hj : P.passes.p[j]? = some fn := by simpa using List.mem_zipIdx_iff_getElem?.1 hx
          exact ⟨P, hP, _, j, fn, hj, hex, by simp, rfl,
            ((C P hP).words ht) j,
            Part.expsRead (C P hP) _ j fn ((C P hP).words ht j) (by simp) hshape hj hex, hshape⟩)
        hr
        (fun e he => (List.mem_append.1 he).elim (fun he => (hqa e he).mono fun t h => hmono _ h)
          fun he => hexp e he)
    refine ⟨fun N hN => ?_, IH.2⟩
    rcases List.mem_cons.1 hN with rfl | hN
    · refine ⟨P, List.mem_cons_self, rfl, List.length_map _, hshape,
        fun e he => (hqa e (himps e he)).mono ?_⟩
      intro t h; simp only [sitesOf, List.any_eq_true]; exact ⟨P, by simp, h⟩
    · obtain ⟨Q, hQ, hNQ⟩ := IH.1 N hN
      exact ⟨Q, List.mem_cons_of_mem _ hQ, hNQ⟩

/-- The contracts that the module holding the entry function imports: for each signature it was compiled against, the contract of that
name available after the other modules. -/
noncomputable def topImps (ps : List Part) (T : Part) : List Export :=
  T.out.imports.map (resolve (availOf [] ps))

/-- The module that holds the entry function, with imports `imps`. It exports nothing, because no
module comes after it. -/
def entryModule (T : Part) (imps : List Export) : Module :=
  { asm := T.asm, imps, exps := [] }

/-- The module that holds the entry function, with the contracts it imports after the other
modules. -/
noncomputable def topModule (ps : List Part) (T : Part) : Module :=
  entryModule T (topImps ps T)

/-- Each import of the module that holds the entry function can stand for the signature its
compile read, under the conditions of `availOf_expOf`, when each of its signatures names a
contract available after the other modules. -/
theorem topImps_shape {ps : List Part} {T : Part} {o : Compile.Options}
    (C : ∀ P ∈ T :: ps, P.Compiled) (ho : ∀ P ∈ T :: ps, P.o = o) (hag : SigsAgree (T :: ps))
    (hres : Resolves [] ps) (ht : ∀ P ∈ ps, P.s.top = none)
    (hT : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf [] ps, e.name = sg.name) :
    (topImps ps T).length = T.base ∧
      ∀ g e, (topImps ps T)[g]? = some e → ImpShape T.k (Compile.x64C T.o) T.out g e := by
  refine ⟨by simp [topImps], fun g e he => ?_⟩
  simp only [topImps, List.getElem?_map, Option.map_eq_some_iff] at he
  obtain ⟨sg, hsg, rfl⟩ := he
  obtain ⟨hmem, hn⟩ := resolve_mem (hT sg (List.mem_of_getElem? hsg))
  exact impShape_of_expOf C ho hag List.mem_cons_self hsg
    (availOf_expOf C ho hag [] ps (fun P hP => ⟨List.mem_cons_of_mem _ hP, ht P hP⟩) (by simp) hres _ hmem) hn

/-- In link order, the contracts available after compiled modules `ps` meet their contracts at
symbol assignment `symTab` in context `Ctx` when those available before do and each module's
exports meet theirs once its imports do. -/
theorem link_holds {symTab : String → Option UInt64} {Ctx : Memory → Prop} :
    ∀ (avail : List Export) (ps : List Part), Resolves avail ps →
      (∀ N ∈ modulesOf avail ps, (∀ e ∈ N.imps, Holds symTab Ctx e) → ∀ e ∈ N.exps, Holds symTab Ctx e) →
      (∀ e ∈ avail, Holds symTab Ctx e) → ∀ e ∈ availOf avail ps, Holds symTab Ctx e
  | _, [], _, _, hav => hav
  | avail, P :: ps, ⟨hi, hr⟩, hstep, hav => by
    have hP := hstep _ List.mem_cons_self fun e he => by
      simp only [moduleOf, List.mem_map] at he
      obtain ⟨sg, hsg, rfl⟩ := he
      exact hav _ (resolve_mem (hi sg hsg)).1
    exact link_holds _ ps hr (fun N hN => hstep N (List.mem_cons_of_mem _ hN))
      fun e he => (List.mem_append.1 he).elim (hav e) (hP e)

/-- Each compiled module of `ps` is the code of one of the modules that `modulesOf` builds. -/
theorem asm_mem_modulesOf : ∀ (avail : List Export) (ps : List Part), ∀ P ∈ ps,
    ∃ N ∈ modulesOf avail ps, N.asm = P.asm
  | _, [], _, h => by cases h
  | avail, Q :: ps, P, hP => by
    rcases List.mem_cons.1 hP with rfl | hP
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨N, hN, h⟩ := asm_mem_modulesOf _ ps P hP
      exact ⟨N, List.mem_cons_of_mem _ hN, h⟩

/-- The own functions of a compiled module sit at distinct addresses when the functions of
positive size of its code do and its exported names are distinct. The proof: a function of
positive size of the selected program is an own function, because an import's stub has no code,
and the symbol of own function `j` is the name of its export `j`. -/
theorem Part.ownDistinct {T : Part} (C : T.CompiledI) (hnd : (T.out.exports.map (·.name)).Nodup)
    {symTab : String → Option UInt64}
    (hS : ∀ f ∈ T.asm.funs, ∀ g ∈ T.asm.funs, f.name ≠ g.name →
      0 < Asm.seqSize Millipede.X64.arch f.code → 0 < Asm.seqSize Millipede.X64.arch g.code →
      ∀ a b, symTab f.name = some a → symTab g.name = some b → a ≠ b) :
    Sel.OwnDistinct (viewP T.out T.passes) T.selProg (T.symAt symTab) := by
  intro i i' f g a b _ _ hii hf hg hzf hzg ha hb
  obtain ⟨j, r, rfl, hr, rfl⟩ := T.selProg_own hf hzf
  obtain ⟨j', r', rfl, hr', rfl⟩ := T.selProg_own hg hzg
  have hjj : j ≠ j' := fun h => hii (by rw [h])
  -- the renamed copies of the two functions in the module's code
  obtain ⟨hm, hn, hsy⟩ := Part.ren_mem C.sel hr
  obtain ⟨hm', hn', hsy'⟩ := Part.ren_mem C.sel hr'
  -- their names are the distinct names of exports `j` and `j'`
  obtain ⟨sg, hsg⟩ := Part.export_of_sel C hr
  obtain ⟨sg', hsg'⟩ := Part.export_of_sel C hr'
  have hne : T.name j ≠ T.name j' := by
    rw [Part.name_eq hsg, Part.name_eq hsg']
    intro he
    have hl := (List.getElem?_eq_some_iff.1 hsg).1
    have hl' := (List.getElem?_eq_some_iff.1 hsg').1
    exact hjj ((List.Nodup.getElem_inj hnd (hi := by simpa using hl) (hj := by simpa using hl')).1
      (by simpa [(List.getElem?_eq_some_iff.1 hsg).2, (List.getElem?_eq_some_iff.1 hsg').2] using he))
  refine hS _ hm _ hm' (by rw [hn, hn']; exact hne) (by rw [Mod.x64_renFn_size]; exact hzf)
    (by rw [Mod.x64_renFn_size]; exact hzg) a b ?_ ?_
  · rw [hn, ← hsy symTab]; exact ha
  · rw [hn', ← hsy' symTab]; exact hb

/-- Each part of a flattened list without duplicates has none. -/
theorem nodup_of_mem_flatMap {α β : Type} {f : α → List β} :
    ∀ {l : List α} {x : α}, (l.flatMap f).Nodup → x ∈ l → (f x).Nodup
  | [], _, _, h => by cases h
  | y :: l, x, hnd, hx => by
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hnd.1
    · exact nodup_of_mem_flatMap hnd.2.1 hx

/-- The link of compiled modules `ps` followed by the modules `later` places each module of `ps`
as `Part.Placed` says, so every contract available after `ps` meets its contract and runs outside
the code of `later`, when each import's symbol is defined. The link gives each module's own
functions distinct addresses (`Part.ownDistinct`) and places the modules' own code apart
(`link_sites_sep`), so `link_quiet` runs each import outside its importer's code and each available
contract outside `later`'s, and `Part.exps_hold` gives each module's exports from its imports along
the link order (`link_holds`). -/
theorem link_avail_holds {ps later : List Part} {o : Compile.Options}
    {A : Asm.Prog Millipede.X64.arch} {objs : List Obj} {cfg : Link.Config} {img : Image}
    (C : ∀ P ∈ ps ++ later, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none)
    (ho : ∀ P ∈ ps ++ later, P.o = o) (hres : Resolves [] ps) (hag : SigsAgree (ps ++ later))
    (hnd : ((ps ++ later).flatMap fun P => P.out.exports.map (·.name)).Nodup)
    (hA : Asm.ObjectsOf Millipede.X64.asm A objs) (hk : Link.link cfg objs = .ok img)
    (hfuns : ∀ P ∈ ps ++ later, ∀ f ∈ P.asm.funs, ∀ a,
      Link.defAddr (Link.layout cfg objs) objs f.name = some a → f ∈ A.funs)
    (hdata : ∀ P ∈ ps, ∀ d ∈ P.asm.data, d ∈ A.data) :
    ∀ e ∈ availOf [] ps,
      Holds (Link.defAddr (Link.layout cfg objs) objs)
        (fun m => A.Loaded (Link.defAddr (Link.layout cfg objs) objs) m ∧ m.WxorX) e ∧
      QuietHolds (Link.defAddr (Link.layout cfg objs) objs)
        (fun m => A.Loaded (Link.defAddr (Link.layout cfg objs) objs) m ∧ m.WxorX)
        (fun t => sitesOf (Link.defAddr (Link.layout cfg objs) objs) later t.regs.rip) e := by
  let symTab := Link.defAddr (Link.layout cfg objs) objs
  let Ctx : Memory → Prop := fun m => A.Loaded symTab m ∧ m.WxorX
  have hst : Stable Ctx := stable_loaded A symTab
  have hre : Restricts Ctx := restricts_loaded A symTab
  have sub : ∀ P ∈ ps, P ∈ ps ++ later := fun _ h => List.mem_append_left _ h
  have hl : ∀ m, Ctx m → ∀ P ∈ ps, P.asm.Loaded symTab m ∧ m.WxorX :=
    fun m h P hP => ⟨loaded_sub h.1 (hfuns P (sub P hP)) (hdata P hP), h.2⟩
  -- the link places each module's own functions at distinct addresses
  have hdist : ∀ P ∈ ps, Sel.OwnDistinct (viewP P.out P.passes) P.selProg (P.symAt symTab) :=
    fun P hP => Part.ownDistinct (C P (sub P hP)).toI
      (nodup_of_mem_flatMap (f := fun P => P.out.exports.map (·.name)) hnd (sub P hP))
      fun f hf g hg hne hfs hgs a b ha hb =>
        Asm.link_fn_addr_ne Millipede.X64.asmLaws hA hk (hfuns P (sub P hP) f hf a ha)
          (hfuns P (sub P hP) g hg b hb) hne hfs hgs ha hb
  -- each import whose symbol is defined runs outside its importer's code and every available
  -- contract outside `later`'s
  have hquiet := link_quiet C ho hag hst hre later [] ps (fun P hP => ⟨sub P hP, ht P hP⟩) hl hdist
    (link_sites_sep hA hk (ps ++ later) (fun P hP => (C P hP).toI) hfuns hnd) (by simp) hres (by simp)
  refine fun e he => ⟨link_holds [] ps hres (fun N hN himps => ?_) (by simp) e he, hquiet.2 e he⟩
  obtain ⟨P', hP', hNP, hlen, hsh, hq'⟩ := hquiet.1 N hN
  have hpl : P'.Placed N.imps symTab Ctx := { distinct := hdist P' hP', quiet := hq' }
  rw [hNP]
  exact Part.exps_hold (Part.abi (C P' (sub P' hP')) (ht P' hP') N.imps hlen hsh) (C P' (sub P' hP')).ar
    hst hre (hl · · P' hP') himps hpl

open Millipede.X64 in
/-- The entry module `T` with imports `imps` runs program `p` in every link that places it as
`Part.Placed` says: under every symbol assignment and context that keep its code loaded, in which
its imports meet their contracts and run outside its code and its own functions sit at distinct
addresses, the machine from every start never gets stuck, produces `p`'s events, keeps its stack
within `p`'s bound and runs each reactor step within `p`'s bound. This is `EntrySound` for the links
that the linker makes of compiled modules, which `link_sound_entry` shows place the entry module. -/
def EntryPlacedSound (p : Program) (T : Part) (imps : List Export) (entry : String) (stack : Nat) :
    Prop :=
  ∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop), Stable Ctx →
    (∀ m, Ctx m → (entryModule T imps).asm.Loaded symTab m ∧ m.WxorX) →
    (∀ e ∈ imps, Holds symTab Ctx e) → T.Placed imps symTab Ctx →
    ∀ s₀ : MState Regs, Ctx s₀.mem → Start (entryModule T imps) symTab entry stack s₀ →
    ∀ oracle : Oracle,
      let m := Machine.run x64Linux s₀ oracle
      m.NeverStuck ∧ TraceEq m.trace (p.events oracle) ∧ m.StackWithin (p.stackOwn x64Linux.frameModel) ∧
        m.StepsWithin (p.events oracle) (fun k => p.stepCost k oracle x64Linux.costModel)

/-- Modules `ps` without the entry function, compiled in link order, and a last module `T` that
holds it and runs program `p` in every link that places it (`EntryPlacedSound`), linked by the
linker into an ELF file, give a file with the conclusion of `compile_sound` for `p`. The link places
every module of `ps` and the entry module, so every contract available after `ps` meets its
contract and runs outside the entry module's code (`link_avail_holds`); the entry module's imports
are among those contracts. The rest is the proof of `link_sound_of_imps`: the linker's start is a
`Start` of the entry module.

The hypotheses fall into three classes.
- Compiled code: `C` (what each compile ran and the facts of its code that `Part.Compiled` lists)
  and `ht` (no module of `ps` holds the entry function).
- Link level: one set of options `ho`, imports that resolve (`hres`, `hT`), signatures that agree
  as the linker checks (`hag`), distinct exported names across the link (`hnd`), the program `A`
  that the objects `objs` assemble, which holds every function of a module whose symbol the link
  defines and the modules' data and the entry module's zero-initialised regions (`hfuns`,
  `hdata`, `hbss`), a function named by the entry symbol (`hmain`), and the linker and the ELF
  writer's runs (`hA`, `hk`, `hw`).
- Assumption: `T` runs `p` with the contracts it imports in every link that places it (`hent`). -/
theorem link_sound_entry {p : Program} {ps : List Part}
    {T : Part} {o : Compile.Options} {A : Asm.Prog Millipede.X64.arch} {objs : List Obj}
    {entry : String} {sz : Nat} {img : Image} {bs : List UInt8}
    (C : ∀ P ∈ T :: ps, P.Compiled)
    (ht : ∀ P ∈ ps, P.s.top = none) (ho : ∀ P ∈ T :: ps, P.o = o) (hres : Resolves [] ps)
    (hT : ∀ sg ∈ T.out.imports, ∃ e ∈ availOf [] ps, e.name = sg.name) (hag : SigsAgree (T :: ps))
    (hnd : ((ps ++ [T]).flatMap fun P => P.out.exports.map (·.name)).Nodup)
    (hfuns : ∀ M ∈ modulesOf [] ps ++ [topModule ps T], ∀ f ∈ M.asm.funs, ∀ a,
      linkSyms objs entry sz f.name = some a → f ∈ A.funs)
    (hdata : ∀ M ∈ modulesOf [] ps ++ [topModule ps T], ∀ d ∈ M.asm.data, d ∈ A.data)
    (hbss : ∀ b ∈ T.asm.bss, b ∈ A.bss) (hmain : ∃ f ∈ A.funs, f.name = entry)
    (hA : Asm.ObjectsOf Millipede.X64.asm A objs)
    (hk : Link.link (Link.Config.x64Linux entry sz) objs = .ok img)
    (hw : x64Linux.fmt.write img = .ok bs) (hent : EntryPlacedSound p T (topImps ps T) entry sz) :
    SoundFor x64Linux p bs := by
  have sub : ∀ P ∈ ps ++ [T], P ∈ T :: ps := fun P h => by
    rcases List.mem_append.1 h with h | h
    · exact List.mem_cons_of_mem _ h
    · rw [List.mem_singleton.1 h]; exact List.mem_cons_self
  have hE : topModule ps T ∈ modulesOf [] ps ++ [topModule ps T] := by simp
  -- the modules of `ps` and the entry module hold their code where `A` does
  have hpart : ∀ P ∈ ps ++ [T], ∃ M ∈ modulesOf [] ps ++ [topModule ps T], M.asm = P.asm := fun P hP => by
    rcases List.mem_append.1 hP with hP | hP
    · obtain ⟨N, hN, h⟩ := asm_mem_modulesOf [] ps P hP
      exact ⟨N, List.mem_append_left _ hN, h⟩
    · exact ⟨_, hE, by rw [List.mem_singleton.1 hP]; rfl⟩
  have hall := link_avail_holds (later := [T]) (fun P hP => C P (sub P hP)) ht
    (fun P hP => ho P (sub P hP)) hres (fun P hP Q hQ => hag P (sub P hP) Q (sub Q hQ)) hnd hA hk
    (fun P hP => by obtain ⟨M, hM, h⟩ := hpart P hP; rw [← h]; exact hfuns M hM)
    (fun P hP => by
      obtain ⟨M, hM, h⟩ := hpart P (List.mem_append_left _ hP); rw [← h]; exact hdata M hM)
  have himps : ∀ e ∈ topImps ps T, e ∈ availOf [] ps := fun e he => by
    simp only [topImps, List.mem_map] at he
    obtain ⟨sg, hsg, rfl⟩ := he
    exact (resolve_mem (hT sg hsg)).1
  -- the linker's start, as in `link_sound_of_imps`
  have st := Sel.link_start Millipede.X64.asmLaws hA hk Millipede.X64.linux rfl rfl
    (by show 3 ≤ 12; decide) (by show (0x7ffffffff000 : UInt64).toNat ≤ 2 ^ 47; decide)
  have hfT := hfuns _ hE
  have hdist : ∀ f ∈ (entryModule T (topImps ps T)).asm.funs, ∀ g ∈ (entryModule T (topImps ps T)).asm.funs,
      f.name ≠ g.name → 0 < Asm.seqSize Millipede.X64.arch f.code → 0 < Asm.seqSize Millipede.X64.arch g.code →
      ∀ a b, linkSyms objs entry sz f.name = some a → linkSyms objs entry sz g.name = some b → a ≠ b :=
    fun f hf g hg hne hfs hgs a b ha hb => Asm.link_fn_addr_ne Millipede.X64.asmLaws hA hk
      (hfT f hf a ha) (hfT g hg b hb) hne hfs hgs ha hb
  -- the link places the entry module
  have hpl : T.Placed (topImps ps T) (linkSyms objs entry sz)
      (fun m => A.Loaded (linkSyms objs entry sz) m ∧ m.WxorX) :=
    { distinct := Part.ownDistinct (C T List.mem_cons_self).toI
        (nodup_of_mem_flatMap (f := fun P : Part => P.out.exports.map (·.name)) hnd
          (List.mem_append_right _ (List.mem_singleton_self _))) hdist
      quiet := fun e he => (hall e (himps e he)).2.mono fun t h => by simpa [sitesOf, Part.site] using h }
  obtain ⟨f, hf, hfn⟩ := hmain
  refine ⟨_, (Elf.x64Linux_laws Millipede.X64.linux).load_write img _ hw, fun oracle => ?_⟩
  refine hent _ _ (stable_loaded A _) (fun m h => ⟨loaded_sub h.1 hfT (hdata _ hE), h.2⟩)
    (fun e he => (hall e (himps e he)).1) hpl _ ⟨st.loaded, st.wx⟩
    ⟨st.world, ⟨img.entry, ?_, rfl⟩,
      ⟨_, _, st.region, st.zero, st.top, st.size, fun b hb => st.below b (hbss b hb)⟩,
      fun b hb => st.bss b (hbss b hb), hdist⟩ oracle
  rw [← hfn]; exact st.entry f hf hfn

end Millipede.Comp.X64
