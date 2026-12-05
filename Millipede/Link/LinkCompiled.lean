module

public import Millipede.Object.FnDistinct
public import Millipede.Link.LinkShape

@[expose] public section

/-!
# The link of separately compiled x64 modules

Modules compiled one at a time for x64 Linux, each against the signatures that the modules before
it export, are linked into an executable. The link places each module as `Part.Placed` asks. Its
own functions sit at distinct addresses (`Part.ownDistinct`), and the own code of different modules
lies in disjoint places (`link_sites_sep`, from `Part.site_fn`). `EntryPlacedSound` says that the
module holding the entry function runs the program in every link that places it, which the link
theorem of modules compiled by interface (`LinkFacts.soundI`) concludes from.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The contracts available after the compiled modules `ps`, in link order after the contracts
`avail`: those of `avail` and the exports
of each module of `ps`, as `modulesOf` builds them. -/
noncomputable def availOf : List Export → List Part → List Export
  | avail, [] => avail
  | avail, P :: ps => availOf (avail ++ (moduleOf P (P.out.imports.map (resolve avail))).exps) ps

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

open Millipede.X64 in
/-- The entry module `T` with imports `imps` runs program `p` in every link that places it as
`Part.Placed` says: under every symbol assignment and context that keep its code loaded, in which
its imports meet their contracts and run outside its code and its own functions sit at distinct
addresses, the machine from every start never gets stuck, produces `p`'s events, keeps its stack
within `p`'s bound and runs each reactor step within `p`'s bound. This is `EntrySound` for the links
that the linker makes of compiled modules, which place the entry module. -/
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

end Millipede.Comp.X64
