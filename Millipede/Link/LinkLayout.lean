module

public import Millipede.Link.LinkProgram
public import Millipede.Link.LinkCompiled
public import Millipede.Object.ModuleAlloc

@[expose] public section

/-!
# The program of a link of compiled modules

The compiled modules of a link, in link order, make one Lin program: each module's allocated
functions follow those of the modules before it, and each call is renumbered into that program,
as `Mod.renumber` builds it from the modules' sources and passes. Each module imports, for each
signature it was compiled against, the export of that name among the modules before it.
`Layout.of_run` shows that this program and the modules' renumberings meet `Layout`, so the
theorems of `Layout` apply to the link. The modules are those of a run of the module compiles,
whose exported names are distinct, as the linker checks.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The modules of a link of the compiled modules `parts`, in link order, each with the contracts
that its imports resolve to among the exports of the modules before it. -/
noncomputable def linkMods (parts : List Part) : List LinkMod :=
  parts.zipIdx.map fun (P, m) => (P, P.out.imports.map (resolve (availOf [] (parts.take m))))

theorem linkMods_get {parts : List Part} {m : Nat} :
    (linkMods parts)[m]? =
      (parts[m]?).map fun P => (P, P.out.imports.map (resolve (availOf [] (parts.take m)))) := by
  simp only [linkMods, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  congr 1
  funext P
  simp

/-- Resolving one more module adds its exports after those available before. -/
theorem availOf_append_one : ∀ (avail : List Export) (ps : List Part) (P : Part),
    availOf avail (ps ++ [P]) =
      availOf avail ps ++ (moduleOf P (P.out.imports.map (resolve (availOf avail ps)))).exps
  | _, [], _ => rfl
  | _, _ :: ps, P => availOf_append_one _ ps P

/-- A contract available after the first `m` compiled modules is an export of one of them, with
the imports that module resolves. -/
theorem availOf_take {parts : List Part} : ∀ (m : Nat) (e : Export),
    e ∈ availOf [] (parts.take m) → ∃ m' P' j fn, m' < m ∧ parts[m']? = some P' ∧
      P'.ps.p[j]? = some fn ∧ P'.exported j fn = true ∧
      e = P'.exp (P'.out.imports.map (resolve (availOf [] (parts.take m')))) j fn
  | 0, e, he => by simp [availOf] at he
  | m + 1, e, he => by
    rw [List.take_add_one] at he
    cases hm : parts[m]? with
    | none =>
      rw [hm, Option.toList_none, List.append_nil] at he
      obtain ⟨m', P', j, fn, hlt, h⟩ := availOf_take m e he
      exact ⟨m', P', j, fn, by omega, h⟩
    | some P =>
      rw [hm, Option.toList_some, availOf_append_one, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨m', P', j, fn, hlt, h⟩ := availOf_take m e he
        exact ⟨m', P', j, fn, by omega, h⟩
      · simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter] at he
        obtain ⟨⟨fn, j⟩, ⟨hx, hex⟩, rfl⟩ := he
        exact ⟨m, P, j, fn, Nat.lt_succ_self m, hm,
          by simpa using List.mem_zipIdx_iff_getElem?.1 hx, hex, rfl⟩

/-- The compiled modules `parts` are the modules of a run of the module compiles over `srcs`, with
outputs `outs` and passes `pss` (proof-only). -/
structure PartsOf (srcs : List Src) (outs : List Mod.Out) (pss : List Passes) (parts : List Part) :
    Prop where
  len : parts.length = srcs.length
  get : ∀ (m : Nat) (P : Part), parts[m]? = some P → srcs[m]? = some P.s ∧ outs[m]? = some P.out ∧ pss[m]? = some P.ps

/-- The program that the modules of a run make together after allocation, which `Mod.Run.lock`
shows refines the program they make together before. -/
def linkProg (srcs : List Src) (pss : List Passes) : Lin.Prog :=
  { (combined srcs).1 with funs := (renumber srcs (pss.map (·.p))).1 }

/-- The renumbering of module `m` of `srcs` into the program the modules make together. -/
def linkRen (srcs : List Src) (m : Nat) : Nat → Nat := atM srcs m ((srcs[m]?).getD default)

/-- Two positions of one list that hold the same name, in a list of distinct names, are equal. -/
theorem idx_of_name {l : List Mod.Sig} (hnd : (l.map (·.name)).Nodup) {a b : Nat} {x y : Mod.Sig}
    (ha : l[a]? = some x) (hb : l[b]? = some y) (hn : x.name = y.name) : a = b := by
  have hla : a < (l.map (·.name)).length := by simpa using (List.getElem?_eq_some_iff.1 ha).1
  refine (hnd.getElem?_inj hla).1 ?_
  simp [List.getElem?_map, ha, hb, hn]

/-- The modules of a link, each importing the exports its signatures name among the modules
before it, lie in the program the modules make together after allocation as `Layout` states, when
they are the modules of a run of the module compiles whose exported names are distinct and each
of their signatures names an export of a module before it. -/
theorem Layout.of_run {T : Tgt} {o : Compile.Options} {srcs : List Src} {outs : List Mod.Out}
    {pss : List Passes} (R : Run T o srcs outs pss) {parts : List Part}
    (H : PartsOf srcs outs pss parts) (hnd : ((outs.flatMap (·.exports)).map (·.name)).Nodup)
    (hres : ∀ (m : Nat) (P : Part), parts[m]? = some P → ∀ sg ∈ P.out.imports,
      ∃ e ∈ availOf [] (parts.take m), e.name = sg.name) :
    Layout (linkMods parts) (linkProg srcs pss) (linkRen srcs) := by
  have hget : ∀ {m : Nat} {P : Part} {imps : List Export}, (linkMods parts)[m]? = some (P, imps) → parts[m]? = some P ∧
      imps = P.out.imports.map (resolve (availOf [] (parts.take m))) := by
    intro m P imps h
    rw [linkMods_get, Option.map_eq_some_iff] at h
    obtain ⟨P', hP, he⟩ := h
    cases he
    exact ⟨hP, rfl⟩
  have hren : ∀ {m : Nat} {P : Part}, parts[m]? = some P → linkRen srcs m = atM srcs m P.s := by
    intro m P hP
    simp [linkRen, (H.get m P hP).1]
  have hown : ∀ {m : Nat} {P : Part}, parts[m]? = some P → ∀ j, linkRen srcs m (P.base + j) =
      offAt Src.len srcs m + j := by
    intro m P hP j
    obtain ⟨hs, ho, hp⟩ := H.get m P hP
    rw [hren hP, show P.base = P.s.imports.length from (R.run m _ _ _ hs ho hp).base, atM_own]
  have hlen : ∀ {m : Nat} {P : Part}, parts[m]? = some P → P.ps.p.length = P.s.len := by
    intro m P hP
    obtain ⟨hs, -, hp⟩ := H.get m P hP
    exact R.lens_p m _ _ hs hp
  refine ⟨fun m P imps hm j fn hj => ?_, fun m P imps hm g e he => ?_,
    fun m P imps m' P' imps' j j' hm hm' hj hj' he => ?_, fun m P imps hm g g' hg hg' => ?_⟩
  · -- own functions
    obtain ⟨hP, -⟩ := hget hm
    obtain ⟨hs, -, hp⟩ := H.get m P hP
    have hjl : j < P.s.len := hlen hP ▸ (List.getElem?_eq_some_iff.1 hj).1
    obtain ⟨n, hn⟩ : ∃ n, (P.s.lin.map (·.name))[j]? = some n :=
      ⟨_, List.getElem?_eq_getElem (by simpa [Src.len] using hjl)⟩
    refine ⟨n, ?_⟩
    rw [hown hP, hren hP]
    show (renumber srcs (pss.map (·.p))).1[_]? = _
    rw [glob_get R.pss_len R.lens_p hs hp hjl, renBlock_get, hj, hn]
    rfl
  · -- imports
    obtain ⟨hP, rfl⟩ := hget hm
    obtain ⟨hs, ho, -⟩ := H.get m P hP
    rw [List.getElem?_map, Option.map_eq_some_iff] at he
    obtain ⟨sg, hsg, rfl⟩ := he
    obtain ⟨hmem, hname⟩ := resolve_mem (hres m P hP sg (List.mem_of_getElem? hsg))
    obtain ⟨m', P', j, fn, hlt, hP', hj, hex, heq⟩ := availOf_take m _ hmem
    refine ⟨m', P', _, j, fn, hlt, by rw [linkMods_get, hP']; rfl, hj, hex, heq, ?_⟩
    obtain ⟨hs', ho', hp'⟩ := H.get m' P' hP'
    obtain ⟨-, hG⟩ := R.imports m P.s P.out g sg hs ho hsg
    have hjl : j < P'.s.len := hlen hP' ▸ (List.getElem?_eq_some_iff.1 hj).1
    obtain ⟨sg', hsg'⟩ : ∃ sg', P'.out.exports[j]? = some sg' :=
      ⟨_, List.getElem?_eq_getElem (by rw [R.hOuts.len hs' ho']; exact hjl)⟩
    have hG' : (outs.flatMap (·.exports))[offAt Src.len srcs m' + j]? = some sg' := by
      rw [R.hOuts.off_eq, getElem?_flatMap (·.exports) (·.exports.length) outs (fun _ _ => rfl) m'
        P'.out j ho' (by rw [R.hOuts.len hs' ho']; exact hjl), hsg']
    have hn : sg.name = sg'.name := by
      rw [← hname, heq, ← Part.name_eq hsg']; rfl
    rw [hren hP, hown hP']
    exact idx_of_name hnd hG hG' hn
  · -- distinct own numbers
    obtain ⟨hP, -⟩ := hget hm
    obtain ⟨hP', -⟩ := hget hm'
    rw [hown hP, hown hP'] at he
    have hj2 : j < P.s.len := hlen hP ▸ hj
    have hj2' : j' < P'.s.len := hlen hP' ▸ hj'
    have hs := (H.get m P hP).1
    have hs' := (H.get m' P' hP').1
    have key : ∀ {a b : Nat} {x : Src}, srcs[a]? = some x → a < b →
        offAt Src.len srcs a + x.len ≤ offAt Src.len srcs b := fun ha hab => by
      rw [← offAt_succ Src.len ha]; exact offAt_mono _ _ hab
    rcases Nat.lt_trichotomy m m' with hlt | rfl | hgt
    · have := key hs hlt; omega
    · exact ⟨rfl, by omega⟩
    · have := key hs' hgt; omega
  · -- imports apart from own numbers
    obtain ⟨hP, -⟩ := hget hm
    obtain ⟨hs, ho, -⟩ := H.get m P hP
    obtain ⟨sg, hsg⟩ : ∃ sg, P.out.imports[g]? = some sg := ⟨_, List.getElem?_eq_getElem hg⟩
    obtain ⟨hlt, -⟩ := R.imports m P.s P.out g sg hs ho hsg
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hg'
    rw [hown hP, hren hP]
    omega

/-- The open run of the entry function of the module `T` that holds it, with its data region at
`Q`'s base `D`, is `Q`'s closed run renumbered: each of its states is, renumbered, a state of
`Q`'s closed run from the entry function's number, or both have halted alike. Every module before
`T` meets `LinkMod.Ok`, `T` imports contracts that can stand for its signatures, and the data
region's size that `T`'s entry function computes from its form lies within `Q`'s region. The base
check of `T` then places every import call of the run inside `Q`'s region. -/
theorem Layout.entry_run {ms : List LinkMod} {Q : Lin.Prog} {π : Nat → Nat → Nat}
    (L : Layout ms Q π) {k : Nat}
    (hk : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) → P.k = k)
    (hok : ∀ m x, ms[m]? = some x → m + 1 < ms.length → x.Ok) {D : UInt64}
    (hD : D.toNat + Q.mem < 2 ^ 64) {t : Nat} {T : Part} {imps : List Export}
    (ht : ms[t]? = some (T, imps)) (M : ModRun (x64Tgt T.o) T.o T.s T.out T.ps)
    (htop : T.s.top.isSome = true) (hI : imps.length = T.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape T.k (Compile.x64C T.o) T.out g e)
    (hTm : T.topMem ≤ Q.mem) {mm : Nat} (hmm : mm ≤ Q.mem) {ω : Oracle} {f : Flat.Frame}
    {h : Flat.Heap} {w : World} {n : Nat} {s : Lin.State}
    (hrun : (osem Millipede.X64.κ D (T.viewM mm) (imps.map (Export.imp T.k))).run ω
      (linEntry (T.base + T.s.fns.length) f h w) n = some s) :
    ∃ m u, (Lin.sem Millipede.X64.κ D Q).run ω
      (linEntry (π t (T.base + T.s.fns.length)) f h w) m = some u ∧ Same (s.ren (π t)) u :=
  L.entry_closed hk hok hD ht hI hmm (Nat.le_add_right _ _)
    (fun _ _ _ _ _ _ _ hy hf hc he => by
      have := Part.entryInRegion M htop hI hshape (by omega) mm hy hf hc he
      unfold Export.InRegion at this ⊢
      omega) hrun

end Millipede.Comp.X64
