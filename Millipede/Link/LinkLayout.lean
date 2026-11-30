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
whose exported names are distinct, as the linker checks. Modules compiled one at a time make such
a run when their signatures agree and each import names an export of a module before it, which
`Run.of_parts` shows. The data region's size that the entry function computes from its form is
then at most the linked program's, and every module before the last meets `LinkMod.Ok`.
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

/-! ## Modules compiled one at a time -/

/-- A list mapped by `f` holds at position `m` the image of the element there. -/
theorem map_get {α β : Type} {f : α → β} {l : List α} {m : Nat} {y : β} (h : (l.map f)[m]? = some y) :
    ∃ x, l[m]? = some x ∧ f x = y := by
  rw [List.getElem?_map] at h
  exact Option.map_eq_some_iff.1 h

/-- Inserting signatures by name keeps every name that has a signature and adds the names of the
inserted ones, each with a signature of its own name. -/
theorem insSigs_get : ∀ (sgs : List Mod.Sig) (h : Std.HashMap String Mod.Sig) (n : String),
    (∀ x, h[n]? = some x → x.name = n) →
    ((∃ sg ∈ sgs, sg.name = n) ∨ (h[n]?).isSome) →
      ∃ x, (insSigs sgs h)[n]? = some x ∧ x.name = n
  | [], h, n, hn, hs => by
    simp only [List.not_mem_nil, false_and, exists_false, false_or] at hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨x, hx, hn x hx⟩
  | sg :: sgs, h, n, hn, hs => by
    refine insSigs_get sgs (h.insert sg.name sg) n (fun x hx => ?_) ?_
    · rw [Std.HashMap.getElem?_insert] at hx
      split at hx
      · rename_i hb; cases hx; simpa using hb
      · exact hn x hx
    · rcases hs with ⟨sg', hm, hsn⟩ | hs
      · rcases List.mem_cons.1 hm with rfl | hm
        · right; simp [hsn]
        · exact .inl ⟨sg', hm, hsn⟩
      · right
        rw [Std.HashMap.getElem?_insert]
        split <;> simp_all

/-- Each signature that the map of the outputs `outs` by name holds carries its name, and every
name that some output exports has one. -/
theorem insSigs_outs : ∀ (outs : List Mod.Out) (h : Std.HashMap String Mod.Sig) (n : String),
    (∀ x, h[n]? = some x → x.name = n) →
    ((∃ out ∈ outs, ∃ sg ∈ out.exports, sg.name = n) ∨ (h[n]?).isSome) →
      ∃ x, (outs.foldl (fun h out => insSigs out.exports h) h)[n]? = some x ∧ x.name = n
  | [], h, n, hn, hs => by
    simp only [List.not_mem_nil, false_and, exists_false, false_or] at hs
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    exact ⟨x, hx, hn x hx⟩
  | out :: outs, h, n, hn, hs => by
    have key : ((∃ sg ∈ out.exports, sg.name = n) ∨ (h[n]?).isSome) →
        ∃ x, (insSigs out.exports h)[n]? = some x ∧ x.name = n := insSigs_get _ h n hn
    have hn' : ∀ x, (insSigs out.exports h)[n]? = some x → x.name = n := by
      intro x hx
      by_cases hc : (∃ sg ∈ out.exports, sg.name = n) ∨ (h[n]?).isSome
      · obtain ⟨y, hy, hyn⟩ := key hc
        rw [hy] at hx; cases hx; exact hyn
      · exfalso
        simp only [not_or, Option.not_isSome_iff_eq_none] at hc
        have : (insSigs out.exports h)[n]? = h[n]? := by
          unfold insSigs
          suffices ∀ (l : List Mod.Sig) (h : Std.HashMap String Mod.Sig), (∀ sg ∈ l, sg.name ≠ n) →
              (l.foldl (fun h sg => h.insert sg.name sg) h)[n]? = h[n]? from
            this _ h fun sg hm he => hc.1 ⟨sg, hm, he⟩
          intro l
          induction l with
          | nil => intro _ _; rfl
          | cons a l ih =>
            intro h hl
            simp only [List.foldl_cons]
            rw [ih _ fun sg hm => hl sg (List.mem_cons_of_mem _ hm), Std.HashMap.getElem?_insert]
            simp [hl a List.mem_cons_self]
        rw [this, hc.2] at hx; cases hx
    refine insSigs_outs outs _ n hn' ?_
    rcases hs with ⟨o, hm, hsg⟩ | hs
    · rcases List.mem_cons.1 hm with rfl | hm
      · obtain ⟨y, hy, -⟩ := key (.inl hsg); right; simp [hy]
      · exact .inl ⟨o, hm, hsg⟩
    · obtain ⟨y, hy, -⟩ := key (.inr hs); right; simp [hy]

/-- Each signature that a compiled module exports carries the name of its own function. -/
theorem Part.outs_names {P : Part} (C : P.Compiled) :
    P.out.exports.map (·.name) = P.s.lin.map (·.name) := by
  have L := (PassFacts.of C.run.passes).lengths
  rw [C.run.exports, expsOf_names L.2.1 L.2.2.1]

/-- A run of the module compiles over modules compiled one at a time: their sources, outputs and
passes, in link order. -/
abbrev srcsOf (parts : List Part) : List Src := parts.map (·.s)

/-- The outputs of the modules compiled one at a time. -/
abbrev outsOf (parts : List Part) : List Mod.Out := parts.map (·.out)

/-- The passes of the modules compiled one at a time. -/
abbrev pssOf (parts : List Part) : List Passes := parts.map (·.ps)

/-- Each signature of a compiled module names, among the modules before it, a function whose
signature it is, when the modules' signatures agree and each import names an export of a module
before it. -/
theorem parts_imports {parts : List Part} (C : ∀ P ∈ parts, P.Compiled) (hag : SigsAgree parts)
    (hres : ∀ (m : Nat) (P : Part), parts[m]? = some P → ∀ sg ∈ P.out.imports,
      ∃ e ∈ availOf [] (parts.take m), e.name = sg.name)
    {m : Nat} {P : Part} (hP : parts[m]? = some P) {g : Nat} {sg : Mod.Sig}
    (hg : P.out.imports[g]? = some sg) :
    atM (srcsOf parts) m P.s g < offAt Src.len (srcsOf parts) m ∧
      ((outsOf parts).flatMap (·.exports))[atM (srcsOf parts) m P.s g]? = some sg := by
  have hO : Outs (srcsOf parts) (outsOf parts) := ⟨by simp, fun m' s out hs ho => by
    obtain ⟨P', hP', rfl⟩ := map_get hs
    obtain ⟨P'', hP'', rfl⟩ := map_get ho
    rw [hP'] at hP''; cases hP''
    exact Part.outs_names (C P' (List.mem_of_getElem? hP'))⟩
  have hPm := List.mem_of_getElem? hP
  have CP := C P hPm
  have hml : m < parts.length := (List.getElem?_eq_some_iff.1 hP).1
  -- the name of the import
  have hn : P.s.imports[g]? = some sg.name := by
    rw [← CP.run.names, List.getElem?_map, hg]; rfl
  -- some module before `m` exports it
  obtain ⟨e, he, hen⟩ := hres m P hP sg (List.mem_of_getElem? hg)
  obtain ⟨m', P', j, fn, hlt, hP', hj, -, rfl⟩ := availOf_take m e he
  have CP' := C P' (List.mem_of_getElem? hP')
  obtain ⟨sg', hsg'⟩ : ∃ sg', P'.out.exports[j]? = some sg' := by
    refine ⟨_, List.getElem?_eq_getElem ?_⟩
    have L := (PassFacts.of CP'.run.passes).lengths
    have := congrArg List.length (Part.outs_names CP')
    simp only [List.length_map] at this
    have := (List.getElem?_eq_some_iff.1 hj).1
    omega
  have hname : sg'.name = sg.name := by rw [← Part.name_eq hsg']; exact hen
  obtain ⟨x, hx, hxn⟩ := insSigs_outs ((outsOf parts).take m) {} sg.name (by simp) (.inl
    ⟨P'.out, List.mem_of_getElem? (by
      rw [List.getElem?_take_of_lt hlt, List.getElem?_map, hP']; rfl : ((outsOf parts).take m)[m']? = _),
      sg', List.mem_of_getElem? hsg', hname⟩)
  rcases hO.agree m (by simp; omega) sg.name with ⟨-, h0⟩ | ⟨G, h1, h2, h3⟩
  · rw [h0] at hx; cases hx
  · have hat : atM (srcsOf parts) m P.s g = G := by
      have hgl := (List.getElem?_eq_some_iff.1 hn).1
      simp only [atM, atOf, hgl, ↓reduceIte, List.getElem?_toArray, List.getElem?_map, hn,
        Option.map_some, Option.getD_some, Std.HashMap.getD_eq_getD_getElem?, h1]
    rw [hat]
    refine ⟨h2, ?_⟩
    simp only at h3
    have hG : ((outsOf parts).flatMap (·.exports))[G]? = some x := by rw [← h3, hx]
    obtain ⟨m'', out'', j'', ho'', -, -, hx''⟩ := getElem?_flatMap_inv (fun o : Mod.Out => o.exports)
      (fun o : Mod.Out => o.exports.length) _ (fun _ _ => rfl) G x hG
    obtain ⟨P'', hP'', rfl⟩ := map_get ho''
    rw [hag P hPm P'' (List.mem_of_getElem? hP'') sg (List.mem_of_getElem? hg) x
      (List.mem_of_getElem? hx'') hxn] at hG
    exact hG

/-- Modules compiled one at a time under one set of options are the modules of a run of the module
compiles, when their signatures agree and each import names an export of a module before it, as
the linker checks. -/
theorem Run.of_parts {parts : List Part} {o : Compile.Options} (C : ∀ P ∈ parts, P.Compiled)
    (ho : ∀ P ∈ parts, P.o = o) (hag : SigsAgree parts)
    (hres : ∀ (m : Nat) (P : Part), parts[m]? = some P → ∀ sg ∈ P.out.imports,
      ∃ e ∈ availOf [] (parts.take m), e.name = sg.name) :
    Run (x64Tgt o) o (srcsOf parts) (outsOf parts) (pssOf parts) := by
  have get3 : ∀ {m : Nat} {s : Src} {out : Mod.Out}, (srcsOf parts)[m]? = some s →
      (outsOf parts)[m]? = some out → ∃ P, parts[m]? = some P ∧ P.s = s ∧ P.out = out := by
    intro m s out hs ho
    obtain ⟨P, hP, rfl⟩ := map_get hs
    obtain ⟨P', hP', rfl⟩ := map_get ho
    rw [hP] at hP'; cases hP'
    exact ⟨P, hP, rfl, rfl⟩
  refine ⟨⟨by simp, fun m s out hs hou => ?_⟩, by simp, fun m s out ps hs hou hp => ?_,
    fun m s out g sg hs hou hg => ?_⟩
  · obtain ⟨P, hP, rfl, rfl⟩ := get3 hs hou
    exact Part.outs_names (C P (List.mem_of_getElem? hP))
  · obtain ⟨P, hP, rfl, rfl⟩ := get3 hs hou
    obtain ⟨P', hP', rfl⟩ := map_get hp
    rw [hP] at hP'; cases hP'
    have h := (C P (List.mem_of_getElem? hP)).run
    rwa [ho P (List.mem_of_getElem? hP)] at h
  · obtain ⟨P, hP, rfl, rfl⟩ := get3 hs hou
    exact parts_imports C hag hres hP hg

/-- The modules compiled one at a time are the modules of their own run. -/
theorem partsOf_self (parts : List Part) :
    PartsOf (srcsOf parts) (outsOf parts) (pssOf parts) parts :=
  ⟨by simp, fun m P hP => by simp [hP]⟩

/-- Compiled modules each of whose signatures names an export of a module before it resolve in
link order. -/
theorem resolves_of_get : ∀ (avail : List Export) (ps : List Part),
    (∀ (m : Nat) (P : Part), ps[m]? = some P → ∀ sg ∈ P.out.imports,
      ∃ e ∈ availOf avail (ps.take m), e.name = sg.name) → Resolves avail ps
  | _, [], _ => trivial
  | _, P :: ps, h => ⟨h 0 P rfl, resolves_of_get _ ps fun m P' hP' => h (m + 1) P' hP'⟩

/-- In compiled modules that resolve in link order, each signature of a module names an export of a
module before it. -/
theorem Resolves.get : ∀ {avail : List Export} {ps : List Part}, Resolves avail ps →
    ∀ (m : Nat) (P : Part), ps[m]? = some P → ∀ sg ∈ P.out.imports,
      ∃ e ∈ availOf avail (ps.take m), e.name = sg.name
  | _, [], _, _, _, h => by simp at h
  | _, _ :: _, ⟨hi, _⟩, 0, _, h => by cases h; exact hi
  | _, _ :: _, ⟨_, hr⟩, m + 1, P, h => Resolves.get hr m P h

/-- Every module but the last of a link of modules compiled one at a time meets `LinkMod.Ok`, when
the modules are compiled under one set of options, their signatures agree, each import names an
export of a module before it, and every module but the last holds no entry function and has open
calls that return. -/
theorem linkMods_ok {parts : List Part} {o : Compile.Options} (C : ∀ P ∈ parts, P.Compiled)
    (ho : ∀ P ∈ parts, P.o = o) (hag : SigsAgree parts)
    (hres : ∀ (m : Nat) (P : Part), parts[m]? = some P → ∀ sg ∈ P.out.imports,
      ∃ e ∈ availOf [] (parts.take m), e.name = sg.name)
    (ht : ∀ (m : Nat) (P : Part), parts[m]? = some P → m + 1 < parts.length → P.s.top = none)
    (hret : ∀ (m : Nat) (P : Part), parts[m]? = some P → m + 1 < parts.length →
      ∀ imps, P.Returns imps) :
    ∀ m x, (linkMods parts)[m]? = some x → m + 1 < (linkMods parts).length → x.Ok := by
  intro m x hx hlast
  rw [linkMods_get] at hx
  obtain ⟨P, hP, rfl⟩ := Option.map_eq_some_iff.1 hx
  have hlen : (linkMods parts).length = parts.length := by simp [linkMods]
  rw [hlen] at hlast
  have hPm := List.mem_of_getElem? hP
  -- the modules before `m`
  have hsub : ∀ Q ∈ parts.take m, ∃ i, parts[i]? = some Q ∧ i < m := by
    intro Q hQ
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hQ
    have him : i < m := by
      have := (List.getElem?_eq_some_iff.1 hi).1
      simp at this; omega
    exact ⟨i, by rwa [List.getElem?_take_of_lt him] at hi, him⟩
  have hav := availOf_expOf C ho hag [] (parts.take m)
    (fun Q hQ => List.mem_of_mem_take hQ)
    (fun Q hQ => by obtain ⟨i, hi, him⟩ := hsub Q hQ; exact ht i Q hi (by omega))
    (fun Q hQ => by obtain ⟨i, hi, him⟩ := hsub Q hQ; exact hret i Q hi (by omega))
    (by simp)
    (resolves_of_get [] _ fun i Q hQ => by
      have hi : i < m := by
        have := (List.getElem?_eq_some_iff.1 hQ).1
        simp at this; omega
      rw [List.getElem?_take_of_lt hi] at hQ
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hi)]
      exact hres i Q hQ)
  refine ⟨C P hPm, ht m P hP hlast, by simp, fun g e he => ?_, hret m P hP hlast _⟩
  simp only [List.getElem?_map, Option.map_eq_some_iff] at he
  obtain ⟨sg, hsg, rfl⟩ := he
  obtain ⟨hmem, hn⟩ := resolve_mem (hres m P hP sg (List.mem_of_getElem? hsg))
  exact impShape_of_expOf C ho hag hPm hsg (hav _ hmem) hn

/-- A name that the map of a list of pairs inserted into `m` holds comes from the list or from
`m`. -/
theorem foldl_insert_mem {β : Type} : ∀ (l : List (String × β)) (m : Std.HashMap String β)
    (k : String) (v : β), (l.foldl (fun m (p : String × β) => m.insert p.1 p.2) m)[k]? = some v →
      (k, v) ∈ l ∨ m[k]? = some v
  | [], _, _, _, h => .inr h
  | (k', v') :: l, m, k, v, h => by
    rcases foldl_insert_mem l _ k v h with h | h
    · exact .inl (List.mem_cons_of_mem _ h)
    · rw [Std.HashMap.getElem?_insert] at h
      split at h
      · cases h; left; simp_all
      · exact .inr h

/-- The largest site of a form grows with the needs of its callees. -/
theorem sitesMax_mono {val val' : String → Nat} (h : ∀ n, val n ≤ val' n) :
    ∀ (l : List (Nat × String)) (b : Nat), MemForm.sitesMax val l b ≤ MemForm.sitesMax val' l b
  | [], _ => Nat.le_refl _
  | (o, n) :: l, b => by
    simp only [MemForm.sitesMax]
    have := sitesMax_mono h l b
    have := h n
    omega

/-- The data region's size that a form gives grows with the map of memory needs it reads, when
every need of the first map is in the second. -/
theorem regionOf_mono {m m' : Std.HashMap String Nat} (f : MemForm)
    (h : ∀ (n : String) (v : Nat), m[n]? = some v → m'[n]? = some v) : regionOf m f ≤ regionOf m' f := by
  unfold regionOf MemForm.eval
  refine sitesMax_mono (fun n => ?_) _ _
  simp only [Std.HashMap.getD_eq_getD_getElem?]
  cases hn : m[n]? with
  | none => simp
  | some v => simp [h n v hn]

/-- The data region's size that the entry function of the last module computes from its form, with
the memory needs of its imports and its own functions, is at most the size that the program the
modules make together gives its data region, when the modules' exported names are distinct. Each
need the entry module reads is the need of the same function among all the modules, and the link
reads every function's need. -/
theorem Part.topMem_le {parts : List Part} {o : Compile.Options}
    (R : Run (x64Tgt o) o (srcsOf parts) (outsOf parts) (pssOf parts))
    (hnd : (((outsOf parts).flatMap (·.exports)).map (·.name)).Nodup) {T : Part}
    (hlast : parts.getLast? = some T) (htop : T.s.top.isSome = true) :
    T.topMem ≤ (linkProg (srcsOf parts) (pssOf parts)).mem := by
  obtain ⟨⟨st, fr, f⟩, hf⟩ := Option.isSome_iff_exists.1 htop
  have hT : parts[parts.length - 1]? = some T := by rw [← List.getLast?_eq_getElem?]; exact hlast
  have hTs : (srcsOf parts)[parts.length - 1]? = some T.s := by simp [hT]
  have hTo : (outsOf parts)[parts.length - 1]? = some T.out := by simp [hT]
  have hTp : (pssOf parts)[parts.length - 1]? = some T.ps := by simp [hT]
  have M := R.run _ _ _ _ hTs hTo hTp
  -- the entry's need
  have h1 : T.topMem = regionOf (mapOfList (T.out.imports.map (fun sg => (sg.name, sg.memNeed)) ++
      T.s.memList)) f := by
    simp [Part.topMem, baseViewOf, Src.baseMems, hf]
    omega
  -- the link's need
  have hform : ((srcsOf parts).flatMap fun s => (s.top.map (·.2.2)).toList).getLast? = some f := by
    obtain ⟨ys, hp⟩ := List.getLast?_eq_some_iff.1 hlast
    rw [hp]
    simp [hf]
  have h2 : (linkProg (srcsOf parts) (pssOf parts)).mem = regionOf (memsOf (outsOf parts)) f := by
    simp only [linkProg, combined, hform, R.memsOf_eq]
  rw [h1, h2]
  refine regionOf_mono f fun n v hv => ?_
  have hL : ((((outsOf parts).flatMap (·.exports)).map fun s => (s.name, s.memNeed)).map (·.1)).Nodup := by
    rw [List.map_map]; exact hnd
  refine mapOfList_get hL ?_
  have hall : ∀ sg ∈ T.out.exports, sg ∈ (outsOf parts).flatMap (·.exports) := fun sg hsg =>
    List.mem_flatMap.2 ⟨T.out, List.mem_of_getElem? hTo, hsg⟩
  rcases foldl_insert_mem _ {} n v hv with hm | hm
  · rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨sg, hsg, he⟩ := List.mem_map.1 hm
      cases he
      obtain ⟨g, hg⟩ := List.mem_iff_getElem?.1 hsg
      exact List.mem_map.2 ⟨sg, List.mem_of_getElem? (R.imports _ _ _ g sg hTs hTo hg).2, rfl⟩
    · have L := (PassFacts.of M.passes).lengths
      rw [Src.memList, ← expsOf_mems (base := T.out.imports.length) (ps := T.ps)
        (N := T.ps.pot.get) L.2.1 L.2.2.1 T.s.mems_length, ← M.exports] at hm
      obtain ⟨sg, hsg, he⟩ := List.mem_map.1 hm
      exact List.mem_map.2 ⟨sg, hall sg hsg, he⟩
  · simp at hm

/-- The open run of the entry function of the module `T` that holds it, with a data region of
`Q`'s size at `Q`'s base `D`, follows `Q`'s closed run from the entry function's number, it never
gets stuck when that closed run never does, and each of its states runs a function of the view
that `Q` holds renumbered. Every module before `T` meets `LinkMod.Ok`, `T`
imports contracts that can stand for its signatures, and the data region's size that `T`'s entry
function computes from its form lies within `Q`'s region. The base check of `T` then places every
import call of the run inside `Q`'s region, so `Layout.entry_answers` answers it. -/
theorem Layout.entry_open {ms : List LinkMod} {Q : Lin.Prog} {π : Nat → Nat → Nat}
    (L : Layout ms Q π) {k : Nat}
    (hk : ∀ (m : Nat) (P : Part) (imps : List Export), ms[m]? = some (P, imps) → P.k = k)
    (hok : ∀ m x, ms[m]? = some x → m + 1 < ms.length → x.Ok) {D : UInt64}
    (hD : D.toNat + Q.mem < 2 ^ 64) {t : Nat} {T : Part} {imps : List Export}
    (ht : ms[t]? = some (T, imps)) (M : ModRun (x64Tgt T.o) T.o T.s T.out T.ps)
    (htop : T.s.top.isSome = true) (hI : imps.length = T.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape T.k (Compile.x64C T.o) T.out g e)
    (hTm : T.topMem ≤ Q.mem) (ω : Oracle) (f : Flat.Frame) (h : Flat.Heap) (w : World) :
    Follows Millipede.X64.κ D (T.viewM Q.mem) (imps.map (Export.imp T.k)) D Q (π t) ω
        (linEntry (T.base + T.s.fns.length) f h w) ∧
      ((Lin.sem Millipede.X64.κ D Q).NeverStuck ω (linEntry (π t (T.base + T.s.fns.length)) f h w) →
        (osem Millipede.X64.κ D (T.viewM Q.mem) (imps.map (Export.imp T.k))).NeverStuck ω
          (linEntry (T.base + T.s.fns.length) f h w)) ∧
      ∀ n s, (osem Millipede.X64.κ D (T.viewM Q.mem) (imps.map (Export.imp T.k))).run ω
        (linEntry (T.base + T.s.fns.length) f h w) n = some s →
        ∃ fn m, (T.viewM Q.mem).funs[s.fn]? = some fn ∧ Q.funs[π t s.fn]? = some (fn.renN (π t) m) := by
  have G := L.glued ht hI (M := Q.mem) (B := D) (D := D) (Nat.le_refl _) (Nat.le_refl _) (.inl rfl)
  have HV := L.entry_answers hk hok ht hI (M := Q.mem) (g := T.base + T.s.fns.length) (ω := ω)
    (f := f) (h := h) (w := w)
    (fun _ _ _ _ _ _ _ hy hf hc he => by
      have := Part.entryInRegion M htop hI hshape (by omega) Q.mem hy hf hc he
      unfold Export.InRegion at this ⊢
      omega) hD
  have hlen : (imps.map (Export.imp T.k)).length ≤ T.base + T.s.fns.length := by
    simp [hI]
  have hd := Part.callsDown M (I := imps.map (Export.imp T.k)) (by simp [hI]) Q.mem
  -- the entry function is the view's function after the imports and the module's own functions
  have hgl : T.base + T.s.fns.length < (T.viewM Q.mem).funs.length := by
    obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.1 htop
    have hfn : (T.viewM Q.mem).funs[T.base + T.s.fns.length]? = T.ps.p[T.s.fns.length]? :=
      viewP_own T.out T.ps _
    have hl : T.s.fns.length < T.ps.p.length := by
      rw [(PassFacts.of M.passes).lengths.2.2.1]; simp [Src.lin, htp]
    exact (List.getElem?_eq_some_iff.1 (hfn.trans (List.getElem?_eq_getElem hl))).1
  exact ⟨G.follows hlen HV, G.neverStuck rfl hd hlen hgl HV,
    fun _ _ hn => G.orun_funs hd hlen hgl hn⟩

end Millipede.Comp.X64
