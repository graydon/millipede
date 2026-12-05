module

public import Millipede.Link.HeadlineI
public import Millipede.Link.ModBuild

@[expose] public section

/-!
# The machine half of the link of modules compiled by interface

`linkComposeI` proves `LinkComposeI.Statement`: modules compiled one at a time by a body-free build,
each a compiled part with `ModuleSimI` (`BuildISim.Statement`), linked by `Mod.linkImage` and
written as an ELF file, give bytes sound for a program that the last module's root is at a meaning
of the link. Each module imports, for each signature it was compiled against, the export of that
name among the modules before it (`resolve`). At a meaning of the link each such import is the
export that the import's interface resolves to, because the exported names of a link are distinct,
so it meets the interface and has the shape of the signature the importer recorded, which is the
exporter's because the link's signatures of a function agree. `ModuleSimI` of each module then gives
that its exports meet their contracts wherever they are placed and realize their meanings. The root module runs the program
by `RootRuns`, and `LinkFacts.soundI` concludes. `modulesI_sound` is the headline at the link's
meaning `linkSems`.

## Theorem map

- `exps_mem_availOf`: the exports of a module are available to every later module.
- `availOf_unique`: two contracts available in a link with the same name are equal, from the
  distinct exported names (`idx_of_name`) and the places of the modules' functions.
- `linkComposeI`: from `ImpsIface.of_allOf`, `MeansExport.realizes` and `SigsAgree` by strong
  induction in link order, `PlacedAlong.of_get`, `SnocLink.openBound_le` and `LinkFacts.soundI`.
- `modulesI_sound`: the headline, from `linkComposeI`, `linkSems_meaning`, `linkSems_meets` and
  `linkSems_extends`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- The exports of module `j` of a link, with the imports it resolves, are available to every
module after it. -/
theorem exps_mem_availOf {parts : List Part} {j : Nat} {P : Part} (hP : parts[j]? = some P) {e : Export}
    (he : e ∈ (moduleOf P (P.out.imports.map (resolve (availOf [] (parts.take j))))).exps) :
    ∀ i, j < i → e ∈ availOf [] (parts.take i)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | i + 1, h => by
    rw [List.take_add_one]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · cases hm : parts[i]? with
      | none => rw [Option.toList_none, List.append_nil]; exact exps_mem_availOf hP he i h
      | some Q =>
        rw [Option.toList_some, availOf_append_one]
        exact List.mem_append_left _ (exps_mem_availOf hP he i h)
    · rw [hP, Option.toList_some, availOf_append_one]; exact List.mem_append_right _ he

/-- Two contracts available after the first `m` modules of a link with the same name are equal,
when the modules are those of a run of the module compiles whose exported names are distinct. Each
is an export of some module's function, whose name is the name of that function's signature at its
place in the link's list of exports; the two places hold the same name, so they are one place, and
the two exports are one function of one module. -/
theorem availOf_unique {parts : List Part} {o : Compile.Options}
    (R : Run (x64Tgt o) o (srcsOf parts) (outsOf parts) (pssOf parts))
    (hnd : (((outsOf parts).flatMap (·.exports)).map (·.name)).Nodup) (m : Nat) {e₁ e₂ : Export}
    (h₁ : e₁ ∈ availOf [] (parts.take m)) (h₂ : e₂ ∈ availOf [] (parts.take m)) (hn : e₁.name = e₂.name) :
    e₁ = e₂ := by
  obtain ⟨m₁, P₁, j₁, fn₁, -, hP₁, hj₁, -, rfl⟩ := availOf_take m e₁ h₁
  obtain ⟨m₂, P₂, j₂, fn₂, -, hP₂, hj₂, -, rfl⟩ := availOf_take m e₂ h₂
  have hs : ∀ {m' : Nat} {P : Part}, parts[m']? = some P → (srcsOf parts)[m']? = some P.s :=
    fun hP => by simp [srcsOf, hP]
  have hjl : ∀ {m' : Nat} {P : Part} {j : Nat} {fn : Lin.Fn}, parts[m']? = some P →
      P.passes.p[j]? = some fn → j < P.s.len := by
    intro m' P j fn hP hj
    exact R.lens_p _ P.s P.passes (hs hP) (by simp [pssOf, hP]) ▸ (List.getElem?_eq_some_iff.1 hj).1
  -- each export's name is its signature's, at its function's place in the link's list of exports
  have place : ∀ {m' : Nat} {P : Part} {j : Nat} {fn : Lin.Fn}, parts[m']? = some P →
      P.passes.p[j]? = some fn → ∃ sg, ((outsOf parts).flatMap (·.exports))[offAt Src.len (srcsOf parts) m' + j]? =
        some sg ∧ P.name j = sg.name := by
    intro m' P j fn hP hj
    have ho : (outsOf parts)[m']? = some P.out := by simp [outsOf, hP]
    obtain ⟨sg, hsg⟩ : ∃ sg, P.out.exports[j]? = some sg :=
      ⟨_, List.getElem?_eq_getElem (by rw [R.hOuts.len (hs hP) ho]; exact hjl hP hj)⟩
    refine ⟨sg, ?_, Part.name_eq hsg⟩
    rw [R.hOuts.off_eq, getElem?_flatMap (·.exports) (·.exports.length) (outsOf parts) (fun _ _ => rfl) m'
      P.out j ho (by rw [R.hOuts.len (hs hP) ho]; exact hjl hP hj), hsg]
  obtain ⟨sg₁, hG₁, hn₁⟩ := place hP₁ hj₁
  obtain ⟨sg₂, hG₂, hn₂⟩ := place hP₂ hj₂
  have hidx := idx_of_name hnd hG₁ hG₂ (by rw [← hn₁, ← hn₂]; exact hn)
  -- one place of the list of exports belongs to one function of one module
  have key : ∀ {a b : Nat} {x : Src}, (srcsOf parts)[a]? = some x → a < b →
      offAt Src.len (srcsOf parts) a + x.len ≤ offAt Src.len (srcsOf parts) b := fun ha hab => by
    rw [← offAt_succ Src.len ha]; exact offAt_mono _ _ hab
  have hl₁ := hjl hP₁ hj₁
  have hl₂ := hjl hP₂ hj₂
  rcases Nat.lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · have := key (hs hP₁) hlt; omega
  · rw [hP₁] at hP₂; cases hP₂
    obtain rfl : j₁ = j₂ := by omega
    rw [hj₁] at hj₂; cases hj₂
    rfl
  · have := key (hs hP₂) hgt; omega

/-- The machine half of the link of modules compiled by interface holds. The compiles give one
compiled part per module (`BuiltPartI`), and the link's checks give the linker's facts
(`LinkFacts.of_linkInOrder`) and the modules' run (`SnocLink.of`). By strong induction in link
order, each module's imports, resolved by name among the earlier modules' exports, meet their
interfaces at the link's meaning within their declared bounds: each interface means an earlier
export (`LinkMeaning`), whose body runs within the bounds its interface declares (`ExportIfaceOk`),
so that module's part realizes it within them (`ModuleSimI`, `MeansExport.realizes`), that
export is the one of its name available (`availOf_unique`), and it has the shape of the signature
the importer recorded, which is the exporter's (`SigsAgree`). Then every library module meets its contracts wherever it is
placed, the root module runs `p` by `RootRuns` within a stack that the link reserves
(`SnocLink.openBound_le`), and `LinkFacts.soundI` concludes. -/
theorem linkComposeI : LinkComposeI.Statement := by
  intro o build ms outs p img bs S hB hb hl hLM hmeet hext hroot himg hw
  -- one compiled part per module, from what each compile gives
  have key : ∀ i (hi : i < ms.length),
      ∃ P : Part, BuiltPartI o ms[i] (outs[i]'(hb.length ▸ hi)) P :=
    fun i hi => hB _ _ (hb.parts _ (List.getElem_mem hi)) (hb.noC _ (List.getElem_mem hi))
      (hb.built i ms[i] _ (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem _))
  let partOf : (i : Nat) → i < ms.length → Part := fun i hi => Classical.choose (key i hi)
  have hpart : ∀ i (hi : i < ms.length),
      BuiltPartI o ms[i] (outs[i]'(hb.length ▸ hi)) (partOf i hi) :=
    fun i hi => Classical.choose_spec (key i hi)
  let parts := List.ofFn fun i : Fin ms.length => partOf i i.2
  have hlen : parts.length = ms.length := by simp [parts]
  have hget : ∀ i (hi : i < ms.length), parts[i]? = some (partOf i hi) := fun i hi => by simp [parts, hi]
  have hout : outsOf parts = outs := by
    apply List.ext_getElem (by simp [parts, outsOf, hb.length])
    intro i h1 h2
    simp only [parts, outsOf, List.getElem_map, List.getElem_ofFn]
    exact (hpart i (by simpa [parts, outsOf] using h1)).out
  -- each module imports only signatures that a module before it exports
  have hbefore : ImportsBefore outs := by
    intro i out ho sg hsg
    have hi : i < ms.length := hb.length ▸ (List.getElem?_eq_some_iff.1 ho).1
    have hsg' : sg ∈ (outs[i]'(hb.length ▸ hi)).imports := by
      rw [(List.getElem?_eq_some_iff.1 ho).2]; exact hsg
    -- the import is one of the module's interfaces, which resolves to an export of an earlier module
    obtain ⟨x, hx, hxn⟩ := (hpart i hi).ifaced sg hsg'
    obtain ⟨j, hj, e, he, hR⟩ := hl.resolves i hi x hx
    obtain ⟨sg', hsg'', hn, -⟩ := (hpart j (Nat.lt_trans hj hi)).exported e he
    exact ⟨j, _, hj, List.getElem?_eq_getElem (by rw [hb.length]; omega), sg', hsg'', by
      rw [hn, hR.1.name, hxn]⟩
  -- the last module holds the root, and its part holds the entry function
  obtain ⟨i₀, hi₀, r, hlast, hr, hrootIs⟩ := hroot.last
  obtain ⟨ps, T, hpT⟩ : ∃ ps T, parts = ps ++ [T] := by
    rcases List.eq_nil_or_concat parts with h | ⟨ps, T, h⟩
    · have : parts.length = 0 := by rw [h]; rfl
      omega
    · exact ⟨ps, T, by simpa using h⟩
  have hps : ps.length = i₀ := by
    have := congrArg List.length hpT; simp only [List.length_append, List.length_singleton] at this; omega
  have hT : T = partOf i₀ hi₀ := by
    have h1 := hget i₀ hi₀
    have h2 : (ps ++ [T])[i₀]? = some T := by rw [← hps]; simp
    rw [hpT, h2] at h1; exact Option.some.inj h1
  subst hT
  have hmem : ∀ P ∈ parts, ∃ i hi, P = partOf i hi := fun P hP => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
    exact ⟨i, hlen ▸ hi, by simp [parts]⟩
  have C : ∀ P ∈ partOf i₀ hi₀ :: ps, P.CompiledI ∧ P.o = o := fun P hP => by
    obtain ⟨i, hi, rfl⟩ := hmem P (by rw [hpT]; exact mem_snoc.2 hP)
    exact ⟨(hpart i hi).compiled, (hpart i hi).opts⟩
  have htop : (partOf i₀ hi₀).s.top.isSome = true := by rw [(hpart i₀ hi₀).top, hr]; rfl
  -- the link's facts
  rw [← hout, hpT] at himg hbefore
  have hli := linkInOrder_of_linkImage hbefore himg
  have ht : ∀ P ∈ ps, P.s.top = none := fun P hP => by
    have hm := hasMain_init (ms := outsOf ps) (last := (partOf i₀ hi₀).out)
      (by rw [(C _ List.mem_cons_self).1.run.hasMain, htop])
      (by simpa [outsOf] using Mod.linkInOrder_main hli) P.out (List.mem_map_of_mem hP)
    rw [(C P (List.mem_cons_of_mem _ hP)).1.run.hasMain] at hm
    simpa using hm
  obtain ⟨objs, sz, L⟩ := LinkFacts.of_linkInOrder (fun P hP => (C P hP).1) ht htop hli hw
  have SL := SnocLink.of (fun P hP => (C P hP).1) L.options L.resolves L.topResolves L.sigsAgree L.exportsNodup
  have R : Run (x64Tgt o) o (srcsOf parts) (outsOf parts) (pssOf parts) := by rw [hpT]; exact SL.run
  have hnd : (((outsOf parts).flatMap (·.exports)).map (·.name)).Nodup := by rw [hpT]; exact L.exportsNodup
  have hres : ∀ (m : Nat) (P : Part), parts[m]? = some P → ∀ sg ∈ P.out.imports,
      ∃ e ∈ availOf [] (parts.take m), e.name = sg.name := by rw [hpT]; exact SL.resolves
  -- the imports of module `i`, resolved by name among the exports before it
  let impsAt : (i : Nat) → i < ms.length → List Export := fun i hi =>
    (partOf i hi).out.imports.map (resolve (availOf [] (parts.take i)))
  have hnames : ∀ i hi, (impsAt i hi).map (·.name) = (partOf i hi).out.imports.map (·.name) := by
    intro i hi
    simp only [impsAt, List.map_map]
    exact List.map_congr_left fun sg hsg => (resolve_mem (hres i _ (hget i hi) sg hsg)).2
  -- every part is one of the link's, and an import's recorded signature is its exporter's
  have hin : ∀ i (hi : i < ms.length), partOf i hi ∈ partOf i₀ hi₀ :: ps := fun i hi =>
    mem_snoc.1 (hpT ▸ List.mem_of_getElem? (hget i hi))
  have hrname : ∀ (av : List Export) (a b : Mod.Sig), a.name = b.name → resolve av a = resolve av b :=
    fun av a b h => by simp only [resolve, h]
  -- in link order, each module's imports meet their interfaces at the link's meaning, have the
  -- shapes of the signatures it recorded and only append events
  have himps : ∀ i (hi : i < ms.length),
      ImpsIface (partOf i hi).k (impsAt i hi) ms[i].imports (S i hi) ∧ ImpsShaped (partOf i hi) (impsAt i hi) ∧
        ImpsExtend ((impsAt i hi).map (Export.imp (partOf i hi).k) : ImpMap) := by
    intro i
    induction i using Nat.strongRecOn with
    | _ i ih =>
      intro hi
      -- each import means an earlier export, which the import resolves to
      have hxs : ∀ x ∈ ms[i].imports, ∀ f, (∃ j, ∃ hj : j < i,
          MeansExport x f (ms[j]'(Nat.lt_trans hj hi)) (S j (Nat.lt_trans hj hi))) →
          ∃ ex ∈ impsAt i hi, ex.name = x.decl.name ∧
            (∀ k, ImpIface k x f x.decl.callCost x.decl.stackCeil (ex.imp k)) ∧
            ∀ sg ∈ (partOf i hi).out.imports, sg.name = x.decl.name →
              ImpShapeI (partOf i hi).k (Compile.x64C (partOf i hi).o) sg ex := by
        intro x hx f ⟨j, hj, hM⟩
        have hj' : j < ms.length := Nat.lt_trans hj hi
        have hsim := (hpart j hj').sim (S j hj') (impsAt j hj') ⟨hmeet j hj', hext j hj', hnames j hj',
          (ih j hj hj').1, (ih j hj hj').2.1, (ih j hj hj').2.2⟩
        -- the exporter's exports run within their declared bounds, so they realize their meanings
        have hok := fun e he => hl.meets _ (List.getElem_mem hj') e he
        obtain ⟨ex, hex, hn, hk, sgE, hsgE, hsgEn, hsE⟩ :=
          hM.realizes fun e he => hsim.2.1 (hl.ownSafe _ (List.getElem_mem hj') _ (hmeet j hj')) e he
            (hok e he).cost (hok e he).stack
        -- the export is available to module `i`, and it is the one of its name there
        obtain ⟨sg, hsg, hsgn⟩ := (hpart i hi).names x hx
        have hsg' : sg ∈ (partOf i hi).out.imports := by rw [(hpart i hi).out]; exact hsg
        have hav : ex ∈ availOf [] (parts.take i) := exps_mem_availOf (hget j hj') hex i hj
        obtain ⟨hrm, hrn⟩ := resolve_mem (hres i _ (hget i hi) sg hsg')
        have heq : resolve (availOf [] (parts.take i)) sg = ex :=
          availOf_unique R hnd i hrm hav (by rw [hrn, hsgn, hn])
        refine ⟨ex, List.mem_map.2 ⟨sg, hsg', heq⟩, hn, hk, fun sg' hsg'' hn' => ?_⟩
        -- the signature module `i` recorded is the one the exporter exports, under the same options
        have hag := L.sigsAgree _ (hin i hi) _ (hin j hj') sg' hsg'' sgE hsgE (by rw [hsgEn, hn'])
        have ho : (partOf i hi).o = (partOf j hj').o := (hpart i hi).opts.trans (hpart j hj').opts.symm
        show ImpShapeI (Compile.x64K (partOf i hi).o) _ _ _; rw [ho]; exact hsE.ofAgree hag
      refine ⟨ImpsIface.of_allOf _ _ _ _ (FEnv.AllOf.mono_mem (fun x hx f hxf => ?_) (hLM i hi)), ?_, ?_⟩
      · obtain ⟨ex, hex, hn, hk, -⟩ := hxs x hx f hxf
        exact ⟨ex, hex, hn, hk _⟩
      · -- each machine import is the one its signature's interface resolves to
        intro e he sg hsg hn
        obtain ⟨x, hxm, hxn⟩ := (hpart i hi).ifaced sg (by rw [← (hpart i hi).out]; exact hsg)
        obtain ⟨f, hf⟩ := (hLM i hi).exists_of_mem x hxm
        obtain ⟨ex, hex, hexn, -, hs⟩ := hxs x hxm f hf
        obtain ⟨sg₀, hsg₀, rfl⟩ := List.mem_map.1 he
        obtain ⟨sg₁, hsg₁, rfl⟩ := List.mem_map.1 hex
        have h₀ := (resolve_mem (hres i _ (hget i hi) sg₀ hsg₀)).2
        have h₁ := (resolve_mem (hres i _ (hget i hi) sg₁ hsg₁)).2
        rw [hrname _ sg₀ sg₁ (by rw [← h₀, ← h₁, ← hn, hexn]; exact hxn.symm)]
        exact hs sg hsg hxn.symm
      · -- each machine import only appends events, as the export it resolves to does
        intro g im hg oracle vs h w hw hpre
        simp only [Imp.ofList_apply, List.getElem?_map, Option.map_eq_some_iff] at hg
        obtain ⟨e, he, rfl⟩ := hg
        obtain ⟨sg₀, hsg₀, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? he)
        obtain ⟨x, hxm, hxn⟩ := (hpart i hi).ifaced sg₀ (by rw [← (hpart i hi).out]; exact hsg₀)
        obtain ⟨f, hf⟩ := (hLM i hi).exists_of_mem x hxm
        obtain ⟨ex, hex, hexn, hk, -⟩ := hxs x hxm f hf
        obtain ⟨sg₁, hsg₁, rfl⟩ := List.mem_map.1 hex
        have h₁ := (resolve_mem (hres i _ (hget i hi) sg₁ hsg₁)).2
        rw [hrname _ sg₀ sg₁ (by rw [← h₁, hexn]; exact hxn.symm)] at hpre ⊢
        exact (hk _).events oracle vs h w hw hpre
  have hsimAt := fun i (hi : i < ms.length) =>
    (hpart i hi).sim (S i hi) (impsAt i hi) ⟨hmeet i hi, hext i hi, hnames i hi, (himps i hi).1, (himps i hi).2.1,
    (himps i hi).2.2⟩
  have htake : ∀ m ≤ ps.length, parts.take m = ps.take m := fun m hm => by
    rw [hpT, List.take_append_of_le_length hm]
  -- every library module meets its contracts wherever it is placed
  have hpa : PlacedAlong [] ps := PlacedAlong.of_get [] ps fun m P hP => by
    have hm : m < ps.length := (List.getElem?_eq_some_iff.1 hP).1
    have hmi : m < ms.length := by omega
    have hP' : parts[m]? = some P := by rw [hpT, List.getElem?_append_left hm]; exact hP
    rw [hget m hmi] at hP'; cases hP'
    rw [← htake m (Nat.le_of_lt hm)]
    exact (hsimAt m hmi).1 (ht _ (List.mem_of_getElem? hP))
  -- the root module runs `p` within the stack the link reserves
  have hroom := SL.openBound_le htop (by
    simpa using Run.linkRen_main SL.run (s := (partOf i₀ hi₀).s) (out := (partOf i₀ hi₀).out) (by simp) (by simp)
      ⟨(partOf i₀ hi₀).passes, by simp⟩ htop)
  have htop' : topImps ps (partOf i₀ hi₀) = impsAt i₀ hi₀ := by
    have hti : parts.take i₀ = ps := by rw [htake i₀ (by omega), ← hps]; exact List.take_length
    simp only [topImps, impsAt, hti]
  refine L.soundI (fun P hP => (C P hP).1) hpa ?_
  rw [htop']
  exact (hsimAt i₀ hi₀).2.2 r hr (hl.ownSafe _ (List.getElem_mem hi₀) _ (hmeet i₀ hi₀))
    (hrootIs S hLM hmeet).2 p _ sz (hrootIs S hLM hmeet).1 L.entryName
    (by rw [← htop']; exact Nat.le_trans hroom L.stack)

/-- Modules compiled one at a time by a body-free build, whose sources fit together and whose last
module holds a root that `p` is at the link's meaning, linked by `Mod.linkImage` and written as an
ELF file, give bytes sound for `p`. The link's meaning `linkSems` composes the modules in link order,
meets every module's imports' postconditions and only appends events (`linkSems_meets`,
`linkSems_meaning`, `linkSems_extends`), and the
machine half of the link (`linkComposeI`) and what each compile gives (`BuildISim.Statement`) do the
rest. -/
theorem modulesI_sound {o : Compile.Options}
    {build : ModSrcI → Except String Mod.Out} (hB : BuildISim.Statement o build)
    {ms : List ModSrcI} {outs : List Mod.Out} {p : Program} {img : Image} {bs : List UInt8}
    (hb : ModulesBuiltI build ms outs) (hroot : RootOfI ms p) (hl : LinkSrcI ms)
    (himg : Mod.linkImage (Mod.x64Tgt o) outs = .ok img) (hw : x64Linux.fmt.write img = .ok bs) :
    SoundFor x64Linux p bs :=
  linkComposeI o build ms outs p img bs (linkSems hl) hB hb hl (linkSems_meaning hl) (linkSems_meets hl)
    (linkSems_extends hl) hroot himg hw

end Millipede.Comp.X64
