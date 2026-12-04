module

public import Millipede.Link.LinkFacts

@[expose] public section

/-!
# The link of modules that each meet their contracts wherever the link places them

A module whose exports may take references cannot give its exports' contracts through `ImpShape`,
which describes word-only exports. Its compile gives instead `ModulePlaced`: wherever a link places
the module, with its own functions at distinct addresses and its imports meeting their contracts
by runs that execute none of its code and none of a set `avoid` of other code, each of its exports
meets its contract by a run that executes none of `avoid`. `link_placedI` takes this along the link
order, and `LinkFacts.soundI` concludes the soundness of the linked file from it, for modules that
are compiled (`Part.CompiledI`) but whose library exports need not take only words.

## Theorem map

- `Part.modulePlaced`: a compiled module whose exports take only words and whose imports can stand
  for its signatures meets `ModulePlaced`, from `Part.exps_hold` and `Part.exps_quiet`.
- `PlacedAlong.of_get`: `PlacedAlong` from each module's `ModulePlaced` at its place in the order.
- `link_placedI`: in link order, every contract available after the modules meets its contract and
  runs outside the code of the modules after them, from `ModulePlaced` of each module.
- `LinkFacts.soundI`: the linked file is sound for `p` when the entry module runs `p` in every link
  that places it, from `link_placedI` and the linker's start (`Sel.link_start`).
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- Compiled module `P` with imports `imps` meets its contracts wherever a link places it (proof-only).
Under every symbol assignment, every context that keeps its code loaded through stores and narrowing,
and every set `avoid` of code addresses outside `P`'s own code, when `P`'s own functions sit at distinct
addresses and each import meets its contract by a run that executes no address of `avoid` and none of
`P`'s own code, each export meets its contract by a run that executes no address of `avoid`. -/
def ModulePlaced (P : Part) (imps : List Export) : Prop :=
  ∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop) (avoid : UInt64 → Bool), Stable Ctx →
    Restricts Ctx → (∀ m, Ctx m → P.asm.Loaded symTab m ∧ m.WxorX) →
    Sel.OwnDistinct (viewP P.out P.passes) P.selProg (P.symAt symTab) →
    (∀ x, P.site symTab x = true → avoid x = false) →
    (∀ e ∈ imps, Holds symTab Ctx e ∧
      QuietHolds symTab Ctx (fun t => avoid t.regs.rip || P.site symTab t.regs.rip) e) →
    ∀ e ∈ (moduleOf P imps).exps,
      Holds symTab Ctx e ∧ QuietHolds symTab Ctx (fun t => avoid t.regs.rip) e

/-- A compiled module without the entry function, whose imports can stand for the signatures it was
compiled against, meets its contracts wherever a link places it. Its exports hold by `Part.exps_hold`,
whose placement asks the imports to run outside the module's own code, and they run outside `avoid` by
`Part.exps_quiet`. -/
theorem Part.modulePlaced {P : Part} (C : P.Compiled) (ht : P.s.top = none) {imps : List Export}
    (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e) :
    ModulePlaced P imps := by
  intro symTab Ctx avoid hst hre hl hdist hown himps
  have hpl : P.Placed imps symTab Ctx :=
    { distinct := hdist
      quiet := fun e he => (himps e he).2.mono fun t h => by simp [Part.site, h] }
  have hh := Part.exps_hold (Part.abi C ht imps hI hshape) C.ar hst hre hl (fun e he => (himps e he).1) hpl
  have hq := Part.exps_quiet avoid C.run C.sel ht C.cg C.live C.ar hI hshape hst hre hl hdist hown
    (fun e he => (himps e he).2)
  exact fun e he => ⟨hh e he, hq e he⟩

/-- Each of the compiled modules `ps`, in link order after the contracts `avail`, meets its contracts
wherever it is placed with the imports that the link resolves for it (proof-only). -/
def PlacedAlong : List Export → List Part → Prop
  | _, [] => True
  | avail, P :: ps => ModulePlaced P (P.out.imports.map (resolve avail)) ∧
      PlacedAlong (avail ++ (moduleOf P (P.out.imports.map (resolve avail))).exps) ps

/-- `PlacedAlong` holds when each module meets `ModulePlaced` with the imports resolved among the
contracts available before it. -/
theorem PlacedAlong.of_get : ∀ (avail : List Export) (ps : List Part),
    (∀ (m : Nat) (P : Part), ps[m]? = some P →
      ModulePlaced P (P.out.imports.map (resolve (availOf avail (ps.take m))))) → PlacedAlong avail ps
  | _, [], _ => trivial
  | _, P :: ps, h => ⟨h 0 P rfl, PlacedAlong.of_get _ ps fun m P' hP' => h (m + 1) P' hP'⟩

/-- In link order, the contracts available after the modules `ps` meet their contracts and run
outside the code of the modules `later`, when those available before do and run outside the code of
`ps` and `later`, each module of `ps` meets `ModulePlaced` with its resolved imports, the modules'
own functions sit at distinct addresses and the modules' own code lies apart. At module `P`, its
imports are among the contracts available, which run outside `P`'s code and the code after it, so
`ModulePlaced` gives `P`'s exports runs outside the code after `P`. -/
theorem link_placedI {symTab : String → Option UInt64} {Ctx : Memory → Prop} (hst : Stable Ctx)
    (hre : Restricts Ctx) (later : List Part) :
    ∀ (avail : List Export) (ps : List Part), PlacedAlong avail ps → Resolves avail ps →
      (∀ m, Ctx m → ∀ P ∈ ps, P.asm.Loaded symTab m ∧ m.WxorX) →
      (∀ P ∈ ps, Sel.OwnDistinct (viewP P.out P.passes) P.selProg (P.symAt symTab)) →
      (ps ++ later).Pairwise (fun P Q => ∀ x, P.site symTab x = true → Q.site symTab x = false) →
      (∀ e ∈ avail, Holds symTab Ctx e ∧
        QuietHolds symTab Ctx (fun t => sitesOf symTab (ps ++ later) t.regs.rip) e) →
      ∀ e ∈ availOf avail ps, Holds symTab Ctx e ∧
        QuietHolds symTab Ctx (fun t => sitesOf symTab later t.regs.rip) e
  | _, [], _, _, _, _, _, hav => by simpa [availOf] using hav
  | avail, P :: ps, ⟨hP, hpa⟩, ⟨hi, hr⟩, hl, hdist, hsep, hav => by
    have hsep' := List.pairwise_cons.1 hsep
    -- `P`'s code lies outside that of every later module
    have hout : ∀ x, P.site symTab x = true → sitesOf symTab (ps ++ later) x = false := by
      intro x h
      simp only [sitesOf, List.any_eq_false]
      intro Q hQ hQx
      simp [hsep'.1 Q hQ x h] at hQx
    let imps := P.out.imports.map (resolve avail)
    have himps : ∀ e ∈ imps, e ∈ avail := fun e he => by
      simp only [imps, List.mem_map] at he
      obtain ⟨sg, hsg, rfl⟩ := he; exact (resolve_mem (hi sg hsg)).1
    -- the exports of `P` meet their contracts and run outside the code of the later modules
    have hexp := hP symTab Ctx (sitesOf symTab (ps ++ later)) hst hre
      (fun m h => hl m h P List.mem_cons_self) (hdist P List.mem_cons_self) hout
      fun e he => ⟨(hav e (himps e he)).1, (hav e (himps e he)).2.mono fun t h => by
        simp only [sitesOf, Part.site, List.cons_append, List.any_cons, Bool.or_eq_true] at h ⊢
        exact h.symm⟩
    -- the modules after `P`, with `P`'s exports available
    refine link_placedI hst hre later _ ps hpa hr (fun m h Q hQ => hl m h Q (List.mem_cons_of_mem _ hQ))
      (fun Q hQ => hdist Q (List.mem_cons_of_mem _ hQ)) hsep'.2 fun e he => ?_
    rcases List.mem_append.1 he with he | he
    · refine ⟨(hav e he).1, (hav e he).2.mono fun t h => ?_⟩
      simp only [sitesOf, List.any_eq_true] at h ⊢
      obtain ⟨Q, hQ, hQx⟩ := h; exact ⟨Q, List.mem_cons_of_mem _ hQ, hQx⟩
    · exact hexp e he

/-- Modules `ps` without the entry function and a last module `T` that holds it, compiled and
linked with the facts `LinkFacts`, give a file sound for `p` when each module of `ps` meets its
contracts wherever it is placed (`PlacedAlong`) and `T` runs `p` in every link that places it
(`EntryPlacedSound`). This is `LinkFacts.sound` for modules whose exports may take references. The
link places each module's own functions at distinct addresses (`Part.ownDistinct`) and the modules'
code apart (`link_sites_sep`), so `link_placedI` gives every contract available after `ps`, which
runs outside `T`'s code; the start of the linked file is the start of `T`. -/
theorem LinkFacts.soundI {p : Program} {ps : List Part} {T : Part} {o : Compile.Options}
    {A : Asm.Prog Millipede.X64.arch} {objs : List Obj} {entry : String} {sz : Nat} {img : Image}
    {bs : List UInt8} (F : LinkFacts ps T o A objs entry sz img bs) (C : ∀ P ∈ T :: ps, P.CompiledI)
    (hpa : PlacedAlong [] ps) (hent : EntryPlacedSound p T (topImps ps T) entry sz) :
    SoundFor x64Linux p bs := by
  let symTab := linkSyms objs entry sz
  let Ctx : Memory → Prop := fun m => A.Loaded symTab m ∧ m.WxorX
  have hnd := F.namesNodup
  have sub : ∀ P ∈ ps ++ [T], P ∈ T :: ps := fun P h => mem_snoc.1 h
  have hE : topModule ps T ∈ modulesOf [] ps ++ [topModule ps T] := by simp
  -- the modules of `ps` and the entry module hold their code where `A` does
  have hpart : ∀ P ∈ ps ++ [T], ∃ M ∈ modulesOf [] ps ++ [topModule ps T], M.asm = P.asm := fun P hP => by
    rcases List.mem_append.1 hP with hP | hP
    · obtain ⟨N, hN, h⟩ := asm_mem_modulesOf [] ps P hP
      exact ⟨N, List.mem_append_left _ hN, h⟩
    · exact ⟨_, hE, by rw [List.mem_singleton.1 hP]; rfl⟩
  have hfuns : ∀ P ∈ ps ++ [T], ∀ f ∈ P.asm.funs, ∀ a, symTab f.name = some a → f ∈ A.funs :=
    fun P hP => by obtain ⟨M, hM, h⟩ := hpart P hP; rw [← h]; exact F.funs M hM
  have hl : ∀ m, Ctx m → ∀ P ∈ ps, P.asm.Loaded symTab m ∧ m.WxorX := fun m h P hP => by
    obtain ⟨M, hM, hMP⟩ := hpart P (List.mem_append_left _ hP)
    exact ⟨loaded_sub h.1 (hfuns P (List.mem_append_left _ hP)) (hMP ▸ F.data M hM), h.2⟩
  -- the link places each module's own functions at distinct addresses
  have hdist : ∀ P ∈ ps ++ [T], Sel.OwnDistinct (viewP P.out P.passes) P.selProg (P.symAt symTab) :=
    fun P hP => Part.ownDistinct (C P (sub P hP))
      (nodup_of_mem_flatMap (f := fun P => P.out.exports.map (·.name)) hnd hP)
      fun f hf g hg hne hfs hgs a b ha hb =>
        Asm.link_fn_addr_ne Millipede.X64.asmLaws F.objects F.link (hfuns P hP f hf a ha)
          (hfuns P hP g hg b hb) hne hfs hgs ha hb
  -- every contract available after `ps` holds and runs outside `T`'s code
  have hall := link_placedI (stable_loaded A symTab) (restricts_loaded A symTab) [T] [] ps hpa F.resolves
    hl (fun P hP => hdist P (List.mem_append_left _ hP))
    (link_sites_sep F.objects F.link (ps ++ [T]) (fun P hP => C P (sub P hP)) hfuns hnd) (by simp)
  have himps : ∀ e ∈ topImps ps T, e ∈ availOf [] ps := fun e he => by
    simp only [topImps, List.mem_map] at he
    obtain ⟨sg, hsg, rfl⟩ := he
    exact (resolve_mem (F.topResolves sg hsg)).1
  -- the linker's start, as in `link_sound_entry`
  have st := Sel.link_start Millipede.X64.asmLaws F.objects F.link Millipede.X64.linux rfl rfl
    (by show 3 ≤ 12; decide) (by show (0x7ffffffff000 : UInt64).toNat ≤ 2 ^ 47; decide)
  have hfT := F.funs _ hE
  have hdT : ∀ f ∈ (entryModule T (topImps ps T)).asm.funs, ∀ g ∈ (entryModule T (topImps ps T)).asm.funs,
      f.name ≠ g.name → 0 < Asm.seqSize Millipede.X64.arch f.code → 0 < Asm.seqSize Millipede.X64.arch g.code →
      ∀ a b, linkSyms objs entry sz f.name = some a → linkSyms objs entry sz g.name = some b → a ≠ b :=
    fun f hf g hg hne hfs hgs a b ha hb => Asm.link_fn_addr_ne Millipede.X64.asmLaws F.objects F.link
      (hfT f hf a ha) (hfT g hg b hb) hne hfs hgs ha hb
  have hpl : T.Placed (topImps ps T) symTab Ctx :=
    { distinct := hdist T (by simp)
      quiet := fun e he => (hall e (himps e he)).2.mono fun t h => by simpa [sitesOf, Part.site] using h }
  obtain ⟨f, hf, hfn⟩ := F.entryFn
  refine ⟨_, (Elf.x64Linux_laws Millipede.X64.linux).load_write img _ F.write, fun oracle => ?_⟩
  refine hent _ _ (stable_loaded A _) (fun m h => ⟨loaded_sub h.1 hfT (F.data _ hE), h.2⟩)
    (fun e he => (hall e (himps e he)).1) hpl _ ⟨st.loaded, st.wx⟩
    ⟨st.world, ⟨img.entry, ?_, rfl⟩,
      ⟨_, _, st.region, st.zero, st.top, st.size, fun b hb => st.below b (LinkFacts.bss b hb)⟩,
      fun b hb => st.bss b (LinkFacts.bss b hb), hdT⟩ oracle
  rw [← hfn]; exact st.entry f hf hfn

end Millipede.Comp.X64
