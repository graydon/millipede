module

public import Millipede.Link.ModBuild
public import Millipede.Top.ModUnit
public import Millipede.Top.BuildOne
public import Millipede.Top.ModPlan

@[expose] public section

/-!
# Soundness of the module build

The module build compiles a program's module sources one at a time with `Mod.buildAll` and links
them with `Mod.link`, and `mpc --build` runs the same build on the units that `ModUnit.ofAll`
wrote. This file proves that the bytes either build gives are sound for the program, from the
build's success and from facts about the sources that `#mp_mod_srcs` proves or that the kernel
decides. A program compiled as one module by `Mod.buildOne` gets the same conclusion.

The facts about the sources are a `ProgramSources` bundle. The sources fit together as
`Mod.Resolved` says, the last of them holds the root program, the program is safe, and the
exported functions cross module boundaries as words (`LinkWords`). `ModSrc.wordsOk` is a check
of the last fact that the kernel decides for concrete sources whose functions are built.

Theorem map:
- `Mod.buildAll_built`: a successful `Mod.buildAll` compiled each module against the signatures of
  the outputs before it, which is the `built` field of `ModulesBuilt`.
- `Mod.link_ok`: a successful `Mod.link` linked an image and wrote it.
- `LinkWords.of_check`: `ModSrc.wordsOk` of built sources gives `LinkWords`, the canonical result
  types by `Mod.Built.canon`.
- `Mod.buildAll_sound`: the headline. Bytes that `Mod.buildAll` and `Mod.link` give for sources
  with `ProgramSources` and no C functions are sound for the program, by `modules_sound_words`
  with `ModulesBuilt` from `Mod.buildAll_built` and `RootOf` from the bundle.
- `ModUnit.ofAll_ok`, `ModUnit.buildAll_sound`: the same for the build of `mpc --build`, which is
  `Mod.buildAll` by `ModUnit.buildAll_eq`; a link that gives an image shows that no module calls a
  C function.
- `Mod.buildOne_sound`: the bytes of a program built as one module are sound for it, when the
  program is safe and its calls agree with the functions it calls.
- `Mod.buildOne_sound_lib`: the same for a library program with no premise on its calls, by
  `Compile.Lib.coh_coreDefs`. That lemma takes the library's coherence (`Compile.Lib.coh`) to the
  table `Mod.coreDefs p` through `Mod.coh_coreDefs`, which rests on `Mod.coreDefsFrom_sub` (each
  function that the table's walk collects is the library's function of its name, given
  `Exp.close_sitesIn` and `FLib.closure_sitesIn`) and on `Exp.coh_mono` (coherence moves to a table
  whose functions the coherent table finds).
-/

namespace Millipede

open Comp.X64

/-- Facts about the module sources `ms` of program `p` that the soundness of their build needs
(proof-only evidence). `#mp_mod_srcs` proves the first, the kernel decides the second, the
program's safety theorem gives the third and `LinkWords.of_check` the fourth. -/
structure ProgramSources (p : Program) (ms : List ModSrc) : Prop where
  /-- the sources fit together and only the last may hold a root program, which is `p` -/
  resolved : Mod.Resolved p ms
  /-- the last source holds a root program -/
  rootLast : (ms.getLast?.bind (·.root)).isSome = true
  /-- the root program's obligations hold -/
  safe : p.Safe
  /-- the exported functions cross module boundaries as words -/
  words : LinkWords ms

/-- The check that module `m`'s exports cross a module boundary as words: no export or interface
definition has a reference view, and each exported own function takes at most six parameters,
keeps each in a frame slot and returns a result in words of a type without padding. -/
def ModSrc.wordsOk (m : ModSrc) : Bool :=
  m.exports.all (fun n => (m.refOf n).isNone && match m.own.get? n with
    | some g => decide (g.params.length ≤ 6) && g.body.wordRet && g.ret.data.shape.padFree &&
        (List.range g.params.length).all g.body.wordParam
    | none => true) &&
  m.imports.all fun f => (m.refOf f.name).isNone

/-- Sources whose functions are built and that each pass `ModSrc.wordsOk` cross module boundaries
as words. A result type without padding of a built function is canonical (`Mod.Built.canon`). -/
theorem Comp.X64.LinkWords.of_check {ms : List ModSrc} (hb : Mod.Built ms) (hc : ms.all ModSrc.wordsOk = true) :
    LinkWords ms := by
  simp only [List.all_eq_true, ModSrc.wordsOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
  -- the fact about an exported own function `g` is the check at its name
  have hexp : ∀ m ∈ ms, ∀ g : FnDef, g.name ∈ m.exports → m.own.get? g.name = some g →
      m.refOf g.name = none ∧ g.params.length ≤ 6 ∧ g.body.wordRet = true ∧
        g.ret.data.shape.padFree = true ∧ ∀ j, j < g.params.length → g.body.wordParam j = true := by
    intro m hm g hn hg
    have h := (hc m hm).1 g.name hn
    simp only [hg, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    exact ⟨h.1, h.2.1.1.1, h.2.1.1.2, h.2.1.2, h.2.2⟩
  exact {
    exports := fun m hm g hn hg => by
      obtain ⟨h1, h2, h3, h4, -⟩ := hexp m hm g hn hg
      exact ⟨h1, h2, h3, hb.canon hm hg h4⟩
    slots := fun m hm g hn hg => (hexp m hm g hn hg).2.2.2.2
    imports := fun m hm f hf => (hc m hm).2 f hf
    noRefs := fun m hm n hn => ((hc m hm).1 n hn).1 }

/-! ## Coherence of the one-module table -/

/-- Evidence: every call site of term `e` that does not enter callee bodies carries the function
that table `T` finds under its name. -/
def Exp.SitesIn (T : FnTable) {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) : Prop :=
  ∀ f ∈ e.calls, T.get? f.name = some f

/-- A term closed under a closure that table `T` finds, and that called only by name, has each call
site in `T`, because closing turns each call by name into a call of the closure's member. -/
theorem Exp.close_sitesIn {T : FnTable} {fnSigs : List FSig} {K : Closure fnSigs} (hK : K.Found T)
    {varTypes : List Ty} {t : Ty} (e : Exp fnSigs varTypes t) (he : e.named = true) :
    (e.close K).SitesIn T := by
  induction e <;> simp only [Exp.named, Bool.and_eq_true, Bool.false_eq_true] at he <;>
    simp_all [Exp.SitesIn, Exp.close, Exp.calls, or_imp, hK _]

/-- Every body of the closure of a library whose bodies call only by name has each call site in a
table of distinct names that holds every function of the closure. -/
theorem FLib.closure_sitesIn {T : FnTable} (hT : T.Distinct) {fnSigs : List FSig} (L : FLib [] fnSigs)
    (hn : L.Named) (hsub : ∀ f ∈ L.closure.table, f ∈ T) :
    ∀ f ∈ L.closure.table, f.body.SitesIn T := by
  induction L with
  | nil => intro f hf; cases hf
  | cons L n s ρ b ih =>
    have hL : ∀ f ∈ L.closure.table, f ∈ T := fun f hf => hsub f (List.mem_cons_of_mem _ hf)
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · refine Exp.close_sitesIn (Closure.found_of_mem hT fun _ m => ?_) b hn.2
      rw [Closure.pull_name, Closure.pull_body]
      exact hL _ (Closure.mem_table _ _)
    · exact ih hn.1 hL f hf

/-- A term coherent with a coherent table `T` is coherent with every table `T'` whose functions
`T` finds under the same names. A site that `T'` finds is `T`'s function, and the body of a site
that `T'` does not find is coherent with `T` either way, so induction on the term applies. -/
theorem Exp.coh_mono {T T' : FnTable} (hT : T.Coh) (hsub : ∀ n f, T'.get? n = some f → T.get? n = some f)
    {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t) (he : e.Coh T) : e.Coh T' := by
  -- the body of a site that `T'` does not find is coherent with `T`
  have hbody : ∀ {name : String} {ps : List Ty} {r : Ty} {body : Exp [] ps r},
      (match T.get? name with | some f => f = ⟨name, ps, r, body⟩ | none => body.Coh T) →
      body.Coh T := by
    intro name ps r body h
    cases hg : T.get? name with
    | none => rw [hg] at h; exact h
    | some f => rw [hg] at h; subst h; exact hT _ _ hg
  -- a site that `T'` finds is the function that `T` finds
  have hsite : ∀ {name : String} {ps : List Ty} {r : Ty} {body : Exp [] ps r},
      (match T.get? name with | some f => f = ⟨name, ps, r, body⟩ | none => body.Coh T) →
      (body.Coh T → body.Coh T') →
      (match T'.get? name with | some f => f = ⟨name, ps, r, body⟩ | none => body.Coh T') := by
    intro name ps r body h ih
    cases hg : T'.get? name with
    | none => exact ih (hbody h)
    | some f => rw [hsub _ _ hg] at h; exact h
  induction e
  case callB ih => exact hsite he ih
  case callRefB ihb ihk => exact ⟨hsite he.1 ihb, ihk he.2⟩
  all_goals simp_all [Exp.Coh]

namespace Mod

/-- The walk `coreDefsFrom` takes each function from table `T` when `T` finds every site it
starts from and every call site of the bodies that `T` finds: a function in its result is the one
`T` finds under its name. -/
theorem coreDefsFrom_sub {T : FnTable} (hb : ∀ f, T.get? f.name = some f → f.body.SitesIn T) :
    ∀ (fuel : Nat) (found sites : List FnDef), (∀ g ∈ found ++ sites, T.get? g.name = some g) →
      ∀ g ∈ coreDefsFrom fuel found sites, T.get? g.name = some g
  | 0, found, sites, h => by
    simp only [coreDefsFrom]; exact fun g hg => h g (List.mem_append_left _ hg)
  | fuel + 1, found, [], h => by
    simp only [coreDefsFrom]; exact fun g hg => h g (List.mem_append_left _ hg)
  | fuel + 1, found, f :: sites, h => by
    simp only [coreDefsFrom]
    have hf : T.get? f.name = some f := h f (by simp)
    split
    · exact coreDefsFrom_sub hb fuel found sites fun g hg => h g (by simp_all [or_comm, or_left_comm])
    · refine coreDefsFrom_sub hb fuel (found ++ [f]) (sites ++ f.body.calls) fun g hg => ?_
      simp only [List.mem_append, List.mem_singleton] at hg
      rcases hg with (hg | rfl) | hg | hg
      · exact h g (by simp [hg])
      · exact hf
      · exact h g (by simp [hg])
      · exact hb f hf g hg

/-- A program coherent with a table `T` of distinct names, whose `init`, `step` and bodies of `T`
call only functions of `T`, is coherent with `coreDefs p`, the table that `buildOne` compiles,
because `coreDefs p` takes each of its functions from `T`. -/
theorem coh_coreDefs {p : Program} {T : FnTable} (hcoh : p.Coh T)
    (hb : ∀ f, T.get? f.name = some f → f.body.SitesIn T) (hi : p.init.SitesIn T)
    (hs : p.step.SitesIn T) : p.Coh (coreDefs p) := by
  -- a function that `coreDefs p` finds is in it, under its name, so `T` finds it
  have hsub : ∀ n f, (coreDefs p).get? n = some f → T.get? n = some f := by
    intro n f hf
    have hm := List.mem_of_find?_eq_some hf
    have hn : f.name = n := by simpa using List.find?_some hf
    subst hn
    exact coreDefsFrom_sub hb _ [] _ (fun g hg => by
      simp only [List.nil_append, List.mem_append] at hg
      rcases hg with hg | hg
      · exact hi g hg
      · exact hs g hg) f hm
  exact ⟨fun n f hf => Exp.coh_mono hcoh.1 hsub _ (hcoh.1 n f (hsub n f hf)),
    Exp.coh_mono hcoh.1 hsub _ hcoh.2.1, Exp.coh_mono hcoh.1 hsub _ hcoh.2.2⟩

end Mod

/-- The program of a library program is coherent with `coreDefs p`: the library's table holds
every function its closed program calls, and `coh_coreDefs` moves the library's coherence to
`coreDefs p`. -/
theorem Compile.Lib.coh_coreDefs {p : Program} (l : Compile.Lib p) : p.Coh (Mod.coreDefs p) := by
  obtain ⟨lp, rfl, hn, hd⟩ := l
  have hf : lp.lib.closure.Found lp.lib.closure.table :=
    Closure.found_of_mem hd fun _ m => Closure.mem_table _ m
  refine Mod.coh_coreDefs (LibProgram.coh_of rfl rfl hn hd) (fun f hf => ?_)
    (Exp.close_sitesIn hf lp.init hn.2.1) (Exp.close_sitesIn hf lp.step hn.2.2)
  exact FLib.closure_sitesIn hd lp.lib hn.1 (fun _ h => h) f (List.mem_of_find?_eq_some hf)

namespace Mod

/-- `Mod.buildAll` from the outputs `acc` of the modules before: each module compiled against the
signatures of the outputs before it, and the outputs extend `acc` by one per module. -/
private theorem foldBuild {o : Compile.Options} : ∀ (ms : List ModSrc) (acc outs : List Out),
    ms.foldlM (fun outs m => do pure (outs ++ [← build o m (sigsOf outs)])) acc = .ok outs →
    outs.length = acc.length + ms.length ∧ outs.take acc.length = acc ∧
      ∀ i m out, ms[i]? = some m → outs[acc.length + i]? = some out →
        build o m (sigsOf (outs.take (acc.length + i))) = .ok out
  | [], acc, outs, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; simp
  | m :: ms, acc, outs, h => by
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hb : build o m (sigsOf acc) with
    | error e => rw [hb] at h; cases h
    | ok out0 =>
      rw [hb] at h
      obtain ⟨hl, ht, hi⟩ := foldBuild ms _ _ h
      simp only [List.length_append, List.length_singleton] at hl ht hi
      -- the outputs start with `acc` and then the first module's output
      have ht0 : outs.take acc.length = acc := by
        have := congrArg (·.take acc.length) ht
        simpa [List.take_take] using this
      have h0 : outs[acc.length]? = some out0 := by
        have := congrArg (·[acc.length]?) ht
        simpa [List.getElem?_take] using this
      refine ⟨by simp only [List.length_cons]; omega, ht0, fun i m' out hm ho => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero] at hm ho ⊢
        subst hm
        rw [h0, Option.some.injEq] at ho
        subst ho
        rw [ht0]; exact hb
      | succ i =>
        have e : acc.length + (i + 1) = acc.length + 1 + i := by omega
        rw [e] at ho ⊢
        exact hi i m' out (by simpa using hm) ho

/-- A successful `Mod.buildAll` gives one output per module, each the build of its module against
the signatures of the outputs before it. -/
theorem buildAll_built {o : Compile.Options} {ms : List ModSrc} {outs : List Out}
    (h : buildAll o ms = .ok outs) :
    outs.length = ms.length ∧ ∀ i m out, ms[i]? = some m → outs[i]? = some out →
      build o m (sigsOf (outs.take i)) = .ok out := by
  obtain ⟨hl, -, hi⟩ := foldBuild ms [] outs h
  exact ⟨by simpa using hl, fun i m out hm ho => by simpa using hi i m out hm (by simpa using ho)⟩

/-- A successful `Mod.link` linked the outputs to an image and wrote that image. -/
theorem link_ok {T : Tgt} {outs : List Out} {bs : List UInt8} (h : link T outs = .ok bs) :
    ∃ img, linkImage T outs = .ok img ∧ T.target.fmt.write img = .ok bs := by
  unfold link at h
  cases hi : linkImage T outs with
  | error e => rw [hi] at h; cases h
  | ok img => rw [hi] at h; exact ⟨img, rfl, h⟩

/-- Module sources of program `p` that fit together as `ProgramSources` says and call no C
function, compiled in order by `Mod.buildAll` and linked by `Mod.link` for x64 Linux, give bytes
sound for `p`. The build's success gives `ModulesBuilt` (`buildAll_built`), the bundle gives
`RootOf`, and `modules_sound_words` gives the conclusion. -/
theorem buildAll_sound {o : Compile.Options} {ms : List ModSrc} {outs : List Out} {p : Program}
    {bs : List UInt8} (hb : buildAll o ms = .ok outs) (hl : link (x64Tgt o) outs = .ok bs)
    (hnoC : ms.all (·.cImports.isEmpty) = true) (hs : ProgramSources p ms) :
    SoundFor x64Linux p bs := by
  obtain ⟨hlen, hbuilt⟩ := buildAll_built hb
  obtain ⟨img, hli, hwr⟩ := link_ok hl
  have built : ModulesBuilt o ms outs :=
    { built := hbuilt, length := hlen, src := LinkSrc.of_resolved hs.resolved,
      noC := fun m hm => by simpa using List.all_eq_true.1 hnoC m hm }
  -- the last source holds a root program, which is `p` by the sources' resolution
  have root : RootOf ms p := by
    cases hr : ms.getLast? with
    | none => have hrs := hs.rootLast; rw [hr] at hrs; simp at hrs
    | some r =>
      have hrs := hs.rootLast
      rw [hr, Option.bind_some] at hrs
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hrs
      obtain ⟨rfl, hcoh⟩ := hs.resolved.root r (List.mem_of_getLast? hr) q hq
      exact ⟨⟨r, hr, hq, hcoh⟩, hs.safe⟩
  exact Comp.X64.modules_sound_words built root hs.words hli hwr

/-- The bytes of program `p` built as one module by `Mod.buildOne` for x64 Linux are sound for `p`,
when `p` is safe and its calls agree with the functions that it calls (`Mod.coreDefs`). The one
module holds every function and the root program and imports and exports nothing, so its sources
fit together and `buildAll_sound` applies. -/
theorem buildOne_sound {o : Compile.Options} {p : Program} {b : ByteArray}
    (h : buildOne o p x64Linux = .ok b) (hsafe : p.Safe) (hcoh : p.Coh (coreDefs p)) :
    SoundFor x64Linux p b.data.toList := by
  -- the one module, `ModUnit.oneSrc`, built and linked
  obtain ⟨out, bs, hb, hl, rfl⟩ : ∃ out bs, build o (ModUnit.oneSrc "main" p) (fun _ => none) = .ok out ∧
      link (x64Tgt o) [out] = .ok bs ∧ b = ⟨bs.toArray⟩ := by
    unfold buildOne at h; unfold ModUnit.oneSrc
    simp only [beq_self_eq_true, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i out hb
      split at h
      · cases h
      · rename_i bs hl; cases h; exact ⟨out, bs, hb, hl, rfl⟩
  generalize hsrc : ModUnit.oneSrc "main" p = src at hb
  unfold ModUnit.oneSrc at hsrc
  have hsig : sigsOf [] = fun _ => none := funext fun _ => rfl
  refine buildAll_sound (ms := [src]) (outs := [out]) ?_ hl (by rw [← hsrc]; rfl) ?_
  · simp only [buildAll, List.foldlM_cons, List.foldlM_nil, hsig, hb, bind, Except.bind, pure,
      Except.pure, List.nil_append]
  · have hc : p.Coh (coreDefs p ++ []) := by rw [List.append_nil]; exact hcoh
    exact {
      resolved := {
        same := fun i m f hm hf => by
          have hm' : src = m := by cases i <;> simp_all
          subst hm' hsrc; simp at hf
        coh := fun m hm => by simp only [List.mem_singleton] at hm; subst hm hsrc; exact hc.1
        apart := fun m hm f hf => by simp only [List.mem_singleton] at hm; subst hm hsrc; simp at hf
        libs := fun m hm => by simp at hm
        root := fun m hm q hq => by
          simp only [List.mem_singleton] at hm; subst hm hsrc
          simp only [Option.some.injEq] at hq; subst hq; exact ⟨rfl, hc⟩ }
      rootLast := by rw [← hsrc]; rfl
      safe := hsafe
      words := {
        exports := fun m hm g hn => by simp only [List.mem_singleton] at hm; subst hm hsrc; simp at hn
        slots := fun m hm g hn => by simp only [List.mem_singleton] at hm; subst hm hsrc; simp at hn
        imports := fun m hm f hf => by simp only [List.mem_singleton] at hm; subst hm hsrc; simp at hf
        noRefs := fun m hm n hn => by simp only [List.mem_singleton] at hm; subst hm hsrc; simp at hn } }

/-- The bytes of a library program `p` built as one module by `Mod.buildOne` for x64 Linux are
sound for `p` when `p` is safe. A library program is coherent with the table that `buildOne`
compiles (`Compile.Lib.coh_coreDefs`), so `buildOne_sound` applies. -/
theorem buildOne_sound_lib {o : Compile.Options} {p : Program} {b : ByteArray} (l : Compile.Lib p)
    (h : buildOne o p x64Linux = .ok b) (hsafe : p.Safe) : SoundFor x64Linux p b.data.toList :=
  buildOne_sound h hsafe l.coh_coreDefs

end Mod

namespace ModUnit

/-- The units that `ModUnit.ofAll` wrote record the Core passes of the write, and their C functions
are the modules' C functions in order. -/
theorem ofAll_ok {o : Compile.Options} {prog : String × String} {thms : List String} :
    ∀ {ms : List ModSrc} {us : List ModUnit}, ofAll o ms prog thms = .ok us →
      (∀ u ∈ us, u.opt = o.opt) ∧ us.map (·.cImports) = ms.map (·.cImports)
  | [], us, h => by
    simp only [ofAll, List.mapM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; simp
  | m :: ms, us, h => by
    simp only [ofAll, List.mapM_cons, bind, Except.bind, pure, Except.pure] at h
    cases hm : of o m prog thms with
    | error e => rw [hm] at h; cases h
    | ok u =>
      rw [hm] at h
      cases hr : List.mapM (fun m => of o m prog thms) ms with
      | error e => rw [hr] at h; cases h
      | ok us' =>
        rw [hr] at h
        cases h
        -- the unit of `m` records the passes and the C functions
        have hu : u.opt = o.opt ∧ u.cImports = m.cImports := by
          unfold of at hm
          cases hw : m.exports.all m.exportConvOk <;>
            simp only [hw, bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw,
              ↓reduceIte, Bool.false_eq_true] at hm <;> try cases hm
          cases hf : Mod.front o m with
          | error e => rw [hf] at hm; cases hm
          | ok s => rw [hf] at hm; cases hm; exact ⟨rfl, rfl⟩
        obtain ⟨h1, h2⟩ := ofAll_ok hr
        exact ⟨by simpa [hu.1] using h1, by simp [hu.2, h2]⟩

/-- The bytes that `mpc --build` writes are sound for program `p`: units that `ModUnit.ofAll` wrote
under options `o` from module sources of `p` with `ProgramSources`, compiled by
`ModUnit.buildAll` and linked by `ModUnit.link` to an image under options `o'`, are sound for
`p`. The build is `Mod.buildAll` with the backend options of `o'` and the Core passes of `o`
(`ModUnit.buildAll_eq`), the link is `Mod.link` under the same options because each unit records
the passes of `o`, and a link to an image shows that no module calls a C function. -/
theorem buildAll_sound {o o' : Compile.Options} {ms : List ModSrc} {prog : String × String}
    {thms : List String} {us : List ModUnit} {outs : List Mod.Out} {p : Program} {bs : List UInt8}
    (hu : ofAll o ms prog thms = .ok us) (hb : buildAll o' us = .ok outs)
    (hl : link o' us outs = .ok (.image bs)) (hs : ProgramSources p ms) :
    SoundFor x64Linux p bs := by
  rw [buildAll_eq hu] at hb
  obtain ⟨hopt, hc⟩ := ofAll_ok hu
  -- the units are not empty, since the last source holds the root program
  obtain ⟨u, us', rfl⟩ : ∃ u us', us = u :: us' := by
    cases us with
    | cons u us' => exact ⟨u, us', rfl⟩
    | nil => cases ms with
      | nil => exact absurd hs.rootLast (by simp)
      | cons => simp at hc
  unfold link at hl
  simp only [List.head?_cons, Option.map_some, Option.getD_some, hopt u (by simp)] at hl
  split at hl
  · -- an image: no unit, and so no module, declares C functions
    rename_i hall
    have hnoC : ms.all (·.cImports.isEmpty) = true := by
      have e : ∀ l : List ModSrc, l.all (·.cImports.isEmpty) = (l.map (·.cImports)).all (·.isEmpty) := by
        intro l; simp [List.all_map]; rfl
      have e' : ∀ l : List ModUnit, l.all (·.cImports.isEmpty) = (l.map (·.cImports)).all (·.isEmpty) := by
        intro l; simp [List.all_map]; rfl
      rw [e, ← hc, ← e']; exact hall
    cases hlk : Mod.link (Mod.x64Tgt { o' with opt := o.opt }) outs with
    | error e => rw [hlk] at hl; cases hl
    | ok bs' =>
      rw [hlk] at hl
      cases hl
      exact Mod.buildAll_sound hb hlk hnoC hs
  · -- an object is not an image
    cases hlk : Mod.objectC (Mod.x64TgtC { o' with opt := o.opt }) outs <;> rw [hlk] at hl <;> cases hl

end ModUnit

end Millipede
