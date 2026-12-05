module

public import Millipede.Link.IfaceImp
public import Millipede.Top.ModFront

@[expose] public section

/-!
# The headline theorem of compiling module by module, by interface

Modules compiled one at a time each know their imports by interface (`ModSrcI`). The link of their
sources fits together (`LinkSrcI`) when each import of a module is an export of an earlier module
whose published interface implies the importer's, and each export meets its published interface
(`ExportIfaceOk`). Then the modules' meanings compose in link order: the meaning of module `i`'s
imports is built from the meanings of the earlier modules' exports, each read across the equal types
of the two interfaces, and it meets the imports' postconditions. `linkSems` is that meaning and
`LinkMeaning` says what it is, and each module's theorems are used at it, so the proof of the link
reads each body only inside its own module's theorems.

`LinkComposeI.Statement` is the machine half of the link: modules compiled by a body-free build,
whose last module holds a root that the program `p` is at a meaning of the link (`RootOfI`), linked by
`Mod.linkImage` and written as an ELF file, give bytes sound for `p`. Link/LinkComposeI.lean proves it
and states the headline `modulesI_sound` at the meaning `linkSems`.

## Theorem map

- `FEnv.AllOf.mono_mem`: a property of each member of an environment gives a weaker one.
- `FnMeets.transport`: a meaning that meets the exporter's interface meets every interface it
  implies, read across the equal types.
- `FEnv.ofMem` and `FEnv.ofMem_meets`: an environment built one member per interface meets the
  interfaces' postconditions when each member meets its interface.
- `linkSems_meets`: the link's meaning of each module's imports meets their postconditions, by
  strong induction in link order from `ExportIfaceOk`, `FLib.sem_halts` and `FnMeets.transport`.
- `linkSems_extends`: the link's meaning of each module's imports only appends events, by the same
  induction from `FLib.sem_extends` and `FEnv.ofMem_extends`.
- `linkSems_meaning`: the link's meaning is a `LinkMeaning`.
- `ImpIface.of_resolves` and `MeansExport.realizes`: the per-import step, in which an import that
  means an earlier export gets that export's machine contract at its own interface, from
  `ExportRealizes.iface`.
- `ImpsIface.of_allOf` and `LinkMeaning.impsIface`: at a meaning of the link, every import of a module
  has such a machine import within the import's declared bounds, from `MeansExport.realizes`, which
  the machine half of the link needs.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-! ## Meanings across interfaces -/

/-- A meaning that meets the exporter's interface meets every interface `d` that it implies, read
across the equal types: the importer's precondition gives the exporter's, whose postcondition gives
the importer's. The proof substitutes the equal types and reads each field across. -/
theorem FnMeets.transport {x : IfaceConv} {d : IfaceDecl} (hI : x.decl.Implies d)
    {sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World} {oracle : Oracle}
    (h : FnMeets x.decl (sem oracle)) : FnMeets d (x.transportSem hI sem oracle) := by
  obtain ⟨⟨gname, ⟨gps, gret, greq⟩, gpost, gconv, gdecl, gcost, gstack⟩, res, outs, split, muts⟩ := x
  obtain ⟨dname, ⟨dps, dret, dreq⟩, dpost, dconv, ddecl, dcost, dstack⟩ := d
  obtain ⟨-, hp, hr, -, hreq, hpost, -, -⟩ := id hI
  dsimp only at hp hr hreq hpost
  subst hp hr
  exact ⟨fun env w hw => h.halts env w hw,
    fun env w hq => hpost env w _ hq (h.post env w (hreq env hq))⟩

/-- The environment of interfaces `xs` that gives each interface the meaning `F` assigns it. -/
noncomputable def FEnv.ofMem : (xs : List IfaceConv) →
    (∀ x ∈ xs, Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) →
    Oracle → FEnv (IfaceConv.sigs xs)
  | [], _, _ => .nil
  | x :: xs, F, oracle =>
    .cons (F x List.mem_cons_self oracle) (FEnv.ofMem xs (fun y hy => F y (List.mem_cons_of_mem _ hy)) oracle)

/-- An environment built one member per interface meets the interfaces' postconditions when each
member meets its interface. -/
theorem FEnv.ofMem_meets : (xs : List IfaceConv) →
    (F : ∀ x ∈ xs, Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) → (oracle : Oracle) →
    (∀ x hx, FnMeets x.decl (F x hx oracle)) → (FEnv.ofMem xs F oracle).Meets (IfaceConv.posts xs)
  | [], _, _, _ => ⟨trivial, fun m => nomatch m⟩
  | x :: xs, F, oracle, h => by
    have ih := FEnv.ofMem_meets xs (fun y hy => F y (List.mem_cons_of_mem _ hy)) oracle
      (fun y hy => h y (List.mem_cons_of_mem _ hy))
    refine ⟨⟨(h x List.mem_cons_self).halts, ih.1⟩, fun m env w hq => ?_⟩
    cases m with
    | here => exact (h x List.mem_cons_self).post env w hq
    | there m => exact ih.2 m env w hq

/-- An environment built one member per interface extends the events when each member does. -/
theorem FEnv.ofMem_extends : (xs : List IfaceConv) →
    (F : ∀ x ∈ xs, Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) → (oracle : Oracle) →
    (∀ x hx env w, w.events <+: (F x hx oracle env w).2.events) → (FEnv.ofMem xs F oracle).Extends
  | [], _, _, _ => trivial
  | _ :: xs, F, oracle, h =>
    ⟨h _ List.mem_cons_self, FEnv.ofMem_extends xs (fun y hy => F y (List.mem_cons_of_mem _ hy)) oracle
      (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

/-- `P` holds of each member of the environment `sems` of interfaces `xs` and its interface. -/
def FEnv.AllOf (P : ∀ x : IfaceConv, (Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) → Prop) :
    (xs : List IfaceConv) → (Oracle → FEnv (IfaceConv.sigs xs)) → Prop
  | [], _ => True
  | x :: xs, sems =>
    P x (fun oracle => match sems oracle with | .cons f _ => f) ∧
      FEnv.AllOf P xs (fun oracle => match sems oracle with | .cons _ fs => fs)

/-- Each interface among `xs` has a meaning of which `P` holds, when `P` holds of each member. -/
theorem FEnv.AllOf.exists_of_mem
    {P : ∀ x : IfaceConv, (Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) → Prop} :
    {xs : List IfaceConv} → {sems : Oracle → FEnv (IfaceConv.sigs xs)} → FEnv.AllOf P xs sems →
      ∀ x ∈ xs, ∃ f, P x f
  | [], _, _, _, hx => nomatch hx
  | _ :: _, _, ⟨h, hs⟩, x, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, h⟩
    · exact hs.exists_of_mem x hx

/-- `P` holds of each member of an environment built one member per interface when it holds of
each member's meaning. -/
theorem FEnv.ofMem_allOf (P : ∀ x : IfaceConv, (Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) → Prop) :
    (xs : List IfaceConv) → (F : ∀ x ∈ xs, Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) →
    (∀ x hx, P x (F x hx)) → FEnv.AllOf P xs (FEnv.ofMem xs F)
  | [], _, _ => trivial
  | x :: xs, F, h =>
    ⟨h x List.mem_cons_self, FEnv.ofMem_allOf P xs (fun y hy => F y (List.mem_cons_of_mem _ hy))
      (fun y hy => h y (List.mem_cons_of_mem _ hy))⟩

/-! ## The sources of a link -/

/-- Import `x` of a module resolves to export `e` of the module `m'`: `e`'s published interface
implies `x`'s, and read across their equal types it is `x`, split included. This is proof-only. -/
def ResolvesTo (x : IfaceConv) (m' : ModSrcI) (e : MemberI m'.ownSigs) : Prop :=
  ∃ hI : e.conv.decl.Implies x.decl, e.conv.transport x.decl hI = x

/-- Import `x` resolves to some export of module `m'`. This is proof-only. -/
def ResolvesIn (x : IfaceConv) (m' : ModSrcI) : Prop := ∃ e ∈ m'.exports, ResolvesTo x m' e

/-- The meaning `f` of import `x` is what an export of module `m'` that `x` resolves to means at the
meaning `sems` of `m'`'s imports, read across the interfaces' equal types. This is proof-only. -/
def MeansExport (x : IfaceConv) (f : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World)
    (m' : ModSrcI) (sems : Oracle → FEnv (IfaceConv.sigs m'.imports)) : Prop :=
  ∃ e ∈ m'.exports, ∃ hR : ResolvesTo x m' e,
    f = e.conv.transportSem hR.1 fun oracle => (m'.own.sem oracle (sems oracle)).get e.mem

/-- The modules' sources fit together (proof-only evidence): every import resolves to an export of
an earlier module, every export meets its published interface, and every module's members meet
their obligations. -/
structure LinkSrcI (ms : List ModSrcI) : Prop where
  /-- each import resolves to an export of an earlier module -/
  resolves : ∀ i (hi : i < ms.length), ∀ x ∈ ms[i].imports,
    ∃ j, ∃ hj : j < i, ResolvesIn x (ms[j]'(Nat.lt_trans hj hi))
  /-- each export meets its published interface -/
  meets : ∀ m ∈ ms, ∀ e ∈ m.exports, ExportIfaceOk m e
  /-- the members of each module meet their obligations at every meaning of its imports that meets
  their postconditions -/
  ownSafe : ∀ m ∈ ms, ∀ calleeSems : Oracle → FEnv (IfaceConv.sigs m.imports),
    (∀ oracle, (calleeSems oracle).Meets m.posts) → OwnSafe m calleeSems

/-- The meanings `S` of the modules' imports are the link's: each import of module `i` means what the
export it resolves to, of an earlier module `j`, means at `S j`, read across the interfaces' equal
types. This is proof-only. -/
def LinkMeaning (ms : List ModSrcI)
    (S : (i : Nat) → (hi : i < ms.length) → Oracle → FEnv (IfaceConv.sigs ms[i].imports)) : Prop :=
  ∀ i (hi : i < ms.length), FEnv.AllOf (fun x f => ∃ j, ∃ hj : j < i,
    MeansExport x f (ms[j]'(Nat.lt_trans hj hi)) (S j (Nat.lt_trans hj hi)))
    ms[i].imports (S i hi)

/-- The proof of a proposition that an existential over its proofs holds. -/
theorem existsProp_fst {b : Prop} {q : b → Prop} (h : ∃ hb : b, q hb) : b := let ⟨hb, _⟩ := h; hb

/-- The existential's statement at its proof. -/
theorem existsProp_snd {b : Prop} {q : b → Prop} (h : ∃ hb : b, q hb) : q (existsProp_fst h) :=
  let ⟨_, hq⟩ := h; hq

/-- The link's meaning of the imports of module `i`: each import means what the export that
`LinkSrcI.resolves` chooses for it means at the link's meaning of the exporter's imports. -/
noncomputable def linkSems {ms : List ModSrcI} (hl : LinkSrcI ms) (i : Nat) (hi : i < ms.length) :
    Oracle → FEnv (IfaceConv.sigs ms[i].imports) :=
  FEnv.ofMem ms[i].imports fun x hx =>
    let j := Classical.choose (hl.resolves i hi x hx)
    have hr := Classical.choose_spec (hl.resolves i hi x hx)
    have hj : j < i := (existsProp_fst hr)
    let e := Classical.choose (existsProp_snd hr)
    have he := Classical.choose_spec (existsProp_snd hr)
    e.conv.transportSem he.2.1 fun oracle =>
      ((ms[j]'(Nat.lt_trans hj hi)).own.sem oracle (linkSems hl j (Nat.lt_trans hj hi) oracle)).get e.mem
termination_by i
decreasing_by exact hj

/-- The link's meaning of each module's imports meets their postconditions under every oracle. By
strong induction in link order: each import means an earlier module's export at the link's meaning
of that module's imports, which meets their postconditions, so the export meets its published
interface (`LinkSrcI.meets`), and read across it meets the import's (`FnMeets.transport`). -/
theorem linkSems_meets {ms : List ModSrcI} (hl : LinkSrcI ms) :
    ∀ i (hi : i < ms.length) oracle, (linkSems hl i hi oracle).Meets ms[i].posts := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi oracle
    rw [linkSems]
    refine FEnv.ofMem_meets _ _ oracle fun x hx => ?_
    -- the chosen exporter is earlier, so its imports' meaning meets their postconditions
    have hr := Classical.choose_spec (hl.resolves i hi x hx)
    have he := Classical.choose_spec (existsProp_snd hr)
    have hj := Nat.lt_trans (existsProp_fst hr) hi
    exact FnMeets.transport he.2.1 ((hl.meets _ (List.getElem_mem hj) _ he.1).meets oracle _ (ih _ (existsProp_fst hr) hj oracle))

/-- The link's meaning of each module's imports only appends events under every oracle. By strong
induction in link order: each import means an earlier module's export at the link's meaning of that
module's imports, which only appends events, so the exporter's library does too
(`FLib.sem_extends`), and reading it across the interfaces keeps its world. -/
theorem linkSems_extends {ms : List ModSrcI} (hl : LinkSrcI ms) :
    ∀ i (hi : i < ms.length) oracle, (linkSems hl i hi oracle).Extends := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
    intro hi oracle
    rw [linkSems]
    refine FEnv.ofMem_extends _ _ oracle fun x hx env w => ?_
    have hr := Classical.choose_spec (hl.resolves i hi x hx)
    have hj := Nat.lt_trans (existsProp_fst hr) hi
    exact (FLib.sem_extends oracle (ih _ (existsProp_fst hr) hj oracle) _).get _ _ w

/-- The link's meaning is a `LinkMeaning`, because each import means what its chosen export does. -/
theorem linkSems_meaning {ms : List ModSrcI} (hl : LinkSrcI ms) : LinkMeaning ms (linkSems hl) := by
  intro i hi
  rw [linkSems]
  refine FEnv.ofMem_allOf _ _ _ fun x hx => ?_
  have hr := Classical.choose_spec (hl.resolves i hi x hx)
  have he := Classical.choose_spec (existsProp_snd hr)
  exact ⟨_, (existsProp_fst hr), _, he.1, he.2, rfl⟩

/-! ## One import at a time -/

/-- An import that meets the exporter's interface read across to `x` meets `x`, when `x` resolves to
the export, because then the read-across interface is `x`. The proof splits `x` into its fields so
that the equation of `ResolvesTo` substitutes them. -/
theorem ImpIface.of_resolves {x : IfaceConv} {m' : ModSrcI} {e : MemberI m'.ownSigs}
    (hR : ResolvesTo x m' e) {k : Nat}
    {sem : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World} {charge : CallCost x.params}
    {stack : Nat} {im : Imp}
    (h : ImpIface k (e.conv.transport x.decl hR.1) sem charge stack im) : ImpIface k x sem charge stack im := by
  obtain ⟨hI, heq⟩ := hR
  obtain ⟨d, res, outs, split, muts⟩ := x
  simp only [IfaceConv.transport, IfaceConv.mk.injEq, true_and] at heq
  obtain ⟨rfl, rfl, hs, rfl⟩ := heq
  replace hs := eq_of_heq hs
  -- the two interfaces differ only in how the split is written, which no entry reads
  have entry : ∀ ws rp hp vs env, IfaceEntry k ⟨d, _, _, split, e.conv.muts⟩ ws rp hp vs env →
      IfaceEntry k (e.conv.transport d hI) ws rp hp vs env :=
    fun ws rp hp vs env E => ⟨E.args, E.denotes, E.disjoint, E.noWrap, E.resAligned, E.wf, E.req⟩
  refine ⟨fun o ws rp hp w vs env E => h.pre o ws rp hp w vs env (entry _ _ _ _ _ E),
    fun o ws rp hp w vs env E hw => ?_,
    fun o ws rp hp w vs env E => h.cost o ws rp hp w vs env (entry _ _ _ _ _ E), h.stack, h.events⟩
  have a := h.core o ws rp hp w vs env (entry _ _ _ _ _ E) hw
  refine ⟨a.world, fun hh => ?_, fun hh => ?_, a.keeps⟩
  · rw [← hs]; exact a.rets hh
  · rw [← hs]; exact a.writes hh

/-- The per-import step of a link: an import whose meaning is an export's of an earlier module
(`MeansExport`), when that module's compiled part realizes each of its exports at its meaning,
has a machine export of its name in that part that meets the import's interface at the import's
meaning within the import's declared bounds, as an import of every module, and has the shape of a
signature of that name that the part exports. -/
theorem MeansExport.realizes {x : IfaceConv}
    {f : Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World} {m' : ModSrcI}
    {sems : Oracle → FEnv (IfaceConv.sigs m'.imports)} (hM : MeansExport x f m' sems) {P : Part}
    {imps : List Export}
    (hR : ∀ e ∈ m'.exports, ExportRealizes P imps e.conv fun oracle => (m'.own.sem oracle (sems oracle)).get e.mem) :
    ∃ ex ∈ (moduleOf P imps).exps, ex.name = x.decl.name ∧
      (∀ k, ImpIface k x f x.decl.callCost x.decl.stackCeil (ex.imp k)) ∧
      ∃ sg ∈ P.out.exports, sg.name = x.decl.name ∧ ImpShapeI P.k (Compile.x64C P.o) sg ex := by
  obtain ⟨e, he, hRe, rfl⟩ := hM
  obtain ⟨ex, hex, hn, hk, hs⟩ := (hR e he).iface hRe.1
  exact ⟨ex, hex, hn, fun k => ImpIface.of_resolves hRe (hk k), hs⟩

/-- A property of each member of an environment of interfaces `xs` gives every weaker one that may
read that the interface is among `xs`. -/
theorem FEnv.AllOf.mono_mem
    {P Q : ∀ x : IfaceConv, (Oracle → Env x.params → World → x.decl.fsig.ret.carrier × World) → Prop} :
    {xs : List IfaceConv} → (∀ x ∈ xs, ∀ f, P x f → Q x f) → {sems : Oracle → FEnv (IfaceConv.sigs xs)} →
      FEnv.AllOf P xs sems → FEnv.AllOf Q xs sems
  | [], _, _, _ => trivial
  | _ :: _, hPQ, _, ⟨h, hs⟩ =>
    ⟨hPQ _ List.mem_cons_self _ h, FEnv.AllOf.mono_mem (fun x hx => hPQ x (List.mem_cons_of_mem _ hx)) hs⟩

/-- Imports each of which has a machine export of its name among `imps` that meets its interface at
its member's meaning, within its declared bounds, meet the interfaces. -/
theorem ImpsIface.of_allOf (k : Nat) (imps : List Export) : (xs : List IfaceConv) →
    (sems : Oracle → FEnv (IfaceConv.sigs xs)) →
    FEnv.AllOf (fun x f => ∃ ex ∈ imps, ex.name = x.decl.name ∧
      ImpIface k x f x.decl.callCost x.decl.stackCeil (ex.imp k)) xs sems →
    ImpsIface k imps xs sems
  | [], _, _ => trivial
  | _ :: xs, _, ⟨h, hs⟩ => ⟨h, ImpsIface.of_allOf k imps xs _ hs⟩

/-- At a meaning of the link, the imports of module `i` meet their interfaces with machine imports
`imps` that hold the exports of the earlier modules' compiled parts, when each of those parts
realizes its module's exports at the link's meaning of that module's imports. Each import means an
earlier export (`LinkMeaning`), and `MeansExport.realizes` gives its machine export. -/
theorem LinkMeaning.impsIface {ms : List ModSrcI}
    {S : (i : Nat) → (hi : i < ms.length) → Oracle → FEnv (IfaceConv.sigs ms[i].imports)}
    (hS : LinkMeaning ms S) (i : Nat) (hi : i < ms.length) (parts : (j : Nat) → j < ms.length → Part)
    (impsOf : Nat → List Export)
    (hR : ∀ j (hj : j < i), ∀ e : MemberI (ms[j]'(Nat.lt_trans hj hi)).ownSigs,
      e ∈ (ms[j]'(Nat.lt_trans hj hi)).exports → ExportRealizes (parts j (Nat.lt_trans hj hi)) (impsOf j) e.conv fun oracle =>
        ((ms[j]'(Nat.lt_trans hj hi)).own.sem oracle (S j (Nat.lt_trans hj hi) oracle)).get e.mem)
    (imps : List Export)
    (hsub : ∀ j (hj : j < i), ∀ ex ∈ (moduleOf (parts j (Nat.lt_trans hj hi)) (impsOf j)).exps, ex ∈ imps)
    (k : Nat) : ImpsIface k imps ms[i].imports (S i hi) := by
  refine ImpsIface.of_allOf k imps _ _ (FEnv.AllOf.mono_mem (fun x _ f hx => ?_) (hS i hi))
  obtain ⟨j, hj, hM⟩ := hx
  obtain ⟨ex, hex, hn, hk, -⟩ := hM.realizes (hR j hj)
  exact ⟨ex, hsub j hj ex hex, hn, hk k⟩

/-! ## The headline -/

/-- The modules `ms` compiled under the body-free build `build` to the outputs `outs`, in order, each
against the signatures of the outputs before it, without C calls (proof-only evidence). -/
structure ModulesBuiltI (build : ModSrcI → (String → Option Mod.Sig) → Except String Mod.Out)
    (ms : List ModSrcI) (outs : List Mod.Out) : Prop where
  /-- module `i` compiled to output `i` against the signatures of the outputs before it -/
  built : ∀ (i : Nat) (m : ModSrcI) (out : Mod.Out), ms[i]? = some m → outs[i]? = some out →
    build m (Mod.sigsOf (outs.take i)) = .ok out
  /-- there is one output per module -/
  length : outs.length = ms.length
  /-- no module calls a C function -/
  noC : ∀ m ∈ ms, m.cImports = []
  /-- each module is a part of a module that passed its checks -/
  parts : ∀ m ∈ ms, m.IsPart

/-- The last of the modules `ms` holds a root that program `p` is at every meaning of the link
(proof-only evidence): at every `LinkMeaning` whose imports meet their postconditions the root's
obligations hold and `p` has the root's events, its step bounds cover the root's, and its stack
bound the root's, where the root
charges each import the charge and stack bytes that the import's interface declares
(`ModSrcI.costs`, `ModSrcI.stacks`). -/
structure RootOfI (ms : List ModSrcI) (p : Program) : Prop where
  /-- the last module holds a root that `p` runs as at every meaning of the link -/
  last : ∃ (i : Nat) (hi : i < ms.length) (r : LibRootI ms[i].ownSigs), i + 1 = ms.length ∧
    ms[i].root = some r ∧
    ∀ S, LinkMeaning ms S → (∀ j (hj : j < ms.length) oracle, (S j hj oracle).Meets ms[j].posts) →
      RootIs r (fun oracle => ms[i].own.sem oracle (S i hi oracle)) ms[i].costs ms[i].stacks p ∧
        ∀ oracle, r.Safe oracle (ms[i].own.sem oracle (S i hi oracle))
  /-- the program's obligations hold -/
  safe : p.Safe

/-- The machine half of the link of modules compiled by interface: modules built in link order,
each a compiled part with `ModuleSimI`, under a meaning of the link at which every module's imports
meet their postconditions and only append events, with the last module's root a program `p` at that meaning, linked by
`Mod.linkImage` and written as an ELF file, give bytes sound for `p`. It places each module's
machine imports at the exports of the earlier modules, which realize their meanings
(`ExportRealizes.iface`), and runs the root module by `RootRuns`. `linkComposeI` proves it. -/
def LinkComposeI.Statement : Prop :=
  ∀ (o : Compile.Options) (build : ModSrcI → (String → Option Mod.Sig) → Except String Mod.Out)
    (ms : List ModSrcI) (outs : List Mod.Out) (p : Program) (img : Image) (bs : List UInt8)
    (S : (i : Nat) → (hi : i < ms.length) → Oracle → FEnv (IfaceConv.sigs ms[i].imports)),
    BuildISim.Statement o build → ModulesBuiltI build ms outs → LinkSrcI ms → LinkMeaning ms S →
    (∀ i hi oracle, (S i hi oracle).Meets ms[i].posts) → (∀ i hi oracle, (S i hi oracle).Extends) →
    RootOfI ms p →
    Mod.linkImage (Mod.x64Tgt o) outs = .ok img → x64Linux.fmt.write img = .ok bs →
    SoundFor x64Linux p bs

end Millipede.Comp.X64
