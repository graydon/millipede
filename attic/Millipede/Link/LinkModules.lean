module

public import Millipede.Link.LinkFacts
public import Millipede.Link.SrcLink
public import Millipede.Link.SrcMain
public import Millipede.Link.SrcStack
public import Millipede.Link.SrcOpenLower
public import Millipede.Link.SrcLock
public import Millipede.Link.EntryTrace
public import Millipede.Link.PassBoundary
public import Millipede.Link.EntryOwnStack
public import Millipede.Opt.Steps

@[expose] public section

/-!
# The link of modules compiled from their own sources

The theorem here links modules that are each compiled from their own source program: the entry module's source calls the
functions of the other modules through added functions, and each import of a module resolves to an
earlier module's export whose function refines the importer's added function of that name
(`SrcLink`, `ExportRefines.Statement`). The linked file then
behaves as the entry module's source program, whose calls of imports run the imported Core
functions.

The proof is `LinkFacts.sound`, which gives every module other than the entry module its contract
from its own compile and places the entry module in the link. The entry module runs its own source
program in every link that places it by its own open run (`EntryOpen.Statement`), whose import
calls run the imports' contracts, which `SrcLink` reads off the exporters' sources
(`SrcLink.imps`, `SrcLink.impsStack`), and whose stack fits the linked file's stack
(`EntryRoom.Statement`).

Theorem map:
- `entryRoom`: `EntryRoom.Statement`, from `SnocLink.openBound_le` and `Run.linkRen_main`.
- `linkModulesWith`, `linkModules`: `LinkModules.Statement`, with the split's options apart from the link's, from `SrcLink.imps`, `SrcLink.pinned`,
  `SrcLink.impsStack`, `SrcLink.impsExtend`, `entryRoom` and `entryOpen`.
- `Part.entryForever`: the allocated view's run from an entry meets `CallsMeet` and is never stuck
  when the run of a program into which its view renumbers does, by `OpenRenum.callsMeet`,
  `OpenRenum.runs` and `Part.passesForever`.
- `Part.entryRenum`: the driver's checks renumber the entry module's view into `openProg`, sending
  its start to `openProg`'s (`Mod.openCheck_renumEntry`); `Part.entryOfOpen` and `Part.entryApart`
  carry `CallsMeet`, the run and the guard `OApartWhile` along it.
- `rel_init_open`: the start of a lowered program is related to the start of `openProg` when the
  added functions keep the program's functions at their numbers (`Mod.keepsTab`).
- `reactor_sepH`: the open Flat run of a lowered reactor keeps its blocks apart when a related open
  Lin run does so while its calls of imports meet their preconditions, by `Lin.orel_run`,
  `Flat.reactorH_hookPre` and `sepAt_of_rel`.
- `entryOpenProg`: the open run of `openProg` calls each import on its precondition, is never stuck
  and has the marks and trace of the optimized program's reactor steps, from `reactor_linRuns`,
  `reactor_linMarks`, `reactor_linTrace`, `reactor_sepH`, `rel_init_open` and `Part.entryApart`.
- `entryCalls_of_coh`: the entry module's calls of imports meet their preconditions, from
  `entryOpenProg` and `Part.entryOfOpen`.
- `entryCalls`: `EntryCalls.Statement`, by `entryCalls_of_coh`.
- `entryData`: the entry module's allocated `main` has the lowered program's entry data block, from
  `Mod.openCheck_renumEntry` and `Part.viewP_data`.
- `atBoundary_of_rel`: a Lin state related to a reactor-step state of the lowered reactor is at a
  reactor-step boundary.
- `orel_later`: a Lin state related to a state of the open Flat run reaches one related to every
  later state, by `Lin.orel_run`.
- `reactor_linMarks`: the open Lin run related to a lowered reactor has `OpenMarks`, from
  `Flat.reactorH_marks`, `orel_later`, `chain_of_step` and `atBoundary_of_rel`.
- `reactor_linTrace`: that run's events are a prefix of a reactor step's events after every number
  of steps, by `Lin.orel_advance`, `orel_later` and `CallsMeet.events`.
- `optimized_pathLe`: the driver's optimized program takes at most the source's steps per reactor
  step, which `OpenRuns.of_le` uses.
- `ImpsExtend.before`, `ImpsExtend.renumbered`: imports that extend the events do so after moving
  them back from the entry maps and at their new numbers.
- `entryRuns`: the entry module's open run runs the source program (`EntryRuns.Statement`), from
  `entryOpenProg`, `OpenRenum.openRuns`, `PassBoundary.chain`, `OpenRuns.of_le` and
  `optimized_pathLe`.
- `entryOpen`: `EntryOpen.Statement` from `EntryCtx.sound`, `entryCalls`, `entryData`, `entryRuns`
  and `entryOwnStack`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- Modules `ps`, each without the entry function, and a last module `T` that holds it, compiled
one at a time, linked into an x64 Linux ELF file with the linker's facts `LinkFacts`, give a file
with the conclusion of `compile_sound` for the source program `pT` that `T` was compiled from. `T`
is a module of the driver's split of `pT` with the added functions `extrasOf ps.length`, and every
import of every module resolves to an earlier module's export whose module was given, under the
export's name, the importer's added function of the import's name (`SrcLink`, over the link's modules with the imports the link
resolves). The source program calls each added function with that function's body
(`Program.Coh`), which holds with no added functions (`Program.coh_nil`), and the optimiser keeps the
bodies of the added functions at their call sites, so the optimized program does too
(`Mod.optimized_coh`). -/
def LinkModules.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extrasOf : Nat → FnTable)
    (pT : Program) (partsT : List Part) (ps : List Part) (T : Part)
    (A : Asm.Prog Millipede.X64.arch) (objs : List Obj) (entry : String) (sz : Nat) (img : Image)
    (bs : List UInt8),
    Mod.driverSplit o modOf top (extrasOf ps.length) pT x64Linux = .ok (srcsOf partsT) →
    T ∈ partsT → pT.Safe → pT.Coh (extrasOf ps.length) →
    (∀ P ∈ T :: ps, P.Compiled) → (∀ P ∈ ps, P.s.top = none) →
    T.s.top.isSome = true → SrcLink (linkMods (ps ++ [T])) extrasOf →
    LinkFacts ps T o A objs entry sz img bs →
    SoundFor x64Linux pT bs

/-- The entry module `T` of the driver's split of a safe source program `pT` with the added
functions `extras` runs `pT` in every link that places it (`EntryPlacedSound`): with imports `imps`
that stand for its signatures, whose outcomes and costs are their Core functions' (`ImpsFromSrc`),
whose entry maps pin their parameters (`ImpsPinned`), whose declared stacks lie within those
functions' charges (`ImpsStack`) and whose meanings extend the events (`ImpsExtend`), with any
stack of at least its open bound, when the optimized program calls each added function with that
function's body (`Program.Coh`). -/
def EntryOpen.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable)
    (pT : Program) (parts : List Part) (T : Part) (imps : List Export) (entry : String) (sz : Nat),
    Mod.driverSplit o modOf top extras pT x64Linux = .ok (srcsOf parts) → T ∈ parts → T.Compiled →
    T.s.top.isSome = true → pT.Safe → (Mod.optimized o x64Linux pT (extras.map (·.name))).Coh extras → imps.length = T.base →
    (∀ g e, imps[g]? = some e → ImpShapeW T.k (Compile.x64C T.o) T.out g e) →
    ImpsFromSrc T.k extras T.out.imports (imps.map (Export.imp T.k)) →
    ImpsPinned T.k extras T.out.imports →
    ImpsStack extras T.out.imports (imps.map (Export.imp T.k)) →
    ImpsBlock extras T.out.imports (imps.map (Export.imp T.k)) →
    ImpsExtend (imps.map (Export.imp T.k) : ImpMap) →
    T.name T.s.fns.length = entry →
    openBound T.k (Compile.x64C T.o) (viewP T.out T.passes) imps (viewP T.out T.passes).main ≤ sz →
    EntryPlacedSound pT T imps entry sz

/-- The open bound of the entry module `T`, with the contracts it imports after the modules `ps`,
is within the stack bound of the program that all the link's modules make together, which the
linker's stack holds (`LinkFacts.stack`), when the modules' exported names are distinct, as the
linker checks. Each import's declared stack is the open bound of its
export, which that program's bound covers at the export's number. -/
def EntryRoom.Statement : Prop :=
  ∀ (ps : List Part) (T : Part) (o : Compile.Options),
    (∀ P ∈ T :: ps, P.Compiled) → (∀ P ∈ T :: ps, P.o = o) → Resolves [] ps →
    (∀ sg ∈ T.out.imports, ∃ e ∈ availOf [] ps, e.name = sg.name) → SigsAgree (T :: ps) →
    T.s.top.isSome = true → (((outsOf (ps ++ [T])).flatMap (·.exports)).map (·.name)).Nodup →
    openBound T.k (Compile.x64C T.o) (viewP T.out T.passes) (topImps ps T) (viewP T.out T.passes).main ≤
      (linkProg (srcsOf (ps ++ [T])) (pssOf (ps ++ [T]))).stackBytes T.frameModel

/-- The entry module's open bound fits the linked program's stack, as `EntryRoom.Statement` states.
The modules in link order make a `SnocLink`, whose layout bounds each own function's open bound by
its copy's bound in the linked program (`SnocLink.openBound_le`), and the entry function's copy is
the linked program's entry (`Run.linkRen_main`). -/
theorem entryRoom : EntryRoom.Statement := by
  intro ps T o C ho hres hT hag htop hnd
  have S := SnocLink.of (fun P hP => (C P hP).toI) ho hres hT hag hnd
  have hmain := Run.linkRen_main S.run (s := T.s) (out := T.out) (by simp) (by simp) ⟨T.passes, by simp⟩ htop
  exact S.openBound_le htop (by simpa using hmain)

/-- The open run of a compiled module's allocated view from function `g`'s entry with a zero frame
is never stuck and calls each import on its precondition when the open run of `g`'s new number in
a program `Q`, into which the view before the passes renumbers with `g` kept, does so too, although
the runs may never end. The imports of the view before the passes are the module's imports `I`
moved back from the allocation's entry maps (`impsBefore`). The renumbering carries the run to the
view before the passes (`OpenRenum.callsMeet`, `OpenRenum.runs`), and the passes carry it to the
allocated view (`Part.passesForever`), whose zero entry frame agrees with the zero frame. -/
theorem Part.entryForever {T : Part} {I : List Imp} {Q : Lin.Prog} {J : ImpMap}
    {renumbering : Nat → Nat} {keep : Nat → Bool} {oracle : Oracle} {g : Nat} {h : Flat.Heap}
    {w : World} {b : Blocks} (hC : T.Compiled) (hp : T.passes.p ≠ []) (hlen : I.length = T.base)
    (hr : ImpsReadSig T.out.imports I)
    (R : OpenRenum T.viewPre Q (impsBefore T.passes.maps I) J renumbering keep)
    (hk : Lin.Kept keep (linEntry g Flat.Frame.zero h w b))
    (hQ : CallsMeet Millipede.X64.costModel Q J oracle ((linEntry g Flat.Frame.zero h w b).ren renumbering))
    (hQrun : ∀ n, ∃ u, (osem Millipede.X64.costModel Q J).run oracle
      ((linEntry g Flat.Frame.zero h w b).ren renumbering) n = some u) :
    CallsMeet Millipede.X64.costModel (viewP T.out T.passes) I oracle (linEntry g Flat.Frame.zero h w b) ∧
      ∀ n, ∃ u, (osem Millipede.X64.costModel (viewP T.out T.passes) I).run oracle
        (linEntry g Flat.Frame.zero h w b) n = some u :=
  Part.passesForever hC.run hp (by simp [impsBefore, hlen]) (Part.impsBefore_moved hC.run hlen hr)
    (fun _ _ => rfl) (fun _ _ => rfl) (R.runs hk hQrun) (R.callsMeet hk hQ)

/-- The driver's checks renumber the view before the passes of the entry module `T` of its split
into `openProg`, the whole program's linearized functions with the added functions, with the view's
imports `impsBefore T.passes.maps I` sent to their new numbers (`Mod.openCheck_renumEntry`). The
renumbering keeps the entry function and sends the view's start to `openProg`'s start, from every
`st`. This is the step that `Part.entryOfOpen` and `Part.entryApart` share. -/
theorem Part.entryRenum {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {pT : Program} {parts : List Part} {T : Part} {l : Compile.Lowered}
    {I : List Imp}
    (hsplit : Mod.driverSplit o modOf top extras pT x64Linux = .ok (srcsOf parts)) (hT : T ∈ parts)
    (hC : T.Compiled) (htop : T.s.top.isSome = true)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux pT (extras.map (·.name))) = .ok l) (hlen : I.length = T.base) :
    ∃ (renumbering : Nat → Nat) (keep : Nat → Bool),
      OpenRenum T.viewPre (openProg extras l) (impsBefore T.passes.maps I)
        (openImps (openRenOf modOf top o extras l T.s) T.s.imports.length
          (Imp.ofList (impsBefore T.passes.maps I))) renumbering keep ∧
      ∀ st : Millipede.Start, Lin.Kept keep ((viewP T.out T.passes).init st) ∧
        ((viewP T.out T.passes).init st).ren renumbering = (openProg extras l).init st := by
  -- the driver's two checks of the module
  obtain ⟨l₁, hl₁, hall⟩ := driverSplit_openChecked hsplit
  rw [hl] at hl₁; cases hl₁
  have hck := hall T.s (by simpa [srcsOf] using List.mem_map_of_mem (f := (·.s)) hT)
  have hbase : T.base = T.s.imports.length := hC.run.base
  -- the entry function is the module's last function
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.1 htop
  have hkE : T.s.lin[T.s.fns.length]? =
      some ⟨Mod.entrySym, tp.frame, Lin.linT tp.main 0 ++ [.jmp tp.main.len], [], tp.data⟩ := by
    simp [Mod.Src.lin, htp]
  -- the renumbering into `openProg` that keeps the entry function
  have R := Mod.openCheck_renumEntry (Q := openProg extras l)
    (stub := Mod.stubAt (T.out.imports.toArray[·]?) (·.frame0)) hck.check hck.entry rfl
    (I := Imp.ofList (impsBefore T.passes.maps I)) (fun g' => by
      simp only [Imp.ofList, impsBefore, List.getElem?_mapIdx, Option.isSome_map]
      rw [← show I.length = T.s.imports.length from hlen.trans hbase]
      by_cases hg : g' < I.length <;> simp [hg]) hkE rfl
  have hv : T.viewPre = Mod.view T.s.imports.length
      (Mod.stubAt (T.out.imports.toArray[·]?) (·.frame0)) T.s.lin := by
    simp only [Part.viewPre, Part.base, hbase]
  rw [← hv] at R
  refine ⟨_, _, R, fun st => ?_⟩
  -- the kept entry function's start is `openProg`'s start
  rw [Part.view_init hC.run htop st, hbase]
  exact ⟨⟨by simp [linEntry], by simp [linEntry]⟩,
    by simp [linEntry, Lin.State.ren, entryRen, Lin.Prog.init, openProg, Lin.linearizeTab]⟩

/-- The entry module `T` of the driver's split of a program, compiled, calls each import on its
precondition at every step of the open run of its allocated view from a start `st`, and that run
is never stuck, when the open run of `openProg`, the whole program's linearized functions with the
added functions, does so from its start with the view's imports at their new numbers. The view
renumbers into `openProg` (`Part.entryRenum`), so `Part.entryForever` carries the run back. -/
theorem Part.entryOfOpen {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {pT : Program} {parts : List Part} {T : Part} {l : Compile.Lowered}
    {oracle : Oracle} {I : List Imp} {st : Millipede.Start}
    (hsplit : Mod.driverSplit o modOf top extras pT x64Linux = .ok (srcsOf parts)) (hT : T ∈ parts)
    (hC : T.Compiled) (htop : T.s.top.isSome = true)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux pT (extras.map (·.name))) = .ok l)
    (hlen : I.length = T.base) (hr : ImpsReadSig T.out.imports I)
    (hQ : CallsMeet Millipede.X64.costModel (openProg extras l)
      (openImps (openRenOf modOf top o extras l T.s) T.s.imports.length (Imp.ofList (impsBefore T.passes.maps I)))
      oracle ((openProg extras l).init st))
    (hQrun : ∀ n, ∃ u, (osem Millipede.X64.costModel (openProg extras l)
      (openImps (openRenOf modOf top o extras l T.s) T.s.imports.length (Imp.ofList (impsBefore T.passes.maps I)))).run
        oracle ((openProg extras l).init st) n = some u) :
    CallsMeet Millipede.X64.costModel (viewP T.out T.passes) I oracle ((viewP T.out T.passes).init st) ∧
      ∀ n, ∃ u, (osem Millipede.X64.costModel (viewP T.out T.passes) I).run oracle
        ((viewP T.out T.passes).init st) n = some u := by
  obtain ⟨_, _, R, hst⟩ := Part.entryRenum hsplit hT hC htop hl hlen
  obtain ⟨fnT, hfnT⟩ := Part.top_fn hC.run htop
  have hp : T.passes.p ≠ [] := by intro h; rw [h] at hfnT; simp at hfnT
  obtain ⟨hk, hren⟩ := hst st
  rw [Part.view_init hC.run htop st] at hk hren ⊢
  refine Part.entryForever hC hp hlen hr R hk ?_ ?_
  · rw [hren]; exact hQ
  · rw [hren]; exact hQrun

/-- The open run of `openProg` from its start keeps its blocks apart while its calls of imports
meet their preconditions (`OApartWhile`) when the open run of the allocated view of the entry
module `T` does so from its start. The guard carries to the view before the passes
(`Part.apartPre`) and along the renumbering into `openProg` (`Part.entryRenum`, `OpenRenum.apart`). -/
theorem Part.entryApart {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {pT : Program} {parts : List Part} {T : Part} {l : Compile.Lowered}
    {oracle : Oracle} {I : List Imp} {st : Millipede.Start}
    (hsplit : Mod.driverSplit o modOf top extras pT x64Linux = .ok (srcsOf parts)) (hT : T ∈ parts)
    (hC : T.Compiled) (htop : T.s.top.isSome = true)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux pT (extras.map (·.name))) = .ok l)
    (hlen : I.length = T.base) (hr : ImpsReadSig T.out.imports I)
    (hA : OApartWhile Millipede.X64.costModel (viewP T.out T.passes) I oracle ((viewP T.out T.passes).init st)) :
    OApartWhile Millipede.X64.costModel (openProg extras l)
      (openImps (openRenOf modOf top o extras l T.s) T.s.imports.length (Imp.ofList (impsBefore T.passes.maps I)))
      oracle ((openProg extras l).init st) := by
  obtain ⟨_, _, R, hst⟩ := Part.entryRenum hsplit hT hC htop hl hlen
  obtain ⟨fnT, hfnT⟩ := Part.top_fn hC.run htop
  have hp : T.passes.p ≠ [] := by intro h; rw [h] at hfnT; simp at hfnT
  obtain ⟨hk, hren⟩ := hst st
  rw [Part.view_init hC.run htop st] at hk hren hA
  rw [← hren]
  exact R.apart hk (Part.apartPre hC.run hp (by simp [impsBefore, hlen]) (Part.impsBefore_moved hC.run hlen hr)
    (fun _ _ _ h₁ h₂ => by
      simp only [Imp.ofList_apply, impsBefore, List.getElem?_mapIdx, Option.map_eq_some_iff] at h₁
      obtain ⟨_, h, rfl⟩ := h₁; rw [Imp.ofList_apply, h] at h₂; cases h₂; exact Nat.le_refl _)
    (fun _ _ => rfl) (fun _ _ => rfl) hA)

/-- The start of a Flat program `fp` is related to the start of `openProg`, the linearization of
its hoisted form with the added functions `extras` and the entry function's data block `mainData`,
when the added functions leave the hoisted functions at their numbers (`Mod.keepsTab`). Then
`openProg` holds each hoisted function where the linearization of `fp` alone does
(`agrees_hoist`), and its entry function is the same code of the same `main`, so the proof of
`Lin.rel_init` carries over. -/
theorem rel_init_open (fp : Flat.Prog) (mainData : Nat) (extras : FnTable) (start : Millipede.Start)
    (hk : Mod.keepsTab ⟨Flat.hoist fp, mainData⟩ (Mod.withExtras [] extras ⟨Flat.hoist fp, mainData⟩).tab = true) :
    Lin.Rel (openProg extras ⟨Flat.hoist fp, mainData⟩) (fp.init start)
      ((openProg extras ⟨Flat.hoist fp, mainData⟩).init start) := by
  have hag := agrees_openProg fp mainData extras hk
  -- its entry function is `main`'s code
  have hmain : (openProg extras ⟨Flat.hoist fp, mainData⟩).funs[(openProg extras ⟨Flat.hoist fp, mainData⟩).main]? =
      some ⟨"main", fp.frame, Lin.linT (Flat.Tab.hoistS fp.main []).1 0 ++ [.jmp (Lin.Stmt.len fp.main)], [],
        mainData⟩ := by
    simp [openProg, Lin.linearizeTab, Mod.withExtras, Flat.hoist, Lin.len_hoistS]
  refine ⟨rfl, rfl, rfl, rfl, rfl, ⟨[], hag, _, hmain, _, rfl⟩, ?_⟩
  refine Lin.MatchK.stop ⟨_, hmain, [], ?_⟩
  simp only [Flat.Prog.init, Lin.Prog.init, Nat.zero_add, List.append_nil]
  rw [← Lin.len_hoistS fp.main [], ← Lin.linT_length _ 0]; exact List.drop_left' rfl

/-- A halted open Flat state stays where it is: from a state of the run that is halted, every later
state is that state. -/
theorem onextN_halted {costModel : CostModel} {imps : Flat.Callee → Option Imp} {oracle : Oracle}
    {s : Flat.State} {i : Nat} (hw : (onextN costModel imps oracle i s).world.halted = true) :
    ∀ d, onextN costModel imps oracle (i + d) s = onextN costModel imps oracle i s
  | 0 => rfl
  | d + 1 => by
    rw [← Nat.add_assoc, Lin.onextN_succ', onextN_halted hw d]
    simp [onext, hw]

/-- The open Flat run of the lowered reactor of a program `q`, with the imports run as hooks, keeps
its live blocks apart at every step when the open run of a Lin program `P` related to its start
does so while its calls of imports meet their preconditions (`OApartWhile`), and every import's
stack holds its function's data block in `P`.
The proof is by induction on the Flat steps. Up to step `m` the run is guarded, so it meets each
hook's precondition and its accesses lie in live blocks (`Flat.reactorH_hookPre`); while the world
runs, the Lin run follows it (`Lin.orel_run`) to a state related to step `m + 1`, every earlier
Lin call of an import is a Flat one and so meets its precondition, and `OApartWhile` gives the Lin
guard there, which `sepAt_of_rel` carries to the Flat state. A halted Flat state stutters. -/
theorem reactor_sepH {P : Lin.Prog} {q : Program} {imps : Flat.Callee → Option Imp} {I : ImpMap}
    {costModel : CostModel} {oracle : Oracle} {start : Millipede.Start} {t₀ : Lin.State}
    (hM : Lin.ImpsMatch P imps I) (hroot : start.root.size = q.mainData)
    (h₀ : Lin.Rel P ((Flat.lowerProg q).init start) t₀) (hH : Flat.MemHyp q)
    (hIS : Flat.MSoundAt (openRun costModel oracle imps) q.init)
    (hSS : Flat.MSoundAt (openRun costModel oracle imps) q.step)
    (hdata : ∀ g im gf, I g = some im → P.funs[g]? = some gf → gf.data ≤ im.stack)
    (hA : OApartWhile costModel P I oracle t₀) :
    ∀ m, Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) m
      ((Flat.lowerProg q).init start) := by
  let s₀ := (Flat.lowerProg q).init start
  suffices key : ∀ m, ∀ k, k ≤ m → Flat.SepAt (Imp.hooks oracle imps) (onextN costModel imps oracle k s₀) from
    fun m => sepH_open.2 (key m)
  intro m
  induction m with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by omega
    exact sepAt_of_rel hM hdata h₀ (hA 0 _ rfl fun _ _ _ _ _ hlt => absurd hlt (Nat.not_lt_zero _))
  | succ m ih =>
    intro k hk
    rcases Nat.lt_or_ge k (m + 1) with hlt | hge
    · exact ih k (by omega)
    obtain rfl : k = m + 1 := by omega
    -- the guard up to step `m` gives each hook's precondition and the accesses in live blocks
    have hR : ∀ i, i ≤ m → Flat.HookPre (Imp.hooks oracle imps) (onextN costModel imps oracle i s₀) ∧
        ((onextN costModel imps oracle i s₀).world.halted = false →
          Flat.AccIn (onextN costModel imps oracle i s₀)) := fun i hi => by
      rw [onextN_eq_stepHN]
      exact Flat.reactorH_hookPre q costModel oracle _ hH hIS hSS start hroot i
        (sepH_open.2 fun j hj => ih j (by omega))
    cases hwm : (onextN costModel imps oracle m s₀).world.halted with
    | true =>
      -- a halted state stutters
      rw [onextN_halted hwm 1]; exact ih m (Nat.le_refl m)
    | false =>
      -- every earlier state runs, since a halted one would stay halted
      have hrun : ∀ i, i ≤ m → (onextN costModel imps oracle i s₀).world.halted = false := by
        intro i hi
        cases hwi : (onextN costModel imps oracle i s₀).world.halted with
        | false => rfl
        | true =>
          have := onextN_halted hwi (m - i)
          rw [Nat.add_sub_cancel' hi] at this
          rw [this, hwi] at hwm; cases hwm
      obtain ⟨k, u, hu, hRel, hcalls⟩ := Lin.orel_run (costModel := costModel) (oracle := oracle) hM
        (m + 1) s₀ t₀ h₀ fun i hi => Flat.memIn_of_accIn ((hR i (by omega)).2 (hrun i (by omega)))
      -- each earlier Lin call of an import is a Flat one, which meets its precondition
      have hG : OSepAt P I u := hA k u hu fun i x im args d hi hx hxw hix => by
        obtain ⟨j, hj, hc, hRj⟩ := hcalls i x (im, args, d) hi hx hxw hix
        have hc' := hookAt_hooks oracle imps (onextN costModel imps oracle j s₀)
        rw [hc] at hc'
        have hpre := (hR j (by omega)).1 (by rw [← hRj.world]; exact hxw) _ _ _ hc'
        rw [hRj.frame, hRj.mem, hRj.world]
        exact hpre
      exact sepAt_of_rel hM hdata hRel hG

/-- The callee map of the entry module `T`'s imports `imps` in `openProg`: each callee that names an
import of `T` runs that import, moved back from the allocation's entry maps. This is data. -/
noncomputable def entryCallees (modOf : String → String) (top : String) (o : Compile.Options) (extras : FnTable)
    (l : Compile.Lowered) (T : Part) (imps : List Export) : Flat.Callee → Option Imp :=
  openCallees modOf top o extras l T.s (Imp.ofList (impsBefore T.passes.maps (imps.map (Export.imp T.k))))

/-- A Lin state related to a state of the lowered reactor of a program `q` that is related to reactor
step `k + 1` is at a reactor-step boundary. A running state of that step is at the reactor loop
with nothing after it, so the Lin state is at the loop's test `jz 1` with no activation suspended. -/
theorem atBoundary_of_rel {P : Lin.Prog} {q : Program} {oracle : Oracle} {k : Nat} {s : Flat.State}
    {t : Lin.State} (h : Lin.Rel P s t) (hR : Flat.MReactorRel q oracle (k + 1) s) :
    AtBoundary P t := by
  intro hw
  rcases hR.2 with hh | ⟨hcur, hk, -⟩
  · rw [h.world] at hw; rw [hw] at hh; cases hh
  have hc := h.cur
  have hm := h.kont
  rw [hcur] at hc hm; rw [hk] at hm
  obtain ⟨-, hjz, -, -⟩ := hc.while
  obtain ⟨fn, hf, hi⟩ := hjz.fetch1
  refine ⟨?_, fn, _, hf, by simpa [Lin.Stmt.len] using hi⟩
  -- the matched empty continuation, after its leading jumps, is the stop of `main`
  generalize t.stack = stk at hm ⊢
  generalize t.fn = f at hm
  generalize t.pc + Lin.Stmt.len (Flat.memLoop q) = pc at hm
  generalize hK : ([] : List Flat.Kont) = K at hm
  induction hm with
  | stop => rfl
  | jmp _ _ ih => exact ih hK
  | _ => cases hK

/-- From a Lin state reached after `k` open steps and related to state `n` of the open Flat run, the
open Lin run reaches, after at least `k` steps, a state related to every later state `n + d` of
the Flat run, when every running Flat state accesses a live block. A halted Flat state stays where
it is, and a running one is matched by `Lin.orel_run` one step at a time. -/
theorem orel_later {P : Lin.Prog} {imps : Flat.Callee → Option Imp} {I : ImpMap}
    {costModel : CostModel} {oracle : Oracle} {s₀ : Flat.State} {t₀ : Lin.State}
    (hM : Lin.ImpsMatch P imps I)
    (hmi : ∀ m, (onextN costModel imps oracle m s₀).world.halted = false →
      Lin.MemIn (onextN costModel imps oracle m s₀)) :
    ∀ d n k t, (osem costModel P I).run oracle t₀ k = some t →
      Lin.Rel P (onextN costModel imps oracle n s₀) t →
      ∃ k' t', k ≤ k' ∧ (osem costModel P I).run oracle t₀ k' = some t' ∧
        Lin.Rel P (onextN costModel imps oracle (n + d) s₀) t'
  | 0, _, k, t, ht, hR => ⟨k, t, Nat.le_refl _, ht, hR⟩
  | d + 1, n, k, t, ht, hR => by
    obtain ⟨k₁, t₁, hle, h₁, hR₁⟩ := orel_later hM hmi d n k t ht hR
    cases hw : (onextN costModel imps oracle (n + d) s₀).world.halted
    · -- a running state: one Flat step, matched by open Lin steps
      obtain ⟨k₂, t₂, h₂, hR₂, -⟩ := Lin.orel_run (costModel := costModel) (oracle := oracle) hM 1 _ t₁ hR₁
        fun m hm => by obtain rfl : m = 0 := by omega
                       exact hmi _ hw
      refine ⟨k₁ + k₂, t₂, by omega, by rw [Sem.run_add_of h₁]; exact h₂, ?_⟩
      rw [← Nat.add_assoc, Lin.onextN_succ']; exact hR₂
    · -- a halted state stutters
      exact ⟨k₁, t₁, hle, h₁, by rw [← Nat.add_assoc, onextN_halted hw 1]; exact hR₁⟩

/-- The open run of a Lin program `P` from `t₀` has a mark after each reactor step of a program `q`
(`OpenMarks`), when `t₀` is related to the start of `q`'s lowered reactor, each Lin call of an
import is a hooked call of the open Flat run (`Lin.ImpsMatch`), the lowerings of `q`'s `init` and
`step` are sound with the imports run as hooks, and the open Flat run keeps its live blocks apart.
The Flat run's marks (`Flat.reactorH_marks`) are carried to related Lin states by `orel_later`,
which keep the clock and the world, and such a state is at a boundary (`atBoundary_of_rel`). -/
theorem reactor_linMarks {P : Lin.Prog} {q : Program} {imps : Flat.Callee → Option Imp} {I : ImpMap}
    {costModel : CostModel} {oracle : Oracle} {start : Millipede.Start} {t₀ : Lin.State}
    (hM : Lin.ImpsMatch P imps I) (hroot : start.root.size = q.mainData)
    (h₀ : Lin.Rel P ((Flat.lowerProg q).init start) t₀) (hH : Flat.MemHyp q)
    (hIS : Flat.MSoundAt (openRun costModel oracle imps) q.init)
    (hSS : Flat.MSoundAt (openRun costModel oracle imps) q.step)
    (hsep : ∀ m, Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) m
      ((Flat.lowerProg q).init start)) :
    OpenMarks q costModel P I oracle t₀ := by
  let s₀ := (Flat.lowerProg q).init start
  obtain ⟨μF, M⟩ := Flat.reactorH_marks q costModel oracle (Imp.hooks oracle imps) hH hIS hSS start hroot
  -- every running state of the open Flat run accesses a live block
  have hmi : ∀ m, (onextN costModel imps oracle m s₀).world.halted = false →
      Lin.MemIn (onextN costModel imps oracle m s₀) := fun m hw => by
    rw [onextN_eq_stepHN] at hw ⊢
    exact Flat.memIn_of_accIn ((Flat.reactorH_hookPre q costModel oracle _ hH hIS hSS start hroot m
      (hsep m)).2 hw)
  -- Lin marks: a Lin state related to each Flat mark, at run lengths that never decrease
  obtain ⟨μ, h0, hμ⟩ := chain_of_step (fun K a => ∃ t, (osem costModel P I).run oracle t₀ a = some t ∧
      Lin.Rel P (onextN costModel imps oracle (μF K) s₀) t) ⟨t₀, rfl, by rw [M.zero]; exact h₀⟩
    fun K a ⟨t, ht, hR⟩ => by
      obtain ⟨k', t', hle, h', hR'⟩ := orel_later hM hmi (μF (K + 1) - μF K) (μF K) a t ht hR
      rw [Nat.add_sub_cancel' (Nat.le_of_lt (M.lt K))] at hR'
      exact ⟨k', hle, t', h', hR'⟩
  refine ⟨μ, h0, fun K => ?_⟩
  obtain ⟨hle, tK, htK, hRK⟩ := hμ K
  obtain ⟨-, t, ht, hRt⟩ := hμ (K + 1)
  rw [onextN_eq_stepHN] at hRK hRt
  obtain ⟨hrel, hclk⟩ := M.rel K (hsep _)
  refine ⟨hle, t, ht, by rw [hRt.world, hrel.1]; rfl, atBoundary_of_rel hRt hrel, ?_⟩
  simp only [Sem.clockAt, ht, htK]
  show t.clock ≤ tK.clock + _
  rw [hRt.clock, hRK.clock]; exact hclk

/-- Under the hypotheses of `reactor_linMarks`, with imports that extend the events and a Lin run
that is never stuck and calls each import on its precondition, the events after every number of
Lin steps are a prefix of the events of some reactor step of `q`. `Lin.orel_advance` gives a Lin
state related to a Flat state at or past every length of the Lin run, or a halted one, and
`orel_later` carries it to a Lin state related to a later Flat mark, whose events are a reactor
step's; the events grow along the Lin run (`CallsMeet.events`). -/
theorem reactor_linTrace {P : Lin.Prog} {q : Program} {imps : Flat.Callee → Option Imp} {I : ImpMap}
    {costModel : CostModel} {oracle : Oracle} {start : Millipede.Start} {t₀ : Lin.State}
    (hM : Lin.ImpsMatch P imps I) (hroot : start.root.size = q.mainData)
    (h₀ : Lin.Rel P ((Flat.lowerProg q).init start) t₀) (hH : Flat.MemHyp q)
    (hIS : Flat.MSoundAt (openRun costModel oracle imps) q.init)
    (hSS : Flat.MSoundAt (openRun costModel oracle imps) q.step)
    (hsep : ∀ m, Flat.SepH (openRun costModel oracle imps) (Imp.hooks oracle imps) m
      ((Flat.lowerProg q).init start))
    (hI : ImpsExtend I) (hC : CallsMeet costModel P I oracle t₀)
    (hrun : ∀ n, ∃ u, (osem costModel P I).run oracle t₀ n = some u) :
    ∀ n, ∃ m, (osem costModel P I).traceAt oracle t₀ n <+: q.events oracle m := by
  let s₀ := (Flat.lowerProg q).init start
  obtain ⟨μF, M⟩ := Flat.reactorH_marks q costModel oracle (Imp.hooks oracle imps) hH hIS hSS start hroot
  have hmi : ∀ m, (onextN costModel imps oracle m s₀).world.halted = false →
      Lin.MemIn (onextN costModel imps oracle m s₀) := fun m hw => by
    rw [onextN_eq_stepHN] at hw ⊢
    exact Flat.memIn_of_accIn ((Flat.reactorH_hookPre q costModel oracle _ hH hIS hSS start hroot m
      (hsep m)).2 hw)
  -- a Lin state related to a Flat state at or past every length, or a halted one
  have key : ∀ B, ∃ i k t, (osem costModel P I).run oracle t₀ k = some t ∧
      Lin.Rel P (onextN costModel imps oracle i s₀) t ∧ Lin.OCallsRel costModel P I oracle imps t₀ s₀ k ∧
      (B ≤ k ∨ (onextN costModel imps oracle i s₀).world.halted = true) := by
    intro B
    induction B with
    | zero => exact ⟨0, 0, t₀, rfl, h₀, fun _ _ _ hj => absurd hj (Nat.not_lt_zero _), .inl (Nat.le_refl _)⟩
    | succ B ih =>
      obtain ⟨i, k, t, hk, hR, hO, hB⟩ := ih
      by_cases hle : B + 1 ≤ k
      · exact ⟨i, k, t, hk, hR, hO, .inl hle⟩
      rcases hB with hB | hh
      · obtain ⟨i', k', t', a, b, c, d⟩ := Lin.orel_advance hM hmi _ i k t rfl hk hR hO
        exact ⟨i', k', t', a, b, c, d.imp (fun h => by omega) id⟩
      · exact ⟨i, k, t, hk, hR, hO, .inr hh⟩
  -- the Flat marks lie past every length
  have hge : ∀ K, K ≤ μF K := fun K => by
    induction K with
    | zero => exact Nat.zero_le _
    | succ K ih => have := M.lt K; omega
  intro n
  obtain ⟨i, k, t, hk, hR, -, hB⟩ := key n
  -- a later Lin state related to the Flat mark `i + 1`, whose events are reactor step `i`'s
  obtain ⟨k', t', hkk, hk', hR'⟩ := orel_later hM hmi (μF (i + 1) - i) i k t hk hR
  rw [Nat.add_sub_cancel' (Nat.le_trans (Nat.le_succ i) (hge (i + 1)))] at hR'
  rw [onextN_eq_stepHN] at hR'
  have hev : t'.world.events = q.events oracle i := by
    rw [hR'.world, (M.rel i (hsep _)).1.1]; rfl
  refine ⟨i, hev ▸ ?_⟩
  by_cases hn : n ≤ k'
  · obtain ⟨u, hu⟩ := hrun n
    simp only [Sem.traceAt, hu]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact CallsMeet.events hI hC hu d t' hk'
  · -- past `k'` the run is halted at `t`, so it stays there
    have hh : t.world.halted = true := by
      rcases hB with hB | hh
      · omega
      · rw [hR.world]; exact hh
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkk
    rw [Sem.run_add_of hk, ostep_run_halted hh] at hk'
    cases hk'
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hn)
    simp only [Sem.traceAt]
    rw [Nat.add_assoc, Sem.run_add_of hk, ostep_run_halted hh]
    exact List.prefix_refl _

/-- For the entry module `T` of the driver's split of a safe source program `pT`, whose imports
meet their contracts and whose added functions are coherent, the open run of `openProg` from a
start `st`, with the view's imports at their new numbers, calls each import on its precondition and
is never stuck, and when those imports extend the events it has the marks and the trace of the
optimized program's reactor steps (`ORuns`). This holds for every oracle when the optimized
program's `init` and `step` call the added functions by their bodies (`Exp.Coh`), the start's root
block holds the lowered program's entry data and the open run of the allocated view keeps its
blocks apart while its calls of imports meet their preconditions (`OApartWhile`).

The optimized program is safe (`Opt.Sim.safe`) and lowers (`Flat.MemHyp.of_checks`); its `init` and
`step` fit the imports' hooks (`Exp.openHooks_of`, `openCallees_fit`), because the driver refuses
reference calls of added functions from them (`Mod.extrasByValue`), so their lowerings are sound
with the imports run as hooks (`lowerM_sound`, `Exp.hookOk_open`). The driver's check
`Mod.keepsTab` relates the start of the lowered reactor to the start of `openProg`
(`rel_init_open`). Then `reactor_linRuns`, `reactor_linMarks` and `reactor_linTrace` give the open
run of `openProg`. -/
theorem entryOpenProg {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {pT : Program} {parts : List Part} {T : Part} {l : Compile.Lowered}
    {imps : List Export} {st : Millipede.Start}
    (hsplit : Mod.driverSplit o modOf top extras pT x64Linux = .ok (srcsOf parts)) (hT : T ∈ parts)
    (hC : T.Compiled) (htop : T.s.top.isSome = true) (hsafe : pT.Safe)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux pT (extras.map (·.name))) = .ok l)
    (hI : ImpsFromSrc T.k extras T.out.imports (imps.map (Export.imp T.k)))
    (hpins : ImpsPinned T.k extras T.out.imports)
    (hshape : ∀ g e, imps[g]? = some e → ImpShapeW T.k (Compile.x64C T.o) T.out g e)
    (himps : imps.length = T.base) (hcoh : extras.Coh)
    (hci : (Mod.optimized o x64Linux pT (extras.map (·.name))).init.Coh extras) (hcs : (Mod.optimized o x64Linux pT (extras.map (·.name))).step.Coh extras)
    (oracle : Oracle) (hroot : st.root.size = l.mainData)
    (hstk : ImpsBlock extras T.out.imports (imps.map (Export.imp T.k)))
    (hA : OApartWhile Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
      ((viewP T.out T.passes).init st)) :
    let Q := openProg extras l
    let J := openImps (openRenOf modOf top o extras l T.s) T.s.imports.length
      (Imp.ofList (impsBefore T.passes.maps (imps.map (Export.imp T.k))))
    CallsMeet Millipede.X64.costModel Q J oracle (Q.init st) ∧
      (∀ n, ∃ u, (osem Millipede.X64.costModel Q J).run oracle (Q.init st) n = some u) ∧
      (ImpsExtend J → ORuns Millipede.X64.costModel Q J oracle (Q.init st)
        ((Mod.optimized o x64Linux pT (extras.map (·.name))).events oracle)
        ((Mod.optimized o x64Linux pT (extras.map (·.name))).stepSteps oracle Millipede.X64.costModel)) := by
  intro Q J
  -- the imports' hooks fit the added functions
  have hread := impsReadSig_of (ImpShapeW.toAll hshape)
  obtain ⟨l₁, hl₁, hall⟩ := driverSplit_openChecked hsplit
  rw [hl] at hl₁; cases hl₁
  have hmem : T.s ∈ srcsOf parts := by simpa [srcsOf] using List.mem_map_of_mem (f := (·.s)) hT
  obtain ⟨hhook, hrefs⟩ := openCallees_fit (hall T.s hmem) hC hI hread hpins
  have hM := openProg_impsMatch hsplit hT hl (Imp.ofList (impsBefore T.passes.maps (imps.map (Export.imp T.k))))
  have hlen : (imps.map (Export.imp T.k)).length = T.base := by simp [himps]
  -- the guard of `openProg`'s run, and each import's stack holding its function's block there
  have hA' := Part.entryApart hsplit hT hC htop hl hlen hread hA
  have hdata : ∀ n im gf, openImps (openRenOf modOf top o extras l T.s) T.s.imports.length
      (Imp.ofList (impsBefore T.passes.maps (imps.map (Export.imp T.k)))) n = some im →
      (openProg extras l).funs[n]? = some gf → gf.data ≤ im.stack := by
    intro n im gf hn hgf
    obtain ⟨g, sg, hJ, hg, hd⟩ := openProg_impData hsplit hT hC.run hcoh hl hn hgf
    simp only [Imp.ofList_apply, impsBefore, List.getElem?_mapIdx, Option.map_eq_some_iff] at hJ
    obtain ⟨im₀, hI', rfl⟩ := hJ
    obtain ⟨src', hx, hsrc⟩ := hI g im₀ sg hI' hg
    rw [hd src'.fn hx hsrc.slot.wordRet]
    exact hstk g im₀ sg src'.fn hI' hg hx
  -- the driver's checks keep the lowered program's functions in `openProg` and refuse
  -- reference calls of added functions, so of imports, from `init` and `step`
  obtain ⟨l', hl', hk, hbv⟩ := driverSplit_keepsTab hsplit
  rw [hl] at hl'; cases hl'
  have hnone : ∀ name ∈ ((Mod.optimized o x64Linux pT (extras.map (·.name))).init.refCallees extras ++
      (Mod.optimized o x64Linux pT (extras.map (·.name))).step.refCallees extras), ∀ c : Flat.Callee, c.name = name →
      entryCallees modOf top o extras l T imps c = none := by
    intro name hn c hcn
    cases hc : entryCallees modOf top o extras l T imps c with
    | none => rfl
    | some im' =>
      exfalso
      obtain ⟨src, -, -, -, hx, -⟩ := hhook c im' hc
      have := List.all_eq_true.1 hbv name hn
      rw [← hcn, hx] at this; simp at this
  have hri := fun name (hn : name ∈ (Mod.optimized o x64Linux pT (extras.map (·.name))).init.refCallees extras) =>
    hnone name (List.mem_append_left _ hn)
  have hrs := fun name (hn : name ∈ (Mod.optimized o x64Linux pT (extras.map (·.name))).step.refCallees extras) =>
    hnone name (List.mem_append_right _ hn)
  generalize hq : Mod.optimized o x64Linux pT (extras.map (·.name)) = q at hl hci hcs hri hrs ⊢
  have hqs : q.Safe := hq ▸ Opt.Sim.safe (Mod.optimized_sim o x64Linux pT (extras.map (·.name))) hsafe
  -- the lowering of the optimized program
  have hlow : Compile.checks q = true ∧ ∃ fp, Flat.lower q = .ok fp ∧ l = ⟨Flat.hoist fp, q.mainData⟩ := by
    unfold Compile.lowerAt at hl
    split at hl
    · cases hl
    · rename_i hc
      cases hf : Flat.lower q <;> simp [hf, bind, Except.bind, pure, Except.pure] at hl
      exact ⟨by simpa using hc, _, rfl, hl.symm⟩
  obtain ⟨hchk, fp, hfp, rfl⟩ := hlow
  have h₀ : Lin.Rel (openProg extras ⟨Flat.hoist fp, q.mainData⟩) ((Flat.lowerProg q).init st)
      ((openProg extras ⟨Flat.hoist fp, q.mainData⟩).init st) := by
    have hfp' : fp = Flat.lowerProg q := by
      unfold Flat.lower at hfp; split at hfp
      · cases hfp; rfl
      · cases hfp
    have := rel_init_open fp q.mainData extras st hk
    rw [hfp'] at this ⊢; exact this
  have hH : Flat.MemHyp q := Flat.MemHyp.of_checks hfp
    (by simp only [Compile.checks, Bool.and_eq_true] at hchk; exact hchk.2) (checks_lawful hchk) hqs
  have hmo : q.init.memOk = true ∧ q.step.memOk = true := by
    unfold Flat.lower at hfp
    split at hfp
    · rename_i hok; simpa only [Bool.and_eq_true] using hok
    · cases hfp
  -- `init` and `step` lower soundly with the imports run as hooks
  have hsound : ∀ {varTypes : List Ty} {t : Ty} (e : Exp [] varTypes t), e.memOk = true → e.Coh extras →
      (∀ name ∈ e.refCallees extras, ∀ c : Flat.Callee, c.name = name →
        entryCallees modOf top o extras ⟨Flat.hoist fp, q.mainData⟩ T imps c = none) →
      Flat.MSoundAt (openRun Millipede.X64.costModel oracle
        (entryCallees modOf top o extras ⟨Flat.hoist fp, q.mainData⟩ T imps)) e :=
    fun e hm he hr => Flat.lowerM_sound _ e hm (Exp.hookOk_open e (Exp.openHooks_of (k := T.k) hcoh hhook hrefs e he hr))
  -- the open run of `openProg`: never stuck, with the marks and the trace of the reactor steps
  have hIS := hsound q.init hmo.1 hci hri
  have hSS := hsound q.step hmo.2 hcs hrs
  have hsep := reactor_sepH hM hroot h₀ hH hIS hSS hdata hA'
  obtain ⟨hQ, hQrun⟩ := reactor_linRuns hM hroot h₀ hH hIS hSS hsep
  exact ⟨hQ, hQrun, fun hX => ⟨hQ, hQrun, reactor_linMarks hM hroot h₀ hH hIS hSS hsep,
    reactor_linTrace hM hroot h₀ hH hIS hSS hsep hX hQ hQrun⟩⟩

/-- The entry module `T` of the driver's split of a safe source program `pT`, whose imports meet
their contracts and whose added functions are coherent, calls each import on its precondition at
every step of the open run of its allocated view from a start `st`, under the hypotheses of
`entryOpenProg`, which gives the open run of `openProg` that `Part.entryOfOpen` carries to the
view. -/
theorem entryCalls_of_coh {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {pT : Program} {parts : List Part} {T : Part} {l : Compile.Lowered}
    {imps : List Export} {st : Millipede.Start}
    (hsplit : Mod.driverSplit o modOf top extras pT x64Linux = .ok (srcsOf parts)) (hT : T ∈ parts)
    (hC : T.Compiled) (htop : T.s.top.isSome = true) (hsafe : pT.Safe)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux pT (extras.map (·.name))) = .ok l)
    (hI : ImpsFromSrc T.k extras T.out.imports (imps.map (Export.imp T.k)))
    (hpins : ImpsPinned T.k extras T.out.imports)
    (hshape : ∀ g e, imps[g]? = some e → ImpShapeW T.k (Compile.x64C T.o) T.out g e)
    (himps : imps.length = T.base) (hcoh : extras.Coh)
    (hci : (Mod.optimized o x64Linux pT (extras.map (·.name))).init.Coh extras) (hcs : (Mod.optimized o x64Linux pT (extras.map (·.name))).step.Coh extras)
    (oracle : Oracle) (hroot : st.root.size = l.mainData)
    (hstk : ImpsBlock extras T.out.imports (imps.map (Export.imp T.k)))
    (hA : OApartWhile Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
      ((viewP T.out T.passes).init st)) :
    CallsMeet Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k))
      oracle ((viewP T.out T.passes).init st) := by
  obtain ⟨hQ, hQrun, -⟩ := entryOpenProg hsplit hT hC htop hsafe hl hI hpins hshape himps hcoh hci hcs
    oracle hroot hstk hA
  exact (Part.entryOfOpen hsplit hT hC htop hl (by simp [himps]) (impsReadSig_of (ImpShapeW.toAll hshape)) hQ hQrun).1

/-- The entry module `T` of the driver's split of a safe source program `pT`, whose imports meet
their contracts and pin their parameters, calls each import on its precondition at every step of
the open run of its allocated view from every start whose root block holds the lowered program's
entry data, for every oracle, although that run never ends. -/
def EntryCalls.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (pT : Program)
    (parts : List Part) (T : Part) (l : Compile.Lowered) (imps : List Export) (oracle : Oracle)
    (st : Millipede.Start),
    Mod.driverSplit o modOf top extras pT x64Linux = .ok (srcsOf parts) → T ∈ parts → T.Compiled →
    T.s.top.isSome = true → pT.Safe → (Mod.optimized o x64Linux pT (extras.map (·.name))).Coh extras →
    Compile.lowerAt (Mod.optimized o x64Linux pT (extras.map (·.name))) = .ok l →
    ImpsFromSrc T.k extras T.out.imports (imps.map (Export.imp T.k)) →
    ImpsPinned T.k extras T.out.imports →
    (∀ g e, imps[g]? = some e → ImpShapeW T.k (Compile.x64C T.o) T.out g e) →
    imps.length = T.base → st.root.size = l.mainData →
    ImpsBlock extras T.out.imports (imps.map (Export.imp T.k)) →
    OApartWhile Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
      ((viewP T.out T.passes).init st) →
    CallsMeet Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k))
      oracle ((viewP T.out T.passes).init st)

/-- The entry module's calls of imports meet their preconditions when the optimized program calls
each added function with that function's body, by `entryCalls_of_coh`. -/
theorem entryCalls : EntryCalls.Statement := by
  intro o modOf top extras pT parts T l imps oracle st hsplit hT hC htop hsafe hcohP hl hI hpins hshape
    hlen hroot hstk hA
  obtain ⟨hcoh, hci, hcs⟩ := hcohP
  exact entryCalls_of_coh hsplit hT hC htop hsafe hl hI hpins hshape hlen hcoh hci hcs oracle hroot hstk hA

/-- The entry function of the entry module `T` of the driver's split owns the lowered optimized
program's entry data: the allocated view's `main` has the data block of the lowered program's
`main`. The driver's checks renumber the view before the passes into `openProg`, whose entry
function has that block, with the entry function sent to `openProg`'s (`Mod.openCheck_renumEntry`),
and the passes keep each function's block (`Part.viewP_data`). -/
def EntryData.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (pT : Program)
    (parts : List Part) (T : Part) (l : Compile.Lowered),
    Mod.driverSplit o modOf top extras pT x64Linux = .ok (srcsOf parts) → T ∈ parts → T.Compiled →
    T.s.top.isSome = true → Compile.lowerAt (Mod.optimized o x64Linux pT (extras.map (·.name))) = .ok l →
    (viewP T.out T.passes).mainData = l.mainData

/-- The entry module's allocated `main` has the lowered optimized program's entry data block. The
driver's checks renumber the view before the passes into `openProg` with the entry function kept
and sent to `openProg`'s last function, whose block is `l.mainData` (`Mod.openCheck_renumEntry`);
renumbering keeps a function's block, and so do the passes (`Part.viewP_data`). -/
theorem entryData : EntryData.Statement := by
  intro o modOf top extras pT parts T l hsplit hT hC htop hl
  -- the driver's two checks of the module
  obtain ⟨l₁, hl₁, hall⟩ := driverSplit_openChecked hsplit
  rw [hl] at hl₁; cases hl₁
  have hck := hall T.s (by simpa [srcsOf] using List.mem_map_of_mem (f := (·.s)) hT)
  have hbase : T.base = T.s.imports.length := hC.run.base
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.1 htop
  have hkE : T.s.lin[T.s.fns.length]? =
      some ⟨Mod.entrySym, tp.frame, Lin.linT tp.main 0 ++ [.jmp tp.main.len], [], tp.data⟩ := by
    simp [Mod.Src.lin, htp]
  -- the renumbering into `openProg` sends the entry function to its last function
  have R := Mod.openCheck_renumEntry (Q := openProg extras l)
    (stub := Mod.stubAt (T.out.imports.toArray[·]?) (·.frame0)) hck.check hck.entry rfl
    (I := fun g => if g < T.s.imports.length then
      some { mean := fun _ _ bytes w => ⟨[], bytes, w⟩, cost := fun _ _ _ _ => 0, stack := 0 }
      else none)
    (fun g => by by_cases h : g < T.s.imports.length <;> simp [h]) hkE rfl
  have hview : (Mod.view T.s.imports.length (Mod.stubAt (T.out.imports.toArray[·]?) (·.frame0))
      T.s.lin).funs[T.s.imports.length + T.s.fns.length]? =
      some ⟨Mod.entrySym, tp.frame, Lin.linT tp.main 0 ++ [.jmp tp.main.len], [], tp.data⟩ := by
    rw [Mod.view_get]
    simpa [show ¬ T.s.imports.length + T.s.fns.length < T.s.imports.length by omega] using hkE
  obtain ⟨_, hq⟩ := R.funs _ _ (by simp) hview
  simp only [entryRen, openProg, Lin.linearizeTab] at hq
  have hd : tp.data = l.mainData := by
    have := congrArg (Option.map (·.data)) hq
    simpa [Lin.Fn.renN] using this.symm
  -- the passes keep the entry function's block
  obtain ⟨fnT, hfnT⟩ := Part.top_fn hC.run htop
  have hp : T.passes.p ≠ [] := by intro h; rw [h] at hfnT; simp at hfnT
  have hv : T.viewPre = Mod.view T.s.imports.length
      (Mod.stubAt (T.out.imports.toArray[·]?) (·.frame0)) T.s.lin := by
    simp only [Part.viewPre, Part.base, hbase]
  rw [Lin.Prog.mainData, Part.view_main hC.run htop, Part.viewP_data hC.run hp, hv, hbase, hview]
  exact hd

/-- The program that the driver compiles for x64 Linux takes at most the source's steps in each
reactor step: it is the source, or the source after the Core passes (`Config.optimize_pathLe`),
since a division costs at least another primitive in the x64 cost model. -/
theorem optimized_pathLe (o : Compile.Options) (p : Program) (imports : List String) :
    (Mod.optimized o x64Linux p imports).PathLe Millipede.X64.costModel p := by
  unfold Mod.optimized; split
  · exact Opt.Config.optimize_pathLe _ _ _ (by decide) p
  · exact Program.PathLe.refl _ p

/-- The open run of the entry module `T` of the driver's split of a safe source program `pT`, from
every start whose root block holds the entry function's data, with imports whose outcomes and
costs are their Core functions' and whose meanings extend the events (`ImpsExtend`), runs `pT`
(`OpenRuns`) when the added functions are coherent (`Program.Coh`), and the run
keeps its blocks apart while its calls of imports meet their preconditions (`OApartWhile`): it
never gets stuck, has `pT`'s trace and
reaches a reactor-step boundary after each of `pT`'s reactor steps with an open clock that advances
by at most `pT`'s steps of that reactor step. The run follows the lowered reactor of the optimized
program with the imports run as hooks, whose events are the optimized program's and so `pT`'s; the
step bound charges each call of an import its Core function's cost (`ImpsFromSrc`). -/
def EntryRuns.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (pT : Program)
    (parts : List Part) (T : Part) (imps : List Export) (oracle : Oracle) (st : Millipede.Start),
    Mod.driverSplit o modOf top extras pT x64Linux = .ok (srcsOf parts) → T ∈ parts → T.Compiled →
    T.s.top.isSome = true → pT.Safe → imps.length = T.base →
    (∀ g e, imps[g]? = some e → ImpShapeW T.k (Compile.x64C T.o) T.out g e) →
    ImpsFromSrc T.k extras T.out.imports (imps.map (Export.imp T.k)) →
    ImpsPinned T.k extras T.out.imports → ImpsBlock extras T.out.imports (imps.map (Export.imp T.k)) →
    extras.Coh → (Mod.optimized o x64Linux pT (extras.map (·.name))).init.Coh extras →
    (Mod.optimized o x64Linux pT (extras.map (·.name))).step.Coh extras →
    ImpsExtend (imps.map (Export.imp T.k) : ImpMap) →
    st.root.size = (viewP T.out T.passes).mainData →
    OApartWhile Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
      ((viewP T.out T.passes).init st) →
    OpenRuns pT Millipede.X64.costModel (viewP T.out T.passes) (imps.map (Export.imp T.k)) oracle
      ((viewP T.out T.passes).init st)

/-- Imports that extend the events still do so when each is moved back from an entry map
(`impsBefore`), since the moved import reads the same arguments for its meaning and its
precondition. -/
theorem ImpsExtend.before {I : List Imp} (maps : Array (Array RegAlloc.LocMap))
    (hE : ImpsExtend (I : ImpMap)) : ImpsExtend (impsBefore maps I : ImpMap) := by
  intro g im hg oracle vs h w hw hpre
  simp only [Imp.ofList_apply, impsBefore, List.getElem?_mapIdx, Option.map_eq_some_iff] at hg
  obtain ⟨im₀, h₀, rfl⟩ := hg
  exact hE g im₀ (by simpa using h₀) oracle _ h w hw hpre

/-- Imports that extend the events still do so at their new numbers (`openImps`). -/
theorem ImpsExtend.renumbered {I : ImpMap} (renumbering : Nat → Nat) (base : Nat)
    (hE : ImpsExtend I) :
    ImpsExtend (openImps renumbering base I) := by
  intro n im hn
  unfold openImps at hn
  split at hn
  · exact hE _ im hn
  · cases hn

/-- `EntryRuns.Statement` holds. The open run of `openProg` has the marks and the trace of the
optimized program's reactor steps (`entryOpenProg`), since the imports extend the events at their
new numbers. The renumbering carries them back to the view before the passes (`OpenRenum.openRuns`,
`OpenRenum.callsMeet`), the passes to the allocated view (`PassBoundary.chain`), and
`OpenRuns.of_le` passes from the optimized program to `pT`, which has its events (`Opt.Sim.events`)
and takes at least its steps (`optimized_pathLe`). -/
theorem entryRuns : EntryRuns.Statement := by
  intro o modOf top extras pT parts T imps oracle st hsplit hT hC htop hsafe hlen hshape hI hpins hB
    hcoh hci hcs hE hroot hA
  obtain ⟨l, hl, -⟩ := driverSplit_openChecked hsplit
  have hd := entryData o modOf top extras pT parts T l hsplit hT hC htop hl
  have hr := impsReadSig_of (ImpShapeW.toAll hshape)
  have hlen' : (imps.map (Export.imp T.k)).length = T.base := by simp [hlen]
  -- the open run of `openProg` runs the optimized program
  obtain ⟨hQ, -, hO⟩ := entryOpenProg hsplit hT hC htop hsafe hl hI hpins hshape hlen hcoh hci hcs
    oracle (hroot.trans hd) hB hA
  have O := (hO ((hE.before T.passes.maps).renumbered _ _)).openRuns
  -- the renumbering carries it back to the view before the passes
  obtain ⟨_, _, R, hst⟩ := Part.entryRenum hsplit hT hC htop hl hlen'
  obtain ⟨fnT, hfnT⟩ := Part.top_fn hC.run htop
  have hp : T.passes.p ≠ [] := by intro h; rw [h] at hfnT; simp at hfnT
  obtain ⟨hk, hren⟩ := hst st
  rw [← hren] at O hQ
  rw [Part.view_init hC.run htop st] at hk O hQ ⊢
  have OV := ORuns.of_openRuns (R.openRuns hk O) (R.callsMeet hk hQ)
  -- the passes carry it to the allocated view
  have OP := PassBoundary.chain (f' := Flat.Frame.zero) hC hp (by simp [impsBefore, hlen'])
    (Part.impsBefore_moved hC.run hlen' hr)
    (hE.before T.passes.maps) hE (fun _ _ => rfl) (fun _ _ => rfl) OV
  exact OpenRuns.of_le (Opt.Sim.events (Mod.optimized_sim o x64Linux pT (extras.map (·.name))) oracle)
    (fun k => optimized_pathLe o pT (extras.map (·.name)) oracle k) OP.openRuns

/-- The entry module of the driver's split of a safe program runs it in every link that places it,
when the driver's optimized program calls the added functions by their bodies (`Program.Coh`).
The loader's start and the link's facts make an `EntryCtx`, whose calls of
imports meet their preconditions under the machine's placement by `entryCalls`, and
`EntryCtx.sound` concludes from the open run's trace and step bound (`entryRuns`) and its stack
bound (`entryOwnStack`). -/
theorem entryOpen : EntryOpen.Statement := by
  intro o modOf top extras pT parts T imps entry sz hsplit hT hC htop hsafe hcohP hlen hshape hI hpins hS
    hB hX hname hroom symTab Ctx hst hld hh hpl s₀ hctx hstart oracle
  -- the lowered optimized program, whose entry data the view's `main` has
  obtain ⟨l, hl, -⟩ := driverSplit_openChecked hsplit
  have ⟨hcoh, hci, hcs⟩ := hcohP
  have hd := entryData o modOf top extras pT parts T l hsplit hT hC htop hl
  -- the loader's start of the module, whose open run calls each import on its precondition
  have E : EntryCtx T imps symTab Ctx entry sz s₀ :=
    { compiled := hC, top := htop, len := hlen, shape := hshape, stable := hst, loaded := hld,
      holds := hh, ctx := hctx, start := hstart, name := hname, room := hroom, placed := hpl
      calls := fun oracle st hr hA => entryCalls o modOf top extras pT parts T l imps oracle st
        hsplit hT hC htop hsafe hcohP hl hI hpins hshape hlen (hr.trans hd) hB hA }
  exact E.sound oracle
    (fun _ _ _ hA => entryRuns o modOf top extras pT parts T imps oracle _ hsplit hT hC htop hsafe hlen
      hshape hI hpins hB hcoh hci hcs hX (Sel.calleeFn_main_data _) hA)
    (entryOwnStack o modOf top extras pT parts T imps hsplit hT hC htop hsafe hcohP hlen hshape hS)

/-- Modules compiled one at a time, each from its own source, linked into an x64 Linux ELF file give
`compile_sound`'s conclusion for the entry module's source program, as `LinkModules.Statement`
states, where the entry module's split may run under options `oS` other than the link's `o`,
which the split reads only for its Core passes and private copies. The entry module, whose imports are its entry of `linkMods`, runs `pT` in every link that
places it by `entryOpen`, with its imports' contracts and pins from `SrcLink.imps` and
`SrcLink.pinned`, their stacks from `SrcLink.impsStack`, each given `exportRefines`, their growth of the events from
`SrcLink.impsExtend` and its stack room from `entryRoom`, and `LinkFacts.sound` concludes. -/
theorem linkModulesWith (oS o : Compile.Options) (modOf : String → String) (top : String)
    (extrasOf : Nat → FnTable) (pT : Program) (partsT : List Part) (ps : List Part) (T : Part)
    (A : Asm.Prog Millipede.X64.arch) (objs : List Obj) (entry : String) (sz : Nat) (img : Image)
    (bs : List UInt8)
    (hsplit : Mod.driverSplit oS modOf top (extrasOf ps.length) pT x64Linux = .ok (srcsOf partsT))
    (hT : T ∈ partsT) (hsafe : pT.Safe) (hcoh : pT.Coh (extrasOf ps.length))
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none)
    (htop : T.s.top.isSome = true) (L : SrcLink (linkMods (ps ++ [T])) extrasOf)
    (F : LinkFacts ps T o A objs entry sz img bs) :
    SoundFor x64Linux pT bs := by
  -- the entry module's imports are its entry of the link, with contracts read off their sources
  have hlast := linkMods_last ps T
  -- the optimiser keeps the added functions' bodies at their call sites
  have hcoh := Mod.optimized_coh oS x64Linux (p := pT) hcoh
  obtain ⟨hI, hB, -⟩ := SrcLink.imps exportRefines L ps.length T (topImps ps T) hlast
  have hS := SrcLink.impsStack exportStack exportRefines L ps.length T (topImps ps T) hlast
  have hP := SrcLink.pinned exportRefines L ps.length T (topImps ps T) hlast
  have hX := SrcLink.impsExtend L ps.length T (topImps ps T) hlast
  obtain ⟨hlen, hshape⟩ := topImps_shape C F.options F.sigsAgree F.resolves ht F.topResolves
  -- its open bound fits the linker's stack
  have hroom := Nat.le_trans (entryRoom ps T o C F.options F.resolves F.topResolves F.sigsAgree htop
    F.exportsNodup) F.stack
  exact F.sound C ht (entryOpen oS modOf top (extrasOf ps.length) pT partsT T (topImps ps T)
    entry sz hsplit hT (C T List.mem_cons_self) htop hsafe hcoh hlen hshape hI hP hS hB hX F.entryName
    hroom)

/-- `LinkModules.Statement` holds: it is `linkModulesWith` with the split's options the link's. -/
theorem linkModules : LinkModules.Statement :=
  fun o modOf top extrasOf pT partsT ps T A objs entry sz img bs hsplit hT hsafe hcoh C ht htop L F =>
    linkModulesWith o o modOf top extrasOf pT partsT ps T A objs entry sz img bs hsplit hT hsafe hcoh
      C ht htop L F

/-- The link of the modules that the driver splits one source program into. Let `p` be a safe
source program that `Mod.driverSplit` splits, with the added functions `extras`, into the modules
`ps` followed by the module `T` that holds the entry function, each compiled on its own. When the
source program calls each added function with that function's body (`Program.Coh`), each import
resolves to an earlier module's export whose module was given the same added function (`SrcLink`),
and the modules are linked into an x64 Linux ELF file with the facts `LinkFacts`, the file has the
conclusion of `compile_sound` for `p`. It is `linkModules` with every module of the split as one
of the link's modules. -/
theorem link_sound_source {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {ps : List Part} {T : Part}
    {A : Asm.Prog Millipede.X64.arch} {objs : List Obj} {entry : String} {sz : Nat} {img : Image}
    {bs : List UInt8}
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf (ps ++ [T])))
    (hs : p.Safe) (hcoh : p.Coh extras)
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none) (htop : T.s.top.isSome = true)
    (hsrc : SrcLink (linkMods (ps ++ [T])) fun _ => extras)
    (L : LinkFacts ps T o A objs entry sz img bs) :
    SoundFor x64Linux p bs :=
  linkModules o modOf top (fun _ => extras) p (ps ++ [T]) ps T A objs entry sz img bs hsplit
    (by simp) hs hcoh C ht htop hsrc L

/-- `link_sound_source` for a split that adds no functions, whose coherence `Program.coh_nil`
gives. `SrcLink` then holds only for modules without imports, because an import resolves through
the importer's added function of its name. -/
theorem link_sound_source_nil {o : Compile.Options} {modOf : String → String} {top : String}
    {p : Program} {ps : List Part} {T : Part}
    {A : Asm.Prog Millipede.X64.arch} {objs : List Obj} {entry : String} {sz : Nat} {img : Image}
    {bs : List UInt8}
    (hsplit : Mod.driverSplit o modOf top [] p x64Linux = .ok (srcsOf (ps ++ [T])))
    (hs : p.Safe)
    (C : ∀ P ∈ T :: ps, P.Compiled) (ht : ∀ P ∈ ps, P.s.top = none) (htop : T.s.top.isSome = true)
    (hsrc : SrcLink (linkMods (ps ++ [T])) fun _ => [])
    (L : LinkFacts ps T o A objs entry sz img bs) :
    SoundFor x64Linux p bs :=
  link_sound_source hsplit hs (Program.coh_nil _) C ht htop hsrc L

end Millipede.Comp.X64
