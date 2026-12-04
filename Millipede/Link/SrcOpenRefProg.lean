module

public import Millipede.Link.SrcOpenProg
public import Millipede.Link.SrcHoistRef
public import Millipede.Link.SrcOpenRef

@[expose] public section

/-!
# The open program of a reference export

The front splits a library module with `Mod.driverSplitRef`, which adds each export with a
reference view `d` as the hoisted `refAddedCode d`, which has the exit stores for one of the module's own functions (`refExtrasHoist`). This file gives, for such an
export of a module of that split, the facts `OpenProgFacts` that `exportRunRef` takes: the module's
view renumbers into the whole program's linearized functions with the added functions, which holds
`refAddedCode d` compiled at the export's new number.

Theorem map:
- `driverSplitRef_named`, `driverSplitRef_openChecked`: the driver's checks, as for
  `Mod.driverSplit`, read through `unless4_ok`.
- `openProgRef_agrees`: the named table functions agree with `openProgRef`.
- `openLowerRef_prog`: the `OpenProgFacts` of a reference export, from `refExtrasHoist` for the
  table function, `Part.exportFn` and the driver's `Mod.openCheck` for the renumbering, and
  `nameFns_index` for the export's new number.
- `openProgRef_impsMatch`: the name-keyed callee map of `openProgRef`'s imports matches its calls of
  imports, from `Mod.openCheck_named`.
- `exportRunRef_split`: the open Lin call of a reference export of a module of the split ends with
  the Core result (`exportRunRef` with `openLowerRef_prog` and `openProgRef_impsMatch`).
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The whole program's linearized functions with the functions `extras` added to the lowered
program `l` by `Mod.withRefExtras` with the reference views `refs`: the table's functions, then
the entry function. This is data. -/
def openFunsRef (modOf : String → String) (extras : FnTable) (refs : List RefDef) (l : Compile.Lowered) : List Lin.Fn :=
  (Lin.linearizeTab (Mod.withRefExtras [] extras refs (Mod.exitsOf modOf) l).tab l.mainData).funs

/-- The program in which a reference export's body runs open: `openFunsRef` with the lowered
program's data block for the entry function. This is data. -/
def openProgRef (modOf : String → String) (extras : FnTable) (refs : List RefDef) (l : Compile.Lowered) : Lin.Prog :=
  Lin.linearizeTab (Mod.withRefExtras [] extras refs (Mod.exitsOf modOf) l).tab l.mainData

/-- The number in `openProgRef` of each function of the view of module `s`, as the driver's check
`Mod.openCheck` reads it. -/
def openRenOfRef (modOf : String → String) (top : String) (o : Compile.Options) (extras : FnTable)
    (refs : List RefDef) (l : Compile.Lowered) (s : Mod.Src) : Nat → Nat :=
  Mod.openRen (Mod.openIdx (openFunsRef modOf extras refs l))
    (Mod.privatize modOf top o.opt.noInline (Mod.withRefExtras [] extras refs (Mod.exitsOf modOf) l)).origOf s.imports s.lin

/-- The driver accepts its added functions with `Mod.extrasNamed`. -/
theorem driverSplitRef_named {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {refs : List RefDef} {p : Program} {t : Target} {srcs : List Mod.Src}
    (h : Mod.driverSplitRef o modOf top extras refs p t = .ok srcs) : Mod.extrasNamed extras = true := by
  unfold Mod.driverSplitRef at h
  obtain ⟨l, -, h⟩ := Link.bind_ok h
  obtain ⟨u, hc, -⟩ := Link.bind_ok h
  unfold Mod.checkExtras at hc
  split at hc
  · assumption
  · cases hc

/-- What the driver's checks give of a module `s` against `openFunsRef` (proof-only evidence):
`Mod.openCheck` and `Mod.openEntryCheck` hold. -/
structure OpenCheckedRef (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) (refs : List RefDef) (l : Compile.Lowered) (s : Mod.Src) : Prop where
  /-- the view renumbers into the program -/
  check : Mod.openCheck (openFunsRef modOf extras refs l) (Mod.withRefExtras [] extras refs (Mod.exitsOf modOf) l).tab.funs.length
    (Mod.openIdx (openFunsRef modOf extras refs l))
    (Mod.privatize modOf top o.opt.noInline (Mod.withRefExtras [] extras refs (Mod.exitsOf modOf) l)).origOf
    (Mod.byValueCallees extras refs) s = true
  /-- the entry function, when the module holds it, renumbers into the program's -/
  entry : Mod.openEntryCheck (openFunsRef modOf extras refs l) (Mod.withRefExtras [] extras refs (Mod.exitsOf modOf) l).tab.funs.length
    (Mod.openIdx (openFunsRef modOf extras refs l))
    (Mod.privatize modOf top o.opt.noInline (Mod.withRefExtras [] extras refs (Mod.exitsOf modOf) l)).origOf s = true

/-- The driver checks every module it gives against `openFunsRef` (`OpenCheckedRef`). -/
theorem driverSplitRef_openChecked {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {refs : List RefDef} {p : Program} {t : Target} {srcs : List Mod.Src}
    (h : Mod.driverSplitRef o modOf top extras refs p t = .ok srcs) :
    ∃ l, Compile.lowerAt (Mod.optimized o t p (extras.map (·.name))) = .ok l ∧
      ∀ s ∈ srcs, OpenCheckedRef o modOf top extras refs l s := by
  unfold Mod.driverSplitRef at h
  obtain ⟨l, hl, h⟩ := Link.bind_ok h
  obtain ⟨-, -, h⟩ := Link.bind_ok h
  obtain ⟨srcs', -, h⟩ := Link.bind_ok h
  obtain ⟨-, -, -, hc, rfl⟩ := unless4_ok h
  refine ⟨l, hl, fun s hs => ?_⟩
  have := List.all_eq_true.1 hc s hs
  simp only [Bool.and_eq_true] at this
  exact ⟨this.1, this.2⟩

/-- The table functions `fs` whose naming gives the table of `Mod.withRefExtras` agree with
`openProgRef`, which linearizes that table function by function. -/
theorem openProgRef_agrees {extras : FnTable} {refs : List RefDef} {l : Compile.Lowered}
    {fs : List Flat.Tab.Fn} (hfs : Flat.Tab.nameFns fs = (Mod.withRefExtras [] extras refs (Mod.exitsOf modOf) l).tab.funs) :
    Lin.Agrees fs (openProgRef modOf extras refs l) := by
  intro i e hi
  obtain ⟨n, hn, hname⟩ := Lin.nameFns_nameOf hi
  have hlt : i < (Flat.Tab.nameFns fs).length := (List.getElem?_eq_some_iff.1 hn).1
  refine ⟨Lin.linFn { e with name := n }, ?_, rfl, rfl, rfl, hname, rfl⟩
  simp only [openProgRef, Lin.linearizeTab, ← hfs]
  rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, hn]; rfl

/-- What the driver's split needs of a reference export for its open program (proof-only
evidence): the added functions are coherent, the export's function `f` is one of them with the
reference view `d` among `refs`, and the table gives each reference view's name its function. -/
structure RefExportAdded (extras : FnTable) (refs : List RefDef) (f : FnDef) (d : RefDef) : Prop where
  /-- the added functions are coherent -/
  coh : extras.Coh
  /-- the export's function is added -/
  mem : f ∈ extras
  /-- `d` is the export's reference view -/
  view : RefDef.find? refs f.name = some d
  /-- each reference view of an added function is the added function of its name -/
  views : ∀ f' ∈ extras, ∀ d', RefDef.find? refs f'.name = some d' → extras.get? d'.name = some d'.toFnDef

/-- For an export of a module of the driver's split whose function has the reference view `d`,
the module's view before the passes renumbers into `openProgRef`, which holds `refAddedCode d`
compiled at the new number of the export's function, with the frame, return operands and block of
`d`'s self call, and a self-jump. The table lowering holds the hoisted `refAddedCode d` as table
function `g` (`refExtrasHoist`); the module's function of the export is a table function of the
same name (`Part.exportFn`), and the driver's check finds a table function of that name at its new
number, which is `g` because the naming gives no other function that name (`nameFns_index`). -/
theorem openLowerRef_prog {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {refs : List RefDef} {p : Program} {parts : List Part} {P : Part}
    {f : FnDef} {d : RefDef} {j : Nat} {sg : Mod.Sig} {l : Compile.Lowered} {I : List Imp}
    (hsplit : Mod.driverSplitRef o modOf top extras refs p x64Linux = .ok (parts.map (·.s)))
    (hP : P ∈ parts) (run : Mod.ModRun (Mod.x64Tgt P.o) P.o P.s P.out P.passes)
    (A : RefExportAdded extras refs f d)
    (hexp : P.out.exports[j]? = some sg) (hsrc : sg.name = d.name)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux p (extras.map (·.name))) = .ok l)
    (hlen : I.length = P.base) :
    OpenProgFacts P.viewPre (openProgRef modOf extras refs l) (Imp.ofList (impsBefore P.passes.maps I))
      (openImps (openRenOfRef modOf top o extras refs l P.s) P.s.imports.length
        (Imp.ofList (impsBefore P.passes.maps I)))
      (openRenOfRef modOf top o extras refs l P.s) (Mod.openKeep P.s.imports.length P.s.lin) (P.base + j)
      (refAddedCode d (Mod.exitsOf modOf d.name)) (refKey d).ret (refKey d).fr ((refKey d).n + d.body.ownData) := by
  -- the driver's checks of the module
  obtain ⟨l', hl', hall⟩ := driverSplitRef_openChecked hsplit
  rw [hl] at hl'; cases hl'
  have C := hall P.s (List.mem_map_of_mem hP)
  have hbase : P.base = P.s.imports.length := run.base
  -- the added functions' names and bodies, from the driver's check
  have hnamed := driverSplitRef_named hsplit
  simp only [Mod.extrasNamed, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hnamed
  obtain ⟨hnodup, hallx⟩ := hnamed
  obtain ⟨⟨⟨⟨hmem, -⟩, hent⟩, hhash⟩, hpct⟩ := hallx f A.mem
  have hget : ∀ f' ∈ extras, extras.get? f'.name = some f' := fun f' hf' =>
    FnTable.get?_of_mem extras (List.pairwise_map.mp hnodup) f' hf'
  -- `f` is the function its view `d` is, under `d`'s name
  have hfd : f = d.toFnDef := by
    have h1 := hget f A.mem
    have hn : d.name = f.name := by simpa using List.find?_some A.view
    rw [← hn, A.views f A.mem d A.view] at h1
    exact (Option.some.inj h1).symm
  have hdn : d.name = f.name := by rw [hfd]; rfl
  have hdm : d.body.memOk = true := by rw [hfd] at hmem; exact hmem
  -- the export's function in the table lowering
  obtain ⟨g, fs, hfs, hg, hfix⟩ := refExtrasHoist [] extras refs (Mod.exitsOf modOf) l (by simpa using A.coh)
    ⟨fun f' hf' => by simpa using hget f' hf', fun f' hf' d' hd' => by simpa using A.views f' hf' d' hd'⟩
    A.mem A.view hdm
  have hA : Lin.Agrees fs (openProgRef modOf extras refs l) := openProgRef_agrees hfs
  -- the export's module function, kept, is at table function `g`
  have hentry : d.name ≠ Mod.entrySym := by rw [hdn]; simpa using hent
  obtain ⟨hj, hfname, hlin⟩ := Part.exportFn run hexp hsrc hentry
  have hkeep : Mod.openKeep P.s.imports.length P.s.lin (P.s.imports.length + j) = true := by
    simp only [Mod.openKeep, Nat.add_sub_cancel_left, hlin]
    simpa [Lin.linFn, hfname] using hentry
  have F := Mod.openCheck_fn C.check hlin hkeep
  obtain ⟨fn', hq, hname', -⟩ := F.fnAt
  have hrg : openRenOfRef modOf top o extras refs l P.s (P.base + j) = g := by
    rw [hbase]
    show Mod.openRen (Mod.openIdx (openFunsRef modOf extras refs l))
      (Mod.privatize modOf top o.opt.noInline (Mod.withRefExtras [] extras refs (Mod.exitsOf modOf) l)).origOf P.s.imports P.s.lin
      (P.s.imports.length + j) = g
    have hlt := F.lt
    generalize Mod.openRen (Mod.openIdx (openFunsRef modOf extras refs l))
      (Mod.privatize modOf top o.opt.noInline (Mod.withRefExtras [] extras refs (Mod.exitsOf modOf) l)).origOf P.s.imports P.s.lin
      (P.s.imports.length + j) = r at hq hlt ⊢
    simp only [openFunsRef, Lin.linearizeTab] at hq
    rw [List.getElem?_append_left (by simpa using hlt), List.getElem?_map, ← hfs] at hq
    cases hn : (Flat.Tab.nameFns fs)[r]? with
    | none => rw [hn] at hq; cases hq
    | some e =>
      rw [hn] at hq; cases hq
      refine nameFns_index hg (by rw [hdn]; simpa using hhash) hn ?_
      have hp : '%' ∉ d.name.toList := by rw [hdn]; simpa using hpct
      simpa [Lin.linFn, Mod.origName, hfname, hp] using hname'
  refine ⟨?_, by rw [hbase]; exact hkeep, ?_, ⟨_, _, Lin.jmpSelf_linearizeTab _ _⟩, ?_, ?_⟩
  · -- the renumbering, from the check
    have hv : P.viewPre = Mod.view P.s.imports.length
        (Mod.stubAt (P.out.imports.toArray[·]?) (·.frame0)) P.s.lin := by
      simp only [Part.viewPre, Part.base, hbase]
    rw [hv]
    refine Mod.openCheck_renum (Q := openProgRef modOf extras refs l) C.check rfl fun g' => ?_
    simp only [Imp.ofList, impsBefore, List.getElem?_mapIdx, Option.isSome_map]
    rw [← show I.length = P.s.imports.length from hlen.trans hbase]
    by_cases hg : g' < I.length <;> simp [hg]
  · -- the export's body at table function `g`
    rw [hrg]
    obtain ⟨lfn, hlfn, -, hcode, hlret, -, -⟩ := hA g _ hg
    refine ⟨lfn, ⟨hlfn, ⟨fs, by rw [hfix]; exact hA, lfn, hlfn, [.ret], by rw [hcode]; rfl⟩,
      lfn, hlfn, [], ?_⟩, hlret⟩
    rw [hcode, List.drop_left']
    · rfl
    · rw [Lin.linT_length, Lin.len_hoistS]
  · -- the export's function, whole
    rw [hrg]
    obtain ⟨lfn, hlfn, hlfr, hcode, -, -, -⟩ := hA g _ hg
    exact ⟨lfn, fs, hlfn, by rw [hfix]; exact hA, hlfr, hcode⟩
  · -- the export's function's block
    rw [hrg]
    obtain ⟨lfn, hlfn, -, -, -, -, hld⟩ := hA g _ hg
    exact ⟨lfn, hlfn, hld⟩

/-- The callee map of `openProgRef`'s imports, keyed by name, matches its calls of imports, because
the driver's check names each import apart (`Mod.openCheck_named`). -/
theorem openProgRef_impsMatch {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {refs : List RefDef} {p : Program} {parts : List Part} {P : Part}
    {l : Compile.Lowered}
    (hsplit : Mod.driverSplitRef o modOf top extras refs p x64Linux = .ok (parts.map (·.s))) (hP : P ∈ parts)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux p (extras.map (·.name))) = .ok l) (I : ImpMap) :
    Lin.ImpsMatch (openProgRef modOf extras refs l)
      (openCalleeImps (openFunsRef modOf extras refs l)
        (openImps (openRenOfRef modOf top o extras refs l P.s) P.s.imports.length I))
      (openImps (openRenOfRef modOf top o extras refs l P.s) P.s.imports.length I) := by
  obtain ⟨l', hl', hall⟩ := driverSplitRef_openChecked hsplit
  rw [hl] at hl'; cases hl'
  exact impsMatch_named (P := openProgRef modOf extras refs l)
    (Mod.openCheck_named (hall P.s (List.mem_map_of_mem hP)).check I)

/-- The open Lin call of an export with reference view `d` of a module of the driver's split, in
the module's view before the passes, ends and meets its imports' preconditions from an entry with
frame `G`, the root block and memory of `start` and the lent blocks `lent`, when the call keeps its
blocks apart and every import's stack holds its function's data block. Its outcome comes from an
open Flat state within the Core body's steps that holds the Core result (`RefEnd`). The split's
program holds `refAddedCode d` at the export's new number (`openLowerRef_prog`), its imports match
the name-keyed callee map (`openProgRef_impsMatch`), and `exportRunRef` runs the code. -/
theorem exportRunRef_split {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {refs : List RefDef} {p : Program} {parts : List Part} {P : Part}
    {f : FnDef} {d : RefDef} {j : Nat} {sg : Mod.Sig} {l : Compile.Lowered} {I : List Imp}
    (hsplit : Mod.driverSplitRef o modOf top extras refs p x64Linux = .ok (parts.map (·.s)))
    (hP : P ∈ parts) (run : Mod.ModRun (Mod.x64Tgt P.o) P.o P.s P.out P.passes)
    (A : RefExportAdded extras refs f d)
    (hexp : P.out.exports[j]? = some sg) (hsrc : sg.name = d.name)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux p (extras.map (·.name))) = .ok l)
    (hlen : I.length = P.base)
    (hdata : ∀ g im gf, openImps (openRenOfRef modOf top o extras refs l P.s) P.s.imports.length
        (Imp.ofList (impsBefore P.passes.maps I)) g = some im →
      (openProgRef modOf extras refs l).funs[g]? = some gf → gf.data ≤ im.stack)
    {oracle : Oracle} {start : Millipede.Start} {lent : List Block} {ext : Nat → Option Nat}
    {env : Env d.params} {G : Frame} {w : World}
    (R : RefRootEntry (openRun Millipede.X64.costModel oracle
      (openCalleeImps (openFunsRef modOf extras refs l)
        (openImps (openRenOfRef modOf top o extras refs l P.s) P.s.imports.length
          (Imp.ofList (impsBefore P.passes.maps I))))) d start lent ext env G w)
    (hpad : PadExitOk d ext)
    (hA : OApartWhile Millipede.X64.costModel P.viewPre (Imp.ofList (impsBefore P.passes.maps I)) oracle
      (linEntry (P.base + j) G start.heap w (Blocks.lending start lent))) :
    ∃ s : Flat.State,
      OReturns Millipede.X64.costModel P.viewPre (Imp.ofList (impsBefore P.passes.maps I)) oracle
        (P.base + j) G start.heap w (Blocks.lending start lent)
        ⟨(refKey d).ret.map (·.eval s.frame), s.mem, s.world⟩ s.clock ∧
      CallsMeet Millipede.X64.costModel P.viewPre (Imp.ofList (impsBefore P.passes.maps I)) oracle
        (linEntry (P.base + j) G start.heap w (Blocks.lending start lent)) ∧
      s.clock ≤ (d.body.exec oracle .nil Millipede.X64.costModel .nil (Hb.of !d.outs.isEmpty) env w).steps ∧
      RefEnd d start lent ext G
        (d.body.exec oracle .nil Millipede.X64.costModel .nil (Hb.of !d.outs.isEmpty) env w) s :=
  exportRunRef (openLowerRef_prog hsplit hP run A hexp hsrc hl hlen)
    (openProgRef_impsMatch hsplit hP hl _) hdata R (fun _ => hpad) hA

end Millipede.Comp.X64
