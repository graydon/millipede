module

public import Millipede.Link.LinkFacts
public import Millipede.Link.SrcLink
public import Millipede.Link.SrcMain
public import Millipede.Link.SrcStack
public import Millipede.Link.SrcOpenLower
public import Millipede.Link.SrcLock
public import Millipede.Link.EntryTrace

@[expose] public section

/-!
# The stack bound of the entry module within the source's

The entry module of the driver's split runs the whole program's `main`, in which a call of an
import counts the stack that the import declares. When each import declares a stack within the
charge of its Core function, the entry function's open bound is within `Program.stackOwn` of the
source program, the bound of a program compiled as a whole, when the driver's optimized program
calls each added function with that function's body (`Program.Coh`).

The theorem map:
- `Flat.lowerProg_callBytesH` bounds the hooked call measure of the lowered `main` by Core's
  measure of `init` and `step`, from `Flat.lowerM_callBytesH`.
- `hookStacks_le_core` says each hooked name is an added function whose charge covers the import's
  stack, and no added function's reference call is hooked.
- `entryOwnStack` proves `EntryOwnStack.Statement`: the allocated view's
  bound is within the bound before the passes (`viewP_needsOpen_le`), which renumbers into
  `openProg`'s entry function (`Mod.openCheck_renumEntry`), whose code is the hoisted `main`
  (`hoist_needsOpen_le`); its frame, block and measure are within the optimized program's
  `stackOwn`, which the optimizer keeps within the source's (`Opt.Sim.stackOwn_le`).
-/

namespace Millipede.Flat

/-- The hooked call measure of a lowered program's `main` is within the larger Core stack measure
with own data of `init` and `step`, when every hooked call in them charges at least its hook. -/
theorem lowerProg_callBytesH (frameModel : FrameModel) (hooks : String → Option Nat) (p : Program)
    (hi : p.init.StackHooks frameModel hooks) (hs : p.step.StackHooks frameModel hooks) :
    (lowerProg p).main.callBytesH frameModel hooks ≤
      max (p.init.ownStackBytes frameModel) (p.step.ownStackBytes frameModel) := by
  have := lowerM_callBytesH frameModel hooks p.init hi .none [] p.State.size 0
  have := lowerM_callBytesH frameModel hooks p.step hs (.whole 0) [.own 0] p.State.size 0
  have := lowerM_callBytesH frameModel hooks p.step hs .none [.own 0] (p.State.size + p.State.size)
    p.State.size
  simp only [lowerProg, stepCode, Stmt.callBytesH]
  split <;> simp [Stmt.callBytesH, Stmt.callBytesH_of_cb] <;> omega

end Millipede.Flat

namespace Millipede.Comp.X64

open Millipede.Mod
open Millipede.Flat (Stmt.callBytesH)

/-- The driver's split of a program with added functions `extras` succeeds only when the added
functions call each other by their bodies and the optimized program's `init` and `step` call each
added function with that function's body (`Program.Coh`). The Core passes rewrite the body of a
function the program calls at its call sites, so with added functions the optimized program's copy
of one differs from it, and the statement holds only once the driver optimizes the added functions
together with the program. `Program.coh_nil` proves it with no added functions, and
`linkModules` takes it of its one split as a hypothesis. -/
def DriverCoh.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable)
    (pT : Program) (srcs : List Src),
    Mod.driverSplit o modOf top extras pT x64Linux = .ok srcs →
    (Mod.optimized o x64Linux pT).Coh extras

/-- The open bound of the entry module `T` of the driver's split of a safe source program `pT`, with
imports whose declared stacks lie within their Core functions' charges (`ImpsStack`), is within the
stack that `pT` charges for its own frames, when the optimized program calls each added function
with that function's body (`Program.Coh`). -/
def EntryOwnStack.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (pT : Program)
    (parts : List Part) (T : Part) (imps : List Export),
    Mod.driverSplit o modOf top extras pT x64Linux = .ok (srcsOf parts) → T ∈ parts → T.Compiled →
    T.s.top.isSome = true → pT.Safe → (Mod.optimized o x64Linux pT).Coh extras → imps.length = T.base →
    (∀ g e, imps[g]? = some e → ImpShape T.k (Compile.x64C T.o) T.out g e) →
    ImpsStack extras T.out.imports (imps.map (Export.imp T.k)) →
    openBound T.k (Compile.x64C T.o) (viewP T.out T.passes) imps (viewP T.out T.passes).main ≤
      pT.stackOwn x64Linux.frameModel

/-- In `openProg`, a name that the imports of a compiled module `P` of the driver's split hook is
an added function whose Core charge covers the import's declared stack, when the imports `I`
declare stacks within their Core functions' charges (`ImpsStack`); and no name that an added
function calls with reference arguments is hooked. The driver's check `Mod.openCheck` places each
import at the added function of its name, which no added function calls by reference. -/
theorem hookStacks_le_core {o : Compile.Options} {modOf : String → String} {top : String}
    {extras : FnTable} {p : Program} {parts : List Part} {P : Part} {l : Compile.Lowered}
    {I : List Imp}
    (hsplit : Mod.driverSplit o modOf top extras p x64Linux = .ok (parts.map (·.s))) (hP : P ∈ parts)
    (run : ModRun (x64Tgt P.o) P.o P.s P.out P.passes)
    (hl : Compile.lowerAt (Mod.optimized o x64Linux p) = .ok l)
    (hS : ImpsStack extras P.out.imports I) :
    (∀ (name : String) (st : Nat),
      hookStacks (openProg extras l).funs (openImps (openRenOf modOf top o extras l P.s)
        P.s.imports.length (Imp.ofList (impsBefore P.passes.maps I))) name = some st →
      ∃ f, extras.get? name = some f ∧ st ≤ f.coreStack x64Linux.frameModel) ∧
    ∀ f ∈ extras, ∀ name ∈ f.body.refCallees extras,
      hookStacks (openProg extras l).funs (openImps (openRenOf modOf top o extras l P.s)
        P.s.imports.length (Imp.ofList (impsBefore P.passes.maps I))) name = none := by
  obtain ⟨l', hl', hall⟩ := driverSplit_openChecked hsplit
  rw [hl] at hl'; cases hl'
  have hck := hall P.s (List.mem_map_of_mem hP)
  refine ⟨fun name st hst => ?_, fun f hf name hn => ?_⟩
  · -- the hooked import's function is the added function of its name
    simp only [hookStacks, Option.map_eq_some_iff] at hst
    obtain ⟨im', hc, rfl⟩ := hst
    obtain ⟨g, fn, hg, hIg, hfn, hname⟩ := openCalleeImps_some hc
    simp only at hname
    obtain ⟨fn', hfn', hnm', -⟩ := Mod.openCheck_import hck.check hg
    unfold openRenOf at hfn; change (openFuns extras l)[_]? = some fn at hfn
    rw [hfn] at hfn'; cases hfn'
    have hb : g < P.out.imports.length := by rw [run.base]; exact hg
    obtain ⟨sg', hsg⟩ : ∃ sg', P.out.imports[g]? = some sg' := ⟨_, List.getElem?_eq_getElem hb⟩
    have hsn : sg'.name = P.s.imports.getD g "" := by
      rw [← run.names, List.getD_eq_getElem?_getD, List.getElem?_map, hsg]; rfl
    simp only [Imp.ofList_apply, impsBefore, List.getElem?_mapIdx, Option.map_eq_some_iff] at hIg
    obtain ⟨im, hig, rfl⟩ := hIg
    obtain ⟨f, hf, hst⟩ := hS g im sg' hig hsg
    refine ⟨f, by rw [← hname, hnm', ← hsn]; exact hf, ?_⟩
    simpa [Imp.before, ImpStack] using hst
  · -- a name an added function calls by reference is no import's, by the check
    cases hc : hookStacks (openProg extras l).funs (openImps (openRenOf modOf top o extras l P.s)
        P.s.imports.length (Imp.ofList (impsBefore P.passes.maps I))) name with
    | none => rfl
    | some st =>
      exfalso
      simp only [hookStacks, Option.map_eq_some_iff] at hc
      obtain ⟨im', hc, -⟩ := hc
      obtain ⟨g, fn, hg, -, hfn, hname⟩ := openCalleeImps_some hc
      simp only at hname
      obtain ⟨fn', hfn', -, hnr⟩ := Mod.openCheck_import hck.check hg
      unfold openRenOf at hfn; change (openFuns extras l)[_]? = some fn at hfn
      rw [hfn] at hfn'; cases hfn'
      exact hnr (by rw [hname]; exact List.mem_flatMap.2 ⟨f, hf, hn⟩)

/-- `openProg` holds the hoisted functions of a lowered program at their numbers, so it agrees with
the functions that hoisting `main` adds, when the added functions leave the hoisted functions where
they are (`Mod.keepsTab`). -/
theorem agrees_openProg (fp : Flat.Prog) (mainData : Nat) (extras : FnTable)
    (hk : Mod.keepsTab ⟨Flat.hoist fp, mainData⟩ (Mod.withExtras [] extras ⟨Flat.hoist fp, mainData⟩).tab = true) :
    Lin.Agrees (Flat.Tab.hoistS fp.main []).2 (openProg extras ⟨Flat.hoist fp, mainData⟩) := by
  -- the table with the added functions starts with the hoisted functions
  have htake : ((Mod.withExtras [] extras ⟨Flat.hoist fp, mainData⟩).tab.funs.take
      (Flat.hoist fp).funs.length) = (Flat.hoist fp).funs := by
    simpa [Mod.keepsTab] using hk
  have hlen : (Flat.hoist fp).funs.length ≤ (Mod.withExtras [] extras ⟨Flat.hoist fp, mainData⟩).tab.funs.length := by
    have := congrArg List.length htake
    simp only [List.length_take] at this; omega
  -- each hoisted function is the linearized function at its number
  intro i e hi
  obtain ⟨fn, hfn, h1, h2, h3, h4⟩ := Lin.agrees_hoist fp mainData i e hi
  refine ⟨fn, ?_, h1, h2, h3, h4⟩
  have hi' : i < (Flat.hoist fp).funs.length := by
    have := (List.getElem?_eq_some_iff.1 hi).1
    simpa [Flat.hoist, Flat.Tab.nameFns_length] using this
  have hw : i < (Mod.withExtras [] extras ⟨Flat.hoist fp, mainData⟩).tab.funs.length := by omega
  simp only [Lin.linearize, Lin.linearizeTab] at hfn
  rw [List.getElem?_append_left (by simpa using hi'), List.getElem?_map] at hfn
  have hget := (List.getElem?_take_of_lt
    (l := (Mod.withExtras [] extras ⟨Flat.hoist fp, mainData⟩).tab.funs) hi').symm
  rw [htake] at hget
  simp only [openProg, Lin.linearizeTab]
  rw [List.getElem?_append_left (by simpa using hw), List.getElem?_map, hget]
  exact hfn

/-- The open bound of the entry function of the entry module of the driver's split of a program,
whose imports declare stacks within their Core functions' charges, is within the stack that the
source program charges for its own frames, when the driver's optimized program calls the added
functions by their bodies (`Program.Coh`).

The allocated view's bound is within the bound before the passes (`viewP_needsOpen_le`). The view
renumbers into `openProg` with its entry function sent to `openProg`'s, which has the lowered
`main`'s frame and block and the hoisted `main` as its code, so the bound is within that frame and
block plus the hooked call measure of `main` (`needsOpen_le_of_code`, `hoist_needsOpen_le`).
The measure is within Core's measure of `init` and `step` (`Flat.lowerProg_callBytesH`), because
each hooked call is of an added function whose charge covers the import's stack. That sum is within
the optimized program's `stackOwn`, which is within the source's. -/
theorem entryOwnStack : EntryOwnStack.Statement := by
  intro o modOf top extras pT parts T imps hsplit hT hC htop hsafe hcohP hlen hshape hS
  have hIlen : (imps.map (Export.imp T.k)).length = T.base := by simp [hlen]
  obtain ⟨hcoh, hci, hcs⟩ := hcohP
  -- the passes keep the entry function's bound
  obtain ⟨fnT, hfnT⟩ := Part.top_fn hC.run htop
  have s1 := viewP_needsOpen_le hC.run hIlen hfnT
  unfold openBound
  rw [Part.view_main hC.run htop]
  refine Nat.le_trans s1 ?_
  rw [← needsOpen_impsBefore x64Linux.frameModel T.passes.maps]
  -- the driver's checks of the module, and the renumbering that keeps its entry function
  obtain ⟨l, hl, hk, hbv⟩ := driverSplit_keepsTab hsplit
  obtain ⟨l₁, hl₁, hall⟩ := driverSplit_openChecked hsplit
  rw [hl] at hl₁; cases hl₁
  have hmem : T.s ∈ srcsOf parts := by simpa [srcsOf] using List.mem_map_of_mem (f := (·.s)) hT
  have hck := hall T.s hmem
  have hbase : T.base = T.s.imports.length := hC.run.base
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.1 htop
  have hkE : T.s.lin[T.s.fns.length]? =
      some ⟨Mod.entrySym, tp.frame, Lin.linT tp.main 0 ++ [.jmp tp.main.len], [], tp.data⟩ := by
    simp [Mod.Src.lin, htp]
  have R := Mod.openCheck_renumEntry (Q := openProg extras l)
    (stub := Mod.stubAt (T.out.imports.toArray[·]?) (·.frame0)) hck.check hck.entry rfl
    (I := Imp.ofList (impsBefore T.passes.maps (imps.map (Export.imp T.k)))) (fun g' => by
      simp only [Imp.ofList, impsBefore, List.getElem?_mapIdx, Option.isSome_map]
      rw [← show (imps.map (Export.imp T.k)).length = T.s.imports.length from hIlen.trans hbase]
      by_cases hg : g' < imps.length <;> simp [hg]) hkE rfl
  have hv : T.viewPre = Mod.view T.s.imports.length
      (Mod.stubAt (T.out.imports.toArray[·]?) (·.frame0)) T.s.lin := by
    simp only [Part.viewPre, Part.base, hbase]
  rw [← hv] at R
  have hJ : ImpsNamed (openProg extras l).funs (openImps (openRenOf modOf top o extras l T.s)
      T.s.imports.length (Imp.ofList (impsBefore T.passes.maps (imps.map (Export.imp T.k))))) :=
    Mod.openCheck_named hck.check _
  obtain ⟨hooked, refs⟩ := hookStacks_le_core hsplit hT hC.run hl hS
  -- the lowering of the optimized program
  generalize hq : Mod.optimized o x64Linux pT = q at hl hci hcs hbv
  have hlow : ∃ fp, Flat.lower q = .ok fp ∧ l = ⟨Flat.hoist fp, q.mainData⟩ := by
    unfold Compile.lowerAt at hl
    split at hl
    · cases hl
    · cases hf : Flat.lower q <;> simp [hf, bind, Except.bind, pure, Except.pure] at hl
      exact ⟨_, rfl, hl.symm⟩
  obtain ⟨fp, hfp, rfl⟩ := hlow
  have hfp' : fp = Flat.lowerProg q := by
    unfold Flat.lower at hfp; split at hfp
    · cases hfp; rfl
    · cases hfp
  subst hfp'
  have hag := agrees_openProg (Flat.lowerProg q) q.mainData extras hk
  -- the view's entry function is `openProg`'s, whose code is the hoisted `main`
  have hvE : T.viewPre.funs[T.s.imports.length + T.s.fns.length]? =
      some ⟨Mod.entrySym, tp.frame, Lin.linT tp.main 0 ++ [.jmp tp.main.len], [], tp.data⟩ := by
    rw [hv, view_get, ite_eq_right (by omega)]; simpa using hkE
  have hkept : (fun g => Mod.openKeep T.s.imports.length T.s.lin g ||
      g == T.s.imports.length + T.s.fns.length) (T.s.imports.length + T.s.fns.length) = true := by
    simp
  obtain ⟨n, hn⟩ := R.funs _ _ hkept hvE
  have hmainQ : (openProg extras ⟨Flat.hoist (Flat.lowerProg q), q.mainData⟩).funs[
      (Mod.withExtras [] extras ⟨Flat.hoist (Flat.lowerProg q), q.mainData⟩).tab.funs.length]? =
      some ⟨"main", (Flat.lowerProg q).frame, Lin.linT (Flat.Tab.hoistS (Flat.lowerProg q).main []).1 0 ++
        [.jmp (Lin.Stmt.len (Flat.lowerProg q).main)], [], q.mainData⟩ := by
    simp [openProg, Lin.linearizeTab, Mod.withExtras, Flat.hoist, Lin.len_hoistS]
  simp only [entryRen, ite_true] at hn
  rw [hmainQ] at hn
  have hE := Option.some.inj hn
  have hfr : tp.frame = (Flat.lowerProg q).frame := by
    have := congrArg Lin.Fn.frame hE; simpa [Lin.Fn.renN] using this.symm
  have hdat : tp.data = q.mainData := by
    have := congrArg Lin.Fn.data hE; simpa [Lin.Fn.renN] using this.symm
  -- the entry function's bound is its frame and block plus the hooked measure of `main`
  have H := needsOpen_le_of_code R x64Linux.frameModel
    (hoist_needsOpen_le R hJ x64Linux.frameModel (Flat.lowerProg q).main [] 0 hag)
    ⟨by simp [Lin.Instr.cStack], fun _ _ _ h => by cases h⟩ hkept hvE
    (by simp [impsBefore, hIlen, hbase]) (congrArg Lin.Fn.code hE).symm
  -- every hooked call charges its hook in Core, so the measure is within Core's
  simp only [Mod.extrasByValue, List.all_eq_true] at hbv
  have hr : ∀ name ∈ q.init.refCallees extras ++ q.step.refCallees extras,
      hookStacks (openProg extras ⟨Flat.hoist (Flat.lowerProg q), q.mainData⟩).funs
        (openImps (openRenOf modOf top o extras ⟨Flat.hoist (Flat.lowerProg q), q.mainData⟩ T.s)
          T.s.imports.length (Imp.ofList (impsBefore T.passes.maps (imps.map (Export.imp T.k)))))
        name = none := by
    intro name hn'
    cases hh : hookStacks (openProg extras ⟨Flat.hoist (Flat.lowerProg q), q.mainData⟩).funs
        (openImps (openRenOf modOf top o extras ⟨Flat.hoist (Flat.lowerProg q), q.mainData⟩ T.s)
          T.s.imports.length (Imp.ofList (impsBefore T.passes.maps (imps.map (Export.imp T.k)))))
        name with
    | none => rfl
    | some st =>
      obtain ⟨f, hf, -⟩ := hooked name st hh
      have := hbv name hn'
      rw [hf] at this; cases this
  have hcb := Flat.lowerProg_callBytesH x64Linux.frameModel _ q
    (Exp.stackHooks_of hcoh hooked refs q.init hci fun name h => hr name (List.mem_append_left _ h))
    (Exp.stackHooks_of hcoh hooked refs q.step hcs fun name h => hr name (List.mem_append_right _ h))
  -- the frame of `main` is within Core's, and the optimizer keeps the bound
  have hfm : x64Linux.frameModel.frame (Flat.lowerProg q).frame ≤
      x64Linux.frameModel.frame (frameWords (max q.init.slotWords q.step.slotWords)) := by
    have := q.init.slotNeed_le_slotWords; have := q.step.slotNeed_le_slotWords
    exact x64Linux.frameModel.mono (by simp only [Flat.lowerProg, frameWords, Flat.FR, scratchWords]; omega)
  have hsim := hq ▸ Opt.Sim.stackOwn_le _ _ _ _ (Mod.optimized_sim o x64Linux pT)
  rw [hbase]
  simp only [Lin.Fn.dataW, hfr, hdat, Program.stackOwn] at H hsim ⊢
  exact Nat.le_trans H (Nat.le_trans (Nat.add_le_add (Nat.add_le_add_right hfm _) hcb) hsim)

end Millipede.Comp.X64
