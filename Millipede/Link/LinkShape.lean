module

public import Millipede.Link.ModuleAbi

@[expose] public section

/-!
# The shape of each import in a link of compiled modules

A successful module compile gives its part the evidence `Part.Compiled` that the link theorems
take (`Part.compiled_of_compile` gives `Part.CompiledI`, for the part `Part.ofCompile` that reruns
the compile's passes and selection, and `Part.CompiledI.toCompiled` adds that a module without the
entry function takes only words), because every field is a check the compile ran.

A compiled module is compiled against signatures of the functions it imports, and the link gives
each import the contract that the exporting module's compile gives the function of that name.
When both modules were compiled under the same options and the linker found the import's
signature equal to the export's, that contract has every property of `ImpShape` that the proof of
the importing module reads. `Part.impShape_exp` proves this for one export, and
`impShape_of_expOf` for an export of any of the link's modules.

Most properties come from what the exporter's compile ran and checked. The export keeps every byte
it does not own because the outcome it answers has the bytes of the entry there (`Part.exp_keeps`),
and on its domain it returns the function's number of words because the domain gives a placement of
the blocks, from which the open call returns from the function it entered (`Part.exp_retsLen`). The
rest, that the export's meaning, bound and precondition read only the bytes lent to it, is
`Part.ExpsRead`, which `Part.expsRead` proves of each compiled module for any convention.

`Part.expRead_of` reduces it to two facts. The domain moves between memories that agree on the lent
bytes (`Part.dom_move`), and two answers from such memories agree (`Part.answers_agree`, each clock
at most the other by `Part.answers_le`). Both rest on the open run reading only bytes of the root
block, which a placement fills alike, bytes of the blocks its caller lends, on which the memories
agree, or bytes it wrote itself, when each call of an import lends bytes of its blocks
(`readsIn_lent`, `writtenBeforeRead_lent`). Each import reads only the bytes lent to it
(`ImpShape.onLentImp`), so `oreturns_agree` moves an answer's run to the second memory, with the
guard by `oaps_agree`, and `oreturns_flex` moves it to the second frame, with the guard by
`oaps_flex`. The guard of a placement from the second memory moves back by `oaps_back`. For an
export that takes only words, the guard moves back between frames that agree at the live locations
by `oapart_flex_back`, on `orun_flex_pre`, and an end moves forward by `oreturns_flex_of`.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- What the link theorems read of a compiled module beyond its compile, for a module whose
exports may take references (proof-only evidence). The compile ran, and its selection gave `sel`.
Every location live at an export's entry is the pinned location of one of its argument words. Each
export has at most six argument words, the constant of each export's bound is `cgOf` of the
module's potentials, and each function's convention is the one its signature records. -/
structure Part.CompiledI (P : Part) : Prop where
  /-- the module compile ran on the part's unit and gave its output and passes -/
  run : ModRun (x64Tgt P.o) P.o P.s P.out P.passes
  /-- the selection of the module's functions gave the part's selected functions -/
  sel : P.Selected
  /-- every location live at a function's entry is the pinned location of an argument word -/
  live : ∀ j x, x ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0 →
    ∃ i, i < P.ar j ∧ x = P.k + Compile.x64Args.getD i 0
  /-- each export has at most six argument words -/
  ar : ∀ j fn, P.passes.p[j]? = some fn → P.exported j fn = true → P.ar j ≤ 6
  /-- the constant of each export's bound is `cgOf` of the module's potentials -/
  cg : P.cg = P.cgOf P.passes.pot.get
  /-- each function's convention is the one its signature records, and the default one for a
  function past the signatures -/
  conv : P.conv = fun j => ((P.out.exports[j]?).map Mod.Sig.conv).getD {}

/-- What the link theorems read of a compiled module beyond its compile (proof-only evidence).
The compile ran, and its selection gave `P.sel`. Every location live
at an export's entry is the pinned location of one of its argument words. Each export has at most
six argument words, and the constant of each export's bound is `cgOf` of the module's
potentials, which is a choice. -/
structure Part.Compiled (P : Part) : Prop where
  run : ModRun (x64Tgt P.o) P.o P.s P.out P.passes
  sel : P.Selected
  live : ∀ j x, x ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0 →
    ∃ i, i < P.ar j ∧ x = P.k + Compile.x64Args.getD i 0
  ar : ∀ j fn, P.passes.p[j]? = some fn → P.exported j fn = true → P.ar j ≤ 6
  cg : P.cg = P.cgOf P.passes.pot.get
  /-- each function's convention is the one its signature records, and the default one for a
  function past the signatures -/
  conv : P.conv = fun j => ((P.out.exports[j]?).map Mod.Sig.conv).getD {}
  /-- every function of a module without the entry function takes only words, which is what the
  contracts of its exports cover -/
  words : P.s.top = none → P.Words

/-- A compiled module whose library exports take only words is a compiled module. -/
theorem Part.Compiled.toI {P : Part} (C : P.Compiled) : P.CompiledI :=
  ⟨C.run, C.sel, C.live, C.ar, C.cg, C.conv⟩

/-- The part of the x64 compile of module `s` under options `o` that returned `out` (data). It
reruns the compile's passes and selection, takes as the argument words of function `j` its words
past the fixed ones, at most six, and takes as each export's constant `cgOf` of the
passes' potentials. A function never reads an argument word past the sixth, because the compile's
argument check keeps every location live at a function's entry among the six argument registers. -/
noncomputable def Part.ofCompile (o : Compile.Options) (s : Mod.Src) (out : Mod.Out) : Part :=
  let ps : Mod.Passes :=
    match Mod.passes (x64Tgt o) o (out.imports.toArray[·]?) out.imports.length
        (argWordsAt s.words out.imports.length) s.lin with
    | .ok ps => ps
    | .error _ => ⟨[], [], [], [], #[], #[], [], #[], #[], #[]⟩
  let sel : List SelFn :=
    match (ps.p.zipIdx out.imports.length).mapM (fun x =>
        Sel.selFn (selOf (x64Tgt o) out ps) (viewP out ps) x.2 x.1) with
    | .ok sel => sel
    | .error _ => []
  let P : Part := ⟨o, s, out, ps, sel, fun j => min 6 (s.words.getD j 0 - Flat.FR), fun _ => 0,
    fun j => ((out.exports[j]?).map Mod.Sig.conv).getD {}⟩
  { P with cg := P.cgOf P.passes.pot.get }

/-- A successful x64 compile of a module gives the evidence `Part.CompiledI` for its part
`Part.ofCompile`, whatever its functions take. The run is `ModRun.of_compile` and the selection is the one the compile's emit
ran. A location live at a function's entry is one of the six argument registers by the compile's
argument check; when the function has at most six argument words it is moreover the location of an
entry pair by `entryMapped`, which the compile's check `entryPinsOk` pins to the register of an
argument word below the function's count. -/
theorem Part.compiled_of_compile {o : Compile.Options} {s : Mod.Src}
    {sigs : String → Option Mod.Sig} {out : Mod.Out} (h : Mod.compile (x64Tgt o) o s sigs = .ok out) :
    (Part.ofCompile o s out).CompiledI := by
  -- the compile ran the passes `ps` and the selection `sel`, which the part reruns
  obtain ⟨ps, M⟩ := ModRun.of_compile h
  obtain ⟨sel, hsel, -, -, -, hargs⟩ := M.emit_inv
  have hP : Part.ofCompile o s out =
      let P : Part := ⟨o, s, out, ps, sel, fun j => min 6 (s.words.getD j 0 - Flat.FR), fun _ => 0,
    fun j => ((out.exports[j]?).map Mod.Sig.conv).getD {}⟩
      { P with cg := P.cgOf P.passes.pot.get } := by
    simp only [Part.ofCompile, M.passes, hsel]
  rw [hP]
  have F := PassFacts.of M.passes
  refine ⟨M, hsel, fun j x hx => ?_, fun j fn _ _ => by dsimp only; omega, rfl, rfl⟩
  change x ∈ RegAlloc.liveAt ps.lv (out.imports.length + j) 0 at hx
  show ∃ i, i < min 6 (s.words.getD j 0 - Flat.FR) ∧ x = Compile.x64K o + Compile.x64Args.getD i 0
  -- a function past the module's own has no live set
  have hj : j < ps.p.length := by
    refine Nat.lt_of_not_le fun hle => ?_
    simp [RegAlloc.liveAt, Array.getD_eq_getD_getElem?, F.lv_size, show ¬ out.imports.length + j <
      out.imports.length + ps.p.length by omega] at hx
  -- the argument check places every live location among the six argument registers
  have hA := argsFn_of (by simpa [x64Tgt] using hargs) (List.getElem?_eq_getElem hj)
  simp only [argsFn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hA
  have hk := hA.1 x hx
  have hc : Compile.x64C o = 6 := rfl
  by_cases hq : s.words.getD j 0 - Flat.FR ≤ 6
  · -- the entry map holds `x`, and the check `entryPinsOk` pins its pair to an argument word
    obtain ⟨pr, hpr, rfl⟩ := entryMapped_spec F.entry (by have := F.lengths; omega) hx
    have hlen : j < (expsOf out.imports.length s.lin ps ps.pot.get
        (stacksOf ((x64Tgt o).target.frameModel.words (x64Tgt o).k (x64Tgt o).c) out.imports ps.p) M.exports.choose).length := by
      have := F.lengths; simp [expsOf]; omega
    obtain ⟨sg, hsg⟩ : ∃ sg, out.exports[j]? = some sg := ⟨_, by rw [M.exports.choose_spec]; exact List.getElem?_eq_getElem hlen⟩
    have hsg' := hsg
    rw [M.exports.choose_spec] at hsg'
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hent, -⟩ := expsOf_get hsg'
    have hw : argWordsAt s.words out.imports.length (out.imports.length + j) = s.words.getD j 0 := by
      simp only [argWordsAt, show ¬ out.imports.length + j < out.imports.length by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
    have := M.entryPin hsg out.imports.length (by rw [hw]; exact hq) pr (hent ▸ hpr)
    rw [hw] at this
    exact ⟨pr.1 - Flat.FR, by omega, this.2.2⟩
  · -- past six words every argument register is the register of a word below six
    have hall : ∀ m < 6, ∃ i < 6, Compile.x64Args.getD i 0 = m := by decide
    obtain ⟨i, hi, he⟩ := hall (x - Compile.x64K o) (by omega)
    exact ⟨i, by omega, by rw [he]; omega⟩

/-- A compiled part whose signatures, when it holds no entry function, record functions that take
only words, is a compiled part as the word-only link theorems read it: a function past the
signatures has the default convention, which takes only words. -/
theorem Part.CompiledI.toCompiled {P : Part} (C : P.CompiledI)
    (hw : P.s.top = none → ∀ sg ∈ P.out.exports, sg.conv.Words) : P.Compiled :=
  ⟨C.run, C.sel, C.live, C.ar, C.cg, C.conv, fun ht j => by
    show (P.conv j).Words
    rw [C.conv]
    cases hsg : P.out.exports[j]? with
    | none => simpa [hsg] using SigConv.words_default
    | some sg => simpa [hsg] using hw ht sg (List.mem_of_getElem? hsg)⟩

/-- Part `P` is the part of a successful x64 compile of its module (proof-only evidence). -/
structure Part.OfCompile (P : Part) : Prop where
  /-- the module's compile, against some signatures of its imports, returned `P.out` -/
  ok : ∃ sigs, Mod.compile (x64Tgt P.o) P.o P.s sigs = .ok P.out
  /-- the part's passes, selection, argument words and constants are those `Part.ofCompile` takes -/
  eq : P = Part.ofCompile P.o P.s P.out
  /-- every signature of a module without the entry function records a function that takes only
  words -/
  words : P.s.top = none → ∀ sg ∈ P.out.exports, sg.conv.Words

/-- The part of a successful x64 compile has the evidence `Part.Compiled`. -/
theorem Part.OfCompile.compiled {P : Part} (h : P.OfCompile) : P.Compiled := by
  obtain ⟨⟨_, hc⟩, he, hw⟩ := h
  rw [he]; exact (Part.compiled_of_compile hc).toCompiled hw

/-- The frame and data words of each own function of a compiled module fit x64's limit, which the
selector checked when it selected the function. -/
theorem Part.frame_lt {P : Part} (hs : P.Selected) {j : Nat} {fn : Lin.Fn}
    (hj : P.passes.p[j]? = some fn) : fn.frame + fn.dataW < 2 ^ 24 := by
  have hl : P.sel.length = P.passes.p.length := (length_mapM_ok hs).trans List.length_zipIdx
  obtain ⟨r, hr⟩ : ∃ r, P.sel[j]? = some r := ⟨_, List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 hj).1; omega)⟩
  obtain ⟨x, hx, hf⟩ := mapM_ok_get hs j r hr
  simp only [List.getElem?_zipIdx, hj, Option.map_some, Option.some.injEq] at hx
  subst hx
  unfold Sel.selFn at hf
  split at hf
  · rename_i hok
    exact ((Millipede.X64.fnOk_iff (mb := P.o.sel) (lvo := some P.passes.lv) (pl := {}) (ms := "")
      (Ps := viewP P.out P.passes)).1 hok).1.1
  · cases hf

/-- The symbol of a compiled module's own function is the name of its exported signature. -/
theorem Part.name_eq {P : Part} {j : Nat} {sg : Mod.Sig}
    (hsg : P.out.exports[j]? = some sg) : P.name j = sg.name := by
  have hj := (List.getElem?_eq_some_iff.1 hsg).1
  show fwdName _ _ _ (Sel.fnSym (P.out.imports.length + j)) = _
  rw [fwdName_fnSym (by simp; omega), List.getElem_toArray,
    List.getElem_append_right (by simp), List.getElem_map]
  simp only [List.length_map, Nat.add_sub_cancel_left]
  rw [(List.getElem?_eq_some_iff.1 hsg).2]

/-- Export `j` of compiled part `P`, with code `fn` and imports `imps`, reads only the bytes lent
to it: its meaning, bound and precondition agree on two memories that agree on those bytes. This is
proof-only. -/
structure Part.ExpReadI (P : Part) (imps : List Export) (j : Nat) (fn : Lin.Fn) : Prop where
  /-- the meaning and the bound read only the lent bytes on entries that meet the precondition -/
  onLent : (P.exp imps j fn).OnLent
  /-- the precondition reads only the lent bytes -/
  preOnLent : (P.exp imps j fn).PreOnLent

/-- The meaning of each export of a compiled part leaves every byte it does not own as it was,
because the outcome it answers keeps the entry's bytes outside the writable lent ranges, and so
does the meaning of an entry without an answer. -/
theorem Part.exp_keeps (P : Part) (imps : List Export) (j : Nat) (fn : Lin.Fn) :
    (P.exp imps j fn).Keeps := by
  intro oracle vs h w y hy
  simp only [Part.exp, Answers.mean, answerOf]
  split
  · rename_i hx
    obtain ⟨f, -, ⟨so, root, bytes, hsz, hap, -⟩, H⟩ := Classical.choose_spec hx
    obtain ⟨o', -, -, -, -, -, -, ho⟩ := H so root bytes hsz hap
    rw [ho]
    unfold endOf
    split
    · rfl
    · simp only [Outcome.keep]
      split
      · rename_i hin
        simp only [List.any_eq_true, decide_eq_true_eq] at hin
        obtain ⟨r, hr, hin⟩ := hin
        exact absurd ⟨r, hr, hin⟩ hy
      · rfl
  · rfl

/-- On its domain, the meaning of an export of a compiled module returns the function's number of
words. A call that halts answers that number of zero words. Otherwise the domain gives a placement
of the blocks, from which the open call that the meaning chooses returns from the function it
entered, which is the export's own function, because a run from that entry with nothing suspended
runs it. -/
theorem Part.exp_retsLen {P : Part} {imps : List Export} {j : Nat} {fn : Lin.Fn}
    (hj : P.passes.p[j]? = some fn) : (P.exp imps j fn).RetsLen := by
  intro oracle vs h w _ _ hd
  have hs := answerOf_spec (R := P.answers (imps.map (Export.imp P.k)) j) (Part.answers_of_dom hd)
  simp only [Part.exp, Answers.mean]
  generalize answerOf (P.answers (imps.map (Export.imp P.k)) j) oracle vs h w = p at hs
  obtain ⟨f, -, ⟨so, root, bytes, hsz, hap, -⟩, H⟩ := hs
  obtain ⟨o', -, -, ⟨n, s, hr, -, -, hwo, hend⟩, -, -, -, hp⟩ := H so root bytes hsz hap
  rw [hp]
  by_cases hh : o'.world.halted = true
  · rw [endOf_rets_halted hh]; simp [Part.sig, hj]
  rw [endOf_rets_running (Bool.eq_false_iff.2 hh)]
  rcases hend with hh' | ⟨fn', hst, hf, -, hrets⟩
  · exact absurd (hwo ▸ hh') hh
  rw [orun_root hr hst] at hf
  have hv : (viewP P.out P.passes).funs[P.base + j]? = some fn := by
    rw [viewP_own]; exact hj
  rw [hv] at hf; cases hf
  rw [hrets]
  simp [Part.sig]

/-- Each export of a compiled module that takes only words can stand for an import of another module
compiled under the same options against the export's own signature, and is lent no byte, when the
export reads only the bytes lent to it and the exporter's own imports can stand for the signatures
its compile read. The signature records the
frame, returned words, live set, stack and potential that the exporter's compile computed, and the
export's contract takes its stack and words read from the same computation, so its stack is within
the recorded one (`Part.sig_stack_le`). -/
theorem Part.impShape_exp {P : Part} (C : P.Compiled) {imps : List Export} (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e)
    {j : Nat} {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn) (hex : P.exported j fn = true)
    (hw : (P.conv j).Words) (hread : P.ExpReadI imps j fn) {out : Mod.Out} {g : Nat} {sg : Mod.Sig}
    (hg : out.imports[g]? = some sg) (hsg : P.out.exports[j]? = some sg) :
    ImpShapeW P.k (Compile.x64C P.o) out g (P.exp imps j fn) := by
  have MR := C.run
  have hsg' := hsg
  rw [MR.exports.choose_spec] at hsg'
  obtain ⟨-, -, fp, -, -, hp, -, hfr, -, hrets, hent, hlv⟩ := expsOf_get hsg'
  rw [hj] at hp; cases hp
  have hpot := expsOf_pot hsg'
  have hr2 : fn.ret.length ≤ 2 := by
    simp only [Part.exported, Bool.and_eq_true, decide_eq_true_eq] at hex; exact hex.1.1
  have h6 := C.ar j fn hj hex
  have hsame : ∀ sg', out.imports[g]? = some sg' → sg' = sg := fun sg' h => by
    rw [hg] at h; cases h; rfl
  refine
    { sig := ⟨sg, hg, Part.name_eq hsg, hrets.symm⟩
      ownsNone := P.exp_ownsNone imps hw fn
      sharesNone := P.exp_sharesNone imps hw fn
      fits := ⟨h6, hr2⟩
      onLent := hread.onLent
      preOnLent := hread.preOnLent
      keeps := P.exp_keeps imps j fn
      retsLen := Part.exp_retsLen hj
      overLe := fun _ _ _ _ => Nat.le_add_left _ _
      reads := fun sg' h i _ hr => by
        rw [hsame sg' h, hlv]
        simpa [Part.exp, Part.sig, SigConv.lendsAt_words hw] using hr
      stackLe := fun sg' h => by
        rw [hsame sg' h]
        exact (Part.sig_stack_le MR hI hshape hsg).1
      stack := fun sg' h => by
        rw [hsame sg' h, hfr]
        have hst := (P.sig_stack hI hj).1
        simp only [Part.exp]
        rw [hst, Lin.fnNeed]
        exact Nat.le_trans (Nat.le_add_right _ (8 * fn.dataW)) (Nat.le_add_right _ _)
      fit := fun sg' h => by
        rw [hsame sg' h, hfr, hrets]
        exact ⟨by have := Part.frame_lt C.sel hj; omega, hr2⟩
      entryLive := fun sg' h x hx => by
        rw [hsame sg' h, hlv] at hx
        obtain ⟨-, -, -, -, -, hargs⟩ := MR.emit_inv
        have hA := argsFn_of (by simpa [x64Tgt] using hargs) hj
        simp only [argsFn, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hA
        exact hA.1 x hx
      liveMapped := fun sg' h x hx => by
        rw [hsame sg' h, hlv] at hx
        rw [hsame sg' h, hent]
        have F := Mod.PassFacts.of MR.passes
        have hjl : j < P.passes.q.length := by
          rw [F.lengths.2.1, ← F.lengths.2.2.1]; exact (List.getElem?_eq_some_iff.1 hj).1
        exact Mod.entryMapped_spec F.entry hjl hx
      pot := fun sg' h v hv => by
        rw [hsame sg' h] at hv ⊢
        rw [hpot] at hv
        obtain ⟨v₀, hv₀, rfl⟩ := Option.map_eq_some_iff.1 hv
        have hent1 := Millipede.X64.entryIs_length_le (Millipede.X64.abiW P.k (Compile.x64C P.o) fn)
          (Millipede.X64.saveBase P.k (Compile.x64C P.o) fn) (Sel.abiSaveList P.k (viewP P.out P.passes) fn)
        have hsv := Sel.abiSaveList_length_le P.k (viewP P.out P.passes) fn
        have hov := over_le_sigPot sg.rets v₀
        simp only [Part.exp, C.cg, Part.cgOf, hj, hv₀, Option.getD_some]
        rw [hfr]
        omega }

/-- The view of a compiled module's own function `j` checks against the module's live sets, and
each import that can stand for its signature reads only the argument words of locations live at
its entry and returns its stub's number of words, when the module has functions. -/
theorem Part.viewFlex {P : Part} (C : P.CompiledI) (hne : P.passes.p ≠ []) {imps : List Export} (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e) :
    (RegAlloc.LiveFn.fixed P.passes.lv).live (viewP P.out P.passes) = some P.passes.lv ∧
      ImpsFlex (viewP P.out P.passes) (.fixed P.passes.lv) (imps.map (Export.imp P.k)) := by
  have F := PassFacts.of C.run.passes
  have hlv : (RegAlloc.LiveFn.fixed P.passes.lv).live (viewP P.out P.passes) = some P.passes.lv := by
    simp only [RegAlloc.LiveFn.fixed, C.run.viewCheck hne, ite_true]
  refine ⟨hlv, ?_⟩
  intro g im him
  obtain ⟨e, he, rfl⟩ : ∃ e, imps[g]? = some e ∧ e.imp P.k = im := by
    simpa [List.getElem?_map] using him
  have hsh := hshape g e he
  have hg : g < P.base := by rw [← hI]; exact (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨sg, hsg, -, hrets⟩ := hsh.sig
  refine ⟨Export.imp_readsLive fun i hi hr => ?_, fun oracle vs h w hw hpre hno => ?_⟩
  · rw [hlv]
    have := hsh.reads sg hsg i hi hr
    rw [← F.live_import hg (by simpa using hsg)] at this
    simpa [RegAlloc.Live.liveIn] using this
  · have hst : (viewP P.out P.passes).funs[g]? = some (stubOf sg.frame sg) := P.view_stub hg hsg
    rw [retLen_of hst, show (stubOf sg.frame sg).ret.length = e.sig.rets by simp [stubOf, hrets]]
    exact hsh.retsLen oracle _ h w (argWords_length _ _ _) hw hpre

/-- The cost of an export of a compiled module in a caller's open semantics is the clock that the
contract chooses for the export's own open call, because the part of its bound that the caller's
budget pays is the constant of that bound. -/
theorem Part.exp_imp_cost (P : Part) (imps : List Export) (j : Nat) (fn : Lin.Fn) (k : Nat)
    (oracle : Oracle) (vs : List UInt64) (h : Flat.Heap) (w : World) :
    ((P.exp imps j fn).imp k).cost oracle vs h w =
      (answerOf (P.answers (imps.map (Export.imp P.k)) j) oracle
        (argWords k (P.exp imps j fn).sig vs) h w).2 := by
  simp [Export.imp, Part.exp, Part.sig, Answers.cost]

/-- On the export's domain, the export's meaning and cost in a caller's open semantics are an
outcome and the clock that the export's open call answers from its argument words. -/
theorem Part.exp_imp_answers (P : Part) (imps : List Export) (j : Nat) (fn : Lin.Fn) (k : Nat)
    (oracle : Oracle) (vs : List UInt64) (h : Flat.Heap) (w : World)
    (hx : ∃ o clk, P.answers (imps.map (Export.imp P.k)) j oracle
      (argWords k (P.exp imps j fn).sig vs) h w o clk) :
    P.answers (imps.map (Export.imp P.k)) j oracle (argWords k (P.exp imps j fn).sig vs) h w
      (((P.exp imps j fn).imp k).mean oracle vs h w) (((P.exp imps j fn).imp k).cost oracle vs h w) := by
  rw [P.exp_imp_cost]
  exact answerOf_spec hx

/-! ## Every import of a link of compiled modules -/

/-- Any import signature and any export signature of the compiled modules `ps` that carry one name
are equal. The linker checks this of the modules it links, which export each name at most once. -/
def SigsAgree (ps : List Part) : Prop :=
  ∀ P ∈ ps, ∀ P' ∈ ps, ∀ sg ∈ P.out.imports, ∀ sg' ∈ P'.out.exports, sg'.name = sg.name → sg' = sg

/-- Export `e` is the export of an own function of a module among `all` that takes only words, built
with as many imports as that module has, each of which can stand for the signature that module's
compile read, and it reads only the bytes lent to it (proof-only). -/
def ExpOf (all : List Part) (e : Export) : Prop :=
  ∃ P ∈ all, ∃ (imps : List Export) (j : Nat) (fn : Lin.Fn), P.passes.p[j]? = some fn ∧
    P.exported j fn = true ∧ imps.length = P.base ∧ e = P.exp imps j fn ∧ (P.conv j).Words ∧
    P.ExpReadI imps j fn ∧ ∀ g e', imps[g]? = some e' → ImpShape P.k (Compile.x64C P.o) P.out g e'

/-- Each export of compiled module `P` reads only the bytes lent to it, with any imports that can
stand for the signatures `P` was compiled against (proof-only). -/
def Part.ExpsRead (P : Part) : Prop :=
  ∀ (imps : List Export) (j : Nat) (fn : Lin.Fn), imps.length = P.base →
    (∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e) →
    P.passes.p[j]? = some fn → P.exported j fn = true → P.ExpReadI imps j fn

/-- An export of a module among `all` that carries the name of an import signature of a module
among `all` can stand for that import, when every module of `all` is compiled under options `o`
and their signatures agree. -/
theorem impShape_of_expOf {all : List Part} {o : Compile.Options} (C : ∀ P ∈ all, P.Compiled)
    (ho : ∀ P ∈ all, P.o = o) (hag : SigsAgree all) {P : Part} (hP : P ∈ all) {g : Nat}
    {sg : Mod.Sig} (hg : P.out.imports[g]? = some sg) {e : Export} (he : ExpOf all e)
    (hn : e.name = sg.name) : ImpShapeW P.k (Compile.x64C P.o) P.out g e := by
  obtain ⟨P', hP', imps, j, fn, hj, hex, hI, rfl, hw, hread, hsh⟩ := he
  have MR := (C P' hP').run
  have hlen : P'.out.exports.length = P'.passes.p.length := by
    have L := (PassFacts.of MR.passes).lengths
    rw [MR.exports.choose_spec]
    simp only [expsOf, List.length_map, List.length_zipIdx, List.length_zip]
    omega
  obtain ⟨sg', hsg'⟩ : ∃ sg', P'.out.exports[j]? = some sg' :=
    ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hj).1; omega)⟩
  have heq : sg' = sg := hag P hP P' hP' sg (List.mem_of_getElem? hg) sg' (List.mem_of_getElem? hsg')
    (by rw [← Part.name_eq hsg']; exact hn)
  subst heq
  have h := Part.impShape_exp (C P' hP') hI hsh hj hex hw hread hg hsg'
  show ImpShapeW (Compile.x64K P.o) (Compile.x64C P.o) P.out g _
  rw [ho P hP, ← ho P' hP']
  exact h

/-! ## Answers from memories that agree on the lent bytes -/

/-- The import of an export that can stand for an import of a compiled module reads only the bytes
a call lends it: its precondition, and under it its returned words, world, cost and owned bytes,
agree on two memories that agree on those bytes, and its outcome keeps every byte it does not own. -/
theorem ImpShape.onLentImp {k c : Nat} {out : Mod.Out} {g : Nat} {e : Export} (hs : ImpShape k c out g e) :
    (e.imp k).OnLent := by
  intro oracle vs h h' w hag
  have hl := argWords_length k e.sig vs
  have hpre := hs.preOnLent oracle _ h h' w hl hag
  refine ⟨hpre, fun y hy => hs.keeps oracle _ h w y hy, fun hp => ?_⟩
  obtain ⟨hr, hw, hb, hc⟩ := hs.onLent oracle _ h h' w hl hag hp (hpre.1 hp)
  simp only [Export.imp]
  exact ⟨hr.symm, hw.symm, by rw [hc], fun y hy => (hb y hy).symm⟩

/-- The imports of a list whose members can stand for a compiled module's imports read only the
bytes lent to them. -/
theorem ImpShape.onLentAll {k c : Nat} {out : Mod.Out} {imps : List Export}
    (h : ∀ g e, imps[g]? = some e → ImpShape k c out g e) :
    ∀ g im, Imp.ofList (imps.map (Export.imp k)) g = some im → im.OnLent := by
  intro g im him
  obtain ⟨e, he, rfl⟩ : ∃ e, imps[g]? = some e ∧ e.imp k = im := by
    simpa [List.getElem?_map] using him
  exact (h g e he).onLentImp

/-- A byte that a call with argument words `vs` lends the module's own function `j`: a byte of one
of its writable lent ranges or of one of its shared ranges. This is the export's `Sig.Lent`. -/
def Part.LentAt (P : Part) (j : Nat) (vs : List UInt64) (y : UInt64) : Prop :=
  (∃ r ∈ P.lent j vs, Memory.InRange r.1 r.2 y) ∨ ∃ r ∈ P.shared j vs, Memory.InRange r.1 r.2 y

/-- A byte of a block that a call lends the module's own function `j` is a byte lent to it. -/
theorem Part.lentBlocks_lent {P : Part} {j : Nat} {vs : List UInt64} {y : UInt64}
    {blk : Millipede.Block} (hb : blk ∈ P.lentBlocks j vs) (hy : Memory.InRange blk.base blk.size y) :
    P.LentAt j vs y := by
  simp only [Part.lentBlocks, List.mem_filterMap] at hb
  obtain ⟨r, hr, he⟩ := hb
  split at he
  · cases he
  cases he
  cases hw : r.2.2
  · exact .inr ⟨(r.1, r.2.1), by simp only [Part.shared, SigConv.shared, List.mem_filterMap]; exact ⟨r, hr, by simp [hw]⟩, hy⟩
  · exact .inl ⟨(r.1, r.2.1), by simp only [Part.lent, SigConv.lent, List.mem_filterMap]; exact ⟨r, hr, by simp [hw]⟩, hy⟩

/-- A byte lent to the module's own function `j` lies in one of the blocks the call lends it, since
a range with a byte is not empty. -/
theorem Part.lent_lentBlocks {P : Part} {j : Nat} {vs : List UInt64} {y : UInt64} (h : P.LentAt j vs y) :
    ∃ blk ∈ P.lentBlocks j vs, Memory.InRange blk.base blk.size y := by
  have key : ∀ r ∈ (P.conv j).ranges vs, Memory.InRange r.1 r.2.1 y →
      ∃ blk ∈ P.lentBlocks j vs, Memory.InRange blk.base blk.size y := by
    intro r hr hy
    have hne : r.2.1 ≠ 0 := by unfold Memory.InRange at hy; omega
    exact ⟨⟨r.1, r.2.1, r.1⟩, by simp only [Part.lentBlocks, List.mem_filterMap]; exact ⟨r, hr, by simp [hne]⟩, hy⟩
  rcases h with ⟨r, hr, hy⟩ | ⟨r, hr, hy⟩
  · simp only [Part.lent, SigConv.lent, List.mem_filterMap] at hr
    obtain ⟨r', hr', he⟩ := hr
    split at he
    · cases he; exact key r' hr' hy
    · cases he
  · simp only [Part.shared, SigConv.shared, List.mem_filterMap] at hr
    obtain ⟨r', hr', he⟩ := hr
    split at he
    · cases he
    · cases he; exact key r' hr' hy

/-- The bytes that the open run of the module's own function `j` from a placement with root block
`root` reads before it writes them: those of the root block and of the blocks its caller lends. -/
def Part.Reads (P : Part) (j : Nat) (vs : List UInt64) (root : Millipede.Block) (y : UInt64) : Prop :=
  Memory.InRange root.base root.size y ∨ ∃ blk ∈ P.lentBlocks j vs, Memory.InRange blk.base blk.size y

/-- A placement fills the root block alike in two heaps that agree on the bytes lent to function `j`,
so the filled heaps agree on every byte the run reads before writing it. -/
theorem Part.fill_agree {P : Part} {j : Nat} {vs : List UInt64} {h h' : Flat.Heap}
    (hag : ∀ y, P.LentAt j vs y → h y = h' y) (root : Millipede.Block) (bytes : Nat → UInt8) :
    ∀ y, P.Reads j vs root y → rootFill h root bytes y = rootFill h' root bytes y := by
  intro y hy
  by_cases hin : (y - root.base).toNat < root.size
  · rw [rootFill_inside hin, rootFill_inside hin]
  · rcases hy with hy | ⟨blk, hb, hy⟩
    · exact absurd hy hin
    · simp only [rootFill, Millipede.Fill.initBlock, hin, ↓reduceIte]
      exact hag y (Part.lentBlocks_lent hb hy)

/-- A byte of a range of the list is a byte that some range of the list holds. -/
theorem any_inRange {L : List (UInt64 × Nat)} {y : UInt64} (h : ∃ r ∈ L, Memory.InRange r.1 r.2 y) :
    L.any (fun r => (y - r.1).toNat < r.2) = true := by
  obtain ⟨r, hr, hin⟩ := h
  exact List.any_eq_true.2 ⟨r, hr, by simpa [Memory.InRange] using hin⟩

/-- A byte that some range of the list holds is a byte of one of its ranges. -/
theorem inRange_of_any {L : List (UInt64 × Nat)} {y : UInt64}
    (h : L.any (fun r => (y - r.1).toNat < r.2) = true) : ∃ r ∈ L, Memory.InRange r.1 r.2 y := by
  obtain ⟨r, hr, hin⟩ := List.any_eq_true.1 h
  exact ⟨r, hr, by simpa [Memory.InRange] using hin⟩

/-- The run writes no byte of the ranges `sh` at every step before any bound when it writes none at
any running state. -/
theorem SharedApart.writes {V : Lin.Prog} {I : ImpMap} {oracle : Oracle} {s₀ : Lin.State}
    {sh : List (UInt64 × Nat)} (h : SharedApart V I oracle s₀ sh) (n : Nat) :
    WritesApartWhile Millipede.X64.costModel V I oracle s₀ sh n :=
  fun n' x _ hx hw => h n' x hx hw

/-- The run from a memory that agrees with `s₀`'s on the bytes `W`, from which the first run reads
only bytes of `W` or bytes it wrote, writes no byte of the ranges `sh` when the first run writes
none, because each of its states is the first run's with another memory. -/
theorem sharedApart_agree {V : Lin.Prog} {I : ImpMap} {oracle : Oracle} {W : UInt64 → Prop}
    {s₀ : Lin.State} {m : Flat.Heap} {sh : List (UInt64 × Nat)}
    (hI : ∀ g im, I g = some im → im.OnLent) (hW : ∀ y, W y → s₀.mem y = m y)
    (hwbr : WrittenBeforeRead Millipede.X64.costModel V I oracle W s₀)
    (hC : CallsMeet Millipede.X64.costModel V I oracle s₀) (hS : SharedApart V I oracle s₀ sh) :
    SharedApart V I oracle { s₀ with mem := m } sh := by
  intro n u hu hw
  obtain ⟨x, hx, hux⟩ := run_agree_some hI hW hwbr hC hu
  have hw' : x.world.halted = false := by rw [hux] at hw; exact hw
  rw [hux]; exact hS n x hx hw'

section agree
variable {cm : CostModel} {V : Lin.Prog} {I : ImpMap} {oracle : Oracle}
  {W : UInt64 → Prop} {s₀ : Lin.State} {m : Flat.Heap}

/-- The guard of the open run holds on the run from a memory that agrees with `s₀`'s on the bytes
`W` when it holds on the first run, which reads only bytes of `W` or bytes it wrote and all of whose
calls of imports meet their preconditions and lend bytes in its blocks. Each state of the second run
is the first run's with another memory, and the guard and its premises read no memory. -/
theorem oaps_agree {sh : List (UInt64 × Nat)} (hI : ∀ g im, I g = some im → im.OnLent)
    (hW : ∀ y, W y → s₀.mem y = m y) (hwbr : WrittenBeforeRead cm V I oracle W s₀)
    (hC : CallsMeet cm V I oracle s₀) (hL : CallsLend cm V I oracle s₀)
    (hap : OApartSafeWhile cm V I oracle s₀ sh) : OApartSafeWhile cm V I oracle { s₀ with mem := m } sh := by
  intro n u hu _ _ hwr
  obtain ⟨x, hx, hux⟩ := run_agree_some hI hW hwbr hC hu
  -- the first run writes no byte of `sh` before `n`, as the second does
  have hS : OSepAt V I x := hap n x hx (fun k y im args d _ hy hw hi => hC k y im args d hy hw hi)
    (fun k y _ hy hw => hL k y hy hw) fun k y hk hy hw => by
      obtain ⟨u', hu', hyu⟩ := run_agree_fwd hI hW hwbr hC hy
      have := hwr k u' hk hu' (by rw [hyu]; exact hw)
      rw [hyu] at this; exact this
  rw [hux]; exact hS

/-- The guard of the open run holds on the first run when it holds on the second, which starts from
another memory that agrees with the first on the bytes `W`, from which the first run reads, at each
state whose calls lend bytes in its blocks, only bytes of `W` or bytes it wrote. Up to a state at
which the guard is asked, every earlier call of the first run meets its import's precondition and
lends bytes in its blocks, so by `orun_agree` the second run is the first with another memory up to
that state, its calls meet their preconditions too because the imports read only lent bytes, and the
guard, which reads no memory, carries back. -/
theorem oaps_back {sh : List (UInt64 × Nat)} (hI : ∀ g im, I g = some im → im.OnLent)
    (hW : ∀ y, W y → s₀.mem y = m y)
    (hrd : ∀ k x, (osem cm V I).run oracle s₀ k = some x → x.world.halted = false → LendsAt V I x →
      ∀ y, stepReadsI V I x y → W y ∨ WrittenBy cm V I oracle s₀ k y)
    (hap : OApartSafeWhile cm V I oracle { s₀ with mem := m } sh) : OApartSafeWhile cm V I oracle s₀ sh := by
  intro n x hx hpre hlend hwr
  -- up to step `n` the second run is the first with another memory
  have hag : ∀ k, k ≤ n → MemAgree (fun y => W y ∨ WrittenBy cm V I oracle s₀ k y)
      ((osem cm V I).run oracle s₀ k) ((osem cm V I).run oracle { s₀ with mem := m } k) :=
    fun k hk => orun_agree hI k s₀ m W hW
      (fun j y hj hy hw z hz => hrd j y hy hw (hlend j y (by omega) hy hw) z hz)
      (fun j y im args d hj hy hw hi => hpre j y im args d (by omega) hy hw hi)
  -- each earlier state of the second run is the first run's, with memories agreeing on its reads
  have hpair : ∀ k y', k < n → (osem cm V I).run oracle { s₀ with mem := m } k = some y' →
      ∃ y, (osem cm V I).run oracle s₀ k = some y ∧ y' = { y with mem := y'.mem } ∧
        (y.world.halted = false → ∀ z, stepReadsI V I y z → y.mem z = y'.mem z) := by
    intro k y' hk hy'
    have hk' := hag k (by omega)
    rw [hy'] at hk'
    revert hk'
    cases hy : (osem cm V I).run oracle s₀ k with
    | none => simp [MemAgree]
    | some y =>
      intro hk'
      exact ⟨y, rfl, hk'.1, fun hw z hz => hk'.2 z (hrd k y hy hw (hlend k y hk hy hw) z hz)⟩
  have hn := hag n (Nat.le_refl n)
  rw [hx] at hn
  revert hn
  cases hu : (osem cm V I).run oracle { s₀ with mem := m } n with
  | none => simp [MemAgree]
  | some u =>
    intro hn
    have hS := hap n u hu
      (fun k y' im args d hk hy' hw hi => by
        -- the calls of the second run meet their preconditions, which read only lent bytes
        obtain ⟨y, hy, hyy, hrdy⟩ := hpair k y' hk hy'
        have hi' : impAt V I y = some (im, args, d) := by rw [hyy] at hi; exact hi
        have hw' : y.world.halted = false := by rw [hyy] at hw; exact hw
        obtain ⟨-, g, -, -, hg⟩ := impAt_eq_some.1 hi'
        rw [congrArg Lin.State.frame hyy, congrArg Lin.State.world hyy]
        exact ((hI g im hg oracle _ y.mem y'.mem y.world
          fun z hz => hrdy hw' z (.inr ⟨im, args, d, hi', hz⟩)).1).1 (hpre k y im args d hk hy hw' hi'))
      (fun k y' hk hy' hw => by
        obtain ⟨y, hy, hyy, -⟩ := hpair k y' hk hy'
        have hw' : y.world.halted = false := by rw [hyy] at hw; exact hw
        rw [hyy]; exact hlend k y hk hy hw')
      (fun k y' hk hy' hw => by
        obtain ⟨y, hy, hyy, -⟩ := hpair k y' hk hy'
        have hw' : y.world.halted = false := by rw [hyy] at hw; exact hw
        rw [hyy]; exact hwr k y hk hy hw')
    rw [hn.1] at hS; exact hS

end agree

/-- Every state of the open run from a frame that agrees with `f` on the locations live at the entry
satisfies the guard `OSepAt` when every state of the run from `f` does, whose call returns and whose
calls of imports meet their preconditions. Up to the first run's end the two runs stay related by
`ORel`, which keeps the function, position, world and block state that the guard reads, and after
the end the second run stays where it stopped. -/
theorem osep_flex {cm : CostModel} {P : Lin.Prog} {I : List Imp} {lf : RegAlloc.LiveFn}
    {lv : RegAlloc.LiveSets} (hlv : lf.live P = some lv) (hI : ImpsFlex P lf I) {oracle : Oracle}
    {g : Nat} {f f' : Flat.Frame} (hag : ∀ x ∈ RegAlloc.liveAt lv g 0, f x = f' x) {h : Flat.Heap}
    {w : World} {b : Blocks} {o : Outcome} {clk : Nat}
    (hsepx : ∀ k x, (osem cm P I).run oracle (linEntry g f h w b) k = some x → OSepAt P I x)
    (hC : CallsMeet cm P I oracle (linEntry g f h w b))
    (hr : OReturns cm P I oracle g f h w b o clk) :
    ∀ n u, (osem cm P I).run oracle (linEntry g f' h w b) n = some u → OSepAt P I u := by
  obtain ⟨N, e, hN, -, -, -, hend⟩ := hr
  have he : OFinal P e := hend.imp id (by rintro ⟨fn, a, b, c, -⟩; exact ⟨fn, a, b, c⟩)
  have hR0 := orel_entry hlv hag h w b
  -- the guard moves along `ORel`
  have hsep : ∀ x y, ORel P lf x y → OSepAt P I x → OSepAt P I y := by
    intro x y hR hx
    rcases hR with hR | ⟨hh, hw, -, -, hb⟩
    · obtain ⟨hf, hp, hw⟩ := (RegAlloc.Live.flex P lf).same hR
      unfold OSepAt
      rw [R_blocks hR, impAt_congr hf hp, hw]
      exact hx
    · exact ⟨hb ▸ hx.1, fun hy => by rw [hw, hh] at hy; cases hy⟩
  intro n u hu
  rcases Nat.le_total n N with hn | hn
  · -- before the end, the second run's state is related to the first's
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1
      (Sem.run_isSome_of_le (S := osem cm P I) hn (by rw [hN]; rfl))
    obtain ⟨u', hu', hR⟩ := orun_flex hI n hR0 hC hx
    rw [hu] at hu'; cases hu'
    exact hsep x u hR (hsepx n x hx)
  · -- after the end, the second run stays at its state at the end
    obtain ⟨y', hy', hRe⟩ := orun_flex hI N hR0 hC hN
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Sem.run_add_of hy'] at hu
    rw [orun_from_final (hRe.final he) hu]
    exact hsep e y' hRe (hsepx N e hN)

/-- The guard `OApartWhile` holds from a frame that agrees on the locations live at the entry when it
holds from the first frame, whose call returns and whose calls of imports meet their preconditions
(`osep_flex`). -/
theorem oapart_flex {cm : CostModel} {P : Lin.Prog} {I : List Imp} {lf : RegAlloc.LiveFn}
    {lv : RegAlloc.LiveSets} (hlv : lf.live P = some lv) (hI : ImpsFlex P lf I) {oracle : Oracle}
    {g : Nat} {f f' : Flat.Frame} (hag : ∀ x ∈ RegAlloc.liveAt lv g 0, f x = f' x) {h : Flat.Heap}
    {w : World} {b : Blocks} {o : Outcome} {clk : Nat}
    (hap : OApartWhile cm P I oracle (linEntry g f h w b)) (hC : CallsMeet cm P I oracle (linEntry g f h w b))
    (hr : OReturns cm P I oracle g f h w b o clk) : OApartWhile cm P I oracle (linEntry g f' h w b) :=
  fun n u hu _ => osep_flex hlv hI hag
    (fun k x hx => hap k x hx fun m y im args d _ hy hw hi => hC m y im args d hy hw hi) hC hr n u hu

/-- The guard `OApartSafeWhile` holds from a frame that agrees on the locations live at the entry
when it holds from the first frame, whose call returns, whose calls of imports meet their
preconditions and lend bytes in its blocks, and which writes no byte of the ranges `sh`
(`osep_flex`). -/
theorem oaps_flex {P : Lin.Prog} {I : List Imp} {lf : RegAlloc.LiveFn}
    {lv : RegAlloc.LiveSets} (hlv : lf.live P = some lv) (hI : ImpsFlex P lf I) {oracle : Oracle}
    {g : Nat} {f f' : Flat.Frame} (hag : ∀ x ∈ RegAlloc.liveAt lv g 0, f x = f' x) {h : Flat.Heap}
    {w : World} {b : Blocks} {o : Outcome} {clk : Nat} {sh : List (UInt64 × Nat)}
    (hap : OApartSafeWhile Millipede.X64.costModel P I oracle (linEntry g f h w b) sh)
    (hC : CallsMeet Millipede.X64.costModel P I oracle (linEntry g f h w b))
    (hL : CallsLend Millipede.X64.costModel P I oracle (linEntry g f h w b))
    (hS : SharedApart P I oracle (linEntry g f h w b) sh)
    (hr : OReturns Millipede.X64.costModel P I oracle g f h w b o clk) :
    OApartSafeWhile Millipede.X64.costModel P I oracle (linEntry g f' h w b) sh :=
  fun n u hu _ _ _ => osep_flex hlv hI hag
    (fun k x hx => hap k x hx (fun m y im args d _ hy hw hi => hC m y im args d hy hw hi)
      (fun m y _ hy hw => hL m y hy hw) (hS.writes k)) hC hr n u hu

/-- Two answers of export `j` of a compiled module from entries with the same words, oracle and
world, from memories that agree on the bytes lent to the export, agree on the returned words, the
world and the bytes of the writable lent ranges, and the first answer's clock is at most the
second's. The first answer's clock is reached from a placement, which serves the run from the second
memory with the first frame: that run reads only bytes of the root block, which the placement fills
alike in both memories, bytes of the lent blocks, on which the memories agree, or bytes it wrote
itself (`writtenBeforeRead_lent`), so `oreturns_agree` ends it alike. Then `oreturns_flex` ends the
run from the second frame alike, and the second answer bounds that run's clock. -/
theorem Part.answers_le {P : Part} {imps : List Export} {j : Nat} (C : P.CompiledI)
    (hne : P.passes.p ≠ []) (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e)
    {oracle : Oracle} {vs : List UInt64} {h h' : Flat.Heap} {w : World} {o o' : Outcome}
    {clk clk' : Nat} (hlen : vs.length = P.ar j) (hag : ∀ y, P.LentAt j vs y → h y = h' y)
    (ha : P.answers (imps.map (Export.imp P.k)) j oracle vs h w o clk)
    (ha' : P.answers (imps.map (Export.imp P.k)) j oracle vs h' w o' clk') :
    o.rets = o'.rets ∧ o.world = o'.world ∧ clk ≤ clk' ∧
      ∀ y, (∃ r ∈ P.lent j vs, Memory.InRange r.1 r.2 y) → o.bytes y = o'.bytes y := by
  have hOn := ImpShape.onLentAll hshape
  -- the placement that reaches the first answer's clock
  obtain ⟨f₁, hA₁, ⟨so, root, bytes, hsz, hap, o₀, hr₀⟩, hall₁⟩ := ha
  obtain ⟨f₂, hA₂, -, hall₂⟩ := ha'
  obtain ⟨p₁, c₁, -, hr₁, hc₁, hl₁, hs₁, rfl⟩ := hall₁ so root bytes hsz hap
  have hc₁eq : c₁ = clk := (oreturns_unique hr₀ hr₁).2.2.1
  have hwb := writtenBeforeRead_lent (st := rootStart (rootFill h root bytes) so root)
    (lent := P.lentBlocks j vs) hl₁
  have hW := Part.fill_agree hag root bytes
  -- the first frame from the second memory
  obtain ⟨q, hrq, hqr, hqw, hqb⟩ := oreturns_agree (h' := rootFill h' root bytes) hOn hW hwb hc₁ hr₁
  have hC' := callsMeet_agree (m := rootFill h' root bytes) hOn hW hwb hc₁
  have hL' := callsLend_agree (m := rootFill h' root bytes) hOn hW hwb hc₁ hl₁
  have hS' := sharedApart_agree (m := rootFill h' root bytes) hOn hW hwb hc₁ hs₁
  have hap' := oaps_agree (m := rootFill h' root bytes) hOn hW hwb hc₁ hl₁ hap
  -- the second frame from the second memory
  obtain ⟨hlv, hIF⟩ := P.viewFlex C hne hI hshape
  have hagf : ∀ x ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0, f₁ x = f₂ x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := C.live j x hx
    rw [hA₁ i (by omega), hA₂ i (by omega)]
  have hap₂ := oaps_flex hlv hIF hagf hap' hC' hL' hS' hrq
  obtain ⟨p₂, c₂, hle₂, hr₂, -, -, -, rfl⟩ := hall₂ so root bytes hsz hap₂
  obtain ⟨hclk, hb, hw, hrets⟩ := oreturns_flex hlv hIF hagf hrq hC' hr₂
  refine ⟨?_, by simp only [endOf_world]; rw [hw, hqw], by omega, fun y hy => ?_⟩
  · -- both runs halt, with zero words, or both return the same words
    cases hh : p₁.world.halted
    · have hh₂ : p₂.world.halted = false := by rw [hw, hqw]; exact hh
      rw [endOf_rets_running hh, endOf_rets_running hh₂, hrets (by rw [hqw]; exact hh), hqr]
    · have hh₂ : p₂.world.halted = true := by rw [hw, hqw]; exact hh
      rw [endOf_rets_halted hh, endOf_rets_halted hh₂]
  · -- a halted run keeps the entry's bytes, and a returning one the run's, which agree
    have hh₂ : p₂.world.halted = p₁.world.halted := by rw [hw, hqw]
    unfold endOf
    rw [hh₂]
    split
    · exact hag y (.inl hy)
    · simp only [Outcome.keep, any_inRange hy, ↓reduceIte]
      rw [hb]
      exact (hqb y (.inr (Part.lent_lentBlocks (.inl hy)))).symm

/-- Two answers of export `j` of a compiled module from entries with the same words, oracle and
world, from memories that agree on the bytes lent to the export, agree on the returned words, the
world, the clock and the bytes of the writable lent ranges, because each clock is at most the other
(`Part.answers_le`). -/
theorem Part.answers_agree {P : Part} {imps : List Export} {j : Nat} (C : P.CompiledI)
    (hne : P.passes.p ≠ []) (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e)
    {oracle : Oracle} {vs : List UInt64} {h h' : Flat.Heap} {w : World} {o o' : Outcome}
    {clk clk' : Nat} (hlen : vs.length = P.ar j) (hag : ∀ y, P.LentAt j vs y → h y = h' y)
    (ha : P.answers (imps.map (Export.imp P.k)) j oracle vs h w o clk)
    (ha' : P.answers (imps.map (Export.imp P.k)) j oracle vs h' w o' clk') :
    o.rets = o'.rets ∧ o.world = o'.world ∧ clk = clk' ∧
      ∀ y, (∃ r ∈ P.lent j vs, Memory.InRange r.1 r.2 y) → o.bytes y = o'.bytes y := by
  obtain ⟨hr, hwd, hle, hb⟩ := Part.answers_le C hne hI hshape hlen hag ha ha'
  exact ⟨hr, hwd, Nat.le_antisymm hle
    (Part.answers_le C hne hI hshape hlen (fun y hy => (hag y hy).symm) ha' ha).2.2.1, hb⟩

/-- The domain of export `j` of a compiled module reads only the bytes lent to it: an entry with
the same words, oracle and world from another memory that agrees on those bytes is in the domain
too, with the same answer's clock. Every placement fills the root block alike in both memories, and
the open run reads only bytes of the root block, of the lent blocks or bytes it wrote itself
(`readsIn_lent`). So the first memory's placement that reaches the clock moves to the second memory
(`oreturns_agree`, `oaps_agree`), and the guard of any placement from the second memory moves back to
the first (`oaps_back`), where the first answer ends the run, which then moves forward again. -/
theorem Part.dom_move {P : Part} {imps : List Export} {j : Nat}
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e)
    {oracle : Oracle} {vs : List UInt64} {h h' : Flat.Heap} {w : World}
    (hag : ∀ y, P.LentAt j vs y → h y = h' y)
    (hd : P.Dom (imps.map (Export.imp P.k)) j oracle vs h w) :
    P.Dom (imps.map (Export.imp P.k)) j oracle vs h' w := by
  have hOn := ImpShape.onLentAll hshape
  obtain ⟨o, clk, f, hf, ⟨so, root, bytes, hsz, hap, o₀, hr₀⟩, hall⟩ := hd
  refine ⟨o.keep (P.lent j vs) h', clk, f, hf, ⟨so, root, bytes, hsz, ?_⟩,
    fun so' root' bytes' hsz' hap' => ?_⟩
  · -- the placement that reaches the clock, from the second memory
    obtain ⟨-, -, -, -, hc₁, hl₁, -, -⟩ := hall so root bytes hsz hap
    have hwb := writtenBeforeRead_lent (st := rootStart (rootFill h root bytes) so root)
      (lent := P.lentBlocks j vs) hl₁
    have hW := Part.fill_agree hag root bytes
    obtain ⟨q, hrq, -⟩ := oreturns_agree (h' := rootFill h' root bytes) hOn hW hwb hc₁ hr₀
    exact ⟨oaps_agree (m := rootFill h' root bytes) hOn hW hwb hc₁ hl₁ hap, q, hrq⟩
  · -- any placement from the second memory is one from the first, where the answer ends the run
    have hW := Part.fill_agree hag root' bytes'
    have hapb := oaps_back (m := rootFill h' root' bytes') hOn hW
      (fun k x hx _ hL y hy => readsIn_lent Millipede.X64.costModel (viewP P.out P.passes)
        (imps.map (Export.imp P.k)) oracle (P.base + j) f (rootFill h root' bytes') w
        (rootStart (rootFill h root' bytes') so' root') (P.lentBlocks j vs) k x hx hL y hy) hap'
    obtain ⟨o', clk', hle, hr, hc, hl, hs, rfl⟩ := hall so' root' bytes' hsz' hapb
    have hwb := writtenBeforeRead_lent (st := rootStart (rootFill h root' bytes') so' root')
      (lent := P.lentBlocks j vs) hl
    obtain ⟨o₂, hr₂, hrets, hworld, hbytes⟩ := oreturns_agree (h' := rootFill h' root' bytes') hOn hW hwb hc hr
    refine ⟨o₂, clk', hle, hr₂, callsMeet_agree hOn hW hwb hc, callsLend_agree hOn hW hwb hc hl,
      sharedApart_agree hOn hW hwb hc hs, ?_⟩
    -- the two ends have the same words and world, and agree on the bytes of the writable lent ranges
    obtain ⟨r₂, b₂, w₂⟩ := o₂
    obtain ⟨r', b', w'⟩ := o'
    simp only at hrets hworld hbytes
    subst hrets hworld
    unfold endOf
    split
    · simp only [Outcome.keep, Outcome.mk.injEq, true_and, and_true]
      funext y
      split
      · rename_i hin; exact hag y (.inl (inRange_of_any hin))
      · rfl
    · simp only [Outcome.keep, Outcome.mk.injEq, true_and, and_true]
      funext y
      split
      · rename_i hin
        try rw [if_pos hin]
        exact (hbytes y (.inr (Part.lent_lentBlocks (.inl (inRange_of_any hin))))).symm
      · rfl

/-- An export of a compiled module, with imports that can stand for its signatures, reads only the
bytes lent to it. Its precondition is its domain, which moves between two memories that agree on
those bytes (`Part.dom_move`), and on that domain the answers chosen from the two memories agree
(`Part.answers_agree`). -/
theorem Part.expRead_of {P : Part} {imps : List Export} {j : Nat} {fn : Lin.Fn} (C : P.CompiledI)
    (hne : P.passes.p ≠ []) (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e) :
    P.ExpReadI imps j fn := by
  refine ⟨fun oracle vs h h' w hlen hag hp hp' => ?_, fun oracle vs h h' w _ hag =>
    ⟨Part.dom_move hshape hag, Part.dom_move hshape fun y hy => (hag y hy).symm⟩⟩
  simp only [Part.exp, Part.sig] at hp hp' ⊢
  simp only [Part.exp, Part.sig] at hlen
  obtain ⟨hr, hwd, hc, hb⟩ := Part.answers_agree C hne hI hshape hlen hag (answerOf_spec hp) (answerOf_spec hp')
  exact ⟨hr, hwd, hb, by simp only [Answers.cost]; rw [hc]⟩

/-- Each export of a compiled module reads only the bytes lent to it (`Part.expRead_of`). -/
theorem Part.expsRead {P : Part} (C : P.CompiledI) : P.ExpsRead := by
  intro imps j fn hI hshape hfn _
  have hne : P.passes.p ≠ [] := by rintro h; rw [h] at hfn; simp at hfn
  exact Part.expRead_of C hne hI hshape

/-- A run of the open semantics from states related by `ORel` is matched by a run of the same
length to related states, when every call of an import that the first run makes before its last
state meets the import's precondition. This is `orun_flex` with the calls asked only up to the
run's length. -/
theorem orun_flex_pre {costModel : CostModel} {P : Lin.Prog} {I : List Imp} {lf : RegAlloc.LiveFn}
    (hI : ImpsFlex P lf I) {oracle : Oracle} :
    ∀ (n : Nat) {s u s' : Lin.State}, ORel P lf s u →
      (∀ m x im args d, m < n → (osem costModel P I).run oracle s m = some x → x.world.halted = false →
        impAt P I x = some (im, args, d) → im.pre oracle (args.map (Flat.Operand.eval x.frame)) x.mem x.world) →
      (osem costModel P I).run oracle s n = some s' →
      ∃ u', (osem costModel P I).run oracle u n = some u' ∧ ORel P lf s' u'
  | 0, _, u, _, hR, _, h => by cases h; exact ⟨u, rfl, hR⟩
  | n + 1, s, u, s', hR, hC, h => by
    rw [Sem.run_succ] at h ⊢
    cases hs : ostep costModel P I oracle s with
    | none => change (ostep costModel P I oracle s).bind _ = _ at h; rw [hs] at h; cases h
    | some s₁ =>
      change (ostep costModel P I oracle s).bind _ = _ at h
      rw [hs, Option.bind_some] at h
      obtain ⟨u₁, hu₁, hR₁⟩ := ostep_flex hI hR
        (fun im args d hw hi => hC 0 s im args d (Nat.zero_lt_succ _) rfl hw hi) hs
      have hu₁' : (osem costModel P I).step oracle u = some u₁ := hu₁
      rw [hu₁', Option.bind_some]
      refine orun_flex_pre hI n hR₁ (fun m x im args d hm hx hw hi =>
        hC (m + 1) x im args d (by omega) ?_ hw hi) h
      rw [Sem.run_succ]
      change (ostep costModel P I oracle s).bind _ = _
      rw [hs, Option.bind_some]; exact hx

/-- A call of an import at a state related by `ORel` to a state whose call meets the import's
precondition meets it too, because related states call one import with the same live argument
words, memory and world. -/
theorem ORel.pre {P : Lin.Prog} {I : List Imp} {lf : RegAlloc.LiveFn} (hI : ImpsFlex P lf I)
    {oracle : Oracle} {x y : Lin.State} (hR : ORel P lf x y) {im : Imp} {args : List Flat.Operand}
    {d : Nat} (hyw : y.world.halted = false) (hi : impAt P I y = some (im, args, d))
    (hp : x.world.halted = false → impAt P I x = some (im, args, d) →
      im.pre oracle (args.map (Flat.Operand.eval x.frame)) x.mem x.world) :
    im.pre oracle (args.map (Flat.Operand.eval y.frame)) y.mem y.world := by
  rcases hR with hR | ⟨hh, hw, -, -⟩
  · obtain ⟨hfu, hpcu, hwu⟩ := (RegAlloc.Live.flex P lf).same hR
    have hix : impAt P I x = some (im, args, d) := by rw [← impAt_congr hfu hpcu]; exact hi
    obtain ⟨fn, g, hf, hc, hI'⟩ := impAt_eq_some.1 hix
    have hxw : x.world.halted = false := by rw [← hwu]; exact hyw
    obtain ⟨hmem, -⟩ := R_mem hR
    rw [hmem, hwu, ← ((hI g im hI').1 oracle _ _ (args_flex (fun lv h => lf.ok P lv h) hR hf hc)
      x.mem x.world).2.2]
    exact hp hxw hix
  · rw [hw, hh] at hyw; cases hyw

/-- The guard of the open run holds from a frame `f` when it holds from a frame `f'` that agrees
with `f` on the locations live at the entry. Up to a state at which the guard is asked, every
earlier call from `f` meets its import's precondition, so the run from `f'` stays related by `ORel`
(`orun_flex_pre`), its calls meet their preconditions too (`ORel.pre`), and the guard, which reads
the function, position, world and block state, carries back. -/
theorem oapart_flex_back {cm : CostModel} {P : Lin.Prog} {I : List Imp} {lf : RegAlloc.LiveFn}
    {lv : RegAlloc.LiveSets} (hlv : lf.live P = some lv) (hI : ImpsFlex P lf I) {oracle : Oracle}
    {g : Nat} {f f' : Flat.Frame} (hag : ∀ x ∈ RegAlloc.liveAt lv g 0, f x = f' x) {h : Flat.Heap}
    {w : World} {b : Blocks} (hap : OApartWhile cm P I oracle (linEntry g f' h w b)) :
    OApartWhile cm P I oracle (linEntry g f h w b) := by
  have hR0 := orel_entry hlv hag h w b
  intro n x hx hpre
  obtain ⟨u, hu, hR⟩ := orun_flex_pre hI n hR0 hpre hx
  -- the run from `f'` meets its calls' preconditions before `n`
  have hS := hap n u hu fun m y im args d hm hy hyw hi => by
    obtain ⟨x', hx'⟩ := Option.isSome_iff_exists.1
      (Sem.run_isSome_of_le (S := osem cm P I) (Nat.le_of_lt hm) (by rw [hx]; rfl))
    obtain ⟨y', hy', hRxy⟩ := orun_flex_pre hI m hR0
      (fun m' z im' args' d' hm' hz hzw hzi => hpre m' z im' args' d' (by omega) hz hzw hzi) hx'
    rw [hy] at hy'; cases hy'
    exact hRxy.pre hI hyw hi fun hxw hix => hpre m x' im args d hm hx' hxw hix
  -- the guard moves back along `ORel`
  rcases hR with hR | ⟨hh, -, -, -, hb⟩
  · obtain ⟨hf, hp, hw⟩ := (RegAlloc.Live.flex P lf).same hR
    unfold OSepAt at hS ⊢
    rw [R_blocks hR, impAt_congr hf hp, hw] at hS
    exact hS
  · exact ⟨hb ▸ hS.1, fun hy => by rw [hh] at hy; cases hy⟩

/-- The open call of function `g` from a frame `f'` that agrees with `f` on the locations live at
`g`'s entry ends with the same outcome and clock as the call from `f`, when every call of an import
that the call from `f` makes meets the import's precondition. The run from `f'` stays related by
`ORel` (`orun_flex`) and so ends too, and `oreturns_flex` compares the two ends. -/
theorem oreturns_flex_of {cm : CostModel} {P : Lin.Prog} {I : List Imp} {lf : RegAlloc.LiveFn}
    {lv : RegAlloc.LiveSets} (hlv : lf.live P = some lv) (hI : ImpsFlex P lf I) {oracle : Oracle}
    {g : Nat} {f f' : Flat.Frame} (hag : ∀ x ∈ RegAlloc.liveAt lv g 0, f x = f' x) {h : Flat.Heap}
    {w : World} {b : Blocks} {o : Outcome} {clk : Nat} (hr : OReturns cm P I oracle g f h w b o clk)
    (hC : CallsMeet cm P I oracle (linEntry g f h w b)) : OReturns cm P I oracle g f' h w b o clk := by
  classical
  have hr' := hr
  obtain ⟨n, s, hn, -, -, -, hend⟩ := hr'
  have hfs : OFinal P s := hend.imp id (by rintro ⟨fn, a, b, c, -⟩; exact ⟨fn, a, b, c⟩)
  obtain ⟨u, hu, hR⟩ := orun_flex hI n (orel_entry hlv hag h w b) hC hn
  have hfu := hR.final hfs
  -- the end from `f'`, with the returned words of its function when it runs
  let o₂ : Outcome := ⟨if u.world.halted then o.rets
    else ((P.funs[u.fn]?).map fun fn => fn.ret.map (·.eval u.frame)).getD [], u.mem, u.world⟩
  have h2 : OReturns cm P I oracle g f' h w b o₂ u.clock := by
    refine ⟨n, u, hu, rfl, rfl, rfl, ?_⟩
    by_cases hh : u.world.halted = true
    · exact .inl hh
    · obtain ⟨fn, hst, hf, hi⟩ := hfu.resolve_left hh
      exact .inr ⟨fn, hst, hf, hi, by simp [o₂, hh, hf]⟩
  obtain ⟨hclk, hb, hw, hrets⟩ := oreturns_flex hlv hI hag hr hC h2
  have ho : o₂ = o := by
    obtain ⟨r, by', w'⟩ := o
    simp only at hb hw hrets
    simp only [o₂] at hb hw hrets ⊢
    by_cases hh : u.world.halted = true
    · have hh' : w'.halted = true := hw ▸ hh
      simp [hh', hb, hw]
    · have := hrets (by rw [← hw]; simpa using hh)
      simp only [hh, Bool.false_eq_true, ↓reduceIte] at this ⊢
      rw [this, hb, hw]
  rw [← ho, ← hclk]; exact h2

end Millipede.Comp.X64
