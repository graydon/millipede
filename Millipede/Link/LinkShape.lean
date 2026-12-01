module

public import Millipede.Link.ModuleAbi
public import Millipede.Link.OpenLocal

@[expose] public section

/-!
# The shape of each import in a link of compiled modules

A compiled module is compiled against signatures of the functions it imports, and the link gives
each import the contract that the exporting module's compile gives the function of that name.
When both modules were compiled under the same options and the linker found the import's
signature equal to the export's, that contract has every property of `ImpShape` that the proof of
the importing module reads. `Part.impShape_exp` proves this for one export, and
`modulesOf_shapes` for every import of every module that `modulesOf` builds from compiled
modules in link order.

Most properties come from what the exporter's compile ran and checked. One says that on its domain
the export's meaning returns the function's number of words unless it halts, which holds because
on its domain the export's open call returns from the function it entered. Two more say that the
export's meaning and its domain read only the bytes it owns. They follow from two properties of the
export's open Lin call. The call answers at most one
outcome and clock, because the open semantics is deterministic and the frame's dead locations do
not matter (`Part.answersOne`). It reads only the program's data region, because Lin reads memory
only within the data region and each import it calls owns and reads bytes of that region only
(`Part.answersLocal`).
-/

namespace Millipede.Comp.X64

open Millipede.Mod

/-- What the link theorems read of a compiled module beyond its compile (proof-only evidence).
The compile ran under the standard convention, and its selection gave `P.sel`. Every location live
at an export's entry is the pinned location of one of its argument words. Each export has between
one and six argument words, and the constant of each export's bound is `cgOf` of the module's
potentials, which is a choice. -/
structure Part.Compiled (P : Part) : Prop where
  abi : P.o.abi = true
  run : ModRun (x64Tgt P.o) P.o P.s P.out P.passes
  sel : P.Selected
  live : ∀ j x, x ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0 →
    ∃ i, i < P.ar j ∧ x = P.k + Compile.x64Args.getD i 0
  ar : ∀ j fn, P.passes.p[j]? = some fn → P.exported j fn = true → 0 < P.ar j ∧ P.ar j ≤ 6
  cg : P.cg = P.cgOf P.passes.pot.get

/-- The bytes an export of a compiled module owns are the program's data region. -/
theorem Part.sig_owned (P : Part) (D : UInt64) (M : Nat) (I : List Imp) (j : Nat) (fn : Lin.Fn)
    (b : UInt64) (vs : List UInt64) (y : UInt64) :
    (P.sig D M I j fn).Owned b vs y ↔ Memory.InRange D M y := by
  simp [Sig.Owned, Part.sig, Memory.InRange]

/-- The meaning of each export of a compiled module leaves the bytes it does not own as they
were: the answer keeps every byte outside the program's data region, and so does the meaning of an
entry without an answer. -/
theorem Part.exp_keeps (P : Part) (D : UInt64) (M : Nat) (imps : List Export) (j : Nat)
    (fn : Lin.Fn) : (P.exp D M imps j fn).Keeps := by
  intro oracle b vs h w y hy
  have hy' : ¬ (y - D).toNat < M := fun hlt => hy ((P.sig_owned D M _ j fn b vs y).2 hlt)
  simp only [Part.exp, Answers.mean, answerOf]
  split
  · rename_i hx
    obtain ⟨f, o', -, -, -, -, ho⟩ := Classical.choose_spec hx
    rw [ho]
    simp [Outcome.keep, hy']
  · rfl

/-- The frame of each own function of a compiled module fits x64's limit, which the selector
checked when it selected the function. -/
theorem Part.frame_lt {P : Part} (hs : P.Selected) {j : Nat} {fn : Lin.Fn}
    (hj : P.passes.p[j]? = some fn) : fn.frame < 2 ^ 24 := by
  have hl : P.sel.length = P.passes.p.length := (length_mapM_ok hs).trans List.length_zipIdx
  obtain ⟨r, hr⟩ : ∃ r, P.sel[j]? = some r := ⟨_, List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 hj).1; omega)⟩
  obtain ⟨x, hx, hf⟩ := mapM_ok_get hs j r hr
  simp only [List.getElem?_zipIdx, hj, Option.map_some, Option.some.injEq] at hx
  subst hx
  unfold Sel.selFn at hf
  split at hf
  · rename_i hok
    exact ((Millipede.X64.fnOk_iff (mb := P.o.selX64) (lvo := some P.passes.lv) (pl := {}) (ms := "")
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

/-- On its domain, the meaning of an export of a compiled module returns the function's number of
words. A call that halts answers that number of zero words, and the open call that the meaning
chooses otherwise returns from the function it entered, which is the export's own function,
because a run from that entry with nothing suspended runs it. -/
theorem Part.exp_retsLen {P : Part} {D : UInt64} {M : Nat} {imps : List Export} {j : Nat}
    {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn) : (P.exp D M imps j fn).RetsLen := by
  intro oracle b vs h w _ _ hd
  have hs := answerOf_spec (R := P.answers D M (imps.map (Export.imp P.k)) j) (Part.answers_of_dom hd)
  simp only [Part.exp, Answers.mean]
  generalize answerOf (P.answers D M (imps.map (Export.imp P.k)) j) oracle b vs h w = p at hs
  obtain ⟨f, o', -, ⟨n, s, hr, -, -, hwo, hend⟩, -, hhalt, hp⟩ := hs
  rw [hp]
  simp only [Outcome.keep]
  rcases hend with hh | ⟨fn', hst, hf, -, hrets⟩
  · rw [hhalt (hwo ▸ hh)]; simp [Part.sig, hj]
  rw [orun_root hr hst] at hf
  have hv : (P.viewM M).funs[P.base + j]? = some fn := by
    show (viewP P.out P.passes).funs[_]? = _
    rw [viewP_own]; exact hj
  rw [hv] at hf; cases hf
  rw [hrets]
  simp [Part.sig]

/-- Each export of a compiled module can stand for an import of another module compiled under the
same options against the export's own signature, when the export's meaning and domain read only the
bytes it owns, in a program whose data region fits the address space. The signature records the
frame, returned words, live set and potential that the exporter's compile computed, and the export's
contract takes its stack and words read from the same computation. -/
theorem Part.impShape_exp {P : Part} (C : P.Compiled) {D : UInt64} {M : Nat}
    (hDM : D.toNat + M < 2 ^ 64) {imps : List Export} (hI : imps.length = P.base)
    {j : Nat} {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn) (hex : P.exported j fn = true)
    (hon : (P.exp D M imps j fn).OnOwned) (hpo : (P.exp D M imps j fn).PreOnOwned) {out : Mod.Out}
    {g : Nat} {sg : Mod.Sig} (hg : out.imports[g]? = some sg) (hsg : P.out.exports[j]? = some sg) :
    ImpShape D M P.k (Compile.x64C P.o) out g (P.exp D M imps j fn) := by
  have MR := C.run
  have hsg' := hsg
  rw [MR.exports] at hsg'
  obtain ⟨-, -, fp, -, -, hp, -, hfr, hrets, hent, hlv⟩ := expsOf_get hsg'
  rw [hj] at hp; cases hp
  have hpot := expsOf_pot hsg'
  have hr2 : fn.ret.length ≤ 2 := by
    simp only [Part.exported, Bool.and_eq_true, decide_eq_true_eq] at hex; exact hex.1.1
  obtain ⟨h0, h6⟩ := C.ar j fn hj hex
  have hsame : ∀ sg', out.imports[g]? = some sg' → sg' = sg := fun sg' h => by
    rw [hg] at h; cases h; rfl
  refine
    { sig := ⟨sg, hg, Part.name_eq hsg, hrets.symm⟩
      fits := ⟨h6, hr2⟩
      pos := h0
      base := rfl
      region := fun B => ⟨fun vs y hy => inDataN_of_inRange (by omega)
          ((P.sig_owned D M _ j fn B vs y).1 hy), fun r hr => by
        simp only [Part.exp, Part.sig, List.mem_singleton] at hr
        subst hr; exact Nat.le_refl _⟩
      onOwned := hon
      preOnOwned := hpo
      keeps := P.exp_keeps D M imps j fn
      retsLen := P.exp_retsLen hj
      overLe := fun _ _ _ _ _ => Nat.le_add_left _ _
      reads := fun sg' h i _ hr => by
        rw [hsame sg' h, hlv]
        simpa [Part.exp, Part.sig] using hr
      stack := fun sg' h => by
        rw [hsame sg' h, hfr]
        have hst := (P.sig_stack (D := D) (M := M) hI hj).1
        simp only [Part.exp]
        rw [hst, Lin.fnNeed]
        exact Nat.le_add_right _ _
      fit := fun sg' h => by
        rw [hsame sg' h, hfr, hrets]; exact ⟨Part.frame_lt C.sel hj, hr2⟩
      entryLive := fun sg' h x hx => by
        rw [hsame sg' h, hlv] at hx
        obtain ⟨-, -, -, -, -, hargs⟩ := MR.emit_inv
        have hA := argsFn_of (by simpa [x64Tgt, C.abi] using hargs) hj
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
        have hent1 : (Millipede.X64.entrySub P.k (Compile.x64C P.o) P.o.selX64 fn).length ≤ 1 := by
          rcases Millipede.X64.entrySub_cases P.k (Compile.x64C P.o) P.o.selX64 fn with h | h <;>
            simp [h]
        have hsv := Sel.abiSaveList_length_le P.k (viewP P.out P.passes) fn
        have hov := over_le_sigPot sg.rets v₀
        simp only [Part.exp, C.cg, Part.cgOf, hj, hv₀, Option.getD_some]
        rw [hfr]
        omega }

/-- The open call of the module's own function `j` with the imports `I`, in a program whose data
region is the `M` bytes at `D`, entered with its number of argument words, answers at most one
outcome and clock (proof-only). -/
def Part.AnswersOne (P : Part) (D : UInt64) (M : Nat) (I : List Imp) (j : Nat) : Prop :=
  ∀ oracle b (vs : List UInt64) h w o clk o' clk', vs.length = P.ar j → P.answers D M I j oracle b vs h w o clk →
    P.answers D M I j oracle b vs h w o' clk' → o = o' ∧ clk = clk'

/-- The open call of the module's own function `j` with the imports `I`, entered with its number of
argument words, reads only the program's data region of `M` bytes at `D` (proof-only). From a
memory that agrees with the entry memory there, it answers with the same clock, words and world
and the same bytes there. -/
def Part.AnswersLocal (P : Part) (D : UInt64) (M : Nat) (I : List Imp) (j : Nat) : Prop :=
  ∀ oracle b (vs : List UInt64) h h' w o clk, vs.length = P.ar j →
    (∀ y, Memory.InRange D M y → h y = h' y) → P.answers D M I j oracle b vs h w o clk →
    ∃ o', P.answers D M I j oracle b vs h' w o' clk ∧ o'.rets = o.rets ∧ o'.world = o.world ∧
      ∀ y, Memory.InRange D M y → o'.bytes y = o.bytes y

/-- The meaning and the bound of an export of a compiled module read only the bytes it owns, and
its meaning writes only those, when its open call answers at most once and reads only the data
region. The meaning is the answer that the contract chooses, and a memory that agrees on the owned
bytes has an answer exactly when the entry memory has one, the same one up to those bytes. -/
theorem Part.exp_onOwned {P : Part} {D : UInt64} {M : Nat} {imps : List Export} {j : Nat}
    (fn : Lin.Fn) (hone : P.AnswersOne D M (imps.map (Export.imp P.k)) j)
    (hloc : P.AnswersLocal D M (imps.map (Export.imp P.k)) j) : (P.exp D M imps j fn).OnOwned := by
  intro oracle b vs h h' w hlen hag
  have hl : vs.length = P.ar j := hlen
  have hag' : ∀ y, Memory.InRange D M y → h y = h' y :=
    fun y hy => hag y ((P.sig_owned D M _ j fn b vs y).2 hy)
  have hown : ∀ y, (P.exp D M imps j fn).sig.Owned b vs y ↔ Memory.InRange D M y :=
    P.sig_owned D M _ j fn b vs
  simp only [hown]
  simp only [Part.exp, Part.sig, Answers.mean, Answers.cost]
  unfold Part.AnswersOne at hone
  unfold Part.AnswersLocal at hloc
  generalize P.answers D M (imps.map (Export.imp P.k)) j = R at hone hloc
  by_cases hx : ∃ o clk, R oracle b vs h w o clk
  · have hs := answerOf_spec hx
    obtain ⟨o', hr', hrets, hwo, hby⟩ := hloc oracle b vs h h' w _ _ hl hag' hs
    have hs' := answerOf_spec (R := R) (h := h') ⟨_, _, hr'⟩
    obtain ⟨h1, h2⟩ := hone oracle b vs h' w _ _ _ _ hl hs' hr'
    rw [h1, h2]
    exact ⟨hrets.symm, hwo.symm, fun y hy => (hby y hy).symm, rfl⟩
  · have hx' : ¬ ∃ o clk, R oracle b vs h' w o clk := fun ⟨o, clk, hr⟩ => by
      obtain ⟨o', hr', -⟩ := hloc oracle b vs h' h w o clk hl (fun y hy => (hag' y hy).symm) hr
      exact hx ⟨o', clk, hr'⟩
    have e1 : ¬ ∃ p : Outcome × Nat, R oracle b vs h w p.1 p.2 := fun ⟨p, hp⟩ => hx ⟨p.1, p.2, hp⟩
    have e2 : ¬ ∃ p : Outcome × Nat, R oracle b vs h' w p.1 p.2 := fun ⟨p, hp⟩ => hx' ⟨p.1, p.2, hp⟩
    simp only [answerOf, e1, e2, ↓reduceDIte]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | exact hag' | rfl

/-- The view of a compiled module's own function `j` checks against the module's live sets, and
each import that can stand for its signature reads only the argument words of locations live at
its entry and returns its stub's number of words, when the module has functions. -/
theorem Part.viewFlex {P : Part} (C : P.Compiled) (hne : P.passes.p ≠ []) {D : UInt64} {M : Nat}
    {imps : List Export} (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape D M P.k (Compile.x64C P.o) P.out g e) :
    (RegAlloc.LiveFn.fixed P.passes.lv).live (P.viewM M) = some P.passes.lv ∧
      ImpsFlex (P.viewM M) (.fixed P.passes.lv) (imps.map (Export.imp P.k)) := by
  have F := PassFacts.of C.run.passes
  have hlv : (RegAlloc.LiveFn.fixed P.passes.lv).live (P.viewM M) = some P.passes.lv := by
    simp only [RegAlloc.LiveFn.fixed, C.run.viewCheck hne M, ite_true]
  refine ⟨hlv, ?_⟩
  intro g im him
  obtain ⟨e, he, rfl⟩ : ∃ e, imps[g]? = some e ∧ e.imp P.k = im := by
    simpa [List.getElem?_map] using him
  have hsh := hshape g e he
  have hg : g < P.base := by rw [← hI]; exact (List.getElem?_eq_some_iff.1 he).1
  obtain ⟨sg, hsg, -, hrets⟩ := hsh.sig
  refine ⟨Export.imp_readsLive fun i hi hr => ?_, fun oracle D vs h w hw hpre hno => ?_⟩
  · rw [hlv]
    have := hsh.reads sg hsg i hi hr
    rw [← F.live_import hg (by simpa using hsg)] at this
    simpa [RegAlloc.Live.liveIn] using this
  · have hst : (P.viewM M).funs[g]? = some (stubOf sg.frame sg) := P.view_stub hg hsg
    rw [retLen_of hst, show (stubOf sg.frame sg).ret.length = e.sig.rets by simp [stubOf, hrets]]
    exact hsh.retsLen oracle _ _ h w (argWords_length _ _ _ _) hw hpre

/-- The open call of a compiled module's own function `j` answers at most one outcome and clock
when the module has functions and its imports can stand for its signatures. The open semantics is
deterministic, and a run that reaches `ret` with nothing suspended can take no further step, so
the end of each run is unique. Two frames with the argument words in their pinned locations agree
on every location live at the function's entry, so the two runs stay related up to dead
locations: each import reads only the argument words of locations live at its entry and returns
its signature's number of words. A call that halts returns no words. -/
theorem Part.answersOne {P : Part} (C : P.Compiled) (hne : P.passes.p ≠ []) {D : UInt64} {M : Nat}
    {imps : List Export} (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape D M P.k (Compile.x64C P.o) P.out g e) (j : Nat) :
    P.AnswersOne D M (imps.map (Export.imp P.k)) j := by
  intro oracle b vs h w o clk o' clk' hl h₁ h₂
  obtain ⟨f, o₁, hA, hR₁, hC₁, hh₁, ho₁⟩ := h₁
  obtain ⟨f', o₂, hA', hR₂, -, hh₂, ho₂⟩ := h₂
  obtain ⟨hlv, hIF⟩ := P.viewFlex C hne hI hshape
  have hag : ∀ x ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0, f x = f' x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := C.live j x hx
    rw [hA i (by omega), hA' i (by omega)]
  obtain ⟨hc, hb, hwo, hr⟩ := oreturns_flex hlv hIF hag hR₁ hC₁ hR₂
  have hrets : o₂.rets = o₁.rets := by
    cases hh : o₁.world.halted
    · exact hr hh
    · rw [hh₁ hh, hh₂ (by rw [hwo]; exact hh)]
  subst ho₁ ho₂
  obtain ⟨r₁, b₁, w₁⟩ := o₁
  obtain ⟨r₂, b₂, w₂⟩ := o₂
  simp only at hb hwo hrets
  subst hb hwo hrets
  exact ⟨rfl, hc.symm⟩

/-- The import of an export whose owned bytes lie in a data region, which reads and writes only the
bytes it owns, keeps every other byte and whose precondition reads only the bytes it owns, is local
to that region. -/
theorem Export.imp_local {k : Nat} {e : Export} (hon : e.OnOwned) (hpo : e.PreOnOwned)
    (hk : e.Keeps) {D : UInt64}
    {M : Nat} {vs : List UInt64}
    (hreg : e.InRegion D M (e.sig.baseOfArgs D (argWords k e.sig D vs))) :
    (e.imp k).Local D M vs := by
  intro oracle h h' w hA
  have hown : ∀ y, e.sig.Owned (e.sig.baseOfArgs D (argWords k e.sig D vs)) (argWords k e.sig D vs) y →
      Memory.InRange D M y := by
    intro y hy
    have := inRange_of_inDataN (i := 0) (hreg.1 _ y hy) (by omega)
    simpa using this
  obtain ⟨e1, e2, e3, e4⟩ := hon oracle _ _ h h' w (argWords_length _ _ _ _)
    fun y hy => (hA y (hown y hy)).symm
  have e5 := hpo oracle _ _ h h' w (argWords_length _ _ _ _) fun y hy => (hA y (hown y hy)).symm
  refine ⟨e1.symm, e2.symm, fun y hy => ?_, by simp only [Export.imp, e4], e5.symm⟩
  by_cases ho : e.sig.Owned (e.sig.baseOfArgs D (argWords k e.sig D vs)) (argWords k e.sig D vs) y
  · exact (e3 y ho).symm
  · simp only [Export.imp]
    rw [hk _ _ _ _ _ _ ho, hk _ _ _ _ _ _ ho]
    exact hA y hy

/-- The open call of an export of a compiled module reads only the program's data region, when its
imports can stand for the module's signatures. Each import owns bytes of the region only and,
reading and writing only the bytes it owns and with a precondition that reads only those, is local
there. Lin's loads, stores and extern calls read only
bytes of the region, because they are stuck outside it, and each of their writes changes a byte the
same way in any memory. -/
theorem Part.answersLocal {P : Part} {D : UInt64} {M : Nat} {imps : List Export}
    (hshape : ∀ g e, imps[g]? = some e → ImpShape D M P.k (Compile.x64C P.o) P.out g e) (j : Nat) :
    P.AnswersLocal D M (imps.map (Export.imp P.k)) j := by
  intro oracle b vs h h' w o clk hl hag hans
  have hA : HAgree D M h h' := fun y hy => (hag y hy).symm
  obtain ⟨f, o₁, hargs, hR, hC, hh, rfl⟩ := hans
  have himp : ∀ k x, (osem Millipede.X64.costModel D (P.viewM M) (imps.map (Export.imp P.k))).run oracle
      (linEntry (P.base + j) f h w) k = some x → ∀ im args d,
      impAt (P.viewM M) (imps.map (Export.imp P.k)) x = some (im, args, d) →
      im.Local D (P.viewM M).mem (args.map (Flat.Operand.eval x.frame)) := by
    intro k x hx im args d hi
    obtain ⟨fn', g', hf, hc, hI'⟩ := impAt_eq_some.1 hi
    obtain ⟨e, he, rfl⟩ : ∃ e, imps[g']? = some e ∧ e.imp P.k = im := by
      simpa [List.getElem?_map] using hI'
    have hsh := hshape g' e he
    exact Export.imp_local hsh.onOwned hsh.preOnOwned hsh.keeps (hsh.region _)
  obtain ⟨bytes, hR', hB, hC'⟩ := oreturns_local (extLocal _ _ _) himp hA hR hC
  refine ⟨Outcome.keep ⟨o₁.rets, bytes, o₁.world⟩ D M h',
    ⟨f, _, hargs, hR', hC', hh, rfl⟩, rfl, rfl, fun y hy => ?_⟩
  have hy' : (y - D).toNat < M := hy
  simp only [Outcome.keep, hy', ite_true]
  exact hB y hy

/-- The domain of an export of a compiled module reads only the bytes it owns, when its open call
reads only the data region: an entry heap has an answer exactly when a heap that agrees with it on
the region has one. -/
theorem Part.exp_preOnOwned {P : Part} {D : UInt64} {M : Nat} {imps : List Export} {j : Nat}
    (fn : Lin.Fn) (hloc : P.AnswersLocal D M (imps.map (Export.imp P.k)) j) :
    (P.exp D M imps j fn).PreOnOwned := by
  intro oracle b vs h h' w hlen hag
  have hag' : ∀ y, Memory.InRange D M y → h y = h' y :=
    fun y hy => hag y ((P.sig_owned D M _ j fn b vs y).2 hy)
  constructor
  · rintro ⟨o, clk, hr⟩
    obtain ⟨o', hr', -⟩ := hloc oracle b vs h h' w o clk hlen hag' hr
    exact ⟨o', clk, hr'⟩
  · rintro ⟨o, clk, hr⟩
    obtain ⟨o', hr', -⟩ := hloc oracle b vs h' h w o clk hlen (fun y hy => (hag' y hy).symm) hr
    exact ⟨o', clk, hr'⟩

/-- The meaning of each export of a compiled module without the entry function reads only the bytes
it owns and writes only those, and so does its domain, when its imports can stand for the module's
signatures. -/
def ExportsOnOwned : Prop :=
  ∀ (P : Part) (D : UInt64) (M : Nat) (imps : List Export), P.Compiled → imps.length = P.base →
    (∀ g e, imps[g]? = some e → ImpShape D M P.k (Compile.x64C P.o) P.out g e) →
    ∀ j fn, P.passes.p[j]? = some fn → P.exported j fn = true →
      (P.exp D M imps j fn).OnOwned ∧ (P.exp D M imps j fn).PreOnOwned

/-- Each export's meaning and domain read only the bytes it owns, because each export's open call
answers at most once and reads only the data region. -/
theorem exportsOnOwned : ExportsOnOwned :=
  fun _ _ _ _ C hI hsh j fn hj _ =>
    ⟨Part.exp_onOwned fn (Part.answersOne C (by rintro h; simp [h] at hj) hI hsh j)
      (Part.answersLocal hsh j), Part.exp_preOnOwned fn (Part.answersLocal hsh j)⟩

/-- The cost of an export of a compiled module in a caller's open semantics is the clock that the
contract chooses for the export's own open call, because the part of its bound that the caller's
budget pays is the constant of that bound. -/
theorem Part.exp_imp_cost (P : Part) (D : UInt64) (M : Nat) (imps : List Export) (j : Nat) (fn : Lin.Fn) (k : Nat)
    (oracle : Oracle) (vs : List UInt64) (h : Flat.Heap) (w : World) :
    ((P.exp D M imps j fn).imp k).cost oracle D vs h w =
      (answerOf (P.answers D M (imps.map (Export.imp P.k)) j) oracle
        ((P.exp D M imps j fn).sig.baseOfArgs D (argWords k (P.exp D M imps j fn).sig D vs))
        (argWords k (P.exp D M imps j fn).sig D vs) h w).2 := by
  simp [Export.imp, Part.exp, Part.sig, Answers.cost]

/-- On the export's domain, the export's meaning and cost in
a caller's open semantics are an outcome and the clock of that open call: the call from a frame
with the argument words in their pinned locations returns them, up to the bytes outside the data
region, which the outcome takes from the entry. -/
theorem Part.exp_imp_answers (P : Part) (D : UInt64) (M : Nat) (imps : List Export) (j : Nat) (fn : Lin.Fn) (k : Nat)
    (oracle : Oracle) (vs : List UInt64) (h : Flat.Heap) (w : World)
    (hx : ∃ o clk, P.answers D M (imps.map (Export.imp P.k)) j oracle
      ((P.exp D M imps j fn).sig.baseOfArgs D (argWords k (P.exp D M imps j fn).sig D vs))
      (argWords k (P.exp D M imps j fn).sig D vs) h w o clk) :
    P.answers D M (imps.map (Export.imp P.k)) j oracle
      ((P.exp D M imps j fn).sig.baseOfArgs D (argWords k (P.exp D M imps j fn).sig D vs))
      (argWords k (P.exp D M imps j fn).sig D vs) h w
      (((P.exp D M imps j fn).imp k).mean oracle D vs h w) (((P.exp D M imps j fn).imp k).cost oracle D vs h w) := by
  rw [P.exp_imp_cost D M]
  exact answerOf_spec hx

/-! ## Every import of a link of compiled modules -/

/-- Any import signature and any export signature of the compiled modules `ps` that carry one name
are equal. The linker checks this of the modules it links, which export each name at most once. -/
def SigsAgree (ps : List Part) : Prop :=
  ∀ P ∈ ps, ∀ P' ∈ ps, ∀ sg ∈ P.out.imports, ∀ sg' ∈ P'.out.exports, sg'.name = sg.name → sg' = sg

/-- Export `e` is the export of an own function of a module among `all` in a program whose data
region is the `M` bytes at `D`, built with as many imports as that module has, and its meaning
and its domain read only the bytes it owns (proof-only). -/
def ExpOf (D : UInt64) (M : Nat) (all : List Part) (e : Export) : Prop :=
  ∃ P ∈ all, ∃ (imps : List Export) (j : Nat) (fn : Lin.Fn), P.passes.p[j]? = some fn ∧
    P.exported j fn = true ∧ imps.length = P.base ∧ e = P.exp D M imps j fn ∧ e.OnOwned ∧
    e.PreOnOwned

/-- An export of a module among `all` that carries the name of an import signature of a module
among `all` can stand for that import, when every module of `all` is compiled under options `o`
and their signatures agree. -/
theorem impShape_of_expOf {all : List Part} {o : Compile.Options} (C : ∀ P ∈ all, P.Compiled)
    (ho : ∀ P ∈ all, P.o = o) (hag : SigsAgree all) {D : UInt64} {M : Nat}
    (hDM : D.toNat + M < 2 ^ 64) {P : Part} (hP : P ∈ all) {g : Nat}
    {sg : Mod.Sig} (hg : P.out.imports[g]? = some sg) {e : Export} (he : ExpOf D M all e)
    (hn : e.name = sg.name) : ImpShape D M P.k (Compile.x64C P.o) P.out g e := by
  obtain ⟨P', hP', imps, j, fn, hj, hex, hI, rfl, hon, hpo⟩ := he
  have MR := (C P' hP').run
  have hlen : P'.out.exports.length = P'.passes.p.length := by
    have L := (PassFacts.of MR.passes).lengths
    rw [MR.exports]
    simp only [expsOf, List.length_map, List.length_zipIdx, List.length_zip]
    omega
  obtain ⟨sg', hsg'⟩ : ∃ sg', P'.out.exports[j]? = some sg' :=
    ⟨_, List.getElem?_eq_getElem (by have := (List.getElem?_eq_some_iff.1 hj).1; omega)⟩
  have heq : sg' = sg := hag P hP P' hP' sg (List.mem_of_getElem? hg) sg' (List.mem_of_getElem? hsg')
    (by rw [← Part.name_eq hsg']; exact hn)
  subst heq
  have h := Part.impShape_exp (C P' hP') hDM hI hj hex hon hpo hg hsg'
  show ImpShape D M (Compile.x64K P.o) (Compile.x64C P.o) P.out g _
  rw [ho P hP, ← ho P' hP']
  exact h

/-- Every module that `modulesOf` builds from compiled modules has, for each of its imports, a
contract that can stand for the signature its compile read, when the modules are compiled under
one set of options, their imports resolve, their signatures agree as the linker checks, every
contract among the initial `avail` is an export of one of them. Each module is the module of one
of the compiled modules with as many imports as that compile read. -/
theorem modulesOf_shapes {all : List Part} {o : Compile.Options} (C : ∀ P ∈ all, P.Compiled)
    (ho : ∀ P ∈ all, P.o = o) (hag : SigsAgree all) {D : UInt64} {M : Nat}
    (hDM : D.toNat + M < 2 ^ 64) :
    ∀ (avail : List Export) (ps : List Part), (∀ P ∈ ps, P ∈ all) →
      (∀ e ∈ avail, ExpOf D M all e) → Resolves D M avail ps →
      ∀ N ∈ modulesOf D M avail ps, ∃ P ∈ ps, N = moduleOf P D M N.imps ∧ N.imps.length = P.base ∧
        ∀ g e, N.imps[g]? = some e → ImpShape D M P.k (Compile.x64C P.o) P.out g e
  | _, [], _, _, _ => by simp [modulesOf]
  | avail, P :: ps, hsub, hav, ⟨hi, hr⟩ => by
    have hP := hsub P List.mem_cons_self
    have hshape : ∀ g e, (P.out.imports.map (resolve avail))[g]? = some e →
        ImpShape D M P.k (Compile.x64C P.o) P.out g e := by
      intro g e he
      simp only [List.getElem?_map, Option.map_eq_some_iff] at he
      obtain ⟨sg, hsg, rfl⟩ := he
      obtain ⟨hmem, hn⟩ := resolve_mem (hi sg (List.mem_of_getElem? hsg))
      exact impShape_of_expOf C ho hag hDM hP hsg (hav _ hmem) hn
    have hlen : (P.out.imports.map (resolve avail)).length = P.base := by simp
    intro N hN
    simp only [modulesOf, List.mem_cons] at hN
    rcases hN with rfl | hN
    · exact ⟨P, List.mem_cons_self, rfl, hlen, hshape⟩
    · refine (modulesOf_shapes C ho hag hDM _ ps (fun Q hQ => hsub Q (List.mem_cons_of_mem _ hQ))
        (fun e he => ?_) hr N hN).imp fun Q ⟨hQ, h⟩ => ⟨List.mem_cons_of_mem _ hQ, h⟩
      rcases List.mem_append.1 he with he | he
      · exact hav e he
      · simp only [moduleOf, Part.exps, List.mem_map, List.mem_filter] at he
        obtain ⟨⟨fn, j⟩, ⟨hx, hex⟩, rfl⟩ := he
        have hj : P.passes.p[j]? = some fn := by simpa using List.mem_zipIdx_iff_getElem?.1 hx
        exact ⟨P, hP, _, j, fn, hj, hex, hlen, rfl,
          exportsOnOwned P D M _ (C P hP) hlen hshape j fn hj hex⟩

end Millipede.Comp.X64
