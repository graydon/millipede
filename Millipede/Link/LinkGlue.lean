module

public import Millipede.Link.LinkShape
public import Millipede.Link.OpenGlue

@[expose] public section

/-!
# An export of a compiled module as a function of the linked program

The modules of a link make one Lin program together, in which each module's functions follow
those of the modules before it. An export of a compiled module is then a function of that
program: called from a frame of the program's Lin code, it answers with the outcome and the clock
of that function's Lin call. `Part.exp_linAnswers` proves this for one export and one entry, from
two facts about the program: it holds the module's view with its functions renumbered (`Glued`),
and every call of an import that the export's open call makes is itself answered by a Lin call of
the program. The answer also needs the open call to leave every byte outside the data region as it
was, which `Part.exportKeeps` proves.

The export's meaning is the outcome of its open call in the module's view, from a frame with the
argument words in their pinned locations. The caller's frame agrees with that frame on every
location live at the entry, so the open call returns alike from it. Renumbered, it is an open call
of the program, and once its imports are answered by Lin calls, it is the program's Lin call.
-/

namespace Millipede.Comp.X64

open Millipede.Mod
open Flat (Frame Heap)

/-- An extern call of one of the shapes that x64's selector accepts, with its buffers in the data
region, leaves every byte outside the region as it was. Only `read` into memory writes, and it
writes at most the buffer's capacity, from the buffer's address. -/
theorem extRun_keep {sym : String} {nr : Bool} {args : List Flat.ExtArg}
    (hs : Sel.ExtShape sym nr args) (D : UInt64) (M : Nat) (oracle : Oracle) (f : Frame) (h : Heap)
    (w : World) (hm : Lin.extMemOk D M f args = true) :
    HKeep D M h (Flat.extRun oracle sym nr args f h w).2.1 := by
  have hnone : Flat.extOutArg args = none → Flat.extHiArg args = none →
      HKeep D M h (Flat.extRun oracle sym nr args f h w).2.1 :=
    fun hn hh _ _ => by rw [Flat.extRun_none hn hh]
  rcases hs with ⟨o, -, -, rfl⟩ | ⟨o, bs, -, -, rfl⟩ | ⟨o, p, l, -, -, rfl⟩ | ⟨o, -, -, rfl⟩ |
    ⟨o, p, l, -, -, rfl⟩
  any_goals exact hnone rfl rfl
  simp only [Lin.extMemOk, Bool.and_true] at hm
  intro y hy
  simp only [Flat.extRun, Flat.extOutArg, Flat.extCaps]
  refine writeBytes_keep _ _ fun i hi heq => hy (heq ▸ inRange_of_inDataN hm ?_)
  exact Nat.lt_of_lt_of_le hi (fitOut_one_le _ _)

/-- Every extern call in the code of a compiled module's own function has one of the shapes
that x64's selector accepts, because the module's selection succeeded. -/
theorem Part.extShape {P : Part} (hs : P.Selected) {j : Nat} {fn : Lin.Fn}
    (hj : P.passes.p[j]? = some fn) {sym : String} {nr : Bool} {x : Nat} {args : List Flat.ExtArg}
    {cs : Option Nat} (hin : Lin.Instr.ext sym nr x args cs ∈ fn.code) : Sel.ExtShape sym nr args := by
  have hl : P.sel.length = P.passes.p.length := (length_mapM_ok hs).trans List.length_zipIdx
  obtain ⟨r, hr⟩ : ∃ r, P.sel[j]? = some r := ⟨_, List.getElem?_eq_getElem (by
    have := (List.getElem?_eq_some_iff.1 hj).1; omega)⟩
  obtain ⟨y, hy, hf⟩ := mapM_ok_get hs j r hr
  simp only [List.getElem?_zipIdx, hj, Option.map_some, Option.some.injEq] at hy
  subst hy
  rw [← Part.selFn_own P 0 hj] at hf
  unfold Sel.selFn at hf
  split at hf
  · obtain ⟨⟨bs, ds⟩, hc, -⟩ := Link.bind_ok hf
    obtain ⟨pc, hpc⟩ := List.mem_iff_getElem?.1 hin
    obtain ⟨_, _, _, hi, _⟩ := (Sel.selCode_spec fn.code 0 _ _ hc).2 pc _ hpc
    exact (Millipede.X64.selInstr_ext (pl := {}) rfl hi).2
  · cases hf

/-- The extern calls of a compiled module's view leave every byte outside the data region as it
was: an import's stub has no code, and each own function's extern calls have shapes that x64's
selector accepts. -/
theorem Part.extKeeps {P : Part} (hs : P.Selected) (D : UInt64) (m : Nat) :
    ExtKeeps D m (P.viewM m) := by
  intro i fn hf sym nr x args c hin oracle f h w hm
  rcases Nat.lt_or_ge i P.base with hi | hi
  · have : fn.code = [] := by
      simp only [viewP, view] at hf
      rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.some.injEq] at hf
      rw [← hf]
      unfold stubAt; split <;> rfl
    rw [this] at hin; cases hin
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    have hj : P.passes.p[j]? = some fn := by rw [← viewP_own]; exact hf
    exact extRun_keep (P.extShape hs hj hin) D m oracle f h w hm

/-- Each open call of an exported function of a compiled module leaves every byte outside the
program's data region as it was, when its imports can stand for its signatures. The function's own
loads and stores lie in the data region; an extern call writes at most its output buffer's capacity
into a buffer that lies in the region; and each import writes only the bytes it owns, which lie in
the region. -/
theorem Part.exportKeeps {P : Part} (C : P.Compiled) {D : UInt64} {M : Nat} {imps : List Export}
    (hshape : ∀ g e, imps[g]? = some e → ImpShape D M P.k (Compile.x64C P.o) P.out g e)
    {j : Nat} {oracle : Oracle} {f : Frame} {h : Heap} {w : World} {o : Outcome} {clk : Nat}
    (hR : OReturns Millipede.X64.costModel D (P.viewM M) (imps.map (Export.imp P.k)) oracle (P.base + j) f h w
      o clk) :
    HKeep D M h o.bytes := by
  refine oreturns_keep (P.extKeeps C.sel D M) (fun k x hx im args d hi => ?_) hR
  obtain ⟨fn', g', hf, hc, hI'⟩ := impAt_eq_some.1 hi
  obtain ⟨e, he, rfl⟩ : ∃ e, imps[g']? = some e ∧ e.imp P.k = im := by
    simpa [List.getElem?_map] using hI'
  have hsh := hshape g' e he
  intro y hy
  refine hsh.keeps _ _ _ _ _ y fun ho => hy ?_
  simpa using inRange_of_inDataN (i := 0) ((hsh.region _).1 _ y ho) (by omega)

/-- An export of a compiled module is a function of a program `Q` that holds the module's
functions and whose data region is the export's. Called from a frame of `Q`'s Lin code with words
`vs`, memory `h` and world `w`, the export's import has the outcome and the cost of the Lin call of
the export's function at its number `renumbering (base + j)` in `Q`.

The hypotheses beyond the module's compile hold for an entry of the linked program as follows.
- `hd`: the entry lies in the export's domain, so its open call returns and its calls of imports
  meet their preconditions.
- `G`: the program holds the module's view renumbered, with each import of the view at the number
  of the exporter's function, which is how the modules' functions are put together.
- `HV`: every call of an import in the view's open run that meets the import's precondition is
  answered by a Lin call of the program, which holds by induction over the modules in link order,
  the exporters coming first. -/
theorem Part.exp_linAnswers {P : Part} (C : P.Compiled) {D : UInt64} {M : Nat} {imps : List Export}
    (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape D M P.k (Compile.x64C P.o) P.out g e)
    {j : Nat} {fn : Lin.Fn} (hj : P.passes.p[j]? = some fn)
    {Q : Lin.Prog} {J : ImpMap} {renumbering : Nat → Nat} {oracle : Oracle}
    {vs : List UInt64} {h : Heap} {w : World}
    (hd : ((P.exp D M imps j fn).imp P.k).pre oracle D vs h w)
    (G : Glued (P.viewM M) Q (imps.map (Export.imp P.k)) J renumbering)
    (HV : ∀ k y fn' g' args d im,
      (osem Millipede.X64.costModel D (P.viewM M) (imps.map (Export.imp P.k))).run oracle
        (linEntry (P.base + j) (Frame.ofList vs) h w) k = some y →
      y.world.halted = false → (P.viewM M).funs[y.fn]? = some fn' →
      fn'.code[y.pc]? = some (.call g' args d) → J (renumbering g') = some im →
      im.pre oracle D (args.map (Flat.Operand.eval y.frame)) y.mem y.world →
      im.Answers Millipede.X64.costModel D Q oracle (renumbering g') (args.map (Flat.Operand.eval y.frame)) y.mem y.world) :
    ((P.exp D M imps j fn).imp P.k).Answers Millipede.X64.costModel D Q oracle (renumbering (P.base + j)) vs h w := by
  obtain ⟨f, o', hArgs, hR, hC, -, ho⟩ := P.exp_imp_answers D M imps j fn P.k oracle vs h w hd
  have hne : P.passes.p ≠ [] := by rintro hp; simp [hp] at hj
  obtain ⟨hlv, hIF⟩ := P.viewFlex C hne hI hshape
  have hag : ∀ x ∈ RegAlloc.liveAt P.passes.lv (P.base + j) 0, f x = Frame.ofList vs x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := C.live j x hx
    rw [hArgs i (by rw [argWords_length]; exact hi), argWords_getElem]
    have hr : (P.exp D M imps j fn).sig.reads i = true := by
      simpa [Part.exp, Part.sig, List.getD_eq_getElem?_getD] using hx
    simp [hr, Frame.ofList]
  obtain ⟨hR', hC'⟩ := oreturns_move hlv hIF hag hR hC
  -- each call of an import in the moved run meets its precondition, so `HV` answers it
  have HV' : ∀ k y fn' g' args d im,
      (osem Millipede.X64.costModel D (P.viewM M) (imps.map (Export.imp P.k))).run oracle
        (linEntry (P.base + j) (Frame.ofList vs) h w) k = some y →
      y.world.halted = false → (P.viewM M).funs[y.fn]? = some fn' →
      fn'.code[y.pc]? = some (.call g' args d) → J (renumbering g') = some im →
      im.Answers Millipede.X64.costModel D Q oracle (renumbering g') (args.map (Flat.Operand.eval y.frame)) y.mem y.world := by
    intro k y fn' g' args d im hy hyw hf hc hJ
    have hown := (G.orun k ⟨by simp [hI, linEntry], by simp [linEntry]⟩ hy).1.1
    have hJI : J (renumbering g') = Imp.ofList (imps.map (Export.imp P.k)) g' :=
      G.calls y.fn fn' hown hf g' args d (List.mem_of_getElem? hc)
    exact HV k y fn' g' args d im hy hyw hf hc hJ
      (hC' k y im args d hy hyw (impAt_eq_some.2 ⟨fn', g', hf, hc, hJI ▸ hJ⟩))
  have hQ := G.oreturns (by simp [hI]) hR'
  have hL := oreturns_closed (G.answered (by simp [hI]) hR' HV') hQ
  have hk := Part.exportKeeps C hshape hR
  have hko : o'.keep D M h = o' := by
    obtain ⟨r, b, wo⟩ := o'
    simp only [Outcome.keep, Outcome.mk.injEq, true_and, and_true]
    funext y
    split
    · rfl
    · exact (hk y ‹_›).symm
  unfold Imp.Answers
  show LinReturns _ _ _ _ _ _ _ _ (((P.exp D M imps j fn).imp P.k).mean oracle D vs h w)
    (((P.exp D M imps j fn).imp P.k).cost oracle D vs h w)
  rw [ho, hko]
  exact hL

end Millipede.Comp.X64
