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
the program. The answer also needs the open call to leave every byte outside the export's memory
need as it was, which `Part.exportKeeps` proves.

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
    (hs : Sel.ExtShape sym nr args) (D : UInt64) (M : Nat) (ω : Oracle) (f : Frame) (h : Heap)
    (w : World) (hm : Lin.extMemOk D M f args = true) :
    HKeep D M h (Flat.extRun ω sym nr args f h w).2.1 := by
  have hnone : Flat.extOutArg args = none → HKeep D M h (Flat.extRun ω sym nr args f h w).2.1 :=
    fun hn _ _ => by rw [Flat.extRun_none hn]
  rcases hs with ⟨o, -, -, rfl⟩ | ⟨o, bs, -, -, rfl⟩ | ⟨o, p, l, -, -, rfl⟩ | ⟨o, -, -, rfl⟩ |
    ⟨o, p, l, -, -, rfl⟩
  any_goals exact hnone rfl
  simp only [Lin.extMemOk, Bool.and_true] at hm
  intro y hy
  simp only [Flat.extRun, Flat.extOutArg, Flat.extCaps]
  refine writeBytes_keep _ _ fun i hi heq => hy (heq ▸ inRange_of_inDataN hm ?_)
  exact Nat.lt_of_lt_of_le hi (fitOut_one_le _ _)

/-- Every extern call in the code of a compiled module's own function has one of the shapes
that x64's selector accepts, because the module's selection succeeded. -/
theorem Part.extShape {P : Part} (hs : P.Selected) {j : Nat} {fn : Lin.Fn}
    (hj : P.ps.p[j]? = some fn) {sym : String} {nr : Bool} {x : Nat} {args : List Flat.ExtArg}
    {cs : Option Nat} (hin : Lin.Instr.ext sym nr x args cs ∈ fn.code) : Sel.ExtShape sym nr args := by
  have hl : P.sel.length = P.ps.p.length := (length_mapM_ok hs).trans List.length_zipIdx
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
  intro i fn hf sym nr x args c hin ω f h w hm
  rcases Nat.lt_or_ge i P.base with hi | hi
  · have : fn.code = [] := by
      simp only [viewP, view] at hf
      rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map,
        List.getElem?_range hi, Option.map_some, Option.some.injEq] at hf
      rw [← hf]
      unfold stubAt; split <;> rfl
    rw [this] at hin; cases hin
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    have hj : P.ps.p[j]? = some fn := by rw [← viewP_own]; exact hf
    exact extRun_keep (P.extShape hs hj hin) D m ω f h w hm

/-- Each open call of an exported function of a compiled module that holds no entry leaves every
byte outside its memory need from its region base as it was, when it is entered as callers enter
it and its imports can stand for its signatures. The function's own loads and stores lie in its
data region, which is its memory need; an extern call writes at most its output buffer's capacity
into a buffer that lies in the region; and each import writes only the bytes it owns, which the
module's base check places inside the export's memory need. -/
theorem Part.exportKeeps {P : Part} (C : P.Compiled) (ht : P.s.top = none) {imps : List Export}
    (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e)
    {j : Nat} {fn : Lin.Fn} (hj : P.ps.p[j]? = some fn) (hex : P.exported j fn = true)
    {ω : Oracle} {B : UInt64} {aw : List UInt64} {f : Frame} {h : Heap} {w : World} {o : Outcome}
    {clk : Nat} (hlen : aw.length = P.ar j) (hfit : P.Fits j B aw) (hargs : ArgsAt P.k aw f)
    (hR : OReturns Millipede.X64.κ B (P.viewAt j) (imps.map (Export.imp P.k)) ω (P.base + j) f h w
      o clk) :
    HKeep B (P.memAt j) h o.bytes := by
  have G := Part.passesBase_of (Part.passesBaseM C.run ht C.baseAt) hI hshape
  obtain ⟨h0, -⟩ := C.ar j fn hj hex
  have hfb : f (P.k + Compile.x64Args.getD (P.ar j - 1) 0) = B := by
    rw [hargs (P.ar j - 1) (by omega), hfit.1, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]
  refine oreturns_keep (P.extKeeps C.sel B (P.memAt j)) (fun k x hx im args d hi => ?_) hR
  obtain ⟨fn', g', hf, hc, hI'⟩ := impAt_eq_some.1 hi
  obtain ⟨e, he, rfl⟩ : ∃ e, imps[g']? = some e ∧ e.imp P.k = im := by
    simpa [List.getElem?_map] using hI'
  have hsh := hshape g' e he
  have hreg := G j fn hj ω B f h w k x (fun _ => hfb) hfit.2 hx fn' g' args d e hf hc he
  intro y hy
  refine hsh.keeps _ _ _ _ _ y fun ho => hy ?_
  rcases ho with ho | ⟨r, hr, -⟩
  · exact inRange_mono hreg.1 hreg.2 ho
  · rw [hsh.noData] at hr; cases hr

/-- An export of a compiled module is a function of a program that holds the module's functions.
Called from a frame of that program's Lin code with words `vs`, memory `h` and world `w`, the
export's import in an open semantics with region base `C` has the outcome and the cost of the Lin
call of the export's function at its number `π (base + j)` in program `Q`, whose data region is
at `D`. The caller's base `C` is the base of the module whose view makes the call, which the export
takes as its own region base when it does not read its base word.

The hypotheses beyond the module's compile hold for an entry of the linked program as follows.
- `hfit`: the region base is the last argument word and the memory need from it does not wrap;
  callers make only such entries, which the caller's base check establishes.
- `hret`: the open call returns, which `Part.Returns` states for every entry.
- `G`: the program holds the module's view renumbered, with each import of the view at the number
  of the exporter's function, which is how the modules' functions are put together.
- `HV`: every call of an import in the view's open run is answered by a Lin call of the program,
  which holds by induction over the modules in link order, the exporters coming first. -/
theorem Part.exp_linAnswers {P : Part} (C : P.Compiled) (ht : P.s.top = none) {imps : List Export}
    (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e)
    {j : Nat} {fn : Lin.Fn} (hj : P.ps.p[j]? = some fn) (hex : P.exported j fn = true)
    {Q : Lin.Prog} {J : ImpMap} {π : Nat → Nat} {Cb D B : UInt64} {ω : Oracle}
    {vs aw : List UInt64} {h : Heap} {w : World}
    (haw : aw = argWords P.k (P.exp imps j fn).sig Cb vs)
    (hB : B = (P.exp imps j fn).sig.baseOfArgs Cb aw)
    (hfit : P.Fits j B aw)
    (hret : ∃ o clk, P.answers (imps.map (Export.imp P.k)) j ω B aw h w o clk)
    (G : Glued (P.viewAt j) Q (imps.map (Export.imp P.k)) J π B D)
    (HV : ∀ k y fn' g' args d im,
      (osem Millipede.X64.κ B (P.viewAt j) (imps.map (Export.imp P.k))).run ω
        (linEntry (P.base + j) (Frame.ofList vs) h w) k = some y →
      y.world.halted = false → (P.viewAt j).funs[y.fn]? = some fn' →
      fn'.code[y.pc]? = some (.call g' args d) → J (π g') = some im →
      im.Answers Millipede.X64.κ D Q ω (π g') (args.map (Flat.Operand.eval y.frame)) y.mem y.world) :
    (((P.exp imps j fn).imp P.k).at Cb).Answers Millipede.X64.κ D Q ω (π (P.base + j)) vs h w := by
  subst haw hB
  have hA := P.exp_imp_answers imps j fn P.k ω Cb vs h w hret
  rcases hA with ⟨-, f, o', hArgs, hR, -, ho⟩ | ⟨hnf, -, -⟩
  rotate_left
  · exact absurd hfit hnf
  have hne : P.ps.p ≠ [] := by rintro hp; simp [hp] at hj
  obtain ⟨hlv, hIF⟩ := P.viewFlex C hne hI hshape j
  have hlen : (argWords P.k (P.exp imps j fn).sig Cb vs).length = P.ar j := by
    rw [argWords_length]; rfl
  have hag : ∀ x ∈ RegAlloc.liveAt P.ps.lv (P.base + j) 0, f x = Frame.ofList vs x := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := C.live j x hx
    rw [hArgs i (by omega), argWords_getElem]
    have hr : (P.exp imps j fn).sig.reads i = true := by
      simpa [Part.exp, Part.sig, List.getD_eq_getElem?_getD] using hx
    simp [hr, Frame.ofList]
  have hR' := oreturns_move hlv hIF hag hR
  have hQ := G.oreturns (by simp [hI]) hR'
  have hL := oreturns_closed (G.answered (by simp [hI]) hR' HV) hQ
  have hk := Part.exportKeeps C ht hI hshape hj hex hlen hfit hArgs hR
  have hko : o'.keep ((P.exp imps j fn).sig.baseOfArgs Cb (argWords P.k (P.exp imps j fn).sig Cb vs))
      (P.memAt j) h = o' := by
    obtain ⟨r, b, wo⟩ := o'
    simp only [Outcome.keep, Outcome.mk.injEq, true_and, and_true]
    funext y
    split
    · rfl
    · exact (hk y ‹_›).symm
  unfold Imp.Answers
  show LinReturns _ _ _ _ _ _ _ _ (((P.exp imps j fn).imp P.k).mean ω Cb vs h w)
    (((P.exp imps j fn).imp P.k).cost ω Cb vs h w)
  rw [ho, hko]
  exact hL

end Millipede.Comp.X64
