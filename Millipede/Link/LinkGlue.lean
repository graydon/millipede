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
three facts about the program. The program holds the module's view with its functions renumbered
(`Glued`), every call of an import that the call makes is itself answered by a Lin call of the
program, and the open call leaves every byte outside the export's memory need as it was.

The export's meaning is the outcome of its open call in the module's view, from a frame with the
argument words in their pinned locations. The caller's frame agrees with that frame on every
location live at the entry, so the open call returns alike from it. Renumbered, it is an open call
of the program, and once its imports are answered by Lin calls, it is the program's Lin call.
-/

namespace Millipede.Comp.X64

open Millipede.Mod
open Flat (Frame Heap)

/-- Each open call of an exported function of a compiled module that holds no entry leaves every
byte outside its memory need from its region base as it was, when it is entered as callers enter
it and its imports can stand for its signatures. The function's own loads and stores lie in its
data region, which is its memory need; an extern call writes at most its output buffer's capacity
into a buffer that lies in the region; and each import writes only the bytes it owns, which the
module's base check places inside the caller's memory need. Not proved: the last step needs the
base check's invariant (`BaseView.Inv`) along the run and a lemma bounding an extern call's write
by its capacity. -/
def ExportKeeps.Statement : Prop :=
  ∀ (P : Part) (imps : List Export), P.Compiled → P.s.top = none → imps.length = P.base →
    (∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e) →
    ∀ j ω (B : UInt64) (aw : List UInt64) (f : Frame) (h : Heap) w o clk,
      aw.length = P.ar j → P.Fits j B aw → ArgsAt P.k aw f →
      OReturns Millipede.X64.κ B (P.viewAt j) (imps.map (Export.imp P.k)) ω (P.base + j) f h w o clk →
      ∀ y, ¬ Memory.InRange B (P.memAt j) y → o.bytes y = h y

/-- An export of a compiled module is a function of a program that holds the module's functions.
Called from a frame of that program's Lin code with words `vs`, memory `h` and world `w`, the
export's import in the caller's open semantics has the outcome and the cost of the Lin call of the
export's function at its number `π (base + j)` in program `Q`.

The hypotheses beyond the module's compile hold for an entry of the linked program as follows.
- `hfit`: the region base is the last argument word and the memory need from it does not wrap;
  callers make only such entries, which the caller's base check establishes.
- `hret`: the open call returns, which `Part.Returns` states for every entry.
- `G`: the program holds the module's view renumbered, with each import of the view at the number
  of the exporter's function, which is how the modules' functions are put together.
- `H`: every call of an import in the program's open run is answered by a Lin call, which holds by
  induction over the modules in link order, the exporters coming first.
- `hkeep`: `ExportKeeps.Statement`. -/
theorem Part.exp_linAnswers {P : Part} (C : P.Compiled) (ht : P.s.top = none) {imps : List Export}
    (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e)
    {j : Nat} {fn : Lin.Fn} (hj : P.ps.p[j]? = some fn)
    {Q : Lin.Prog} {J : ImpMap} {π : Nat → Nat} {D B : UInt64} {ω : Oracle} {vs aw : List UInt64}
    {h : Heap} {w : World}
    (haw : aw = argWords P.k (P.exp imps j fn).sig D vs)
    (hB : B = (P.exp imps j fn).sig.baseOfArgs D aw)
    (hfit : P.Fits j B aw)
    (hret : ∃ o clk, P.answers (imps.map (Export.imp P.k)) j ω B aw h w o clk)
    (G : Glued (P.viewAt j) Q (imps.map (Export.imp P.k)) J π B D)
    (H : AnsweredFrom Millipede.X64.κ D Q J ω (linEntry (π (P.base + j)) (Frame.ofList vs) h w))
    (hkeep : ExportKeeps.Statement) :
    ((P.exp imps j fn).imp P.k).Answers Millipede.X64.κ D Q ω (π (P.base + j)) vs h w := by
  subst haw hB
  have hA := P.exp_imp_answers imps j fn P.k ω D vs h w hret
  rcases hA with ⟨-, f, o', hArgs, hR, -, ho⟩ | ⟨hnf, -, -⟩
  rotate_left
  · exact absurd hfit hnf
  have hne : P.ps.p ≠ [] := by rintro hp; simp [hp] at hj
  obtain ⟨hlv, hIF⟩ := P.viewFlex C hne hI hshape j
  have hlen : (argWords P.k (P.exp imps j fn).sig D vs).length = P.ar j := by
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
  have hL := oreturns_closed H hQ
  have hk := hkeep P imps C ht hI hshape j ω _ _ f h w o' _ hlen hfit hArgs hR
  have hko : o'.keep ((P.exp imps j fn).sig.baseOfArgs D (argWords P.k (P.exp imps j fn).sig D vs))
      (P.memAt j) h = o' := by
    obtain ⟨r, b, wo⟩ := o'
    simp only [Outcome.keep, Outcome.mk.injEq, true_and, and_true]
    funext y
    split
    · rfl
    · exact (hk y ‹_›).symm
  unfold Imp.Answers
  rw [ho, hko]
  exact hL

end Millipede.Comp.X64
