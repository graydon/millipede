module

public import Millipede.Link.BuildISim.MemberRun
public import Millipede.Link.BuildISim.Iface
public import Millipede.Link.BuildISim.MemberRunImps

@[expose] public section

/-!
# The entry frame of a member's function

A member's compiled function starts from the frame `memberArgFrame`, which holds the call's C
argument words from slot `FR` on and zero elsewhere. The build checked that the function's entry
map lies in the x64 entry map of its type (`fitsSig`), which moves argument word `i` from C's
argument register `i` to slot `FR + i`, so that map relates the frame to every frame holding the
words in their registers. The slots the function zeroes at its entry are fixed slots or lie past
its argument words, where the frame is zero too.

## Theorem map

- `memberFrame_holds`: `MemberFrame.Statement`, from `fitsSig` (`ModRun.fits`), the type-derived
  signature (`expsOf_get`), `x64Entry_mem`, `PartBuilt.exportArity` with `IfaceEntry.cArgs_length`
  for the number of words, and `Part.zerosAt_outside` for the zeroed slots.
-/

namespace Millipede.Comp.X64

open Millipede.Mod

variable (o : Compile.Options) in
/-- Piece P2c-run-frame, `MemberFrame.Statement`, holds: the entry map of a member's function
relates `memberArgFrame` of the C argument words to every frame with those words in their
registers, and the frame is zero at every slot the function zeroes at its entry.

The entry map lies in the type's x64 entry map, whose pair for word `i` reads C's register `i`
into slot `FR + i` for `i` below the signature's argument words, which number the C words. -/
theorem memberFrame_holds : MemberFrame.Statement o := by
  intro m out P _ _ hroot B e he j fn hj hn ws rp h vs env E f hf
  have C := B.compiled
  have ht : P.s.top = none := by simpa [hroot] using B.top
  have L := (PassFacts.of C.run.passes).lengths
  -- the number of C words is the function's arity, its argument words past the fixed slots
  have hcl : (e.conv.cArgs ws rp).length = min 6 (P.s.words.getD j 0 - Flat.FR) := by
    rw [E.cArgs_length, ← B.exportArity hroot he hj hn, C.arity]
  -- the function's recorded signature is the type's, which the function fits
  have hlin : P.s.lin = P.s.fns.map Lin.linFn := by simp [Src.lin, ht]
  have hjl : j < P.out.exports.length := by
    have h1 := (List.getElem?_eq_some_iff.1 hj).1
    have h2 := congrArg List.length (Part.outs_names C)
    simp only [L.2.2.1, hlin, List.length_map] at h1 h2; omega
  obtain ⟨sg, hsg⟩ : ∃ sg, P.out.exports[j]? = some sg := ⟨_, List.getElem?_eq_getElem hjl⟩
  have hsg' := hsg
  rw [C.run.exports.choose_spec] at hsg'
  obtain ⟨fo, -, hsgd⟩ := expsOf_get hsg'
  have hent : sg.entry = x64Entry P.k sg.conv.argWords := by rw [hsgd]; rfl
  have hfit := C.run.fits j sg fn hsg hj
  have htop0 : P.s.top.isSome = false := by rw [ht]; rfl
  simp only [htop0, Bool.false_and, fitsSig, Bool.false_eq_true, ite_false, Bool.and_eq_true,
    beq_iff_eq, List.all_eq_true, List.contains_iff_mem] at hfit
  have hws : P.s.words.getD j 0 = Flat.FR + sg.conv.argWords := hfit.1.1.1.1
  refine ⟨fun p hp => ?_, fun y hy => ?_⟩
  · -- each pair reads argument register `i` into slot `FR + i`, for a word `i` the call passes
    obtain ⟨h1, hq, h2⟩ := x64Entry_mem (hent ▸ hfit.1.1.2 p hp)
    have h6 := (x64Entry_arg (hent ▸ hfit.1.1.2 p hp)).2.1
    have hi : p.1 - Flat.FR < (e.conv.cArgs ws rp).length := by rw [hcl, hws]; omega
    rw [h2, hf _ hi]
    simp [memberArgFrame, h1, List.getElem?_eq_getElem hi]
  · -- a zeroed slot is a fixed slot or lies past the argument words
    rcases Part.zerosAt_outside C.run hy with hy | hy
    · simp [memberArgFrame, Nat.not_le.2 hy]
    · simp only [argWordsAt, Nat.not_lt.2 (Nat.le_add_right _ _), ite_false, Nat.add_sub_cancel_left] at hy
      have : (e.conv.cArgs ws rp).length ≤ y - Flat.FR := by
        rw [hcl]; omega
      simp [memberArgFrame, List.getElem?_eq_none this]

end Millipede.Comp.X64
