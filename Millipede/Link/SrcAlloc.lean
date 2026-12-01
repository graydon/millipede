module

public import Millipede.Link.PassOpen
public import Millipede.Link.SrcStub

@[expose] public section

/-!
# The allocated entry of an export

C calls an export with its word parameters and then the region base in the argument registers, and
the allocated function starts in a frame that holds these words in their pinned locations
(`ArgsAt`). Before allocation the function starts in the frame `abiFrame` of the same words. The
allocation's open refinement relates the two entries when the allocated frame holds each slot of
the function's entry map at its location, which `agree_abiFrame` proves for an entry map whose every
pair is a pin: the region base in slot `0` at the location of the argument register after the
parameters, or parameter `i` in slot `FR + i` at the location of argument register `i`. The module
check that gives an export a C entry stub asks that every pair of its entry map is such a pin
(`Part.allocEntry`, SrcDom.lean).
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The pair `p` of an entry map pins one of `q` word parameters or the region base after them, with
`k` preserved register locations: the base in slot `0` at the location of argument register `q`, or
parameter `i` in slot `FR + i` at the location of argument register `i`. -/
def EntryPin (k q : Nat) (p : Nat × Nat) : Prop :=
  (p.1 = 0 ∧ p.2 = k + Compile.x64Args.getD q 0) ∨
    (FR ≤ p.1 ∧ p.1 - FR < q ∧ p.2 = k + Compile.x64Args.getD (p.1 - FR) 0)

/-- A frame that holds the C words `vs` in their pinned locations agrees with the frame `abiFrame vs`
under every entry map whose pairs are pins of `vs`'s parameters and base. -/
theorem agree_abiFrame {k q : Nat} {E : RegAlloc.LocMap} {vs : List UInt64} {f : Frame}
    (hq : vs.length = q + 1) (hE : ∀ p ∈ E, EntryPin k q p) (hA : ArgsAt k vs f) :
    RegAlloc.Agree E (abiFrame vs) f := by
  intro p hp
  rcases hE p hp with ⟨h0, h2⟩ | ⟨h1, h3, h2⟩
  · -- the region base, the last word
    rw [h2, hA q (by omega), h0]
    simp [abiFrame, Frame.ofList, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hq]
  · -- parameter `p.1 - FR`
    obtain ⟨py, px⟩ := p
    simp only at h1 h3 h2 ⊢
    obtain ⟨y, rfl⟩ : ∃ y, py = FR + y := ⟨py - FR, by omega⟩
    simp only [Nat.add_sub_cancel_left] at h3 h2
    rw [h2, hA y (by omega)]
    have hFR : FR = (FR - 1) + 1 := by decide
    simp only [abiFrame, Frame.ofList]
    rw [hFR, Nat.add_assoc, Nat.add_comm 1 y, ← Nat.add_assoc, List.getD_cons_succ,
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp)]
    simp [show y < vs.length - 1 by omega]

end Millipede.Comp.X64
