module

public import Millipede.Object.Module

@[expose] public section

/-!
# The allocator's view of an import from the calling convention

A module's register allocation treats a call of an import as a function without code, whose
entry map, live set and clobbered locations it reads. `stubAtAbi` gives that view from the import's
calling convention and the System V argument registers alone, so the view does not depend on how
the exporting module allocated the import's body. The import reads its argument words in the C
argument registers, in order, and may clobber every caller-saved location.

`Mod.Sig.withinAbi` tests that a signature recorded by an exporter enters and reads no location
outside the ABI view of its convention.

## Theorem map

`stubAtAbi_entryPins` says that the view's entry map pins each argument word to its C argument
register, which is what the compile's `Mod.entryPins` asks of an export. `stubAtAbi_live` says that
each location live at the view's entry is the register of exactly one argument word.
-/

namespace Millipede

/-- The number of argument words of a call under convention `conv`: the result pointer when the
result comes back through memory, and one word for each parameter. -/
def SigConv.argWords (conv : SigConv) : Nat :=
  (if conv.ret = .ptr then 1 else 0) + (conv.kinds.map ParamKind.words).sum

namespace Mod

/-- The allocator's view of a function without code: the pairs of its entry map, each a slot of
its frame and the location the slot's word arrives in, the locations live at its entry, and the
locations a call of it may change. This is data. -/
structure ImpView where
  /-- the entry map, each pair a frame slot and the location of the argument word it receives -/
  entry : List (Nat × Nat)
  /-- the locations live at the entry -/
  live : List Nat
  /-- the locations a call may change -/
  clobbers : List Nat
deriving Repr, DecidableEq

/-- The view of an import with convention `conv`, at `k` preserved and `c` caller-saved register
locations, from the x64 System V convention alone. Argument word `i`, for `i` below the six C
argument registers, arrives in frame slot `FR + i` from the location of the `i`-th C argument
register, those locations are live at the entry, and the call clobbers the `c` caller-saved
locations. -/
def stubAtAbi (k c : Nat) (conv : SigConv) : ImpView :=
  let q := min conv.argWords Compile.x64Args.length
  { entry := (List.range q).map fun i => (Flat.FR + i, k + Compile.x64Args.getD i 0)
    live := (List.range q).map fun i => k + Compile.x64Args.getD i 0
    clobbers := (List.range c).map (k + ·) }

/-- The signature `sg` enters through and reads at its entry only locations of the ABI view of its
own convention. -/
def Sig.withinAbi (k c : Nat) (sg : Sig) : Bool :=
  let v := stubAtAbi k c sg.conv
  sg.entry.all (v.entry.contains ·) && sg.live.all (v.live.contains ·)

/-- The entry map of the ABI view pins each argument word to its C argument register, so a
signature with that entry map passes `entryPins` for any count of argument words at least the
view's. -/
theorem stubAtAbi_entryPins (k c : Nat) (conv : SigConv) (sg : Sig) :
    entryPins k (min conv.argWords Compile.x64Args.length) { sg with entry := (stubAtAbi k c conv).entry } = true := by
  simp only [entryPins, stubAtAbi, List.all_map, List.all_eq_true, List.mem_range, Function.comp_apply,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact Or.inr fun i hi => ⟨⟨Nat.le_add_right _ _, by omega⟩, by rw [Nat.add_sub_cancel_left]⟩

/-- Each location live at the entry of the ABI view is the C argument register of exactly one
argument word, since the six argument registers are distinct. -/
theorem stubAtAbi_live (k c : Nat) (conv : SigConv) {x : Nat} (hx : x ∈ (stubAtAbi k c conv).live) :
    ∃ i, i < min conv.argWords Compile.x64Args.length ∧ x = k + Compile.x64Args.getD i 0 ∧
      ∀ j, j < min conv.argWords Compile.x64Args.length → x = k + Compile.x64Args.getD j 0 → j = i := by
  simp only [stubAtAbi, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  refine ⟨i, hi, rfl, fun j hj hji => ?_⟩
  have hi6 : i < 6 := by simp [Compile.x64Args] at hi; omega
  have hj6 : j < 6 := by simp [Compile.x64Args] at hj; omega
  have hd : ∀ a < 6, ∀ b < 6, Compile.x64Args.getD a 0 = Compile.x64Args.getD b 0 → b = a := by decide
  exact hd i hi6 j hj6 (Nat.add_left_cancel hji)

end Mod

end Millipede
