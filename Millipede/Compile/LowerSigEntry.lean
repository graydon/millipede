module

public import Millipede.Compile.LowerSig
public import Millipede.Compile.LowerProof

@[expose] public section

/-!
# The entry of a function compiled by its convention

A function that the module compiles by its convention receives its parameters' words in the frame
slots from `FR`, the last parameter's word in `FR` and each earlier one in the next slot up. Its
entry code (`paramEntry`) moves each word to where the body keeps it. A word that the body keeps in
a slot, and the address of a parameter passed by address, move down to their slots, and a word that
the body addresses is stored at its offset in the function's own block. The code pays no tick,
since the call's tick pays for every parameter word.

`paramEntry_reaches` says what the entry code leaves. The slots below `FR` and above the arrived
words keep their values, every parameter kept in a slot holds there the word it arrived in
(`EntrySlots`), and the memory has each addressed word stored at its offset (`entryMem`). The
moves never overwrite a word that has not moved, because the last parameter moves first and each
parameter's slot lies at or below the slot its word arrived in (`slotsIn_paramLocsSig_le`).
-/

namespace Millipede.Flat

section
variable {run : RunSetting} {bl : Blocks}

/-- The memory after the entry code of the parameters `ps` from number `j` at offset `o`, from the
frame `F` in which the words arrived and the memory `h`: each word that the body addresses is
stored at the base `bp` plus its offset, the last parameter's first. -/
def entryMem (cw bw : Nat → Bool) (bp : UInt64) (F : Frame) : List Ty → Nat → Nat → Heap → Heap
  | [], _, _, h => h
  | t :: ts, o, j, h =>
    let h₁ := entryMem cw bw bp F ts (o + if cw j then t.size else 8) (j + 1) h
    if (cw j && !bw j) = true then h₁.store (scalarWidth t.size) (bp + UInt64.ofNat o) (F (FR + ts.length))
    else h₁

/-- After the entry code, every parameter of `ps` from number `j` at offset `o` that is kept in a
frame slot holds there, in the frame `F'`, the word it arrived in, in the frame `F`. -/
def EntrySlots (cw bw : Nat → Bool) (F F' : Frame) : List Ty → Nat → Nat → Prop
  | [], _, _ => True
  | t :: ts, o, j =>
    ((cw j && !bw j) = false →
      F' (FR + slotsIn (paramLocsSig cw bw ts (o + if cw j then t.size else 8) (j + 1))) =
        F (FR + ts.length)) ∧
    EntrySlots cw bw F F' ts (o + if cw j then t.size else 8) (j + 1)

/-- The parameters take at most one frame slot each. -/
theorem slotsIn_paramLocsSig_le (cw bw : Nat → Bool) : ∀ (ps : List Ty) (o j : Nat),
    slotsIn (paramLocsSig cw bw ps o j) ≤ ps.length
  | [], _, _ => Nat.le_refl _
  | t :: ts, o, j => by
    have := slotsIn_paramLocsSig_le cw bw ts (o + if cw j then t.size else 8) (j + 1)
    simp only [paramLocsSig, slotsIn, List.length_cons]
    cases hcw : cw j <;> cases hbw : bw j <;>
      simp only [hcw, Loc.nw, ite_true, Bool.false_eq_true, ite_false] at this ⊢ <;> omega

/-- The slots of the parameters lie below `FR + slotsIn`, so changing the frame from there up
keeps `EntrySlots`. -/
theorem EntrySlots.congr {cw bw : Nat → Bool} {F F' F'' : Frame} : ∀ {ps : List Ty} {o j : Nat},
    EntrySlots cw bw F F' ps o j →
    (∀ x, x < FR + slotsIn (paramLocsSig cw bw ps o j) → F'' x = F' x) → EntrySlots cw bw F F'' ps o j
  | [], _, _, _, _ => trivial
  | t :: ts, o, j, ⟨h1, h2⟩, hx => by
    simp only [paramLocsSig, slotsIn] at hx
    refine ⟨fun hc => ?_, EntrySlots.congr h2 fun x h => hx x ?_⟩
    · rw [hx _ ?_, h1 hc]
      cases hcw : cw j <;> cases hbw : bw j <;> simp_all [Loc.nw]
    · cases hcw : cw j <;> cases hbw : bw j <;>
        simp only [hcw, hbw, Loc.nw, ite_true, Bool.false_eq_true, ite_false] at hx h ⊢ <;> omega

/-- The entry code of the parameters `ps` from number `j` at offset `o` reaches a frame that keeps
the slots below `FR` and above the arrived words, holds each slot-kept parameter's word in its slot
(`EntrySlots`), and memory with each addressed word stored at its offset (`entryMem`). The words
of the parameters passed as words are one-word scalars, and the parameters' bytes from `o` lie in
reachable memory below `2^64`. -/
theorem paramEntry_reaches (cw bw : Nat → Bool) : ∀ (ps : List Ty) (o j : Nat) (F : Frame) (h : Heap),
    (∀ i, cw (j + i) = true → (ps.getD i .unit).wordTy = true) →
    bl.Covers ((F BP).toNat + o) ((F BP).toNat + o + ptrFrame cw ps j) →
    (F BP).toNat + o + ptrFrame cw ps j < 2 ^ 64 →
    ∃ F', Reaches run bl (paramEntry cw bw ps o j) F h F' (entryMem cw bw (F BP) F ps o j h) ∧
      (∀ x, (x < FR ∨ FR + ps.length ≤ x) → F' x = F x) ∧ EntrySlots cw bw F F' ps o j
  | [], _, _, F, h, _, _, _ => ⟨F, (Runs.skip F h).run, fun _ _ => rfl, trivial⟩
  | t :: ts, o, j, F, h, hw, hL, hU => by
    simp only [ptrFrame] at hL hU
    have hle := slotsIn_paramLocsSig_le cw bw ts (o + if cw j then t.size else 8) (j + 1)
    -- the later parameters move first
    obtain ⟨F₁, hr, hout, hes⟩ := paramEntry_reaches cw bw ts (o + if cw j then t.size else 8) (j + 1)
      F h (fun i hi => by
        have := hw (i + 1) (by rw [show j + (i + 1) = j + 1 + i by omega]; exact hi)
        simpa using this)
      (hL.mono (by omega) (by omega)) (by omega)
    have hsrc : F₁ (FR + ts.length) = F (FR + ts.length) := hout _ (Or.inr (by omega))
    have hbp : F₁ BP = F BP := hout _ (Or.inl (by decide))
    simp only [paramEntry, entryMem]
    by_cases hc : (cw j && !bw j) = true
    · -- a word that the body addresses is stored at its offset
      have hcw : cw j = true := by simp only [Bool.and_eq_true] at hc; exact hc.1
      have hts := Ty.wordTy_size (by simpa using hw 0 (by simpa using hcw))
      simp only [hcw, ite_true] at hL hU
      simp only [hc, ite_true]
      have hst := (Runs.store (run := run) (bl := bl) (scalarWidth t.size) (.slot BP) (UInt64.ofNat o)
        (.slot (FR + ts.length)) F₁ (entryMem cw bw (F BP) F ts (o + if cw j then t.size else 8) (j + 1) h)
        (by
          rw [eval_slot, hbp, UInt64.toNat_add, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a := o) (by omega),
            Nat.mod_eq_of_lt (by omega)]
          exact hL.mono (Nat.le_refl _) (by rcases hts with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            simp only [h2, Width.bytes] <;> omega))).run
      rw [eval_slot, eval_slot, hbp, hsrc] at hst
      exact ⟨F₁, Reaches.seq hr hst, fun x hx => hout x (by simp only [List.length_cons] at hx; omega),
        ⟨(fun e => by rw [hc] at e; cases e), hes⟩⟩
    · simp only [Bool.not_eq_true] at hc; simp only [hc, Bool.false_eq_true, ite_false]
      by_cases hd : FR + slotsIn (paramLocsSig cw bw ts (o + if cw j then t.size else 8) (j + 1)) =
          FR + ts.length
      · -- the word is already in its slot
        rw [ite_eq_left_of_eq_true _ _ (eq_true hd)]
        exact ⟨F₁, Reaches.seq hr (Runs.skip _ _).run,
          fun x hx => hout x (by simp only [List.length_cons] at hx; omega), ⟨(fun _ => by rw [hd, hsrc]), hes⟩⟩
      · -- the word moves down to its slot, above the slots of the later parameters
        rw [ite_eq_right_of_eq_false _ _ (eq_false hd)]
        refine ⟨_, Reaches.seq hr (Reaches.mov _ _ _ _), fun x hx => ?_, ⟨fun _ => ?_, ?_⟩⟩
        · simp only [List.length_cons] at hx
          rw [Frame.set_ne _ _ (by omega)]; exact hout x (by omega)
        · rw [Frame.set_same, eval_slot, hsrc]
        · exact hes.congr fun x hx => Frame.set_ne _ _ (by omega)

end

end Millipede.Flat
