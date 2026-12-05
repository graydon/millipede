module

public import Millipede.Target.A64.SelB
public import Millipede.Target.SelExt
public import Millipede.Target.SelBr

@[expose] public section

/-!
# The frame convention of arm64 selection under the C convention

`A64.conv k c` is the shared frame convention `Sel.Conv` at the frames that `A64.selector` builds.
An activation of a function `fn` occupies `abiW k c fn` words from `sp` up, with the save words of
the preserved locations, the slots and the data block, and above them the frame record, whose
first word holds the caller's `x29` and whose second holds the return address. The caller's
activation starts two words later. `main` keeps its record too, so its activation is two words
longer than its frame and nothing lies above it.

The call laws of the shared selection proofs at this convention are open claims, stated here as
`Statement`s: `abiOps_laws` and `abiOps_ownLaws`. The operations', memory, branch and system-call
laws are proved in `SelBLaws`.

## Theorem map

The frame lemmas `frameless_frame`, `frameless_data`, `frameless_call` and `frameless_saves` feed
`abiW_cases`, `dataOff_data`, `abiW_slot` and `abiSaves_lt_dataOff`, which discharge the fields of
`conv`.
-/

namespace Millipede.A64

open Flat (Operand)

/-! ## Frames -/

/-- A frameless function's locations are all registers. -/
theorem frameless_frame {k c : Nat} {fn : Lin.Fn} (h : frameless k c fn = true) : fn.frame ≤ k + c := by
  simp only [frameless, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1

/-- A frameless function has no data. -/
theorem frameless_data {k c : Nat} {fn : Lin.Fn} (h : frameless k c fn = true) : fn.dataW = 0 := by
  simp only [frameless, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp [Lin.Fn.dataW, h.1.2]

/-- A function that makes a call is not frameless. -/
theorem frameless_call {k c : Nat} {fn : Lin.Fn} {g : Nat} {args : List Operand} {d : Nat}
    (h : Lin.Instr.call g args d ∈ fn.code) : frameless k c fn = false := by
  cases hf : frameless k c fn with
  | false => rfl
  | true =>
    simp only [frameless, Bool.and_eq_true, List.all_eq_true] at hf
    simpa using (hf.2 _ h).1

/-- A frameless function saves no preserved location. -/
theorem frameless_saves {k c : Nat} {fn : Lin.Fn} (h : frameless k c fn = true)
    (rl : Nat → Nat) (P : Lin.Prog) (x : Nat) : RegAlloc.Live.saves rl P k fn x = false := by
  simp only [frameless, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  simp only [RegAlloc.Live.saves, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.any_eq_false]
  by_cases hx : x < k
  · refine Or.inr fun ins hi => ?_
    obtain ⟨hc, hk⟩ := h.2 ins hi
    have := hk x (List.mem_range.2 hx)
    cases ins <;> simp_all [RegAlloc.Live.changes, RegAlloc.Live.defsBy, RegAlloc.Live.defs]
  · exact Or.inl hx

/-- A frame is empty for a frameless function, and otherwise holds the save words, slots and data
words, with at most one more word. -/
theorem abiW_cases (k c : Nat) (fn : Lin.Fn) :
    (abiW k c fn = 0 ∧ frameless k c fn = true) ∨
      (Sel.frameW k c fn.frame + fn.dataW ≤ abiW k c fn ∧
        abiW k c fn ≤ Sel.frameW k c fn.frame + fn.dataW + 1) := by
  unfold abiW; split
  · simp_all
  · exact Or.inr ⟨by omega, by omega⟩

/-- A frame is an even number of words, so `sp` stays a multiple of 16. -/
theorem abiW_even (k c : Nat) (fn : Lin.Fn) : abiW k c fn % 2 = 0 := by
  unfold abiW; split <;> omega

theorem abiW_le (k c : Nat) (fn : Lin.Fn) : abiW k c fn ≤ Sel.frameW k c fn.frame + fn.dataW + 1 := by
  rcases abiW_cases k c fn with h | h <;> omega

/-- The data block lies within the frame. -/
theorem dataOff_data (k c : Nat) (fn : Lin.Fn) : dataOff k c fn + fn.dataW ≤ abiW k c fn := by
  unfold dataOff abiW
  split
  · rename_i h; simp [frameless_data h]
  · omega

/-- A slot lies below the data block. -/
theorem abiW_slot {k c : Nat} {fn : Lin.Fn} {x : Nat} (hx : x < fn.frame)
    (hk : k + c ≤ x) : x - c < dataOff k c fn := by
  unfold dataOff
  split
  · rename_i h; have := frameless_frame h; omega
  · exact Sel.slot_lt_frameW (c := c) hx hk

/-- A save word of a callee lies below its data block. -/
theorem abiSaves_lt_dataOff {k c : Nat} {P : Lin.Prog} {g x : Nat}
    (h : Sel.abiSaves k P g x = true) : x < dataOff k c (Sel.calleeFn P g) := by
  have hl := Sel.save_lt_of (c := c) (Sel.abiSaves_lt h)
  unfold dataOff
  split
  · rename_i hw
    unfold Sel.abiSaves at h
    cases hg : P.funs[g]? with
    | none => simp [hg] at h
    | some fn =>
      rw [Sel.calleeFn_eq hg] at hw
      simp [hg, frameless_saves hw] at h
  · omega

/-! ## The convention -/

/-- The bounds on the register locations that the selector accepts. -/
abbrev KC (k c : Nat) : Prop := k ≤ maxK ∧ c ≤ maxC

/-- Registers `r` hold, in each preserved register `preg y` that is no location because `k ≤ y`,
the value that the caller below the bottom activation left there. With `main` at the bottom there
is no caller, so nothing is required. -/
def KeepsCaller (k : Nat) (bt : Sel.Bottom) (r : Regs) : Prop :=
  match bt with
  | .main => True
  | .ext _ _ regs => ∀ y, k ≤ y → y < maxK → r.x (preg y) = regs y

/-- arm64's frame convention under the C convention with `k` preserved and `c` caller-saved
register locations, for the bottom activation `bt` and the live sets `lf`. The return address is
the second word of the frame record, at word `abiW + 1`, and the caller's `x29` the first. A call
keeps a preserved location in the callee's save word when the callee changes it.
Code addresses are multiples of 4, and the stack region's base and every activation's first word
are multiples of 16 bytes, so `sp` is too. -/
def conv (k c : Nat) (mb : Sel.Flags) (pl : Plat := {}) (bt : Sel.Bottom := .main)
    (lf : RegAlloc.LiveFn := .of) : Sel.Conv arch where
  frameModel := cFrameModel
  fw := abiW k c
  off := dataOff k c
  fw_slot _ _ hx hk := abiW_slot hx hk
  off_data fn := dataOff_data k c fn
  fw_call fn _ _ _ h := by
    simp only [abiW, frameless_call h, Bool.false_eq_true, ↓reduceIte]; omega
  ra r := r.x 30
  raW fn := abiW k c fn + 1
  raW_ge _ := Nat.le_succ _
  next fn := abiW k c fn + 2
  last fn := abiW k c fn + 2
  retOff P _ _ g args d :=
    match P.funs[g]?, (abiOps k c mb pl).argLd k c 0 (RegAlloc.Live.liveIn (lf.live P) g 0) (args.drop k) with
    | some gf, some al => Asm.seqSize arch
        (((abiOps k c mb pl).callOps c d gf.ret.length al).map (selOps k c mb pl).op ++
          [(abiOps k c mb pl).xfer g])
    | _, _ => 0
  xferLen := 4
  dtop := 0
  ok a lo j := a % 4 = 0 ∧ lo % 16 = 0 ∧ j % 2 = 0
  fnAddr b := b % 4 = 0
  k := k
  reg := fun (r : Regs) x => r.x (loc k x)
  c := c
  kill := (cls k c).across
  regOk _ r := KeepsCaller k bt r
  sys := pl.sys
  sys_frame := pl.sys_frame
  scr := pl.scr
  saves P g x := Sel.abiSaves k P g x
  saves_lt _ _ _ h := Sel.abiSaves_lt h
  save_lt _ _ _ h := by simpa using abiSaves_lt_dataOff h
  next_ge _ := Nat.le_add_right _ _
  next_gt _ _ := by omega
  last_ge _ := Nat.le_add_right _ _
  next_le fn := by have := abiW_le k c fn; have := Sel.frameW_le k c fn.frame; simp [cFrameModel]; omega
  last_le fn := by have := abiW_le k c fn; have := Sel.frameW_le k c fn.frame; simp [cFrameModel]; omega
  botKeep lo m j fn regs := Sel.word m lo (j + abiW k c fn) = regs maxK
  botKeep_congr _ _ _ _ _ _ h hk := (h _ (Nat.le_refl _) (by omega)).trans hk
  tailOut lo m j fn r := r.x 29 = Sel.word m lo (j + abiW k c fn)
  bot := bt
  live := lf

@[simp] theorem conv_k (k c : Nat) (mb : Sel.Flags) (pl : Plat) (bt : Sel.Bottom)
    (lf : RegAlloc.LiveFn) : (conv k c mb pl bt lf).k = k := rfl

@[simp] theorem conv_c (k c : Nat) (mb : Sel.Flags) (pl : Plat) (bt : Sel.Bottom)
    (lf : RegAlloc.LiveFn) : (conv k c mb pl bt lf).c = c := rfl

@[simp] theorem conv_slotB (k c : Nat) (mb : Sel.Flags) (pl : Plat) (bt : Sel.Bottom)
    (lf : RegAlloc.LiveFn) : (conv k c mb pl bt lf).slotB = c := rfl

@[simp] theorem conv_saveB (k c : Nat) (mb : Sel.Flags) (pl : Plat) (bt : Sel.Bottom)
    (lf : RegAlloc.LiveFn) (fn : Lin.Fn) : (conv k c mb pl bt lf).saveB fn = 0 := rfl

@[simp] theorem conv_fw (k c : Nat) (mb : Sel.Flags) (pl : Plat) (bt : Sel.Bottom)
    (lf : RegAlloc.LiveFn) (fn : Lin.Fn) : (conv k c mb pl bt lf).fw fn = abiW k c fn := rfl

/-! ## The laws of the shared selection proofs, as open claims -/

/-- The call laws of arm64 selection at its convention, for program `P`. -/
def abiOps_laws.Statement : Prop :=
  ∀ (k c : Nat) (mb : Sel.Flags) (bt : Sel.Bottom) (lf : RegAlloc.LiveFn) (ms : String)
    (P : Lin.Prog), KC k c →
    (abiOps k c mb).Laws linux (conv k c mb {} bt lf) (selector k c mb (lf.live P) {} ms P) P
      ((counts k c mb (lf.live P)).ins P)

/-- The laws of arm64's calls into and returns from the running module at its convention, for
program `P`. -/
def abiOps_ownLaws.Statement : Prop :=
  ∀ (k c : Nat) (mb : Sel.Flags) (bt : Sel.Bottom) (lf : RegAlloc.LiveFn) (ms : String)
    (P : Lin.Prog), KC k c →
    (abiOps k c mb).OwnLaws linux (conv k c mb {} bt lf) (selector k c mb (lf.live P) {} ms P) P

end Millipede.A64
