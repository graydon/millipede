module

public import Millipede.Target.A64.SelBCall

@[expose] public section

/-!
# The moves of the returned words on arm64

After a call returns, the caller moves the returned words from `x0 … x7` into their locations.
A word whose location is a slot is stored with one `str`, from `sp` when the eight slots from the
first result's lie below word 4,096 and otherwise from the base `x15`, which `resPre` sets once
before the stores. This module proves the laws of these moves at the convention `conv k c`.

## Theorem map

`resLaws` gives the laws of the result moves. Its run fields come from `exec_addImm` for the base
and from `exec_str_x` and `ea_uimm` for each store, whose address `stR_ea` computes.
-/

namespace Millipede.A64.CSel

open Flat (Operand)

set_option allowUnsafeReducibility true in
attribute [local reducible] isa W Asm.wordArch

variable {lvo : Option RegAlloc.LiveSets} {mb : Sel.Flags} {pl : Plat} {ms : String}
  {bt : Sel.Bottom} {lf : RegAlloc.LiveFn}

/-- The store of a result into the slot of location `x` addresses word `jc + x - c` of the stack,
when `sp` is at word `jc`, the base of `RBase` is set and `x` is one of the eight locations from
`d` on, a slot below word `2^20`. -/
theorem stR_ea {k c lo jc d x : Nat} {r : Regs} (hB : (abiOps k c mb pl).RBase lo jc d r)
    (hsp : r.x 31 = Sel.wa lo jc) (hkx : c ≤ x) (hdx : d ≤ x) (hxd : x < d + 8) (hx : x < 2 ^ 20) :
    (Addr.uimm (if resFar c d then 15 else 31)
      (BitVec.ofNat 12 (x - c - if resFar c d then 512 * ((d - c) / 512) else 0))).ea r .x =
      Sel.wa lo (jc + x - c) := by
  cases hf : resFar c d with
  | false =>
    have : d - c ≤ 4088 := by simpa [resFar] using hf
    simp only [Bool.false_eq_true, ite_false]
    rw [ea_uimm hsp (by omega)]; congr 1; omega
  | true =>
    simp only [ite_true]
    rw [ea_uimm (hB.2 hf (by omega)) (by omega)]; congr 1; omega

/-- The moves of the returned words after a call satisfy their laws at the convention `conv k c`,
for `k ≤ 10` and `c ≤ 14`. -/
theorem resLaws {k c : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (P : Lin.Prog) :
    (abiOps k c mb pl).res.Laws linux (conv k c mb pl bt lf) (selector k c mb lvo pl ms P) P where
  tmpR_ld := by
    show (16 : Reg).toNat < 19 + min k maxK
    rw [show (16 : Reg).toNat = 16 from rfl]; omega
  tmpR_st := show (16 : Reg) ≠ 15 by decide
  tmpR_ne x hx := loc_ne hk hx (show Free (16 : Reg) by decide)
  resR_ld i hi := by
    have hi' : i < 8 := hi
    show (BitVec.ofNat 5 i).toNat < 19 + min k maxK
    rw [reg_toNat (by omega)]; omega
  resR_st i hi := reg_ne (k' := 15) (by have : i < 8 := hi; omega) (by omega)
    (by have : i < 8 := hi; omega)
  resR_inj i i' hi hi' h := by
    have hi1 : i < 8 := hi
    have hi2 : i' < 8 := hi'
    have := congrArg BitVec.toNat h
    change (BitVec.ofNat 5 i).toNat = (BitVec.ofNat 5 i').toNat at this
    rwa [reg_toNat (show i < 32 by omega), reg_toNat (show i' < 32 by omega)] at this
  resR_tmp i hi := reg_ne (k' := 16) (by have : i < 8 := hi; omega) (by omega)
    (by have : i < 8 := hi; omega)
  resR_ne i x hi hx := by
    have hi' : i < 8 := hi
    have hx' : x < k := hx
    show BitVec.ofNat 5 i ≠ loc k x
    simp only [loc, hx', ↓reduceIte]
    exact reg_ne (by omega) (by omega) (by omega)
  straight_resPre _ d := by
    show ∀ i ∈ (if resFar c d then _ else []), _
    split
    · refine straightC_all fun i hi => ?_
      obtain rfl := List.mem_singleton.1 hi
      exact ⟨by simp [plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes],
        fun q hq => by
          simp [Instr.writes] at hq; subst hq; exact freeK_low⟩
    · simp
  straight_stR _ _ _ _ _ := straightC_all (str_W _ _)
  len_mv _ _ := Nat.le_refl _
  len_stR _ _ _ := Nat.le_refl _
  rbase_keep {lo jc d t t'} h hsp hkeep := by
    have e := hkeep (15 : Reg) (show (15 : Reg) ≠ 16 by decide)
      fun x hx => loc_ne hk hx (show Free (15 : Reg) by decide)
    replace e : t'.x 15 = t.x 15 := by simpa [selOps, Regs.getZ] using e
    exact ⟨by rw [show t'.x 31 = t.x 31 from hsp]; exact h.1, fun hf hd => e.trans (h.2 hf hd)⟩
  run_resPre {oracle lo N jc d a fa t} hfa hok hsp hokc hN hR hh ha := by
    have htop := hR.top
    have hsp' : t.regs.x 31 = Sel.wa lo jc := hsp
    simp only [conv_k, conv_c] at hN
    have h16 : t.regs.x 31 % 16 = 0 := by
      rw [hsp']; exact wa16 hokc.2.1 hokc.2.2 (by have := Sel.frameW_le k c fa.frame; omega)
    show ∃ t', runA oracle (if resFar c d then _ else []) t = some t' ∧ _
    cases hf : resFar c d with
    | false => exact ⟨t, rfl, rfl, rfl, rfl, ha, ⟨h16, fun h => absurd (hf.symm.trans h) (by decide)⟩,
        fun _ _ => rfl, fun _ _ => rfl⟩
    | true =>
      have x1 := exec_addImm (trap := linux.trap oracle) (n := 4) (s := t) ha true false false 15 31
        (BitVec.ofNat 12 ((d - c) / 512)) true
      simp only [Bool.false_eq_true, ite_false, ite_true, addSub_add] at x1
      refine ⟨State.goto t (t.regs.set 15
          (t.regs.x 31 + (BitVec.ofNat 12 ((d - c) / 512)).toNat.toUInt64 <<< 12)) (t.regs.pc + 4), by
          show runA oracle [Instr.addImm true false false 15 31 (BitVec.ofNat 12 ((d - c) / 512)) true] t = _
          rw [runA_cons hh rfl x1]; rfl,
        rfl, rfl, by simp, by show (t.regs.pc + 4) % 4 = 0; exact aligned_add4 ha,
        ⟨by simpa using h16, fun _ hq => ?_⟩, fun i hi => ?_, fun y hy => ?_⟩
      · simp only [goto_regs, Regs.set_x, ite_true]
        rw [imm_lsl12 _ hq, hsp',
          show 4096 * ((d - c) / 512) = 8 * (512 * ((d - c) / 512)) by omega, Sel.wa_add_words]
      · have hi' : i < 8 := hi
        have h15 : ¬ (BitVec.ofNat 5 i : Reg) = 15#5 := reg_ne (by omega) (by omega) (by omega)
        have h31 : ¬ (BitVec.ofNat 5 i : Reg) = 31#5 := reg_ne (by omega) (by omega) (by omega)
        show Regs.getZ _ (BitVec.ofNat 5 i) = Regs.getZ _ (BitVec.ofNat 5 i)
        simp [h15, h31]
      · have h15 : ¬ loc k y = 15#5 := loc_ne hk hy (show Free (15 : Reg) by decide)
        have h31 : ¬ loc k y = 31#5 := loc_ne31 hk hy
        show Regs.getZ _ (loc k y) = Regs.getZ _ (loc k y)
        simp [h15, h31]
  run_stR {oracle lo N jc d x r fa t} hfa hok hB hsp hkx hdx hxd hx hN hR hh ha hr := by
    have hfr := (fnOk_frame hok).1
    simp only [conv_k, conv_c] at hkx hN
    have hxd' : x < d + 8 := hxd
    have hsp' : t.regs.x 31 = Sel.wa lo jc := hsp
    have hxW := Sel.slot_lt_frameW (k := k) (c := c) hx hkx
    obtain ⟨mem', hw, hR', hF', hv, hrest⟩ := Sel.writeWord_wa hR (show jc + x - c < N by omega)
      (t.regs.getZ r)
    have x1 := exec_str_x (trap := linux.trap oracle) (n := 4) (d := r) (t := t) ha
      (uimm_aligned _ fun _ => hB.1) (by rw [stR_ea (k := k) (mb := mb) (pl := pl) hB hsp' (by omega) hdx hxd' (by omega)]; exact hw)
    refine ⟨{ State.goto t t.regs (t.regs.pc + 4) with mem := mem' }, by
        show runA oracle [_] t = _; rw [runA_cons hh rfl x1]; rfl, rfl, hF',
      Sel.writeWord_wa_low hR (by omega) hw, hR', fun q hq => ?_, rfl,
      by show (t.regs.pc + 4) % 4 = 0; exact aligned_add4 ha, hB, fun _ => rfl⟩
    show Sel.word mem' lo q = _
    split
    · rename_i h; subst h; exact hv
    · exact hrest q hq ‹_›

end Millipede.A64.CSel
