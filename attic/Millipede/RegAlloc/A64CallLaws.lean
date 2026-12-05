module

public import Millipede.RegAlloc.A64RegProof
public import Millipede.Target.SelCall

@[expose] public section

/-!
# arm64's call operations

The selector builds its call and return blocks from arm64's call operations `calls k c mb far`,
and this module proves their laws, `calls_laws`, so the shared proofs of `call` and `ret` hold of
the selected code without the standard convention.
-/

namespace Millipede.RegAlloc.A64Reg

open Flat (Operand)
open Millipede.A64 (State Regs Reg Instr runA arch linux isa ldIs immIs farPre farA maxFrame fw
  frameI farProg plain straight_all entryIs symAddr ops)
open Sel (fnSym memSym)

set_option allowUnsafeReducibility true in
attribute [local reducible] A64.isa A64.W Asm.wordArch

/-! ## Pieces of the runs -/

@[simp] theorem str_plain (sz : A64.Size) (r : Reg) (ad : A64.Addr) : plain (.str sz r ad) = true :=
  rfl

theorem getZ_keep {r r' : Regs} {q : Reg} (h : ∀ k : Reg, k ≠ 15 → r'.x k = r.x k) (hq : q ≠ 15) :
    r'.getZ q = r.getZ q := by
  simp only [A64.getZ_eq, h q hq]

theorem srcZ_ne15 {k c : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (o : Operand) : (srcZ k c o).2 ≠ 15 := by
  unfold srcZ; split
  · decide
  · cases o with
    | imm w => show (16 : Reg) ≠ 15; decide
    | slot y =>
      simp only [src]; split
      · exact loc_ne hk ‹_› (by decide)
      · show (16 : Reg) ≠ 15; decide

theorem srcZ_straight {k c : Nat} {mb : Sel.Flags} {oracle : Oracle} (o : Operand) :
    ∀ i ∈ (srcZ k c o).1, Sel.StraightC (conv k c mb pl) linux oracle i := by
  unfold srcZ; split
  · simp
  · exact straightC_all (src_plain k c (by decide) _)

section Laws
variable {k c : Nat} {mb : Sel.Flags} {pl : Plat} {P : Lin.Prog}

/-- The moves of the returned words after a call satisfy their laws for `k ≤ 10` and `c ≤ 14`,
under either convention. -/
theorem res_laws (hk : k ≤ 10 ∧ c ≤ 14) :
    (calls k c mb (farProg P) pl).res.Laws linux (conv k c mb pl) (selector k c mb (Live.of P) pl (Sel.fnSym P.main) P) P where
  tmpR_ld := show A64.DstOk 16 by decide
  tmpR_st := show (16 : Reg) ≠ 15 by decide
  tmpR_ne x hx := loc_ne hk hx (show Free (16 : Reg) by decide)
  resR_ld i hi := by
    simp only [calls, Sel.CallOps.res] at hi
    exact ⟨A64.reg_ne (k' := 31) (by omega) (by omega) (by omega),
      A64.reg_ne (k' := 30) (by omega) (by omega) (by omega)⟩
  resR_st i hi := A64.reg_ne (k' := 15) (by simp [calls, Sel.CallOps.res] at hi; omega) (by omega)
    (by simp [calls, Sel.CallOps.res] at hi; omega)
  resR_inj i i' hi hi' h := by
    simp only [calls, Sel.CallOps.res] at hi hi' h
    have := congrArg BitVec.toNat h
    rwa [A64.reg_toNat (by omega), A64.reg_toNat (by omega)] at this
  resR_tmp i hi := A64.reg_ne (k' := 16) (by simp [calls, Sel.CallOps.res] at hi; omega) (by omega)
    (by simp [calls, Sel.CallOps.res] at hi; omega)
  resR_ne i x hi hx := by
    simp only [calls, Sel.CallOps.res, conv_k] at hi hx ⊢
    show BitVec.ofNat 5 i ≠ loc k x
    rw [loc_of_lt hx]
    exact Ne.symm (preg_ne (by omega) (Or.inl (by rw [A64.reg_toNat (by omega)]; omega)))
  straight_resPre _ d := by
    show ∀ i ∈ (if farProg P then _ else []), _
    split
    · exact straightC_all (by simp [plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes])
    · simp
  straight_stR _ _ _ _ _ := straightC_all
    (fun _ h => by simp only [calls, Sel.CallOps.res, List.mem_singleton] at h; rw [h]; exact str_plain _ _ _)
  len_mv _ _ := by simp [selOps]
  len_stR _ _ _ := by simp [calls, Sel.CallOps.res]
  rbase_keep {lo jc d t t'} h hsp hkeep := by
    have e := hkeep (15 : Reg) (show (15 : Reg) ≠ 16 by decide) fun x hx => loc_ne hk hx (show Free (15 : Reg) by decide)
    simp only [selOps, A64.getZ_eq] at e
    refine ⟨by rw [show t'.x 31 = t.x 31 from hsp]; exact h.1, fun hf hd => ?_⟩
    simpa using e.trans (h.2 hf hd)
  run_resPre {oracle lo N jc d a fa t} hfa hok hsp hokc hN hR hh ha := by
    have htop := hR.top
    have hsp' : t.regs.x 31 = Sel.wa lo jc := hsp
    simp only [conv_k, conv_c] at hN
    have h16 : t.regs.x 31 % 16 = 0 := by
      rw [hsp']; exact A64.wa16 hokc.2.1 hokc.2.2 (by have := Sel.frameW_le k c fa.frame; omega)
    cases hf : farProg P with
    | false =>
      exact ⟨t, rfl, rfl, rfl, rfl, ha, ⟨h16, nofun⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    | true =>
      have x1 := A64.exec_addImm (trap := linux.trap oracle) (n := 4) (s := t) ha true false false 15 31
        (BitVec.ofNat 12 ((d - c) / 512)) true
      simp only [Bool.false_eq_true, ite_false, ite_true, A64.addSub_add] at x1
      refine ⟨State.goto t (t.regs.set 15
          (t.regs.x 31 + (BitVec.ofNat 12 ((d - c) / 512)).toNat.toUInt64 <<< 12)) (t.regs.pc + 4), by
          show runA oracle [Instr.addImm true false false 15 31 (BitVec.ofNat 12 ((d - c) / 512)) true] t = _
          rw [A64.runA_cons hh rfl x1]; rfl,
        rfl, rfl, by simp, by show (t.regs.pc + 4) % 4 = 0; exact A64.aligned_add4 ha,
        ⟨by simpa using h16, fun _ hq => ?_⟩, fun i hi => ?_, fun y hy => ?_⟩
      · simp only [A64.goto_regs, Regs.set_x, ite_true]
        rw [A64.imm_lsl12 _ hq, hsp',
          show 4096 * ((d - c) / 512) = 8 * (512 * ((d - c) / 512)) by omega, Sel.wa_add_words]
      · have hi' : i < 14 := hi
        have h15 : ¬ (BitVec.ofNat 5 i : Reg) = 15#5 := A64.reg_ne (by omega) (by omega) (by omega)
        have h31 : ¬ (BitVec.ofNat 5 i : Reg) = 31#5 := A64.reg_ne (by omega) (by omega) (by omega)
        show Regs.getZ _ (BitVec.ofNat 5 i) = Regs.getZ _ (BitVec.ofNat 5 i)
        simp [h15, h31]
      · have h15 : ¬ loc k y = 15#5 := loc_ne hk hy (show Free (15 : Reg) by decide)
        have h31 : ¬ loc k y = 31#5 := loc_ne31 hk hy
        show Regs.getZ _ (loc k y) = Regs.getZ _ (loc k y)
        simp [h15, h31]
  run_stR {oracle lo N jc d x r fa t} hfa hok hB hsp hkx hdx hxd hx hN hR hh ha hr := by
    obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hok
    simp only [conv_k, conv_c] at hkx hN
    have hxd' : x < d + 14 := hxd
    have hsp' : t.regs.x 31 = Sel.wa lo jc := hsp
    have hxW := Sel.slot_lt_frameW (k := k) (c := c) hx hkx
    obtain ⟨mem', hw, hR', hF', -, -⟩ := Sel.writeWord_wa hR (show jc + x - c < N by omega)
      (t.regs.getZ r)
    have hbase : (A64.Addr.uimm (resB (farProg P))
        (BitVec.ofNat 12 (x - c - resBs c (farProg P) d))).ea t.regs .x = Sel.wa lo (jc + x - c) := by
      cases hf : farProg P with
      | false =>
        have hle : fa.frame ≤ 4096 := by
          have := List.any_eq_false.1 hf fa hfa; simpa using this
        simp only [resB, resBs, Bool.false_eq_true, ite_false]
        rw [A64.ea_uimm hsp' (by omega)]; congr 1; omega
      | true =>
        simp only [resB, resBs, ite_true]
        unfold maxFrame at hsm
        rw [A64.ea_uimm (hB.2 hf (by omega)) (by omega)]; congr 1; omega
    have x1 := A64.exec_str_x (trap := linux.trap oracle) (n := 4) (d := r) (t := t) ha
      (A64.uimm_aligned _ fun _ => hB.1) (by rw [hbase]; exact hw)
    obtain ⟨mem'', hw2, -, -, hv2, hrest2⟩ := Sel.writeWord_wa hR (show jc + x - c < N by omega)
      (t.regs.getZ r)
    rw [hw] at hw2; cases hw2
    refine ⟨{ State.goto t t.regs (t.regs.pc + 4) with mem := mem' }, by
        show runA oracle [_] t = _; rw [A64.runA_cons hh rfl x1]; rfl, rfl, hF',
      Sel.writeWord_wa_low hR (by omega) hw, hR', fun q hq => ?_, rfl,
      by show (t.regs.pc + 4) % 4 = 0; exact A64.aligned_add4 ha, hB, fun _ => rfl⟩
    show Sel.word mem' lo q = _
    split
    · rename_i h; subst h; exact hv2
    · exact hrest2 q hq ‹_›

/-- arm64's call operations satisfy the call laws for `k ≤ 10` and `c ≤ 14`, without the standard
convention. -/
theorem calls_laws (hk : k ≤ 10 ∧ c ≤ 14) (ha : mb.abi = false) :
    (calls k c mb (farProg P) pl).Laws linux (conv k c mb pl) (selector k c mb (Live.of P) pl (Sel.fnSym P.main) P) P
      ((counts k c mb (Live.of P) pl).ins P) where
  sel_call _ _ _ _ _ _ := by simp [selector, selInstr, ha]
  sel_ret _ _ _ := by simp [selector, selInstr, ha]
  sel_entry _ := by simp [selector, ha, abiEntry, calls, saveIs]
  leaf_eq _ := rfl
  fw_lt_next _ := A64.fw_gt _
  full := conv_full ha
  cnt_call i pc fn g args d gf hgf := by
    simp only [counts, instrs, conv_k, conv_c, Sel.calleeFrame_eq hgf, ha]
    simpa [calls, Sel.CallOps.callIs, ops] using A64.entryIs_length_le _ _
  cnt_ret i pc fn rl d hrl := by
    simp only [conv_k, conv_c] at hrl ⊢
    simp only [counts, instrs, Sel.CallOps.retBlock, hrl, ha]
    cases farProg P <;> simp [calls, tailIs, Sel.CallOps.resFuel, List.length_append] <;> grind
  retOff _ _ _ _ _ := by simp [conv, ha, A64.seqSize_eq, Sel.CallOps.callIs]
  ok_call h hag hle := ⟨hag, h.2.1, by
    have := h.2.2; have := A64.fw_even (Sel.frameW k c ‹Lin.Fn›.frame); simp only [conv] at hle ⊢; omega⟩
  ok_ret h haddr := ⟨haddr, h.2.1, by
    have := h.2.2; have := A64.fw_even (Sel.frameW k c ‹Lin.Fn›.frame); simp only [conv]; omega⟩
  ok_pc {t addr fc l b} haddr hpc := by
    show t.regs.pc % 4 = 0
    rw [show t.regs.pc = _ from hpc]
    exact A64.aligned_add haddr (by rw [A64.seqSize_eq]; have := A64.labelOff_4 fc l; omega)
  kill_call g args d x h1 h2 := by
    simp only [conv_k, conv_c] at h1 h2
    simp [conv, Alloc.Classes.across, cls]; omega
  fnOk_ret fn h := (fnOk_iff.1 h).1.2
  tmpA_ld := show A64.DstOk 9 by decide
  tmpA_ne x hx := loc_ne hk hx (show Free (9 : Reg) by decide)
  tmpR_ld := (res_laws (P := P) hk).tmpR_ld
  tmpR_st := (res_laws (P := P) hk).tmpR_st
  tmpR_ne := (res_laws (P := P) hk).tmpR_ne
  resR_ld := (res_laws (P := P) hk).resR_ld
  resR_st := (res_laws (P := P) hk).resR_st
  resR_inj := (res_laws (P := P) hk).resR_inj
  resR_tmp := (res_laws (P := P) hk).resR_tmp
  resR_ne := (res_laws (P := P) hk).resR_ne
  preg_st x hx := loc_ne hk (by simp only [conv_k] at hx; omega) (by decide)
  srcA_st o := srcZ_ne15 hk o
  cb_preg x hx := by
    show loc k x ∉ [(17 : Reg)]
    simpa using loc_ne hk hx (by decide)
  cb_r0 := show (16 : Reg) ∉ [(17 : Reg)] by decide
  cb_tmpA := show (9 : Reg) ∉ [(17 : Reg)] by decide
  straight_pre _ _ := fun i hi => by
    simp only [calls, List.mem_singleton] at hi; subst hi
    exact straightC (A64.frameI_plain17 _ _)
  straight_stC _ _ x _ _ := straightC_all
    (List.forall_mem_append.2 ⟨A64.farPre_plain (by decide) 17 x, fun _ h => by
      rw [List.mem_singleton.1 h]; exact str_plain _ _ _⟩)
  straight_ldC _ _ x r hr := straightC_all
    (List.forall_mem_append.2 ⟨A64.farPre_plain hr 17 x, by simpa using ldr_plain .x r hr⟩)
  straight_ldF _ _ _ hr := straightC_all (is := ldIs _ (.slot _)) (A64.ldIs_plain hr _)
  straight_srcA _ o := srcZ_straight o
  straight_resPre := (res_laws (P := P) hk).straight_resPre
  straight_stR := (res_laws (P := P) hk).straight_stR
  len_mv := (res_laws (P := P) hk).len_mv
  len_stR := (res_laws (P := P) hk).len_stR
  run_pre {oracle lo N j' gf t} hok hsp hjN hR hh ha := by
    obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hok
    have hW := Sel.frameW_le k c gf.frame
    have htop := hR.top
    have hsp' : t.regs.x 31 = Sel.wa lo (j' + fw (Sel.frameW k c gf.frame)) := hsp
    simp only [conv] at hjN
    have x1 := A64.exec_frameI (oracle := oracle) ha true 17 31 (F := Sel.frameW k c gf.frame) (by omega)
    simp only [ite_true, hsp', A64.frame_sub (lo := lo) (F := Sel.frameW k c gf.frame)
      (show fw (Sel.frameW k c gf.frame) ≤ j' + fw (Sel.frameW k c gf.frame) by omega) (by omega),
      Nat.add_sub_cancel] at x1
    refine ⟨State.goto t (t.regs.set 17 (Sel.wa lo j')) (t.regs.pc + 4), by
        show runA oracle [frameI true 17 31 (Sel.frameW k c gf.frame)] t = _
        rw [A64.runA_cons hh (by unfold frameI; split <;> rfl) x1]; rfl,
      rfl, rfl, by simp, by show (t.regs.pc + 4) % 4 = 0; exact A64.aligned_add4 ha,
      ⟨by simp, by simpa using hsp', show Sel.frameW k c gf.frame < maxFrame by omega⟩,
      fun y hy => ?_⟩
    have h17 : ¬ loc k y = 17#5 := loc_ne hk hy (show Free (17 : Reg) by decide)
    have h31 : ¬ loc k y = 31#5 := loc_ne31 hk hy
    show Regs.getZ _ (loc k y) = Regs.getZ _ (loc k y)
    simp [h17, h31]
  cbase_keep {lo j' W t t'} h hsp hkeep := by
    have e := hkeep (17 : Reg) (List.mem_singleton.2 rfl)
    simp only [selOps, A64.getZ_eq] at e
    exact ⟨by simpa using e.trans h.1, hsp.trans h.2.1, h.2.2⟩
  rbase_keep := (res_laws (P := P) hk).rbase_keep
  run_stC {oracle lo N j' W x r t} hB hx hjN hR hh ha hr := by
    have hr' : @Ne Reg r 15 := hr
    obtain ⟨mem', hw, hR', hF', hv, hrest⟩ := Sel.writeWord_wa hR (show j' + x < N by omega)
      (t.regs.getZ r)
    obtain ⟨t', h1, hm, hw', hpc, hx'⟩ := A64.run_stW (oracle := oracle) (b := 17) (i := j') (x := x) hr'
      (by decide) hh ha hB.1 (fun h => absurd h (by decide))
      (by have := hB.2.2; unfold maxFrame at this; omega) hw
    refine ⟨t', h1, hw', hm ▸ hF', hm ▸ Sel.writeWord_wa_low hR (by omega) hw, hm ▸ hR',
      fun q hq => ?_, hx' 31 (by decide), ?_, ⟨by rw [hx' 17 (by decide)]; exact hB.1,
        by rw [hx' 31 (by decide)]; exact hB.2.1, hB.2.2⟩, fun y hy => getZ_keep hx'
        (loc_ne hk hy (show Free (15 : Reg) by decide))⟩
    · rw [hm]
      split
      · subst q; exact hv
      · exact hrest q hq ‹_›
    · show t'.regs.pc % 4 = 0
      rw [hpc]; exact A64.aligned_add ha (Nat.mul_mod_right 4 _)
  run_ldC {oracle lo N j' W x r t} hB hx hjN hR hh ha hr := by
    have e := A64.run_ldAt (oracle := oracle) (x := x) (d := r) (b := 17) hr.1 hh ha hB.1
      (fun h => absurd h (by decide)) (by have := hB.2.2; unfold maxFrame at this; omega) hR
      (by omega)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := set_facts hr.1 (Sel.word t.mem lo (j' + x))
      (farPre r 17 x ++ [Instr.ldr .x r (farA r 17 x)]).length ha
    exact ⟨_, e, h1, h2, h3, h4, h5, h6⟩
  run_ldF {oracle lo N j x r a fn t} hok hx hsp hokj hjN hR hh ha hr := by
    obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hok
    have htop := hR.top
    have hsp' : t.regs.x 31 = Sel.wa lo j := hsp
    have e := A64.run_ldAt (oracle := oracle) (x := x) (d := r) (b := 31) hr.1 hh ha hsp'
      (fun _ => by rw [hsp']; exact A64.wa16 hokj.2.1 hokj.2.2 (by omega))
      (by unfold maxFrame at hsm; omega) hR hjN
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := set_facts hr.1 (Sel.word t.mem lo (j + x))
      (farPre r 31 x ++ [Instr.ldr .x r (farA r 31 x)]).length ha
    exact ⟨_, e, h1, h2, h3, h4, h5, h6⟩
  run_ldI {oracle r w t} hr hh ha := by
    have e := A64.run_immIs (oracle := oracle) hr.1 w hh ha
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := set_facts hr.1 w (immIs r w).length ha
    exact ⟨_, e, h1, h2, h3, h4, h5, h6⟩
  run_srcA {oracle AP symTab lo N s m fn f a j t o} hM hok ho hR hw hsp hh ha hK := by
    obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hok
    show ∃ t', runA oracle (srcZ k c o).1 t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      t'.regs.x 31 = t.regs.x 31 ∧ t'.regs.pc % 4 = 0 ∧ t'.regs.getZ (srcZ k c o).2 = o.eval s.frame ∧
      ∀ r' : Reg, r' ≠ 16 → t'.regs.getZ r' = t.regs.getZ r'
    unfold srcZ
    split
    · exact ⟨t, rfl, rfl, rfl, rfl, ha, by simp [Operand.eval], fun _ _ => rfl⟩
    · obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := run_src (oracle := oracle) hM hk hsm
        ⟨hR, hw, hsp, hh, ha⟩ (r := 16) (by decide) ho (fun y hy hyk => hK y hy hyk)
      exact ⟨t', h1, h2, h3, h4, h5, h6, h7⟩
  run_resPre := (res_laws (P := P) hk).run_resPre
  run_stR := (res_laws (P := P) hk).run_stR
  xfer_sym hc := by
    obtain ⟨ins, code, hr, -, -⟩ := hc
    obtain ⟨i', rfl, h₁⟩ := A64.resolveAt_single hr
    obtain ⟨tg, imm, ht, -, -⟩ := A64.resolve_b h₁
    exact ⟨tg, ht⟩
  run_xfer {oracle lo N j' W F g cy ag p ρ t} hB hc hag hpc hFW hjN hR hwx hh ha := by
    obtain ⟨ins, code, hr, he, hcode⟩ := hc
    obtain ⟨i', rfl, h₁⟩ := A64.resolveAt_single hr
    obtain ⟨tg, imm, ht, rfl, hreach⟩ := A64.resolve_b h₁
    rw [hag] at ht; cases ht
    obtain ⟨eb, eb2, heb, -, rfl⟩ := Asm.encodeAll_cons_inv he
    have hpc' : t.regs.pc = p := hpc
    have ha' : t.regs.pc % 4 = 0 := ha
    simp only [conv_k, conv_c] at hFW
    simp only [conv, hFW] at hjN
    have x6 : A64.exec (linux.trap oracle) (.b true imm) 4 t =
        some (State.goto t (t.regs.set 30 (t.regs.pc + 4)) ag) := by
      simp only [A64.exec, ha', ne_eq, not_true_eq_false, ite_false, ite_true]; rw [hpc', hreach]
    have st := A64.step_one (c := cy) hh heb
      (by rw [hpc']; exact (Sel.codeAt_append _ _ _ _ hcode).1) x6
    refine ⟨_, Sel.Leg.one st ⟨j' + fw W, by omega, hjN, hB.2.1⟩
        ⟨j' + fw W, by omega, hjN, by simpa using hB.2.1⟩, rfl,
      ⟨by simp [hpc']; rfl, by simpa using hB.2.1, hB.2.2⟩, rfl, Memory.Frame.refl _,
      Sel.LowSame.refl _ _, hR, fun _ _ _ => rfl, fun y hy => ?_, fun _ _ => trivial⟩
    · have h30 : ¬ loc k y = 30#5 := loc_ne hk hy (show Free (30 : Reg) by decide)
      show Regs.getZ _ (loc k y) = Regs.getZ _ (loc k y)
      simp [h30]
  run_entry {oracle lo N j' W F cy symTab ra p ρ t} hra hc hρ hpc hfa hokp hFW hjN hR hwx hh := by
    obtain ⟨ie, code, hr, he, hcode⟩ := hc
    have hpc' : t.regs.pc = p := hpc
    simp only [conv_k, conv_c] at hFW
    simp only [conv, hFW] at hjN
    have hfw := A64.fw_gt W
    have hev := A64.fw_even W
    obtain rfl := A64.resolveAt_ops_inv hr
    obtain ⟨t', hrun, hsp, hpc2, hw, hF, -, hlow, hR', hra', hrest, hall, hregs⟩ :=
      A64.run_entry (oracle := oracle) cy (F := W) (leafRa pl F) hra.2.2 (show fw W ≤ j' + fw W by omega) hjN
        hR hra.2.1 hokp.2.1 (by have := hokp.2.2; omega) hh (by rw [hpc']; exact hfa) hwx
        he (by rw [hpc']; exact hcode)
    have hlenE : ((calls k c mb (farProg P) pl).entry ((conv k c mb pl).lra F) W).length =
        (entryIs (leafRa pl F) W).length := by
      simp [calls, ops]
    rw [Nat.add_sub_cancel] at hsp hra' hrest hall
    have hraE : (if leafRa pl F then (if pl.keepsRa then t'.regs.x 30 else 0)
        else Sel.word t'.mem lo (j' + W)) = ra := by
      cases hL : leafRa pl F
      · simp only [Bool.false_eq_true, ite_false]; rw [hra' hL, hra.1]
      · have hk : pl.keepsRa = true := by simp only [leafRa, Bool.and_eq_true] at hL; exact hL.1
        simp only [ite_true, hk]; rw [hregs 30 (by decide) (by decide), hra.1]
    refine ⟨t', by
        rw [hlenE]
        exact ⟨hrun, hall.mono fun x hx => hx.elim (fun h => ⟨j' + fw W, by omega, hjN, h⟩)
          (fun h => ⟨j', Nat.le_refl _, by omega, h⟩)⟩, by
        show t'.regs.pc = _
        rw [hpc2, hpc', A64.seqSize_eq, hlenE], hsp, hraE, hw, hF, hlow, hR',
      fun q hq hne => hrest q hq hne, fun y hy => ?_, trivial⟩
    have h31 := loc_ne31 hk hy
    show Regs.getZ _ (loc k y) = Regs.getZ _ (loc k y)
    simp only [A64.getZ_eq]
    rw [hregs _ h31 (loc_ne hk hy (show Free (15 : Reg) by decide))]
  tail_ne _ _ := by simp [calls, tailIs]
  run_tail {oracle lo N j cy ra fn code t a} hok hsp hokj hjN hra he hc hwx hR hh ha _ := by
    obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hok
    have hWF := Sel.frameW_le k c fn.frame
    have htop := hR.top
    simp only [conv] at hjN
    simp only [conv_k, conv_c] at hra
    have hfw := A64.fw_gt (Sel.frameW k c fn.frame)
    have hsp' : t.regs.x 31 = Sel.wa lo j := hsp
    have ha' : t.regs.pc % 4 = 0 := ha
    have h16 : t.regs.x 31 % 16 = 0 := by
      rw [hsp']; exact A64.wa16 hokj.2.1 hokj.2.2 (by omega)
    simp only [conv_lra, conv_k, conv_c] at hra he ⊢
    cases hL : leafRa pl fn
    rotate_left
    · have hkr : pl.keepsRa = true := by simp only [leafRa, Bool.and_eq_true] at hL; exact hL.1
      simp only [hL, ite_true] at hra
      have hra' : t.regs.x 30 = ra := by simpa [conv, hkr] using hra
      have he' : Asm.encodeAll isa [frameI false 31 31 (Sel.frameW k c fn.frame), .ret 30] =
          some code := by simpa [hL, calls, tailIs] using he
      have L := A64.run_popRet (oracle := oracle) (F := Sel.frameW k c fn.frame)
        (Q := Sel.SpFrom (A := arch) lo N j) (c := cy) (by unfold maxFrame at hsm ⊢; omega) hsp' hh
        ha' he' hc ⟨j, Nat.le_refl _, by omega, hsp'⟩ (fun x h => ⟨j + fw _, by omega, hjN, h⟩)
      have hlen2 : ((calls k c mb (farProg P) pl).tail true (Sel.frameW k c fn.frame)).length = 1 + 1 :=
        by simp [calls, tailIs]
      rw [hlen2]
      refine ⟨_, L, by simpa using hra', by simp [conv], rfl, rfl,
        fun i hi => ?_, fun y hy => ?_, fun _ _ => trivial⟩
      · have hi' : i < 14 := hi
        have h31 : ¬ (BitVec.ofNat 5 i : Reg) = 31#5 := A64.reg_ne (by omega) (by omega) (by omega)
        show Regs.getZ _ (BitVec.ofNat 5 i) = Regs.getZ _ (BitVec.ofNat 5 i)
        simp [h31]
      · have h31 : ¬ loc k y = 31#5 := loc_ne31 hk (by omega)
        show Regs.getZ _ (loc k y) = Regs.getZ _ (loc k y)
        simp [h31]
    simp only [hL, Bool.false_eq_true, ite_false] at hra
    have he' : Asm.encodeAll isa ((farPre 30 31 (Sel.frameW k c fn.frame) ++
        [Instr.ldr .x 30 (farA 30 31 (Sel.frameW k c fn.frame))]) ++
        [frameI false 31 31 (Sel.frameW k c fn.frame), .ret 30]) = some code := by
      simpa [hL, calls, tailIs, ldIs] using he
    have hlen : ((calls k c mb (farProg P) pl).tail false (Sel.frameW k c fn.frame)).length =
        (farPre 30 31 (Sel.frameW k c fn.frame) ++
          [Instr.ldr .x 30 (farA 30 31 (Sel.frameW k c fn.frame))]).length + (1 + 1) := by
      simp [calls, tailIs, ldIs]
    rw [hlen]
    generalize hW : Sel.frameW k c fn.frame = W at *
    obtain ⟨c₁, c₂, rfl, he₁, he₂⟩ := Sel.encodeAll_append _ _ _ he'
    obtain ⟨hc₁, hc₂⟩ := Sel.codeAt_append _ _ _ _ hc
    have x3 := A64.run_ldAt (oracle := oracle) (d := 30) (b := 31) (x := W) (i := j) (by decide) hh ha' hsp'
      (fun _ => h16) (by unfold maxFrame at hsm; omega) hR (by omega)
    generalize ht3 : State.goto t (t.regs.set 30 (Sel.word t.mem lo (j + W))) (t.regs.pc +
      UInt64.ofNat (4 * (farPre 30 31 W ++ [Instr.ldr .x 30 (farA 30 31 W)]).length)) = t3 at x3
    obtain ⟨hrunA, -, -, hpcA, hallA⟩ := Sel.run_straight (A := arch) (abi := linux) A64.laws cy
      hwx he₁ hc₁ (A64.ldIs30_straight W) x3
    have hm3 : t3.mem = t.mem := by rw [← ht3]; rfl
    have hw3 : t3.world = t.world := by rw [← ht3]; rfl
    have hsp3 : t3.regs.x 31 = Sel.wa lo j := by rw [← ht3]; simpa using hsp'
    have h303 : t3.regs.x 30 = Sel.word t.mem lo (j + W) := by rw [← ht3]; simp
    have hx3 : ∀ q : Reg, q ≠ 30 → t3.regs.x q = t.regs.x q := fun q hq => by
      rw [← ht3]; simp [show ¬ q = 30#5 from hq]
    have hpc3 : t3.regs.pc = t.regs.pc + UInt64.ofNat c₁.length := hpcA
    have ha3 : t3.regs.pc % 4 = 0 := by
      rw [hpc3, A64.encodeAll_length he₁]; exact A64.aligned_add ha' (Nat.mul_mod_right 4 _)
    have L := A64.run_popRet (oracle := oracle) (F := W) (Q := Sel.SpFrom (A := arch) lo N j)
      (c := cy + (farPre 30 31 W ++ [Instr.ldr .x 30 (farA 30 31 W)]).length)
      (by unfold maxFrame at hsm ⊢; omega) hsp3 (by rw [hw3]; exact hh) ha3 he₂
      (by rw [hm3, hpc3]; exact hc₂) ⟨j, Nat.le_refl _, by omega, hsp3⟩
      (fun x h => ⟨j + fw W, by omega, hjN, h⟩)
    refine ⟨_, Sel.Leg.trans ⟨hrunA, hallA.mono fun x hx => ⟨j, Nat.le_refl _, by omega,
        hx.trans hsp'⟩⟩ L, by show t3.regs.x 30 = ra; rw [h303]; exact hra,
      by simp [conv, hW], by simp [hm3], by simp [hw3],
      fun i hi => ?_, fun y hy => ?_, fun _ _ => trivial⟩
    · have hi' : i < 14 := hi
      have h30 : ¬ (BitVec.ofNat 5 i : Reg) = 30#5 := A64.reg_ne (by omega) (by omega) (by omega)
      have h31 : ¬ (BitVec.ofNat 5 i : Reg) = 31#5 := A64.reg_ne (by omega) (by omega) (by omega)
      show Regs.getZ _ (BitVec.ofNat 5 i) = Regs.getZ _ (BitVec.ofNat 5 i)
      simp [h31, hx3 _ h30]
    · have h30 : ¬ loc k y = 30#5 := loc_ne hk (by omega)
        (show Free (30 : Reg) by decide)
      have h31 : ¬ loc k y = 31#5 := loc_ne31 hk (by omega)
      show Regs.getZ _ (loc k y) = Regs.getZ _ (loc k y)
      simp [h31, hx3 _ h30]

end Laws

end Millipede.RegAlloc.A64Reg
