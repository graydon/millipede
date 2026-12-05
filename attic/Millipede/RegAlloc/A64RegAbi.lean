module

public import Millipede.RegAlloc.A64CallLaws
public import Millipede.Target.SelAbi

@[expose] public section

/-!
# arm64's call operations under the standard convention

Under the option `Sel.Flags.abi` the arm64 selector builds calls, returns and entries from
`abiOps`, and this module proves their laws, `abiOps_laws`, so that the shared proofs of `call` and
`ret` under the standard convention hold of the selected code. A callee's entry runs
`sub sp, sp, #fsize W; str x30, [sp, #8W]` and stores each preserved register of its save set into
its save word, and its return loads them back before the reload of `x30`, the release of the frame
and `ret`. With these laws, `cases` collects every case of the simulation proof of the register
selector, under either convention.
-/

namespace Millipede.RegAlloc.A64Reg

open Flat (Operand)
open Millipede.A64 (State Regs Reg Instr runA arch linux isa ldIs stIs immIs farPre farA maxFrame fw
  frameI farProg plain straight_all entryIs entryLen ops)
open Sel (fnSym memSym)

set_option allowUnsafeReducibility true in
attribute [local reducible] A64.isa A64.W Asm.wordArch

/-! ## Save and restore sequences -/

theorem stIs_lt {x : Nat} (hx : x < 4096) (r : Reg) :
    stIs x r = [.str .x r (.uimm 31 (BitVec.ofNat 12 x))] := by
  simp [stIs, farPre, farA, hx]

theorem ldIs_lt {x : Nat} (hx : x < 4096) (r : Reg) :
    ldIs r (.slot x) = [.ldr .x r (.uimm 31 (BitVec.ofNat 12 x))] := by
  simp [ldIs, farPre, farA, hx]

theorem saveIs_length : ∀ {ss : List Nat}, (∀ x ∈ ss, x < 4096) → (saveIs ss).length = ss.length
  | [], _ => rfl
  | x :: ss, h => by
    have := saveIs_length (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [saveIs, List.flatMap_cons, List.length_append, stIs_lt (h x List.mem_cons_self),
      List.length_cons, List.length_nil] at *
    omega

theorem saveIs_plain (ss : List Nat) : ∀ i ∈ saveIs ss, plain i = true := by
  intro i hi
  obtain ⟨x, -, hx⟩ := List.mem_flatMap.1 hi
  exact A64.stIs_plain x _ i hx

theorem restoreIs_plain {ss : List Nat} (h : ∀ x ∈ ss, x < 10) : ∀ i ∈ restoreIs ss, plain i = true := by
  intro i hi
  obtain ⟨x, hx, hi⟩ := List.mem_flatMap.1 hi
  exact A64.ldIs_plain ⟨preg_ne (h x hx) (Or.inr (by decide)), preg_ne (h x hx) (Or.inr (by decide))⟩ _ i hi

/-- The stores of the preserved registers of `ss` into their words of the frame at stack word `j`
set each of those words and keep every register but `x15` and every other word. -/
theorem run_saveIs {oracle : Oracle} {lo N j : Nat} :
    ∀ (ss : List Nat) (t : State), (∀ x ∈ ss, x < 10 ∧ j + x < N) →
    t.regs.x 31 = Sel.wa lo j → t.regs.x 31 % 16 = 0 → Sel.Region t.mem lo N →
    t.world.halted = false → t.regs.pc % 4 = 0 →
    ∃ t', runA oracle (saveIs ss) t = some t' ∧ t'.world = t.world ∧
      (∀ r : Reg, r ≠ 15 → t'.regs.x r = t.regs.x r) ∧ t'.regs.pc % 4 = 0 ∧
      Sel.Region t'.mem lo N ∧ Memory.Frame t.mem t'.mem ∧ Sel.LowSame lo t.mem t'.mem ∧
      (∀ x ∈ ss, Sel.word t'.mem lo (j + x) = t.regs.getZ (preg x)) ∧
      ∀ q, q < N → (∀ x ∈ ss, q ≠ j + x) → Sel.word t'.mem lo q = Sel.word t.mem lo q
  | [], t, _, _, _, hR, _, ha => ⟨t, rfl, rfl, fun _ _ => rfl, ha, hR, Memory.Frame.refl _,
      Sel.LowSame.refl _ _, by simp, fun _ _ _ => rfl⟩
  | x :: ss, t, hb, hsp, h16, hR, hh, ha => by
    obtain ⟨hx, hxN⟩ := hb x List.mem_cons_self
    obtain ⟨mem', hw, hR', hF', hv, hrest⟩ := Sel.writeWord_wa hR hxN (t.regs.getZ (preg x))
    obtain ⟨t₁, r1, hm1, hw1, hpc1, hx1⟩ := A64.run_stIs (oracle := oracle) (x := x) (r := preg x) hsp h16
      (by unfold maxFrame; omega) (preg_ne hx (Or.inl (by decide))) hh ha hw
    have hsp1 : t₁.regs.x 31 = Sel.wa lo j := by rw [hx1 _ (by decide)]; exact hsp
    obtain ⟨t', hr, hw', ho, ha', hR'', hF, hl, hv', hq⟩ := run_saveIs ss t₁
      (fun y hy => hb y (List.mem_cons_of_mem _ hy)) hsp1 (by rw [hsp1, ← hsp]; exact h16)
      (by rw [hm1]; exact hR') (by rw [hw1]; exact hh)
      (by rw [hpc1]; exact A64.aligned_add ha (Nat.mul_mod_right 4 _))
    have hget : ∀ r : Reg, r ≠ 15 → t₁.regs.getZ r = t.regs.getZ r := fun r hr => by
      simp only [Regs.getZ, hx1 r hr]
    refine ⟨t', by rw [saveIs, List.flatMap_cons, A64.runA_append, r1, Option.bind_some]; exact hr,
      hw'.trans hw1, fun r hr => (ho r hr).trans (hx1 r hr), ha', hR'', hF'.trans (hm1 ▸ hF),
      (Sel.writeWord_wa_low hR hxN hw).trans (hm1 ▸ hl), fun y hy => ?_, fun q hq' hne => ?_⟩
    · by_cases hm : y ∈ ss
      · rw [hv' y hm, hget _ (preg_ne (by have := hb y hy; omega) (Or.inl (by decide)))]
      · obtain rfl : y = x := by simpa [hm] using hy
        rw [hq _ (by omega) (fun z hz he => hm (by rwa [show y = z by omega])), hm1, hv]
    · rw [hq q hq' (fun z hz => hne z (List.mem_cons_of_mem _ hz)), hm1,
        hrest q hq' (hne x List.mem_cons_self)]

/-- The loads of the preserved registers of `ss` from their words of the frame at stack word `j`
set each of those registers and keep memory and every other register. -/
theorem run_restoreIs {oracle : Oracle} {lo N j : Nat} :
    ∀ (ss : List Nat) (t : State), (∀ x ∈ ss, x < 10 ∧ j + x < N) →
    t.regs.x 31 = Sel.wa lo j → t.regs.x 31 % 16 = 0 → Sel.Region t.mem lo N →
    t.world.halted = false → t.regs.pc % 4 = 0 →
    ∃ t', runA oracle (restoreIs ss) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      t'.regs.pc % 4 = 0 ∧
      (∀ r : Reg, (∀ x ∈ ss, r ≠ preg x) → t'.regs.x r = t.regs.x r) ∧
      ∀ x ∈ ss, t'.regs.x (preg x) = Sel.word t.mem lo (j + x)
  | [], t, _, _, _, _, _, ha => ⟨t, rfl, rfl, rfl, ha, fun _ _ => rfl, by simp⟩
  | x :: ss, t, hb, hsp, h16, hR, hh, ha => by
    obtain ⟨hx, hxN⟩ := hb x List.mem_cons_self
    have hp31 : preg x ≠ 31 := preg_ne hx (Or.inr (by decide))
    have e1 := A64.run_ldSlot (oracle := oracle) hp31 hh ha hsp h16 (by omega) hR hxN
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := set_facts hp31 (Sel.word t.mem lo (j + x))
      (ldIs (preg x) (.slot x)).length ha
    obtain ⟨t', hr, hm, hw, ha', ho, hv⟩ := run_restoreIs ss _
      (fun y hy => hb y (List.mem_cons_of_mem _ hy)) (by rw [h3]; exact hsp)
      (by rw [h3]; exact h16) (by rw [h1]; exact hR) (by rw [h2]; exact hh) h4
    have hx' : ∀ r : Reg, r ≠ preg x → r ≠ 31 →
        (t.goto (t.regs.set (preg x) (Sel.word t.mem lo (j + x)))
          (t.regs.pc + UInt64.ofNat (4 * (ldIs (preg x) (.slot x)).length))).regs.x r = t.regs.x r :=
      fun r hr _ => by simp [show ¬ r = preg x from hr]
    refine ⟨t', by rw [restoreIs, List.flatMap_cons, A64.runA_append, e1, Option.bind_some]; exact hr,
      hm.trans h1, hw.trans h2, ha', fun r hr' => ?_, fun y hy => ?_⟩
    · rw [ho r (fun z hz => hr' z (List.mem_cons_of_mem _ hz))]
      by_cases h31 : r = 31
      · subst h31; exact h3
      · exact hx' r (hr' x List.mem_cons_self) h31
    · by_cases hy' : y ∈ ss
      · rw [hv y hy', h1]
      · obtain rfl : y = x := by simpa [hy'] using hy
        rw [ho _ (fun z hz he => hy' (by
          rwa [preg_inj hx (hb z (List.mem_cons_of_mem _ hz)).1 he]))]
        simp

/-! ## The laws -/

section Laws
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {pl : Plat}

/-- arm64's call laws without the standard convention, at the flags `mb` with the convention
turned off. Every law that does not mention the call and return blocks is shared. -/
theorem calls_laws₀ (mb : Sel.Flags) (P : Lin.Prog) (pl : Plat) (hk : k ≤ 10 ∧ c ≤ 14) :
    (calls k c mb (farProg P) pl).Laws linux (conv k c { mb with abi := false } pl)
      (selector k c { mb with abi := false } (Live.of P) pl (fnSym P.main) P) P
      ((counts k c { mb with abi := false } (Live.of P) pl).ins P) :=
  calls_laws (mb := { mb with abi := false }) hk rfl

theorem conv_saves_abi (ha : mb.abi = true) :
    (conv k c mb pl).saves = Sel.abiSaves (conv k c mb pl).k := by
  funext P g x; simp [conv, ha]

/-- The saved locations of `g` are preserved locations below its frame of `W` words. -/
theorem save_bound {g : Nat} {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {x : Nat}
    (hx : x ∈ Sel.saveList (conv k c mb pl) P g) : x < k ∧ x < Sel.frameW k c fn.frame := by
  have h : x < min k (Sel.calleeFrame P g) := (conv k c mb pl).saves_lt P g x (Sel.mem_saveList.1 hx)
  rw [Sel.calleeFrame_eq hg] at h
  exact ⟨by omega, Sel.save_lt_frameW h⟩

theorem abiSaveList_lt {fn : Lin.Fn} {x : Nat} (hx : x ∈ Sel.abiSaveList k P fn) : x < k := by
  simp only [Sel.abiSaveList, List.mem_filter, List.mem_range] at hx; exact hx.1

@[simp] theorem abiOps_entry (far r : Bool) (W : Nat) (ss : List Nat) :
    (abiOps k c mb far pl).entry r W ss = abiEntry (!r) W ss := rfl
@[simp] theorem abiOps_tail (far r : Bool) (W : Nat) (ss : List Nat) :
    (abiOps k c mb far pl).tail r W ss = abiTail (!r) W ss := rfl
theorem abiOps_record {far : Bool} {g : Nat} {fn : Lin.Fn} (h : P.funs[g]? = some fn) :
    (abiOps k c mb far pl).record P g = !leafRa pl fn := by
  simp [abiOps, Sel.calleeFn_eq h]

/-- arm64's call operations under the standard convention satisfy its laws. -/
theorem abiOps_laws (hk : k ≤ 10 ∧ c ≤ 14) (hab : mb.abi = true) :
    (abiOps k c mb (farProg P) pl).Laws linux (conv k c mb pl)
      (selector k c mb (Live.of P) pl (fnSym P.main) P) P ((counts k c mb (Live.of P) pl).ins P) where
  sel_call _ _ _ _ _ _ := by simp [selector, selInstr, hab]
  sel_ret _ _ fn hfn := by
    simp only [selector, selInstr, hab, ite_true, abiRet, Sel.AbiOps.retBlock,
      Sel.saveList_of_saves (conv_saves_abi hab) hfn, conv_k, conv_c, abiOps_tail, abiOps_record hfn,
      Bool.not_not]
    cases (abiOps k c mb (farProg P) pl).retLd k c fn.ret <;> simp [ops, selOps]
  sel_entry g fn hg := by
    simp [selector, hab, Sel.saveList_of_saves (conv_saves_abi (pl := pl) (k := k) (c := c) hab) hg,
      abiOps_record hg]
  fw_lt_next _ := A64.fw_gt _
  cnt_call i pc fn g args d gf al hgf hal := by
    simp only [conv_k, conv_c, abiOps_argLd_far, abiOps_callOps_far] at hal ⊢
    have h1 := Sel.abiSaveList_length_le k P gf
    have h2 := saveIs_length (ss := Sel.abiSaveList k P gf) fun x hx => by
      have := abiSaveList_lt hx; omega
    have h3 := A64.entryIs_length_le (leafRa pl gf) (Sel.frameW k c gf.frame)
    simp [counts, instrs, hab, hgf, hal, Sel.saveList_of_saves (conv_saves_abi (pl := pl) (k := k) (c := c) hab) hgf,
      abiEntry, ops, h2, abiOps_record hgf]
    omega
  cnt_ret i pc fn rl d hfn hrl := by
    simp only [conv_k, conv_c] at hrl ⊢
    simp only [counts, instrs, hab, ite_true, abiRet, hrl,
      Sel.saveList_of_saves (conv_saves_abi (pl := pl) (k := k) (c := c) hab) hfn]
    cases farProg P <;> simp [abiOps, calls, ops, List.append_eq, List.length_append, Nat.add_comm,
      Nat.add_left_comm, Sel.calleeFn_eq hfn]
  retOff i pc g args d gf al hgf hal := by
    simp only [conv_k, conv_c, abiOps_argLd_far] at hal
    simp [conv, hab, hgf, hal, A64.seqSize_eq]
  saves := conv_saves_abi hab
  ok_call := (calls_laws₀ mb P pl hk).ok_call
  ok_ret := (calls_laws₀ mb P pl hk).ok_ret
  ok_pc := (calls_laws₀ mb P pl hk).ok_pc
  kill_call := (calls_laws₀ mb P pl hk).kill_call
  fnOk_ret := (calls_laws₀ mb P pl hk).fnOk_ret
  nArg_le := Nat.le_refl _
  argR_loc i _ := by show loc k (k + i) = creg i; rw [loc, ite_eq_right_iff.2 (by omega)]; simp
  sretR_shift _ := rfl
  sretR_ne h := by simp [abiOps] at h
  res := res_laws hk
  tmpA_ld := (calls_laws₀ mb P pl hk).tmpA_ld
  tmpA_ne := (calls_laws₀ mb P pl hk).tmpA_ne
  preg_st := (calls_laws₀ mb P pl hk).preg_st
  straight_ldF := (calls_laws₀ mb P pl hk).straight_ldF
  straight_addrF _ _ _ hr := straightC_all (A64.slotAddr_plain hr _)
  run_ldF := (calls_laws₀ mb P pl hk).run_ldF
  run_ldI := (calls_laws₀ mb P pl hk).run_ldI
  run_call {oracle lo N j' g cy gf ag p symTab ρ ρ' t} hc hag hent _ hpc hfa hokp hsp hgf hok hjN hR hwx hh ha _ := by
    simp only [conv_fw, conv_raW, conv_next] at hent hsp hjN ⊢
    obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hok
    have hWF := Sel.frameW_le k c gf.frame
    have hss : Sel.saveList (conv k c mb pl) P g = Sel.abiSaveList k P gf :=
      Sel.saveList_of_saves (conv_saves_abi hab) hgf
    have hb : ∀ x ∈ Sel.saveList (conv k c mb pl) P g, x < k ∧ x < Sel.frameW k c gf.frame :=
      fun x hx => save_bound hgf hx
    have hsav : ∀ x, (conv k c mb pl).saves P g x = true → x ∈ Sel.saveList (conv k c mb pl) P g :=
      fun x hx => Sel.mem_saveList.2 hx
    obtain ⟨ie, ecode, her, hee, hecode⟩ := hent
    simp only [abiOps_entry, abiOps_record hgf, Bool.not_not, abiEntry, conv_k, conv_c, conv_lra]
      at her ⊢
    obtain rfl := A64.resolveAt_ops_inv her
    generalize Sel.saveList (conv k c mb pl) P g = ss at hb hss hsav hee ⊢
    simp only [conv] at hjN hsp ⊢
    generalize hW : Sel.frameW k c gf.frame = W at hb hWF hsp hjN hee ⊢
    have hfw := A64.fw_gt W
    have hev := A64.fw_even W
    have htop := hR.top
    -- the transfer `bl g`
    obtain ⟨ins, code, hr, he, hcode⟩ := hc
    obtain ⟨i', rfl, h₁⟩ := A64.resolveAt_single hr
    obtain ⟨tg, imm, ht, rfl, hreach⟩ := A64.resolve_b h₁
    rw [hag] at ht; cases ht
    obtain ⟨eb, eb2, heb, -, rfl⟩ := Asm.encodeAll_cons_inv he
    have hpc' : t.regs.pc = p := hpc
    have ha' : t.regs.pc % 4 = 0 := ha
    have x6 : A64.exec (linux.trap oracle) (.b true imm) 4 t =
        some (State.goto t (t.regs.set 30 (t.regs.pc + 4)) ag) := by
      simp only [A64.exec, ha', ne_eq, not_true_eq_false, ite_false, ite_true]; rw [hpc', hreach]
    have st := A64.step_one (c := cy) hh heb
      (by rw [hpc']; exact (Sel.codeAt_append _ _ _ _ hcode).1) x6
    -- the entry
    obtain ⟨c₁, c₂, rfl, he₁, he₂⟩ := Sel.encodeAll_append _ _ _ hee
    obtain ⟨hc₁, hc₂⟩ := Sel.codeAt_append _ _ _ _ hecode
    obtain ⟨t₂, hrun2, hsp2, hpc2, hw2, hF2, hwx2, hl2, hR2, hra2, hrest2, hall2, hregs2⟩ :=
      A64.run_entry (oracle := oracle) (cy + 1) (leafRa pl gf) (F := W) (t := State.goto t (t.regs.set 30 (t.regs.pc + 4)) ag)
        (by unfold maxFrame at hsm ⊢; omega) (show fw W ≤ j' + fw W by omega) hjN hR (by simpa using hsp)
        hokp.2.1 (by have := hokp.2.2; omega) hh (by simpa using (show ag % 4 = 0 from hfa)) hwx he₁ (by simpa using hc₁)
    rw [Nat.add_sub_cancel] at hsp2 hra2 hrest2 hall2
    have h16 : t₂.regs.x 31 % 16 = 0 := by
      rw [hsp2]; exact A64.wa16 hokp.2.1 hokp.2.2 (by omega)
    obtain ⟨t₃, hr3, hw3, hx3, -, hR3, hF3, hl3, hv3, hq3⟩ := run_saveIs (oracle := oracle) (j := j') ss t₂
      (fun x hx => by have := hb x hx; omega) hsp2 h16 hR2 (by rw [hw2]; exact hh)
      (by rw [hpc2]; exact A64.aligned_add (show ag % 4 = 0 from hfa) (Nat.mul_mod_right 4 _))
    obtain ⟨hrun3, -, -, hpc3, hall3⟩ := Sel.run_straight (A := arch) (abi := linux) A64.laws
      (cy + (1 + (entryIs (leafRa pl gf) W).length)) hwx2 he₂
      (by show t₂.mem.CodeAt t₂.regs.pc c₂
          rw [hpc2, ← A64.encodeAll_length he₁]; exact Sel.codeAt_frame hwx hF2 _ _ hc₂)
      (straight_all (saveIs_plain ss)) hr3
    have hsp3 : t₃.regs.x 31 = Sel.wa lo j' := by rw [hx3 _ (by decide)]; exact hsp2
    have L := ((Sel.Leg.one st ⟨j' + fw W, by omega, hjN, hsp⟩
        ⟨j' + fw W, by omega, hjN, by simpa using hsp⟩).trans
      (⟨hrun2, hall2.mono fun x hx => hx.elim (fun h => ⟨j' + fw W, by omega, hjN, h⟩)
          (fun h => ⟨j', Nat.le_refl _, by omega, h⟩)⟩ :
        Sel.Leg (A := arch) linux oracle (Sel.SpFrom lo N j') _ (cy + 1) (entryIs (leafRa pl gf) W).length t₂)).trans
      (⟨hrun3, hall3.mono fun x hx => ⟨j', Nat.le_refl _, by omega, hx.trans hsp2⟩⟩ :
        Sel.Leg (A := arch) linux oracle (Sel.SpFrom lo N j') t₂ (cy + (1 + (entryIs (leafRa pl gf) W).length)) _ t₃)
    have hgreg2 : ∀ r : Reg, r ≠ 30 → r ≠ 31 → r ≠ 15 → t₂.regs.getZ r = t.regs.getZ r :=
      fun r h30 h31 h15 => by
        simp only [Regs.getZ, hregs2 r h31 h15]; simp [show ¬ r = 30#5 from h30, show ¬ r = 31#5 from h31]
    have hgreg : ∀ r : Reg, r ≠ 30 → r ≠ 31 → r ≠ 15 → t₃.regs.getZ r = t.regs.getZ r :=
      fun r h30 h31 h15 => by
        rw [← hgreg2 r h30 h31 h15]; simp only [Regs.getZ, hx3 r h15]
    refine ⟨t₃, by simpa [abiEntry, ops, Nat.add_assoc] using L, ?_, hsp3, ?_, fun x hx => ?_,
      by rw [hw3, hw2]; rfl, hF2.trans hF3, hl2.trans hl3, hR3, fun q hq hout => ?_, fun y hy => ?_,
      trivial⟩
    · show t₃.regs.pc = ag + UInt64.ofNat (Asm.seqSize arch (abiEntry (leafRa pl gf) W ss))
      have hpc3' : t₃.regs.pc = t₂.regs.pc + UInt64.ofNat c₂.length := hpc3
      rw [hpc3', hpc2, A64.encodeAll_length he₂, abiEntry, A64.seqSize_si]
      simp only [ops, List.length_map, List.length_append, Nat.mul_add, UInt64.ofNat_add, UInt64.add_assoc]
      rfl
    · cases hL : leafRa pl gf
      · rw [if_neg (by simp)]
        show Sel.word t₃.mem lo (j' + W) = p + UInt64.ofNat (Asm.seqSize arch [_])
        rw [hq3 _ (by omega) (fun x hx => by have := hb x hx; omega), hra2 hL, A64.seqSize_eq]
        simp [hpc']
      · have hkr : pl.keepsRa = true := by simp only [leafRa, Bool.and_eq_true] at hL; exact hL.1
        rw [if_pos rfl]
        show (if pl.keepsRa then t₃.regs.x 30 else 0) = p + UInt64.ofNat (Asm.seqSize arch [_])
        rw [if_pos hkr, hx3 30 (by decide), hregs2 30 (by decide) (by decide), A64.seqSize_eq]
        simp [hpc']
    · have hx' := hsav x hx
      obtain ⟨hxk, -⟩ := hb x hx'
      show Sel.word t₃.mem lo (j' + x) = t.regs.getZ (loc k x)
      rw [loc_of_lt hxk, hv3 x hx', hgreg2 _ (preg_ne (by omega) (Or.inr (by decide)))
        (preg_ne (by omega) (Or.inr (by decide))) (preg_ne (by omega) (Or.inl (by decide)))]
    · rw [hq3 q hq (fun x hx => by have := hb x hx; omega), hrest2 q hq (by omega)]; rfl
    · show t₃.regs.getZ (loc k y) = t.regs.getZ (loc k y)
      exact hgreg _ (loc_ne hk hy (by decide)) (loc_ne31 hk hy) (loc_ne hk hy (by decide))
  tail_ne _ _ _ := by simp [abiOps, abiTail, tailIs]
  run_tail {oracle lo N j g cy ra fn code t a} hg hok hsp hokj hjN hra he hc hwx hR hh ha hpcok := by
    obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hok
    have hb : ∀ x ∈ Sel.saveList (conv k c mb pl) P g, x < k ∧ x < Sel.frameW k c fn.frame :=
      fun x hx => save_bound hg hx
    have hWF := Sel.frameW_le k c fn.frame
    have hfw := A64.fw_gt (Sel.frameW k c fn.frame)
    simp only [conv] at hjN
    have hsp' : t.regs.x 31 = Sel.wa lo j := hsp
    have h16 : t.regs.x 31 % 16 = 0 := by
      rw [hsp']; exact A64.wa16 hokj.2.1 hokj.2.2 (by have := hR.top; omega)
    simp only [abiOps_tail, abiOps_record hg, Bool.not_not, abiTail, conv_k, conv_c] at he ⊢
    obtain ⟨c₁, c₂, rfl, he₁, he₂⟩ := Sel.encodeAll_append _ _ _ he
    obtain ⟨hc₁, hc₂⟩ := Sel.codeAt_append _ _ _ _ hc
    obtain ⟨t₁, hr1, hm1, hw1, ha1, ho1, hv1⟩ := run_restoreIs (oracle := oracle) (j := j)
      (Sel.saveList (conv k c mb pl) P g) t (fun x hx => by have := hb x hx; omega) hsp' h16 hR hh ha
    obtain ⟨hrun1, -, -, hpc1, hall1⟩ := Sel.run_straight (A := arch) (abi := linux) A64.laws cy hwx he₁
      hc₁ (straight_all (restoreIs_plain fun x hx => by have := hb x hx; omega)) hr1
    have hsp1 : t₁.regs.x 31 = Sel.wa lo j :=
      (ho1 31 fun x hx => (preg_ne (by have := hb x hx; omega) (Or.inr (by decide))).symm).trans hsp'
    obtain ⟨t₂, L₂, hpc2, hsp2, hm2, hw2, hres2, hreg2, -⟩ :=
      (calls_laws₀ mb P pl hk).run_tail (oracle := oracle)
      (cy := cy + (restoreIs (Sel.saveList (conv k c mb pl) P g)).length) (fn := fn) (a := a) hok hsp1 hokj (by simpa [conv] using hjN)
      (by
        have h30 : t₁.regs.x 30 = t.regs.x 30 :=
          ho1 30 fun x hx => (preg_ne (by have := hb x hx; omega) (Or.inr (by decide))).symm
        simp only [conv] at hra ⊢; rw [hm1, h30]; exact hra) he₂
      (by have hpc1' : t₁.regs.pc = t.regs.pc + UInt64.ofNat c₁.length := hpc1
          show t₁.mem.CodeAt t₁.regs.pc c₂; rw [hpc1', hm1]; exact hc₂)
      (by rw [hm1]; exact hwx) (by rw [hm1]; exact hR) (by rw [hw1]; exact hh) ha1 hpcok
    replace L₂ : Sel.Leg (A := arch) linux oracle (Sel.SpFrom lo N j) t₁ (cy + (restoreIs
        (Sel.saveList (conv k c mb pl) P g)).length) (tailIs (leafRa pl fn) (Sel.frameW k c fn.frame)).length
          t₂ := L₂
    refine ⟨t₂, by simpa using (⟨hrun1, hall1.mono fun x hx => ⟨j, Nat.le_refl _, by omega,
        hx.trans hsp'⟩⟩ : Sel.Leg (A := arch) linux oracle (Sel.SpFrom lo N j) t cy _ t₁).trans L₂,
      hpc2, by simpa [conv] using hsp2, by rw [hm2, hm1], by rw [hw2, hw1], fun i hi => ?_,
      fun y hy => ?_, trivial, fun _ _ => trivial⟩
    · have hi' : i < 14 := hi
      show Regs.getZ _ (BitVec.ofNat 5 i) = Regs.getZ _ (BitVec.ofNat 5 i)
      rw [show Regs.getZ t₂.regs (BitVec.ofNat 5 i) = Regs.getZ t₁.regs (BitVec.ofNat 5 i) from hres2 i hi]
      simp only [Regs.getZ]
      rw [ho1 _ fun x hx => (preg_ne (by have := hb x hx; omega)
        (Or.inl (by rw [A64.reg_toNat (by omega)]; omega))).symm]
    · show t₂.regs.getZ (loc k y) = if (conv k c mb pl).saves P g y then _ else t.regs.getZ (loc k y)
      rw [show t₂.regs.getZ (loc k y) = t₁.regs.getZ (loc k y) from hreg2 y hy]
      replace hy : y < k := hy
      have hp31 : preg y ≠ 31 := preg_ne (by omega) (Or.inr (by decide))
      rw [loc_of_lt hy]
      simp only [Regs.getZ, hp31, ↓reduceIte]
      by_cases hs : (conv k c mb pl).saves P g y = true
      · simp only [hs, ↓reduceIte]; exact hv1 y (Sel.mem_saveList.2 hs)
      · rw [ite_eq_right_iff.2 (fun h => absurd h hs)]
        refine ho1 _ fun x hx he => ?_
        have hyx : y = x := preg_inj (by omega) (by have := hb x hx; omega) he
        subst hyx
        exact hs (Sel.mem_saveList.1 hx)

end Laws

/-! ## The cases -/

section Cases
variable {k c : Nat} {mb : Sel.Flags} {pl : Plat} {P : Lin.Prog} {A : Asm.Prog arch} {symTab : String → Option UInt64}
  {lo N : Nat}

/-- The cases of the simulation proof for the register selector at the convention `conv k c`, for a
platform whose system-call code is lawful. -/
theorem casesP (hk : k ≤ 10 ∧ c ≤ 14) (hpl : PlatOk pl) (hsel : select k c P mb pl = .ok A) (hwf : P.Wf)
    (hB : P.stackBytes (conv k c mb pl).frameModel ≤ 8 * N) :
    Sel.Cases (A := arch) linux (conv k c mb pl) P A symTab lo N (Live.flex P) ((counts k c mb (Live.of P) pl).ins P)
      (selector k c mb (Live.of P) pl (Sel.fnSym P.main) P) where
  mov := ((Sel.Ops.sim_mov (selOps_laws (lvo := Live.of P) hk) A64.asm_laws A64.laws (select_ok hsel) hwf).at _).of_eq
    fun _ _ _ _ ⟨_, _, h⟩ => by rcases h with rfl | ⟨rfl, rfl⟩ <;> rfl
  bin := ((Sel.Ops.sim_bin (selOps_laws (lvo := Live.of P) hk) A64.asm_laws A64.laws (select_ok hsel) hwf
    (clob_of_select hsel)).stepAt).of_eq
    fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  load := ((Sel.Ops.sim_load (selOps_laws (lvo := Live.of P) hk) (selOps_memLaws (lvo := Live.of P) hk)
    A64.asm_laws A64.laws (select_ok hsel) hwf).step.at _).of_eq
    fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  store := ((Sel.Ops.sim_store (selOps_laws (lvo := Live.of P) hk) (selOps_memLaws (lvo := Live.of P) hk)
    A64.asm_laws A64.laws (select_ok hsel) hwf).step.at _).of_eq
    fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  jmp := (brOps_laws (lvo := Live.of P)).sim_jmp (selOps_laws (lvo := Live.of P) hk) A64.asm_laws
    A64.laws (select_ok hsel) hwf _
  jz := simJz (lvo := Live.of P) hsel hwf
  jcmp := (brOps_laws (lvo := Live.of P)).sim_jcmp (selOps_laws (lvo := Live.of P) hk) A64.asm_laws
    A64.laws (select_ok hsel) hwf _
  call := by
    cases ha : mb.abi
    · exact (calls_laws hk ha).sim_call (selOps_laws (lvo := Live.of P) hk)
        (selOps_ext (lvo := Live.of P) hk hpl) A64.asm_laws A64.laws (select_ok hsel) hwf hB
    · have h := abiArgs_of_select hsel ha
      simp only [abiArgs, Bool.and_eq_true] at h
      exact (abiOps_laws hk ha).sim_call (selOps_laws (lvo := Live.of P) hk)
        (selOps_ext (lvo := Live.of P) hk hpl) A64.asm_laws A64.laws (select_ok hsel) hwf hB h.1
        (Sel.AbiOps.argsCover_of h.2)
  ret := by
    cases ha : mb.abi
    · exact (calls_laws hk ha).sim_ret (selOps_laws (lvo := Live.of P) hk)
        (selOps_ext (lvo := Live.of P) hk hpl) A64.asm_laws A64.laws (select_ok hsel) hwf (clob_of_select hsel)
    · exact (abiOps_laws hk ha).sim_ret (selOps_laws (lvo := Live.of P) hk)
        (selOps_ext (lvo := Live.of P) hk hpl) A64.asm_laws A64.laws (select_ok hsel) hwf (clob_of_select hsel)
  exit := ((Sel.Ops.sim_exit (selOps_laws (lvo := Live.of P) hk) (selOps_ext (lvo := Live.of P) hk hpl) A64.asm_laws A64.laws (select_ok hsel) hwf).step.at
    _).of_eq fun _ _ _ _ ⟨_, _, h⟩ => by subst h; rfl
  write := ((Sel.Ops.sim_write (selOps_laws (lvo := Live.of P) hk) (selOps_ext (lvo := Live.of P) hk hpl) A64.asm_laws A64.laws (select_ok hsel) hwf
    (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, _, h⟩ => by subst h; rfl
  writeMem := ((Sel.Ops.sim_writeMem (selOps_laws (lvo := Live.of P) hk) (selOps_ext (lvo := Live.of P) hk hpl) A64.asm_laws A64.laws (select_ok hsel)
    hwf (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  read := ((Sel.Ops.sim_read (selOps_laws (lvo := Live.of P) hk) (selOps_ext (lvo := Live.of P) hk hpl) A64.asm_laws A64.laws (select_ok hsel) hwf
    (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, h⟩ => by subst h; rfl
  readMem := ((Sel.Ops.sim_readMem (selOps_laws (lvo := Live.of P) hk) (selOps_ext (lvo := Live.of P) hk hpl) A64.asm_laws A64.laws (select_ok hsel)
    hwf (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  tick _ _ _ _ := ⟨by simp [counts, instrs, selInstr], fun _ _ _ _ h => by
    simp only [selector, selInstr] at h; cases h; rfl⟩
  ext _ _ _ _ _ _ _ _ _ h := selInstr_ext h

/-- The cases of the simulation proof for the register selector on Linux. -/
theorem cases (hk : k ≤ 10 ∧ c ≤ 14) (hsel : select k c P mb = .ok A) (hwf : P.Wf)
    (hB : P.stackBytes (conv k c mb).frameModel ≤ 8 * N) :
    Sel.Cases (A := arch) linux (conv k c mb) P A symTab lo N (Live.flex P) ((counts k c mb (Live.of P)).ins P)
      (selector k c mb (Live.of P) {} (Sel.fnSym P.main) P) :=
  casesP hk platOk_linux hsel hwf hB

end Cases

end Millipede.RegAlloc.A64Reg
