module

public import Millipede.Target.RV64.CallLaws
public import Millipede.Target.SelAbi

@[expose] public section

/-!
# RV64's call operations under the standard convention

Under the option `Sel.Flags.abi` the RV64 selector builds calls, returns and entries from
`abiOps`, and this module proves their laws, `abiOps_laws`, so that the shared proofs of `call` and
`ret` under the standard convention hold of the selected code. A callee's entry runs
`addi sp, sp, -fsize W; sd ra, 8W(sp)` and stores each preserved register of its save set into its
save word, and its return loads them back before the reload of `ra`, the release of the frame and
the return.
-/

namespace Millipede.RV64.Select

open Flat (Operand)
open Millipede.RegAlloc

set_option allowUnsafeReducibility true in
attribute [local reducible] RV64.isa RV64.W Asm.wordArch

theorem loc_of_lt {k x : Nat} (hx : x < k) : loc k x = preg x := by simp [loc, hx]

theorem straight_plain {oracle : Oracle} {i : Instr} (hp : Plain i) : Sel.Straight (A := arch) linux oracle i :=
  straight_basic hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1

/-! ## Save and restore sequences -/

/-- The stores of the preserved registers of `ss` into their words of the frame at stack word `j`
set each of those words and keep every register and every other word. -/
theorem run_saveIs {oracle : Oracle} {lo N j : Nat} :
    ∀ (ss : List Nat) (t : State), (∀ x ∈ ss, x < 256 ∧ j + x < N) →
    t.regs.x Reg.sp = Sel.wa lo j → Sel.Region t.mem lo N →
    t.world.halted = false → t.regs.pc % 4 = 0 →
    ∃ t', Sel.runIs (A := arch) linux oracle (saveIs ss) t = some t' ∧ t'.world = t.world ∧
      (∀ q, t'.regs.get q = t.regs.get q) ∧ t'.regs.pc % 4 = 0 ∧
      Sel.Region t'.mem lo N ∧ Memory.Frame t.mem t'.mem ∧ Sel.LowSame lo t.mem t'.mem ∧
      (∀ x ∈ ss, Sel.word t'.mem lo (j + x) = t.regs.get (preg x)) ∧
      ∀ q, q < N → (∀ x ∈ ss, q ≠ j + x) → Sel.word t'.mem lo q = Sel.word t.mem lo q
  | [], t, _, _, hR, _, ha => ⟨t, rfl, rfl, fun _ => rfl, ha, hR, Memory.Frame.refl _,
      Sel.LowSame.refl _ _, by simp, fun _ _ _ => rfl⟩
  | x :: ss, t, hb, hsp, hR, hh, ha => by
    obtain ⟨hx, hxN⟩ := hb x List.mem_cons_self
    obtain ⟨mem', hw, hR', hF', hv, hrest⟩ := Sel.writeWord_wa hR hxN (t.regs.get (preg x))
    obtain ⟨t₁, r1, hm1, hw1, ha1, hg1⟩ := run_sdw (oracle := oracle) (r := preg x) (b := Reg.sp) (x := x) hx hh ha
      (by rw [← x_sp, hsp, wa_off]; exact hw)
    have hsp1 : t₁.regs.x Reg.sp = Sel.wa lo j := (x_sp _).trans ((hg1 _).trans hsp)
    obtain ⟨t', hr, hw', hg', ha', hR'', hF, hl, hv', hq⟩ := run_saveIs ss t₁
      (fun y hy => hb y (List.mem_cons_of_mem _ hy)) hsp1 (by rw [hm1]; exact hR')
      (by rw [hw1]; exact hh) ha1
    refine ⟨t', ?_, hw'.trans hw1, fun q => (hg' q).trans (hg1 q), ha', hR'',
      hF'.trans (hm1 ▸ hF), (Sel.writeWord_wa_low hR hxN hw).trans (hm1 ▸ hl), fun y hy => ?_,
      fun q hq' hne => ?_⟩
    · show Sel.runIs (A := arch) linux oracle ([sdw (preg x) Reg.sp x] ++ saveIs ss) t = some t'
      exact (Sel.runIs_append (A := arch) (abi := linux) oracle [_] _ t).trans
        ((congrArg (fun o => Option.bind o _) r1).trans hr)
    · by_cases hm : y ∈ ss
      · rw [hv' y hm, hg1]
      · obtain rfl : y = x := by simpa [hm] using hy
        rw [hq _ (by omega) (fun z hz he => hm (by rwa [show y = z by omega])), hm1, hv]
    · rw [hq q hq' (fun z hz => hne z (List.mem_cons_of_mem _ hz)), hm1,
        hrest q hq' (hne x List.mem_cons_self)]

/-- The loads of the preserved registers of `ss` from their words of the frame at stack word `j`
set each of those registers and keep memory and every other register. -/
theorem run_restoreIs {oracle : Oracle} {k c lo N j : Nat} (hk : k ≤ 12 ∧ c ≤ 10) :
    ∀ (ss : List Nat) (t : State), (∀ x ∈ ss, x < k ∧ x < 256 ∧ j + x < N) →
    t.regs.x Reg.sp = Sel.wa lo j → Sel.Region t.mem lo N →
    t.world.halted = false → t.regs.pc % 4 = 0 →
    ∃ t', Sel.runIs (A := arch) linux oracle (restoreIs ss) t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.pc % 4 = 0 ∧
      (∀ q, (∀ x ∈ ss, q ≠ preg x) → t'.regs.get q = t.regs.get q) ∧
      ∀ x ∈ ss, t'.regs.get (preg x) = Sel.word t.mem lo (j + x)
  | [], t, _, _, _, _, ha => ⟨t, rfl, rfl, rfl, ha, fun _ _ => rfl, by simp⟩
  | x :: ss, t, hb, hsp, hR, hh, ha => by
    obtain ⟨hxk, hx, hxN⟩ := hb x List.mem_cons_self
    have hl : loc k x = preg x := loc_of_lt hxk
    obtain ⟨t₁, r1, hm1, hw1, ha1, hv1, hg1⟩ := run_ldw (oracle := oracle) (r := preg x) (b := Reg.sp) (x := x)
      (hl ▸ loc_ne0 hk (by omega)) hx hh ha
      (by rw [← x_sp, hsp, wa_off]; exact Sel.readWord_wa hR hxN)
    have hsp1 : t₁.regs.x Reg.sp = Sel.wa lo j :=
      (x_sp _).trans ((hg1 _ (hl ▸ loc_nesp hk (by omega)).symm).trans hsp)
    obtain ⟨t', hr, hm, hw, ha', ho, hv⟩ := run_restoreIs hk ss t₁
      (fun y hy => hb y (List.mem_cons_of_mem _ hy)) hsp1 (by rw [hm1]; exact hR)
      (by rw [hw1]; exact hh) ha1
    refine ⟨t', ?_, hm.trans hm1, hw.trans hw1, ha', fun q hq => ?_, fun y hy => ?_⟩
    · show Sel.runIs (A := arch) linux oracle ([ldw (preg x) Reg.sp x] ++ restoreIs ss) t = some t'
      exact (Sel.runIs_append (A := arch) (abi := linux) oracle [_] _ t).trans
        ((congrArg (fun o => Option.bind o _) r1).trans hr)
    · rw [ho q fun z hz => hq z (List.mem_cons_of_mem _ hz), hg1 q (hq x List.mem_cons_self)]
    · by_cases hy' : y ∈ ss
      · rw [hv y hy', hm1]
      · obtain rfl : y = x := by simpa [hy'] using hy
        rw [ho _ fun z hz he => hy' ?_, hv1]
        have hzk := (hb z (List.mem_cons_of_mem _ hz)).1
        rw [← hl, ← loc_of_lt hzk] at he
        rw [loc_inj hk (by omega) (by omega) he]; exact hz

/-! ## The laws -/

section Laws
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog}

/-- RV64's call laws without the standard convention, at the flags `mb` with the convention
turned off. Every law that does not mention the call and return blocks is shared. -/
theorem calls_laws₀ (mb : Sel.Flags) (P : Lin.Prog) (hk : k ≤ 12 ∧ c ≤ 10) :
    (calls k c mb).Laws linux (conv k c { mb with abi := false })
      (selector k c { mb with abi := false } (Live.of P) (farOf k c P { mb with abi := false }) P) P
      ((counts k c { mb with abi := false } (Live.of P) (farOf k c P { mb with abi := false })).ins P) :=
  calls_laws (mb := { mb with abi := false }) hk rfl

theorem conv_saves_abi (ha : mb.abi = true) :
    (conv k c mb).saves = Sel.abiSaves (conv k c mb).k := by
  funext P g x; simp [conv, ha]

/-- The saved locations of `g` are preserved locations below its frame of `W` words. -/
theorem save_bound {g : Nat} {fn : Lin.Fn} (hg : P.funs[g]? = some fn) {x : Nat}
    (hx : x ∈ Sel.saveList (conv k c mb) P g) : x < k ∧ x < Sel.frameW k c fn.frame := by
  have h : x < min k (Sel.calleeFrame P g) := (conv k c mb).saves_lt P g x (Sel.mem_saveList.1 hx)
  rw [Sel.calleeFrame_eq hg] at h
  exact ⟨by omega, Sel.save_lt_frameW h⟩

@[simp] theorem abiOps_entry (r : Bool) (W : Nat) (ss : List Nat) :
    (abiOps k c mb).entry r W ss = abiEntry (!r) W ss := rfl
@[simp] theorem abiOps_tail (r : Bool) (W : Nat) (ss : List Nat) :
    (abiOps k c mb).tail r W ss = abiTail (!r) W ss := rfl
theorem abiOps_record {g : Nat} {fn : Lin.Fn} (h : P.funs[g]? = some fn) :
    (abiOps k c mb).record P g = !leafRa fn := by
  simp [abiOps, Sel.calleeFn_eq h]

theorem entryIs_length (L : Bool) (W : Nat) : (entryIs L W).length = if L then 1 else 2 := by
  cases L <;> rfl

theorem abiEntry_length (L : Bool) (W : Nat) (ss : List Nat) :
    (abiEntry L W ss).length = (entryIs L W).length + ss.length := by
  simp [abiEntry, ops, saveIs]

theorem plain_saveIs (ss : List Nat) : ∀ i ∈ saveIs ss, Plain i := by
  intro i hi; obtain ⟨x, -, rfl⟩ := List.mem_map.1 hi; exact plain_sdw ..

theorem plain_restoreIs (hk : k ≤ 12 ∧ c ≤ 10) {ss : List Nat} (h : ∀ x ∈ ss, x < k) :
    ∀ i ∈ restoreIs ss, Plain i := by
  intro i hi; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
  rw [plain_ldw, ← loc_of_lt (h x hx)]; exact loc_wr hk (by have := h x hx; omega)

/-- RV64's call operations under the standard convention satisfy its laws. -/
theorem abiOps_laws (hk : k ≤ 12 ∧ c ≤ 10) (hab : mb.abi = true) :
    (abiOps k c mb).Laws linux (conv k c mb)
      (selector k c mb (Live.of P) (farOf k c P mb) P) P
      ((counts k c mb (Live.of P) (farOf k c P mb)).ins P) where
  sel_call _ _ _ _ _ _ := by simp [selector, selInstr, hab]
  sel_ret _ _ fn hfn := by
    simp only [selector, selInstr, hab, ite_true, abiRet, Sel.AbiOps.retBlock,
      Sel.saveList_of_saves (conv_saves_abi hab) hfn, conv_k, conv_c, abiOps_tail, abiOps_record hfn,
      Bool.not_not]
    cases (abiOps k c mb).retLd k c fn.ret <;> rfl
  sel_entry g fn hg := by
    rw [Sel.saveList_of_saves (conv_saves_abi (k := k) (c := c) hab) hg]
    simp only [selector, hab, ite_true, abiOps_entry, abiOps_record hg, Bool.not_not]; rfl
  fw_lt_next _ := fw_gt _
  cnt_call i pc fn g args d gf al hgf hal := by
    simp only [conv_k, conv_c] at hal ⊢
    have h1 := Sel.abiSaveList_length_le k P gf
    have h2 : (entryIs (leafRa gf) (Sel.frameW k c gf.frame)).length ≤ entryLen := by
      rw [entryIs_length]; split <;> simp [entryLen]
    rw [Sel.saveList_of_saves (conv_saves_abi (k := k) (c := c) hab) hgf, abiOps_entry,
      abiOps_record hgf, Bool.not_not, abiEntry_length]
    simp [counts, instrs, hab, hgf, hal]
    omega
  cnt_ret i pc fn rl d hfn hrl := by
    simp only [conv_k, conv_c] at hrl ⊢
    simp only [counts, instrs, hab, ite_true, abiRet, hrl,
      Sel.saveList_of_saves (conv_saves_abi (k := k) (c := c) hab) hfn]
    simp [abiOps, ops, Sel.calleeFn_eq hfn]
  retOff i pc g args d gf al hgf hal := by
    simp only [conv_k, conv_c] at hal
    simp [conv, hab, hgf, hal, seqSize_eq]
  saves := conv_saves_abi hab
  ok_call := (calls_laws₀ mb P hk).ok_call
  ok_ret := (calls_laws₀ mb P hk).ok_ret
  ok_pc := (calls_laws₀ mb P hk).ok_pc
  kill_call := (calls_laws₀ mb P hk).kill_call
  fnOk_ret := (calls_laws₀ mb P hk).fnOk_ret
  nArg_le := Nat.le_refl _
  argR_loc i _ := by show loc k (k + i) = creg i; rw [loc, ite_eq_right (by omega)]; simp
  sretR_shift _ := rfl
  sretR_ne h := by simp [abiOps] at h
  res := res_laws hk
  tmpA_ld := (calls_laws₀ mb P hk).tmpA_ld
  tmpA_ne := (calls_laws₀ mb P hk).tmpA_ne
  preg_st _ _ := trivial
  straight_ldF := (calls_laws₀ mb P hk).straight_ldF
  straight_addrF _ _ _ hr := straight1 ((plain_addi ..).2 hr.2.1)
  run_ldF := (calls_laws₀ mb P hk).run_ldF
  run_ldI := (calls_laws₀ mb P hk).run_ldI
  run_call {oracle lo N j' g cy gf ag p symTab ρ ρ' t} hc hag hent _ hpc hfa hokp hsp hgf hok hjN hR hwx hh ha _ := by
    simp only [conv_fw, conv_raW, conv_next] at hent hsp hjN ⊢
    have hsm := (fnOk_iff.1 hok).1.1
    have hWF := Sel.frameW_le k c gf.frame
    have hb : ∀ x ∈ Sel.saveList (conv k c mb) P g, x < k ∧ x < Sel.frameW k c gf.frame :=
      fun x hx => save_bound hgf hx
    have hsav : ∀ x, (conv k c mb).saves P g x = true → x ∈ Sel.saveList (conv k c mb) P g :=
      fun x hx => Sel.mem_saveList.2 hx
    obtain ⟨ie, ecode, her, hee, hecode⟩ := hent
    simp only [abiOps_entry, abiOps_record hgf, Bool.not_not, abiEntry, conv_k, conv_c]
      at her ⊢
    generalize hL : leafRa gf = Lf at her ⊢
    obtain rfl := resolveAt_ops_inv her
    generalize Sel.saveList (conv k c mb) P g = ss at hb hsav hee ⊢
    simp only [conv] at hjN hsp ⊢
    generalize hW : Sel.frameW k c gf.frame = W at hb hWF hsp hjN hee ⊢
    have hfw := fw_gt W
    have htop := hR.top
    have hW' : W < maxFrame := by omega
    have hpc' : t.regs.pc = p := hpc
    have hsp' : t.regs.x Reg.sp = Sel.wa lo (j' + fw W) := hsp
    have hag4 : ag % 4 = 0 := hfa
    -- the transfer `jal ra, g`
    obtain ⟨t₁, L₁, hpc1, hra1, hm1, hw1, hg1⟩ := run_xferT (k := k) (c := c) (mb := mb) (oracle := oracle)
      (cy := cy) (N := N) hsp' hc hag hpc' hjN hh ha
    -- the entry
    obtain ⟨c₁, c₂, rfl, he₁, he₂⟩ := Sel.encodeAll_append _ _ _ hee
    obtain ⟨hc₁, hc₂⟩ := Sel.codeAt_append _ _ _ _ hecode
    have hsp1 : t₁.regs.x Reg.sp = Sel.wa lo (j' + fw W) :=
      (x_sp _).trans ((hg1 _ (by decide)).trans ((x_sp _).symm.trans hsp'))
    obtain ⟨t₂, L₂, hpc2, hsp2, hra2, hw2, hF2, hl2, hR2, hrest2, hg2⟩ := run_entryT (oracle := oracle)
      (cy := cy + 1) (N := N) (ρ := ρ') Lf hra1 hsp1 hW'
      ⟨entryIs Lf W, c₁, resolveAt_ops _ _, he₁, by rw [hm1]; exact hc₁⟩ hpc1 hag4 hjN
      (by rw [hm1]; exact hR) (by rw [hw1]; exact hh)
    have hwx2 : t₂.mem.WxorX := hF2.wxorx (by rw [hm1]; exact hwx)
    obtain ⟨t₃, hr3, hw3, hg3, -, hR3, hF3, hl3, hv3, hq3⟩ := run_saveIs (oracle := oracle) (j := j') ss t₂
      (fun x hx => by have := hb x hx; unfold maxFrame at hW'; omega) hsp2 hR2
      (by rw [hw2, hw1]; exact hh) (by rw [hpc2]; exact aligned_add hag4 (by omega))
    have hc₁l : c₁.length = 4 * (entryIs Lf W).length := encodeAll_length he₁
    obtain ⟨hrun3, -, -, hpc3, hall3⟩ := Sel.run_straight (A := arch) (abi := linux) laws
      (cy + (1 + (entryIs Lf W).length)) hwx2 he₂
      (by show t₂.mem.CodeAt t₂.regs.pc c₂
          rw [hpc2, ← hc₁l]
          exact Sel.codeAt_frame (by rw [hm1]; exact hwx) hF2 _ _ (by rw [hm1]; exact hc₂))
      (fun i hi => straight_plain (plain_saveIs ss i hi)) hr3
    have hsp3 : t₃.regs.x Reg.sp = Sel.wa lo j' :=
      (x_sp _).trans ((hg3 _).trans ((x_sp _).symm.trans hsp2))
    have L := (L₁.trans L₂).trans
      (⟨hrun3, hall3.mono fun x hx => ⟨j', Nat.le_refl _, by omega, hx.trans hsp2⟩⟩ :
        Sel.Leg (A := arch) linux oracle (Sel.SpFrom lo N j') t₂ (cy + (1 + (entryIs Lf W).length)) _ t₃)
    have hgreg : ∀ q, q ≠ Reg.sp → q ≠ Reg.ra → t₃.regs.get q = t.regs.get q := fun q h1 h2 => by
      rw [hg3, hg2 q h1, hg1 q h2]
    have hlen : (ops (entryIs Lf W ++ saveIs ss)).length = (entryIs Lf W).length + (saveIs ss).length := by
      simp [ops]
    refine ⟨t₃, by rw [hlen, ← Nat.add_assoc]; exact L, ?_, hsp3, ?_, fun x hx => ?_,
      by rw [hw3, hw2, hw1], by rw [← hm1]; exact hF2.trans hF3, by rw [← hm1]; exact hl2.trans hl3,
      hR3, fun q hq hout => ?_, fun y hy => ?_, trivial⟩
    · have hpc3' : t₃.regs.pc = t₂.regs.pc + UInt64.ofNat c₂.length := hpc3
      show t₃.regs.pc = ag + UInt64.ofNat (Asm.seqSize arch (ops (entryIs Lf W ++ saveIs ss)))
      rw [hpc3', hpc2, encodeAll_length he₂, seqSize_eq, hlen, Nat.mul_add, UInt64.ofNat_add,
        UInt64.add_assoc]
    · rw [hL]
      cases Lf
      · show Sel.word t₃.mem lo (j' + W) = p + UInt64.ofNat (Asm.seqSize arch [_])
        rw [hq3 _ (by omega) (fun x hx => by have := hb x hx; omega), hra2 rfl, seqSize_eq]
        rfl
      · show t₃.regs.get Reg.ra = p + UInt64.ofNat (Asm.seqSize arch [_])
        rw [hg3, hg2 _ (by decide), seqSize_eq]
        exact hra1
    · have hx' := hsav x hx
      obtain ⟨hxk, -⟩ := hb x hx'
      show Sel.word t₃.mem lo (j' + x) = t.regs.get (loc k x)
      rw [hv3 x hx', ← loc_of_lt hxk, hg2 _ (loc_nesp hk (by omega)),
        hg1 _ (loc_ne hk (by omega) (show Free Reg.ra by decide))]
    · rw [hq3 q hq (fun x hx => by have := hb x hx; omega), hrest2 q hq (by omega), hm1]
    · show t₃.regs.get (loc k y) = t.regs.get (loc k y)
      exact hgreg _ (loc_nesp hk hy) (loc_ne hk hy (show Free Reg.ra by decide))
  tail_ne r _ _ := by cases r <;> simp [abiOps, abiTail, tailIs]
  run_tail {oracle lo N j g cy ra fn code t a} hg hok hsp hokj hjN hra he hc hwx hR hh ha hpcok := by
    have hsm := (fnOk_iff.1 hok).1.1
    have hb : ∀ x ∈ Sel.saveList (conv k c mb) P g, x < k ∧ x < Sel.frameW k c fn.frame :=
      fun x hx => save_bound hg hx
    have hWF := Sel.frameW_le k c fn.frame
    have hW : Sel.frameW k c fn.frame < maxFrame := by omega
    have hfw := fw_gt (Sel.frameW k c fn.frame)
    have htop := hR.top
    simp only [conv] at hjN hra
    have hsp' : t.regs.x Reg.sp = Sel.wa lo j := hsp
    have ha' : t.regs.pc % 4 = 0 := ha
    have hal : ra % 4 = 0 := hpcok { t with regs := { t.regs with pc := ra } } rfl
    simp only [abiOps_tail, abiOps_record hg, Bool.not_not, abiTail, conv_k] at he hra ⊢
    obtain ⟨c₁, c₂, rfl, he₁, he₂⟩ := Sel.encodeAll_append _ _ _ he
    obtain ⟨hc₁, hc₂⟩ := Sel.codeAt_append _ _ _ _ hc
    obtain ⟨t₁, hr1, hm1, hw1, ha1, ho1, hv1⟩ := run_restoreIs (oracle := oracle) (j := j) hk
      (Sel.saveList (conv k c mb) P g) t
      (fun x hx => by have := hb x hx; unfold maxFrame at hW; omega) hsp' hR hh ha'
    obtain ⟨hrun1, -, -, hpc1, hall1⟩ := Sel.run_straight (A := arch) (abi := linux) laws cy hwx he₁
      hc₁ (fun i hi => straight_plain (plain_restoreIs hk (fun x hx => (hb x hx).1) i hi)) hr1
    have hne : ∀ q, q.toNat < 8 → ∀ x ∈ Sel.saveList (conv k c mb) P g, q ≠ preg x :=
      fun q hq x hx he => by
        have hxk := (hb x hx).1
        exact loc_ne hk (show x < k + c by omega) (r := q) (Or.inl hq) (by rw [loc_of_lt hxk]; exact he.symm)
    have hsp1 : t₁.regs.x Reg.sp = Sel.wa lo j := by
      rw [x_sp, ho1 _ (hne _ (by decide)), ← x_sp]; exact hsp'
    have hpc1' : t₁.regs.pc = t.regs.pc + UInt64.ofNat c₁.length := hpc1
    obtain ⟨t₂, L₂, hpc2, hsp2, hm2, hw2, hg2⟩ := run_tailT (oracle := oracle)
      (cy := cy + (restoreIs (Sel.saveList (conv k c mb) P g)).length) (leafRa fn) hW hsp1 hjN
      (by
        cases hL : leafRa fn
        · simp only [hL, Bool.false_eq_true, ite_false] at hra ⊢; rw [hm1]; exact hra
        · simp only [hL, ite_true] at hra ⊢
          rw [ho1 _ fun x hx he => absurd he (loc_ne hk (show x < k + c by have := (hb x hx).1; omega)
            (show Free Reg.ra by decide) ∘ fun h => by rw [loc_of_lt (hb x hx).1]; exact h.symm)]
          exact hra) hal he₂ (by show t₁.mem.CodeAt t₁.regs.pc c₂; rw [hpc1', hm1]; exact hc₂) (by rw [hm1]; exact hR)
      (by rw [hw1]; exact hh) ha1
    refine ⟨t₂, by simpa using (⟨hrun1, hall1.mono fun x hx => ⟨j, Nat.le_refl _, by omega,
        hx.trans hsp'⟩⟩ : Sel.Leg (A := arch) linux oracle (Sel.SpFrom lo N j) t cy _ t₁).trans L₂,
      hpc2, hsp2, by rw [hm2, hm1], by rw [hw2, hw1], fun i hi => ?_, fun y hy => ?_,
      trivial, fun _ _ => trivial⟩
    · have hi' : i < 8 := hi
      show Regs.get _ (BitVec.ofNat 5 (10 + i)) = Regs.get _ (BitVec.ofNat 5 (10 + i))
      rw [hg2 _ (resR_ne_of hi' (by decide)) (resR_ne_of hi' (by decide))]
      refine ho1 _ fun x hx he => ?_
      exact (res_laws (mb := mb) (P := P) hk).resR_ne i x hi (hb x hx).1
        (by show _ = loc k x; rw [loc_of_lt (hb x hx).1]; exact he)
    · replace hy : y < k := hy
      show t₂.regs.get (loc k y) = if (conv k c mb).saves P g y then _ else t.regs.get (loc k y)
      rw [hg2 _ (loc_ne hk (by omega) (show Free Reg.ra by decide)) (loc_nesp hk (by omega)),
        loc_of_lt hy]
      by_cases hs : (conv k c mb).saves P g y = true
      · simp only [hs, ↓reduceIte]; exact hv1 y (Sel.mem_saveList.2 hs)
      · rw [ite_eq_right_iff.2 (fun h => absurd h hs)]
        refine ho1 _ fun x hx he => hs ?_
        have hxk := (hb x hx).1
        rw [← loc_of_lt hy, ← loc_of_lt hxk] at he
        rw [loc_inj hk (by omega) (by omega) he]; exact Sel.mem_saveList.1 hx

end Laws

end Millipede.RV64.Select
