module

public import Millipede.RegAlloc.A64RegProof
public import Millipede.Target.SelCall

@[expose] public section

/-!
# arm64's call operations

arm64 addresses a callee's frame of `W` words through `x17 := sp - fsize W`, which `sub x17, sp`
sets before the call, and a word beyond the scaled 12-bit offset through `x15`. `bl` leaves the
return address in `x30`, and the callee's entry `sub sp, sp, #fsize W; str x30, [sp, #8W]` saves
it in word `W` of its frame, followed by `adrp x29, mp_mem; add x29, x29, :lo12:mp_mem` with the
option `memBase`. A return reloads `x30` from that word, frees the frame and returns through
`x30`. Returned words travel in `x0 … x13`, and the moves of the arguments and of the returned
words use `x9` and `x16` as temporaries. In a program with a frame of more than 4,096 slots the
caller stores the returned words through `x15 := sp + 4096 ⌊(d - c) / 512⌋`, set once before
the stores into the locations from `d` on.

This module gives these pieces as the call operations `calls k c mb far` and proves their laws,
`calls_laws`, against the selector's own definitions, so the selected code is the code the shared
proofs of `call` and `ret` speak about. With them, `cases` collects every case of the simulation
proof of the register selector.
-/

namespace Millipede.RegAlloc.A64Reg

open Flat (Operand)
open Millipede.A64 (State Regs Reg Instr runA arch linux isa ldIs immIs farPre farA maxFrame fw
  frameI farProg plain straight_all entryIs symAddr ops)
open Sel (fnSym memSym)

set_option allowUnsafeReducibility true in
attribute [local reducible] A64.isa A64.W Asm.wordArch

/-- The base register of the result stores into the locations from `d` on: `x15` in a program
with far frames, else `sp`. -/
def resB (far : Bool) : Reg := if far then 15 else 31

/-- The word of the base `resB far` above `sp`. -/
def resBs (c : Nat) (far : Bool) (d : Nat) : Nat := if far then 512 * ((d - c) / 512) else 0

/-- arm64's call operations with `k` preserved and `c` caller-saved register locations, in a
program whose frames are far, beyond 4,096 slots, when `far` holds. -/
def calls (k c : Nat) (mb : Sel.Flags) (far : Bool) : Sel.CallOps arch (selOps k c mb) where
  pre W := [frameI true 17 31 W]
  stC _ x r := farPre 15 17 x ++ [.str .x r (farA 15 17 x)]
  ldC _ x r := farPre r 17 x ++ [.ldr .x r (farA r 17 x)]
  ldF x r := ldIs r (.slot x)
  srcA := srcZ k c
  xfer g := .fix .branch26 (.b true 0) (.sym (fnSym g))
  entry W := ops (entryIs W) ++ (if mb then symAddr 29 memSym else [])
  tail W := ldIs 30 (.slot W) ++ [frameI false 31 31 W, .ret 30]
  resR i := BitVec.ofNat 5 i
  maxRet := 14
  tmpA := (9 : Reg)
  tmpR := (16 : Reg)
  resPre d :=
    if far then [.addImm true false false 15 31 (BitVec.ofNat 12 ((d - c) / 512)) true] else []
  stR d x r := [.str .x r (.uimm (resB far) (BitVec.ofNat 12 (x - c - resBs c far d)))]
  CBase lo j' W r := r.x 17 = Sel.wa lo j' ∧ r.x 31 = Sel.wa lo (j' + fw W) ∧ W < maxFrame
  cbRegs := [(17 : Reg)]
  RaAt lo j' W t ra := t.regs.x 30 = ra ∧ t.regs.x 31 = Sel.wa lo (j' + fw W) ∧ W < maxFrame
  RBase lo jc d r := r.x 31 % 16 = 0 ∧
    (far = true → (d - c) / 512 < 4096 → r.x 15 = Sel.wa lo (jc + 512 * ((d - c) / 512)))

section Eq
variable (k c : Nat) (mb : Sel.Flags) (far : Bool)

theorem calls_saves (W : Nat) (keep : Nat → Bool) :
    ∀ x n, x + n ≤ k → k ≤ 10 → (calls k c mb far).saves W keep x n = saves keep x n
  | _, 0, _, _ => rfl
  | x, n + 1, h, hk => by
    simp only [Sel.CallOps.saves, saves, calls_saves W keep (x + 1) n (by omega) hk]
    show (if keep x then farPre 15 17 x ++ [.str .x (loc k x) (farA 15 17 x)] else []) ++ _ = _
    simp [loc_of_lt (show x < k by omega), farPre, farA, show x < 4096 by omega]

theorem calls_argMems (W : Nat) (ent : Nat → Bool) :
    ∀ (l : Nat) (os : List Operand),
      (calls k c mb far).argMems c W ent l os = argMems k c ent l os
  | _, [] => rfl
  | l, o :: os => by
    simp only [Sel.CallOps.argMems, argMems, calls_argMems W ent (l + 1) os]
    simp [Sel.CallOps.argMem, argMem, calls]

theorem calls_argReg (W n x : Nat) (o : Operand) (hk : k ≤ 10) :
    (calls k c mb far).argReg k c W n x o = argReg k c n x o := by
  cases o with
  | imm w => rfl
  | slot y =>
    simp only [Sel.CallOps.argReg, argReg]
    by_cases hy : y < k
    · by_cases hyn : y < n
      · simp [hy, hyn, calls, farPre, farA, show y < 4096 by omega]; rfl
      · simp only [hy, hyn, ite_true, ite_false]
        show (if y = x then [] else [mv (loc k x) (loc k y)]) = _
        rw [loc_of_lt hy]
    · simp only [hy, ite_false]; rfl

theorem calls_argRegs (W : Nat) (ent : Nat → Bool) (hk : k ≤ 10) :
    ∀ (l : Nat) (os : List Operand),
      (calls k c mb far).argRegs k c W ent l os = argRegs k c ent l os
  | _, [] => rfl
  | l, o :: os => by
    simp only [Sel.CallOps.argRegs, argRegs, calls_argRegs W ent hk (l + 1) os,
      calls_argReg k c mb far W l l o hk]

theorem calls_cLoads (W n : Nat) (ent : Nat → Bool) (hk : k ≤ 10) :
    ∀ (l : Nat) (os : List Operand),
      (calls k c mb far).cLoads k c W n ent l os = cLoads k c n ent l os
  | _, [] => rfl
  | l, o :: os => by
    simp only [Sel.CallOps.cLoads, cLoads, calls_cLoads W n ent hk (l + 1) os,
      calls_argReg k c mb far W n l o hk]

theorem calls_cSeq (G : Nat) (args : List Operand) (ent : Nat → Bool) :
    (calls k c mb far).cSeq k c G args ent = cSeq k c G args ent := by
  show Sel.PMove.seq (9 : Reg) (2 * c + 1) (Sel.cMoves (loc k) (9 : Reg) k c ent k _) = _
  rw [Sel.cMoves_d (9 : Reg) (31 : Reg)]
  rfl

theorem calls_cSeq_isSome (G : Nat) (args : List Operand) (ent : Nat → Bool) :
    ((calls k c mb far).cSeq k c G args ent).isSome = (cSeq k c G args ent).isSome := by
  rw [calls_cSeq]; rfl

theorem calls_callOps (G : Nat) (args : List Operand) (keep ent : Nat → Bool) (hk : k ≤ 10) :
    (calls k c mb far).callOps k c G args keep ent = callOps k c G args keep ent := by
  simp only [Sel.CallOps.callOps, callOps, calls_saves k c mb far _ keep 0 (min k G) (by omega) hk,
    calls_argMems, calls_argRegs k c mb far _ ent hk, calls_cLoads k c mb far _ _ ent hk,
    calls_cSeq, List.map_eq_flatMap]
  rfl

theorem calls_callIs (g G : Nat) (args : List Operand) (keep ent : Nat → Bool) (hk : k ≤ 10) :
    (calls k c mb far).callIs k c g G args keep ent = callIs k c g G args keep ent := by
  simp only [Sel.CallOps.callIs, callIs, calls_callOps k c mb far G args keep ent hk]; rfl

theorem calls_emitW (d : Nat) :
    (calls k c mb far).emitW d = emitW c (resB far) (resBs c far d) := by
  funext p
  rcases p with ⟨r | o, r' | o'⟩
  · rfl
  · rfl
  · rcases o with x | w <;> rfl
  · rcases o with x | w <;> rfl

theorem calls_retW (d n : Nat) : (calls k c mb far).retW k c d n = retR k c far d n := by
  simp only [Sel.CallOps.retW, retR, calls_emitW, Sel.CallOps.resFuel, resFuel]
  cases far <;> rfl

theorem calls_retLd (os : List Operand) : (calls k c mb far).retLd k c os = retLd k c os := by
  simp only [Sel.CallOps.retLd, retLd, emit_eq]
  rfl

theorem calls_restores : ∀ x n, x + n ≤ k → k ≤ 10 →
    (calls k c mb far).restores x n = ldWords 31 x (19 + x) n
  | _, 0, _, _ => rfl
  | x, n + 1, h, hk => by
    simp only [Sel.CallOps.restores, ldWords, calls_restores (x + 1) n (by omega) hk]
    show ldIs (loc k x) (.slot x) ++ _ = _
    simp [ldIs, loc_of_lt (show x < k by omega), farPre, farA, show x < 4096 by omega, preg, Nat.add_assoc]

end Eq

/-! ## Pieces of the runs -/

@[simp] theorem str_plain (sz : A64.Size) (r : Reg) (ad : A64.Addr) : plain (.str sz r ad) = true :=
  rfl

@[simp] theorem str_k29 (sz : A64.Size) (r : Reg) (ad : A64.Addr) :
    (29 : Reg) ∉ (Instr.str sz r ad).writes := by
  simp [Instr.writes]

@[simp] theorem frameI_k29 (sub : Bool) (d n : Reg) (hd : d ≠ 29) (F : Nat) :
    (29 : Reg) ∉ (frameI sub d n F).writes := by
  unfold frameI; split <;> simp [Instr.writes, A64.ne29 hd]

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

theorem srcZ_straight {k c : Nat} {mb : Sel.Flags} {ω : Oracle} (o : Operand) :
    ∀ i ∈ (srcZ k c o).1, Sel.StraightC (conv k c mb) linux ω i := by
  unfold srcZ; split
  · simp
  · exact straightC_all (src_plain k c (by decide) _) (src_k29 k c (by decide) _)

@[simp] theorem selOps_op (k c : Nat) (mb : Bool) : (selOps k c mb).op = Asm.WSI.op := rfl

section Laws
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog}

/-- arm64's call operations satisfy the call laws for `k ≤ 10` and `c ≤ 14`. -/
theorem calls_laws (hk : k ≤ 10 ∧ c ≤ 14) :
    (calls k c mb (farProg P)).Laws linux (conv k c mb) (selector k c mb (Live.of P)) P
      ((counts k c mb (Live.of P)).ins P) where
  sel_call i pc fn g args d := by
    show selInstr k c mb (Live.of P) P i pc fn (.call g args d) = _
    simp only [selInstr]
    cases P.funs[g]? with
    | none => rfl
    | some gf =>
      simp only [callBlock, Sel.CallOps.callBlock, conv_k, conv_c, calls_retW,
        calls_callIs k c mb _ _ _ _ _ _ hk.1, calls_cSeq_isSome]
      split
      · cases (cSeq k c gf.frame args (Live.liveIn (Live.of P) g 0)).isSome <;>
          cases retR k c (farProg P) d gf.ret.length <;> rfl
      · rfl
  sel_ret i pc fn := by
    show selInstr k c mb (Live.of P) P i pc fn .ret = _
    simp only [selInstr, Sel.CallOps.retBlock, conv_k, conv_c, calls_retLd,
      calls_restores k c mb _ 0 (min k fn.frame) (by omega) hk.1]
    cases retLd k c fn.ret with
    | none => rfl
    | some rl => exact congrArg (fun l => Except.ok (l, [])) (by
        simp only [ops, calls, List.map_append, List.append_assoc, Nat.add_zero, selOps_op])
  sel_entry _ := rfl
  cnt_call i pc fn g args d gf hgf := by
    simp only [counts, instrs, conv_k, conv_c, Sel.calleeFrame_eq hgf,
      calls_callOps k c mb _ _ _ _ _ hk.1]
    simp [calls, callIs, ops, A64.entryLen, symAddr]
    split <;> simp <;> omega
  cnt_ret i pc fn rl d hrl := by
    simp only [conv_k, conv_c, calls_retLd] at hrl ⊢
    simp only [counts, instrs, selInstr, hrl,
      calls_restores k c mb _ 0 (min k fn.frame) (by omega) hk.1]
    cases farProg P <;> simp [calls, ops, Sel.CallOps.resFuel, resFuel, List.length_append] <;> grind
  retOff i pc g args d := by
    simp only [conv, calls_callIs k c mb _ _ _ _ _ _ hk.1, A64.seqSize_eq]
    simp [callIs, ops]
  phi_next _ := by simp [conv, A64.φ, A64.fsize_eq, FrameModel.words]
  ok_call h hag hle := ⟨hag, h.2.1, by
    have := h.2.2; have := A64.fw_even (Sel.frameW k c ‹Nat›); simp only [conv] at hle ⊢; omega⟩
  ok_ret h haddr := ⟨haddr, h.2.1, by
    have := h.2.2; have := A64.fw_even (Sel.frameW k c ‹Nat›); simp only [conv]; omega⟩
  ok_pc {t addr fc l b} haddr hpc := by
    show t.regs.pc % 4 = 0
    rw [show t.regs.pc = _ from hpc]
    exact A64.aligned_add haddr (by rw [A64.seqSize_eq]; have := A64.labelOff_4 fc l; omega)
  kill_call g args d x h1 h2 := by
    simp only [conv_k, conv_c] at h1 h2
    simp [conv, Alloc.Classes.across, cls]; omega
  fnOk_ret fn h := (fnOk_iff.1 h).1.2
  tmpA_ld := show (9 : Reg) ≠ 31 ∧ (9 : Reg) ≠ 29 by decide
  tmpA_ne x hx := loc_ne hk hx (show Free (9 : Reg) by decide)
  tmpR_ld := show (16 : Reg) ≠ 31 ∧ (16 : Reg) ≠ 29 by decide
  tmpR_st := show (16 : Reg) ≠ 15 by decide
  tmpR_ne x hx := loc_ne hk hx (show Free (16 : Reg) by decide)
  resR_ld i hi := ⟨A64.reg_ne (k' := 31) (by simp [calls] at hi; omega) (by omega)
      (by simp [calls] at hi; omega),
    A64.reg_ne (k' := 29) (by simp [calls] at hi; omega) (by omega) (by simp [calls] at hi; omega)⟩
  resR_st i hi := A64.reg_ne (k' := 15) (by simp [calls] at hi; omega) (by omega)
    (by simp [calls] at hi; omega)
  resR_inj i i' hi hi' h := by
    simp only [calls] at hi hi' h
    have := congrArg BitVec.toNat h
    rwa [A64.reg_toNat (by omega), A64.reg_toNat (by omega)] at this
  resR_tmp i hi := A64.reg_ne (k' := 16) (by simp [calls] at hi; omega) (by omega)
    (by simp [calls] at hi; omega)
  resR_ne i x hi hx := by
    simp only [calls, conv_k] at hi hx ⊢
    show BitVec.ofNat 5 i ≠ loc k x
    rw [loc_of_lt hx]
    exact Ne.symm (preg_ne (by omega) (Or.inl (by rw [A64.reg_toNat (by omega)]; omega)))
  preg_st x hx := loc_ne hk (by simp only [conv_k] at hx; omega) (by decide)
  srcA_st o := srcZ_ne15 hk o
  cb_preg x hx := by
    show loc k x ∉ [(17 : Reg)]
    simpa using loc_ne hk hx (by decide)
  cb_r0 := show (16 : Reg) ∉ [(17 : Reg)] by decide
  cb_tmpA := show (9 : Reg) ∉ [(17 : Reg)] by decide
  straight_pre _ _ := fun i hi => by
    simp only [calls, List.mem_singleton] at hi; subst hi
    exact straightC (A64.frameI_plain17 _ _) (frameI_k29 _ _ _ (by decide) _)
  straight_stC _ _ x _ _ := straightC_all
    (List.forall_mem_append.2 ⟨A64.farPre_plain (by decide) 17 x, fun _ h => by
      rw [List.mem_singleton.1 h]; exact str_plain _ _ _⟩)
    (List.forall_mem_append.2 ⟨A64.farPre_k29 (by decide) 17 x, fun _ h => by
      rw [List.mem_singleton.1 h]; exact str_k29 _ _ _⟩)
  straight_ldC _ _ x r hr := straightC_all
    (List.forall_mem_append.2 ⟨A64.farPre_plain hr.1 17 x, by simpa using ldr_plain .x r hr.1⟩)
    (List.forall_mem_append.2 ⟨A64.farPre_k29 hr.2 17 x, by simpa [Instr.writes] using A64.zw_k29 hr.2⟩)
  straight_ldF _ _ _ hr := straightC_all (is := ldIs _ (.slot _)) (A64.ldIs_plain hr.1 _) (A64.ldIs_k29 hr.2 _)
  straight_srcA _ o := srcZ_straight o
  straight_resPre _ d := by
    show ∀ i ∈ (if farProg P then _ else []), _
    split
    · exact straightC_all (by simp [plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes])
        (by simp [Instr.writes])
    · simp
  straight_stR _ _ _ _ _ := straightC_all
    (fun _ h => by simp only [calls, List.mem_singleton] at h; rw [h]; exact str_plain _ _ _)
    (fun _ h => by simp only [calls, List.mem_singleton] at h; rw [h]; exact str_k29 _ _ _)
  len_mv _ _ := by simp [selOps]
  len_stR _ _ _ := by simp [calls]
  run_pre {ω lo N j' gf t} hok hsp hjN hR hh ha := by
    obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hok
    have hW := Sel.frameW_le k c gf.frame
    have htop := hR.top
    have hsp' : t.regs.x 31 = Sel.wa lo (j' + fw (Sel.frameW k c gf.frame)) := hsp
    simp only [conv] at hjN
    have x1 := A64.exec_frameI (ω := ω) ha true 17 31 (F := Sel.frameW k c gf.frame) (by omega)
    simp only [ite_true, hsp', A64.frame_sub (lo := lo) (F := Sel.frameW k c gf.frame)
      (show fw (Sel.frameW k c gf.frame) ≤ j' + fw (Sel.frameW k c gf.frame) by omega) (by omega),
      Nat.add_sub_cancel] at x1
    refine ⟨State.goto t (t.regs.set 17 (Sel.wa lo j')) (t.regs.pc + 4), by
        show runA ω [frameI true 17 31 (Sel.frameW k c gf.frame)] t = _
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
  rbase_keep {lo jc d t t'} h hsp hkeep := by
    have e := hkeep (15 : Reg) (show (15 : Reg) ≠ 16 by decide) fun x hx => loc_ne hk hx (show Free (15 : Reg) by decide)
    simp only [selOps, A64.getZ_eq] at e
    refine ⟨by rw [show t'.x 31 = t.x 31 from hsp]; exact h.1, fun hf hd => ?_⟩
    simpa using e.trans (h.2 hf hd)
  run_stC {ω lo N j' W x r t} hB hx hjN hR hh ha hr := by
    have hr' : @Ne Reg r 15 := hr
    obtain ⟨mem', hw, hR', hF', hv, hrest⟩ := Sel.writeWord_wa hR (show j' + x < N by omega)
      (t.regs.getZ r)
    obtain ⟨t', h1, hm, hw', hpc, hx'⟩ := A64.run_stW (ω := ω) (b := 17) (i := j') (x := x) hr'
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
  run_ldC {ω lo N j' W x r t} hB hx hjN hR hh ha hr := by
    have e := A64.run_ldAt (ω := ω) (x := x) (d := r) (b := 17) hr.1 hh ha hB.1
      (fun h => absurd h (by decide)) (by have := hB.2.2; unfold maxFrame at this; omega) hR
      (by omega)
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := set_facts hr.1 (Sel.word t.mem lo (j' + x))
      (farPre r 17 x ++ [Instr.ldr .x r (farA r 17 x)]).length ha
    exact ⟨_, e, h1, h2, h3, h4, h5, h6⟩
  run_ldF {ω lo N j x r a fn t} hok hx hsp hokj hjN hR hh ha hr := by
    obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hok
    have htop := hR.top
    have hsp' : t.regs.x 31 = Sel.wa lo j := hsp
    have e := A64.run_ldAt (ω := ω) (x := x) (d := r) (b := 31) hr.1 hh ha hsp'
      (fun _ => by rw [hsp']; exact A64.wa16 hokj.2.1 hokj.2.2 (by omega))
      (by unfold maxFrame at hsm; omega) hR hjN
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := set_facts hr.1 (Sel.word t.mem lo (j + x))
      (farPre r 31 x ++ [Instr.ldr .x r (farA r 31 x)]).length ha
    exact ⟨_, e, h1, h2, h3, h4, h5, h6⟩
  run_ldI {ω r w t} hr hh ha := by
    have e := A64.run_immIs (ω := ω) hr.1 w hh ha
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := set_facts hr.1 w (immIs r w).length ha
    exact ⟨_, e, h1, h2, h3, h4, h5, h6⟩
  run_srcA {ω AP σ lo N s m fn f a j t o} hM hok ho hR hw hsp hh ha hK := by
    obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hok
    show ∃ t', runA ω (srcZ k c o).1 t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      t'.regs.x 31 = t.regs.x 31 ∧ t'.regs.pc % 4 = 0 ∧ t'.regs.getZ (srcZ k c o).2 = o.eval s.frame ∧
      ∀ r' : Reg, r' ≠ 16 → t'.regs.getZ r' = t.regs.getZ r'
    unfold srcZ
    split
    · exact ⟨t, rfl, rfl, rfl, rfl, ha, by simp [Operand.eval], fun _ _ => rfl⟩
    · obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := run_src (ω := ω) hM hk hsm
        ⟨hR, hw, hsp, hh, ha⟩ (r := 16) (by decide) ho (fun y hy hyk => hK y hy hyk)
      exact ⟨t', h1, h2, h3, h4, h5, h6, h7⟩
  run_resPre {ω lo N jc d a fa t} hfa hok hsp hokc hN hR hh ha := by
    have htop := hR.top
    have hsp' : t.regs.x 31 = Sel.wa lo jc := hsp
    simp only [conv_k, conv_c] at hN
    have h16 : t.regs.x 31 % 16 = 0 := by
      rw [hsp']; exact A64.wa16 hokc.2.1 hokc.2.2 (by have := Sel.frameW_le k c fa.frame; omega)
    cases hf : farProg P with
    | false =>
      exact ⟨t, rfl, rfl, rfl, rfl, ha, ⟨h16, nofun⟩, fun _ _ => rfl, fun _ _ => rfl⟩
    | true =>
      have x1 := A64.exec_addImm (trap := linux.trap ω) (n := 4) (s := t) ha true false false 15 31
        (BitVec.ofNat 12 ((d - c) / 512)) true
      simp only [Bool.false_eq_true, ite_false, ite_true, A64.addSub_add] at x1
      refine ⟨State.goto t (t.regs.set 15
          (t.regs.x 31 + (BitVec.ofNat 12 ((d - c) / 512)).toNat.toUInt64 <<< 12)) (t.regs.pc + 4), by
          show runA ω [Instr.addImm true false false 15 31 (BitVec.ofNat 12 ((d - c) / 512)) true] t = _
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
  run_stR {ω lo N jc d x r fa t} hfa hok hB hsp hkx hdx hxd hx hN hR hh ha hr := by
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
    have x1 := A64.exec_str_x (trap := linux.trap ω) (n := 4) (d := r) (t := t) ha
      (A64.uimm_aligned _ fun _ => hB.1) (by rw [hbase]; exact hw)
    obtain ⟨mem'', hw2, -, -, hv2, hrest2⟩ := Sel.writeWord_wa hR (show jc + x - c < N by omega)
      (t.regs.getZ r)
    rw [hw] at hw2; cases hw2
    refine ⟨{ State.goto t t.regs (t.regs.pc + 4) with mem := mem' }, by
        show runA ω [_] t = _; rw [A64.runA_cons hh rfl x1]; rfl, rfl, hF',
      Sel.writeWord_wa_low hR (by omega) hw, hR', fun q hq => ?_, rfl,
      by show (t.regs.pc + 4) % 4 = 0; exact A64.aligned_add4 ha, hB, fun _ => rfl⟩
    show Sel.word mem' lo q = _
    split
    · rename_i h; subst h; exact hv2
    · exact hrest2 q hq ‹_›
  run_xfer {ω lo N j' W F g cy ag p ρ t} hB hc hag hpc hFW hjN hR hwx hh ha := by
    obtain ⟨ins, code, hr, he, hcode⟩ := hc
    obtain ⟨i', rfl, h₁⟩ := A64.resolveAt_single hr
    obtain ⟨tg, imm, ht, rfl, hreach⟩ := A64.resolve_b h₁
    rw [hag] at ht; cases ht
    obtain ⟨eb, eb2, heb, -, rfl⟩ := Asm.encodeAll_cons_inv he
    have hpc' : t.regs.pc = p := hpc
    have ha' : t.regs.pc % 4 = 0 := ha
    simp only [conv_k, conv_c] at hFW
    simp only [conv, hFW] at hjN
    have x6 : A64.exec (linux.trap ω) (.b true imm) 4 t =
        some (State.goto t (t.regs.set 30 (t.regs.pc + 4)) ag) := by
      simp only [A64.exec, ha', ne_eq, not_true_eq_false, ite_false, ite_true]; rw [hpc', hreach]
    have st := A64.step_one (c := cy) hh heb
      (by rw [hpc']; exact (Sel.codeAt_append _ _ _ _ hcode).1) x6
    refine ⟨_, Sel.Leg.one st ⟨j' + fw W, by omega, hjN, hB.2.1⟩
        ⟨j' + fw W, by omega, hjN, by simpa using hB.2.1⟩, rfl,
      ⟨by simp [hpc']; rfl, by simpa using hB.2.1, hB.2.2⟩, rfl, Memory.Frame.refl _,
      Sel.LowSame.refl _ _, hR, fun _ _ _ => rfl, fun y hy => ?_, fun σ hB' hm D hD => ?_⟩
    · have h30 : ¬ loc k y = 30#5 := loc_ne hk hy (show Free (30 : Reg) by decide)
      show Regs.getZ _ (loc k y) = Regs.getZ _ (loc k y)
      simp [h30]
    · simpa using hB' hm D hD
  run_entry {ω lo N j' W F cy σ ra p ρ t} hra hc hρ hpc hfa hokp hFW hjN hR hwx hh := by
    obtain ⟨ie, code, hr, he, hcode⟩ := hc
    have hpc' : t.regs.pc = p := hpc
    simp only [conv_k, conv_c] at hFW
    simp only [conv, hFW] at hjN
    have hfw := A64.fw_gt W
    have hev := A64.fw_even W
    have hr' : Asm.resolveAt arch ρ t.regs.pc
        (ops (entryIs W) ++ (if mb.memBase then symAddr 29 memSym else [])) = some ie := by
      rw [hpc']; exact hr
    obtain ⟨D, hD⟩ : ∃ D, mb.memBase = true → ρ (.sym memSym) = some D := by
      by_cases hm : mb.memBase = true
      · rw [ite_eq_left hm] at hr'
        obtain ⟨is', -, hr''⟩ := A64.resolveAt_ops_append hr'
        obtain ⟨D, -, -, -, hD, -⟩ := A64.resolve_symAddr (rest := []) (by simpa using hr'')
        exact ⟨D, fun _ => hD⟩
      · exact ⟨0, fun h => absurd h hm⟩
    obtain ⟨t', hrun, hlen, hsp, hpc2, hw, hF, -, hlow, hR', hra', hrest, hall, hregs, h29⟩ :=
      A64.run_entryB (ω := ω) (mb := mb) cy (F := W) hra.2.2 (show fw W ≤ j' + fw W by omega) hjN
        hR hra.2.1 hokp.2.1 (by have := hokp.2.2; omega) hh (by rw [hpc']; exact hfa) hwx hD hr'
        he (by rw [hpc']; exact hcode)
    have hlenE : ((calls k c mb (farProg P)).entry W).length = ie.length := by
      rw [hlen]; simp only [calls, ops, List.length_append, List.length_map]
      split <;> simp [symAddr]
    rw [Nat.add_sub_cancel] at hsp hra' hrest hall
    refine ⟨t', by
        rw [hlenE]
        exact ⟨hrun, hall.mono fun x hx => hx.elim (fun h => ⟨j' + fw W, by omega, hjN, h⟩)
          (fun h => ⟨j', Nat.le_refl _, by omega, h⟩)⟩, by
        show t'.regs.pc = _
        rw [hpc2, hpc', A64.seqSize_eq, hlenE], hsp, by rw [hra', hra.1], hw, hF, hlow, hR',
      fun q hq hne => hrest q hq hne, fun y hy => ?_, fun hm D' hD' => ?_⟩
    · have h31 := loc_ne31 hk hy
      show Regs.getZ _ (loc k y) = Regs.getZ _ (loc k y)
      simp only [A64.getZ_eq]
      rw [hregs _ h31 (loc_ne hk hy (show Free (15 : Reg) by decide)) (loc_ne29 hk hy)]
    · rw [h29, ite_eq_left hm]
      have := hD hm; rw [hρ, hD'] at this; exact (Option.some.inj this).symm
  tail_ne _ := by simp [calls]
  run_tail {ω lo N j cy ra fn code t a} hok hsp hokj hjN hra he hc hwx hR hh ha := by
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
    have he' : Asm.encodeAll isa ((farPre 30 31 (Sel.frameW k c fn.frame) ++
        [Instr.ldr .x 30 (farA 30 31 (Sel.frameW k c fn.frame))]) ++
        [frameI false 31 31 (Sel.frameW k c fn.frame), .ret 30]) = some code := he
    have hlen : ((calls k c mb (farProg P)).tail (Sel.frameW (conv k c mb).k (conv k c mb).c fn.frame)).length =
        (farPre 30 31 (Sel.frameW k c fn.frame) ++
          [Instr.ldr .x 30 (farA 30 31 (Sel.frameW k c fn.frame))]).length + (1 + 1) := by
      simp [calls, ldIs]
    rw [hlen]
    generalize hW : Sel.frameW k c fn.frame = W at *
    obtain ⟨c₁, c₂, rfl, he₁, he₂⟩ := Sel.encodeAll_append _ _ _ he'
    obtain ⟨hc₁, hc₂⟩ := Sel.codeAt_append _ _ _ _ hc
    have x3 := A64.run_ldAt (ω := ω) (d := 30) (b := 31) (x := W) (i := j) (by decide) hh ha' hsp'
      (fun _ => h16) (by unfold maxFrame at hsm; omega) hR (by omega)
    generalize ht3 : State.goto t (t.regs.set 30 (Sel.word t.mem lo (j + W))) (t.regs.pc +
      UInt64.ofNat (4 * (farPre 30 31 W ++ [Instr.ldr .x 30 (farA 30 31 W)]).length)) = t3 at x3
    obtain ⟨hrunA, -, -, hpcA, hallA⟩ := Sel.run_straight (A := arch) (abi := linux) A64.laws cy
      hwx he₁ hc₁ (straight_all (ω := ω) (A64.ldIs_plain (by decide) (.slot W))) x3
    have hm3 : t3.mem = t.mem := by rw [← ht3]; rfl
    have hw3 : t3.world = t.world := by rw [← ht3]; rfl
    have hsp3 : t3.regs.x 31 = Sel.wa lo j := by rw [← ht3]; simpa using hsp'
    have h303 : t3.regs.x 30 = Sel.word t.mem lo (j + W) := by rw [← ht3]; simp
    have hx3 : ∀ q : Reg, q ≠ 30 → t3.regs.x q = t.regs.x q := fun q hq => by
      rw [← ht3]; simp [show ¬ q = 30#5 from hq]
    have hpc3 : t3.regs.pc = t.regs.pc + UInt64.ofNat c₁.length := hpcA
    have ha3 : t3.regs.pc % 4 = 0 := by
      rw [hpc3, A64.encodeAll_length he₁]; exact A64.aligned_add ha' (Nat.mul_mod_right 4 _)
    have L := A64.run_popRet (ω := ω) (F := W) (Q := Sel.SpFrom (A := arch) lo N j)
      (c := cy + (farPre 30 31 W ++ [Instr.ldr .x 30 (farA 30 31 W)]).length)
      (by unfold maxFrame at hsm ⊢; omega) hsp3 (by rw [hw3]; exact hh) ha3 he₂
      (by rw [hm3, hpc3]; exact hc₂) ⟨j, Nat.le_refl _, by omega, hsp3⟩
      (fun x h => ⟨j + fw W, by omega, hjN, h⟩)
    refine ⟨_, Sel.Leg.trans ⟨hrunA, hallA.mono fun x hx => ⟨j, Nat.le_refl _, by omega,
        hx.trans hsp'⟩⟩ L, by show t3.regs.x 30 = ra; rw [h303]; exact hra,
      by simp [conv, hW], by simp [hm3], by simp [hw3],
      fun i hi => ?_, fun y hy => ?_, fun σ hB hm D hD => ?_⟩
    · have hi' : i < 14 := hi
      have h30 : ¬ (BitVec.ofNat 5 i : Reg) = 30#5 := A64.reg_ne (by omega) (by omega) (by omega)
      have h31 : ¬ (BitVec.ofNat 5 i : Reg) = 31#5 := A64.reg_ne (by omega) (by omega) (by omega)
      show Regs.getZ _ (BitVec.ofNat 5 i) = Regs.getZ _ (BitVec.ofNat 5 i)
      simp [h31, hx3 _ h30]
    · have h30 : ¬ loc k y = 30#5 := loc_ne hk (by simp only [conv_k] at hy; omega)
        (show Free (30 : Reg) by decide)
      have h31 : ¬ loc k y = 31#5 := loc_ne31 hk (by simp only [conv_k] at hy; omega)
      show Regs.getZ _ (loc k y) = Regs.getZ _ (loc k y)
      simp [h31, hx3 _ h30]
    · have e := hx3 29 (by decide)
      simp only [A64.goto_regs, Regs.set_x]
      simp only [show ¬ (29 : Reg) = 31 by decide, ite_false]
      rw [e]; exact hB hm D hD

end Laws

/-! ## The cases -/

section Cases
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch} {σ : String → Option UInt64}
  {lo N : Nat}

/-- The cases of the simulation proof for the register selector at the convention `conv k c`. -/
theorem cases (hk : k ≤ 10 ∧ c ≤ 14) (hsel : select k c P mb = .ok A) (hwf : P.Wf)
    (hB : P.stackBytes (conv k c mb).φ ≤ 8 * N) :
    Sel.Cases (A := arch) linux (conv k c mb) P A σ lo N (Live.flex P) ((counts k c mb (Live.of P)).ins P)
      (selector k c mb (Live.of P)) where
  mov := ((Sel.Ops.sim_mov (selOps_laws (lvo := Live.of P) hk) A64.asm_laws A64.laws (select_ok hsel) hwf).at _).of_eq
    fun _ _ _ _ ⟨_, _, h⟩ => by subst h; rfl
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
  call := (calls_laws hk).sim_call (selOps_laws (lvo := Live.of P) hk)
    (selOps_ext (lvo := Live.of P) hk) A64.asm_laws A64.laws (select_ok hsel) hwf hB
  ret := (calls_laws hk).sim_ret (selOps_laws (lvo := Live.of P) hk)
    (selOps_ext (lvo := Live.of P) hk) A64.asm_laws A64.laws (select_ok hsel) hwf (clob_of_select hsel)
  exit := ((Sel.Ops.sim_exit (selOps_laws (lvo := Live.of P) hk) (selOps_ext (lvo := Live.of P) hk) A64.asm_laws A64.laws (select_ok hsel) hwf).step.at
    _).of_eq fun _ _ _ _ ⟨_, _, h⟩ => by subst h; rfl
  write := ((Sel.Ops.sim_write (selOps_laws (lvo := Live.of P) hk) (selOps_ext (lvo := Live.of P) hk) A64.asm_laws A64.laws (select_ok hsel) hwf
    (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, _, h⟩ => by subst h; rfl
  writeMem := ((Sel.Ops.sim_writeMem (selOps_laws (lvo := Live.of P) hk) (selOps_ext (lvo := Live.of P) hk) A64.asm_laws A64.laws (select_ok hsel)
    hwf (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  read := ((Sel.Ops.sim_read (selOps_laws (lvo := Live.of P) hk) (selOps_ext (lvo := Live.of P) hk) A64.asm_laws A64.laws (select_ok hsel) hwf
    (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, h⟩ => by subst h; rfl
  readMem := ((Sel.Ops.sim_readMem (selOps_laws (lvo := Live.of P) hk) (selOps_ext (lvo := Live.of P) hk) A64.asm_laws A64.laws (select_ok hsel)
    hwf (clob_of_select hsel)).stepAt).of_eq fun _ _ _ _ ⟨_, _, _, _, h⟩ => by subst h; rfl
  tick _ _ _ _ := ⟨by simp [counts, instrs, selInstr], fun _ _ _ _ h => by
    simp only [selector, selInstr] at h; cases h; rfl⟩
  ext _ _ _ _ _ _ _ _ _ h := selInstr_ext h

end Cases

end Millipede.RegAlloc.A64Reg
