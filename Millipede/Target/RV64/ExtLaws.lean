module

public import Millipede.Target.RV64.OpsLaws
public import Millipede.Target.SelExt

@[expose] public section

/-!
# The system calls of the RV64 selector

`selOps_ext` proves the system-call laws `Sel.Ops.ExtLaws` for the RV64 selector at the
convention `conv k c`. A Linux system call is one `ecall`, which runs the handler, writes the
result into `a0`, keeps every other register and falls through, so `sysCall` follows from the
shared lemma for one-instruction system calls. The code around the `ecall` of a one-byte `read`
clears the destination slot and points `a1` at it before the call, and after the call loads the
slot into `t0` and masks it to all ones unless the call returned 1.
-/

namespace Millipede.RV64.Select

open Flat (Operand BinOp)
open Millipede.RegAlloc

section Sys
variable {oracle : Oracle}

/-- A Linux system call writes only `a0`. -/
theorem trap_regs {t t' : State} (h : linux.trap oracle t = some t') :
    ∃ v, t'.regs = t.regs.set Reg.a0 v := by
  unfold Abi.trap at h
  split at h
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, rfl⟩
  · cases h

theorem exec_ecall {t t' : State} (ha : t.regs.pc % 4 = 0) (h : linux.trap oracle t = some t')
    (n : Nat) : exec (linux.trap oracle) .ecall n t = some (t'.goto t'.regs (t.regs.pc + 4)) := by
  simp [exec, ha, h]

/-- An `ecall` changes no register but `a0`. -/
theorem ecall_get {s s' : State} (h : exec (linux.trap oracle) .ecall 4 s = some s') :
    ∀ q, q ≠ Reg.a0 → s'.regs.get q = s.regs.get q := by
  intro q hq
  simp only [exec] at h
  split at h
  · cases h
  obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨v, hv⟩ := trap_regs ht
  show (t'.goto t'.regs (s.regs.pc + 4)).regs.get q = s.regs.get q
  rw [goto_get, hv]; exact get_set_ne hq

theorem straightC_ecall {k c : Nat} {mb : Sel.Flags} : Sel.StraightC (conv k c mb) linux oracle .ecall := by
  refine ⟨fun s s' h => ?_, fun _ _ _ _ _ => trivial, fun s s' h => by
    rw [ilen_valid rfl] at h
    exact ecall_get h Reg.ra (by decide)⟩
  rw [ilen_valid rfl] at h ⊢
  exact ⟨exec_pc (trap := linux.trap oracle) (i := Instr.ecall) (n := 4) rfl h,
    ecall_get h Reg.sp (by decide)⟩

/-- The mask of a one-byte `read`: `w` when the call returned 1, else all ones. -/
theorem rd_mask (v w : UInt64) :
    (w ||| (0 - if (0 : UInt64) < v + 0xFFFFFFFFFFFFFFFF then 1 else 0)) =
      if v = 1 then w else UInt64.ofNat (2 ^ 64 - 1) := by
  by_cases h : v = 1
  · subst h; simp
  · have : (0 : UInt64) < v + 0xFFFFFFFFFFFFFFFF :=
      UInt64.pos_iff_ne_zero.2 fun e => h (by grind)
    simp only [this, ite_true, h, ite_false]
    apply UInt64.toBitVec_inj.1; simp

/-- The code before the `ecall` of a one-byte `read` of slot word `y`. -/
theorem run_rdPre {t : State} {c x : Nat} {mz : Memory} (hy : x - c < 256)
    (hh : t.world.halted = false) (ha : t.regs.pc % 4 = 0)
    (hw : t.mem.writeWord (t.regs.get Reg.sp + UInt64.ofNat (8 * (x - c))) 8 0 = some mz) :
    ∃ t', Sel.runIs (A := arch) linux oracle (rdPre c x) t = some t' ∧ t'.mem = mz ∧
      t'.world = t.world ∧ t'.regs.pc % 4 = 0 ∧ t'.regs.get Reg.a7 = 63 ∧
      t'.regs.get (aR 1) = t.regs.get Reg.sp + UInt64.ofNat (8 * (x - c)) ∧ t'.regs.get (aR 2) = 1 ∧
      ∀ q, q ≠ aR 1 → q ≠ aR 2 → q ≠ Reg.a7 → t'.regs.get q = t.regs.get q := by
  obtain ⟨t₁, h1, hm1, hw1, ha1, hg1⟩ := run_sdw (oracle := oracle) (r := 0) (b := Reg.sp) hy hh ha (by rw [Regs.get_zero]; exact hw)
  obtain ⟨t₂, h2, hm2, hw2, ha2, hg2⟩ := run_alu (oracle := oracle) (t := t₁)
    (is := [addi (aR 1) Reg.sp (wo (x - c)), addi (aR 2) 0 1, addi Reg.a7 0 63]) rfl (hw1 ▸ hh) ha1
  refine ⟨t₂, (Sel.runIs_append (A := arch) (abi := linux) oracle [_] _ t).trans
    ((congrArg (fun o => Option.bind o _) h1).trans h2), hm2.trans hm1, hw2.trans hw1, ha2, ?_, ?_, ?_, fun q h1 h2 h3 => ?_⟩
  all_goals (rw [hg2]; simp only [Regs.get_set, hg1])
  · rfl
  · simp [ImmOp.alu, AluOp.eval, sext_wo hy, aR, Reg.a7]
  · rfl
  · simp [h1, h2, h3]

/-- The code after the `ecall` of a one-byte `read` of slot word `y`. -/
theorem run_rdFix {t : State} {c x : Nat} {w : UInt64} (hy : x - c < 256)
    (hh : t.world.halted = false) (ha : t.regs.pc % 4 = 0)
    (hrd : t.mem.readWord (t.regs.get Reg.sp + UInt64.ofNat (8 * (x - c))) 8 = some w) :
    ∃ t', Sel.runIs (A := arch) linux oracle (rdFix c x) t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.pc % 4 = 0 ∧
      t'.regs.get t0 = (if t.regs.get Reg.a0 = 1 then w else UInt64.ofNat (2 ^ 64 - 1)) ∧
      ∀ q, q ≠ t0 → q ≠ t1 → t'.regs.get q = t.regs.get q := by
  obtain ⟨t₁, h1, hm1, hw1, ha1, hv1, hg1⟩ := run_ldw (oracle := oracle) (r := t0) (by decide) hy hh ha hrd
  obtain ⟨t₂, h2, hm2, hw2, ha2, hg2⟩ := run_alu (oracle := oracle) (t := t₁)
    (is := [addi t1 Reg.a0 0xFFF, .op .sltu t1 0 t1, .op .sub t1 0 t1, .op .or t0 t0 t1]) rfl
    (hw1 ▸ hh) ha1
  refine ⟨t₂, (Sel.runIs_append (A := arch) (abi := linux) oracle [_] _ t).trans
    ((congrArg (fun o => Option.bind o _) h1).trans h2), hm2.trans hm1, hw2.trans hw1, ha2, ?_, fun q h1 h2 => ?_⟩
  · rw [hg2, ← rd_mask]
    simp (config := { decide := true }) [ImmOp.alu, AluOp.eval, sext_ones, hv1,
      hg1 Reg.a0 (by decide)]
  · rw [hg2]; simp [h1, h2, hg1 q h1]

end Sys

section Laws
variable {mb : Sel.Flags} {lvo : Option LiveSets} {far : Bool} {Ps : Lin.Prog}

/-- The registers of Linux system calls on RV64. -/
def sysR : LinuxRegs isa := ⟨fun r => r.get Reg.a7, fun i r => r.get (aR i), fun v r => r.set Reg.a0 v⟩

/-- On RV64 Linux, `ecall` runs the handler, writes the result into `a0` and keeps every other
location register. -/
theorem sysCall (k c : Nat) :
    (selOps k c mb).SysCall linux (conv k c mb) (selector k c mb lvo far Ps) sysR :=
  Sel.Ops.SysCall.one asm_laws laws (i := .ecall) rfl (fun _ _ => rfl) rfl rfl
    (fun _ r => get_set_eq (r := r) (d := Reg.a0) (by decide) rfl) (fun _ => straightC_ecall) fun oracle (t : State) (t' : State) ha h => by
    obtain ⟨v, hv⟩ := trap_regs h
    refine ⟨t'.goto t'.regs (t.regs.pc + 4), ?_, rfl, rfl, rfl, ?_, fun x _ hS => ?_⟩
    · exact exec_ecall ha h (Sel.ilen (A := arch) .ecall)
    · show (t.regs.pc + 4) % 4 = 0
      exact pc4 ha
    · show (t'.goto t'.regs (t.regs.pc + 4)).regs.get (loc k x) = t.regs.get (loc k x)
      rw [goto_get, hv]
      exact get_set_ne fun e => hS (by
        show loc k x ∈ [Reg.a7, aR 0, aR 1, aR 2, Reg.a0]; rw [e]; simp)

/-- A location in a system-call register is a caller-saved one that every extern call destroys. -/
theorem kill_sys {k c x : Nat} (hk : k ≤ 12 ∧ c ≤ 10) (hx : x < k + c)
    (h : loc k x ∈ [Reg.a7, aR 0, aR 1, aR 2, Reg.a0]) :
    k ≤ x ∧ ∀ sym nr y args, (conv k c mb).kill (.ext sym nr y args) x = true := by
  have e : (loc k x).toNat = 17 ∨ (loc k x).toNat = 10 ∨ (loc k x).toNat = 11 ∨
      (loc k x).toNat = 12 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with e | e | e | e | e <;> simp [e, aR, Reg.a7, Reg.a0]
  rw [loc_toNat hk hx] at e
  have hxk : k ≤ x ∧ (x - k = 5 ∨ x - k = 6 ∨ x - k = 7 ∨ x - k = 8) := by
    split at e <;> (try split at e) <;> (try split at e) <;> omega
  refine ⟨hxk.1, fun _ _ _ _ => ?_⟩
  have hc : x - k < c := by omega
  simp only [conv, cls, Alloc.Classes.across, hxk.1, hx, decide_true, Bool.true_and]
  rcases hxk.2 with e | e | e | e <;> rw [e] at hc ⊢ <;> simp [List.mem_filter, hc]

/-- A related state's slot `x`, which is no register location, is word `j + x - c` of the stack
region, at `sp + 8 (x - c)`. -/
theorem slot_addr {k c : Nat} {P : Lin.Prog} {AP : Asm.Prog arch} {symTab : String → Option UInt64}
    {lo N : Nat} {s : Lin.State} {m : State} {fn : Lin.Fn} {f : Asm.Fn arch} {a : UInt64} {j x : Nat}
    (hM : Sel.MatchAt (conv k c mb) P AP symTab lo N s m fn f a j) (hkx : k + c ≤ x) {t : State}
    (hsp : t.regs.get Reg.sp = m.regs.get Reg.sp) :
    t.regs.get Reg.sp + UInt64.ofNat (8 * (x - c)) = Sel.wa lo (j + x - c) := by
  rw [hsp, ← x_sp, show m.regs.x Reg.sp = Sel.wa lo j from hM.sp, wa_off,
    show j + (x - c) = j + x - c by omega]

/-- The RV64 selector's system calls are lawful at `conv k c` for `k ≤ 12` and `c ≤ 10`. -/
theorem selOps_ext {k c : Nat} (hk : k ≤ 12 ∧ c ≤ 10) :
    (selOps k c mb).ExtLaws linux (conv k c mb) (selector k c mb lvo far Ps)
      (fun P => instrs k c mb lvo far P 0 0) where
  linux := ⟨12, rv64LinuxStackTop, entryRegs, sysR, rfl, fun _ => rfl, fun _ _ _ => rfl, sysCall k c⟩
  sys_pos := ⟨Nat.one_pos, Nat.one_pos⟩
  nums := show LinuxNums.a64.read ≠ LinuxNums.a64.exit ∧ LinuxNums.a64.read ≠ LinuxNums.a64.write ∧
    LinuxNums.a64.write ≠ LinuxNums.a64.exit by decide
  nodup := show [Reg.a7, aR 0, aR 1, aR 2].Nodup by decide
  r1_sys := show t1 ∉ [Reg.a7, aR 0, aR 1, aR 2, Reg.a0] by decide
  preg_rd x hx := loc_ne hk hx (r := t0) (by decide)
  kill_sys x hx h := kill_sys hk hx h
  ld_nr := show Reg.a7 ≠ 0 ∧ Wr Reg.a7 ∧ Reg.a7 ≠ t2 by decide
  ld_arg i hi := by
    show aR i ≠ 0 ∧ Wr (aR i) ∧ aR i ≠ t2
    match i, hi with | 0, _ | 1, _ | 2, _ => decide
  st_res := trivial
  st_rd := trivial
  straight_mv _ d _ hd := straightC_all fun i hi => by
    obtain rfl : i = _ := List.mem_singleton.1 hi; exact (plain_mv ..).2 hd.2.1
  run_mv {oracle t d r} hd hh ha := by
    obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_mv (oracle := oracle) (t := t) (s := r) hd.1 hh ha
    exact ⟨t', h1, h2, h3, h6 _ (Ne.symm hd.2.1.1), h4, h5, h6⟩
  straight_rdPre _ x := straightC_all (by simp (config := { decide := true }) [selOps, rdPre, aR, Reg.a7])
  straight_rdFix _ x := straightC_all (by simp (config := { decide := true }) [selOps, rdFix, t0, t1])
  run_rdPre {oracle _ _ _ lo N _ m fn _ _ j t x _} hM hok hkx hx hm hsp hh hOk hwz := by
    obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hok
    simp only [conv_k, conv_c] at hkx
    have hsp' : t.regs.get Reg.sp = m.regs.get Reg.sp := hsp
    obtain ⟨t', h1, h2, h3, h4, h5, h6, h7, h8⟩ := run_rdPre (oracle := oracle) (c := c) (x := x)
      (by unfold maxFrame at hsm; omega) hh hOk (by rw [slot_addr hM hkx hsp', hm]; exact hwz)
    refine ⟨t', h1, h2, h3, h8 Reg.sp (by decide) (by decide) (by decide), h4, h5,
      h6.trans (slot_addr hM hkx hsp'), h7, h8 (aR 0) (by decide) (by decide) (by decide),
      fun z _ hS => ?_⟩
    have hS' : ∀ r, r ∈ [Reg.a7, aR 0, aR 1, aR 2, Reg.a0] → loc k z ≠ r := fun r hr e =>
      hS (by show loc k z ∈ [Reg.a7, aR 0, aR 1, aR 2, Reg.a0]; rw [e]; exact hr)
    exact h8 _ (hS' _ (by simp)) (hS' _ (by simp)) (hS' _ (by simp))
  run_rdFix {oracle _ _ _ lo N _ m fn _ _ j t x} hM hok hkx hx hR hsp hh hOk := by
    obtain ⟨⟨hsm, -⟩, -⟩ := fnOk_iff.1 hok
    simp only [conv_k, conv_c] at hkx
    have hsp' : t.regs.get Reg.sp = m.regs.get Reg.sp := hsp
    have hroom := hM.room
    have := Sel.slot_lt_frameW hx hkx
    obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_rdFix (oracle := oracle) (c := c) (x := x)
      (by unfold maxFrame at hsm; omega) hh hOk
      (by rw [slot_addr hM hkx hsp']; exact Sel.readWord_wa hR (by simp only [conv_k, conv_c, conv_fw] at hroom; omega))
    exact ⟨t', h1, h2, h3, h6 Reg.sp (by decide) (by decide), h4, h5,
      fun z hz _ => h6 _ (loc_ne hk hz (by decide)) (loc_ne hk hz (by decide))⟩
  sel_exit P i pc fn x o := by
    simp only [selector, selInstr, ops, Sel.Ops.ldAll, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.map_append]; rfl
  cnt_exit P fn x o := by
    simp only [instrs, Sel.Ops.ldAll, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append]; rfl
  sel_write P i pc fn x o bs b d h := by
    simp only [selector, selInstr] at h
    split at h
    · cases h
      refine ⟨by assumption, rfl, ?_⟩
      simp only [ops, Sel.Ops.ldAll, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append]; rfl
    · cases h
  cnt_write P fn x o bs := by
    simp only [instrs, Sel.Ops.ldAll, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.length_append]; rfl
  sel_writeMem P i pc fn x o p l b d h := by
    simp only [selector, selInstr] at h
    split at h
    · cases h; exact ⟨_, ‹_›, by show _ = (selOps k c mb).memAt true p 0 ++ _; rw [memAt_eq]; rfl, rfl⟩
    · cases h
  sel_readMem P i pc fn x o p l b d h := by
    simp only [selector, selInstr] at h
    split at h
    · cases h; exact ⟨_, ‹_›, by show _ = (selOps k c mb).memAt true p 0 ++ _; rw [memAt_eq]; rfl, rfl⟩
    · cases h
  cnt_writeMem P fn x o p l mv _ h := by
    have h' : (selOps k c mb).memMv (k + c) 64 o l = some mv := h
    have e : selInstr k c mb none far P 0 0 fn (.ext "write" false x [.word o, .mem p l]) =
        .ok ((selOps k c mb).memAt true p 0 ++ (mv.map (selOps k c mb).op ++ (selOps k c mb).trapSI ::
          (stTo k c x Reg.a0).map (selOps k c mb).op), []) := by
      simp only [selInstr, h', memAt_eq]; rfl
    show (match selInstr k c mb none far P 0 0 fn _ with | .ok (b, _) => b.length | .error _ => 0) = _
    rw [e]; erw [← memAt_length]
    show ((selOps k c mb).memAt true p 0 ++ (mv.map (selOps k c mb).op ++ (selOps k c mb).trapSI ::
      ((selOps k c mb).st x (selOps k c mb).res).map (selOps k c mb).op)).length = _
    simp only [List.length_append, List.length_cons, List.length_map]
    show _ = _ + (_ + 1 + _); omega
  cnt_readMem P fn x o p l mv _ h := by
    have h' : (selOps k c mb).memMv (k + c) 63 o l = some mv := h
    have e : selInstr k c mb none far P 0 0 fn (.ext "read" false x [.word o, .outMem p l]) =
        .ok ((selOps k c mb).memAt true p 0 ++ (mv.map (selOps k c mb).op ++ (selOps k c mb).trapSI ::
          (stTo k c x Reg.a0).map (selOps k c mb).op), []) := by
      simp only [selInstr, h', memAt_eq]; rfl
    show (match selInstr k c mb none far P 0 0 fn _ with | .ok (b, _) => b.length | .error _ => 0) = _
    rw [e]; erw [← memAt_length]
    show ((selOps k c mb).memAt true p 0 ++ (mv.map (selOps k c mb).op ++ (selOps k c mb).trapSI ::
      ((selOps k c mb).st x (selOps k c mb).res).map (selOps k c mb).op)).length = _
    simp only [List.length_append, List.length_cons, List.length_map]
    show _ = _ + (_ + 1 + _); omega
  sel_read P i pc fn x o b d h := by
    simp only [selector, selInstr] at h
    split at h
    · cases h
    · cases h
      exact ⟨by simpa using Nat.le_of_not_lt ‹_›, rfl, rfl⟩
  cnt_read P fn x o := by
    simp only [instrs]; rfl

end Laws

end Millipede.RV64.Select
