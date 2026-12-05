module

public import Millipede.Target.A64.SelBProof
public import Millipede.Target.A64.SelectProof

@[expose] public section

/-!
# The operation laws of arm64 selection under the C convention

This module proves that the operations of the arm64 module selector `selector k c` satisfy the
shared laws of `Sel.Ops` at the convention `conv k c`, for `k ≤ 10` preserved and `c ≤ 14`
caller-saved register locations. Location `x < k` is `x(19+x)`, a caller-saved location is one of
`x0 … x8` and `x10 … x14`, and the scratch registers are `x9` and `x15 … x17`. Straight-line code
of a block writes only scratch registers and location registers, so it keeps `x29`, `x30` and the
preserved registers above the locations, which is what the convention asks of it.

## Theorem map

`selOps_laws` gives the operations' laws. Its fields come from the runs of the blocks' pieces
(`binR_correct`, `run_ldTo`, `run_src`, `run_binImm`) and from `straightC`, which shows that an
instruction that `plain` accepts and that writes only registers satisfying `FreeK` is straight-line
code at the convention.
-/

namespace Millipede.A64.CSel

open Flat (Operand BinOp)

variable {lvo : Option RegAlloc.LiveSets} {mb : Sel.Flags} {pl : Plat} {ms : String}
  {Ps : Lin.Prog} {bt : Sel.Bottom} {lf : RegAlloc.LiveFn}

/-! ## The registers of the locations -/

theorem preg_toNat {x : Nat} (hx : x < 10) : (preg x).toNat = 19 + x := by
  simp [preg, BitVec.toNat_ofNat]; omega

theorem loc_toNat {k x : Nat} (hk : k ≤ 10) :
    (loc k x).toNat = if x < k then 19 + x else if x - k < 8 then x - k
      else if x - k < 13 then x - k + 2 else 8 := by
  unfold loc creg
  split
  · exact preg_toNat (by omega)
  · simp only [BitVec.toNat_ofNat]; split <;> (try split) <;> omega

/-- The registers that are no location's: `x9`, `x15 … x18` and `x29 … x31`. -/
abbrev Free (r : Reg) : Prop :=
  r.toNat = 9 ∨ (15 ≤ r.toNat ∧ r.toNat < 19) ∨ 29 ≤ r.toNat

theorem loc_ne {k c x : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (_hx : x < k + c) {r : Reg} (hr : Free r) :
    loc k x ≠ r := fun h => by
  have := congrArg BitVec.toNat h; rw [loc_toNat hk.1] at this
  split at this <;> (try split at this) <;> (try split at this) <;> omega

theorem loc_ne31 {k c x : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (hx : x < k + c) : loc k x ≠ 31 :=
  loc_ne hk hx (by decide)

theorem loc_dst {k c x : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (hx : x < k + c) : DstOk (loc k x) :=
  ⟨loc_ne hk hx (by decide), loc_ne hk hx (by decide)⟩

theorem loc_inj {k c x y : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (hx : x < k + c) (hy : y < k + c)
    (h : loc k x = loc k y) : x = y := by
  have := congrArg BitVec.toNat h; rw [loc_toNat hk.1, loc_toNat hk.1] at this
  split at this <;> split at this <;> (try split at this) <;> (try split at this) <;>
    (try split at this) <;> (try split at this) <;> omega

/-- A register that straight-line code may write: one below `x19`, a preserved location's or one
from `x29` on. Writing it keeps every preserved register that holds no location. -/
abbrev FreeK (k : Nat) (r : Reg) : Prop := r.toNat < 19 + k ∨ 29 ≤ r.toNat

theorem freeK_loc {k c x : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (_hx : x < k + c) : FreeK k (loc k x) := by
  have := loc_toNat (x := x) hk.1
  left; split at this <;> (try split at this) <;> (try split at this) <;> omega

theorem freeK_low {k : Nat} {r : Reg} (h : r.toNat < 19 := by decide) : FreeK k r := Or.inl (by omega)

/-- A register that `ldOk` accepts is no `sp`, `x30` or `x29` and may be written. -/
theorem ldOk_iff {k : Nat} (hk : k ≤ 10) {r : Reg} :
    r.toNat < 19 + min k maxK ↔ r.toNat < 19 + k := by
  simp only [maxK]; omega

theorem ldOk_dst {k : Nat} (hk : k ≤ 10) {r : Reg} (h : r.toNat < 19 + min k maxK) : DstOk r := by
  rw [ldOk_iff hk] at h
  exact ⟨fun e => by subst e; simp at h; omega, fun e => by subst e; simp at h; omega⟩

theorem ldOk_dst' {k : Nat} {r : Reg} (h : r.toNat < 19 + min k maxK) : r ≠ 31 := by
  rintro rfl; simp [maxK] at h; omega

theorem ldOk_freeK {k : Nat} (hk : k ≤ 10) {r : Reg} (h : r.toNat < 19 + min k maxK) : FreeK k r :=
  Or.inl ((ldOk_iff hk).1 h)

theorem ldOk_loc {k c x : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (_hx : x < k + c) :
    (loc k x).toNat < 19 + min k maxK := by
  rw [ldOk_iff hk.1]; have := loc_toNat (x := x) hk.1
  split at this <;> (try split at this) <;> (try split at this) <;> omega

/-! ## Runs of the blocks' pieces -/

section Run
variable {oracle : Oracle}

/-- Running `binR d n m op` sets `d` to `n op m` and changes no other register except `x9`, which
`umod` uses. -/
theorem binR_correct (op : BinOp) {s : State} {d n m : Reg} {x y : UInt64}
    (hd : d ≠ 31) (hn : n ≠ 9) (hm : m ≠ 9)
    (hx : s.regs.getZ n = x) (hy : s.regs.getZ m = y) (hh : s.world.halted = false)
    (ha : s.regs.pc % 4 = 0) :
    ∃ s', runA oracle (binR d n m op) s = some s' ∧ s'.regs.getZ d = op.eval x y ∧
      s'.regs.pc = s.regs.pc + UInt64.ofNat (4 * (binR d n m op).length) ∧
      s'.regs.x 31 = s.regs.x 31 ∧ s'.mem = s.mem ∧ s'.world = s.world ∧
      ∀ r, r ≠ d → r ≠ 9 → s'.regs.getZ r = s.regs.getZ r := by
  subst hx hy
  have hc := subs_cond (if n = 31#5 then 0 else s.regs.x n) (if m = 31#5 then 0 else s.regs.x m)
  by_cases hd9 : d = 9
  · subst hd9
    have hn' : ¬ n = 9#5 := hn
    have hm' : ¬ m = 9#5 := hm
    cases op <;> simp [binR, cmpSetR, addR, runA_cons_eq, hh, ha,
      aligned_add4, BinOp.eval, addSub_add, addSub_sub, bin_and, bin_orr,
      bin_eor, bin_lsl, bin_lsr, bin_udiv, wid, UInt64.add_assoc, Sel.umod_eq,
      hn', hm', exec, State.goto]
    all_goals (try (intro r h1; simp [h1]; done))
    all_goals refine ⟨(cset_val _ _ (by decide)).trans ?_, fun r h1 => by simp [h1]⟩
    all_goals obtain ⟨h1, h2, h3, h4⟩ := hc
    · simp only [h1, decide_eq_true_eq]; congr
    · simp only [h2, decide_eq_true_eq]; split <;> split <;> simp_all
    · simp only [h3, decide_eq_true_eq]; congr
    · simp only [h4, decide_eq_true_eq]; congr
  have hd' : ¬ d = 31#5 := hd
  have hd'' : ¬ (31#5 : Reg) = d := fun h => hd h.symm
  have hd9' : ¬ d = 9#5 := hd9
  have hn' : ¬ n = 9#5 := hn
  have hm' : ¬ m = 9#5 := hm
  cases op <;> simp [binR, cmpSetR, addR, runA_cons_eq, hh, ha,
    aligned_add4, BinOp.eval, addSub_add, addSub_sub, bin_and, bin_orr,
    bin_eor, bin_lsl, bin_lsr, bin_udiv, wid, UInt64.add_assoc, Sel.umod_eq,
    hd', hd'', hn', hm', exec, State.goto]
  all_goals (try (intro r h1 h2; simp [h1, h2]; done))
  all_goals refine ⟨(cset_val _ _ (by decide)).trans ?_, fun r h1 h2 => by simp [h1]⟩
  all_goals obtain ⟨h1, h2, h3, h4⟩ := hc
  · simp only [h1, decide_eq_true_eq]; congr
  · simp only [h2, decide_eq_true_eq]; split <;> split <;> simp_all
  · simp only [h3, decide_eq_true_eq]; congr
  · simp only [h4, decide_eq_true_eq]; congr

/-- The facts about a state that has set register `r` and advanced `pc`. -/
theorem set_facts {t : State} {r : Reg} (hr : r ≠ 31) (v : UInt64) (n : Nat)
    (ha : t.regs.pc % 4 = 0) :
    (t.goto (t.regs.set r v) (t.regs.pc + UInt64.ofNat (4 * n))).mem = t.mem ∧
    (t.goto (t.regs.set r v) (t.regs.pc + UInt64.ofNat (4 * n))).world = t.world ∧
    (t.goto (t.regs.set r v) (t.regs.pc + UInt64.ofNat (4 * n))).regs.x 31 = t.regs.x 31 ∧
    (t.goto (t.regs.set r v) (t.regs.pc + UInt64.ofNat (4 * n))).regs.pc % 4 = 0 ∧
    (t.goto (t.regs.set r v) (t.regs.pc + UInt64.ofNat (4 * n))).regs.getZ r = v ∧
    ∀ r', r' ≠ r → (t.goto (t.regs.set r v) (t.regs.pc + UInt64.ofNat (4 * n))).regs.getZ r' =
      t.regs.getZ r' := by
  have hr' : ¬ (31#5 : Reg) = r := fun h => hr h.symm
  have hr'' : ¬ r = 31#5 := hr
  refine ⟨rfl, rfl, by simp [hr'], by simpa using aligned_add ha (Nat.mul_mod_right 4 n),
    by simp [hr''], fun r' h => by simp [h]⟩

end Run

/-! ## The relation at `conv k c` -/

section Match
variable {k c : Nat} {P : Lin.Prog} {AP : Asm.Prog arch} {symTab : String → Option UInt64} {lo N : Nat}
  {s : Lin.State} {m : State} {fn : Lin.Fn} {f : Asm.Fn arch} {a : UInt64} {j : Nat}

theorem pc4 (hM : Sel.MatchAt (conv k c mb pl bt lf) P AP symTab lo N s m fn f a j) :
    m.regs.pc % 4 = 0 := by
  have h : m.regs.pc = _ := hM.rip
  rw [h]; exact aligned_add hM.ok.1 (labelOff_4 f s.pc)

/-- The running activation's words lie in the stack region. -/
theorem room_fw (hM : Sel.MatchAt (conv k c mb pl bt lf) P AP symTab lo N s m fn f a j) :
    j + abiW k c fn ≤ N := by
  have := (Sel.framesB_le _ _ _ _ _ _ _ hM.frames).1
  rwa [Sel.calleeFn_eq hM.hfn] at this

theorem sp16 (hM : Sel.MatchAt (conv k c mb pl bt lf) P AP symTab lo N s m fn f a j) :
    m.regs.x 31 % 16 = 0 := by
  have hsp : m.regs.x 31 = Sel.wa lo j := hM.sp
  have := room_fw hM; have htop := hM.region.top
  rw [hsp]; exact wa16 hM.ok.2.1 hM.ok.2.2 (by omega)

/-- A location of the running frame holds its value in its register below `k + c` and in its
slot otherwise. -/
theorem loc_val (hM : Sel.MatchAt (conv k c mb pl bt lf) P AP symTab lo N s m fn f a j) {y : Nat}
    (hy : y < fn.frame) :
    (if y < k + c then m.regs.x (loc k y) else Sel.word m.mem lo (j + y - c)) = s.frame y :=
  hM.locs y hy

/-- A slot's word lies in the running activation. -/
theorem slot_room (hM : Sel.MatchAt (conv k c mb pl bt lf) P AP symTab lo N s m fn f a j) {y : Nat}
    (hy : y < fn.frame) (hky : k + c ≤ y) : j + (y - c) < N := by
  have := room_fw hM; have := abiW_slot (c := c) hy hky; have := dataOff_data k c fn
  omega

end Match

/-! ## Operands -/

section Operands
variable {oracle : Oracle} {k c : Nat} {P : Lin.Prog} {AP : Asm.Prog arch}
  {symTab : String → Option UInt64} {lo N : Nat} {s : Lin.State} {m : State} {fn : Lin.Fn}
  {f : Asm.Fn arch} {a : UInt64} {j : Nat}

/-- What a slot load needs of a state `t` inside the block of a related state `m` whose frame is
at word `j`. The state `t` keeps the region, the words of `m` from `j` on and the `sp` of `m`, and
its `pc` is aligned. -/
structure Words (lo N j : Nat) (m t : State) : Prop where
  /-- the stack region is readable and writable -/
  region : Sel.Region t.mem lo N
  /-- the words from the running frame on are those of `m` -/
  words : ∀ i, j ≤ i → i < N → Sel.word t.mem lo i = Sel.word m.mem lo i
  /-- `sp` is that of `m` -/
  sp : t.regs.x 31 = m.regs.x 31
  /-- the world has not halted -/
  halted : t.world.halted = false
  /-- `pc` is a multiple of 4 -/
  pc : t.regs.pc % 4 = 0

/-- The value of a register location in a state that keeps its register. -/
theorem reg_of_keep (hM : Sel.MatchAt (conv k c mb pl bt lf) P AP symTab lo N s m fn f a j)
    (hk : k ≤ 10 ∧ c ≤ 14) {t : State} {y : Nat} (hy : y < fn.frame) (hyk : y < k + c)
    (h : t.regs.getZ (loc k y) = m.regs.getZ (loc k y)) : t.regs.getZ (loc k y) = s.frame y := by
  rw [h, getZ_ne (loc_ne31 hk hyk)]
  have := loc_val hM hy; simp only [hyk, ite_true] at this; exact this

/-- Running `ldIs` loads an immediate or a slot that is not a register location. -/
theorem run_ldIs_loc (hM : Sel.MatchAt (conv k c mb pl bt lf) P AP symTab lo N s m fn f a j)
    (hsm : fn.frame < 2 ^ 20) {t : State} (hF : Words lo N j m t) {r : Reg} (hr : r ≠ 31)
    {o : Operand} (ho : Lin.OpsBelow [o] fn.frame) (hslot : ∀ y, o = .slot y → k + c ≤ y) :
    runA oracle (ldIsC c r o) t = some (t.goto (t.regs.set r (o.eval s.frame))
      (t.regs.pc + UInt64.ofNat (4 * (ldIsC c r o).length))) := by
  cases o with
  | imm w => exact run_immIs hr w hF.halted hF.pc
  | slot y =>
    have hy : y < fn.frame := ho y List.mem_cons_self
    have hky := hslot y rfl
    have := slot_room hM hy hky
    have hv := loc_val hM hy
    simp only [show ¬ y < k + c by omega, ite_false] at hv
    simp only [ldIsC]
    rw [run_ldSlot hr hF.halted hF.pc (hF.sp.trans hM.sp) (hF.sp ▸ sp16 hM)
      (by omega) hF.region (by omega), hF.words _ (by omega) (by omega),
      show j + (y - c) = j + y - c by omega, hv]; rfl

/-- Running `ldTo` loads an operand into register `r`, which for a register location is a copy
or nothing. -/
theorem run_ldTo (hM : Sel.MatchAt (conv k c mb pl bt lf) P AP symTab lo N s m fn f a j)
    (hk : k ≤ 10 ∧ c ≤ 14) (hsm : fn.frame < 2 ^ 20) {t : State} (hF : Words lo N j m t) {r : Reg}
    (hr : r ≠ 31) {o : Operand} (ho : Lin.OpsBelow [o] fn.frame)
    (hK : ∀ y, o = .slot y → y < k + c → t.regs.getZ (loc k y) = m.regs.getZ (loc k y)) :
    ∃ t', runA oracle (ldTo k c r o) t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      t'.regs.x 31 = t.regs.x 31 ∧ t'.regs.pc % 4 = 0 ∧ t'.regs.getZ r = o.eval s.frame ∧
      ∀ r', r' ≠ r → t'.regs.getZ r' = t.regs.getZ r' := by
  by_cases hreg : ∃ y, o = .slot y ∧ y < k + c
  · obtain ⟨y, rfl, hyk⟩ := hreg
    have hy : y < fn.frame := ho y List.mem_cons_self
    by_cases he : loc k y = r
    · have e : ldTo k c r (.slot y) = [] := by simp [ldTo, hyk, he]
      rw [e]
      exact ⟨t, rfl, rfl, rfl, rfl, hF.pc, by rw [← he, reg_of_keep hM hk hy hyk (hK y rfl hyk)]; rfl,
        fun _ _ => rfl⟩
    · have e : ldTo k c r (.slot y) = [mv r (loc k y)] := by simp [ldTo, hyk, he]
      rw [e]
      obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := ops_run_mv (oracle := oracle) (r := loc k y) hr
        hF.halted hF.pc
      exact ⟨t', h1, h2, h3, h4, h5, by rw [h6, reg_of_keep hM hk hy hyk (hK y rfl hyk)]; rfl, h7⟩
  · have e : ldTo k c r o = ldIsC c r o := by
      cases o with
      | imm w => rfl
      | slot y => simp only [ldTo]; rw [ite_eq_right fun h => hreg ⟨y, rfl, h⟩]
    rw [e, run_ldIs_loc hM hsm hF hr ho fun y hy => by
      subst hy; exact Nat.le_of_not_lt fun h => hreg ⟨y, rfl, h⟩]
    exact ⟨_, rfl, set_facts hr _ _ hF.pc⟩

/-- Running the code of `src` puts an operand into some register, and an operand in a register
location needs no code. -/
theorem run_src (hM : Sel.MatchAt (conv k c mb pl bt lf) P AP symTab lo N s m fn f a j)
    (hk : k ≤ 10 ∧ c ≤ 14) (hsm : fn.frame < 2 ^ 20) {t : State} (hF : Words lo N j m t) {r : Reg}
    (hr : r ≠ 31) {o : Operand} (ho : Lin.OpsBelow [o] fn.frame)
    (hK : ∀ y, o = .slot y → y < k + c → t.regs.getZ (loc k y) = m.regs.getZ (loc k y)) :
    ∃ t', runA oracle (src k c r o).1 t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
      t'.regs.x 31 = t.regs.x 31 ∧ t'.regs.pc % 4 = 0 ∧ t'.regs.getZ (src k c r o).2 = o.eval s.frame ∧
      ∀ r', r' ≠ r → t'.regs.getZ r' = t.regs.getZ r' := by
  by_cases hreg : ∃ y, o = .slot y ∧ y < k + c
  · obtain ⟨y, rfl, hyk⟩ := hreg
    have e : src k c r (.slot y) = ([], loc k y) := by simp [src, hyk]
    rw [e]
    exact ⟨t, rfl, rfl, rfl, rfl, hF.pc,
      reg_of_keep hM hk (ho y List.mem_cons_self) hyk (hK y rfl hyk), fun _ _ => rfl⟩
  · have e : src k c r o = (ldIsC c r o, r) := by
      cases o with
      | imm w => rfl
      | slot y => simp only [src]; rw [ite_eq_right fun h => hreg ⟨y, rfl, h⟩]
    rw [e, run_ldIs_loc hM hsm hF hr ho fun y hy => by
      subst hy; exact Nat.le_of_not_lt fun h => hreg ⟨y, rfl, h⟩]
    exact ⟨_, rfl, set_facts hr _ _ hF.pc⟩

end Operands

/-! ## The blocks of the selector -/

section Sel
variable {k c : Nat}

theorem fnOk_frame {fn : Lin.Fn} (h : (selector k c mb lvo pl ms Ps).fnOk fn = true) :
    fn.frame < 2 ^ 20 ∧ fn.ret.length ≤ 8 ∧ k ≤ 10 ∧ c ≤ 14 := by
  simp only [selector, fnFits, Bool.and_eq_true, decide_eq_true_eq, maxK, maxC] at h
  exact ⟨by omega, h.1.1.2, of_decide_eq_true h.1.2, of_decide_eq_true h.2⟩

theorem sel_mov (k c : Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) (x : Nat) (o : Operand) :
    (selector k c mb lvo pl ms Ps).instr P i pc fn (.mov x o) =
      .ok (((selOps k c mb pl).movIs (k + c) x o).map (selOps k c mb pl).op, []) := by
  show selInstr k c mb lvo P i pc fn (.mov x o) pl = Except.ok (ops ((selOps k c mb pl).movIs (k + c) x o), [])
  by_cases hx : x < k + c <;> by_cases ho : o = .slot x <;>
    simp [selInstr, Sel.Ops.movIs, selOps, hx, ho, stTo, ops]
  all_goals first | rfl | exact List.map_append.symm

theorem binOps_eq (k c : Nat) (op : BinOp) (d n : (selOps k c mb pl).Reg) (o : Operand) :
    (selOps k c mb pl).binOps op d n o = binOps k c op d n o := by
  cases o <;> rfl

theorem storeIs_eq (k c : Nat) (w : Flat.Width) (a : Operand) (off : UInt64) (b : Operand) :
    (selOps k c mb pl).storeIs w a off b = storeOps k c w (memAd k c w a off) b := by
  cases b <;> rfl

theorem sel_bin (k c : Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) (op : BinOp) (x : Nat)
    (a b : Operand) : (selector k c mb lvo pl ms Ps).instr P i pc fn (.bin op x a b) =
      .ok (((selOps k c mb pl).binIs (k + c) op x a b).map (selOps k c mb pl).op, []) := by
  simp only [Sel.Ops.binIs, binOps_eq]
  show selInstr k c mb lvo P i pc fn (.bin op x a b) pl = Except.ok (ops ((src k c 16 a).1 ++
    binOps k c op (dreg k c x 16) (src k c 16 a).2 b ++
    (if x < k + c then [] else stTo k c x (dreg k c x 16))), [])
  by_cases hx : x < k + c <;> simp [selInstr, hx, fin, stTo, dreg]

theorem sel_load (k c : Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) (w : Flat.Width) (x : Nat)
    (a : Operand) (off : UInt64) : (selector k c mb lvo pl ms Ps).instr P i pc fn (.load w x a off) =
      .ok ((selOps k c mb pl).memX a off ++
        ((selOps k c mb pl).loadIs (k + c) w x a off).map (selOps k c mb pl).op, []) := by
  show selInstr k c mb lvo P i pc fn (.load w x a off) pl =
    Except.ok (memX k c a off ++ ops ([.ldr (size w) (dreg k c x 16) (memAd k c w a off)] ++
      (if x < k + c then [] else stTo k c x (dreg k c x 16))), [])
  by_cases hx : x < k + c <;> simp [selInstr, hx, stTo, dreg, fin, ops]

theorem sel_store (k c : Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) (w : Flat.Width)
    (a : Operand) (off : UInt64) (b : Operand) :
    (selector k c mb lvo pl ms Ps).instr P i pc fn (.store w a off b) =
      .ok ((selOps k c mb pl).memX a off ++
        ((selOps k c mb pl).storeIs w a off b).map (selOps k c mb pl).op, []) := by
  rw [storeIs_eq]
  rfl

theorem cnt_mov (k c : Nat) (P : Lin.Prog) (fn : Lin.Fn) (x : Nat) (o : Operand) :
    instrs k c mb lvo P 0 0 fn (.mov x o) pl = ((selOps k c mb pl).movIs (k + c) x o).length := by
  have h := sel_mov (lvo := none) (mb := mb) (pl := pl) (ms := "") (Ps := default) k c P 0 0 fn x o
  simp only [selector] at h
  simp only [instrs, h]; exact List.length_map ..

theorem cnt_bin (k c : Nat) (P : Lin.Prog) (fn : Lin.Fn) (op : BinOp) (x : Nat) (a b : Operand) :
    instrs k c mb lvo P 0 0 fn (.bin op x a b) pl =
      ((selOps k c mb pl).binIs (k + c) op x a b).length := by
  have h := sel_bin (lvo := none) (mb := mb) (pl := pl) (ms := "") (Ps := default) k c P 0 0 fn op x a b
  simp only [selector] at h
  simp only [instrs, h]; exact List.length_map ..

theorem cnt_load (k c : Nat) (P : Lin.Prog) (fn : Lin.Fn) (w : Flat.Width) (x : Nat) (a : Operand)
    (off : UInt64) : instrs k c mb lvo P 0 0 fn (.load w x a off) pl =
      (selOps k c mb pl).memXLen a off + ((selOps k c mb pl).loadIs (k + c) w x a off).length := by
  have h := sel_load (lvo := none) (mb := mb) (pl := pl) (ms := "") (Ps := default) k c P 0 0 fn w x a off
  simp only [selector] at h
  simp only [instrs, h]
  exact (List.length_append (as := (selOps k c mb pl).memX a off)).trans (by rw [List.length_map]; rfl)

theorem cnt_store (k c : Nat) (P : Lin.Prog) (fn : Lin.Fn) (w : Flat.Width) (a : Operand)
    (off : UInt64) (b : Operand) : instrs k c mb lvo P 0 0 fn (.store w a off b) pl =
      (selOps k c mb pl).memXLen a off + ((selOps k c mb pl).storeIs w a off b).length := by
  have h := sel_store (lvo := none) (mb := mb) (pl := pl) (ms := "") (Ps := default) k c P 0 0 fn w a off b
  simp only [selector] at h
  simp only [instrs, h]
  exact (List.length_append (as := (selOps k c mb pl).memX a off)).trans (by rw [List.length_map]; rfl)

end Sel

/-! ## Straight-line code -/

/-- Code whose every instruction `plain` accepts and writes only registers that `FreeK k`
allows. -/
def Plain (k : Nat) (is : List Instr) : Prop :=
  ∀ i ∈ is, plain i = true ∧ ∀ q ∈ i.writes, FreeK k q

theorem Plain.append {k : Nat} {xs ys : List Instr} (hx : Plain k xs) (hy : Plain k ys) :
    Plain k (xs ++ ys) := fun i hi => (List.mem_append.1 hi).elim (hx i) (hy i)

theorem Plain.of {k : Nat} {is : List Instr} (hp : ∀ i ∈ is, plain i = true) {S : List Reg}
    (hw : ∀ i ∈ is, ∀ q ∈ i.writes, q ∈ S) (hS : ∀ q ∈ S, FreeK k q) : Plain k is :=
  fun i hi => ⟨hp i hi, fun q hq => hS q (hw i hi q hq)⟩

theorem ldIs_writes (r : Reg) (o : Operand) : ∀ i ∈ ldIs r o, ∀ q ∈ i.writes, q ∈ [r] := by
  cases o with
  | slot y => intro i hi q hq; simp only [ldIs, farPre] at hi; split at hi <;> simp at hi <;> (try rcases hi with rfl | rfl) <;> (try subst hi) <;> simp [Instr.writes, zw] at hq <;> (try split at hq) <;> simp_all
  | imm w => intro i hi q hq; simp only [ldIs, immIs, List.mem_cons, List.mem_map, List.mem_filter] at hi; rcases hi with rfl | ⟨_, _, rfl⟩ <;> simp [Instr.writes, zw] at hq <;> (try split at hq) <;> simp_all

theorem ldIs_W {k : Nat} {r : Reg} (hr : DstOk r) (hf : FreeK k r) (o : Operand) : Plain k (ldIs r o) :=
  Plain.of (ldIs_plain hr o) (ldIs_writes r o) (by simpa using hf)

theorem mv_W {k : Nat} {d r : Reg} (hd : DstOk d) (hf : FreeK k d) : Plain k [mv d r] := by
  intro i hi; obtain rfl := List.mem_singleton.1 hi
  exact ⟨mv_plain hd, fun q hq => by simp [mv, Instr.writes, zw] at hq; rw [hq.2]; exact hf⟩

theorem ldTo_W {k c : Nat} {r : Reg} (hr : DstOk r) (hf : FreeK k r)
    (o : Operand) : Plain k (ldTo k c r o) := by
  cases o with
  | imm w => exact ldIs_W hr hf (.imm w)
  | slot y =>
    simp only [ldTo]; split
    · split
      · intro _ h; cases h
      · exact mv_W hr hf
    · exact ldIs_W hr hf (.slot (y - c))

theorem src_W {k c : Nat} {r : Reg} (hr : DstOk r) (hf : FreeK k r) (o : Operand) :
    Plain k (src k c r o).1 := by
  cases o with
  | imm w => exact ldIs_W hr hf (.imm w)
  | slot y =>
    simp only [src]; split
    · intro _ h; cases h
    · exact ldIs_W hr hf (.slot (y - c))

theorem stIs_W {k : Nat} (x : Nat) (r : Reg) : Plain k (stIs x r) :=
  Plain.of (stIs_plain x r) (S := [15]) (by
    unfold stIs farPre; split <;> simp [Instr.writes]) (by simp [FreeK]; omega)

theorem stTo_W {k c : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (x : Nat) (r : Reg) : Plain k (stTo k c x r) := by
  simp only [stTo]; split
  · split
    · intro _ h; cases h
    · exact mv_W (loc_dst hk ‹_›) (freeK_loc hk ‹_›)
  · exact stIs_W _ _

theorem binR_W {k : Nat} {d : Reg} (hd : DstOk d) (hf : FreeK k d) (n m : Reg) (op : BinOp) :
    Plain k (binR d n m op) := by
  have h1 : ¬ 31#5 = d := fun h => hd.1 h.symm
  have h2 : ¬ 30#5 = d := fun h => hd.2 h.symm
  have h1' : ¬ d = 31#5 := hd.1
  refine Plain.of (S := [d, 9]) ?_ ?_ (by simpa using ⟨hf, freeK_low⟩)
  · cases op <;> simp [binR, cmpSetR, plain, addR, Instr.valid, Instr.branches, Instr.isTrap,
      Instr.writes, zw, h1, h2]
  · cases op <;> simp [binR, cmpSetR, addR, Instr.writes, zw, h1']

/-- An instruction that `plain` accepts and that writes only registers `FreeK k` allows is
straight-line code at the convention: it falls through, keeps `sp` and `x30`, and keeps the
preserved registers that hold no location. -/
theorem straightC {k c : Nat} {oracle : Oracle} {i : Instr} (hp : plain i = true)
    (hw : ∀ q ∈ i.writes, FreeK k q) :
    Sel.StraightC (conv k c mb pl bt lf) linux oracle i := by
  have hx := hp
  simp only [plain, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hx
  refine ⟨straight_all (is := [i]) (by simpa using hp) i List.mem_cons_self, fun _ s s' h hB => ?_,
    fun _ _ h => plain_x30 (n := Sel.ilen (A := arch) i) hp h⟩
  show KeepsCaller k bt s'.regs
  cases bt with
  | main => trivial
  | ext _ _ regs =>
    intro y hy hy' 
    refine (exec_x (n := Sel.ilen (A := arch) i) (by simpa using hx.1.1.2) h (preg y) fun hm => ?_).trans (hB y hy hy')
    have hy10 : y < 10 := hy'
    have := hw _ hm; simp only [FreeK, preg_toNat hy10] at this; omega

theorem straightC_all {k c : Nat} {oracle : Oracle} {is : List Instr} (h : Plain k is) :
    ∀ i ∈ is, Sel.StraightC (conv k c mb pl bt lf) linux oracle i :=
  fun i hi => straightC (h i hi).1 (h i hi).2

/-! ## Immediates and memory accesses -/

section Imm
variable {oracle : Oracle}

/-- `ldr d, A` from the data region, for an address `A` not based on `sp`. -/
theorem run_ldW_reg (w : Flat.Width) {A : Addr} (hA : A.base ≠ 31) {t : State} {d : Reg}
    {Dm : UInt64} {M : Nat} {h : Flat.Heap}
    {ad : UInt64} (hd : d ≠ 31) (hR : Sel.BlockOk t.mem h Dm M) (hDM : Dm.toNat + M ≤ 2 ^ 47)
    (hb : ad.toNat + w.bytes ≤ M) (hv : A.ea t.regs (size w) = Dm + ad) (hh : t.world.halted = false)
    (ha : t.regs.pc % 4 = 0) :
    ∃ t' : State, runA oracle [.ldr (size w) d A] t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.x 31 = t.regs.x 31 ∧ t'.regs.pc % 4 = 0 ∧
      t'.regs.getZ d = h.load w (Dm + ad) ∧ ∀ r, r ≠ d → t'.regs.getZ r = t.regs.getZ r := by
  have hld := Sel.readWord_data hR (by omega) w ad hb
  have hd' : ¬ d = 31#5 := hd
  have hd'' : ¬ (31#5 : Reg) = d := fun e => hd e.symm
  have e : exec (linux.trap oracle) (.ldr (size w) d A) 4 t =
      some (t.goto (t.regs.setZ d (h.load w (Dm + ad))) (t.regs.pc + 4)) := by
    rw [exec_ldrA (trap := linux.trap oracle) hA ha, hv, size_bytes, hld]; rfl
  exact ⟨t.goto (t.regs.setZ d (h.load w (Dm + ad))) (t.regs.pc + 4), by rw [runA_cons hh rfl e]; rfl,
    rfl, rfl, by simp [hd''], aligned_add4 ha,
    by simp [hd'], fun r hr => by simp [hd', hr]⟩

/-- `str r, A` into the data region, for an address `A` not based on `sp`. -/
theorem run_stW_reg (w : Flat.Width) {A : Addr} (hA : A.base ≠ 31) {t : State} {r : Reg}
    {Dm : UInt64} {M : Nat} {h : Flat.Heap}
    {ad v : UInt64} (hR : Sel.BlockOk t.mem h Dm M) (hDM : Dm.toNat + M ≤ 2 ^ 47)
    (hb : ad.toNat + w.bytes ≤ M) (hv : A.ea t.regs (size w) = Dm + ad) (hv' : t.regs.getZ r = v)
    (hh : t.world.halted = false) (ha : t.regs.pc % 4 = 0) :
    ∃ t' : State, runA oracle [.str (size w) r A] t = some t' ∧
      Sel.BlockOk t'.mem (h.store w (Dm + ad) v) Dm M ∧ Memory.Frame t.mem t'.mem ∧
      (∀ y, ¬ Memory.InRange (Dm + ad) w.bytes y → t'.mem.bytes y = t.mem.bytes y) ∧
      t'.world = t.world ∧ t'.regs.x 31 = t.regs.x 31 ∧ t'.regs.x = t.regs.x := by
  obtain ⟨mem', hwr, hR', hF, hout⟩ := Sel.writeWord_data hR (by omega) w ad v hb
  have e : exec (linux.trap oracle) (.str (size w) r A) 4 t =
      some { t.goto t.regs (t.regs.pc + 4) with mem := mem' } := by
    rw [exec_strA (trap := linux.trap oracle) hA ha, hv, size_bytes, hv', hwr]
    rfl
  exact ⟨{ t.goto t.regs (t.regs.pc + 4) with mem := mem' }, by rw [runA_cons hh rfl e]; rfl,
    hR', hF, hout, rfl, rfl, rfl⟩

theorem binImm_spec {op : BinOp} {d n : Reg} {w : UInt64} {c : List Instr}
    (h : binImm op d n w = some c) : w.toNat < 4096 ∧
      ((∃ sub, op.eval = (if sub then (· - ·) else (· + ·)) ∧
        c = [.addImm true sub false d n (BitVec.ofNat 12 w.toNat) false]) ∨
      ∃ q, q ≠ .al ∧ q ≠ .nv ∧
        (∀ x, op.eval x w = if Cond.holds (addSub true true x w).2 q then 1 else 0) ∧
        c = cmpSetI q d n w) := by
  unfold binImm at h
  split at h
  · refine ⟨‹_›, ?_⟩
    split at h <;> cases h
    · exact Or.inl ⟨false, rfl, rfl⟩
    · exact Or.inl ⟨true, rfl, rfl⟩
    all_goals refine Or.inr ⟨_, by decide, by decide, fun x => ?_, rfl⟩
    all_goals obtain ⟨h1, h2, h3, h4⟩ := subs_cond x w
    · rw [h1]; simp [BinOp.eval]
    · rw [h2]; simp [BinOp.eval]
    · rw [h3]; simp [BinOp.eval]
    · rw [h4]; simp [BinOp.eval]
  · cases h

/-- `add`/`sub` of an immediate below 4096 sets `d` to `n op w` and changes no other register. -/
theorem run_binImm {op : BinOp} {d n : Reg} {w : UInt64} {c : List Instr} (hc : binImm op d n w = some c)
    {t : State} (hd : d ≠ 31) (hn : n ≠ 31) (hh : t.world.halted = false) (ha : t.regs.pc % 4 = 0) :
    ∃ t', runA oracle c t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧ t'.regs.x 31 = t.regs.x 31 ∧
      t'.regs.pc % 4 = 0 ∧ t'.regs.getZ d = op.eval (t.regs.getZ n) w ∧
      ∀ r, r ≠ d → t'.regs.getZ r = t.regs.getZ r := by
  obtain ⟨hw, ⟨sub, hop, rfl⟩ | ⟨q, hc1, hc2, hop, rfl⟩⟩ := binImm_spec hc
  rotate_left
  · have hd' : ¬ d = 31#5 := hd
    have hd'' : ¬ (31#5 : Reg) = d := fun e => hd' e.symm
    have hn' : ¬ n = 31#5 := hn
    simp [cmpSetI, runA_cons_eq, hh, ha, aligned_add4, exec, State.goto, hd', hd'',
      Regs.getZ, hn', Nat.mod_eq_of_lt hw]
    refine ⟨(cset_val _ _ ⟨hc1, hc2⟩).trans ?_, fun r h1 => by simp [h1]⟩
    rw [hop]
  have hd' : ¬ d = 31#5 := hd
  have hn' : ¬ n = 31#5 := hn
  have hv : (BitVec.ofNat 12 w.toNat).toNat.toUInt64 <<< (if false = true then 12 else 0) = w := by
    simp only [Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hw]; simp
  let v := (addSub true sub (t.regs.x n) w).1
  have e : exec (linux.trap oracle) (.addImm true sub false d n (BitVec.ofNat 12 w.toNat) false) 4 t =
      some (t.goto (t.regs.set d v) (t.regs.pc + 4)) := by
    simp only [exec, ha]; rw [hv]; rfl
  have hd'' : ¬ (31#5 : Reg) = d := fun e => hd' e.symm
  refine ⟨t.goto (t.regs.set d v) (t.regs.pc + 4), by rw [runA_cons hh rfl e]; rfl, rfl, rfl,
    by simp [hd''], aligned_add4 ha, ?_, fun r hr => by simp [Regs.getZ, hr]⟩
  simp only [goto_regs, Regs.getZ, Regs.set_x, ite_true, v, hop]
  rw [ite_eq_right hd, ite_eq_right hn]
  cases sub
  · exact addSub_add _ _
  · exact addSub_sub _ _

theorem binImm_W {k : Nat} {op : BinOp} {d n : Reg} {w : UInt64} {c : List Instr}
    (hc : binImm op d n w = some c) (hd : DstOk d) (hf : FreeK k d) : Plain k c := by
  have hd'' : ¬ (31#5 : Reg) = d := fun e => hd.1 e.symm
  have hd' : ¬ d = 31#5 := hd.1
  have h3 : ¬ (30#5 : Reg) = d := fun e => hd.2 e.symm
  refine Plain.of (S := [d]) ?_ ?_ (by simpa using hf)
  all_goals obtain ⟨-, ⟨sub, -, rfl⟩ | ⟨q, -, -, -, rfl⟩⟩ := binImm_spec hc
  all_goals simp [cmpSetI, plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes, zw,
    hd'', hd', h3]

theorem stImm_spec {w : Flat.Width} {ad : Addr} {v : UInt64} {c : List Instr}
    (h : stImm w ad v = some c) : v = 0 ∧ c = [.str (size w) 31 ad] := by
  unfold stImm at h; split at h
  · cases h; exact ⟨‹_›, rfl⟩
  · cases h

theorem src16_ne31 {k c : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (a : Operand) : (src k c 16 a).2 ≠ 31 := by
  cases a with
  | slot y =>
    by_cases h : y < k + c
    · simp only [src, h, ite_true]; exact loc_ne31 hk h
    · simp only [src, h, ite_false]; decide
  | imm _ => show (16 : Reg) ≠ 31; decide

end Imm

theorem ldr_W {k : Nat} (sz : Size) (d : Reg) (hd : DstOk d) (hf : FreeK k d) {A : Addr} :
    Plain k [.ldr sz d A] := by
  have hd' : ¬ d = 31#5 := hd.1
  have hd'' : ¬ (31#5 : Reg) = d := fun e => hd' e.symm
  have h3 : ¬ (30#5 : Reg) = d := fun e => hd.2 e.symm
  refine Plain.of (S := [d]) ?_ ?_ (by simpa using hf) <;>
    simp [plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes, zw, hd', hd'', h3]

theorem str_W {k : Nat} (sz : Size) (r : Reg) {A : Addr} : Plain k [.str sz r A] := by
  intro i hi; obtain rfl := List.mem_singleton.1 hi
  exact ⟨rfl, by simp [Instr.writes]⟩

theorem dst_ne {k c : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (x : Nat) :
    (if x < k + c then loc k x else (16 : Reg)) ≠ 31 := by
  split
  · exact loc_ne31 hk ‹_›
  · decide

theorem ldOk_low {k : Nat} {r : Reg} (h : r.toNat < 19 := by decide) : r.toNat < 19 + min k maxK := by
  omega

/-! ## The laws of the operations -/

/-- The operations of arm64 selection satisfy the shared operation laws at the convention
`conv k c`, for `k ≤ 10` preserved and `c ≤ 14` caller-saved register locations. -/
theorem selOps_laws' {k c : Nat} (hk : k ≤ 10 ∧ c ≤ 14) :
    (selOps k c mb pl).Laws linux (conv k c mb pl bt lf) (selector k c mb lvo pl ms Ps)
      (fun P fn ins => instrs k c mb lvo P 0 0 fn ins pl) where
  resolve_op _ _ _ := rfl
  defs_saves {P g x fn ins} hg hi hd hx hxF hne := Sel.abiSaves_defs hg hi hd hx hxF hne
  sel_mov := sel_mov k c
  sel_bin := sel_bin k c
  cnt_mov := cnt_mov k c
  cnt_bin := cnt_bin k c
  reg_get r x hx := (getZ_ne (loc_ne31 hk hx)).symm
  ra_keep (t : Regs) (t' : Regs) h := by
    show t'.x 30 = t.x 30
    have e : t'.getZ 30 = t.getZ 30 :=
      h (30 : Reg) (show (30 : Reg) ≠ 16 by decide) (show (30 : Reg) ≠ 17 by decide)
    rwa [getZ_ne (by decide), getZ_ne (by decide)] at e
  preg_inj x y hx hy h := loc_inj hk hx hy h
  preg_ne x hx := ⟨loc_ne (r := 16) hk hx (by decide), loc_ne (r := 17) hk hx (by decide)⟩
  ld_preg x hx := ldOk_loc hk hx
  ld_nil x o hx h := by
    cases o with
    | imm w => simp [selOps, ldTo, ldIsC, ldIs, immIs] at h
    | slot y =>
      simp only [selOps, ldTo] at h
      split at h
      · split at h
        · rename_i hy hb
          exact congrArg _ (loc_inj hk hy hx (by simpa using hb))
        · cases h
      · exact absurd h (List.ne_nil_of_length_pos (by simp [ldIsC, ldIs]))
  src_reg r o := by
    cases o with
    | imm w => exact Or.inl rfl
    | slot y =>
      show (src k c r (.slot y)).2 = r ∨ ∃ z, z < k + c ∧ (src k c r (.slot y)).2 = loc k z
      simp only [src]; split
      · exact Or.inr ⟨y, ‹_›, rfl⟩
      · exact Or.inl rfl
  ld0 := ldOk_low (r := 16)
  ld1 := ldOk_low (r := 17)
  r01 := show (17 : Reg) ≠ 16 by decide
  st_pos x r hx := by
    show 0 < (stTo k c x r).length
    simp [stTo, show ¬ x < k + c by simpa using hx, stIs]
  st0 := show (16 : Reg) ≠ 15 by decide
  st_src o := by
    show (src k c 16 o).2 ≠ 15
    cases o with
    | imm w => show (16 : Reg) ≠ 15; decide
    | slot y => simp only [src]; split
                · exact loc_ne hk ‹_› (by decide)
                · show (16 : Reg) ≠ 15; decide
  stBin _ := show (16 : Reg) ≠ 15 by decide
  bin_pos op _ _ _ := by cases op <;> exact Nat.succ_pos _
  binOk_src a b := by
    show (src k c 16 a).2 ≠ 9 ∧ (src k c 17 b).2 ≠ 9
    constructor
    · cases a with
      | imm w => show (16 : Reg) ≠ 9; decide
      | slot y => simp only [src]; split
                  · exact loc_ne hk ‹_› (by decide)
                  · show (16 : Reg) ≠ 9; decide
    · cases b with
      | imm w => show (17 : Reg) ≠ 9; decide
      | slot y => simp only [src]; split
                  · exact loc_ne hk ‹_› (by decide)
                  · show (17 : Reg) ≠ 9; decide
  binOk01 := show (16 : Reg) ≠ 9 ∧ (17 : Reg) ≠ 9 by decide
  binRes_preg _ _ _ := rfl
  straight_ld _ r o hr := straightC_all (ldTo_W (ldOk_dst hk.1 hr) (ldOk_freeK hk.1 hr) o)
  straight_src _ r o hr := straightC_all (src_W (ldOk_dst hk.1 hr) (ldOk_freeK hk.1 hr) o)
  straight_st _ x r _ := straightC_all (stTo_W hk x r)
  straight_bin _ op d n m hd := straightC_all (binR_W (ldOk_dst hk.1 hd) (ldOk_freeK hk.1 hd) n m op)
  ok_match hM := pc4 hM
  run_ld hM hok hr ho hm hsp hh ha hK :=
    run_ldTo hM hk (fnOk_frame hok).1 ⟨hm ▸ hM.region, fun _ _ _ => by rw [hm], hsp, hh, ha⟩
      (ldOk_dst hk.1 hr).1 ho hK
  run_src hM hok hr ho hm hsp hh ha hK :=
    run_src hM hk (fnOk_frame hok).1 ⟨hm ▸ hM.region, fun _ _ _ => by rw [hm], hsp, hh, ha⟩
      (ldOk_dst hk.1 hr).1 ho hK
  run_bin op d n m _ x y hd hnm hx hy hh ha := by
    obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := binR_correct (oracle := ‹_›) op (ldOk_dst hk.1 hd).1
      hnm.1 hnm.2 hx hy hh ha
    exact ⟨t', h1, h5, h6, h4, by show t'.regs.pc % 4 = 0; rw [h3]
                                  exact aligned_add ha (Nat.mul_mod_right 4 _), h2,
      fun z hz hzd _ => h7 _ hzd (loc_ne hk hz (by decide))⟩
  binKill_add := rfl
  kill_bin op x hx h := absurd h (by
    show loc k x ∉ (if op = .umod then [(9 : Reg)] else [])
    have : ¬ loc k x = 9#5 := loc_ne hk hx (r := 9) (by decide)
    split <;> simp [this])
  run_st {oracle _ _ _ lo _ _ m fn _ _ j t x r _} hM hok hr hkx hx hsp hh ha hw := by
    have hsm := (fnOk_frame hok).1
    have e : stTo k c x r = stIs (x - c) r := by simp [stTo, show ¬ x < k + c by simpa using hkx]
    have hsp' : t.regs.x 31 = m.regs.x 31 := hsp
    have hkx' : k + c ≤ x := by simpa using hkx
    obtain ⟨t', h1, h2, h3, -, h5⟩ := run_stIs (oracle := oracle) (x := x - c) (hsp'.trans hM.sp)
      (by rw [hsp']; exact sp16 hM) (by unfold maxFrame; omega) hr hh ha
      (by rw [show j + (x - c) = j + x - c by omega]; exact hw)
    refine ⟨t', by show runA oracle (stTo k c x r) t = _; rw [e]; exact h1, h2, h3, h5 31 (by decide),
      fun z hz => ?_⟩
    show t'.regs.getZ (loc k z) = t.regs.getZ (loc k z)
    unfold Regs.getZ
    rw [h5 _ (loc_ne hk hz (by decide))]
  run_stReg {oracle t x r} hx _ hh ha := by
    have hx' : x < k + c := hx
    show ∃ t', runA oracle (stTo k c x r) t = some t' ∧ _
    by_cases he : loc k x = r
    · have e : stTo k c x r = [] := by subst he; simp [stTo, hx']
      rw [e]
      exact ⟨t, rfl, rfl, rfl, rfl, by show t.regs.getZ (loc k x) = t.regs.getZ r; rw [he],
        fun _ _ => rfl⟩
    · have e : stTo k c x r = [mv (loc k x) r] := by simp [stTo, hx', beq_false_of_ne he]
      rw [e]
      obtain ⟨t', h1, h2, h3, h4, -, h6, h7⟩ := ops_run_mv (oracle := oracle) (r := r)
        (loc_ne31 hk hx') hh ha
      exact ⟨t', h1, h2, h3, h4, h6, h7⟩
  bin_add := rfl
  run_sym hr hD h := by
    obtain ⟨pre, h1, h2, h3, h4⟩ := ops_run_sym (ldOk_dst hk.1 hr) hD h
    exact ⟨pre, h1, h2, fun i hi => straightC (h3 i hi).1 fun q hq => by
      rw [(h3 i hi).2 q hq]; exact ldOk_freeK hk.1 hr, h4⟩
  straight_binI _ _ _ _ _ _ hc hd :=
    straightC_all (binImm_W hc (ldOk_dst hk.1 hd) (ldOk_freeK hk.1 hd))
  binI_pos _ _ _ _ c hc := by
    obtain ⟨-, ⟨-, -, rfl⟩ | ⟨-, -, -, -, rfl⟩⟩ := binImm_spec hc
    · exact Nat.one_pos
    · exact Nat.two_pos
  run_binI {oracle} op d n w c t x hc hd hn hx hh ha := by
    obtain ⟨a, rfl⟩ := hn
    obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := run_binImm (oracle := oracle) hc (ldOk_dst hk.1 hd).1
      (src16_ne31 hk a) hh ha
    exact ⟨t', h1, h2, h3, h4, h5, h6.trans (by rw [← hx]; rfl), fun z _ hzd _ => h7 _ hzd⟩

/-! ## The laws of loads and stores -/

/-- The index register of an access is `x16` or a location's. -/
theorem memIx_reg {k c : Nat} (a : Operand) (off : UInt64) :
    (memIx k c a off).2 = 16 ∨ ∃ y, y < k + c ∧ (memIx k c a off).2 = loc k y := by
  unfold memIx; split
  · cases a with
    | imm w => exact Or.inl rfl
    | slot y => simp only [src]; split
                · exact Or.inr ⟨y, ‹_›, rfl⟩
                · exact Or.inl rfl
  · exact Or.inl rfl

theorem memIx_ne31 {k c : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (a : Operand) (off : UInt64) :
    (memIx k c a off).2 ≠ 31 := by
  rcases memIx_reg a off with e | ⟨y, hy, e⟩ <;> rw [e]
  · decide
  · exact loc_ne31 hk hy

theorem dispA_base (w : Flat.Width) (n : Reg) (off : UInt64) : (dispA w n off).base = n := by
  unfold dispA; split
  · cases w <;> dsimp only
    · rfl
    · split <;> rfl
  · rfl

/-- `dispA` adds the offset that the index leaves out. -/
theorem dispA_ea (w : Flat.Width) (r : Regs) (n : Reg) (off : UInt64) :
    (dispA w n off).ea r (size w) = r.x n + (if dispOk off then off else 0) := by
  unfold dispA
  by_cases h : dispOk off = true
  · simp only [h, ite_true]
    simp only [dispOk, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
    cases w <;> dsimp only
    · simp only [size, Addr.ea]; congr 1
      apply UInt64.toNat_inj.1
      simp [Size.bytes]; omega
    · split
      · simp only [size, Addr.ea]; congr 1
        apply UInt64.toNat_inj.1
        simp [Size.bytes]; omega
      · simp only [Addr.ea]; congr 1
        apply UInt64.toNat_inj.1
        rw [sext_toNat (by omega)]
        simp [Nat.mod_eq_of_lt (show off.toNat < 512 by omega)]; omega
  · simp only [Bool.not_eq_true] at h
    simp [h, Addr.ea]

theorem memAd_base {k c : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (w : Flat.Width) (a : Operand)
    (off : UInt64) : (memAd k c w a off).base ≠ 31 := by
  unfold memAd; rw [dispA_base]; exact memIx_ne31 hk a off

theorem memAd_ea {k c : Nat} (hk : k ≤ 10 ∧ c ≤ 14) (w : Flat.Width) (a : Operand)
    (off : UInt64) (r : Regs) : (memAd k c w a off).ea r (size w) = (selOps k c mb pl).ea r a off := by
  show _ = r.getZ (memIx k c a off).2 + (if dispOk off then off else 0)
  unfold memAd; rw [dispA_ea, getZ_ne (memIx_ne31 hk a off)]

/-- The loads and stores of arm64 selection satisfy the shared memory laws at the convention
`conv k c`. -/
theorem selOps_memLaws' {k c : Nat} (hk : k ≤ 10 ∧ c ≤ 14) :
    (selOps k c mb pl).MemLaws linux (conv k c mb pl bt lf) (selector k c mb lvo pl ms Ps)
      (fun P fn ins => instrs k c mb lvo P 0 0 fn ins pl) where
  sel_load := sel_load k c
  sel_store := sel_store k c
  cnt_load := cnt_load k c
  cnt_store := cnt_store k c
  run_memX {oracle P AP symTab lo N s m fn f a j o off L is code} hM hok ho hr hen := by
    have hO := selOps_laws' (lvo := lvo) (mb := mb) (pl := pl) (ms := ms) (Ps := Ps) (bt := bt)
      (lf := lf) hk
    by_cases hd : dispOk off = true
    · -- The index is the operand's register, and the access adds the offset.
      have e : (selOps k c mb pl).memX o off = ops (src k c 16 o).1 := by
        simp [selOps, memX, memIx, hd]; rfl
      rw [e] at hr
      obtain ⟨is', rfl, hr'⟩ := resolveAt_ops_append hr
      rw [hO.resolveAt_op] at hr'; cases hr'
      obtain ⟨t, h1, h2, h3, h4, h5, h6, h7⟩ := hO.run_src (oracle := oracle) hM hok hO.ld0 ho rfl rfl
        hM.halted (hO.ok_match hM) ((Sel.Ops.Keeps.refl _).op _)
      refine ⟨_, t, rfl, by simp [selOps, memX, memIx, hd, ops]; rfl, hO.straight_src oracle _ o hO.ld0, h1, h2, h3, h4, h5,
        ?_, Sel.Ops.Keeps.of_others hO.ne_r0 h7⟩
      show t.regs.getZ (memIx k c o off).2 + (if dispOk off then off else 0) = _
      simp only [memIx, hd, ite_true]; rw [← h6]; rfl
    · -- The index is `x16 := o + off`, the shared `memPre`.
      have e : (selOps k c mb pl).memX o off = (selOps k c mb pl).memAt o off := by
        simp only [selOps, memX, memIx, hd, Sel.Ops.memAt, Sel.Ops.memPre, Bool.false_eq_true,
          ite_false, ops]; rfl
      rw [e] at hr
      obtain ⟨pre, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hO.run_memAt hM hok ho hr hen
      refine ⟨pre, t, h1, ?_, h3, h4, h5, h6, h7, h8, ?_, h10⟩
      · rw [h2, show (selOps k c mb pl).memXLen o off = ((selOps k c mb pl).memX o off).length from rfl,
          e]; simp [Sel.Ops.memAt, Sel.Ops.memLenAt]
      · show t.regs.getZ (memIx k c o off).2 + (if dispOk off then off else 0) = _
        simp only [memIx, hd, Bool.false_eq_true, ite_false]; rw [UInt64.add_zero]; exact h9
  ea_r1 t t' o off h := by
    have hix : Regs.getZ t' (memIx k c o off).2 = Regs.getZ t (memIx k c o off).2 := by
      apply h
      rcases memIx_reg o off with e | ⟨y, hy, e⟩ <;> rw [e]
      · show (16 : Reg) ≠ 17; decide
      · exact loc_ne hk hy (r := 17) (by decide)
    show Regs.getZ t' (memIx k c o off).2 + _ = Regs.getZ t (memIx k c o off).2 + _
    rw [hix]
  straight_ldW _ w d _ _ hd := straightC_all (ldr_W _ d (ldOk_dst hk.1 hd) (ldOk_freeK hk.1 hd))
  ldW_pos _ _ _ _ := Nat.one_pos
  straight_stW _ w r _ _ := straightC_all (str_W _ r)
  stW_pos _ _ _ _ := Nat.one_pos
  straight_stI _ _ _ _ _ _ hc := by
    obtain ⟨-, rfl⟩ := stImm_spec hc
    exact straightC_all (str_W _ _)
  stI_pos _ _ _ _ c hc := by obtain ⟨-, rfl⟩ := stImm_spec hc; exact Nat.one_pos
  run_ldW {oracle} w x o off t _ _ _ _ hR hDM hb hv hh ha := by
    obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := run_ldW_reg (oracle := oracle) w
      (memAd_base hk w o off)
      (d := (selOps k c mb pl).dst (k + c) x) (dst_ne hk x) hR hDM hb
      (by rw [memAd_ea (pl := pl) hk]; exact hv) hh ha
    exact ⟨t', h1, h2, h3, h4, h5, h6, fun z _ hz => h7 _ hz⟩
  run_stI {oracle} w v o off c t _ _ _ _ hc hR hDM hb hv hh ha := by
    obtain ⟨rfl, rfl⟩ := stImm_spec hc
    obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := run_stW_reg (oracle := oracle) (r := 31) (v := 0) w
      (memAd_base hk w o off) hR hDM hb
      (by rw [memAd_ea (pl := pl) hk]; exact hv) (by simp [Regs.getZ]) hh ha
    exact ⟨t', h1, h2, h3, h4, h5, h6, fun z _ => by
      show t'.regs.getZ _ = t.regs.getZ _; simp only [Regs.getZ, h7]⟩
  run_stW {oracle} w o off b t _ _ _ _ _ hR hDM hb hv hv' hh ha := by
    obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := run_stW_reg (oracle := oracle) w
      (memAd_base hk w o off)
      hR hDM hb (by rw [memAd_ea (pl := pl) hk]; exact hv) hv' hh ha
    exact ⟨t', h1, h2, h3, h4, h5, h6, fun z _ => by
      show t'.regs.getZ _ = t.regs.getZ _; simp only [Regs.getZ, h7]⟩

/-! ## The laws of system calls -/

theorem emit_eq (k c : Nat) : (selOps k c mb pl).emit = emit k c := by
  funext p; rcases p with ⟨d | d, r | r⟩ <;> rfl

theorem memTail_eq (k c : Nat) (n : UInt64) (o l : Operand) :
    (selOps k c mb pl).memMv (k + c) n o l = memTail k c n o l := by
  simp only [Sel.Ops.memMv, memTail, emit_eq]; rfl

theorem memAt_eq (k c : Nat) (a : Operand) (off : UInt64) :
    (selOps k c mb pl).memAt a off = memAddrR k c a off := by
  simp only [Sel.Ops.memAt, Sel.Ops.memPre, binOps_eq, memAddrR, ops]; rfl

/-- The code of a `write` or `read` of a buffer is the data address and `memTail`. -/
theorem sel_memTail {k c : Nat} {P : Lin.Prog} {i pc : Nat} {fn : Lin.Fn} {x : Nat}
    {sym : String} {n : UInt64} {o p l : Operand} {args : List Flat.ExtArg}
    (hs : (sym = "write" ∧ n = 64 ∧ args = [.word o, .mem p l]) ∨
      (sym = "read" ∧ n = 63 ∧ args = [.word o, .outMem p l])) {b : List SI}
    {d : List (String × List UInt8)} :
    selInstr k c mb lvo P i pc fn (.ext sym false x args) pl = .ok (b, d) ↔
      ∃ mv, (selOps k c mb pl).memMv (k + c) n o l = some mv ∧
        b = (selOps k c mb pl).memAt p 0 ++ (mv.map (selOps k c mb pl).op ++ (selOps k c mb pl).trapSI ::
          (stTo k c x 0).map (selOps k c mb pl).op) ∧ d = [] := by
  rw [memTail_eq, memAt_eq]
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [selInstr]
    cases memTail k c _ o l with
    | none => simp
    | some mv =>
      simp only [Except.ok.injEq, Prod.mk.injEq]
      constructor
      · rintro ⟨rfl, rfl⟩; exact ⟨mv, rfl, rfl, rfl⟩
      · rintro ⟨_, ⟨⟩, rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem len_trap {α : Type} (X Y Z : List α) (z : α) {n : Nat} (h : 0 < n) :
    (X ++ (Y ++ z :: Z)).length + (n - 1) = X.length + (Y.length + n + Z.length) := by
  simp; omega

/-- A Linux system call writes only `x0`. -/
theorem trap_regs {oracle : Oracle} {t t' : State} (h : linux.trap oracle t = some t') :
    ∃ v, t'.regs = t.regs.set 0 v := by
  unfold Abi.trap at h
  split at h
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, rfl⟩
  · cases h

theorem straightC_svc {k c : Nat} {oracle : Oracle} :
    Sel.StraightC (conv k c mb pl bt lf) linux oracle (.svc 0) := by
  have hx : ∀ s s' : State, exec (linux.trap oracle) (.svc 0) (Sel.ilen (A := arch) (.svc 0)) s = some s' →
      ∃ v, s'.regs.x = (s.regs.set 0 v).x := fun s s' h => by
    rw [ilen_valid rfl] at h
    by_cases ha : s.regs.pc % 4 = 0
    · simp only [exec, ha, ne_eq, not_true_eq_false, ite_false] at h
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨v, hv⟩ := trap_regs hu
      exact ⟨v, by simp [hv]⟩
    · simp [exec, ha] at h
  refine ⟨straight_svc 0, fun _ s s' h hB => ?_, fun s s' h => ?_⟩
  · show KeepsCaller k bt s'.regs
    obtain ⟨v, hv⟩ := hx s s' h
    cases bt with
    | main => trivial
    | ext _ _ regs =>
      intro y hy hy'
      have hy10 : y < 10 := hy'
      have hne : ¬ preg y = (0 : Reg) := fun e => by
        have := congrArg BitVec.toNat e; rw [preg_toNat hy10] at this; simp at this
      rw [hv]; simp only [Regs.set_x, hne, ite_false]; exact hB y hy hy'
  · obtain ⟨v, hv⟩ := hx s s' h
    show s'.regs.x 30 = s.regs.x 30
    rw [hv]; simp

/-- The registers of the Linux system-call model on arm64: the number in `x8`, the arguments in
`x0` to `x2` and the result in `x0`. -/
abbrev linuxRegs : LinuxRegs isa :=
  ⟨fun r => r.x 8, fun i r => r.x (BitVec.ofNat 5 i), fun v r => r.set 0 v⟩

/-- On arm64 Linux, `svc #0` runs the handler, writes the result into `x0` and keeps every other
location register. -/
theorem sysCall {k c : Nat} :
    (selOps k c mb).SysCall linux (conv k c mb {} bt lf) (selector k c mb lvo {} ms Ps) linuxRegs :=
  Sel.Ops.SysCall.one asm_laws laws (i := .svc 0) rfl (fun _ _ => rfl) rfl rfl (fun _ _ => rfl)
    (fun _ => straightC_svc) fun oracle (t : State) (t' : State) ha h => by
    obtain ⟨v, hv⟩ := trap_regs h
    have ha' : t.regs.pc % 4 = 0 := ha
    refine ⟨t'.goto t'.regs (t.regs.pc + 4), ?_, rfl, rfl,
      by show (t'.goto t'.regs (t.regs.pc + 4)).regs.getZ 0 = t'.regs.getZ 0; simp,
      by show (t'.goto t'.regs (t.regs.pc + 4)).regs.pc % 4 = 0; simpa using aligned_add4 ha',
      fun x hx hS => ?_⟩
    · show exec (linux.trap oracle) (.svc 0) (Sel.ilen (A := arch) (.svc 0)) t = _
      rw [ilen_valid rfl]; simp [exec, ha']; erw [h]; rfl
    have h0 : loc k x ≠ 0 := fun e => hS (by
      show loc k x ∈ [(8 : Reg), 0, 1, 2, 0] ++ [(1 : Reg), 2, 8]; rw [e]; simp)
    show (t'.goto t'.regs (t.regs.pc + 4)).regs.getZ (loc k x) = t.regs.getZ (loc k x)
    simp only [goto_regs]
    unfold Regs.getZ
    simp [hv, show ¬ loc k x = 0#5 from h0]

theorem Plain.low {k : Nat} {is : List Instr} (hp : ∀ i ∈ is, plain i = true)
    (hw : ∀ i ∈ is, ∀ q ∈ i.writes, q.toNat < 19) : Plain k is :=
  fun i hi => ⟨hp i hi, fun q hq => Or.inl (by have := hw i hi q hq; omega)⟩

theorem immIs_W {k : Nat} {d : Reg} (hd : d.toNat < 19) (w : UInt64) : Plain k (immIs d w) := by
  have hd' : DstOk d := ⟨fun e => by subst e; simp at hd, fun e => by subst e; simp at hd⟩
  refine Plain.of (S := [d]) (immIs_plain hd' w) ?_ (by simp [FreeK]; omega)
  intro i hi q hq
  simp only [immIs, List.mem_cons, List.mem_map, List.mem_filter] at hi
  rcases hi with rfl | ⟨_, _, rfl⟩ <;> simp [Instr.writes, zw] at hq <;> simp [hq.2]

theorem slotAddr_W {k : Nat} {d : Reg} (hd : d.toNat < 19) (x : Nat) : Plain k (slotAddr d x) := by
  have hd' : DstOk d := ⟨fun e => by subst e; simp at hd, fun e => by subst e; simp at hd⟩
  refine Plain.of (S := [d]) (slotAddr_plain hd' x) ?_ (by simp [FreeK]; omega)
  unfold slotAddr; split <;> simp [Instr.writes]

/-- The system calls of arm64 selection satisfy the shared system-call laws at the convention
`conv k c` on Linux. -/
theorem selOps_ext' {k c : Nat} (hk : k ≤ 10 ∧ c ≤ 14) :
    (selOps k c mb).ExtLaws linux (conv k c mb {} bt lf) (selector k c mb lvo {} ms Ps)
      (fun P fn ins => instrs k c mb lvo P 0 0 fn ins) where
  linux := ⟨16, Abi.a64LinuxStackTop, _, ⟨fun r => r.x 8, fun i r => r.x (BitVec.ofNat 5 i),
      fun v r => r.set 0 v⟩, rfl, fun _ => rfl,
    fun i _ hi => by match i, hi with | 0, _ | 1, _ | 2, _ => rfl, sysCall⟩
  sys_pos := ⟨Nat.one_pos, Nat.one_pos⟩
  nums := show LinuxNums.a64.read ≠ LinuxNums.a64.exit ∧ LinuxNums.a64.read ≠ LinuxNums.a64.write ∧
    LinuxNums.a64.write ≠ LinuxNums.a64.exit by decide
  nodup := show [(8 : Reg), 0, 1, 2].Nodup by decide
  r1_sys := show (17 : Reg) ∉ [(8 : Reg), 0, 1, 2, 0] ++ [(1 : Reg), 2, 8] by decide
  preg_rd x hx := loc_ne (r := 16) hk hx (by decide)
  kill_sys x hx h := by
    simp only [conv_k, conv_c] at hx ⊢
    have h' : loc k x ∈ [(8 : Reg), 0, 1, 2, 0] ++ [(1 : Reg), 2, 8] := h
    have e : (loc k x).toNat = 8 ∨ (loc k x).toNat = 0 ∨ (loc k x).toNat = 1 ∨
        (loc k x).toNat = 2 := by
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h'
      rcases h' with (e | e | e | e | e) | (e | e | e) <;> simp [e]
    rw [loc_toNat hk.1] at e
    have hxk : k ≤ x ∧ (x - k = 13 ∨ x - k = 0 ∨ x - k = 1 ∨ x - k = 2) := by
      split at e <;> (try split at e) <;> (try split at e) <;> omega
    refine ⟨hxk.1, fun _ _ _ _ => ?_⟩
    have hc : x - k < c := by omega
    simp only [conv, cls, RegAlloc.Alloc.Classes.across, hxk.1, hx, decide_true, Bool.true_and]
    rcases hxk.2 with e | e | e | e <;> rw [e] at hc ⊢ <;> simp [List.mem_filter, hc]
  ld_nr := ldOk_low (r := 8)
  ld_arg i hi := by
    show (BitVec.ofNat 5 i).toNat < 19 + min k maxK
    match i, hi with | 0, _ | 1, _ | 2, _ => exact ldOk_low
  st_res := show (0 : Reg) ≠ 15 by decide
  st_rd := show (16 : Reg) ≠ 15 by decide
  straight_mv _ d _ hd := straightC_all (mv_W (ldOk_dst hk.1 hd) (ldOk_freeK hk.1 hd))
  run_mv hd hh ha := ops_run_mv (ldOk_dst hk.1 hd).1 hh ha
  straight_rdPre _ x := straightC_all (((stIs_W _ _).append (slotAddr_W (by decide) _)).append
    (immIs_W (by decide) _) |>.append (immIs_W (by decide) _))
  straight_rdFix _ x := straightC_all ((ldIs_W (by decide) freeK_low _).append (Plain.low
    (by simp [plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes, zw])
    (by simp [Instr.writes, zw])))
  run_rdPre {oracle _ _ _ lo N _ m fn _ _ j t x _} hM hok hkx hx hm hsp hh hOk hwz := by
    have hsm := (fnOk_frame hok).1
    have hsp' : t.regs.x 31 = m.regs.x 31 := hsp
    have hkx' : k + c ≤ x := by simpa using hkx
    have e : j + (x - c) = j + x - c := by omega
    obtain ⟨t', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := ops_run_rdPre (oracle := oracle) (x := x - c)
      (hsp'.trans hM.sp) (by rw [hsp']; exact sp16 hM) (by unfold maxFrame; omega) hh hOk
      (by rw [hm, e]; exact hwz)
    rw [e] at h7
    refine ⟨t', h1, h2, h3, h4, h5, h6, h7, h8, h9, fun z hz hS => ?_⟩
    have hS' : ∀ r : Reg, r ∈ [(8 : Reg), 0, 1, 2, 0] ++ [(1 : Reg), 2, 8] → loc k z ≠ r := fun r hr e =>
      hS (by show loc k z ∈ [(8 : Reg), 0, 1, 2, 0] ++ [(1 : Reg), 2, 8]; rw [e]; exact hr)
    show t'.regs.getZ (loc k z) = t.regs.getZ (loc k z)
    unfold Regs.getZ
    rw [h10 _ (loc_ne hk hz (by decide)) (hS' 1 (by simp)) (hS' 2 (by simp)) (hS' 8 (by simp))]
  run_rdFix {oracle _ _ _ lo N _ m fn _ _ j t x} hM hok hkx hx hR hsp hh hOk := by
    have hsm := (fnOk_frame hok).1
    have hsp' : t.regs.x 31 = m.regs.x 31 := hsp
    have hkx' : k + c ≤ x := by simpa using hkx
    have := slot_room hM hx hkx'
    obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := ops_run_rdFix (oracle := oracle) (x := x - c)
      (hsp'.trans hM.sp) (by rw [hsp']; exact sp16 hM) (by omega) (by omega) hR hh hOk
    rw [show j + (x - c) = j + x - c by omega] at h6
    refine ⟨t', h1, h2, h3, h4, h5, h6, fun z hz _ => ?_⟩
    show t'.regs.getZ (loc k z) = t.regs.getZ (loc k z)
    unfold Regs.getZ
    rw [h7 _ (loc_ne hk hz (by decide))]
  sel_exit P i pc fn x o := by
    show _ = Except.ok (ops (ldTo k c 0 o ++ (ldTo k c 8 (.imm 93) ++ [])) ++ (Plat.trap {}) :: ops (stTo k c x 0), [])
    simp [selector, selInstr, ops, ldTo, ldIsC, ldIs]
  cnt_exit P fn x o := by
    show _ = (ldTo k c 0 o ++ (ldTo k c 8 (.imm 93) ++ [])).length + 1
    simp [instrs, ldTo, ldIsC, ldIs]
    first | rfl | decide | simp [immIs, half]
  sel_write P i pc fn x o bs b d h := by
    simp only [selector, selInstr] at h
    split at h
    · cases h
      refine ⟨by assumption, rfl, ?_⟩
      show _ = ops (ldTo k c 0 o) ++ symAddr 1 _ ++ (ops (ldTo k c 2 (.imm (UInt64.ofNat bs.length)) ++
        (ldTo k c 8 (.imm 64) ++ [])) ++ (Plat.trap {}) :: ops (stTo k c x 0))
      simp [ops, ldTo, ldIsC, ldIs]
    · cases h
  cnt_write P fn x o bs := by
    show _ = (ldTo k c 0 o).length + 2 + ((ldTo k c 2 (.imm (UInt64.ofNat bs.length)) ++
      (ldTo k c 8 (.imm 64) ++ [])).length + 1 + (stTo k c x 0).length)
    simp [instrs, ldTo, ldIsC, ldIs]
  sel_writeMem P i pc fn x o p l b d h :=
    (sel_memTail (lvo := lvo) (mb := mb) (P := P) (i := i) (pc := pc) (fn := fn) (Or.inl ⟨rfl, rfl, rfl⟩)).1 h
  sel_readMem P i pc fn x o p l b d h :=
    (sel_memTail (lvo := lvo) (mb := mb) (P := P) (i := i) (pc := pc) (fn := fn) (Or.inr ⟨rfl, rfl, rfl⟩)).1 h
  cnt_writeMem P fn x o p l mv _ h := by
    have e := (sel_memTail (lvo := none) (mb := mb) (pl := {}) (k := k) (c := c) (P := P) (i := 0) (pc := 0)
      (fn := fn) (x := x) (p := p) (Or.inl ⟨rfl, rfl, rfl⟩)).2 ⟨_, h, rfl, rfl⟩
    show (match selInstr k c mb none P 0 0 fn _ {} with
      | .ok (b, _) => b.length + (1 - 1) | .error _ => 0) = _
    rw [e]; dsimp only
    refine (len_trap _ _ _ _ Nat.one_pos).trans ?_
    first | (simp [Sel.Ops.memAt, Sel.Ops.memLenAt, selOps]; done) | (erw [List.length_map, List.length_map, List.length_map]; rfl) | (simp [Sel.Ops.memAt, Sel.Ops.memLenAt, selOps]; rfl)
  cnt_readMem P fn x o p l mv _ h := by
    have e := (sel_memTail (lvo := none) (mb := mb) (pl := {}) (k := k) (c := c) (P := P) (i := 0) (pc := 0)
      (fn := fn) (x := x) (p := p) (Or.inr ⟨rfl, rfl, rfl⟩)).2 ⟨_, h, rfl, rfl⟩
    show (match selInstr k c mb none P 0 0 fn _ {} with
      | .ok (b, _) => b.length + (1 - 1) | .error _ => 0) = _
    rw [e]; dsimp only
    refine (len_trap _ _ _ _ Nat.one_pos).trans ?_
    first | (simp [Sel.Ops.memAt, Sel.Ops.memLenAt, selOps]; done) | (erw [List.length_map, List.length_map, List.length_map]; rfl) | (simp [Sel.Ops.memAt, Sel.Ops.memLenAt, selOps]; rfl)
  sel_read P i pc fn x o b d h := by
    simp only [selector, selInstr] at h
    split at h
    · cases h
    · cases h
      rename_i hx
      refine ⟨Nat.le_of_not_lt hx, rfl, ?_⟩
      show _ = ops (ldTo k c 0 o ++ (stIs (x - c) 31 ++ slotAddr 1 (x - c) ++ immIs 2 1 ++
        immIs 8 63)) ++ (Plat.trap {}) :: ops ((ldIs 16 (.slot (x - c)) ++
        [Instr.addImm true true true 31 0 1 false, Instr.csel .csinv true 16 16 31 .eq]) ++
        stTo k c x 16)
      simp [stTo, hx, ops]
  cnt_read P fn x o := by
    show _ = (ldTo k c 0 o ++ (stIs (x - c) 31 ++ slotAddr 1 (x - c) ++ immIs 2 1 ++
      immIs 8 63)).length + 1 + ((ldIs 16 (.slot (x - c)) ++
      [Instr.addImm true true true 31 0 1 false, Instr.csel .csinv true 16 16 31 .eq]) ++
      stTo k c x 16).length
    simp [instrs]

/-! ## The laws of jumps and branches -/

/-- With silent jumps on, every silent instruction is selected to no code: a `tick`, a move of a
location to itself and a silent jump. -/
theorem selInstr_silent {k c : Nat} {mb : Sel.Flags} (hj : mb.jumps = true) {P : Lin.Prog}
    {i q : Nat} {fn : Lin.Fn} {ins : Lin.Instr} {b : List SI} {d : List (String × List UInt8)}
    (hc : fn.code[q]? = some ins) (hs : Sel.silentAt fn.code q = true)
    (h : (selector k c mb lvo pl ms Ps).instr P i q fn ins = .ok (b, d)) : b = [] := by
  have hh := Sel.silentHead_of hc hs
  simp only [selector] at h
  cases ins with
  | mov x o =>
    cases o with
    | slot y =>
      simp only [Sel.silentHead, beq_iff_eq] at hh
      subst hh
      simp only [selInstr] at h
      split at h
      · simp [ldTo, *] at h; obtain ⟨rfl, -⟩ := h; rfl
      · simp at h; obtain ⟨rfl, -⟩ := h; rfl
    | imm => simp [Sel.silentHead] at hh
  | jmp l | jz o l | jcmp cs l =>
    simp only [Sel.silentHead] at hh
    simp only [selInstr, hj, Sel.jumpSilent, hh, Bool.true_and, Sel.BrOps.jmpBlock,
      Sel.BrOps.jcmpBlock, ite_true] at h
    cases h; rfl
  | tick t => simp only [selInstr] at h; cases h; rfl
  | _ => simp [Sel.silentHead] at hh

theorem holds_invert (fl : Flags) {cnd : Cond} (h : cnd ≠ .al ∧ cnd ≠ .nv) :
    cnd.invert.holds fl = !cnd.holds fl := by
  cases cnd <;> simp at h <;> cases fl with
  | mk n z c v => cases n <;> cases z <;> cases c <;> cases v <;> decide

/-- After `cmp x, y`, the condition `brCond swap op` holds exactly when the comparison of `x`
with `y`, or of `y` with `x` when `swap`, holds. -/
theorem cond_br {swap : Bool} {op : BinOp} {cnd : Cond} (h : brCond swap op = some cnd)
    (x y : UInt64) :
    Cond.holds (addSub true true x y).2 cnd = Sel.cmpVal swap op x y ∧ cnd ≠ .al ∧ cnd ≠ .nv := by
  unfold Sel.cmpVal
  have hc := subs_cond x y
  have hhi : Cond.holds (addSub true true x y).2 .hi = decide (y < x) := by
    simp only [Cond.holds, subs_z, subs_c]; grind
  have hcs : Cond.holds (addSub true true x y).2 .cs = decide (y ≤ x) := by
    simp only [Cond.holds, subs_c]
  cases op <;> simp only [brCond, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    cases swap <;> simp only [ite_true, ite_false, Bool.false_eq_true, BinOp.eval, hhi, hcs, hc]
  all_goals (refine ⟨?_, by decide, by decide⟩; clear hc hhi hcs; simp only [apply_ite (· != (0 : UInt64))]; simp; try grind)

/-- A `b.cond` on the opposite of the condition of a comparison, after a `cmp` of `x` with `y`,
falls through when the comparison holds and reaches its label otherwise. -/
theorem brRun_bcond {k c : Nat} {oracle : Oracle} {swap : Bool} {op : BinOp}
    {cnd : Cond} (hcc : brCond swap op = some cnd) {t : State} {x y : UInt64}
    (ha : t.regs.pc % 4 = 0) (hfl : t.regs.flags = (addSub true true x y).2) :
    (selOps k c mb pl).BrStep (conv k c mb pl bt lf) linux oracle
      (fun l => .fix .cond19 (.bcond ((brCond swap op).getD .eq).invert 0) (.label l))
      (Sel.cmpVal swap op x y) t := by
  intro ρ p q l i e hri hρ hei hpc
  simp only [hcc, Option.getD_some] at hri
  obtain ⟨T, imm, hT, rfl, hreach⟩ := resolve_bcond hri
  rw [hρ] at hT; cases hT
  obtain ⟨-, rfl⟩ := isa_encode hei
  obtain ⟨hcv, hbr⟩ := cond_br hcc x y
  have hp : t.regs.pc = p := hpc
  refine ⟨t.goto t.regs (if cnd.invert.holds t.regs.flags then t.regs.pc + (sext imm <<< 2)
    else t.regs.pc + 4), exec_bcond (trap := linux.trap oracle) (n := (bytes (.bcond cnd.invert imm)).length) ha _ _,
    rfl, rfl, rfl, fun _ => rfl, fun _ h => h, ?_, fun hv => ?_⟩
  · show (if _ then _ else _) = _
    rw [holds_invert _ hbr, hfl, hcv, hp, hreach, bytes_length]
    cases Sel.cmpVal swap op x y <;> rfl
  · show (t.goto t.regs _).regs.pc % 4 = 0
    rw [goto_regs, holds_invert _ hbr, hfl, hcv, hv]
    exact aligned_add4 ha

theorem cmpI_W {k : Nat} (n : Reg) (imm : BitVec 12) :
    Plain k [.addImm true true true 31 n imm false] :=
  Plain.low (by simp [plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes, zw])
    (by simp [Instr.writes, zw])

theorem cmpR_W {k : Nat} (n m : Reg) : Plain k [.addReg true true true 31 n m] :=
  Plain.low (by simp [plain, Instr.valid, Instr.branches, Instr.isTrap, Instr.writes, zw])
    (by simp [Instr.writes, zw])

/-- The jumps and branches of arm64 selection satisfy the shared branch laws at the convention
`conv k c`. -/
theorem brOps_laws' {k c : Nat} :
    (selOps k c mb pl).BrLaws (brOps k c) linux (conv k c mb pl bt lf) (selector k c mb lvo pl ms Ps)
      (fun P i pc fn ins => instrs k c mb lvo P i pc fn ins pl) mb.jumps where
  r0 := rfl
  r1 := rfl
  op := rfl
  src := rfl
  sel_jmp _ _ _ _ _ := rfl
  sel_jcmp _ _ _ _ _ _ := rfl
  cnt_jmp _ _ _ _ _ := rfl
  cnt_jcmp _ _ _ _ _ _ := rfl
  sel_silent hj _ _ _ _ _ _ _ hc hs h := selInstr_silent hj hc hs h
  straight_cmpI _ swap op r w c h := by
    simp only [brOps, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨-, _, -, rfl⟩ := h
    exact straightC_all (cmpI_W _ _)
  straight_cmpR _ swap op r r' c h := by
    simp only [brOps, Option.map_eq_some_iff] at h
    obtain ⟨_, -, rfl⟩ := h
    exact straightC_all (cmpR_W _ _)
  run_cmpI {oracle swap op r w c t} h hr hh ha := by
    simp only [brOps, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨hw, cnd, hcc, rfl⟩ := h
    have hv : (BitVec.ofNat 12 w.toNat).toNat.toUInt64 <<< (if false = true then 12 else 0) = w := by
      simp only [Bool.false_eq_true, ite_false, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt hw]; simp
    have e : exec (linux.trap oracle) (.addImm true true true 31 r (BitVec.ofNat 12 w.toNat) false) 4 t =
        some (State.goto t { t.regs with flags := (addSub true true (t.regs.x r) w).2 }
          (t.regs.pc + 4)) := by
      simp only [exec, show t.regs.pc % 4 = 0 from ha]; rw [hv]; simp [Regs.setZ]
    refine ⟨_, (runA_cons hh rfl e).trans (runA_nil oracle _), rfl, rfl, aligned_add4 ha,
      fun _ _ => rfl, ?_⟩
    rw [show (selOps k c mb pl).get t.regs r = t.regs.x r from getZ_ne (ldOk_dst' hr)]
    exact Sel.Ops.BrStep.run laws (brRun_bcond hcc (aligned_add4 ha) rfl)
  run_cmpR {oracle swap op r o c t} h _ hh ha _ := by
    simp only [brOps, Option.map_eq_some_iff] at h
    obtain ⟨cnd, hcc, rfl⟩ := h
    have e : exec (linux.trap oracle) (.addReg true true true 31 r (src k c 17 o).2) 4 t =
        some (State.goto t { t.regs with flags := (addSub true true (t.regs.getZ r)
          (t.regs.getZ (src k c 17 o).2)).2 } (t.regs.pc + 4)) := by
      simp only [exec, show t.regs.pc % 4 = 0 from ha]; rfl
    exact ⟨_, (runA_cons hh rfl e).trans (runA_nil oracle _), rfl, rfl, aligned_add4 ha,
      fun _ _ => rfl, Sel.Ops.BrStep.run laws (brRun_bcond (x := t.regs.getZ r)
        (y := t.regs.getZ (src k c 17 o).2) hcc (aligned_add4 ha) rfl)⟩
  run_jmp {oracle t} ha := by
    intro ρ p q l i e hri hρ hei hpc
    obtain ⟨T, imm, hT, rfl, hreach⟩ := resolve_b hri
    rw [hρ] at hT; cases hT
    obtain ⟨-, rfl⟩ := isa_encode hei
    have hp : t.regs.pc = p := hpc
    refine ⟨State.goto t t.regs (t.regs.pc + (sext imm <<< 2)),
      exec_b (trap := linux.trap oracle) (n := (bytes (.b false imm)).length) ha _,
      rfl, rfl, rfl, fun _ => rfl, fun _ h => h, ?_, nofun⟩
    show _ + _ = _
    rw [hp, hreach]; rfl

end Millipede.A64.CSel

namespace Millipede.A64

/-- The operations of arm64 selection satisfy the shared operation laws at the convention
`conv k c`, for the numbers of register locations that the selector accepts. -/
theorem selOps_laws {k c : Nat} {mb : Sel.Flags} {lvo : Option RegAlloc.LiveSets} {bt : Sel.Bottom}
    {lf : RegAlloc.LiveFn} {ms : String} {Ps : Lin.Prog} (hk : KC k c) :
    (selOps k c mb).Laws linux (conv k c mb {} bt lf) (selector k c mb lvo {} ms Ps)
      (fun P fn ins => instrs k c mb lvo P 0 0 fn ins) :=
  CSel.selOps_laws' hk

/-- The loads and stores of arm64 selection satisfy the shared memory laws at the convention
`conv k c`, for the numbers of register locations that the selector accepts. -/
theorem selOps_memLaws {k c : Nat} {mb : Sel.Flags} {lvo : Option RegAlloc.LiveSets}
    {bt : Sel.Bottom} {lf : RegAlloc.LiveFn} {ms : String} {Ps : Lin.Prog} (hk : KC k c) :
    (selOps k c mb).MemLaws linux (conv k c mb {} bt lf) (selector k c mb lvo {} ms Ps)
      (fun P fn ins => instrs k c mb lvo P 0 0 fn ins) :=
  CSel.selOps_memLaws' hk

/-- The system calls of arm64 selection satisfy the shared system-call laws at the convention
`conv k c` on Linux, for the numbers of register locations that the selector accepts. -/
theorem extLaws {k c : Nat} {mb : Sel.Flags} {lvo : Option RegAlloc.LiveSets} {bt : Sel.Bottom}
    {lf : RegAlloc.LiveFn} {ms : String} {Ps : Lin.Prog} (hk : KC k c) :
    (selOps k c mb).ExtLaws linux (conv k c mb {} bt lf) (selector k c mb lvo {} ms Ps)
      (fun P fn ins => instrs k c mb lvo P 0 0 fn ins) :=
  CSel.selOps_ext' hk

/-- The jumps and branches of arm64 selection satisfy the shared branch laws at the convention
`conv k c`. -/
theorem brLaws {k c : Nat} {mb : Sel.Flags} {lvo : Option RegAlloc.LiveSets} {bt : Sel.Bottom}
    {lf : RegAlloc.LiveFn} {ms : String} {Ps : Lin.Prog} :
    (selOps k c mb).BrLaws (brOps k c) linux (conv k c mb {} bt lf) (selector k c mb lvo {} ms Ps)
      (fun P i pc fn ins => instrs k c mb lvo P i pc fn ins) mb.jumps :=
  CSel.brOps_laws'

end Millipede.A64
