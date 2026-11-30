module

public import Millipede.Target.RV64.Select
public import Millipede.Target.SelRun

@[expose] public section

/-!
# Correctness of the RV64 selector's straight-line pieces

Most of the selected code computes into registers with instructions that neither branch, store
nor trap. `Instr.alu` gives such an instruction's destination and value as a function of the
registers, and `aluRun` runs a list of them on the register file alone. `runIs_aluRun` says that
the machine runs such a list in one step per instruction, to the registers of `aluRun` with `pc`
advanced by 4 per instruction and memory and world unchanged.

On top of this, the module proves the values that the selector's pieces compute: `li d w` puts `w`
into `d` and changes no other register, and `binR d n m op` puts `n op m` into `d` and changes no
register but `d` and `t2`, where the division's mask makes a zero divisor give zero.
-/

namespace Millipede.RV64

/-- The destination and value of an instruction that only computes into a register. -/
def Instr.alu : Instr → Option (Reg × ((Reg → UInt64) → UInt64))
  | .lui d imm => some (d, fun _ => upper imm)
  | .opImm o d a imm => some (d, fun g => o.alu.eval (g a) (sext imm))
  | .shImm o d a sh => some (d, fun g => o.alu.eval (g a) sh.toNat.toUInt64)
  | .addiw d a imm => some (d, fun g => sext ((g a + sext imm).toBitVec.setWidth 32))
  | .op o d a b => some (d, fun g => o.eval (g a) (g b))
  | .mop o d a b => some (d, fun g => o.eval (g a) (g b))
  | _ => none

/-- Runs instructions that only compute into registers on a register file. -/
def aluRun : List Instr → Regs → Option Regs
  | [], r => some r
  | i :: is, r =>
    match i.alu with
    | some (d, f) => aluRun is (r.set d (f r.get))
    | none => none

theorem aligned_add {p : UInt64} {k : Nat} (h : p % 4 = 0) (hk : k % 4 = 0) :
    (p + UInt64.ofNat k) % 4 = 0 := by grind

theorem exec_alu {trap : State → Option State} {i : Instr} {d : Reg}
    {f : (Reg → UInt64) → UInt64} (hi : i.alu = some (d, f)) (n : Nat) {s : State}
    (ha : s.regs.pc % 4 = 0) :
    exec trap i n s = some (s.goto (s.regs.set d (f s.regs.get)) (s.regs.pc + 4)) := by
  cases i <;> simp only [Instr.alu, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hi <;>
    obtain ⟨rfl, rfl⟩ := hi <;> simp [exec, ha]

theorem aluRun_pc : ∀ {is : List Instr} {r r' : Regs}, aluRun is r = some r' → r'.pc = r.pc
  | [], r, r', h => by cases h; rfl
  | i :: is, r, r', h => by
    simp only [aluRun] at h
    split at h
    · exact (aluRun_pc h).trans (Regs.set_pc ..)
    · cases h

theorem aluRun_pcset (p : UInt64) : ∀ {is : List Instr} {r r' : Regs}, aluRun is r = some r' →
    aluRun is { r with pc := p } = some { r' with pc := p }
  | [], r, r', h => by cases h; rfl
  | i :: is, r, r', h => by
    simp only [aluRun] at h ⊢
    split at h
    · rename_i d f _
      have e : ({ r with pc := p } : Regs).set d (f ({ r with pc := p } : Regs).get) =
          { r.set d (f r.get) with pc := p } := by
        unfold Regs.set Regs.get; split <;> rfl
      rw [e]; exact aluRun_pcset p h
    · cases h

/-- The machine runs instructions that only compute into registers as `aluRun` does. -/
theorem runIs_aluRun {oracle : Oracle} :
    ∀ {is : List Instr} {s : State} {r' : Regs}, aluRun is s.regs = some r' →
      s.world.halted = false → s.regs.pc % 4 = 0 →
      Sel.runIs (A := arch) linux oracle is s =
        some (s.goto r' (s.regs.pc + UInt64.ofNat (4 * is.length)))
  | [], s, r', h, _, _ => by cases h; cases s; simp [Sel.runIs, State.goto]; rfl
  | i :: is, s, r', h, hh, ha => by
    simp only [aluRun] at h
    split at h
    · rename_i d f hi
      have he := exec_alu (trap := linux.trap oracle) hi (Sel.ilen (A := arch) i) ha
      have e1 : Sel.runIs (A := arch) linux oracle (i :: is) s =
          Sel.runIs (A := arch) linux oracle is (s.goto (s.regs.set d (f s.regs.get)) (s.regs.pc + 4)) :=
        Sel.runIs_cons (A := arch) linux hh he
      refine e1.trans ?_
      have ha' : (s.regs.pc + 4) % 4 = 0 := aligned_add (k := 4) ha rfl
      refine (runIs_aluRun (s := s.goto (s.regs.set d (f s.regs.get)) (s.regs.pc + 4))
        (aluRun_pcset _ h) hh (by simpa [State.goto] using ha')).trans ?_
      simp only [State.goto, List.length_cons]
      congr 3
      rw [UInt64.add_assoc]; congr 1
      apply UInt64.toNat_inj.mp; simp [UInt64.toNat_add, UInt64.toNat_ofNat]; omega
    · cases h

theorem aluRun_append : ∀ (xs ys : List Instr) (r : Regs),
    aluRun (xs ++ ys) r = (aluRun xs r).bind (aluRun ys)
  | [], _, _ => rfl
  | i :: xs, ys, r => by
    simp only [List.cons_append, aluRun]
    split
    · exact aluRun_append xs ys _
    · rfl

/-- A 12-bit field read as a signed immediate. -/
theorem sext12 (v : Nat) (hv : v < 4096) :
    (sext (BitVec.ofNat 12 v)).toNat = if v < 2048 then v else v + (2 ^ 64 - 4096) := by
  simp only [sext, UInt64.toNat_ofBitVec, BitVec.toNat_signExtend, BitVec.toNat_ofNat,
    BitVec.msb_eq_decide, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hv]
  have : v % 2 ^ 64 = v := Nat.mod_eq_of_lt (by omega)
  by_cases h : v < 2048 <;> simp [h, this] <;> omega

theorem sext_small {v : Nat} (hv : v < 2048) : sext (BitVec.ofNat 12 v) = UInt64.ofNat v := by
  apply UInt64.toNat_inj.mp
  have : UInt64.size = 2 ^ 64 := rfl
  rw [sext12 v (by omega), if_pos hv, UInt64.toNat_ofNat_of_lt' (by omega)]

/-- A register written by `aluRun` of one instruction. -/
theorem get_set_eq {r : Regs} {d k : Reg} {v : UInt64} (hd : d ≠ 0) (hk : k = d) :
    (r.set d v).get k = v := by
  subst hk; rw [Regs.get_set, if_pos ⟨hd, rfl⟩]

theorem get_set_ne {r : Regs} {d k : Reg} {v : UInt64} (hk : k ≠ d) :
    (r.set d v).get k = r.get k := by
  simp [hk]

end Millipede.RV64

namespace Millipede.RV64.Select

open Flat (BinOp)

/-- `li d w` puts `w` into `d` and changes no other register. -/
theorem li_small {d : Reg} {w : UInt64} (hd : d ≠ 0) (hs : small w = true) (r : Regs) :
    aluRun (li d w) r = some (r.set d w) := by
  simp only [li, hs, ite_true, aluRun, Instr.alu, addi, ImmOp.alu, AluOp.eval, Regs.get_zero,
    UInt64.zero_add]
  congr 2
  simp only [small, Bool.or_eq_true, decide_eq_true_eq] at hs
  apply UInt64.toNat_inj.mp
  have := w.toNat_lt
  rw [show BitVec.ofNat 12 w.toNat = BitVec.ofNat 12 (w.toNat % 4096) from
    BitVec.eq_of_toNat_eq (by simp), sext12 _ (Nat.mod_lt _ (by decide))]
  split <;> omega

theorem liRounds_val {d : Reg} (hd : d ≠ 0) (w : UInt64) :
    ∀ n, n ≤ 5 → ∀ (r : Regs), r.get d = UInt64.ofNat (w.toNat / 2 ^ 55) →
      ∃ r', aluRun (liRounds d w n) r = some r' ∧ r'.get d = UInt64.ofNat (w.toNat / 2 ^ (55 - 11 * n)) ∧
        ∀ k, k ≠ d → r'.get k = r.get k
  | 0, _, r, h => ⟨r, rfl, h, fun _ _ => rfl⟩
  | n + 1, hn, r, h => by
    obtain ⟨r₁, h1, v1, o1⟩ := liRounds_val hd w n (by omega) r h
    have hw := w.toNat_lt
    have hlt : w.toNat / 2 ^ (55 - 11 * n) < 2 ^ 53 := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add]
      exact Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega))
    refine ⟨_, by rw [liRounds, aluRun_append, h1]; rfl, ?_, fun k hk => ?_⟩
    · have e : w.toNat / 2 ^ (55 - 11 * n) = w.toNat / 2 ^ (55 - 11 * (n + 1)) / 2048 := by
        rw [Nat.div_div_eq_div_mul, show 2048 = 2 ^ 11 from rfl, ← Nat.pow_add]; congr 2; omega
      have e2 : 11 * (4 - n) = 55 - 11 * (n + 1) := by omega
      simp only [Instr.alu, addi, ImmOp.alu, ShOp.alu, AluOp.eval, get_set_eq hd rfl]
      rw [v1, sext_small (Nat.mod_lt _ (by decide)), e2, e]
      rw [e] at hlt
      generalize w.toNat / 2 ^ (55 - 11 * (n + 1)) = q at hlt ⊢
      apply UInt64.toNat_inj.mp
      have hu : UInt64.size = 2 ^ 64 := rfl
      simp only [UInt64.toNat_add, UInt64.toNat_shiftLeft, UInt64.toNat_ofNat', Nat.shiftLeft_eq]
      have h11 : (((11 : BitVec 6).toNat.toUInt64 % 64).toNat % 64) = 11 := rfl
      rw [h11]
      omega
    · simp only [get_set_ne hk, get_set_ne hk]; exact o1 k hk

/-- `li d w` puts `w` into `d` and changes no other register. -/
theorem li_val {d : Reg} (hd : d ≠ 0) (w : UInt64) (r : Regs) :
    ∃ r', aluRun (li d w) r = some r' ∧ r'.get d = w ∧ ∀ k, k ≠ d → r'.get k = r.get k := by
  cases hs : small w
  · have h0 : (w.toNat / 2 ^ 55) < 2048 := by have := w.toNat_lt; omega
    obtain ⟨r', h1, v1, o1⟩ := liRounds_val hd w 5 (Nat.le_refl _)
      (r.set d (UInt64.ofNat (w.toNat / 2 ^ 55))) (get_set_eq hd rfl)
    refine ⟨r', ?_, ?_, fun k hk => (o1 k hk).trans (get_set_ne hk)⟩
    · simp only [li, hs, Bool.false_eq_true, ite_false, aluRun, Instr.alu, addi, ImmOp.alu,
        AluOp.eval, Regs.get_zero, UInt64.zero_add, sext_small h0]
      exact h1
    · rw [v1]; simp
  · exact ⟨_, li_small hd hs r, get_set_eq hd rfl, fun k hk => get_set_ne hk⟩

theorem xor_lt_one (a b : UInt64) : (a ^^^ b < 1) ↔ a = b := by
  constructor
  · intro h
    have : a ^^^ b = 0 := by
      apply UInt64.toNat_inj.mp; have := UInt64.lt_iff_toNat_lt.mp h; simp at this ⊢; omega
    exact UInt64.xor_eq_zero_iff.mp this
  · rintro rfl; simp

@[simp] theorem get_zero' (r : Regs) : r.get 0#5 = 0 := rfl

theorem sext_one : sext (1#12) = 1 := sext_small (v := 1) (by decide)

theorem sext_ones : sext (4095#12) = 0xFFFFFFFFFFFFFFFF := by
  apply UInt64.toNat_inj.mp; rw [sext12 _ (by decide)]; rfl

theorem shl_mod (a b : UInt64) : a <<< (b % 64) = a <<< b := by simpa [AluOp.eval] using eval_sll a b

theorem shr_mod (a b : UInt64) : a >>> (b % 64) = a >>> b := by simpa [AluOp.eval] using eval_srl a b

theorem zero_lt_xor (a b : UInt64) : (0 < a ^^^ b) ↔ a ≠ b := by
  rw [ne_eq, ← xor_lt_one]; constructor <;> intro h
  · intro h'; have := UInt64.lt_iff_toNat_lt.mp h; have := UInt64.lt_iff_toNat_lt.mp h'; simp at *; omega
  · apply UInt64.lt_iff_toNat_lt.mpr; have : ¬ (a ^^^ b).toNat < 1 := fun h' => h (UInt64.lt_iff_toNat_lt.mpr h')
    simp at *; omega

theorem udiv_mask (a b : UInt64) :
    ((if b = 0 then 0xFFFFFFFFFFFFFFFF else a / b) &&& ((if b < 1 then 1 else 0) + 0xFFFFFFFFFFFFFFFF)) =
      a / b := by
  by_cases h : b = 0
  · subst h; simp
  · have : ¬ b < 1 := fun h' => h (by have := UInt64.lt_iff_toNat_lt.mp h'; apply UInt64.toNat_inj.mp; simp at *; omega)
    simp only [h, this, ite_false, UInt64.zero_add]
    apply UInt64.toBitVec_inj.mp
    rw [UInt64.toBitVec_and, show (0xFFFFFFFFFFFFFFFF : UInt64).toBitVec = BitVec.allOnes 64 from rfl,
      BitVec.and_allOnes]

/-- `binR d n m op` puts `n op m` into `d` and changes no register but `d` and `t2`. -/
theorem binR_val (op : BinOp) {d n m : Reg} (hd : d ≠ 0) (hd2 : d ≠ t2) (hn : n ≠ t2)
    (hm : m ≠ t2) (r : Regs) :
    ∃ r', aluRun (binR d n m op) r = some r' ∧ r'.get d = op.eval (r.get n) (r.get m) ∧
      ∀ k, k ≠ d → k ≠ t2 → r'.get k = r.get k := by
  have ht2 : t2 ≠ 0 := by decide
  cases op <;> refine ⟨_, rfl, ?_, fun k hk hk2 => ?_⟩
  all_goals simp only [binR, aluRun, Instr.alu, addi, ImmOp.alu, AluOp.eval, MulOp.eval,
    Regs.get_set, BinOp.eval]
  all_goals try simp_all
  all_goals try simp only [sext_one, sext_ones, shl_mod, shr_mod, xor_lt_one, Regs.get_zero, zero_lt_xor,
    Ne.symm hd2, ite_false, udiv_mask, get_zero']
  all_goals grind

end Millipede.RV64.Select
