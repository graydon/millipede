module

public import Millipede.Target.RV64.SelectProof

@[expose] public section

/-!
# What the RV64 fixups resolve to

A resolved branch, `jal` and `auipc`/`addi` pair reach the address of their reference. A branch
carries half the distance in its 12-bit field and `jal` in its 20-bit field, and `pc` plus the
sign-extended field shifted left by one is the target. The pair `auipc d, hi; addi d, d, lo`
puts the target into `d`, because `hi` is the distance rounded to a multiple of 4096 and `lo` the
remainder, read as a signed 12-bit number.
-/

namespace Millipede.RV64

theorem sext_toNat {n : Nat} (hn : n ≤ 64) (x : BitVec n) :
    (sext x).toNat = x.toNat + if 2 * x.toNat ≥ 2 ^ n then 2 ^ 64 - 2 ^ n else 0 := by
  simp only [sext, UInt64.toNat_ofBitVec, BitVec.toNat_signExtend]
  have hm : x.msb = decide (2 * x.toNat ≥ 2 ^ n) := by
    rw [BitVec.msb_eq_decide]
    cases n with
    | zero => simp [BitVec.toNat_of_zero_length]
    | succ n =>
      simp only [Nat.add_sub_cancel, Nat.pow_succ]; rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, ge_iff_le]; omega
  rw [hm, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le x.isLt
    (Nat.pow_le_pow_right (by omega) hn))]
  by_cases h : 2 * x.toNat ≥ 2 ^ n <;> simp [h]

/-- A field of `n` bits that holds `d / 2` reaches `P + d`. -/
theorem halves_reach {n : Nat} (hn : n ≤ 60) {d : Int} {v : Nat}
    (h : halvesField n d = some v) {T P : UInt64} (hd : d = (T.toNat : Int) - P.toNat) :
    P + (sext (BitVec.ofNat n v) <<< 1) = T := by
  simp only [halvesField] at h
  split at h
  · rename_i hr
    cases h
    obtain ⟨h4, hlo, hhi⟩ := hr
    have hT := T.toNat_lt; have hP := P.toNat_lt
    have hpn : (2 : Nat) ^ n ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) hn
    have hpn' : ((2 ^ n : Nat) : Int) = (2 : Int) ^ n := by simp
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_shiftLeft, sext_toNat (by omega)]
    simp only [BitVec.toNat_ofNat]
    have e1 : (1 : UInt64).toNat % 64 = 1 := rfl
    rw [e1]
    generalize hq : ((d / 2) % 2 ^ n).toNat = q
    have hq1 : (q : Int) = (d / 2) % 2 ^ n := by
      rw [← hq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    have hq2 : (q : Int) < 2 ^ n := by rw [hq1]; exact Int.emod_lt_of_pos _ (by omega)
    have hql : q < 2 ^ n := by omega
    rw [Nat.mod_eq_of_lt hql, Nat.shiftLeft_eq]
    have hdq : d / 2 = q ∨ d / 2 = q - 2 ^ n := by
      rcases Int.lt_or_le (d / 2) 0 with hneg | hpos
      · right
        rw [hq1, ← Int.add_emod_right _ (2 ^ n), Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · left; rw [hq1, Int.emod_eq_of_lt hpos (by omega)]
    rcases hdq with e | e
    · have hs : ¬ (2 * q ≥ 2 ^ n) := by omega
      simp only [hs, ite_false, Nat.add_zero]
      omega
    · have hs : 2 * q ≥ 2 ^ n := by omega
      simp only [hs, ite_true]
      omega
  · cases h

/-- A target that a branch field reaches from an aligned address is aligned. -/
theorem halves_aligned {n : Nat} {d : Int} {v : Nat} (h : halvesField n d = some v) {T P : UInt64}
    (hd : d = (T.toNat : Int) - P.toNat) (hP : P % 4 = 0) : T % 4 = 0 := by
  simp only [halvesField] at h
  split at h
  · rename_i hr
    have hT := T.toNat_lt; have hP' := P.toNat_lt
    have : P.toNat % 4 = 0 := by
      have := congrArg UInt64.toNat hP; simpa [UInt64.toNat_mod] using this
    apply UInt64.toNat_inj.mp; simp only [UInt64.toNat_mod]; simp; omega
  · cases h

/-- `auipc` of the rounded upper part and `addi` of the signed remainder reach the target. -/
theorem hiLo_reach {T P : UInt64} {v : Nat}
    (h : hi20Field ((T.toNat : Int) - P.toNat) = some v) :
    P + upper (BitVec.ofNat 20 v) +
      sext (BitVec.ofNat 12 (((T.toNat : Int) - (P + 4).toNat + 4) % 4096).toNat) = T := by
  simp only [hi20Field] at h
  split at h
  · rename_i hr
    cases h
    obtain ⟨hlo, hhi⟩ := hr
    have hT := T.toNat_lt; have hP := P.toNat_lt
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, UInt64.toNat_add, sext_toNat (by omega), upper, sext_toNat (by omega)]
    simp only [BitVec.toNat_ofNat, BitVec.toNat_append, Nat.shiftLeft_eq,
      show BitVec.toNat (0 : BitVec 12) = 0 from rfl, Nat.or_zero,
      show (2 : Nat) ^ (20 + 12) = 2 ^ 32 from rfl]
    have h4 : (P + 4).toNat = (P.toNat + 4) % 2 ^ 64 := by simp [UInt64.toNat_add]
    rw [h4]
    generalize hD : (T.toNat : Int) - P.toNat = D at hlo hhi
    generalize hq : ((D + 2048) / 4096 % 2 ^ 20).toNat = q
    have hq1 : (q : Int) = (D + 2048) / 4096 % 2 ^ 20 := by
      rw [← hq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    have hql : q < 2 ^ 20 := by omega
    generalize hr : (((T.toNat : Int) - ((P.toNat + 4) % 2 ^ 64 : Nat) + 4) % 4096).toNat = r
    have hr1 : (r : Int) = ((T.toNat : Int) - ((P.toNat + 4) % 2 ^ 64 : Nat) + 4) % 4096 := by
      rw [← hr, Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))]
    have hrl : r < 4096 := by omega
    have hr2 : (r : Int) = D % 4096 := by
      rw [hr1, ← hD]; omega
    rw [Nat.mod_eq_of_lt hql, Nat.mod_eq_of_lt hrl]
    have hdq : (D + 2048) / 4096 = q ∨ (D + 2048) / 4096 = q - 2 ^ 20 := by
      rcases Int.lt_or_le ((D + 2048) / 4096) 0 with hneg | hpos
      · right
        rw [hq1, ← Int.add_emod_right _ (2 ^ 20), Int.emod_eq_of_lt (by omega) (by omega)]; omega
      · left; rw [hq1, Int.emod_eq_of_lt hpos (by omega)]
    rcases hdq with e | e <;> by_cases hs : 2 * r ≥ 2 ^ 12 <;> by_cases hs' : 2 * (q * 2 ^ 12) ≥ 2 ^ 32 <;>
      simp only [hs, hs', ite_true, ite_false, Nat.add_zero] <;> omega
  · cases h

/-! ## Resolved instructions -/

theorem insert_branch (c : BrCond) (s t : Reg) (imm : BitVec 12) (v : Nat) :
    Fixup.rvB12.insert (encN (.branch c s t imm)) v = encN (.branch c s t (BitVec.ofNat 12 v)) := by
  have := encB_spec imm
  have := c.bits.isLt; have := s.isLt; have := t.isLt
  simp only [Fixup.insert, encN, rvB_encB]; omega

theorem insert_jal (d : Reg) (imm : BitVec 20) (v : Nat) :
    Fixup.rvJ20.insert (encN (.jal d imm)) v = encN (.jal d (BitVec.ofNat 20 v)) := by
  have := encJ_spec imm; have := d.isLt
  simp only [Fixup.insert, encN, rvJ_encJ]; omega

theorem insert_auipc (d : Reg) (imm : BitVec 20) (v : Nat) :
    Fixup.rvHi20.insert (encN (.auipc d imm)) v = encN (.auipc d (BitVec.ofNat 20 v)) := by
  have := d.isLt; have := imm.isLt
  simp only [Fixup.insert, encN, BitVec.toNat_ofNat]; omega

theorem insert_addi (d s : Reg) (imm : BitVec 12) (v : Nat) :
    Fixup.rvLo12.insert (encN (.opImm .addi d s imm)) v =
      encN (.opImm .addi d s (BitVec.ofNat 12 v)) := by
  have := d.isLt; have := s.isLt; have := imm.isLt
  simp only [Fixup.insert, encN, BitVec.toNat_ofNat, ImmOp.bits]; omega

/-- A resolved fixup: the reference's address, the field value and the instruction it gives. -/
theorem resolve_fix {k : Fixup} {i i' : Instr} {refAddr : Asm.Ref → Option UInt64} {a : UInt64}
    {r : Asm.Ref} (hv : i.valid = true) (h : arch.resolve refAddr a (.fix k i r) = some i') :
    ∃ t v, refAddr r = some t ∧ k.value t a = some v ∧ ofWord (k.insert (encN i) v) = some i' := by
  simp only [arch, Asm.wordArch, Asm.WSI.resolve] at h
  split at h
  · obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w', hw', h⟩ := Option.bind_eq_some_iff.mp h
    simp only [W, word, hv, ite_true, Option.some.injEq] at hw
    subst hw
    simp only [Fixup.apply, Option.map_eq_some_iff] at hw'
    obtain ⟨v, hv', rfl⟩ := hw'
    exact ⟨t, v, ht, hv', h⟩
  · cases h

/-- A resolved branch to `r` reaches `r`'s address from its own. -/
theorem resolve_branch {c : BrCond} {s t : Reg} {i' : Instr} {refAddr : Asm.Ref → Option UInt64}
    {a : UInt64} {r : Asm.Ref} (h : arch.resolve refAddr a (.fix .rvB12 (.branch c s t 0) r) = some i') :
    ∃ T v, refAddr r = some T ∧ halvesField 12 ((T.toNat : Int) - a.toNat) = some v ∧
      i' = .branch c s t (BitVec.ofNat 12 v) := by
  obtain ⟨T, v, hT, hv, hi⟩ := resolve_fix rfl h
  rw [insert_branch, ofWord_encN rfl] at hi
  exact ⟨T, v, hT, hv, (Option.some.inj hi).symm⟩

/-- A resolved `jal` to `r` reaches `r`'s address from its own. -/
theorem resolve_jal {d : Reg} {i' : Instr} {refAddr : Asm.Ref → Option UInt64}
    {a : UInt64} {r : Asm.Ref} (h : arch.resolve refAddr a (.fix .rvJ20 (.jal d 0) r) = some i') :
    ∃ T v, refAddr r = some T ∧ halvesField 20 ((T.toNat : Int) - a.toNat) = some v ∧
      i' = .jal d (BitVec.ofNat 20 v) := by
  obtain ⟨T, v, hT, hv, hi⟩ := resolve_fix rfl h
  rw [insert_jal, ofWord_encN rfl] at hi
  exact ⟨T, v, hT, hv, (Option.some.inj hi).symm⟩

/-- A resolved `auipc` of `r` holds the rounded upper part of the distance to `r`. -/
theorem resolve_auipc {d : Reg} {i' : Instr} {refAddr : Asm.Ref → Option UInt64}
    {a : UInt64} {r : Asm.Ref} (h : arch.resolve refAddr a (.fix .rvHi20 (.auipc d 0) r) = some i') :
    ∃ T v, refAddr r = some T ∧ hi20Field ((T.toNat : Int) - a.toNat) = some v ∧
      i' = .auipc d (BitVec.ofNat 20 v) := by
  obtain ⟨T, v, hT, hv, hi⟩ := resolve_fix rfl h
  rw [insert_auipc, ofWord_encN rfl] at hi
  exact ⟨T, v, hT, hv, (Option.some.inj hi).symm⟩

/-- A resolved `addi` of `r` holds the remainder of the distance to `r` from four bytes back. -/
theorem resolve_addi {d s : Reg} {i' : Instr} {refAddr : Asm.Ref → Option UInt64}
    {a : UInt64} {r : Asm.Ref} (h : arch.resolve refAddr a (.fix .rvLo12 (.opImm .addi d s 0) r) = some i') :
    ∃ T, refAddr r = some T ∧
      i' = .opImm .addi d s (BitVec.ofNat 12 (((T.toNat : Int) - a.toNat + 4) % 4096).toNat) := by
  obtain ⟨T, v, hT, hv, hi⟩ := resolve_fix rfl h
  rw [insert_addi, ofWord_encN rfl] at hi
  simp only [Fixup.value, Option.some.injEq] at hv
  subst hv
  exact ⟨T, hT, (Option.some.inj hi).symm⟩

end Millipede.RV64
