module

public import Millipede.Target.X64.SelectProof
public import Millipede.Target.SelCall

@[expose] public section

/-!
# x64's stack words, calls and returns

The call and return blocks of the standard convention store and load words of the stack, call a
function by its symbol and return with `add rsp, 8W; ret`. This module proves how each of those
instructions runs, which `AbiLaws` uses for the convention's laws.
-/

namespace Millipede.X64

open Flat (Operand)

set_option allowUnsafeReducibility true in
attribute [local reducible] isa

open Sel

attribute [local simp] Instr.keepsSp_iff Instr.branches.eq_5 Alu.writes Instr.writes.eq_1
  Instr.writes.eq_2 Instr.writes.eq_3 Instr.writes.eq_4 Instr.writes.eq_5 Instr.writes.eq_6
  Instr.writes.eq_7 Instr.writes.eq_8 Instr.writes.eq_9 Instr.writes.eq_10 Instr.writes.eq_11
  Instr.writes.eq_12 Instr.writes.eq_13 Instr.writes.eq_14 Instr.writes.eq_15 Instr.writes.eq_16
  Instr.writes.eq_17 Instr.writes.eq_18 Instr.writes.eq_19 Instr.writes.eq_20 Instr.writes.eq_21

/-! ## Stack words -/

/-- Storing register `r` at `[rsp + d]`, with `rsp` at stack word `j` and the address at word
`q`, sets word `q` to `r` and keeps every other word of the region. -/
theorem exec_store_word {trap : State → Option State} {s : State} {lo N j q : Nat} {d : UInt32}
    {r : Reg} {n : Nat} (hR : Region s.mem lo N) (hsp : s.regs.gpr .rsp = wa lo j)
    (hd : wa lo j + sext32 d = wa lo q) (hq : q < N) :
    ∃ s', exec trap (.store (.base .rsp d) r) n s = some s' ∧ s'.world = s.world ∧
      s'.regs.gpr = s.regs.gpr ∧ s'.regs.rip = s.regs.rip + UInt64.ofNat n ∧
      Region s'.mem lo N ∧ Memory.Frame s.mem s'.mem ∧ LowSame lo s.mem s'.mem ∧
      ∀ i, i < N → word s'.mem lo i = if i = q then s.regs.gpr r else word s.mem lo i := by
  obtain ⟨m', hs, hR', hF, hv, hrest⟩ := store_wa hR hq (s.regs.gpr r)
  refine ⟨{ s with mem := m', regs := { s.regs with rip := s.regs.rip + UInt64.ofNat n } },
    by simp only [exec, Mem.addr, hsp, hd, hs, Option.map_some], rfl, rfl, rfl, hR', hF,
    store_wa_low hR hq hs, fun i hi => ?_⟩
  split
  · subst i; exact hv
  · exact hrest i hi ‹_›

/-- The address of word `x` of a callee frame of `G` words, relative to the caller's `rsp` at
word `j`, is stack word `j - 1 - G + x`. -/
theorem calleeMem_addr {lo j G x : Nat} (hG : 8 * (G + 1) ≤ 2 ^ 31) (hjG : G + 1 ≤ j) (hx : x < G) :
    wa lo j + sext32 (0 - UInt32.ofNat (8 * (G - x) + 8)) = wa lo (j - 1 - G + x) := by
  rw [show 8 * (G - x) + 8 = 8 * (G - x + 1) by omega, below_addr (by omega) (by omega) (by omega)]
  congr 1; omega

/-- Loading `[rsp + d]` into `r`, with `rsp` at stack word `j` and the address at word `q`,
sets `r` to word `q`. -/
theorem exec_load_word {trap : State → Option State} {s : State} {lo N j q : Nat} {d : UInt32}
    {r : Reg} {n : Nat} (hR : Region s.mem lo N) (hsp : s.regs.gpr .rsp = wa lo j)
    (hd : wa lo j + sext32 d = wa lo q) (hq : q < N) :
    exec trap (.load r (.base .rsp d)) n s = some (s.upd r (word s.mem lo q) n) := by
  simp only [exec, Mem.addr, hsp, hd, load_wa hR hq, Option.bind_some]; rfl

/-- An instruction that does not branch, is no `syscall` and writes only registers `ld` may
load is straight-line code of the convention. -/
theorem sc1 {k c : Nat} {mb : Sel.Flags} {pl : Plat} {oracle : Oracle} {i : Instr} (h1 : i ≠ .syscall)
    (h2 : i.branches = false) (h3 : ∀ r ∈ i.writes, Free k r) :
    ∀ i' ∈ [i], Sel.StraightC (conv k c mb pl bt lf) linux oracle i' :=
  scw fun i' hi => by rw [List.mem_singleton.1 hi]; exact ⟨h1, h2, h3⟩

/-- A call of a symbol is in memory only when the symbol is assigned, because the call does not
resolve otherwise. -/
theorem seqAt_callSym {m : Memory} {refAddr : Asm.Ref → Option UInt64} {p : UInt64} {s : String}
    (hc : Sel.SeqAt (A := arch) m refAddr p [SI.call (.sym s)]) : ∃ ag, refAddr (.sym s) = some ag := by
  obtain ⟨ins, hr, -⟩ := seqAt_x64 hc
  obtain ⟨ic, isc, hc₁, -, -⟩ := Asm.resolveAt_cons_inv hr
  cases ha : refAddr (.sym s) with
  | none => simp [SI.resolve, ha] at hc₁
  | some ag => exact ⟨ag, rfl⟩

/-- A state whose code at `rip` encodes an instruction other than `call` is not at a direct
call, because the machine decodes that instruction there. -/
theorem noCall_codeAt {t : State} {i : Instr} (hc : t.mem.CodeAt t.regs.rip (encode i))
    (hi : ∀ r, i ≠ .call r) : Sel.NoCall (A := arch) t := fun _ => by
  unfold Isa.callAt
  rw [Isa.fetchDecode_codeAt laws (i := i) rfl hc]
  cases i <;> first | rfl | exact absurd rfl (hi _)

/-- A state whose code at `rip` encodes `call r` is at a direct call to `rip` plus the call's
length plus `r`. -/
theorem callAt_codeAt {t : State} {r : UInt32} (hc : t.mem.CodeAt t.regs.rip (encode (.call r))) :
    arch.isa.callAt t = some (t.regs.rip + UInt64.ofNat (encode (.call r)).length + sext32 r) := by
  unfold Isa.callAt
  rw [Isa.fetchDecode_codeAt laws (i := Instr.call r) rfl hc]

/-- A `call sym` at `rip` is a direct call to the symbol's address. -/
theorem callAt_callSym {sym : String} {ag p : UInt64} {refAddr : Asm.Ref → Option UInt64}
    {t : State} (hc : Sel.SeqAt (A := arch) t.mem refAddr p [SI.call (.sym sym)])
    (hag : refAddr (.sym sym) = some ag) (hpc : t.regs.rip = p) : arch.isa.callAt t = some ag := by
  obtain ⟨ins, hr, hcode⟩ := seqAt_x64 hc
  obtain ⟨ic, isc, hc₁, hc₂, rfl⟩ := Asm.resolveAt_cons_inv hr
  cases hc₂
  simp only [SI.resolve, hag, Option.bind_some] at hc₁
  obtain ⟨r, hrel, rfl⟩ := Option.map_eq_some_iff.1 hc₁
  rw [callAt_codeAt (by rw [hpc]; simpa using hcode), hpc, ← rel32_spec hrel]
  simp [encode, le32]

/-- `call sym` at `p`, with `rsp` at stack word `i + 1`, pushes the return address into word `i`
and jumps to the symbol's address `ag`, changing no other word and no register but `rsp`. -/
theorem step_callSym_bytes {oracle : Oracle} {lo N i cy : Nat} {sym : String} {ag p : UInt64} {refAddr : Asm.Ref → Option UInt64}
    {t : State} (hc : Sel.SeqAt (A := arch) t.mem refAddr p [SI.call (.sym sym)])
    (hag : refAddr (.sym sym) = some ag) (hpc : t.regs.rip = p) (hsp : t.regs.gpr .rsp = wa lo (i + 1))
    (hiN : i < N) (hR : Region t.mem lo N) (hh : t.world.halted = false) :
    ∃ t', M.step oracle (t, cy) = some (t', cy + 1) ∧ t'.regs.rip = ag ∧ t'.regs.gpr .rsp = wa lo i ∧
      word t'.mem lo i = p + UInt64.ofNat (Asm.seqSize arch [SI.call (.sym sym)]) ∧
      t'.world = t.world ∧ Memory.Frame t.mem t'.mem ∧ LowSame lo t.mem t'.mem ∧
      Region t'.mem lo N ∧ (∀ q, q < N → q ≠ i → word t'.mem lo q = word t.mem lo q) ∧
      (∀ y, ¬ Memory.InRange (wa lo i) 8 y → t'.mem.bytes y = t.mem.bytes y) ∧
      ∀ r, r ≠ .rsp → t'.regs.gpr r = t.regs.gpr r := by
  obtain ⟨ins, hr, hcode⟩ := seqAt_x64 hc
  obtain ⟨ic, isc, hc₁, hc₂, rfl⟩ := Asm.resolveAt_cons_inv hr
  cases hc₂
  simp only [SI.resolve, hag, Option.bind_some] at hc₁
  obtain ⟨r, hrel, rfl⟩ := Option.map_eq_some_iff.1 hc₁
  obtain ⟨m₂, hst₂, hR₂, hF₂, hv₂, hrest₂⟩ := writeWord_wa hR hiN
    (t.regs.rip + UInt64.ofNat (encode (Instr.call r)).length)
  obtain ⟨t', e2, hmem2, hw2, hsp2, hrip2⟩ := exec_call (trap := linux.trap oracle) (r := r) hsp
    (by omega) (by rw [show i + 1 - 1 = i by omega, store64_wa hR hiN]; exact hst₂)
  have hst := step_exec (c := cy) hh (by rw [hpc]; simpa using hcode) e2
  rw [show i + 1 - 1 = i by omega] at hsp2
  refine ⟨t', hst, by rw [hrip2, hpc, ← rel32_spec hrel]; rfl, hsp2,
    by rw [hmem2, hv₂, hpc]; rfl, hw2, hmem2 ▸ hF₂, hmem2 ▸ writeWord_wa_low hR hiN hst₂,
    hmem2 ▸ hR₂, fun q hq hne => by rw [hmem2]; exact hrest₂ q hq hne,
    fun y hy => by rw [hmem2]; exact Memory.writeWord_outside hst₂ hy, fun y hy => ?_⟩
  exact exec_gpr (by nofun) e2 _ (fun h => hy (List.mem_singleton.1 h))

/-- `step_callSym_bytes` without the bytes outside the return address. -/
theorem step_callSym {oracle : Oracle} {lo N i cy : Nat} {sym : String} {ag p : UInt64} {refAddr : Asm.Ref → Option UInt64}
    {t : State} (hc : Sel.SeqAt (A := arch) t.mem refAddr p [SI.call (.sym sym)])
    (hag : refAddr (.sym sym) = some ag) (hpc : t.regs.rip = p) (hsp : t.regs.gpr .rsp = wa lo (i + 1))
    (hiN : i < N) (hR : Region t.mem lo N) (hh : t.world.halted = false) :
    ∃ t', M.step oracle (t, cy) = some (t', cy + 1) ∧ t'.regs.rip = ag ∧ t'.regs.gpr .rsp = wa lo i ∧
      word t'.mem lo i = p + UInt64.ofNat (Asm.seqSize arch [SI.call (.sym sym)]) ∧
      t'.world = t.world ∧ Memory.Frame t.mem t'.mem ∧ LowSame lo t.mem t'.mem ∧
      Region t'.mem lo N ∧ (∀ q, q < N → q ≠ i → word t'.mem lo q = word t.mem lo q) ∧
      ∀ r, r ≠ .rsp → t'.regs.gpr r = t.regs.gpr r := by
  obtain ⟨t', h1, h2, h3, h4, h5, h6, h7, h8, h9, -, h10⟩ :=
    step_callSym_bytes (oracle := oracle) (cy := cy) hc hag hpc hsp hiN hR hh
  exact ⟨t', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

section Laws
variable {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {pl : Plat} {ms : String} {bt : Sel.Bottom}
  {lf : RegAlloc.LiveFn}

/-- `add rsp, 8W; ret` frees a frame of `W` words and returns to the address in the word above
it. -/
theorem run_retTail {oracle : Oracle} {lo N j W cy : Nat} {ra : UInt64} {code : List UInt8} {t : State}
    (hsp : t.regs.gpr .rsp = wa lo j) (hjN : j + W + 1 ≤ N) (hW : 8 * W < 2 ^ 31)
    (hra : word t.mem lo (j + W) = ra) (he : Asm.encodeAll isa (retTail W) = some code)
    (hc : t.mem.CodeAt t.regs.rip code) (hR : Region t.mem lo N) (hh : t.world.halted = false) :
    ∃ t', Sel.LegE (A := arch) linux oracle (SpFrom lo N j)
        (fun x => Sel.NoCall x ∧ Sel.PcIn (A := arch) t.regs.rip code.length x) t cy (retTail W).length t' ∧
      t'.regs.rip = ra ∧ t'.regs.gpr .rsp = wa lo (j + W + 1) ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ ∀ r, r ≠ .rsp → t'.regs.gpr r = t.regs.gpr r := by
  rw [encodeAll_eq] at he
  cases he
  obtain ⟨t3, e3, hmem3, hw3, hsp3, hrip3, hoth3⟩ := exec_addSp (trap := linux.trap oracle)
    (G := W) (n := (encode (Instr.aluRI .add .rsp (UInt32.ofNat (8 * W)))).length) hsp hW
  obtain ⟨t4, e4, hmem4, hw4, hsp4, hrip4, hoth4⟩ := exec_ret (trap := linux.trap oracle)
    (n := (encode Instr.ret).length) hsp3 (by rw [hmem3]; exact load_wa hR (by omega))
  have hc3 : t.mem.CodeAt t.regs.rip (encode (.aluRI .add .rsp (UInt32.ofNat (8 * W)))) := by
    simpa [retTail] using (codeAt_append _ _ _ _ hc).1
  have hc4 : t3.mem.CodeAt t3.regs.rip (encode .ret) := by
    rw [hrip3, hmem3]; simpa [retTail, UInt64.add_assoc] using (codeAt_append _ _ _ _ hc).2
  have hst3 := step_exec (c := cy) hh hc3 e3
  have hst4 := step_exec (c := cy + 1) (by rw [hw3]; exact hh) hc4 e4
  refine ⟨t4, (Sel.LegE.one hst3 ⟨j, Nat.le_refl _, by omega, hsp⟩
      ⟨j + W, by omega, by omega, hsp3⟩ ⟨noCall_codeAt hc3 nofun, 0, by simp [retTail]; have := (encode_length .ret).1; omega, by simp⟩).trans
      (Sel.LegE.one hst4 ⟨j + W, by omega, by omega, hsp3⟩
        ⟨j + W + 1, by omega, by omega, hsp4⟩ ⟨noCall_codeAt hc4 nofun, _, by simp [retTail]; exact (encode_length .ret).1, hrip3⟩),
      hrip4.trans hra, hsp4,
    by rw [hmem4, hmem3], by rw [hw4, hw3], fun r hr => by rw [hoth4 r hr, hoth3 r hr]⟩

end Laws

end Millipede.X64
