module

public import Millipede.Compile.AssembleProof
public import Millipede.Target.SelExt
public import Millipede.Target.SelBr
public import Millipede.Target.PMove
public import Millipede.Target.X64.Budget
public import Millipede.Target.X64.Laws

@[expose] public section

/-!
# Correctness of x64 instruction selection

This module proves that the code the x64 selector emits for one Lin instruction behaves as the
instruction does, for any number `k ≤ 5` of register locations. Location `x < k` of the running
function lives in one of `rbx r12 r13 r14 r15`, and every other location in a frame slot, so
`k = 0` keeps every location on the stack. The call and return code satisfies the shared call
laws by `CallLaws.lean`, and `SelectCall.lean` assembles all the cases and `main`'s entry into the
laws of the shared simulation.

x64 is an instance of the operations shared by both ISAs, so this module defines `selOps k`, the
convention `conv k` and the relation `MatchAt` at that convention, and proves the laws the shared
proofs of moves, binary operations, loads, stores, system calls, jumps and branches need. A `jz` is
selected as the branch on one comparison with zero. Each law also states how many machine
instructions the step takes, which is `instrs k c mb lvo P 0 0 fn ins`. Lin's memory is a block of
bytes below the stack region, and the stores of frames, calls and returns never touch it.

The main declarations are `binR_correct`, which says every Lin binary operation on registers has
a correct lowering, the operand fetches `run_ldTo` and `run_src`, `selOps_laws`, `selOps_ext`,
`brOps_laws`.

See doc/design/compiler.md.
-/

namespace Millipede.X64

variable {lvo : Option RegAlloc.LiveSets} {mb : Sel.Flags} {Ps : Lin.Prog} {pl : Plat} {ms : String}
  {bt : Sel.Bottom} {lf : RegAlloc.LiveFn}

open Flat (Operand BinOp)

/- Rewriting must see through `isa.Regs` and `isa.Instr` to `Regs` and `Instr`, so `isa` is
reducible in this file only. -/
set_option allowUnsafeReducibility true in
attribute [local reducible] isa

open Sel

/-! ## Loads and stores of a related block -/

/-- An address below `2^47` is canonical. -/
theorem canonical_lt {a : UInt64} (h : a.toNat < 2 ^ 47) : canonical a = true := by
  have : a >>> 47 = 0 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftRight]
    simp only [UInt64.toNat_zero]
    have : (47 : UInt64).toNat % 64 = 47 := by decide
    rw [this, Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt h
  simp [canonical, this]

/-- The machine load of width `w`. -/
def loadW (m : Memory) (a : UInt64) : Flat.Width → Option UInt64
  | .w8 => load8 m a
  | .w64 => load64 m a

/-- An in-bounds load from a related block below `2^47` gives Lin's value. -/
theorem load_data {D : UInt64} {M : Nat} {m : Memory} {h : Flat.Heap} (hR : BlockOk m h D M)
    (hDM : D.toNat + M ≤ 2 ^ 47) (w : Flat.Width) (a : UInt64) (hb : a.toNat + w.bytes ≤ M) :
    loadW m (D + a) w = some (h.load w (D + a)) := by
  have hDa : (D + a).toNat = D.toNat + a.toNat := by rw [UInt64.toNat_add]; simp; omega
  have hrd := readWord_data hR (by omega) w a hb
  cases w <;> simp only [Flat.Width.bytes] at hb hrd
  · simp only [loadW, load8, canonical_lt (show (D + a).toNat < 2 ^ 47 by omega), ite_true, hrd]
  · have h7 : (D + a + 7).toNat = D.toNat + a.toNat + 7 := by
      rw [UInt64.toNat_add, hDa]; simp; omega
    simp only [loadW, load64, canonical_lt (show (D + a).toNat < 2 ^ 47 by omega),
      canonical_lt (show (D + a + 7).toNat < 2 ^ 47 by omega), Bool.and_self, ite_true, hrd]

/-- The machine store of width `w`. -/
def storeW (m : Memory) (a v : UInt64) : Flat.Width → Option Memory
  | .w8 => store8 m a v
  | .w64 => store64 m a v

/-- An in-bounds store to a related block below `2^47` succeeds and keeps the relation with Lin's
heap after Lin's store. It changes only the bytes `[D + a, D + a + w.bytes)` and keeps the
permissions. -/
theorem store_data {D : UInt64} {M : Nat} {m : Memory} {h : Flat.Heap} (hR : BlockOk m h D M)
    (hDM : D.toNat + M ≤ 2 ^ 47) (w : Flat.Width) (a v : UInt64) (hb : a.toNat + w.bytes ≤ M) :
    ∃ m', storeW m (D + a) v w = some m' ∧ BlockOk m' (h.store w (D + a) v) D M ∧
      Memory.Frame m m' ∧
      ∀ y, ¬ Memory.InRange (D + a) (w.bytes) y → m'.bytes y = m.bytes y := by
  have hDa : (D + a).toNat = D.toNat + a.toNat := by rw [UInt64.toNat_add]; simp; omega
  obtain ⟨m', hw, hrest⟩ := writeWord_data hR (by omega) w a v hb
  refine ⟨m', ?_, hrest⟩
  cases w <;> simp only [Flat.Width.bytes] at hb hw
  · simp only [storeW, store8, canonical_lt (show (D + a).toNat < 2 ^ 47 by omega), ite_true, hw]
  · have h7 : (D + a + 7).toNat = D.toNat + a.toNat + 7 := by
      rw [UInt64.toNat_add, hDa]; simp; omega
    simp only [storeW, store64, canonical_lt (show (D + a).toNat < 2 ^ 47 by omega),
      canonical_lt (show (D + a + 7).toNat < 2 ^ 47 by omega), Bool.and_self, ite_true, hw]

/-! ## Memory words

The stack region and its words are defined once for both ISAs. An x64 load or store of a word
is `Memory.readWord` or `writeWord` behind a check that the address is canonical, and every
address of the stack region passes that check. -/

theorem wa_canon {lo N k : Nat} (h : lo + 8 * N ≤ 2 ^ 47) (hk : k < N) :
    canonical (wa lo k) = true ∧ canonical (wa lo k + 7) = true := by
  constructor
  · apply canonical_lt; simp only [wa, UInt64.toNat_ofNat']; omega
  · apply canonical_lt
    rw [show (7 : UInt64) = UInt64.ofNat 7 from rfl, wa_add, UInt64.toNat_ofNat']; omega

theorem load64_wa {m : Memory} {lo N k : Nat} (hR : Region m lo N) (hk : k < N) :
    load64 m (wa lo k) = m.readWord (wa lo k) 8 := by
  obtain ⟨c1, c2⟩ := wa_canon hR.top hk
  simp only [load64, c1, c2, Bool.and_self, ite_true]

theorem store64_wa {m : Memory} {lo N k : Nat} (hR : Region m lo N) (hk : k < N) (v : UInt64) :
    store64 m (wa lo k) v = m.writeWord (wa lo k) 8 v := by
  obtain ⟨c1, c2⟩ := wa_canon hR.top hk
  simp only [store64, c1, c2, Bool.and_self, ite_true]

/-- A load of stack word `k` succeeds and returns the word. -/
theorem load_wa {m : Memory} {lo N k : Nat} (hR : Region m lo N) (hk : k < N) :
    load64 m (wa lo k) = some (word m lo k) := by
  rw [load64_wa hR hk, readWord_wa hR hk]

/-- A store to stack word `k` succeeds, keeps the region and the permissions, and changes that
word alone. -/
theorem store_wa {m : Memory} {lo N k : Nat} (hR : Region m lo N) (hk : k < N) (v : UInt64) :
    ∃ m', store64 m (wa lo k) v = some m' ∧ Region m' lo N ∧ Memory.Frame m m' ∧
      word m' lo k = v ∧ ∀ j, j < N → j ≠ k → word m' lo j = word m lo j := by
  rw [store64_wa hR hk]; exact writeWord_wa hR hk v

/-- A store to a stack word leaves every byte below the stack region unchanged. -/
theorem store_wa_low {m m' : Memory} {lo N k : Nat} {v : UInt64} (hR : Region m lo N) (hk : k < N)
    (hs : store64 m (wa lo k) v = some m') : LowSame lo m m' :=
  writeWord_wa_low hR hk (store64_wa hR hk v ▸ hs)

/-! ## Straight-line runs -/

/-- The x64 machine with Linux system calls. -/
abbrev M : Sem := Asm.msem isa linux

/-- An instruction's length in `Sel.runIs` is its encoding's. -/
@[simp] theorem ilen_eq (i : Instr) : Sel.ilen (A := arch) i = (encode i).length := rfl

/-- One machine step executes the instruction encoded at `rip`. -/
theorem step_exec {oracle : Oracle} {s s' : State} {i : Instr} {c : Nat}
    (hh : s.world.halted = false) (hc : s.mem.CodeAt s.regs.rip (encode i))
    (he : exec (linux.trap oracle) i (encode i).length s = some s') :
    M.step oracle (s, c) = some (s', c + 1) :=
  Sel.step_exec (A := arch) linux laws hh rfl hc he

/-- Every state of the run `t, run t 1, …, run t n` satisfies `Q`. -/
abbrev RunAll (oracle : Oracle) (Q : State → Prop) (t : M.State) (n : Nat) : Prop :=
  Sel.RunAll (A := arch) linux oracle Q t n

/-! ### The stack pointer along runs -/

/-- Whether the instruction leaves `rsp` alone. `syscall` does, because it writes only `rax`,
`rcx` and `r11`. -/
def Instr.keepsSp (i : Instr) : Bool := !(i.writes.contains .rsp)

theorem Instr.keepsSp_iff (i : Instr) : i.keepsSp = true ↔ .rsp ∉ i.writes := by
  simp [Instr.keepsSp]

/- With these lemmas and those about `ldI`, `ldW` and `stW` below, `simp` proves
`∀ i ∈ is, i.branches = false ∧ i.keepsSp = true` for a concrete list `is`. They are the
equations of `Instr.writes` rather than its definition, so that `simp` does not unfold the
writes of a helper such as `ldI r o` into a stuck `match`. -/
attribute [local simp] Instr.keepsSp_iff Instr.branches.eq_5 Alu.writes Instr.writes.eq_1
  Instr.writes.eq_2 Instr.writes.eq_3 Instr.writes.eq_4 Instr.writes.eq_5 Instr.writes.eq_6
  Instr.writes.eq_7 Instr.writes.eq_8 Instr.writes.eq_9 Instr.writes.eq_10 Instr.writes.eq_11
  Instr.writes.eq_12 Instr.writes.eq_13 Instr.writes.eq_14 Instr.writes.eq_15 Instr.writes.eq_16
  Instr.writes.eq_17 Instr.writes.eq_18 Instr.writes.eq_19 Instr.writes.eq_20 Instr.writes.eq_21

theorem exec_keepsSp {oracle : Oracle} {i : Instr} {n : Nat} {s s' : State} (hk : i.keepsSp = true)
    (h : exec (linux.trap oracle) i n s = some s') : s'.regs.gpr .rsp = s.regs.gpr .rsp := by
  by_cases hi : i = .syscall
  · subst hi
    simp only [exec, Option.map_eq_some_iff] at h
    obtain ⟨t, ht, rfl⟩ := h
    simp only [Abi.trap] at ht
    split at ht
    · obtain ⟨m, _, rfl⟩ := Option.map_eq_some_iff.mp ht
      simp [State.withRegs, Regs.set, linux]
    · cases ht
  · exact exec_gpr hi h .rsp (by simpa [Instr.keepsSp] using hk)
/-- `rsp` points at a stack word between `lo'` and the top `N`. -/
def SpIn (lo N lo' : Nat) (x : State) : Prop := ∃ i, lo' ≤ i ∧ i ≤ N ∧ x.regs.gpr .rsp = wa lo i
/-- Instructions at `rip` in W^X memory that neither branch nor write `rsp` run one per machine
step. Memory changes only by stores and stays W^X, and `rsp` keeps its value in every
intermediate state. For a concrete list, `simp` discharges the side condition on the
instructions. -/
theorem run_straight {oracle : Oracle} {is : List Instr} {s s' : State} (c : Nat)
    (hwx : s.mem.WxorX) (hc : s.mem.CodeAt s.regs.rip (is.flatMap encode))
    (hs : ∀ i ∈ is, i.branches = false ∧ i.keepsSp = true) (h : runIs (A := arch) linux oracle is s = some s') :
    M.run oracle (s, c) is.length = some (s', c + is.length) ∧ Memory.Frame s.mem s'.mem ∧
      s'.mem.WxorX ∧ s'.regs.rip = s.regs.rip + UInt64.ofNat (is.flatMap encode).length ∧
      RunAll oracle (fun x => x.regs.gpr .rsp = s.regs.gpr .rsp) (s, c) is.length :=
  Sel.run_straight (A := arch) laws c hwx (encodeAll_eq is) hc
    (fun i hi _ _ hx => ⟨exec_rip (hs i hi).1 hx, exec_keepsSp (hs i hi).2 hx⟩)
    h

/-- The run of `run_straight` has every state before its end within the instructions' code. -/
theorem run_straight_pcIn {oracle : Oracle} {is : List Instr} {s s' : State} (c : Nat)
    (hwx : s.mem.WxorX) (hc : s.mem.CodeAt s.regs.rip (is.flatMap encode))
    (hs : ∀ i ∈ is, i.branches = false ∧ i.keepsSp = true) (h : runIs (A := arch) linux oracle is s = some s') :
    Sel.RunBefore (A := arch) linux oracle (Sel.PcIn (A := arch) s.regs.rip (is.flatMap encode).length)
      (s, c) is.length :=
  Sel.run_straight_pcIn (A := arch) laws c hwx (encodeAll_eq is) hc
    (fun i hi _ _ hx => ⟨exec_rip (hs i hi).1 hx, exec_keepsSp (hs i hi).2 hx⟩) h

/- These are proved by `simp` rather than by `rfl`, because as `dsimp` steps their proofs would
not check at reducible transparency when `simp` discharges a hypothesis such as `t.mem = m.mem`
of `exec_ldI_of`. -/
@[simp] theorem State.withRegs_mem (s : State) (r : Regs) : (s.withRegs r).mem = s.mem := by
  simp [State.withRegs]
@[simp] theorem State.withRegs_world (s : State) (r : Regs) : (s.withRegs r).world = s.world := by
  simp [State.withRegs]
@[simp] theorem State.withRegs_regs (s : State) (r : Regs) : (s.withRegs r).regs = r := by
  simp [State.withRegs]

/-! ## Primitive lowerings -/

@[simp] theorem sext32_zero : sext32 0 = 0 := by decide
@[simp] theorem sext32_one : sext32 1 = 1 := by decide

theorem low_byte (v : UInt64) (c : Bool) :
    ((v &&& ~~~255) ||| (if c then 1 else 0)) &&& 255 = if c then 1 else 0 := by
  apply UInt64.toBitVec_inj.mp
  cases c <;> simp <;> ext i hi <;> simp [BitVec.getElem_and, BitVec.getElem_or] <;>
    generalize v.toBitVec[i] = b <;> revert b <;> revert i <;> decide

@[simp] theorem low_byte_one (v : UInt64) : ((v &&& ~~~255) ||| 1) &&& 255 = 1 := low_byte v true
@[simp] theorem low_byte_zero (v : UInt64) : (v &&& ~~~255) &&& 255 = 0 := by
  have := low_byte v false; simpa using this

theorem cond_cmp (a b : UInt64) :
    Cond.eval (Alu.eval .cmp a b).2 .e = decide (a = b) ∧
    Cond.eval (Alu.eval .cmp a b).2 .ne = !decide (a = b) ∧
    Cond.eval (Alu.eval .cmp a b).2 .b = decide (a < b) ∧
    Cond.eval (Alu.eval .cmp a b).2 .be = decide (a ≤ b) := by
  by_cases h : a = b
  · subst h; simp [Alu.eval, flagsOf, Cond.eval]
  · have hz : (a - b == 0) = false := by simp [Lean.Grind.AddCommGroup.sub_eq_zero_iff, h]
    have hn : a.toNat ≠ b.toNat := fun e => h (UInt64.toNat_inj.mp e)
    simp only [Alu.eval, flagsOf, Cond.eval, hz, h]
    simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le]
    by_cases hl : a.toNat < b.toNat
    · simp [hl, Nat.le_of_lt hl]
    · simp [hl]; omega

theorem mask63 (y : UInt64) : (y &&& 63) % 64 = y % 64 := by
  apply UInt64.toNat_inj.mp
  simp only [UInt64.toNat_mod, UInt64.toNat_and]
  have : (63 : UInt64).toNat = 2 ^ 6 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simp

/-- x64 masks a shift count to 6 bits, as Lean's `UInt64` shifts do. -/
theorem shl_mask (x y : UInt64) : x <<< (y &&& 63) = x <<< y := by
  rw [UInt64.shiftLeft_eq_shiftLeft_mod x (y &&& 63), UInt64.shiftLeft_eq_shiftLeft_mod x y,
    mask63]

theorem shr_mask (x y : UInt64) : x >>> (y &&& 63) = x >>> y := by
  rw [UInt64.shiftRight_eq_shiftRight_mod x (y &&& 63), UInt64.shiftRight_eq_shiftRight_mod x y,
    mask63]
/-- With the operands in `rax` and `r10`, the sequence `binCode op` leaves `BinOp.eval op x y` in
its result register, keeps `rsp`, and changes neither memory nor the world. -/
theorem binCode_correct (oracle : Oracle) (op : BinOp) (s : State) (x y : UInt64)
    (hx : s.regs.gpr .rax = x) (hy : s.regs.gpr .r10 = y) (hh : s.world.halted = false) :
    ∃ s', runIs (A := arch) linux oracle (binCode op).1 s = some s' ∧ s'.regs.gpr (binCode op).2 = op.eval x y ∧
      s'.regs.gpr .rsp = s.regs.gpr .rsp ∧ s'.mem = s.mem ∧ s'.world = s.world := by
  have hc := cond_cmp x y
  simp only [Alu.eval] at hc
  have hxl : x.toNat < 18446744073709551616 := x.toNat_lt
  have hq : x.toNat / y.toNat < 18446744073709551616 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.toNat_lt
  cases op
  case udiv =>
    by_cases hy0 : y = 0
    · subst hy0
      simp [binCode, runIs, exec, State.withRegs, Alu.eval, Alu.writes, hx, hy, hh, BinOp.eval,
        flagsOf, Cond.eval, Regs.set, -UInt64.toNat_and, -UInt64.toNat_or, -UInt64.toNat_xor,
        -UInt64.toNat_mul]
    · have hy' : y.toNat ≠ 0 := fun e => hy0 (UInt64.toNat_inj.mp (by simpa using e))
      simp [binCode, runIs, exec, State.withRegs, Alu.eval, Alu.writes, hx, hy, hh, BinOp.eval,
        flagsOf, Cond.eval, hy0, Regs.set, -UInt64.toNat_and, -UInt64.toNat_or,
        -UInt64.toNat_xor, -UInt64.toNat_mul, hy', hxl, hq, udiv_ofNat]
  case umod =>
    by_cases hy0 : y = 0
    · subst hy0
      simp [binCode, runIs, exec, State.withRegs, Alu.eval, Alu.writes, hx, hy, hh, BinOp.eval,
        flagsOf, Cond.eval, Regs.set, -UInt64.toNat_and, -UInt64.toNat_or, -UInt64.toNat_xor,
        -UInt64.toNat_mul, hxl]
    · have hy' : y.toNat ≠ 0 := fun e => hy0 (UInt64.toNat_inj.mp (by simpa using e))
      simp [binCode, runIs, exec, State.withRegs, Alu.eval, Alu.writes, hx, hy, hh, BinOp.eval,
        flagsOf, Cond.eval, hy0, Regs.set, -UInt64.toNat_and, -UInt64.toNat_or,
        -UInt64.toNat_xor, -UInt64.toNat_mul, hy', hxl, hq, udiv_ofNat, umod_eq]
  all_goals simp [binCode, runIs, exec, State.withRegs, Alu.eval, Alu.writes, hx, hy, hh,
    BinOp.eval, Regs.set, -UInt64.toNat_and, -UInt64.toNat_or, -UInt64.toNat_xor,
    -UInt64.toNat_mul]
  case shl =>
    split
    · rename_i h0
      have : x <<< y = x := by rw [← shl_mask, h0, UInt64.shiftLeft_zero]
      simp [this, hx]
    · simp [Shift.eval, shl_mask]
  case shr =>
    split
    · rename_i h0
      have : x >>> y = x := by rw [← shr_mask, h0, UInt64.shiftRight_zero]
      simp [this, hx]
    · simp [Shift.eval, shr_mask]
  all_goals rw [low_byte]
  all_goals simp only [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  all_goals by_cases hxy : x = y <;> simp [hxy]

/-! ## Displacements and branch targets -/

theorem sext32_ofNat {n : Nat} (h : n < 2 ^ 31) : sext32 (UInt32.ofNat n) = UInt64.ofNat n := by
  apply UInt64.toNat_inj.mp
  simp only [sext32, UInt64.toNat_ofBitVec, UInt64.toNat_ofNat']
  rw [BitVec.signExtend_eq_setWidth_of_msb_false]
  · simp; omega
  · rw [BitVec.msb_eq_false_iff_two_mul_lt]; simp; omega

theorem sext32_neg {n : Nat} (h0 : 0 < n) (h : n ≤ 2 ^ 31) :
    sext32 (0 - UInt32.ofNat n) = 0 - UInt64.ofNat n := by
  have e32 : (0 - UInt32.ofNat n).toNat = 2 ^ 32 - n := by
    rw [UInt32.toNat_sub, UInt32.toNat_ofNat']; simp; omega
  apply UInt64.toNat_inj.mp
  simp only [sext32, UInt64.toNat_ofBitVec]
  rw [BitVec.toNat_signExtend]
  have hm : (0 - UInt32.ofNat n).toBitVec.msb = true := by
    cases hb : (0 - UInt32.ofNat n).toBitVec.msb
    · rw [BitVec.msb_eq_false_iff_two_mul_lt] at hb
      simp only [UInt32.toNat_toBitVec, e32] at hb; omega
    · rfl
  rw [hm, BitVec.toNat_setWidth, UInt64.toNat_sub, UInt64.toNat_ofNat']
  simp only [UInt32.toNat_toBitVec, e32, ite_true]
  simp; omega

theorem sext32_ofInt {v : Int} (h1 : -2147483648 ≤ v) (h2 : v < 2147483648) :
    sext32 (UInt32.ofInt v) = UInt64.ofInt v := by
  rcases Int.lt_or_le v 0 with hv | hv
  · obtain ⟨n, rfl⟩ : ∃ n : Nat, v = -(n : Int) := ⟨v.natAbs, by omega⟩
    have e1 : UInt32.ofInt (-(n : Int)) = 0 - UInt32.ofNat n := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat']
      simp only [UInt32.ofInt, UInt32.toNat_ofNat']
      simp; omega
    have e2 : UInt64.ofInt (-(n : Int)) = 0 - UInt64.ofNat n := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_sub, UInt64.toNat_ofNat']
      simp only [UInt64.ofInt, UInt64.toNat_ofNat']
      simp; omega
    rw [e1, e2, sext32_neg (by omega) (by omega)]
  · obtain ⟨n, rfl⟩ : ∃ n : Nat, v = (n : Int) := ⟨v.toNat, by omega⟩
    have e1 : UInt32.ofInt (n : Int) = UInt32.ofNat n := by
      simp only [UInt32.ofInt]; congr 1; omega
    have e2 : UInt64.ofInt (n : Int) = UInt64.ofNat n := by
      simp only [UInt64.ofInt]
      apply UInt64.toNat_inj.mp; simp only [UInt64.toNat_ofNat']; omega
    rw [e1, e2, sext32_ofNat (by omega)]

/-- A resolved rel32 field reaches its target. -/
theorem rel32_spec {t n : UInt64} {r : UInt32} (h : rel32 t n = some r) : n + sext32 r = t := by
  simp only [rel32] at h
  split at h
  · rename_i hr
    cases h
    rw [sext32_ofInt hr.1 hr.2]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add]
    simp only [UInt64.ofInt, UInt64.toNat_ofNat']
    have := t.toNat_lt
    have := n.toNat_lt
    omega
  · cases h

/-- `[rsp + 8x]` is stack word `j + x`. -/
theorem slot_addr {lo j x : Nat} (hx : 8 * x < 2 ^ 31) :
    wa lo j + sext32 (UInt32.ofNat (8 * x)) = wa lo (j + x) := by
  rw [sext32_ofNat hx, wa_add]; simp [wa, Nat.mul_add, Nat.add_assoc]

/-- `[rsp + 8(x - c)]` is the word of slot `x ≥ c`, which is `j + x - c`. -/
theorem slotW_addr {lo j x c : Nat} (hx : 8 * (x - c) < 2 ^ 31) (hc : c ≤ x) :
    wa lo j + sext32 (UInt32.ofNat (8 * (x - c))) = wa lo (j + x - c) := by
  rw [slot_addr hx, show j + (x - c) = j + x - c by omega]

variable {P : Lin.Prog}

/-! ## Where the code is -/
/-- A sequence placed in memory resolves to instructions whose x64 encoding sits at its
address. -/
theorem seqAt_x64 {m : Memory} {refAddr : Asm.Ref → Option UInt64} {a : UInt64} {b : List SI}
    (h : Sel.SeqAt (A := arch) m refAddr a b) :
    ∃ ins : List Instr, Asm.resolveAt arch refAddr a b = some ins ∧ m.CodeAt a (ins.flatMap encode) := by
  obtain ⟨ins, code, hr, he, hc⟩ := h
  rw [encodeAll_eq] at he; cases he
  exact ⟨ins, hr, hc⟩

/-! ## The simulation relation

The relation is the shared frame relation at x64's convention `conv k`. A `call` pushes the
return address right above the callee's slots, so the caller's frame starts one word after the
callee's. `main`'s frame ends at the top of the stack, and the depth counts the return address of
`main`'s own call as 8 bytes. Location `x < k + c` of the running activation is the register
`loc k x`, and a call destroys the caller-saved ones, `k ≤ x`. -/

/-- A frameless function's locations are all registers. -/
theorem frameless_frame {k c : Nat} {fn : Lin.Fn} (h : frameless k c fn = true) : fn.frame ≤ k + c := by
  simp only [frameless, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1.1

/-- A frameless function has no data. -/
theorem frameless_data {k c : Nat} {fn : Lin.Fn} (h : frameless k c fn = true) : fn.dataW = 0 := by
  simp only [frameless, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  simp [Lin.Fn.dataW, h.1.2]

/-- A function that makes a call is not frameless. -/
theorem frameless_call {k c : Nat} {fn : Lin.Fn} {g : Nat} {args : List Operand} {d : Nat}
    (h : Lin.Instr.call g args d ∈ fn.code) : frameless k c fn = false := by
  cases hf : frameless k c fn with
  | false => rfl
  | true =>
    simp only [frameless, Bool.and_eq_true, List.all_eq_true] at hf
    simpa using (hf.2 _ h).1

/-- A frameless function saves no preserved location. -/
theorem frameless_saves {k c : Nat} {fn : Lin.Fn} (h : frameless k c fn = true)
    (rl : Nat → Nat) (P : Lin.Prog) (x : Nat) : RegAlloc.Live.saves rl P k fn x = false := by
  simp only [frameless, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  simp only [RegAlloc.Live.saves, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.any_eq_false]
  by_cases hx : x < k
  · refine Or.inr fun ins hi => ?_
    obtain ⟨hc, hk⟩ := h.2 ins hi
    have := hk x (List.mem_range.2 hx)
    cases ins <;> simp_all [RegAlloc.Live.changes, RegAlloc.Live.defsBy, RegAlloc.Live.defs]
  · exact Or.inl hx

theorem alignW_bounds (r : Bool) (w : Nat) : w ≤ alignW r w ∧ alignW r w ≤ w + 1 := by
  unfold alignW; omega

theorem abiW_cases (k c : Nat) (fn : Lin.Fn) :
    (abiW k c fn = 0 ∧ frameless k c fn = true) ∨
      (Sel.frameW k c fn.frame + fn.dataW ≤ abiW k c fn ∧
        abiW k c fn ≤ Sel.frameW k c fn.frame + fn.dataW + 1) := by
  unfold abiW; split
  · simp_all
  · exact Or.inr (alignW_bounds _ _)

theorem abiW_le (k c : Nat) (fn : Lin.Fn) : abiW k c fn ≤ Sel.frameW k c fn.frame + fn.dataW + 1 := by
  rcases abiW_cases k c fn with h | h <;> omega

/-- Under the standard convention a frame that is not empty, with the saved frame pointer and the
return address of a function that returns, is an even number of words, so a function entered with
`rsp` a multiple of 16, less the return address its `call` pushed when it returns, keeps `rsp` a
multiple of 16 after its entry and at each of its calls. -/
theorem abiW_even (k c : Nat) (fn : Lin.Fn) (h : frameless k c fn = false) :
    (abiW k c fn + 1 + if returns fn then 1 else 0) % 2 = 0 := by
  unfold abiW alignW; simp only [h, Bool.false_eq_true, ↓reduceIte]; split <;> omega

/-- The data block starts after the slots and save words and ends within the frame. -/
theorem dataOff_data (k c : Nat) (fn : Lin.Fn) : dataOff k c fn + fn.dataW ≤ abiW k c fn := by
  unfold dataOff abiW
  split
  · rename_i h; simp [frameless_data h]
  · exact (alignW_bounds _ _).1

/-- A slot lies below the data block. -/
theorem abiW_slot {k c : Nat} {fn : Lin.Fn} {x : Nat} (hx : x < fn.frame)
    (hk : k + c ≤ x) : x - (k + c) < dataOff k c fn := by
  unfold dataOff
  split
  · rename_i h; have := frameless_frame h; omega
  · unfold Sel.frameW; omega

theorem abiSaves_lt_abiW {k c : Nat} {P : Lin.Prog} {g x : Nat}
    (h : Sel.abiSaves k P g x = true) :
    saveBase k c (Sel.calleeFn P g) + x < dataOff k c (Sel.calleeFn P g) := by
  have hl := Sel.abiSaves_lt h
  rw [Sel.calleeFrame_eq_fn] at hl
  unfold dataOff saveBase
  split
  · rename_i hw
    unfold Sel.abiSaves at h
    cases hg : P.funs[g]? with
    | none => simp [hg] at h
    | some fn =>
      rw [Sel.calleeFn_eq hg] at hw
      simp [hg, frameless_saves hw] at h
  · unfold Sel.frameW; omega

/-- The register of kept-register slot `y` of an outside caller: the preserved register `preg y`
for `y < maxK`, and the frame pointer `rbp` at `maxK`. The caller's value of each is in the
outside caller's `regs y`. -/
def keptReg (y : Nat) : Reg := if y < maxK then preg y else .rbp

@[simp] theorem keptReg_of_lt {y : Nat} (h : y < maxK) : keptReg y = preg y := if_pos h

@[simp] theorem keptReg_maxK : keptReg maxK = .rbp := rfl

/-- Registers `r` hold, in each preserved register `preg y` that is no location because `k ≤ y`,
the value that the caller below the bottom activation `bt` left there. With `main` at the bottom
there is no caller, so nothing is required. -/
def KeepsCaller (k : Nat) (bt : Sel.Bottom) (r : Regs) : Prop :=
  match bt with
  | .main => True
  | .ext _ _ regs => ∀ y, k ≤ y → y < maxK → r.gpr (preg y) = regs y

/-- Registers that agree with `r` on the preserved registers that are no location keep the
caller's values when `r` does. -/
theorem KeepsCaller.of_eq {k : Nat} {bt : Sel.Bottom} {r r' : Regs}
    (h : ∀ y, k ≤ y → y < maxK → r'.gpr (preg y) = r.gpr (preg y)) (hr : KeepsCaller k bt r) :
    KeepsCaller k bt r' := by
  cases bt with
  | main => trivial
  | ext _ _ regs => exact fun y h1 h2 => (h y h1 h2).trans (hr y h1 h2)

/-- x64's frame convention with `k` preserved and `c` caller-saved register locations, on
platform `pl`, which supplies the memory invariant of its system-call code, the bytes that code
writes besides the call's own, the stack it uses below a frame and the oracles it serves. -/
def conv (k c : Nat) (mb : Sel.Flags) (pl : Plat := {}) (bt : Sel.Bottom := .main)
    (lf : RegAlloc.LiveFn := .of) : Sel.Conv arch where
  frameModel := frameModel.words k c
  fw := abiW k c
  off := dataOff k c
  slotB := k + c
  saveB := saveBase k c
  save_ne_slot _ _ _ hx hy _ := by unfold saveBase; omega
  fw_slot _ _ hx hk := abiW_slot hx hk
  off_data fn := dataOff_data k c fn
  fw_call fn _ _ _ h := by
    simp only [abiW, frameless_call h]; have := (alignW_bounds (returns fn) (Sel.frameW k c fn.frame + fn.dataW)).1
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  raW fn := abiW k c fn + 1
  raW_ge _ := Nat.le_succ _
  next fn := abiW k c fn + 2
  last fn := abiW k c fn + 1
  retOff P _ _ g args d :=
    match P.funs[g]?, (abiOps k c mb pl).argLd k c 0 (RegAlloc.Live.liveIn (lf.live P) g 0) (args.drop k) with
    | some gf, some al => Asm.seqSize arch
        (((abiOps k c mb pl).callOps c d gf.ret.length al).map (selOps k c mb pl).op ++
          [(abiOps k c mb pl).xfer g])
    | _, _ => 0
  xferLen := 5
  dtop := 8
  ok _ _ _ := True
  fnAddr _ := True
  k := k
  reg := fun (r : Regs) x => r.gpr (loc k x)
  c := c
  kill := (cls k c).across
  regOk _ r := KeepsCaller k bt r
  sys := pl.sys
  sys_frame := pl.sys_frame
  scr := pl.scr
  win := pl.sysWin
  oracleOk := pl.oracleOk
  saves P g x := Sel.abiSaves k P g x
  saves_lt _ _ _ h := Sel.abiSaves_lt h
  save_lt _ _ _ h := abiSaves_lt_abiW h
  next_ge _ := Nat.le_add_right _ _
  next_gt _ _ := Nat.lt_succ_self _
  last_ge _ := Nat.le_succ _
  next_le fn := by have := abiW_le k c fn; simp [FrameModel.words, frameModel]; omega
  last_le fn := by have := abiW_le k c fn; simp [FrameModel.words, frameModel]; omega
  botKeep lo m j fn regs := word m lo (j + abiW k c fn) = regs maxK
  botKeep_congr _ _ _ _ _ _ h hk := (h _ (Nat.le_refl _) (by omega)).trans hk
  tailOut lo m j fn r := r.gpr .rbp = word m lo (j + abiW k c fn)
  bot := bt
  live := lf

@[simp] theorem conv_k (k c : Nat) (mb : Sel.Flags) : (conv k c mb pl bt lf).k = k := rfl

@[simp] theorem conv_live (k c : Nat) (mb : Sel.Flags) (lf : RegAlloc.LiveFn) :
    (conv k c mb pl bt lf).live = lf := rfl

@[simp] theorem conv_c (k c : Nat) (mb : Sel.Flags) : (conv k c mb pl bt lf).c = c := rfl

@[simp] theorem conv_slotB (k c : Nat) (mb : Sel.Flags) : (conv k c mb pl bt lf).slotB = k + c := rfl

@[simp] theorem conv_saveB (k c : Nat) (mb : Sel.Flags) (fn : Lin.Fn) :
    (conv k c mb pl bt lf).saveB fn = saveBase k c fn := rfl

@[simp] theorem conv_fw {k c : Nat} (fn : Lin.Fn) : (conv k c mb pl bt lf).fw fn = abiW k c fn := rfl

@[simp] theorem conv_raW {k c : Nat} (fn : Lin.Fn) : (conv k c mb pl bt lf).raW fn = abiW k c fn + 1 := rfl

theorem conv_botKeep {k c lo j : Nat} {m : Memory} {fn : Lin.Fn} {regs : Nat → UInt64} :
    (conv k c mb pl bt lf).botKeep lo m j fn regs = (word m lo (j + abiW k c fn) = regs maxK) := rfl

@[simp] theorem conv_next {k c : Nat} (fn : Lin.Fn) : (conv k c mb pl bt lf).next fn = abiW k c fn + 2 := rfl

/-- The simulation relation between a Lin state and an x64 state, with `k` register
locations. -/
abbrev MatchAt (k c : Nat) (mb : Sel.Flags) (pl : Plat) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N : Nat) :=
  Sel.MatchAt (A := arch) (conv k c mb pl bt lf) P A symTab lo N

/-! ### The registers of the locations -/

/-- The registers that are no location's. They are the scratch registers `rax r10`, `r11`, which
`syscall` overwrites, and `rsp`. -/
def Reg.notLoc (r : Reg) : Bool :=
  r ∈ [Reg.rax, .r10, .r11, .rsp, .rbp]

theorem preg_ne {x : Nat} {r : Reg} (hr : r.notLoc = true) : preg x ≠ r := by
  intro h; subst h
  unfold preg at hr; split at hr <;> simp [Reg.notLoc] at hr

theorem preg_inj {x y : Nat} (hx : x < maxK) (hy : y < maxK) (h : preg x = preg y) : x = y := by
  have : ∀ a b : Fin 5, preg a = preg b → a = b := by decide
  exact congrArg Fin.val (this ⟨x, hx⟩ ⟨y, hy⟩ h)

/-- The bounds on the numbers of locations. -/
abbrev KC (k c : Nat) : Prop := k ≤ maxK ∧ c ≤ maxC

theorem loc_of_lt {k x : Nat} (hx : x < k) : loc k x = preg x := by simp [loc, hx]

theorem creg_ne {i : Nat} {r : Reg} (hr : r.notLoc = true) : creg i ≠ r := by
  intro h; subst h; unfold creg at hr; split at hr <;> simp [Reg.notLoc] at hr

theorem loc_ne {k x : Nat} {r : Reg} (hr : r.notLoc = true) : loc k x ≠ r := by
  unfold loc; split
  · exact preg_ne hr
  · exact creg_ne hr

theorem preg_ne_creg (x i : Nat) : preg x ≠ creg i := by
  unfold preg creg; split <;> split <;> decide

theorem creg_inj {i j : Nat} (hi : i < maxC) (hj : j < maxC) (h : creg i = creg j) : i = j := by
  have : ∀ a b : Fin 6, creg a = creg b → a = b := by decide
  exact congrArg Fin.val (this ⟨i, hi⟩ ⟨j, hj⟩ h)

theorem loc_inj {k c x y : Nat} (hk : KC k c) (hx : x < k + c) (hy : y < k + c)
    (h : loc k x = loc k y) : x = y := by
  obtain ⟨hk, hc⟩ := hk; simp only [maxK, maxC] at hk hc
  unfold loc at h
  split at h <;> split at h
  · exact preg_inj (by unfold maxK; omega) (by unfold maxK; omega) h
  · exact absurd h (preg_ne_creg _ _)
  · exact absurd h.symm (preg_ne_creg _ _)
  · have := creg_inj (by unfold maxC; omega) (by unfold maxC; omega) h; omega

/-- A preserved location's register is no caller-saved location's. -/
theorem preg_ne_loc {k x y : Nat} (hy : k ≤ y) : preg x ≠ loc k y := by
  unfold loc; split
  · omega
  · exact preg_ne_creg _ _

theorem preg_mem (y : Nat) : preg y ∈ [Reg.rbx, .r12, .r13, .r14, .r15] := by
  unfold preg; split <;> simp

/-- A register that is neither `rsp` nor a preserved register is free. -/
theorem free_of {k : Nat} {r : Reg}
    (h : r ∉ [Reg.rsp, .rbx, .r12, .r13, .r14, .r15] := by decide) : Free k r :=
  ⟨fun e => h (by rw [e]; exact List.mem_cons_self),
    fun y _ _ e => h (List.mem_cons_of_mem _ (e ▸ preg_mem y))⟩

/-- Registers none of which is `rsp` or a preserved register are free. -/
theorem free_all {k : Nat} {l : List Reg}
    (h : ∀ r ∈ l, r ∉ [Reg.rsp, .rbx, .r12, .r13, .r14, .r15] := by simp [Instr.writes, Alu.writes]) :
    ∀ r ∈ l, Free k r := fun r hr => free_of (h r hr)

/-- A location's register is free. -/
theorem free_loc (k x : Nat) : Free k (loc k x) := by
  refine ⟨loc_ne rfl, fun y hky hy e => ?_⟩
  unfold loc at e; split at e
  · have := preg_inj (Nat.lt_of_lt_of_le ‹x < k› (Nat.le_trans hky (Nat.le_of_lt hy))) hy e
    omega
  · exact preg_ne_creg y _ e.symm

@[simp] theorem preg_ne_rsp (x : Nat) : preg x ≠ .rsp := preg_ne rfl
@[simp] theorem preg_ne_rax (x : Nat) : preg x ≠ .rax := preg_ne rfl
@[simp] theorem preg_ne_rcx (x : Nat) : preg x ≠ .rcx := by unfold preg; split <;> decide
@[simp] theorem preg_ne_r10 (x : Nat) : preg x ≠ .r10 := preg_ne rfl
@[simp] theorem preg_ne_rbp (x : Nat) : preg x ≠ .rbp := preg_ne rfl
@[simp] theorem loc_ne_rsp (k x : Nat) : loc k x ≠ .rsp := loc_ne rfl
@[simp] theorem loc_ne_rax (k x : Nat) : loc k x ≠ .rax := loc_ne rfl
@[simp] theorem loc_ne_r10 (k x : Nat) : loc k x ≠ .r10 := loc_ne rfl
@[simp] theorem loc_ne_rbp (k x : Nat) : loc k x ≠ .rbp := loc_ne rfl

/-- The location of caller-saved register `i`: a location whose register is `creg i` is `k + i`. -/
theorem loc_eq_creg {k c x i : Nat} (hk : KC k c) (hx : x < k + c) (hi : i < maxC)
    (h : loc k x = creg i) : x = k + i := by
  obtain ⟨-, hc⟩ := hk
  unfold loc at h
  split at h
  · exact absurd h (preg_ne_creg _ _)
  · have := creg_inj (by unfold maxC at hc ⊢; omega) hi h; omega

/-- The scratch registers of selected code are `rax r10`. -/
def Reg.scratch (r : Reg) : Bool := r ∈ [Reg.rax, .r10]

theorem binKill_ne_rsp {op : BinOp} {r : Reg} (h : r ∈ binKill op) : r ≠ .rsp := by
  cases op <;> simp [binKill] at h <;> (try rcases h with rfl | rfl | rfl) <;> (try subst h) <;> decide

/-- A register `binR` writes, its destination or a scratch or killed register, is `rsp` or a
preserved register of no location at or above `k` only when its destination is. -/
theorem binW_ok {op : BinOp} {d r : Reg} {k : Nat} (hd : Free k d)
    (h : r = d ∨ r.scratch = true ∨ r ∈ binKill op) : Free k r := by
  rcases h with rfl | h | h
  · exact hd
  · exact free_of (by revert h; cases r <;> decide)
  · exact free_of (by
      cases op <;> simp [binKill] at h <;> (try rcases h with rfl | rfl | rfl) <;> (try subst h) <;> decide)

/-- A location in `rcx`, `rdi`, `rsi` or `rdx` is caller-saved location `k + 2`, `k + 3`,
`k + 4` or `k + 5`. -/
theorem loc_fix {k c x : Nat} (hk : KC k c) (hx : x < k + c) (h : loc k x ∈ fixRegs) :
    ∃ i, (i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) ∧ x = k + i ∧ i < c := by
  simp only [fixRegs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h
  · have := loc_eq_creg (i := 2) hk hx (by decide) h; exact ⟨2, by omega, this, by omega⟩
  · have := loc_eq_creg (i := 3) hk hx (by decide) h; exact ⟨3, by omega, this, by omega⟩
  · have := loc_eq_creg (i := 4) hk hx (by decide) h; exact ⟨4, by omega, this, by omega⟩
  · have := loc_eq_creg (i := 5) hk hx (by decide) h; exact ⟨5, by omega, this, by omega⟩

/-- A location in a register that a division or remainder destroys is in the clobber set of
every such `bin`. -/
theorem kill_bin {k c : Nat} (hk : KC k c) {op : BinOp} {x : Nat} (hx : x < k + c)
    (h : loc k x ∈ binKill op) : k ≤ x ∧ ∀ y a b, (conv k c mb pl bt lf).kill (.bin op y a b) x = true := by
  have hf : loc k x ∈ fixRegs := by
    cases op <;> simp only [binKill, List.mem_cons, List.not_mem_nil, or_false] at h <;>
      simp [fixRegs, h] <;> rcases h with h | h | h <;> simp [h]
  obtain ⟨i, hi, rfl, hic⟩ := loc_fix hk hx hf
  refine ⟨by omega, fun y a b => ?_⟩
  have e : loc k (k + i) = creg i := by
    unfold loc; rw [ite_eq_right_iff.2 fun h => absurd h (by omega)]; congr 1; omega
  rw [e] at h
  rcases hi with rfl | rfl | rfl | rfl <;> cases op <;> simp [binKill, creg] at h <;>
    simp [conv, RegAlloc.Alloc.Classes.across, cls, List.mem_filter, hic]

/-- A location in a system-call register is caller-saved and in every extern call's clobber
set. -/
theorem kill_ext {k c : Nat} (hk : KC k c) {x : Nat} (hx : x < k + c) (h : loc k x ∈ fixRegs) :
    k ≤ x ∧ ∀ sym nr y args, (conv k c mb pl bt lf).kill (.ext sym nr y args) x = true := by
  obtain ⟨i, hi, rfl, hic⟩ := loc_fix hk hx h
  refine ⟨by omega, fun _ _ _ _ => ?_⟩
  rcases hi with rfl | rfl | rfl | rfl <;>
    simp [conv, RegAlloc.Alloc.Classes.across, cls, List.mem_filter, hic]


/-! ### Runs: what straight-line code leaves alone -/

/-- A run of instructions other than `syscall` leaves the world unchanged, and every register
that no instruction writes. When no instruction stores, it leaves memory unchanged too. -/
theorem runIs_frame {oracle : Oracle} : ∀ {is : List Instr} {s s' : State}, (∀ i ∈ is, i ≠ .syscall) →
    runIs (A := arch) linux oracle is s = some s' →
    s'.world = s.world ∧ (∀ r, (∀ i ∈ is, r ∉ i.writes) → s'.regs.gpr r = s.regs.gpr r) ∧
      ((∀ i ∈ is, i.stores = false) → s'.mem = s.mem)
  | [], _, _, _, h => by cases h; exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
  | i :: is, s, s', hs, h => by
    simp only [runIs] at h
    split at h
    · cases h
    · obtain ⟨t, ht, h'⟩ := Option.bind_eq_some_iff.1 h
      have hi := hs i List.mem_cons_self
      obtain ⟨w, g, mm⟩ := runIs_frame (fun i' h => hs i' (List.mem_cons_of_mem _ h)) h'
      refine ⟨w.trans (exec_world hi ht), fun r hr => (g r fun i' h => hr i' (List.mem_cons_of_mem _ h)).trans
        (exec_gpr hi ht r (hr i List.mem_cons_self)), fun hst => (mm fun i' h => hst i' (List.mem_cons_of_mem _ h)).trans
        (exec_mem hi (hst i List.mem_cons_self) ht)⟩

/-- One instruction as a run. -/
theorem runIs_one {oracle : Oracle} {i : Instr} {t t' : State} (hh : t.world.halted = false)
    (he : exec (linux.trap oracle) i (encode i).length t = some t') :
    runIs (A := arch) linux oracle [i] t = some t' := by
  rw [runIs_cons (A := arch) linux hh he, runIs_nil]

/-- The state after an instruction of length `n` that sets `r` to `v` and falls through. -/
def State.upd (t : State) (r : Reg) (v : UInt64) (n : Nat) : State :=
  t.withRegs { t.regs.set r v with rip := t.regs.rip + UInt64.ofNat n }

@[simp] theorem State.upd_mem (t : State) (r : Reg) (v : UInt64) (n : Nat) :
    (t.upd r v n).mem = t.mem := rfl
@[simp] theorem State.upd_world (t : State) (r : Reg) (v : UInt64) (n : Nat) :
    (t.upd r v n).world = t.world := rfl
@[simp] theorem State.upd_gpr (t : State) (r r' : Reg) (v : UInt64) (n : Nat) :
    (t.upd r v n).regs.gpr r' = if r' = r then v else t.regs.gpr r' := by
  simp [State.upd, Regs.set]

/-- `upd` keeps memory, the world and `rsp`, sets `r` to `v` and keeps every other register. -/
theorem upd_facts {t : State} {r : Reg} (hr : r ≠ .rsp) (v : UInt64) (n : Nat) :
    (t.upd r v n).mem = t.mem ∧ (t.upd r v n).world = t.world ∧
      (t.upd r v n).regs.gpr .rsp = t.regs.gpr .rsp ∧ (t.upd r v n).regs.gpr r = v ∧
      ∀ r', r' ≠ r → (t.upd r v n).regs.gpr r' = t.regs.gpr r' :=
  ⟨rfl, rfl, by simp [Ne.symm hr], by simp, fun r' h => by simp [h]⟩

/-- `mov d, r` copies `r` into `d` and falls through. -/
theorem exec_mv {trap : State → Option State} {t : State} {d r : Reg} {n : Nat} :
    exec trap (.movRR d r) n t = some (t.upd d (t.regs.gpr r) n) := rfl

/-! These lemmas let `simp` execute the register instructions without unfolding `exec`, so that
`exec` of a helper such as `ldI r o` is left for its own lemma. -/
section ExecSimp
variable {trap : State → Option State} {s : State} {n : Nat} {d r : Reg}

@[simp] theorem exec_movRI (v : UInt64) : exec trap (.movRI d v) n s =
    some (s.withRegs { s.regs.set d v with rip := s.regs.rip + UInt64.ofNat n }) := rfl
@[simp] theorem exec_movRR : exec trap (.movRR d r) n s =
    some (s.withRegs { s.regs.set d (s.regs.gpr r) with rip := s.regs.rip + UInt64.ofNat n }) := rfl
@[simp] theorem exec_lea (x : Mem) : exec trap (.lea d x) n s =
    some (s.withRegs { s.regs.set d (x.addr s.regs (s.regs.rip + UInt64.ofNat n)) with
      rip := s.regs.rip + UInt64.ofNat n }) := rfl
@[simp] theorem exec_aluRR (op : Alu) : exec trap (.aluRR op d r) n s =
    some (s.withRegs ⟨(if op.writes then s.regs.set d (op.eval (s.regs.gpr d) (s.regs.gpr r)).1
      else s.regs).gpr, s.regs.rip + UInt64.ofNat n, (op.eval (s.regs.gpr d) (s.regs.gpr r)).2⟩) :=
  rfl
@[simp] theorem exec_aluRI (op : Alu) (v : UInt32) : exec trap (.aluRI op d v) n s =
    some (s.withRegs ⟨(if op.writes then s.regs.set d (op.eval (s.regs.gpr d) (sext32 v)).1
      else s.regs).gpr, s.regs.rip + UInt64.ofNat n, (op.eval (s.regs.gpr d) (sext32 v)).2⟩) :=
  rfl
@[simp] theorem exec_setcc (c : Cond) : exec trap (.setcc c d) n s =
    some (s.withRegs { s.regs.set d ((s.regs.gpr d &&& ~~~0xFF) |||
      (if c.eval s.regs.flags then 1 else 0)) with rip := s.regs.rip + UInt64.ofNat n }) := rfl
@[simp] theorem exec_load (x : Mem) : exec trap (.load d x) n s =
    (load64 s.mem (x.addr s.regs (s.regs.rip + UInt64.ofNat n))).bind fun v =>
      some (s.withRegs { s.regs.set d v with rip := s.regs.rip + UInt64.ofNat n }) := rfl
@[simp] theorem exec_movzx : exec trap (.movzx d r) n s =
    some (s.withRegs { s.regs.set d (s.regs.gpr r &&& 0xFF) with
      rip := s.regs.rip + UInt64.ofNat n }) := rfl

end ExecSimp

theorem resolveAt_ops {refAddr : Asm.Ref → Option UInt64} :
    ∀ (is : List Instr) (a : UInt64), Asm.resolveAt arch refAddr a (is.map SI.op) = some is :=
  Sel.resolveAt_map (A := arch) (op := SI.op) fun _ _ => rfl

theorem resolveAt_ops_inv {refAddr : Asm.Ref → Option UInt64} {is ins : List Instr} {a : UInt64}
    (h : Asm.resolveAt arch refAddr a (is.map SI.op) = some ins) : ins = is := by
  rw [resolveAt_ops] at h; exact (Option.some.inj h).symm

/-- A sequence that starts with plain instructions resolves to them, followed by the rest. -/
theorem resolveAt_ops_append {refAddr : Asm.Ref → Option UInt64} :
    ∀ (xs : List Instr) (ys : List SI) (p : UInt64) (ins : List Instr),
    Asm.resolveAt arch refAddr p (xs.map .op ++ ys) = some ins →
    ∃ ins', ins = xs ++ ins' ∧
      Asm.resolveAt arch refAddr (p + UInt64.ofNat (xs.flatMap encode).length) ys = some ins'
  | [], ys, p, ins, h => ⟨ins, rfl, by simpa using h⟩
  | x :: xs, ys, p, ins, h => by
    obtain ⟨i, is, h₁, h₂, rfl⟩ := Asm.resolveAt_cons_inv h
    cases h₁
    obtain ⟨ins', rfl, h'⟩ := resolveAt_ops_append xs ys _ _ h₂
    refine ⟨ins', rfl, ?_⟩
    rwa [List.flatMap_cons, List.length_append, UInt64.ofNat_add, ← UInt64.add_assoc]

/-! ### Instructions that move the stack pointer -/

/-- `sub rsp, 8G` moves `rsp` down `G` words. -/
theorem exec_subSp {trap : State → Option State} {s : State} {lo k G n : Nat}
    (hsp : s.regs.gpr .rsp = wa lo k) (hG : 8 * G < 2 ^ 31) (hk : G ≤ k) :
    ∃ s', exec trap (.aluRI .sub .rsp (UInt32.ofNat (8 * G))) n s = some s' ∧ s'.mem = s.mem ∧
      s'.world = s.world ∧ s'.regs.gpr .rsp = wa lo (k - G) ∧
      s'.regs.rip = s.regs.rip + UInt64.ofNat n := by
  refine ⟨_, rfl, rfl, rfl, ?_, rfl⟩
  simp only [Alu.writes, hsp, sext32_ofNat hG, State.withRegs_regs, ite_true, Regs.set_gpr_same]
  apply UInt64.toNat_inj.mp
  simp only [wa, UInt64.toNat_sub, UInt64.toNat_ofNat']
  simp; omega

/-- `add rsp, 8G` moves `rsp` up `G` words and keeps every other register. -/
theorem exec_addSp {trap : State → Option State} {s : State} {lo k G n : Nat}
    (hsp : s.regs.gpr .rsp = wa lo k) (hG : 8 * G < 2 ^ 31) :
    ∃ s', exec trap (.aluRI .add .rsp (UInt32.ofNat (8 * G))) n s = some s' ∧ s'.mem = s.mem ∧
      s'.world = s.world ∧ s'.regs.gpr .rsp = wa lo (k + G) ∧
      s'.regs.rip = s.regs.rip + UInt64.ofNat n ∧ ∀ r, r ≠ .rsp → s'.regs.gpr r = s.regs.gpr r := by
  refine ⟨_, rfl, rfl, rfl, ?_, rfl, fun r hr => by simp [Alu.writes, hr]⟩
  simp only [Alu.writes, hsp, sext32_ofNat hG, State.withRegs_regs, ite_true, Regs.set_gpr_same,
    wa_add]
  simp [wa, Nat.mul_add, Nat.add_assoc]

/-- `ret` with `rsp` at stack word `k` jumps to the address stored there and pops it. -/
theorem exec_ret {trap : State → Option State} {s : State} {lo k n : Nat} {ra : UInt64}
    (hsp : s.regs.gpr .rsp = wa lo k) (hra : load64 s.mem (wa lo k) = some ra) :
    ∃ s', exec trap .ret n s = some s' ∧ s'.mem = s.mem ∧ s'.world = s.world ∧
      s'.regs.gpr .rsp = wa lo (k + 1) ∧ s'.regs.rip = ra ∧
      ∀ r, r ≠ .rsp → s'.regs.gpr r = s.regs.gpr r := by
  simp only [exec, hsp, hra, Option.map_some]
  exact ⟨_, rfl, rfl, rfl, by simp [wa_succ], rfl, fun r hr => by simp [hr]⟩

/-- `call rel` with `rsp` at stack word `k` stores the return address in word `k - 1` and jumps
by `rel`. -/
theorem exec_call {trap : State → Option State} {s : State} {lo k n : Nat} {r : UInt32}
    {mem' : Memory} (hsp : s.regs.gpr .rsp = wa lo k) (hk : 0 < k)
    (hst : store64 s.mem (wa lo (k - 1)) (s.regs.rip + UInt64.ofNat n) = some mem') :
    ∃ s', exec trap (.call r) n s = some s' ∧ s'.mem = mem' ∧ s'.world = s.world ∧
      s'.regs.gpr .rsp = wa lo (k - 1) ∧ s'.regs.rip = s.regs.rip + UInt64.ofNat n + sext32 r := by
  simp only [exec, hsp, wa_pred hk, hst, Option.map_some]
  exact ⟨_, rfl, rfl, rfl, by simp, rfl⟩

/-- `push src` with `rsp` at stack word `k` stores `src` in word `k - 1`, moves `rsp` there and
keeps every other register. -/
theorem exec_push {trap : State → Option State} {s : State} {lo k n : Nat} {src : Reg}
    {mem' : Memory} (hsp : s.regs.gpr .rsp = wa lo k) (hk : 0 < k)
    (hst : store64 s.mem (wa lo (k - 1)) (s.regs.gpr src) = some mem') :
    ∃ s', exec trap (.push src) n s = some s' ∧ s'.mem = mem' ∧ s'.world = s.world ∧
      s'.regs.gpr .rsp = wa lo (k - 1) ∧ s'.regs.rip = s.regs.rip + UInt64.ofNat n ∧
      ∀ r, r ≠ .rsp → s'.regs.gpr r = s.regs.gpr r := by
  simp only [exec, hsp, wa_pred hk, hst, Option.map_some]
  exact ⟨_, rfl, rfl, rfl, by simp, rfl, fun r hr => by simp [hr]⟩

/-- `pop d` with `rsp` at stack word `k` loads word `k` into `d`, moves `rsp` up one word and keeps
every other register. -/
theorem exec_pop {trap : State → Option State} {s : State} {lo k n : Nat} {d : Reg} {v : UInt64}
    (hd : d ≠ .rsp) (hsp : s.regs.gpr .rsp = wa lo k) (hv : load64 s.mem (wa lo k) = some v) :
    ∃ s', exec trap (.pop d) n s = some s' ∧ s'.mem = s.mem ∧ s'.world = s.world ∧
      s'.regs.gpr .rsp = wa lo (k + 1) ∧ s'.regs.gpr d = v ∧
      s'.regs.rip = s.regs.rip + UInt64.ofNat n ∧
      ∀ r, r ≠ .rsp → r ≠ d → s'.regs.gpr r = s.regs.gpr r := by
  simp only [exec, hsp, hv, Option.bind_some]
  exact ⟨_, rfl, rfl, rfl, by simp [hd.symm, wa_succ], by simp, rfl,
    fun r h1 h2 => by simp [h1, h2]⟩

/-- `runIs_cons` with the instruction's length taken from its encoding. -/
theorem runIs_cons' {oracle : Oracle} {i : Instr} {is : List Instr} {t t₁ : State}
    (hh : t.world.halted = false) (he : exec (linux.trap oracle) i (encode i).length t = some t₁) :
    runIs (A := arch) linux oracle (i :: is) t = runIs (A := arch) linux oracle is t₁ :=
  runIs_cons (A := arch) linux hh he

theorem word_eq_of_load {m : Memory} {lo N k : Nat} {v : UInt64} (hR : Region m lo N) (hk : k < N)
    (h : load64 m (wa lo k) = some v) : word m lo k = v := by
  rw [load_wa hR hk] at h; exact Option.some.inj h

section Match
variable {k c : Nat} {P : Lin.Prog} {AP : Asm.Prog arch} {symTab : String → Option UInt64} {lo N : Nat}
  {s : Lin.State} {m : State} {fn : Lin.Fn} {f : Asm.Fn arch} {a : UInt64} {j : Nat}

/-- In a related state, `rip` is at the label of the Lin instruction. -/
theorem MatchAt.rip (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P AP symTab lo N s m fn f a j) :
    m.regs.rip = a + UInt64.ofNat (f.labelOff s.pc) := Sel.MatchAt.rip hM

/-- A slot of the running frame lies in the region. -/
theorem MatchAt.roomW (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P AP symTab lo N s m fn f a j) {x : Nat}
    (hx : x < fn.frame) (hk : k + c ≤ x) : j + x - (k + c) < N := by
  have := Sel.MatchAt.room hM
  have := (conv k c mb pl bt lf).off_data fn
  have := (conv k c mb pl bt lf).fw_slot fn x hx hk
  simp only [conv_slotB] at this
  omega

/-- A location `y` of the running frame holds its Lin value in register `loc k y` when
`y < k + c`, and in its frame slot otherwise. -/
theorem loc_val (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P AP symTab lo N s m fn f a j) {y : Nat} (hy : y < fn.frame) :
    (if y < k + c then m.regs.gpr (loc k y) else word m.mem lo (j + y - (k + c))) = s.frame y :=
  hM.locs y hy

/-- What a slot load needs of a state `t` reached inside the block of a related state `m` whose
frame starts at word `j`: the region, `m`'s words from `j` on and `m`'s `rsp`, and it has not
halted. -/
structure FetchW (lo N j : Nat) (m t : State) : Prop where
  region : Region t.mem lo N
  words : ∀ i, j ≤ i → i < N → word t.mem lo i = word m.mem lo i
  sp : t.regs.gpr .rsp = m.regs.gpr .rsp
  halted : t.world.halted = false

/-- What an operand fetch needs of a state `t` reached inside the block of a related state `m`
whose frame starts at word `j`. The state `t` keeps the region, `m`'s words from `j` on, `m`'s
`rsp` and `m`'s location registers, and it has not halted. -/
structure Fetch (k c lo N j : Nat) (m t : State) : Prop extends FetchW lo N j m t where
  regs : ∀ x, x < k + c → t.regs.gpr (loc k x) = m.regs.gpr (loc k x)

/-- A register location holds its Lin value in a state that keeps its register. -/
theorem reg_of_keep (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P AP symTab lo N s m fn f a j) {t : State} {y : Nat}
    (hy : y < fn.frame) (hyk : y < k + c) (h : t.regs.gpr (loc k y) = m.regs.gpr (loc k y)) :
    t.regs.gpr (loc k y) = s.frame y := by
  rw [h]
  have := loc_val hM hy; rw [ite_eq_left hyk] at this; exact this

/-- In a state that satisfies `Fetch`, a register location holds its Lin value. -/
theorem Fetch.reg (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P AP symTab lo N s m fn f a j) {t : State} (hF : Fetch k c lo N j m t)
    {y : Nat} (hy : y < fn.frame) (hyk : y < k + c) : t.regs.gpr (loc k y) = s.frame y :=
  reg_of_keep hM hy hyk (hF.regs y hyk)

/-- `ldI` loads an immediate or a slot operand that is not a register location into `r`. -/
theorem exec_ldI_loc (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P AP symTab lo N s m fn f a j) (hsm : fn.frame + fn.dataW < 2 ^ 24)
    {t : State} (hF : FetchW lo N j m t) {trap : State → Option State} {r : Reg} {o : Operand}
    {n : Nat} (ho : Lin.OpsBelow [o] fn.frame) (hslot : ∀ y, o = .slot y → k + c ≤ y) :
    exec trap (ldI (k + c) r o) n t = some (t.upd r (o.eval s.frame) n) := by
  cases o with
  | imm w => rfl
  | slot y =>
    have hy : y < fn.frame := ho y List.mem_cons_self
    have hroom := hM.roomW hy (hslot y rfl)
    have hv := loc_val hM hy
    have := hslot y rfl
    rw [ite_eq_right (by omega)] at hv
    simp only [ldI, exec, Mem.addr, slotMem, hF.sp.trans hM.sp,
      slot_addr (by omega : 8 * (y - (k + c)) < 2 ^ 31), show j + (y - (k + c)) = j + y - (k + c) by omega,
      load_wa hF.region (show j + y - (k + c) < N by omega),
      hF.words (j + y - (k + c)) (by omega) (by omega), hv, Option.bind_some]
    rfl

/-- `ldTo` puts an operand's value into register `r` and keeps every other register. For a
register location it is a copy, or nothing when the location's register is `r`. -/
theorem run_ldTo {oracle : Oracle} (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P AP symTab lo N s m fn f a j) (hsm : fn.frame + fn.dataW < 2 ^ 24)
    {t : State} (hF : FetchW lo N j m t) {r : Reg} (hr : r ≠ .rsp) {o : Operand}
    (ho : Lin.OpsBelow [o] fn.frame)
    (hK : ∀ y, o = .slot y → y < k + c → t.regs.gpr (loc k y) = m.regs.gpr (loc k y)) :
    ∃ t', runIs (A := arch) linux oracle (ldTo k c r o) t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.gpr .rsp = t.regs.gpr .rsp ∧ t'.regs.gpr r = o.eval s.frame ∧
      ∀ r', r' ≠ r → t'.regs.gpr r' = t.regs.gpr r' := by
  by_cases hreg : ∃ y, o = .slot y ∧ y < k + c
  · obtain ⟨y, rfl, hyk⟩ := hreg
    have hy : y < fn.frame := ho y List.mem_cons_self
    by_cases he : loc k y = r
    · rw [show ldTo k c r (.slot y) = [] by simp [ldTo, hyk, he]]
      exact ⟨t, rfl, rfl, rfl, rfl, by rw [← he, reg_of_keep hM hy hyk (hK y rfl hyk)]; rfl,
        fun _ _ => rfl⟩
    · rw [show ldTo k c r (.slot y) = [.movRR r (loc k y)] by simp [ldTo, hyk, he]]
      refine ⟨_, runIs_one hF.halted exec_mv, upd_facts hr _ _ |>.1, (upd_facts hr _ _).2.1,
        (upd_facts hr _ _).2.2.1, ?_, (upd_facts hr _ _).2.2.2.2⟩
      rw [(upd_facts hr _ _).2.2.2.1, reg_of_keep hM hy hyk (hK y rfl hyk)]; rfl
  · have e : ldTo k c r o = [ldI (k + c) r o] := by
      cases o with
      | imm w => rfl
      | slot y => simp only [ldTo]; rw [ite_eq_right fun h => hreg ⟨y, rfl, h⟩]
    rw [e]
    exact ⟨_, runIs_one hF.halted (exec_ldI_loc hM hsm hF ho fun y hy => by
      subst hy; exact Nat.le_of_not_lt fun h => hreg ⟨y, rfl, h⟩), upd_facts hr _ _⟩

/-- `src` puts an operand's value into the register it names, keeping every register but `r`.
A register location is used in place, with no instruction. -/
theorem run_src {oracle : Oracle} (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P AP symTab lo N s m fn f a j) (hsm : fn.frame + fn.dataW < 2 ^ 24)
    {t : State} (hF : FetchW lo N j m t) {r : Reg} (hr : r ≠ .rsp) {o : Operand}
    (ho : Lin.OpsBelow [o] fn.frame)
    (hK : ∀ y, o = .slot y → y < k + c → t.regs.gpr (loc k y) = m.regs.gpr (loc k y)) :
    ∃ t', runIs (A := arch) linux oracle (src k c r o).1 t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.gpr .rsp = t.regs.gpr .rsp ∧
      t'.regs.gpr (src k c r o).2 = o.eval s.frame ∧ ∀ r', r' ≠ r → t'.regs.gpr r' = t.regs.gpr r' := by
  by_cases hreg : ∃ y, o = .slot y ∧ y < k + c
  · obtain ⟨y, rfl, hyk⟩ := hreg
    rw [show src k c r (.slot y) = ([], loc k y) by simp [src, hyk]]
    exact ⟨t, rfl, rfl, rfl, rfl, reg_of_keep hM (ho y List.mem_cons_self) hyk (hK y rfl hyk),
      fun _ _ => rfl⟩
  · have e : src k c r o = ([ldI (k + c) r o], r) := by
      cases o with
      | imm w => rfl
      | slot y => simp only [src]; rw [ite_eq_right fun h => hreg ⟨y, rfl, h⟩]
    rw [e]
    exact ⟨_, runIs_one hF.halted (exec_ldI_loc hM hsm hF ho fun y hy => by
      subst hy; exact Nat.le_of_not_lt fun h => hreg ⟨y, rfl, h⟩), upd_facts hr _ _⟩

/-- The register that `src` names is `r` or the register of a location below `k + c`. -/
theorem src_reg (k c : Nat) (r : Reg) (o : Operand) :
    (src k c r o).2 = r ∨ ∃ y, y < k + c ∧ (src k c r o).2 = loc k y := by
  cases o with
  | imm w => exact Or.inl rfl
  | slot y =>
    simp only [src]; split
    · exact Or.inr ⟨y, ‹_›, rfl⟩
    · exact Or.inl rfl

end Match

/-! ### Binary operations on registers -/

/-- A two-operand ALU instruction that writes sets `d` to `d op r`. -/
theorem exec_aluW {trap : State → Option State} {t : State} {op : Alu} (hw : op.writes = true)
    {d r : Reg} {n : Nat} : ∃ t', exec trap (.aluRR op d r) n t = some t' ∧
      t'.regs.gpr = (t.regs.set d (op.eval (t.regs.gpr d) (t.regs.gpr r)).1).gpr ∧
      t'.mem = t.mem ∧ t'.world = t.world :=
  ⟨_, exec_aluRR op, by simp only [State.withRegs_regs]; rw [hw]; rfl, rfl, rfl⟩

/-- `alu2` sets `d` to `g n m`, given a two-operand instruction `f` that sets its first register
to `g` of both. The operation `g` must commute when `comm` is set, and `m` must not be `rax`. -/
theorem alu2_correct {oracle : Oracle} {comm : Bool} {f : Reg → Reg → Instr} {g : UInt64 → UInt64 → UInt64}
    (hf : ∀ (t : State) d r, ∃ t', exec (linux.trap oracle) (f d r) (encode (f d r)).length t = some t' ∧
      t'.regs.gpr = (t.regs.set d (g (t.regs.gpr d) (t.regs.gpr r))).gpr ∧ t'.mem = t.mem ∧
      t'.world = t.world)
    (hc : comm = true → ∀ a b, g a b = g b a) {s : State} {d n m : Reg} (hm : m ≠ .rax)
    (hh : s.world.halted = false) :
    ∃ s', runIs (A := arch) linux oracle (alu2 comm f d n m) s = some s' ∧
      s'.regs.gpr d = g (s.regs.gpr n) (s.regs.gpr m) := by
  unfold alu2
  by_cases h1 : d = n
  · subst h1
    obtain ⟨t, e, hg, -, -⟩ := hf s d m
    exact ⟨t, by simp only [ite_true]; exact runIs_one hh e, by rw [hg]; simp⟩
  · rw [ite_eq_right h1]
    by_cases h2 : d = m
    · subst h2; rw [ite_eq_left rfl]
      cases comm
      · simp only [Bool.false_eq_true, ite_false]
        obtain ⟨t, e, hg, -, hw⟩ := hf (s.upd .rax (s.regs.gpr n) (encode (.movRR .rax n)).length) .rax d
        refine ⟨_, by
          rw [runIs_cons' hh exec_mv, runIs_cons' (by simpa using hh) e]
          exact runIs_one (by rw [hw]; simpa using hh) exec_mv, ?_⟩
        simp [hg, hm]
      · simp only [ite_true]
        obtain ⟨t, e, hg, -, -⟩ := hf s d n
        exact ⟨t, runIs_one hh e, by rw [hg]; simp [hc rfl]⟩
    · rw [ite_eq_right h2]
      obtain ⟨t, e, hg, -, hw⟩ := hf (s.upd d (s.regs.gpr n) (encode (.movRR d n)).length) d m
      exact ⟨t, by rw [runIs_cons' hh exec_mv]; exact runIs_one (by simpa using hh) e,
        by rw [hg]; simp [Ne.symm h2]⟩

/-- The Lin operation of an x64 shift. -/
def Shift.op : Shift → BinOp
  | .shl => .shl
  | .shr => .shr

/-- A shift by `cl` sets `d` to the Lin shift of `d` by `rcx`, since x64 masks the count to six
bits as Lean's shifts do. -/
theorem exec_shift {trap : State → Option State} {t : State} (op : Shift) {d : Reg} {n : Nat} :
    ∃ t', exec trap (.shiftCL op d) n t = some t' ∧
      t'.regs.gpr = (t.regs.set d (op.op.eval (t.regs.gpr d) (t.regs.gpr .rcx))).gpr ∧
      t'.mem = t.mem ∧ t'.world = t.world := by
  simp only [exec]
  split
  · rename_i h0
    refine ⟨_, rfl, ?_, rfl, rfl⟩
    funext r
    simp only [State.withRegs_regs, Regs.set]
    split
    · subst r
      cases op
      · show _ = _ <<< _; rw [← shl_mask, h0, UInt64.shiftLeft_zero]
      · show _ = _ >>> _; rw [← shr_mask, h0, UInt64.shiftRight_zero]
    · rfl
  · refine ⟨_, rfl, ?_, rfl, rfl⟩
    cases op <;> simp [Shift.eval, Shift.op, BinOp.eval, shl_mask, shr_mask, State.withRegs, Regs.set]

/-- `mov d, r` unless `d` is `r` sets `d` to `r` and keeps every other register, memory and the
world. -/
theorem run_mvIf {oracle : Oracle} {s : State} (d r : Reg) (hh : s.world.halted = false) :
    ∃ s₁ : State, runIs (A := arch) linux oracle (if d = r then [] else [.movRR d r]) s = some s₁ ∧
      s₁.regs.gpr d = s.regs.gpr r ∧ (∀ x, x ≠ d → s₁.regs.gpr x = s.regs.gpr x) ∧
      s₁.world = s.world := by
  split
  · rename_i h; subst h; exact ⟨s, rfl, rfl, fun _ _ => rfl, rfl⟩
  · exact ⟨_, runIs_one hh exec_mv, by simp, fun x hx => by simp [hx], rfl⟩

/-- `run_mvIf` with the test written the other way round. -/
theorem run_mvIf' {oracle : Oracle} {s : State} (d r : Reg) (hh : s.world.halted = false) :
    ∃ s₁ : State, runIs (A := arch) linux oracle (if r = d then [] else [.movRR d r]) s = some s₁ ∧
      s₁.regs.gpr d = s.regs.gpr r ∧ (∀ x, x ≠ d → s₁.regs.gpr x = s.regs.gpr x) ∧
      s₁.world = s.world := by
  have e : (if r = d then ([] : List Instr) else [.movRR d r]) = if d = r then [] else [.movRR d r] := by
    by_cases h : d = r <;> simp [h, eq_comm]
  rw [e]; exact run_mvIf d r hh

/-- `shiftR` sets `d` to `n` shifted by `m`, provided `m` is not `rax`. -/
theorem shiftR_correct {oracle : Oracle} (op : Shift) {s : State} {d n m : Reg} (hm : m ≠ .rax)
    (hh : s.world.halted = false) :
    ∃ s', runIs (A := arch) linux oracle (shiftR op d n m) s = some s' ∧
      s'.regs.gpr d = op.op.eval (s.regs.gpr n) (s.regs.gpr m) := by
  unfold shiftR
  split
  · obtain ⟨s₁, h1, ha1, hk1, hw1⟩ := run_mvIf' (oracle := oracle) (s := s) .rax n hh
    obtain ⟨s₂, h2, hc2, hk2, hw2⟩ := run_mvIf' (oracle := oracle) (s := s₁) .rcx m (by rw [hw1]; exact hh)
    obtain ⟨s₃, e3, g3, -, w3⟩ := exec_shift (trap := linux.trap oracle) (t := s₂) op (d := .rax)
      (n := (encode (.shiftCL op .rax)).length)
    obtain ⟨s₄, h4, hd4, -, -⟩ := run_mvIf (oracle := oracle) (s := s₃) d .rax (by rw [w3, hw2, hw1]; exact hh)
    have hr : runIs (A := arch) linux oracle ((if n = .rax then [] else [.movRR .rax n]) ++
        (if m = .rcx then [] else [.movRR .rcx m]) ++
        .shiftCL op .rax :: (if d = .rax then [] else [.movRR d .rax])) s = some s₄ := by
      rw [runIs_append, runIs_append, h1, Option.bind_some, h2, Option.bind_some,
        runIs_cons' (by rw [hw2, hw1]; exact hh) e3]
      exact h4
    refine ⟨s₄, hr, ?_⟩
    have hv : s₃.regs.gpr .rax = op.op.eval (s.regs.gpr n) (s.regs.gpr m) := by
      rw [g3]; simp [hk2 .rax (by decide), ha1, hc2, hk1 m hm]
    by_cases hd : d = .rax
    · subst hd; simp_all
    · rw [hd4, hv]
  · rename_i hc
    simp only [not_or, not_and, Decidable.not_not] at hc
    obtain ⟨s₁, h1, hc1, hk1, hw1⟩ := run_mvIf' (oracle := oracle) (s := s) .rcx m hh
    have hn1 : s₁.regs.gpr n = s.regs.gpr n := by
      by_cases hn : n = .rcx
      · have := hc.1 hn; subst this; subst hn; rw [hc1]
      · exact hk1 n hn
    obtain ⟨s₂, h2, hv2, hk2, hw2⟩ := run_mvIf (oracle := oracle) (s := s₁) d n (by rw [hw1]; exact hh)
    obtain ⟨s₃, e3, g3, -, w3⟩ := exec_shift (trap := linux.trap oracle) (t := s₂) op (d := d)
      (n := (encode (.shiftCL op d)).length)
    refine ⟨s₃, by rw [runIs_append, runIs_append, h1, Option.bind_some, h2, Option.bind_some]
                   exact runIs_one (by rw [hw2, hw1]; exact hh) e3, ?_⟩
    simp [g3, hv2, hn1, hk2 .rcx (Ne.symm hc.2), hc1]

/-- `shiftI` sets `d` to `n` shifted by `w`. -/
theorem shiftI_correct {oracle : Oracle} (op : Shift) {s : State} {d n : Reg} {w : UInt64}
    (hh : s.world.halted = false) :
    ∃ s', runIs (A := arch) linux oracle (shiftI op d n w) s = some s' ∧
      s'.regs.gpr d = op.op.eval (s.regs.gpr n) w := by
  obtain ⟨s₁, h1, hv1, hw1⟩ : ∃ s₁ : State, runIs (A := arch) linux oracle
      ((if n = .rcx then [.movRR .rax .rcx] else []) ++ [.movRI .rcx w]) s = some s₁ ∧
      s₁.regs.gpr (if n = .rcx then .rax else n) = s.regs.gpr n ∧ s₁.regs.gpr .rcx = w ∧
      s₁.world = s.world := by
    by_cases hn : n = .rcx
    · subst hn
      refine ⟨(s.upd .rax (s.regs.gpr .rcx) (encode (.movRR .rax .rcx)).length).upd .rcx w
        (encode (.movRI .rcx w)).length, ?_, by simp, by simp, rfl⟩
      rw [ite_eq_left rfl, List.singleton_append, runIs_cons' hh exec_mv]
      exact runIs_one (by simpa using hh) rfl
    · refine ⟨s.upd .rcx w (encode (.movRI .rcx w)).length, ?_, by simp [hn], by simp, rfl⟩
      rw [ite_eq_right hn, List.nil_append]
      exact runIs_one hh rfl
  obtain ⟨s₂, h2, hv2⟩ := shiftR_correct (oracle := oracle) op (s := s₁) (d := d)
    (n := if n = .rcx then .rax else n) (m := .rcx) (by decide) (by rw [hw1.2]; exact hh)
  refine ⟨s₂, by unfold shiftI; rw [runIs_append, h1, Option.bind_some]; exact h2, ?_⟩
  rw [hv2, hv1, hw1.1]

/-- The condition `binR` sets for a comparison. -/
def cmpCond : BinOp → Cond
  | .eq => .e
  | .ne => .ne
  | .ult => .b
  | _ => .be

/-- `cmpR` sets `d` to 1 when the comparison of `n` with `m` holds and to 0 otherwise. -/
theorem cmpR_correct {oracle : Oracle} {op : BinOp} (hop : op = .eq ∨ op = .ne ∨ op = .ult ∨ op = .ule)
    {s : State} {d n m : Reg} (hh : s.world.halted = false) :
    ∃ s', runIs (A := arch) linux oracle (cmpR (cmpCond op) d n m) s = some s' ∧
      s'.regs.gpr d = op.eval (s.regs.gpr n) (s.regs.gpr m) := by
  refine ⟨_, by rw [cmpR, runIs_cons' hh (exec_aluRR _), runIs_cons' (by simpa using hh) (exec_setcc _)]
                exact runIs_one (by simpa using hh) exec_movzx, ?_⟩
  have hc := cond_cmp (s.regs.gpr n) (s.regs.gpr m)
  simp only [State.withRegs_regs, Regs.set_gpr_same, Alu.writes, Bool.false_eq_true, ite_false]
  rw [low_byte]
  rcases hop with rfl | rfl | rfl | rfl <;>
    simp only [cmpCond, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, BinOp.eval] <;>
    by_cases h : s.regs.gpr n = s.regs.gpr m <;> simp [h]

/-- `divR` copies the operands into `rax` and `r10`, runs `binCode` and copies the result into
`d`, which computes any operation for `n ≠ r10` and `m ≠ rax`. -/
theorem divR_correct {oracle : Oracle} (op : BinOp) {s : State} {d n m : Reg} (hn : n ≠ .r10)
    (hm : m ≠ .rax) (hh : s.world.halted = false) :
    ∃ s', runIs (A := arch) linux oracle (divR op d n m) s = some s' ∧
      s'.regs.gpr (binRes op d) = op.eval (s.regs.gpr n) (s.regs.gpr m) := by
  obtain ⟨s₁, h1, ha1, hm1, hw1⟩ : ∃ s₁ : State, runIs (A := arch) linux oracle
      (if n = .rax then [] else [.movRR .rax n]) s = some s₁ ∧ s₁.regs.gpr .rax = s.regs.gpr n ∧
      s₁.regs.gpr m = s.regs.gpr m ∧ s₁.world = s.world := by
    split
    · rename_i h; subst h; exact ⟨s, rfl, rfl, rfl, rfl⟩
    · exact ⟨_, runIs_one hh exec_mv, by simp, by simp [hm], rfl⟩
  obtain ⟨s₂, h2, ha2, hc2, hw2⟩ : ∃ s₂ : State, runIs (A := arch) linux oracle
      (if m = .r10 then [] else [.movRR .r10 m]) s₁ = some s₂ ∧ s₂.regs.gpr .rax = s.regs.gpr n ∧
      s₂.regs.gpr .r10 = s.regs.gpr m ∧ s₂.world = s.world := by
    split
    · rename_i h; subst h; exact ⟨s₁, rfl, ha1, hm1, hw1⟩
    · exact ⟨_, runIs_one (by rw [hw1]; exact hh) exec_mv, by simp [ha1], by simp [hm1], hw1⟩
  obtain ⟨s₃, h3, hv3, -, -, hw3⟩ := binCode_correct oracle op s₂ _ _ ha2 hc2 (by rw [hw2]; exact hh)
  unfold divR
  rw [runIs_append, runIs_append, runIs_append, h1, Option.bind_some, h2, Option.bind_some, h3,
    Option.bind_some]
  unfold binRes
  split
  · exact ⟨s₃, rfl, hv3⟩
  · exact ⟨_, runIs_one (by rw [hw3, hw2]; exact hh) exec_mv, by simp [hv3]⟩

/-- When `binCode op` leaves its result in `rax`, the result register `binRes op d` is `d`. -/
theorem binRes_of {op : BinOp} (h : (binCode op).2 = .rax) (d : Reg) : binRes op d = d := by
  unfold binRes; split <;> simp_all

/-- `cmp n, imm32`, `setcc` and `movzx` set `d` to 1 when the comparison of `n` with the
sign-extended immediate holds and to 0 otherwise. -/
theorem cmpI_correct {oracle : Oracle} {op : BinOp} (hop : op = .eq ∨ op = .ne ∨ op = .ult ∨ op = .ule)
    {s : State} {d n : Reg} {i : UInt32} (hh : s.world.halted = false) :
    ∃ s', runIs (A := arch) linux oracle (cmpI (cmpCond op) d n i) s = some s' ∧
      s'.regs.gpr d = op.eval (s.regs.gpr n) (sext32 i) := by
  refine ⟨_, by rw [cmpI, runIs_cons' hh (exec_aluRI _ _), runIs_cons' (by simpa using hh) (exec_setcc _)]
                exact runIs_one (by simpa using hh) exec_movzx, ?_⟩
  have hc := cond_cmp (s.regs.gpr n) (sext32 i)
  simp only [State.withRegs_regs, Regs.set_gpr_same, Alu.writes, Bool.false_eq_true, ite_false]
  rw [low_byte]
  rcases hop with rfl | rfl | rfl | rfl <;>
    simp only [cmpCond, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, BinOp.eval] <;>
    by_cases h : s.regs.gpr n = sext32 i <;> simp [h]

/-- `aluI` sets `d` to `n op imm`. -/
theorem aluI_correct {oracle : Oracle} {op : Alu} (hw : op.writes = true) {s : State} {d n : Reg}
    {i : UInt32} (hh : s.world.halted = false) :
    ∃ s', runIs (A := arch) linux oracle (aluI op d n i) s = some s' ∧
      s'.regs.gpr d = (op.eval (s.regs.gpr n) (sext32 i)).1 := by
  have e : ∀ t : State, ∃ t', exec (linux.trap oracle) (.aluRI op d i) (encode (.aluRI op d i)).length t =
      some t' ∧ t'.regs.gpr d = (op.eval (t.regs.gpr d) (sext32 i)).1 ∧ t'.world = t.world :=
    fun t => ⟨_, exec_aluRI op i, by simp only [State.withRegs_regs]; rw [hw]; simp, rfl⟩
  unfold aluI; split
  · rename_i h; subst h
    obtain ⟨t, h1, h2, -⟩ := e s
    exact ⟨t, runIs_one hh h1, h2⟩
  · obtain ⟨t, h1, h2, -⟩ := e (s.upd d (s.regs.gpr n) (encode (.movRR d n)).length)
    exact ⟨t, by rw [List.singleton_append, runIs_cons' hh exec_mv]; exact runIs_one (by simpa using hh) h1,
      by rw [h2]; simp⟩

/-- The immediate form `binImm` leaves `n op w` in `binRes op d`. -/
theorem binImm_correct {oracle : Oracle} {op : BinOp} {d n : Reg} {w : UInt64}
    {c : List Instr} (h : binImm op d n w = some c) {s : State} (hh : s.world.halted = false) :
    ∃ s', runIs (A := arch) linux oracle c s = some s' ∧
      s'.regs.gpr (binRes op d) = op.eval (s.regs.gpr n) w := by
  unfold binImm at h
  by_cases hm : fitsI32 w = true
  · simp only [hm, ite_true] at h
    have hw' : sext32 w.toUInt32 = w := by simpa [fitsI32] using hm
    have ha : ∀ (op' : Alu) (g : BinOp), op'.writes = true → binRes g d = d →
        (∀ x, (op'.eval x w).1 = g.eval x w) → c = aluI op' d n w.toUInt32 →
        ∃ s', runIs (A := arch) linux oracle c s = some s' ∧ s'.regs.gpr (binRes g d) = g.eval (s.regs.gpr n) w := by
      intro op' g hw hr he hc; subst hc
      obtain ⟨s', h1, h2⟩ := aluI_correct (oracle := oracle) hw (d := d) (n := n) (i := w.toUInt32) hh
      exact ⟨s', h1, by rw [hr, h2, hw', he]⟩
    have hcm : ∀ g : BinOp, (g = .eq ∨ g = .ne ∨ g = .ult ∨ g = .ule) → binRes g d = d →
        c = cmpI (cmpCond g) d n w.toUInt32 →
        ∃ s', runIs (A := arch) linux oracle c s = some s' ∧ s'.regs.gpr (binRes g d) = g.eval (s.regs.gpr n) w := by
      intro g hg hr hc; subst hc
      obtain ⟨s', h1, h2⟩ := cmpI_correct (oracle := oracle) hg (d := d) (n := n) (i := w.toUInt32) hh
      exact ⟨s', h1, by rw [hr, h2, hw']⟩
    cases op <;> simp only [Option.some.injEq, reduceCtorEq] at h
    case add =>
      split at h
      · rename_i h1; subst h1; cases h
        exact ⟨_, runIs_one hh exec_mv, by simp [binRes_of (op := .add) rfl, BinOp.eval]⟩
      split at h
      · exact ha .add .add rfl (binRes_of rfl d) (fun _ => rfl) h.symm
      · cases h
        exact ⟨_, runIs_one hh (exec_lea _), by
          simp [binRes_of (op := .add) rfl, BinOp.eval, Mem.addr, hw']⟩
    case sub => exact ha .sub .sub rfl (binRes_of rfl d) (fun _ => rfl) h.symm
    case band => exact ha .and .band rfl (binRes_of rfl d) (fun _ => rfl) h.symm
    case bor => exact ha .or .bor rfl (binRes_of rfl d) (fun _ => rfl) h.symm
    case bxor => exact ha .xor .bxor rfl (binRes_of rfl d) (fun _ => rfl) h.symm
    case eq => exact hcm .eq (by simp) (binRes_of rfl d) h.symm
    case ne => exact hcm .ne (by simp) (binRes_of rfl d) h.symm
    case ult => exact hcm .ult (by simp) (binRes_of rfl d) h.symm
    case ule => exact hcm .ule (by simp) (binRes_of rfl d) h.symm
    case mul =>
      split at h
      · rename_i h1; subst h1; cases h
        exact ⟨_, runIs_one hh exec_mv, by simp [binRes_of (op := .mul) rfl, BinOp.eval]⟩
      · cases h
    case shl => cases h; rw [binRes_of rfl]; exact shiftI_correct .shl hh
    case shr => cases h; rw [binRes_of rfl]; exact shiftI_correct .shr hh
  · simp only [hm] at h; cases h

/-- An ALU instruction that writes, in the form `alu2_correct` takes. -/
theorem aluF {oracle : Oracle} {op : Alu} (hw : op.writes = true) (t : State) (d r : Reg) :
    ∃ t', exec (linux.trap oracle) (.aluRR op d r) (encode (.aluRR op d r)).length t = some t' ∧
      t'.regs.gpr = (t.regs.set d ((op.eval (t.regs.gpr d) (t.regs.gpr r)).1)).gpr ∧
      t'.mem = t.mem ∧ t'.world = t.world := exec_aluW hw

/-- `imul` in the form `alu2_correct` takes. -/
theorem imulF {oracle : Oracle} (t : State) (d r : Reg) :
    ∃ t', exec (linux.trap oracle) (.imul d r) (encode (.imul d r)).length t = some t' ∧
      t'.regs.gpr = (t.regs.set d (t.regs.gpr d * t.regs.gpr r)).gpr ∧
      t'.mem = t.mem ∧ t'.world = t.world := ⟨_, rfl, rfl, rfl, rfl⟩

/-- For every Lin binary operation, `binR d n m op` leaves `n op m` in `binRes op d`, provided
`n` is not `r10` and `m` is not `rax`. -/
theorem binR_correct {oracle : Oracle} (op : BinOp) {s : State} {d n m : Reg} (hn : n ≠ .r10)
    (hm : m ≠ .rax) (hh : s.world.halted = false) :
    ∃ s', runIs (A := arch) linux oracle (binR d n m op) s = some s' ∧
      s'.regs.gpr (binRes op d) = op.eval (s.regs.gpr n) (s.regs.gpr m) := by
  cases op
  case udiv => exact divR_correct .udiv hn hm hh
  case umod => exact divR_correct .umod hn hm hh
  all_goals (rw [binRes_of rfl]; simp only [binR])
  case add =>
    exact alu2_correct (f := .aluRR .add) (g := fun a b => (Alu.eval .add a b).1)
      (aluF rfl) (fun _ a b => UInt64.add_comm a b) hm hh
  case sub =>
    exact alu2_correct (comm := false) (f := .aluRR .sub)
      (g := fun a b => (Alu.eval .sub a b).1) (aluF rfl) nofun hm hh
  case mul => exact alu2_correct (f := .imul) imulF (fun _ a b => UInt64.mul_comm a b) hm hh
  case band =>
    exact alu2_correct (f := .aluRR .and) (g := fun a b => (Alu.eval .and a b).1)
      (aluF rfl) (fun _ a b => UInt64.and_comm a b) hm hh
  case bor =>
    exact alu2_correct (f := .aluRR .or) (g := fun a b => (Alu.eval .or a b).1)
      (aluF rfl) (fun _ a b => UInt64.or_comm a b) hm hh
  case bxor =>
    exact alu2_correct (f := .aluRR .xor) (g := fun a b => (Alu.eval .xor a b).1)
      (aluF rfl) (fun _ a b => UInt64.xor_comm a b) hm hh
  case shl => exact shiftR_correct (oracle := oracle) .shl hm hh
  case shr => exact shiftR_correct (oracle := oracle) .shr hm hh
  case eq => exact cmpR_correct (oracle := oracle) (op := .eq) (Or.inl rfl) hh
  case ne => exact cmpR_correct (oracle := oracle) (op := .ne) (Or.inr (Or.inl rfl)) hh
  case ult => exact cmpR_correct (oracle := oracle) (op := .ult) (Or.inr (Or.inr (Or.inl rfl))) hh
  case ule => exact cmpR_correct (oracle := oracle) (op := .ule) (Or.inr (Or.inr (Or.inr rfl))) hh


/-- Whether an instruction may appear in a block that computes into `d` and may destroy `S`. It
is not `syscall`, does not branch or store, and writes only `d`, scratch registers and `S`. -/
def Instr.okIn (d : Reg) (S : List Reg) (i : Instr) : Bool :=
  i != .syscall && !i.branches && !i.stores && i.writes.all fun r => r == d || r.scratch || S.contains r

theorem Instr.okIn_spec {d : Reg} {S : List Reg} {i : Instr} (h : i.okIn d S = true) :
    i ≠ .syscall ∧ i.branches = false ∧ i.stores = false ∧
      ∀ r ∈ i.writes, r = d ∨ r.scratch = true ∨ r ∈ S := by
  simp only [Instr.okIn, Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true',
    List.all_eq_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, fun r hr => (h.2 r hr).elim (·.elim Or.inl (Or.inr ∘ Or.inl))
    (Or.inr ∘ Or.inr)⟩

theorem binR_okIn (op : BinOp) (d n m : Reg) : (binR d n m op).all (Instr.okIn d (binKill op)) = true := by
  cases op <;> simp only [binR, alu2, shiftR, cmpR, divR, binCode] <;> (repeat' split) <;>
    simp [Instr.okIn, Instr.writes, Instr.branches, Instr.stores, Alu.writes, Reg.scratch, binKill]

/-- Every instruction of `binR` is straight-line, is not `syscall`, does not store, and writes
only `d`, scratch registers and `binKill op`. -/
theorem binR_instrs (op : BinOp) (d n m : Reg) : ∀ i ∈ binR d n m op, i ≠ .syscall ∧
    i.branches = false ∧ i.stores = false ∧
      ∀ r ∈ i.writes, r = d ∨ r.scratch = true ∨ r ∈ binKill op :=
  fun i hi => Instr.okIn_spec (List.all_eq_true.1 (binR_okIn op d n m) i hi)

/-! ## The operations -/

@[simp] theorem ldI_branches (c : Nat) (r : Reg) (o : Operand) : (ldI c r o).branches = false := by
  cases o <;> rfl
@[simp] theorem ldI_writes (c : Nat) (r : Reg) (o : Operand) : (ldI c r o).writes = [r] := by
  cases o <;> rfl
@[simp] theorem ldI_stores (c : Nat) (r : Reg) (o : Operand) : (ldI c r o).stores = false := by
  cases o <;> rfl
@[simp] theorem ldI_ne_syscall (c : Nat) (r : Reg) (o : Operand) : ldI c r o ≠ .syscall := by
  cases o <;> nofun
@[simp] theorem ldWR_branches (w : Flat.Width) (d : Reg) (m : Mem) : (ldWR w d m).branches = false := by
  cases w <;> rfl
@[simp] theorem ldWR_writes (w : Flat.Width) (d : Reg) (m : Mem) : (ldWR w d m).writes = [d] := by
  cases w <;> rfl
@[simp] theorem stWR_branches (w : Flat.Width) (r : Reg) (m : Mem) : (stWR w r m).branches = false := by
  cases w <;> rfl
@[simp] theorem stWR_writes (w : Flat.Width) (r : Reg) (m : Mem) : (stWR w r m).writes = [] := by
  cases w <;> rfl

/-- A straight instruction other than `syscall` that writes only free registers keeps the
convention's register invariant, so it is straight under the convention. -/
theorem sc {k c : Nat} {mb : Sel.Flags} {oracle : Oracle} {i : Instr} (h : Sel.Straight (A := arch) linux oracle i)
    (hs : i ≠ .syscall) (hw : ∀ r ∈ i.writes, Free k r) :
    Sel.StraightC (conv k c mb pl bt lf) linux oracle i :=
  ⟨h, fun _ _ _ he hr => KeepsCaller.of_eq (fun y hky hy =>
    exec_gpr hs he _ fun hm => (hw _ hm).2 y hky hy rfl) hr, fun _ _ _ => rfl⟩


theorem straight_of {oracle : Oracle} {i : Instr} (h : i.branches = false ∧ i.keepsSp = true) :
    Sel.Straight (A := arch) linux oracle i :=
  fun _ _ hx => ⟨exec_rip h.1 hx, exec_keepsSp h.2 hx⟩

theorem resolve_lea_sym {refAddr : Asm.Ref → Option UInt64} {addr D : UInt64}
    {ds : String} {d : Reg} (hD : refAddr (.sym ds) = some D) {i : Instr}
    (h : SI.resolve refAddr addr (.lea d (.sym ds)) = some i) :
    ∃ r, i = .lea d (.rip r) ∧ addr + 7 + sext32 r = D := by
  have e7 : (encode (.lea d (.rip 0))).length = 7 := by simp [encode, encW, encModRM, le32]
  simp only [SI.resolve, hD, Option.bind_some, e7] at h
  cases hr : rel32 D (addr + UInt64.ofNat 7) with
  | none => rw [hr] at h; cases h
  | some r => rw [hr] at h; cases h; exact ⟨r, rfl, rel32_spec hr⟩

/-- A sequence of plain instructions around one `lea` of a symbol resolves to the same
instructions, with a `rip`-relative displacement in the `lea` that reaches the symbol. -/
theorem resolveAt_lea_sym {refAddr : Asm.Ref → Option UInt64} {D : UInt64}
    {ds : String} {d : Reg} (hD : refAddr (.sym ds) = some D) (xs ys : List Instr) {p : UInt64}
    {ins : List Instr}
    (h : Asm.resolveAt arch refAddr p (xs.map .op ++ .lea d (.sym ds) :: ys.map .op) =
      some ins) :
    ∃ r, ins = xs ++ .lea d (.rip r) :: ys ∧
      p + UInt64.ofNat (xs.flatMap encode).length + 7 + sext32 r = D := by
  obtain ⟨ins', rfl, h'⟩ := resolveAt_ops_append xs _ p ins h
  obtain ⟨i, is, h₁, h₂, rfl⟩ := Asm.resolveAt_cons_inv h'
  obtain ⟨r, rfl, hr⟩ := resolve_lea_sym hD h₁
  exact ⟨r, by rw [resolveAt_ops_inv h₂], hr⟩

theorem fnOk_iff {k c : Nat} {fn : Lin.Fn} :
    (selector k c mb lvo pl ms (P := Ps)).fnOk fn = true ↔
      (fn.frame + fn.dataW < 2 ^ 24 ∧ fn.ret.length ≤ 8) ∧ KC k c ∧ (c = 0 ∨ fn.ret.length ≤ 5) := by
  simp only [selector, fnOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.or_eq_true]
  constructor
  · intro h; exact ⟨⟨h.1.1.1.1, h.1.1.1.2⟩, ⟨h.1.1.2, h.1.2⟩, h.2⟩
  · intro h; exact ⟨⟨⟨⟨h.1.1, h.1.2⟩, h.2.1.1⟩, h.2.1.2⟩, h.2.2⟩

/-- A function the selector accepts has fewer than `2^24` locations and data words together. -/
theorem fnOk_slots {k c : Nat} {fn : Lin.Fn} (h : (selector k c mb lvo pl ms (P := Ps)).fnOk fn = true) :
    fn.frame + fn.dataW < 2 ^ 24 :=
  (fnOk_iff.1 h).1.1

/-- A selection on platform `pl` is the shared driver's selection with the selector on `pl`. -/
theorem select_okP {k c : Nat} {P : Lin.Prog} {A : Asm.Prog arch} (h : select k c P mb pl = .ok A) :
    Sel.select (selector k c mb (RegAlloc.Live.of P) pl (Sel.fnSym P.main) P) P = .ok A := by
  unfold select at h; split at h
  · cases h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · exact h
      · cases h

/-- Every function of a program that `select` accepts has code. -/
theorem select_code {k c : Nat} {P : Lin.Prog} {A : Asm.Prog arch} (h : select k c P mb pl = .ok A)
    (g : Nat) : Sel.HasCode P g := by
  unfold select at h; split at h
  · cases h
  split at h
  · cases h
  rename_i hn
  intro gf hg he
  exact hn (List.any_eq_true.2 ⟨gf, List.mem_of_getElem? hg, by simp [he]⟩)

/-- An accepted selection gives each own function of nonempty code an address of its own. -/
theorem select_codeSized {k c : Nat} {P : Lin.Prog} {A : Asm.Prog arch} (h : select k c P mb pl = .ok A) :
    Sel.CodeSized P A := Sel.select_codeSized (select_okP h)

/-- `select_okP` on Linux, whose selector does not depend on the name of `main`. -/
theorem select_ok {k c : Nat} {P : Lin.Prog} {A : Asm.Prog arch} (h : select k c P mb = .ok A) :
    Sel.select (selector k c mb (RegAlloc.Live.of P) (P := P)) P = .ok A :=
  select_okP h

/-- An accepted selection passed the argument check. -/
theorem abiArgs_of_select {k c : Nat} {P : Lin.Prog} {A : Asm.Prog arch} (h : select k c P mb pl = .ok A) :
    abiArgs k c (RegAlloc.Live.of P) P = true := by
  unfold select at h; split at h
  · cases h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hn; simpa using hn

/-- An accepted selection with caller-saved locations passed the clobber check. -/
theorem clob_of_select {k c : Nat} {P : Lin.Prog} {A : Asm.Prog arch} (h : select k c P mb pl = .ok A) :
    Sel.ClobOk (conv k c mb pl bt .of) P := by
  unfold select at h; split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hc
    rcases hc with rfl | hc
    · exact Or.inr fun ins y => by
        simp only [conv, RegAlloc.Alloc.Classes.across, cls, Nat.add_zero, Bool.and_eq_false_iff,
          decide_eq_false_iff_not]; omega
    · exact Or.inl hc
  · cases h

/-- What the proofs read of an accepted x64 selection of `P` into `AP` on platform `pl` with the
live sets `lf` (evidence only): the shared driver's selection with the selector of those live sets,
the argument check and the clobber check. An accepted whole-program selection gives it with
the live sets `RegAlloc.Live.of`, and a module's selection with the live sets its compile computed.
-/
structure SelectedWith (k c : Nat) (mb : Sel.Flags) (lf : RegAlloc.LiveFn) (P : Lin.Prog)
    (AP : Asm.Prog arch) (pl : Plat := {}) : Prop where
  sel : Sel.select (selector k c mb (lf.live P) pl (Sel.fnSym P.main) P) P = .ok AP
  /-- the argument check of the standard convention -/
  args : abiArgs k c (lf.live P) P = true
  clob : c = 0 ∨ RegAlloc.Live.clobOk (cls k c).across (lf.live P) P = true

/-- An accepted whole-program selection is a selection with the live sets `RegAlloc.Live.of`. -/
theorem SelectedWith.of_select {k c : Nat} {P : Lin.Prog} {A : Asm.Prog arch}
    (h : select k c P mb pl = .ok A) : SelectedWith k c mb .of P A pl := by
  refine ⟨select_okP h, abiArgs_of_select h, ?_⟩
  unfold select at h; split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · rename_i hc; exact hc
  · cases h

/-- The clobber check of a selection with the live sets `lf`. -/
theorem SelectedWith.clobOk {k c : Nat} {lf : RegAlloc.LiveFn} {P : Lin.Prog} {A : Asm.Prog arch} {pl' : Plat}
    (h : SelectedWith k c mb lf P A pl') : Sel.ClobOk (conv k c mb pl bt lf) P := by
  rcases h.clob with rfl | hc
  · exact Or.inr fun ins y => by
      simp only [conv, RegAlloc.Alloc.Classes.across, cls, Nat.add_zero, Bool.and_eq_false_iff,
        decide_eq_false_iff_not]; omega
  · exact Or.inl hc

theorem binOps_eq (k c : Nat) (op : BinOp) (d n : (selOps k c mb pl).Reg) (o : Operand) :
    (selOps k c mb pl).binOps op d n o = binCodeB k c op d n o := by
  cases o <;> rfl

theorem storeIs_eq (k c : Nat) (w : Flat.Width) (a : Operand) (off : UInt64) (b : Operand) :
    (selOps k c mb pl).storeIs w a off b = storeCode k c w a off b := by
  cases b <;> rfl

theorem memPre_eq (k c : Nat) (a : Operand) (off : UInt64) :
    ((selOps k c mb pl).memPre a off).map SI.op = memAddrR k c a off := by
  simp only [Sel.Ops.memPre, binOps_eq]
  simp [selOps, memAddrR, ops]

theorem ldTo_nil {k c x : Nat} {o : Operand} (hx : x < k + c) (hk : KC k c)
    (h : ldTo k c (loc k x) o = []) : o = .slot x := by
  cases o with
  | imm w => cases h
  | slot y =>
    simp only [ldTo] at h
    split at h
    · split at h
      · rename_i hy he; rw [loc_inj hk hy hx he]
      · cases h
    · cases h

theorem ldTo_ok {k c : Nat} {r : Reg} (o : Operand) :
    ∀ i ∈ ldTo k c r o, i ≠ .syscall ∧ i.branches = false ∧ i.stores = false ∧ i.writes = [r] := by
  cases o with
  | imm w => simp [ldTo]
  | slot y =>
    simp only [ldTo]; split
    · split
      · simp
      · simp only [List.mem_singleton, forall_eq]; exact ⟨nofun, rfl, rfl, rfl⟩
    · simp only [List.mem_singleton, forall_eq]
      exact ⟨ldI_ne_syscall _ _ _, ldI_branches _ _ _, ldI_stores _ _ _, ldI_writes _ _ _⟩

theorem src_ok (k c : Nat) (r : Reg) (o : Operand) :
    ∀ i ∈ (src k c r o).1, i ≠ .syscall ∧ i.branches = false ∧ i.stores = false ∧ i.writes = [r] := by
  cases o with
  | imm w => simp [src]
  | slot y =>
    simp only [src]; split
    · simp
    · simp only [List.mem_singleton, forall_eq]
      exact ⟨ldI_ne_syscall _ _ _, ldI_branches _ _ _, ldI_stores _ _ _, ldI_writes _ _ _⟩

/-- An instruction that does not branch and does not write `rsp` is straight-line. -/
theorem straight_writes {oracle : Oracle} {i : Instr} (hb : i.branches = false)
    (hw : ∀ r ∈ i.writes, r ≠ .rsp) : Sel.Straight (A := arch) linux oracle i :=
  straight_of ⟨hb, by simpa [Instr.keepsSp] using fun h => hw _ h rfl⟩

/-- After the instructions `xs`, `lea r, [rip + disp]` loads a symbol's address into `r` and
keeps every other register. -/
theorem ops_run_sym {oracle : Oracle} {refAddr : Asm.Ref → Option UInt64} {p Dd : UInt64} {ds : String}
    {r : Reg} {xs ys is : List Instr} (hr : r ≠ .rsp) (hD : refAddr (.sym ds) = some Dd)
    (h : Asm.resolveAt arch refAddr p (xs.map SI.op ++ [SI.lea r (.sym ds)] ++ ys.map SI.op) = some is) :
    ∃ pre, is = xs ++ pre ++ ys ∧ pre.length = 1 ∧
      (∀ i ∈ pre, Sel.Straight (A := arch) linux oracle i ∧ i ≠ .syscall ∧ i.branches = false ∧
        i.writes = [r]) ∧
      ∀ (cx : List UInt8) (t : State), Asm.encodeAll isa xs = some cx →
        t.regs.rip = p + UInt64.ofNat cx.length → t.world.halted = false →
        ∃ t', runIs (A := arch) linux oracle pre t = some t' ∧ t'.mem = t.mem ∧ t'.world = t.world ∧
          t'.regs.gpr .rsp = t.regs.gpr .rsp ∧ t'.regs.gpr r = Dd ∧
          ∀ r', r' ≠ r → t'.regs.gpr r' = t.regs.gpr r' := by
  obtain ⟨d, rfl, hd⟩ := resolveAt_lea_sym hD xs ys (by simpa using h)
  refine ⟨[.lea r (.rip d)], by simp, rfl, fun i hi => by
    rw [List.mem_singleton.1 hi]; exact ⟨straight_of (by simp [Ne.symm hr]), nofun, rfl, rfl⟩,
    fun cx t hcx hpc hh => ?_⟩
  rw [encodeAll_eq] at hcx; cases hcx
  have e7 : (encode (Instr.lea r (.rip d))).length = 7 := by simp [encode, encW, encModRM, le32]
  simp only [runIs, ilen_eq, hh, Bool.false_eq_true, ite_false, exec_lea, e7, Option.bind_some]
  exact ⟨_, rfl, by simp, by simp, by simp [Ne.symm hr],
    by simp [Mem.addr, hpc, ← hd, UInt64.add_assoc], fun r' h => by simp [h]⟩

/-- A data load of width `w` from `m` sets `d` to the loaded value. -/
theorem exec_ldWR {trap : State → Option State} {s : State} {w : Flat.Width} {d : Reg} {m : Mem}
    {v : UInt64} (n : Nat) (h : loadW s.mem (m.addr s.regs (s.regs.rip + UInt64.ofNat n)) w = some v) :
    exec trap (ldWR w d m) n s = some (s.upd d v n) := by
  cases w <;> simp only [loadW] at h <;> simp [ldWR, exec, h] <;> rfl

/-- A data store of width `w` of `r` to `m` changes memory and keeps the registers. -/
theorem exec_stWR {trap : State → Option State} {s : State} {w : Flat.Width} {r : Reg} {m : Mem}
    {mem' : Memory} (n : Nat)
    (h : storeW s.mem (m.addr s.regs (s.regs.rip + UInt64.ofNat n)) (s.regs.gpr r) w = some mem') :
    exec trap (stWR w r m) n s =
      some { s with mem := mem', regs := { s.regs with rip := s.regs.rip + UInt64.ofNat n } } := by
  cases w <;> simp only [storeW] at h <;> simp [stWR, exec, h]

/-- The memory operand of a data access is `[rax]` or `[a + off]`, whose effective address is
`ea`. -/
theorem memM_addr (k c : Nat) (o : Operand) (off : UInt64) (r : Regs) (next : UInt64) :
    (memM k c o off).addr r next =
      if disp off then r.gpr (ixR k c o) + off else r.gpr .rax := by
  unfold memM; split
  · rename_i h
    have h2 : off.toNat < 2 ^ 31 := by simpa [disp] using h
    rw [Mem.addr, sext32_ofNat h2]; simp
  · simp [Mem.addr, *]

section Ops
variable {k c : Nat} {oracle : Oracle} {P : Lin.Prog} {AP : Asm.Prog arch} {symTab : String → Option UInt64}
  {lo N : Nat} {s : Lin.State} {m : State} {fn : Lin.Fn} {f : Asm.Fn arch} {a : UInt64} {j : Nat}

/-- A store of `r` into slot `x` at `[rsp + 8x]`, from a state with the related state's `rsp`,
writes the slot's stack word and keeps the registers. -/
theorem run_stSlot (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P AP symTab lo N s m fn f a j) (hsm : fn.frame + fn.dataW < 2 ^ 24) {t : State}
    {x : Nat} {r : Reg} {mem' : Memory} (hkx : k + c ≤ x) (hx : x < fn.frame)
    (hsp : t.regs.gpr .rsp = m.regs.gpr .rsp) (hh : t.world.halted = false)
    (hw : t.mem.writeWord (wa lo (j + x - (k + c))) 8 (t.regs.gpr r) = some mem') :
    ∃ t' : State, runIs (A := arch) linux oracle [.store (slotMem (x - (k + c))) r] t = some t' ∧
      t'.mem = mem' ∧ t'.world = t.world ∧ t'.regs.gpr = t.regs.gpr := by
  have hroom := hM.roomW hx hkx
  obtain ⟨c1, c2⟩ := wa_canon hM.region.top (show j + x - (k + c) < N by omega)
  have he : exec (linux.trap oracle) (.store (slotMem (x - (k + c))) r)
      (encode (.store (slotMem (x - (k + c))) r)).length t =
      some { t with mem := mem', regs := { t.regs with
        rip := t.regs.rip + UInt64.ofNat (encode (.store (slotMem (x - (k + c))) r)).length } } := by
    simp only [exec, Mem.addr, slotMem, hsp.trans hM.sp,
      slot_addr (show 8 * (x - (k + c)) < 2 ^ 31 by omega), show j + (x - (k + c)) = j + x - (k + c) by omega,
      store64, c1, c2, Bool.and_self, ite_true, hw, Option.map_some]
  exact ⟨_, runIs_one hh he, rfl, rfl, rfl⟩

/-- `run_ldTo` in the form of the shared law `Sel.Ops.Laws.run_ld`. -/
theorem ops_run_ldTo (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P AP symTab lo N s m fn f a j) (hok : (selector k c mb lvo pl ms (P := Ps)).fnOk fn = true)
    {t : State} {r : Reg} {o : Operand} (hr : r ≠ .rsp) (ho : Lin.OpsBelow [o] fn.frame)
    (hm : t.mem = m.mem) (hsp : t.regs.gpr .rsp = m.regs.gpr .rsp) (hh : t.world.halted = false)
    (hK : ∀ y, o = .slot y → y < k + c → t.regs.gpr (loc k y) = m.regs.gpr (loc k y)) :
    ∃ t' : State, runIs (A := arch) linux oracle (ldTo k c r o) t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.gpr .rsp = t.regs.gpr .rsp ∧ True ∧
      t'.regs.gpr r = o.eval s.frame ∧ ∀ r', r' ≠ r → t'.regs.gpr r' = t.regs.gpr r' := by
  obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_ldTo (oracle := oracle) hM (fnOk_slots hok)
    ⟨hm ▸ hM.region, fun _ _ _ => by rw [hm], hsp, hh⟩ hr ho hK
  exact ⟨t', h1, h2, h3, h4, trivial, h5, h6⟩

theorem ops_run_src (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P AP symTab lo N s m fn f a j) (hok : (selector k c mb lvo pl ms (P := Ps)).fnOk fn = true)
    {t : State} {r : Reg} {o : Operand} (hr : r ≠ .rsp) (ho : Lin.OpsBelow [o] fn.frame)
    (hm : t.mem = m.mem) (hsp : t.regs.gpr .rsp = m.regs.gpr .rsp) (hh : t.world.halted = false)
    (hK : ∀ y, o = .slot y → y < k + c → t.regs.gpr (loc k y) = m.regs.gpr (loc k y)) :
    ∃ t' : State, runIs (A := arch) linux oracle (src k c r o).1 t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.gpr .rsp = t.regs.gpr .rsp ∧ True ∧
      t'.regs.gpr (src k c r o).2 = o.eval s.frame ∧ ∀ r', r' ≠ r → t'.regs.gpr r' = t.regs.gpr r' := by
  obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_src (oracle := oracle) hM (fnOk_slots hok)
    ⟨hm ▸ hM.region, fun _ _ _ => by rw [hm], hsp, hh⟩ hr ho hK
  exact ⟨t', h1, h2, h3, h4, trivial, h5, h6⟩

end Ops

theorem binImm_okIn {op : BinOp} {d n : Reg} {w : UInt64} {c : List Instr}
    (h : binImm op d n w = some c) : c.all (Instr.okIn d (binKill op)) = true := by
  unfold binImm at h
  by_cases hm : fitsI32 w = true
  · simp only [hm, ite_true] at h
    cases op <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> (try split at h) <;>
      (try cases h) <;> (try subst h) <;> (try simp only [aluI, cmpI, shiftI, shiftR]) <;>
      (repeat' split) <;>
      simp [Instr.okIn, Instr.writes, Instr.branches, Instr.stores, Alu.writes, Reg.scratch, binKill]
  · simp only [hm] at h; cases h

theorem binImm_pos {op : BinOp} {d n : Reg} {w : UInt64} {c : List Instr}
    (h : binImm op d n w = some c) : 0 < c.length := by
  unfold binImm at h
  by_cases hm : fitsI32 w = true
  · simp only [hm, ite_true] at h
    cases op <;> simp only [Option.some.injEq, reduceCtorEq] at h <;> (try split at h) <;>
      (try cases h) <;> (try subst h) <;> (repeat' split) <;> simp [aluI, cmpI, shiftI] <;> omega
  · simp only [hm] at h; cases h

/-- A run of instructions that may appear in a block computing into `d` and destroying `S`
keeps `rsp`, memory, the world and every register but `d`, the scratch registers and `S`. -/
theorem run_okIn {oracle : Oracle} {is : List Instr} {d : Reg} {S : List Reg} (hd : d ≠ .rsp)
    (hS : ∀ r ∈ S, r ≠ .rsp) (hi : is.all (Instr.okIn d S) = true) {t t' : State}
    (h1 : runIs (A := arch) linux oracle is t = some t') :
    t'.mem = t.mem ∧ t'.world = t.world ∧ t'.regs.gpr .rsp = t.regs.gpr .rsp ∧
      ∀ r, r ≠ d → r.scratch = false → r ∉ S → t'.regs.gpr r = t.regs.gpr r := by
  have hi i h := Instr.okIn_spec (List.all_eq_true.1 hi i h)
  obtain ⟨hw, hg, hmem⟩ := runIs_frame (fun i h => (hi i h).1) h1
  refine ⟨hmem fun i h => (hi i h).2.2.1, hw, hg _ fun i h hr => ?_,
    fun r hrd hrs hrk => hg r fun i h hr => ?_⟩
  · rcases (hi i h).2.2.2 _ hr with e | e | e
    · exact hd e.symm
    · revert e; decide
    · exact hS _ e rfl
  · rcases (hi i h).2.2.2 _ hr with e | e | e
    · exact hrd e
    · rw [hrs] at e; cases e
    · exact hrk e

/-- `binR` in the form of the shared law `Sel.Ops.Laws.run_bin`. It leaves the result in
`binRes op d` and keeps `rsp`, memory, the world and every register but `d`, the scratch
registers and `binKill op`. -/
theorem ops_run_bin {oracle : Oracle} (op : BinOp) {d n m : Reg} {t : State} (hd : d ≠ .rsp)
    (hn : n ≠ .r10) (hm : m ≠ .rax) (hh : t.world.halted = false) :
    ∃ t' : State, runIs (A := arch) linux oracle (binR d n m op) t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.gpr .rsp = t.regs.gpr .rsp ∧
      t'.regs.gpr (binRes op d) = op.eval (t.regs.gpr n) (t.regs.gpr m) ∧
      ∀ r, r ≠ d → r.scratch = false → r ∉ binKill op → t'.regs.gpr r = t.regs.gpr r := by
  obtain ⟨t', h1, h2⟩ := binR_correct (oracle := oracle) op hn hm hh
  obtain ⟨a, b, c, e⟩ := run_okIn hd (fun _ h => binKill_ne_rsp h) (binR_okIn op d n m) h1
  exact ⟨t', h1, a, b, c, h2, e⟩

/-- `binImm` in the form of the shared law `Sel.Ops.Laws.run_binI`. -/
theorem ops_run_binI {oracle : Oracle} {op : BinOp} {d n : Reg} {w : UInt64}
    {c : List Instr} (hc : binImm op d n w = some c) {t : State} (hd : d ≠ .rsp)
    (hh : t.world.halted = false) :
    ∃ t' : State, runIs (A := arch) linux oracle c t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.gpr .rsp = t.regs.gpr .rsp ∧
      t'.regs.gpr (binRes op d) = op.eval (t.regs.gpr n) w ∧
      ∀ r, r ≠ d → r.scratch = false → r ∉ binKill op → t'.regs.gpr r = t.regs.gpr r := by
  obtain ⟨t', h1, h2⟩ := binImm_correct (oracle := oracle) hc hh
  obtain ⟨a, b, c, e⟩ := run_okIn hd (fun _ h => binKill_ne_rsp h) (binImm_okIn hc) h1
  exact ⟨t', h1, a, b, c, h2, e⟩

/-! ### The selector's blocks as the shared operations -/

theorem sel_mov (k c : Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) (x : Nat) (o : Operand) :
    (selector k c mb lvo pl ms (P := Ps)).instr P i pc fn (.mov x o) =
      .ok (((selOps k c mb pl).movIs (k + c) x o).map (selOps k c mb pl).op, []) := by
  show selInstr k c mb lvo P i pc fn (.mov x o) = _
  by_cases hx : x < k + c <;> by_cases ho : o = .slot x <;> simp [selInstr, Sel.Ops.movIs, selOps, hx, ho, stTo, ops]

theorem sel_bin (k c : Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) (op : BinOp) (x : Nat)
    (a b : Operand) : (selector k c mb lvo pl ms (P := Ps)).instr P i pc fn (.bin op x a b) =
      .ok (((selOps k c mb pl).binIs (k + c) op x a b).map (selOps k c mb pl).op, []) := by
  show selInstr k c mb lvo P i pc fn (.bin op x a b) = _
  simp only [Sel.Ops.binIs, binOps_eq]
  by_cases hx : x < k + c <;>
    simp [selInstr, Sel.Ops.dst, Sel.Ops.fin, selOps, hx, stTo, ops, dreg, fin]

theorem sel_load (k c : Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) (w : Flat.Width) (x : Nat)
    (a : Operand) (off : UInt64) : (selector k c mb lvo pl ms (P := Ps)).instr P i pc fn (.load w x a off) =
      .ok ((selOps k c mb pl).memX a off ++ ((selOps k c mb pl).loadIs (k + c) w x a off).map (selOps k c mb pl).op, []) := by
  show selInstr k c mb lvo P i pc fn (.load w x a off) = _
  by_cases hx : x < k + c <;>
    simp [selInstr, Sel.Ops.loadIs, Sel.Ops.dst, Sel.Ops.fin, selOps, hx, stTo, ops, dreg, fin]

theorem sel_store (k c : Nat) (P : Lin.Prog) (i pc : Nat) (fn : Lin.Fn) (w : Flat.Width)
    (a : Operand) (off : UInt64) (b : Operand) : (selector k c mb lvo pl ms (P := Ps)).instr P i pc fn (.store w a off b) =
      .ok ((selOps k c mb pl).memX a off ++ ((selOps k c mb pl).storeIs w a off b).map (selOps k c mb pl).op, []) := by
  show selInstr k c mb lvo P i pc fn (.store w a off b) = _
  rw [storeIs_eq]; simp [selInstr, ops, selOps]

theorem memPre_length (k c : Nat) (a : Operand) (off : UInt64) :
    (memAddrR k c a off).length = ((selOps k c mb pl).memPre a off).length := by
  rw [← memPre_eq (mb := mb), List.length_map]

theorem cnt_mov (k c : Nat) (P : Lin.Prog) (fn : Lin.Fn) (x : Nat) (o : Operand) :
    instrs k c mb lvo P 0 0 fn (.mov x o) pl = ((selOps k c mb pl).movIs (k + c) x o).length := by
  have := sel_mov (lvo := none) (mb := mb) (Ps := P) (pl := pl) (ms := "") k c P 0 0 fn x o
  simp only [selector] at this
  simp [instrs, this]

theorem cnt_bin (k c : Nat) (P : Lin.Prog) (fn : Lin.Fn) (op : BinOp) (x : Nat) (a b : Operand) :
    instrs k c mb lvo P 0 0 fn (.bin op x a b) pl = ((selOps k c mb pl).binIs (k + c) op x a b).length := by
  have := sel_bin (lvo := none) (mb := mb) (Ps := P) (pl := pl) (ms := "") k c P 0 0 fn op x a b
  simp only [selector] at this
  simp [instrs, this]

theorem cnt_load (k c : Nat) (P : Lin.Prog) (fn : Lin.Fn) (w : Flat.Width) (x : Nat) (a : Operand)
    (off : UInt64) : instrs k c mb lvo P 0 0 fn (.load w x a off) pl =
      (selOps k c mb pl).memXLen a off + ((selOps k c mb pl).loadIs (k + c) w x a off).length := by
  have := sel_load (lvo := none) (mb := mb) (Ps := P) (pl := pl) (ms := "") k c P 0 0 fn w x a off
  simp only [selector] at this
  simp [instrs, this, selOps]

theorem cnt_store (k c : Nat) (P : Lin.Prog) (fn : Lin.Fn) (w : Flat.Width) (a : Operand)
    (off : UInt64) (b : Operand) : instrs k c mb lvo P 0 0 fn (.store w a off b) pl =
      (selOps k c mb pl).memXLen a off + ((selOps k c mb pl).storeIs w a off b).length := by
  have := sel_store (lvo := none) (mb := mb) (Ps := P) (pl := pl) (ms := "") k c P 0 0 fn w a off b
  simp only [selector] at this
  simp [instrs, this, selOps]

theorem bin_pos (op : BinOp) (d n m : Reg) : 0 < (binR d n m op).length := by
  cases op <;> simp only [binR, alu2, shiftR, cmpR, divR, binCode] <;> (repeat' split) <;> simp

theorem stTo_ok {k c x : Nat} {r : Reg} : ∀ i ∈ stTo k c x r, i ≠ .syscall ∧ i.branches = false ∧
    i.writes ⊆ [loc k x] := by
  unfold stTo; split
  · split
    · simp
    · simp only [List.mem_singleton, forall_eq]; exact ⟨nofun, rfl, by simp [Instr.writes]⟩
  · simp only [List.mem_singleton, forall_eq]; exact ⟨nofun, rfl, by simp [Instr.writes]⟩

theorem straight_src {oracle : Oracle} {k c : Nat} {r : Reg} (hr : r ≠ .rsp) (o : Operand) :
    ∀ i ∈ (src k c r o).1, Sel.Straight (A := arch) linux oracle i := fun i hi =>
  straight_writes (src_ok k c r o i hi).2.1 (by rw [(src_ok k c r o i hi).2.2.2]; simpa using hr)

/-- Instructions that are not `syscall`, do not branch, and write only free registers keep the
convention. -/
theorem scw {k c : Nat} {mb : Sel.Flags} {oracle : Oracle} {is : List Instr}
    (h : ∀ i ∈ is, i ≠ .syscall ∧ i.branches = false ∧
      ∀ r ∈ i.writes, Free k r) :
    ∀ i ∈ is, Sel.StraightC (conv k c mb pl bt lf) linux oracle i := fun i hi =>
  sc (straight_writes (h i hi).2.1 fun r hr => ((h i hi).2.2 r hr).1) (h i hi).1 (h i hi).2.2

theorem wr1 {k : Nat} {r : Reg} (hr : Free k r) : ∀ r' ∈ [r], Free k r' := by
  intro r' h; rw [List.mem_singleton.1 h]; exact hr

theorem run_stReg {oracle : Oracle} {k c : Nat} {t : State} {x : Nat} {r : Reg} (hx : x < k + c)
    (hh : t.world.halted = false) :
    ∃ t' : State, runIs (A := arch) linux oracle (stTo k c x r) t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.gpr .rsp = t.regs.gpr .rsp ∧
      t'.regs.gpr (loc k x) = t.regs.gpr r ∧ ∀ r', r' ≠ loc k x → t'.regs.gpr r' = t.regs.gpr r' := by
  by_cases he : loc k x = r
  · exact ⟨t, by rw [show stTo k c x r = [] by simp [stTo, hx, he]]; rfl, rfl, rfl, rfl,
      by rw [he], fun _ _ => rfl⟩
  · refine ⟨t.upd (loc k x) (t.regs.gpr r) (encode (.movRR (loc k x) r)).length,
      by rw [show stTo k c x r = [.movRR (loc k x) r] by simp [stTo, hx, he]]; exact runIs_one hh exec_mv,
      rfl, rfl, by simp [Ne.symm (loc_ne_rsp k x)], by simp, fun r' h => by simp [h]⟩

theorem run_stTo_slot {oracle : Oracle} {k c : Nat} {P : Lin.Prog} {AP : Asm.Prog arch}
    {symTab : String → Option UInt64} {lo N : Nat} {s : Lin.State} {m : State} {fn : Lin.Fn}
    {f : Asm.Fn arch} {a : UInt64} {j : Nat} (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P AP symTab lo N s m fn f a j)
    (hsm : fn.frame + fn.dataW < 2 ^ 24) {t : State} {x : Nat} {r : Reg} {mem' : Memory} (hkx : k + c ≤ x)
    (hx : x < fn.frame) (hsp : t.regs.gpr .rsp = m.regs.gpr .rsp) (hh : t.world.halted = false)
    (hw : t.mem.writeWord (wa lo (j + x - (k + c))) 8 (t.regs.gpr r) = some mem') :
    ∃ t' : State, runIs (A := arch) linux oracle (stTo k c x r) t = some t' ∧ t'.mem = mem' ∧
      t'.world = t.world ∧ t'.regs.gpr .rsp = t.regs.gpr .rsp ∧
      ∀ z, z < k + c → t'.regs.gpr (loc k z) = t.regs.gpr (loc k z) := by
  obtain ⟨t', h1, h2, h3, h4⟩ := run_stSlot (oracle := oracle) hM hsm hkx hx hsp hh hw
  exact ⟨t', by rw [show stTo k c x r = [.store (slotMem (x - (k + c))) r] by
    simp [stTo, Nat.not_lt.2 hkx]]; exact h1,
    h2, h3, by rw [h4], fun _ _ => by rw [h4]⟩

theorem run_stWR {oracle : Oracle} (w : Flat.Width) {r : Reg} (o : Operand) (off : UInt64)
    {t : State} {Dm : UInt64} {M : Nat} {h : Flat.Heap} {ad v : UInt64} (hR : BlockOk t.mem h Dm M)
    (hDM : Dm.toNat + M ≤ 2 ^ 47) (hb : ad.toNat + w.bytes ≤ M)
    (hv : (if disp off then t.regs.gpr (ixR k c o) + off else t.regs.gpr .rax) =
      Dm + ad)
    (hv' : t.regs.gpr r = v) (hh : t.world.halted = false) :
    ∃ t' : State, runIs (A := arch) linux oracle [stWR w r (memM k c o off)] t = some t' ∧
      BlockOk t'.mem (h.store w (Dm + ad) v) Dm M ∧ Memory.Frame t.mem t'.mem ∧
      (∀ y, ¬ Memory.InRange (Dm + ad) w.bytes y → t'.mem.bytes y = t.mem.bytes y) ∧
      t'.world = t.world ∧ t'.regs.gpr .rsp = t.regs.gpr .rsp ∧ t'.regs.gpr = t.regs.gpr := by
  obtain ⟨mem', hst, hR', hF, hout⟩ := store_data hR hDM w ad v hb
  exact ⟨_, runIs_one hh (exec_stWR _ (by rw [memM_addr, hv, hv']; exact hst)), hR', hF, hout, rfl,
    rfl, rfl⟩

theorem run_ldWR {oracle : Oracle} (w : Flat.Width) {d : Reg} (hd : d ≠ .rsp) (o : Operand)
    (off : UInt64) {t : State} {Dm : UInt64} {M : Nat} {h : Flat.Heap} {ad : UInt64}
    (hR : BlockOk t.mem h Dm M) (hDM : Dm.toNat + M ≤ 2 ^ 47) (hb : ad.toNat + w.bytes ≤ M)
    (hv : (if disp off then t.regs.gpr (ixR k c o) + off else t.regs.gpr .rax) =
      Dm + ad)
    (hh : t.world.halted = false) :
    ∃ t' : State, runIs (A := arch) linux oracle [ldWR w d (memM k c o off)] t = some t' ∧
      t'.mem = t.mem ∧ t'.world = t.world ∧ t'.regs.gpr .rsp = t.regs.gpr .rsp ∧
      t'.regs.gpr d = h.load w (Dm + ad) ∧ ∀ r, r ≠ d → t'.regs.gpr r = t.regs.gpr r :=
  ⟨_, runIs_one hh (exec_ldWR _ (by rw [memM_addr, hv]; exact load_data hR hDM w ad hb)),
    upd_facts hd _ _⟩

theorem stImm_spec {k c : Nat} {w : Flat.Width} {v : UInt64} {o : Operand}
    {off : UInt64} {is : List Instr} (h : stImm k c w v o off = some is) :
    disp off = true ∧ ((w = .w8 ∧ is = [.store8I (memM k c o off) v.toUInt8]) ∨
      (w = .w64 ∧ sext32 v.toUInt32 = v ∧ is = [.storeI (memM k c o off) v.toUInt32])) := by
  unfold stImm at h
  by_cases hd : disp off = true
  · simp only [hd, ite_true] at h
    refine ⟨hd, ?_⟩
    cases w
    · cases h; exact Or.inl ⟨rfl, rfl⟩
    · by_cases hf : fitsI32 v = true
      · simp only [hf, ite_true, Option.some.injEq] at h
        exact Or.inr ⟨rfl, by simpa [fitsI32] using hf, h.symm⟩
      · simp [hf] at h
  · simp [hd] at h

/-- A byte store writes the low byte only. -/
theorem store8_low (m : Memory) (a v : UInt64) : store8 m a v.toUInt8.toUInt64 = store8 m a v := by
  simp only [store8, Memory.writeWord, natBytes, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
  rw [show (2 : Nat) ^ 8 = 256 from rfl, Nat.mod_mod]

/-- An immediate store of `v` to `[a + off]` stores `v` as `stW` would. -/
theorem run_stImm {oracle : Oracle} {k c : Nat} {w : Flat.Width} {v : UInt64}
    {o : Operand} {off : UInt64} {is : List Instr} (h : stImm k c w v o off = some is)
    {t : State} {Dm : UInt64} {M : Nat} {hp : Flat.Heap} {ad : UInt64}
    (hR : BlockOk t.mem hp Dm M) (hDM : Dm.toNat + M ≤ 2 ^ 47) (hb : ad.toNat + w.bytes ≤ M)
    (hv : (if disp off then t.regs.gpr (ixR k c o) + off else t.regs.gpr .rax) =
      Dm + ad) (hh : t.world.halted = false) :
    ∃ t' : State, runIs (A := arch) linux oracle is t = some t' ∧
      BlockOk t'.mem (hp.store w (Dm + ad) v) Dm M ∧ Memory.Frame t.mem t'.mem ∧
      (∀ y, ¬ Memory.InRange (Dm + ad) w.bytes y → t'.mem.bytes y = t.mem.bytes y) ∧
      t'.world = t.world ∧ t'.regs.gpr .rsp = t.regs.gpr .rsp ∧ t'.regs.gpr = t.regs.gpr := by
  obtain ⟨mem', hst, hR', hF, hout⟩ := store_data hR hDM w ad v hb
  have ha : ∀ n, (memM k c o off).addr t.regs (t.regs.rip + UInt64.ofNat n) = Dm + ad :=
    fun n => by rw [memM_addr, hv]
  obtain ⟨-, h⟩ := stImm_spec h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, hs, rfl⟩
  all_goals simp only [storeW] at hst
  · exact ⟨{ t with mem := mem', regs := { t.regs with
        rip := t.regs.rip + UInt64.ofNat (encode (.store8I (memM k c o off) v.toUInt8)).length } },
      runIs_one hh (by simp only [exec, ha, store8_low, hst]; rfl), hR', hF, hout, rfl, rfl, rfl⟩
  · exact ⟨{ t with mem := mem', regs := { t.regs with
        rip := t.regs.rip + UInt64.ofNat (encode (.storeI (memM k c o off) v.toUInt32)).length } },
      runIs_one hh (by simp only [exec, ha, hs, hst]; rfl), hR', hF, hout, rfl, rfl, rfl⟩

theorem bin_add' : binRes .add .rax = .rax := by simp [binRes, binCode]

/-- x64's operations satisfy the shared laws for any `k ≤ 5` preserved and `c ≤ 3` caller-saved
register locations. -/
theorem selOps_laws {k c : Nat} (hk : KC k c) :
    (selOps k c mb pl).Laws linux (conv k c mb pl bt lf) (selector k c mb lvo pl ms (P := Ps)) (fun P fn ins => instrs k c mb lvo P 0 0 fn ins pl) where
  resolve_op _ _ _ := rfl
  defs_saves {P g x fn ins} hg hi hd hx hxF hne := by
    exact Sel.abiSaves_defs hg hi hd hx hxF hne
  sel_mov := sel_mov k c
  sel_bin := sel_bin k c
  cnt_mov := cnt_mov k c
  cnt_bin := cnt_bin k c
  reg_get _ _ _ := rfl
  preg_inj x y hx hy h := loc_inj hk hx hy h
  preg_ne x _ := ⟨loc_ne_rax k x, loc_ne_r10 k x⟩
  ld_preg x _ := free_loc k x
  ld_nil x o hx h := ldTo_nil hx hk h
  src_reg r o := src_reg k c r o
  ld0 := (free_of : Free k Reg.rax)
  ld1 := (free_of : Free k Reg.r10)
  r01 := show Reg.r10 ≠ .rax by decide
  st_pos x r hx := by simp only [conv_k, conv_c] at hx; simp [selOps, stTo, Nat.not_lt.2 hx]
  st0 := trivial
  st_src _ := trivial
  stBin _ := trivial
  bin_pos op d n m := bin_pos op d n m
  binOk_src a b := by
    constructor
    · rcases src_reg k c .rax a with h | ⟨y, -, h⟩ <;> simp [selOps, h]
    · rcases src_reg k c .r10 b with h | ⟨y, -, h⟩ <;> simp [selOps, h]
  binOk01 := ⟨show Reg.rax ≠ .r10 by decide, show Reg.r10 ≠ .rax by decide⟩
  binRes_preg _ x _ := by simp [selOps, binRes]
  straight_ld _ r o hr := scw fun i hi => ⟨(ldTo_ok o i hi).1, (ldTo_ok o i hi).2.1, by
    rw [(ldTo_ok o i hi).2.2.2]; exact wr1 hr⟩
  straight_src _ r o hr := scw fun i hi => ⟨(src_ok k c r o i hi).1, (src_ok k c r o i hi).2.1, by
    rw [(src_ok k c r o i hi).2.2.2]; exact wr1 hr⟩
  straight_st _ x r _ := scw fun i hi => ⟨(stTo_ok i hi).1, (stTo_ok i hi).2.1, fun r' h => by
    have := (stTo_ok i hi).2.2 h; simp at this; rw [this]
    exact free_loc k x⟩
  straight_bin _ op d n m hd i hi := scw (fun i hi => ⟨(binR_instrs op d n m i hi).1,
    (binR_instrs op d n m i hi).2.1, fun r h => binW_ok hd ((binR_instrs op d n m i hi).2.2.2 r h)⟩) i hi
  straight_binI _ op d n w c h hd i hi := by
    have hs := fun i hi => Instr.okIn_spec (List.all_eq_true.1 (binImm_okIn h) i hi)
    exact scw (fun i hi => ⟨(hs i hi).1, (hs i hi).2.1,
      fun r h => binW_ok hd ((hs i hi).2.2.2 r h)⟩) i hi
  binI_pos _ _ _ _ _ h := binImm_pos h
  run_binI {oracle} op d n w c t x h hd _ hx hh _ := by
    obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := ops_run_binI (oracle := oracle) h hd.1 hh
    refine ⟨t', h1, h2, h3, h4, trivial, ?_, fun z _ hz hzk => h6 _ hz ?_ hzk⟩
    · show t'.regs.gpr (binRes op d) = _; rw [h5, ← hx]; rfl
    · show (loc k z).scratch = false
      unfold loc preg creg; split <;> split <;> decide
  ok_match _ := trivial
  run_ld hM hok hr ho hm hsp hh _ hK := ops_run_ldTo hM hok hr.1 ho hm hsp hh hK
  run_src hM hok hr ho hm hsp hh _ hK := ops_run_src hM hok hr.1 ho hm hsp hh hK
  run_bin {oracle} op d n m t x y hd hnm hx hy hh _ := by
    obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := ops_run_bin (oracle := oracle) op hd.1 hnm.1 hnm.2 hh
    refine ⟨t', h1, h2, h3, h4, trivial, ?_, fun z _ hz hzk => h6 _ hz ?_ hzk⟩
    · show t'.regs.gpr (binRes op d) = _; rw [h5, ← hx, ← hy]; rfl
    · show (loc k z).scratch = false
      unfold loc preg creg; split <;> split <;> decide
  binKill_add := rfl
  kill_bin op x hx h := kill_bin hk hx h
  run_st {oracle} _ _ _ _ _ _ _ _ _ _ _ t x r _ hM hok _ hkx hx hsp hh _ hw :=
    run_stTo_slot (oracle := oracle) (r := r) hM (fnOk_slots hok) hkx hx hsp hh hw
  run_stReg {oracle} t x r hx _ hh _ := run_stReg (oracle := oracle) (k := k) (c := c) (r := r) hx hh
  bin_add := bin_add'
  run_sym hr hD h := by
    obtain ⟨pre, h1, h2, h3, h4⟩ := ops_run_sym hr.1 hD h
    exact ⟨pre, h1, h2, scw fun i hi => ⟨(h3 i hi).2.1, (h3 i hi).2.2.1, by
      rw [(h3 i hi).2.2.2]; exact wr1 hr⟩,
      fun cx t hcx hpc hh _ => by
      obtain ⟨t', e1, e2, e3, e4, e5, e6⟩ := h4 cx t hcx hpc hh
      exact ⟨t', e1, e2, e3, e4, trivial, e5, e6⟩⟩

/-- The displacement form of `memX`: `rax := o`, nothing for a register location, which leaves
`o` in `ixR k c o`. -/
theorem run_memX_disp (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P AP symTab lo N s m fn f a j)
    (hok : (selector k c mb lvo pl ms (P := Ps)).fnOk fn = true) {o : Operand}
    {L is : List Instr} (ho : Lin.OpsBelow [o] fn.frame)
    (hr : Asm.resolveAt arch (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc))
      (ops (src k c .rax o).1 ++ L.map SI.op) = some is) :
    ∃ pre t, is = pre ++ L ∧ pre.length = (src k c .rax o).1.length ∧
      (∀ i ∈ pre, i ≠ .syscall ∧ i.branches = false ∧
        ∀ r ∈ i.writes, Free k r) ∧
      runIs (A := arch) linux oracle pre m = some t ∧
      t.mem = m.mem ∧ t.world = m.world ∧ t.regs.gpr .rsp = m.regs.gpr .rsp ∧
      t.regs.gpr (ixR k c o) = o.eval s.frame ∧
      ∀ z, z < k + c → t.regs.gpr (loc k z) = m.regs.gpr (loc k z) := by
  obtain ⟨ins', rfl, hr'⟩ := resolveAt_ops_append _ _ _ _ (by simpa [ops] using hr)
  obtain ⟨L', rfl, hr''⟩ := resolveAt_ops_append L [] _ _ (by simpa using hr')
  simp only [Asm.resolveAt, Option.some.injEq] at hr''
  subst hr''
  obtain ⟨t, h1, hm1, hw1, hsp1, -, hv1, hk1⟩ := ops_run_src (oracle := oracle) hM hok
    (show Reg.rax ≠ .rsp by decide) ho rfl rfl hM.halted (fun _ _ _ => rfl)
  refine ⟨(src k c .rax o).1, t, by simp, rfl, fun i hi => ⟨(src_ok k c .rax o i hi).1,
    (src_ok k c .rax o i hi).2.1, by rw [(src_ok k c .rax o i hi).2.2.2]; exact wr1 free_of⟩, h1, hm1, hw1,
    hsp1, ?_, fun z _ => hk1 _ (loc_ne_rax k z)⟩
  rw [ixR, hv1]

/-- x64's `load` and `store` blocks satisfy the shared laws. -/
theorem selOps_memLaws {k c : Nat} (hk : KC k c) :
    (selOps k c mb pl).MemLaws linux (conv k c mb pl bt lf) (selector k c mb lvo pl ms (P := Ps)) (fun P fn ins => instrs k c mb lvo P 0 0 fn ins pl) where
  sel_load := sel_load k c
  sel_store := sel_store k c
  cnt_load := cnt_load k c
  cnt_store := cnt_store k c
  run_memX {oracle P AP symTab lo N s m fn f a j o off L is code} hM hok ho hr hen := by
    change Asm.resolveAt arch _ _ (memX k c o off ++ L.map SI.op) = some is at hr
    by_cases hd : disp off = true
    · rw [memX, ite_eq_left hd] at hr
      obtain ⟨pre, t, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := run_memX_disp hM hok ho hr
      refine ⟨pre, t, h1, by simp [h2, selOps, memX, hd, ops], scw h3, h4, h5, h6, h7, trivial, ?_,
        fun z hz => h9 z hz⟩
      show (if disp off then t.regs.gpr (ixR k c o) + off else t.regs.gpr .rax) = _
      rw [ite_eq_left hd, h8]
    · rw [memX, ite_eq_right hd, ← memPre_eq (mb := mb)] at hr
      obtain ⟨pre, t, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
        (selOps_laws (lvo := lvo) (mb := mb) hk).run_memAt (oracle := oracle) hM hok ho hr hen
      refine ⟨pre, t, h1, ?_, h3, h4, h5, h6, h7, h8, ?_, h10⟩
      · rw [h2]; simp only [Sel.Ops.memLenAt]; rw [← memPre_length]; simp [selOps, memX, hd]
      · show (if disp off then t.regs.gpr (ixR k c o) + off else t.regs.gpr .rax) = _
        rw [ite_eq_right hd]; exact h9
  ea_r1 t t' o off h := by
    show (if disp off then t'.gpr (ixR k c o) + off else t'.gpr .rax) =
      (if disp off then t.gpr (ixR k c o) + off else t.gpr .rax)
    have hi : ixR k c o ≠ .r10 := by
      rcases src_reg k c .rax o with e | ⟨y, -, e⟩ <;> rw [ixR, e]
      · decide
      · exact loc_ne_r10 k y
    rw [show t'.gpr .rax = t.gpr .rax from h .rax (show Reg.rax ≠ .r10 by decide),
      show t'.gpr (ixR k c o) = t.gpr (ixR k c o) from h _ hi]
  straight_ldW _ w d _ off hd := scw fun i hi => by
    rw [show i = _ from List.mem_singleton.1 hi]
    exact ⟨by cases w <;> nofun, ldWR_branches _ _ _, fun r' h => by
      cases w <;> simp only [ldWR, Instr.writes] at h <;> exact wr1 hd r' h⟩
  ldW_pos _ _ _ _ := Nat.one_pos
  straight_stW _ w r _ _ := scw fun i hi => by
    rw [show i = _ from List.mem_singleton.1 hi]
    exact ⟨by cases w <;> nofun, stWR_branches _ _ _, fun r' h => by cases w <;> simp [stWR, Instr.writes] at h⟩
  stW_pos _ _ _ _ := Nat.one_pos
  straight_stI _ w v o off c h := by
    obtain ⟨-, h⟩ := stImm_spec h
    rcases h with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ <;> exact scw fun i hi => by
      rw [List.mem_singleton.1 hi]; exact ⟨nofun, rfl, by simp [Instr.writes]⟩
  stI_pos _ _ _ _ _ h := by
    obtain ⟨-, h⟩ := stImm_spec h
    rcases h with ⟨-, rfl⟩ | ⟨-, -, rfl⟩ <;> simp
  run_ldW {oracle} w x o off t _ _ _ ad hR hDM hb hv hh _ := by
    have hd : dreg k c x ≠ .rsp := by unfold dreg; split <;> simp
    obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := run_ldWR (oracle := oracle) w hd o off hR hDM hb hv hh
    exact ⟨t', h1, h2, h3, h4, trivial, h5, fun z _ hz => h6 _ hz⟩
  run_stW {oracle} w o off b t _ _ _ ad v hR hDM hb hv hv' hh _ := by
    obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := run_stWR (oracle := oracle) w o off hR hDM hb hv hv' hh
    exact ⟨t', h1, h2, h3, h4, h5, h6, fun z _ => congrFun h7 (loc k z)⟩
  run_stI {oracle} w v o off c t _ _ _ ad h hR hDM hb hv hh _ := by
    obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := run_stImm (oracle := oracle) h hR hDM hb hv hh
    exact ⟨t', h1, h2, h3, h4, h5, h6, fun z _ => congrFun h7 (loc k z)⟩

/-! ### System calls -/

/-- The Linux system-call handler writes only `rax`. -/
theorem trap_regs {oracle : Oracle} {t t' : State} (h : linux.trap oracle t = some t') :
    ∃ v, t'.regs = t.regs.set .rax v := by
  unfold Abi.trap at h
  split at h
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, rfl⟩
  · cases h

/-- `syscall` runs the handler and then overwrites `rcx` and `r11`, so it keeps the handler's
`rax` and the register of every location but `rcx`. -/
theorem ops_run_trap (oracle : Oracle) (t t' : State) (h : linux.trap oracle t = some t') :
    ∃ t'', exec (linux.trap oracle) .syscall (Sel.ilen (A := arch) .syscall) t = some t'' ∧
      t''.mem = t'.mem ∧ t''.world = t'.world ∧ t''.regs.gpr .rax = t'.regs.gpr .rax ∧
      ∀ k x, loc k x ≠ .rcx → t''.regs.gpr (loc k x) = t.regs.gpr (loc k x) := by
  obtain ⟨v, hv⟩ := trap_regs h
  refine ⟨_, by simp only [exec, h, Option.map_some]; exact rfl, by simp, by simp, by simp [Regs.set],
    fun k x hx => ?_⟩
  simp [Regs.set, hv, hx, loc_ne (k := k) (x := x) (r := .r11) rfl,
    loc_ne (k := k) (x := x) (r := .rax) rfl]

/-- The code before the trap of `read(fd, slot x, 1)` sets `rax` to 0, the number of `read`,
clears the slot with it, and sets `rsi` to the slot's address and `rdx` to 1. -/
theorem ops_run_rdPre {oracle : Oracle} {P : Lin.Prog} {AP : Asm.Prog arch}
    {symTab : String → Option UInt64} {lo N : Nat} {s : Lin.State} {m : State} {fn : Lin.Fn}
    {f : Asm.Fn arch} {a : UInt64} {j : Nat} {t : State} {x : Nat} {mz : Memory} {k c : Nat}
    (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P AP symTab lo N s m fn f a j) (hok : (selector k c mb lvo pl ms (P := Ps)).fnOk fn = true)
    (hkx : k + c ≤ x) (hx : x < fn.frame) (hm : t.mem = m.mem)
    (hsp : t.regs.gpr .rsp = m.regs.gpr .rsp)
    (hh : t.world.halted = false) (hwz : m.mem.writeWord (wa lo (j + x - (k + c))) 8 0 = some mz) :
    ∃ t', runIs (A := arch) linux oracle (rdPre (x - (k + c))) t = some t' ∧ t'.mem = mz ∧ t'.world = t.world ∧
      t'.regs.gpr .rsp = t.regs.gpr .rsp ∧ t'.regs.gpr .rax = 0 ∧
      t'.regs.gpr .rsi = wa lo (j + x - (k + c)) ∧ t'.regs.gpr .rdx = 1 ∧
      t'.regs.gpr .rdi = t.regs.gpr .rdi ∧
      ∀ z, loc k z ≠ .rsi → loc k z ≠ .rdx → t'.regs.gpr (loc k z) = t.regs.gpr (loc k z) := by
  have hsm := (fnOk_slots hok)
  have hroom := hM.roomW hx hkx
  have hx31 : 8 * (x - (k + c)) < 2 ^ 31 := by omega
  have hst : store64 t.mem (wa lo (j + (x - (k + c)))) 0 = some mz := by
    rw [hm, store64_wa hM.region (by omega), show j + (x - (k + c)) = j + x - (k + c) by omega]; exact hwz
  rw [show j + x - (k + c) = j + (x - (k + c)) by omega]
  simp (config := { contextual := true }) [rdPre, runIs, hh, exec, Mem.addr, slotMem,
    hsp.trans hM.sp, slot_addr hx31, hst, Regs.set, -UInt32.ofNat_mul,
    loc_ne (k := k) (x := _) (r := .rax) rfl]

/-- The value the code after a one-byte `read` computes is the byte read when `read` returned 1,
and all ones otherwise. -/
theorem read_value (res v w : UInt64) :
    v ||| (0 - ((w &&& ~~~255 ||| if Cond.eval (Alu.eval .cmp res 1).2 .ne then 1 else 0) &&& 255)) =
    (if res = 1 then v else UInt64.ofNat (2 ^ 64 - 1)) := by
  have hc := (cond_cmp res 1).2.1
  by_cases h : res = 1
  · subst h; simp at hc; simp [hc]
  · simp [h] at hc
    simp only [hc, ite_true, low_byte_one, h, ite_false]
    apply UInt64.toBitVec_inj.mp; simp

/-- The code after the trap of `read(fd, slot x, 1)` loads the slot into `r10` and then ORs in
`0 - (rax ≠ 1)`, so `r10` holds the byte read or all ones. -/
theorem ops_run_rdFix {oracle : Oracle} {P : Lin.Prog} {AP : Asm.Prog arch}
    {symTab : String → Option UInt64} {lo N : Nat} {s : Lin.State} {m : State} {fn : Lin.Fn}
    {f : Asm.Fn arch} {a : UInt64} {j : Nat} {t : State} {x : Nat} {k c : Nat}
    (hM : MatchAt (bt := bt) (lf := lf) k c mb pl P AP symTab lo N s m fn f a j) (hok : (selector k c mb lvo pl ms (P := Ps)).fnOk fn = true)
    (hkx : k + c ≤ x) (hx : x < fn.frame) (hR : Region t.mem lo N)
    (hsp : t.regs.gpr .rsp = m.regs.gpr .rsp) (hh : t.world.halted = false) :
    ∃ t', runIs (A := arch) linux oracle (rdFix (x - (k + c))) t = some t' ∧
      t'.mem = t.mem ∧ t'.world = t.world ∧ t'.regs.gpr .rsp = t.regs.gpr .rsp ∧
      t'.regs.gpr .r10 = (if t.regs.gpr .rax = 1 then word t.mem lo (j + x - (k + c))
        else UInt64.ofNat (2 ^ 64 - 1)) ∧
      ∀ z, loc k z ≠ .rdx → t'.regs.gpr (loc k z) = t.regs.gpr (loc k z) := by
  have hsm := (fnOk_slots hok)
  have hroom := hM.roomW hx hkx
  have hx31 : 8 * (x - (k + c)) < 2 ^ 31 := by omega
  rw [show j + x - (k + c) = j + (x - (k + c)) by omega]
  simp (config := { contextual := true }) [rdFix, runIs, hh, Mem.addr, slotMem, hsp.trans hM.sp, slot_addr hx31,
    load_wa hR (show j + (x - (k + c)) < N by omega), -UInt32.ofNat_mul, loc_ne (k := k) (x := _) (r := .rax) rfl,
    loc_ne (k := k) (x := _) (r := .r10) rfl]
  simpa [Alu.eval] using read_value _ _ _

theorem ops_run_mv {oracle : Oracle} {t : State} {d r : Reg} (hd : d ≠ .rsp)
    (hh : t.world.halted = false) :
    ∃ t', runIs (A := arch) linux oracle [.movRR d r] t = some t' ∧ t'.mem = t.mem ∧
      t'.world = t.world ∧ t'.regs.gpr .rsp = t.regs.gpr .rsp ∧ True ∧
      t'.regs.gpr d = t.regs.gpr r ∧ ∀ r', r' ≠ d → t'.regs.gpr r' = t.regs.gpr r' :=
  ⟨_, by simp [runIs, hh]; exact rfl, by simp, by simp, by simp [Ne.symm hd], trivial, by simp,
    fun r' h => by simp [h]⟩

/-- Running the moves `ms` one after the other, as `mov` instructions, sets the registers as the
sequence `Sel.PMove.run` says; with `Sel.PMove.seq_run` this is a parallel move. -/
theorem run_moves {oracle : Oracle} : ∀ (ms : List (Reg × Reg)) {t : State}, (∀ p ∈ ms, p.1 ≠ .rsp) →
    t.world.halted = false →
    ∃ t', runIs (A := arch) linux oracle (ms.map fun p => .movRR p.1 p.2) t = some t' ∧
      t'.mem = t.mem ∧ t'.world = t.world ∧ t'.regs.gpr .rsp = t.regs.gpr .rsp ∧
      ∀ r, t'.regs.gpr r = Sel.PMove.run t.regs.gpr ms r
  | [], t, _, _ => ⟨t, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  | (d, s) :: ms, t, hd, hh => by
    obtain ⟨t₁, h1, m1, w1, x1, -, g1, o1⟩ :=
      ops_run_mv (oracle := oracle) (r := s) (hd (d, s) (List.mem_cons_self ..)) hh
    obtain ⟨t₂, h2, m2, w2, x2, g2⟩ :=
      run_moves (oracle := oracle) ms (fun p hp => hd p (List.mem_cons_of_mem _ hp)) (w1 ▸ hh)
    have he : t₁.regs.gpr = Sel.PMove.step t.regs.gpr d s := funext fun r => by
      by_cases hr : r = d
      · subst hr; simp only [Sel.PMove.step, ite_true]; exact g1
      · simp only [Sel.PMove.step, hr, ite_false]; exact o1 r hr
    refine ⟨t₂, ?_, m2.trans m1, w2.trans w1, x2.trans x1, fun r => ?_⟩
    · show runIs (A := arch) linux oracle ([.movRR d s] ++ ms.map fun p => .movRR p.1 p.2) t = some t₂
      rw [runIs_append, h1]; exact h2
    · rw [g2, he]; rfl


theorem emit_eq (k c : Nat) {pl : Plat} : (selOps k c mb pl).emit = emit k c := by
  funext p; rcases p with ⟨d | d, r | r⟩ <;> rfl

theorem memTail_eq (k c : Nat) (pl : Plat) (n : UInt64) (o l : Operand) :
    (selOps k c mb pl).memMv (k + c) n o l = memTail k c n o l := by
  simp only [Sel.Ops.memMv, memTail, emit_eq]; rfl

/-- The code of a `write` or `read` of a buffer is the data address, the moves of `memTail`, the
system-call code and the store of the result. -/
theorem sel_memTail {k c : Nat} {P : Lin.Prog} {i pc : Nat} {fn : Lin.Fn} {x : Nat} {pl : Plat}
    {sym : String} {n : UInt64} {o p l : Operand} {args : List Flat.ExtArg}
    (hs : (sym = "write" ∧ n = 1 ∧ args = [.word o, .mem p l]) ∨
      (sym = "read" ∧ n = 0 ∧ args = [.word o, .outMem p l])) {b : List SI}
    {d : List (String × List UInt8)} :
    selInstr k c mb lvo P i pc fn (.ext sym false x args) pl = .ok (b, d) ↔
      pl.lenChk (2 ^ 47) = true ∧ ∃ mv, memTail k c n o l = some mv ∧
        b = memAddrR k c p 0 ++ (ops mv ++ pl.trap :: ops (stTo k c x .rax)) ∧ d = [] := by
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp only [selInstr]
    by_cases hc : pl.lenChk (2 ^ 47) = true <;> simp only [hc, ite_true, Bool.false_eq_true, ite_false,
      true_and, false_and, reduceCtorEq] <;> cases memTail k c _ o l <;> simp [eq_comm]

theorem straight_rdPre {oracle : Oracle} (x : Nat) : ∀ i ∈ rdPre x, Sel.Straight (A := arch) linux oracle i := by
  simp only [rdPre, List.mem_cons, List.mem_nil_iff, or_false]
  rintro i (rfl | rfl | rfl | rfl) <;> exact straight_of (by simp)

theorem straight_rdFix {oracle : Oracle} (x : Nat) : ∀ i ∈ rdFix x, Sel.Straight (A := arch) linux oracle i := by
  simp only [rdFix, List.mem_cons, List.mem_nil_iff, or_false]
  rintro i (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact straight_of (by simp)

/-- `syscall` is straight-line code. -/
theorem straightC_syscall {k c : Nat} {oracle : Oracle} :
    Sel.StraightC (conv k c mb pl bt lf) linux oracle Instr.syscall :=
  ⟨straight_of (show Instr.branches .syscall = false ∧ Instr.keepsSp .syscall = true by decide),
    fun _ s s' he hr => KeepsCaller.of_eq (fun y _ _ => by
      have he' : exec (linux.trap oracle) .syscall _ s = some s' := he
      simp only [exec] at he'
      obtain ⟨t', ht, rfl⟩ := Option.map_eq_some_iff.mp he'
      obtain ⟨v, hv⟩ := trap_regs ht
      simp [State.withRegs, Regs.set, hv, preg_ne (x := y) (r := .r11) rfl]) hr,
    fun _ _ _ => rfl⟩

/-- The Linux system-call registers of x64: the number and the result in `rax`, the arguments in
`rdi`, `rsi` and `rdx`. -/
def linuxRegs : LinuxRegs isa :=
  ⟨fun r => r.gpr .rax, fun i r => r.gpr (sysArg i), fun v r => r.set .rax v⟩

/-- What the x64 selection proofs need of a platform's system-call code: it takes at least one
step, it runs as the shared law `Sel.Ops.SysCall` requires at every convention and selector, and
the selector passes it only lengths of `lenOk`. -/
structure PlatOk (pl : Plat) : Prop where
  pos : 0 < pl.sysSteps ∧ 0 < pl.exitSteps
  sys : ∀ {k c : Nat} {mb : Sel.Flags} {lvo : Option RegAlloc.LiveSets} {ms : String} {Ps : Lin.Prog} {bt : Sel.Bottom} {lf : RegAlloc.LiveFn},
    (selOps k c mb pl).SysCall linux (conv k c mb pl bt lf) (selector k c mb lvo pl ms Ps) linuxRegs
  len_write : ∀ {k c : Nat} {mb : Sel.Flags} {lvo : Option RegAlloc.LiveSets} {ms : String}
    {Ps : Lin.Prog} P i pc fn x o bs b d,
    (selector k c mb lvo pl ms Ps).instr P i pc fn (.ext "write" false x [.word o, .bytes bs]) =
      .ok (b, d) → pl.lenOk bs.length
  len_mem : ∀ {k c : Nat} {mb : Sel.Flags} {lvo : Option RegAlloc.LiveSets} {ms : String}
    {Ps : Lin.Prog} P i pc fn x o p l b d,
    ((selector k c mb lvo pl ms Ps).instr P i pc fn (.ext "write" false x [.word o, .mem p l]) =
        .ok (b, d) ∨
      (selector k c mb lvo pl ms Ps).instr P i pc fn (.ext "read" false x [.word o, .outMem p l]) =
        .ok (b, d)) →
    ∀ n, n ≤ 2 ^ 47 → pl.lenOk n
  len_one : pl.lenOk 1

/-- Linux's `syscall` satisfies `PlatOk`, whether or not the platform accepts calls of C
functions and whatever check of alignment it makes before it accepts one. -/
theorem platOk_linuxC (cc : Bool) (align : Lin.Prog → Bool := alignOk) (alignErr : String := alignMsg) :
    PlatOk { cCalls := cc, align, alignErr } where
  pos := ⟨Nat.one_pos, Nat.one_pos⟩
  sys := Sel.Ops.SysCall.one asmLaws laws (i := .syscall) rfl (fun _ _ => rfl) rfl rfl
      (fun _ _ => by simp [selOps, linuxRegs]) (fun _ => straightC_syscall) fun oracle t t' _ h => by
      obtain ⟨t'', h1, h2, h3, h4, h5⟩ := ops_run_trap oracle t t' h
      exact ⟨t'', h1, h2, h3, h4, trivial, fun z _ hz => h5 _ z fun e =>
        hz (show loc _ z ∈ [Reg.rax, .rdi, .rsi, .rdx, .rax, .rcx] by rw [e]; decide)⟩
  len_write _ _ _ _ _ _ _ _ _ _ := trivial
  len_mem _ _ _ _ _ _ _ _ _ _ _ _ _ := trivial
  len_one := trivial

/-- Linux's `syscall` satisfies `PlatOk`. -/
theorem platOk_linux : PlatOk {} := platOk_linuxC false

section ExtLawsX
variable {k c : Nat}

-- Short names for the selector's operations, the convention and the selector at the current sizes.
local notation "So" => selOps k c mb pl
local notation "Cv" => conv k c mb pl bt lf
local notation "Sl" => selector k c mb lvo pl ms Ps

/-- The instructions before a `read` call load the call number, the address of the destination word and
the length one, and keep the first argument register and every register outside the call's own. -/
theorem selOps_run_rdPre :
    ∀ {oracle : Oracle} {P : Lin.Prog} {AP : Asm.Prog arch} {symTab : String → Option UInt64} {lo N : Nat}
      {s : Lin.State} {m : MState arch.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn arch} {a : UInt64} {j : Nat} {t
      : MState arch.isa.Regs} {x : Nat} {mz : Memory},
    Sel.MatchAt (Cv) P AP symTab lo N s m fn f a j →
    (Sl).fnOk fn = true →
    (Cv).k + (Cv).c ≤ x →
    x < fn.frame →
    t.mem = m.mem →
    arch.isa.sp t.regs = arch.isa.sp m.regs →
    t.world.halted = false →
    (So).Ok t →
    m.mem.writeWord (Sel.wa lo (j + x - (Cv).slotB)) 8 0 = some mz →
    ∃ (t' : MState arch.isa.Regs),
      Sel.runIs linux oracle ((So).rdPre x) t = some t' ∧
      t'.mem = mz ∧
      t'.world = t.world ∧
      arch.isa.sp t'.regs = arch.isa.sp t.regs ∧
      (So).Ok t' ∧
      (So).get t'.regs (So).nrR = (So).nums.read ∧
      (So).get t'.regs ((So).argR 1) = Sel.wa lo (j + x - (Cv).slotB) ∧
      (So).get t'.regs ((So).argR 2) = 1 ∧
      (So).get t'.regs ((So).argR 0) = (So).get t.regs ((So).argR 0) ∧
      (So).KeepsExc ((Cv).k + (Cv).c) (So).sysRegs t.regs t'.regs := by
  intro oracle P AP symTab lo N s m fn f a j t x mz hM hok hkx hx hm hsp hh _ hwz
  obtain ⟨t', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := ops_run_rdPre hM hok hkx hx hm hsp hh hwz
  exact ⟨t', h1, h2, h3, h4, trivial, h5, h6, h7, h8, fun z _ hz =>
    h9 z (fun e => hz (show loc k z ∈ [Reg.rax, .rdi, .rsi, .rdx, .rax, .rcx] by rw [e]; decide))
      (fun e => hz (show loc k z ∈ [Reg.rax, .rdi, .rsi, .rdx, .rax, .rcx] by rw [e]; decide))⟩

/-- The instructions after a `read` call put the word read, or the all-ones error value when the call did
not return one, in the result register, and keep every register outside the call's own. -/
theorem selOps_run_rdFix :
    ∀ {oracle : Oracle} {P : Lin.Prog} {AP : Asm.Prog arch} {symTab : String → Option UInt64} {lo N : Nat}
      {s : Lin.State} {m : MState arch.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn arch} {a : UInt64} {j : Nat} {t
      : MState arch.isa.Regs} {x : Nat},
    Sel.MatchAt (Cv) P AP symTab lo N s m fn f a j →
    (Sl).fnOk fn = true →
    (Cv).k + (Cv).c ≤ x →
    x < fn.frame →
    Sel.Region t.mem lo N →
    arch.isa.sp t.regs = arch.isa.sp m.regs →
    t.world.halted = false →
    (So).Ok t →
    ∃ (t' : MState arch.isa.Regs),
      Sel.runIs linux oracle ((So).rdFix x) t = some t' ∧
      t'.mem = t.mem ∧
      t'.world = t.world ∧
      arch.isa.sp t'.regs = arch.isa.sp t.regs ∧
      (So).Ok t' ∧
      ((So).get t'.regs (So).rdRes = if (So).get t.regs (So).res = 1 then Sel.word t.mem lo (j + x - (Cv).slotB) else
        UInt64.ofNat (2 ^ 64 - 1)) ∧
      (So).KeepsExc ((Cv).k + (Cv).c) (So).sysRegs t.regs t'.regs := by
  intro oracle P AP symTab lo N s m fn f a j t x hM hok hkx hx hR hsp hh _
  obtain ⟨t', h1, h2, h3, h4, h5, h6⟩ := ops_run_rdFix hM hok hkx hx hR hsp hh
  exact ⟨t', h1, h2, h3, h4, trivial, h5, fun z _ hz =>
    h6 z (fun e => hz (show loc k z ∈ [Reg.rax, .rdi, .rsi, .rdx, .rax, .rcx] by rw [e]; decide))⟩

/-- A selected `write` of a memory argument has the length of its address setup, its argument moves, the
system call and the store of its result. -/
theorem selOps_cnt_writeMem (hpl : PlatOk pl) :
    ∀ (P : Lin.Prog) (fn : Lin.Fn) (x : Nat) (o p l : Flat.Operand) (mv : List arch.isa.Instr),
    (∃ (i : Nat), ∃ (pc : Nat), ∃ (b : List arch.SInstr), ∃ (d : List (String × List UInt8)), (Sl).instr P i
      pc fn (Lin.Instr.ext "write" false x [Flat.ExtArg.word o, Flat.ExtArg.mem p l]) = Except.ok (b, d)) →
    (So).memMv ((Cv).k + (Cv).c) (So).nums.write o l = some mv →
    instrs k c mb lvo P 0 0 fn (Lin.Instr.ext "write" false x [Flat.ExtArg.word o, Flat.ExtArg.mem p l]) pl
      = (So).memLenAt p 0 + (mv.length + (So).sysSteps + ((So).st x (So).res).length) := by
  intro P fn x o p l mv ha h
  obtain ⟨i, pc, b, d, ha⟩ := ha
  have e := (sel_memTail (lvo := none) (mb := mb) (k := k) (c := c) (P := P) (i := 0) (pc := 0) (fn := fn)
    (x := x) (p := p) (pl := pl) (Or.inl ⟨rfl, rfl, rfl⟩)).2
      ⟨((sel_memTail (lvo := lvo) (mb := mb) (P := P) (i := i) (pc := pc) (fn := fn) (Or.inl ⟨rfl, rfl, rfl⟩)).1 ha).1, mv,
        (memTail_eq k c pl _ _ _).symm.trans h, rfl, rfl⟩
  show (match selInstr k c mb none P 0 0 fn _ pl with | .ok (b, _) => b.length + _ | .error _ => 0) = _
  rw [e]; dsimp only; rw [List.length_append, ← memPre_eq (mb := mb) (pl := pl)]
  have := hpl.pos.1
  simp only [Sel.Ops.memLenAt, ops, List.length_append, List.length_map, List.length_cons,
    show (selOps k c mb pl).sysSteps = pl.sysSteps from rfl,
    show (selOps k c mb pl).st x (selOps k c mb pl).res = stTo k c x .rax from rfl]
  grind

/-- A selected `read` into a memory argument has the length of its address setup, its argument moves, the
system call and the store of its result. -/
theorem selOps_cnt_readMem (hpl : PlatOk pl) :
    ∀ (P : Lin.Prog) (fn : Lin.Fn) (x : Nat) (o p l : Flat.Operand) (mv : List arch.isa.Instr),
    (∃ (i : Nat), ∃ (pc : Nat), ∃ (b : List arch.SInstr), ∃ (d : List (String × List UInt8)), (Sl).instr P i
      pc fn (Lin.Instr.ext "read" false x [Flat.ExtArg.word o, Flat.ExtArg.outMem p l]) = Except.ok (b, d))
      →
    (So).memMv ((Cv).k + (Cv).c) (So).nums.read o l = some mv →
    instrs k c mb lvo P 0 0 fn (Lin.Instr.ext "read" false x [Flat.ExtArg.word o, Flat.ExtArg.outMem p l])
      pl = (So).memLenAt p 0 + (mv.length + (So).sysSteps + ((So).st x (So).res).length) := by
  intro P fn x o p l mv ha h
  obtain ⟨i, pc, b, d, ha⟩ := ha
  have e := (sel_memTail (lvo := none) (mb := mb) (k := k) (c := c) (P := P) (i := 0) (pc := 0) (fn := fn)
    (x := x) (p := p) (pl := pl) (Or.inr ⟨rfl, rfl, rfl⟩)).2
      ⟨((sel_memTail (lvo := lvo) (mb := mb) (P := P) (i := i) (pc := pc) (fn := fn) (Or.inr ⟨rfl, rfl, rfl⟩)).1 ha).1, mv,
        (memTail_eq k c pl _ _ _).symm.trans h, rfl, rfl⟩
  show (match selInstr k c mb none P 0 0 fn _ pl with | .ok (b, _) => b.length + _ | .error _ => 0) = _
  rw [e]; dsimp only; rw [List.length_append, ← memPre_eq (mb := mb) (pl := pl)]
  have := hpl.pos.1
  simp only [Sel.Ops.memLenAt, ops, List.length_append, List.length_map, List.length_cons,
    show (selOps k c mb pl).sysSteps = pl.sysSteps from rfl,
    show (selOps k c mb pl).st x (selOps k c mb pl).res = stTo k c x .rax from rfl]
  grind

/-- x64's system calls satisfy the shared laws for any `k ≤ 5` register locations, on a platform
whose system-call code satisfies `PlatOk`. -/
theorem selOps_extP {k c : Nat} (hk : KC k c) (hpl : PlatOk pl) :
    (selOps k c mb pl).ExtLaws linux (conv k c mb pl bt lf) (selector k c mb lvo pl ms (P := Ps))
      (fun P fn ins => instrs k c mb lvo P 0 0 fn ins pl) where
  linux := ⟨12, 0x7ffffffff000, _, linuxRegs, rfl, fun _ => rfl, fun _ _ _ => rfl, hpl.sys⟩
  sys_pos := hpl.pos
  len_write := hpl.len_write
  len_mem := hpl.len_mem
  len_one := hpl.len_one
  nums := by simp only [selOps]; decide
  r1_sys := show Reg.r10 ∉ [Reg.rax, .rdi, .rsi, .rdx, .rax, .rcx] by decide
  nodup := show [Reg.rax, .rdi, .rsi, .rdx].Nodup by decide
  preg_rd x _ := loc_ne rfl
  kill_sys x hx h := by
    have h' : loc k x ∈ [Reg.rax, sysArg 0, sysArg 1, sysArg 2, .rax, .rcx] := h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h'
    rcases h' with e | e | e | e | e | e
    · exact absurd e (loc_ne rfl)
    all_goals first | exact absurd e (loc_ne rfl) |
      exact kill_ext hk hx (by simp [fixRegs, e, sysArg])
  ld_nr := (free_of : Free k Reg.rax)
  ld_arg i hi := by
    match i, hi with
    | 0, _ => exact (free_of : Free k Reg.rdi)
    | 1, _ => exact (free_of : Free k Reg.rsi)
    | 2, _ => exact (free_of : Free k Reg.rdx)
  st_res := trivial
  st_rd := trivial
  straight_mv _ d _ hd := by
    exact scw fun i hi => by
      rw [List.mem_singleton.1 hi]; exact ⟨nofun, rfl, fun r' h => wr1 hd r' (by simpa [Instr.writes] using h)⟩
  run_mv hd hh _ := by
    obtain ⟨t', h1, h2, h3, h4, h5, h6, h7⟩ := ops_run_mv hd.1 hh
    exact ⟨t', h1, h2, h3, h4, h5, h6, h7⟩
  straight_rdPre _ x := scw (by
    simp only [selOps, rdPre, List.mem_cons, List.mem_nil_iff, or_false]
    rintro i (rfl | rfl | rfl | rfl) <;> exact ⟨nofun, rfl, free_all⟩)
  straight_rdFix _ x := scw (by
    simp only [selOps, rdFix, List.mem_cons, List.mem_nil_iff, or_false]
    rintro i (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      exact ⟨nofun, rfl, free_all⟩)
  run_rdPre := selOps_run_rdPre
  run_rdFix := selOps_run_rdFix
  sel_exit P i pc fn x o := by
    show selInstr k c mb lvo P i pc fn (.ext "exit" true x [.word o]) pl = _
    simp [selInstr, Sel.Ops.ldAll, selOps, ops, sysArg, ldI, ldTo, LinuxNums.x64]
  cnt_exit P fn x o := by simp [instrs, Sel.Ops.ldAll, selOps, sysArg, ldTo, ldI]
  sel_write P i pc fn x o bs b d h := by
    change selInstr k c mb lvo P i pc fn (.ext "write" false x [.word o, .bytes bs]) pl = _ at h
    simp only [selInstr] at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨(by assumption : _ ∧ _).1, rfl, ?_⟩
      simp [Sel.Ops.ldAll, selOps, ops, sysArg, ldTo, ldI, LinuxNums.x64]
    · cases h
  cnt_write P fn x o bs := by simp [instrs, Sel.Ops.ldAll, selOps, sysArg, ldTo, ldI]
  sel_writeMem P i pc fn x o p l b d h := by
    obtain ⟨-, mv, h1, rfl, rfl⟩ := (sel_memTail (lvo := lvo) (mb := mb) (P := P) (i := i) (pc := pc) (fn := fn)
      (k := k) (c := c) (x := x) (pl := pl) (Or.inl ⟨rfl, rfl, rfl⟩)).1 h
    exact ⟨mv, (memTail_eq k c _ _ _ _).trans h1, by simp only [Sel.Ops.memAt]; rw [← memPre_eq (mb := mb)]; rfl, rfl⟩
  sel_readMem P i pc fn x o p l b d h := by
    obtain ⟨-, mv, h1, rfl, rfl⟩ := (sel_memTail (lvo := lvo) (mb := mb) (P := P) (i := i) (pc := pc) (fn := fn)
      (k := k) (c := c) (x := x) (pl := pl) (Or.inr ⟨rfl, rfl, rfl⟩)).1 h
    exact ⟨mv, (memTail_eq k c _ _ _ _).trans h1, by simp only [Sel.Ops.memAt]; rw [← memPre_eq (mb := mb)]; rfl, rfl⟩
  cnt_writeMem := selOps_cnt_writeMem hpl
  cnt_readMem := selOps_cnt_readMem hpl

  sel_read P i pc fn x o b d h := by
    change selInstr k c mb lvo P i pc fn (.ext "read" false x [.word o, .out 1]) pl = _ at h
    simp only [selInstr] at h
    split at h
    · cases h
    · rename_i hx
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simpa using hx, rfl, by simp [selOps, ops, stTo, hx]; rfl⟩
  cnt_read P fn x o := by simp [instrs, selOps, sysArg, stTo, rdPre, rdFix]

/-! ## Jumps and branches (`Sel.Ops.BrLaws`) -/


end ExtLawsX

/-- `selOps_extP` on Linux. -/
theorem selOps_ext {k c : Nat} (hk : KC k c) :
    (selOps k c mb).ExtLaws linux (conv k c mb) (selector k c mb lvo (P := Ps))
      (fun P => instrs k c mb lvo P 0 0) :=
  selOps_extP hk platOk_linux

/-- With silent jumps on, every silent instruction is selected to no code: a `tick`, a move of a
location to itself and a silent jump. -/
theorem selInstr_silent {k c : Nat} (hj : mb.jumps = true) {P : Lin.Prog} {i q : Nat}
    {fn : Lin.Fn} {ins : Lin.Instr} {b : List SI} {d : List (String × List UInt8)}
    (hc : fn.code[q]? = some ins) (hs : Sel.silentAt fn.code q = true)
    (h : (selector k c mb lvo pl ms (P := Ps)).instr P i q fn ins = .ok (b, d)) : b = [] := by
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
      Sel.BrOps.jcmpBlock, ite_true, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.1.symm
  | tick t => simp [selInstr] at h; exact h.1
  | _ => simp [Sel.silentHead] at hh

/-- The conditions of `brCond`, for which `Cond.not` is the opposite condition. -/
def BrCond (cc : Cond) : Prop := cc = .e ∨ cc = .ne ∨ cc = .b ∨ cc = .ae ∨ cc = .be ∨ cc = .a

theorem cond_not (fl : Flags) {cc : Cond} (h : BrCond cc) :
    Cond.eval fl cc.not = !Cond.eval fl cc := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Cond.not, Cond.eval]

/-- After `cmp x, y`, the condition `brCond swap op` holds exactly when the comparison of `x`
with `y`, or of `y` with `x` when `swap`, holds. -/
theorem cond_br {swap : Bool} {op : BinOp} {cc : Cond} (h : brCond swap op = some cc) (x y : UInt64) :
    Cond.eval (Alu.eval .cmp x y).2 cc = cmpVal swap op x y ∧ BrCond cc := by
  unfold cmpVal
  have hc := cond_cmp x y
  have ha : Cond.eval (Alu.eval .cmp x y).2 .a = !Cond.eval (Alu.eval .cmp x y).2 .be := by
    simp [Cond.eval]
  have hae : Cond.eval (Alu.eval .cmp x y).2 .ae = !Cond.eval (Alu.eval .cmp x y).2 .b := by
    simp [Cond.eval]
  cases op <;> simp only [brCond, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    cases swap <;> simp only [ite_true, ite_false, Bool.false_eq_true, BinOp.eval, ha, hae, hc]
  all_goals (refine ⟨?_, by simp [BrCond]⟩; clear hc ha hae; simp only [apply_ite (· != (0 : UInt64))]; simp; try grind)

/-- A `jcc` on the opposite of the condition of a comparison, after a `cmp` of `x` with `y`,
falls through when the comparison holds and reaches its label otherwise. -/
theorem brRun_jcc {k c : Nat} {oracle : Oracle} {swap : Bool} {op : BinOp} {cc : Cond}
    (hcc : brCond swap op = some cc) {t : State} {x y : UInt64}
    (hfl : t.regs.flags = (Alu.eval .cmp x y).2) (_r : Reg) (_o : Operand) :
    (selOps k c mb pl).BrStep (conv k c mb pl bt lf) linux oracle
      (fun l => .jcc ((brCond swap op).getD .e).not (.label l)) (cmpVal swap op x y) t := by
  intro ρ p q l i e hri hρ hei hpc
  simp only [SI.resolve, hρ, Option.bind_some, Option.map_eq_some_iff,
    hcc, Option.getD_some] at hri
  obtain ⟨r', hr', rfl⟩ := hri
  cases hei
  obtain ⟨hcv, hbr⟩ := cond_br hcc x y
  refine ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => h, ?_, fun _ => trivial⟩
  have h6 : UInt64.ofNat (encode (Instr.jcc cc.not r')).length = 6 := rfl
  show (if Cond.eval t.regs.flags cc.not then _ else _) = _
  rw [cond_not _ hbr, hfl, hcv, ← rel32_spec hr', ← hpc, h6]
  cases cmpVal swap op x y <;> rfl

/-- x64's jumps and branches are lawful. -/
theorem brOps_laws {k c : Nat} :
    (selOps k c mb pl).BrLaws (brOps k c) linux (conv k c mb pl bt lf) (selector k c mb lvo pl ms (P := Ps))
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
    exact scw fun i hi => by
      simp at hi; subst hi; simp [Instr.writes, Instr.branches, Alu.writes]
  straight_cmpR _ swap op r r' c h := by
    simp only [brOps, Option.map_eq_some_iff] at h
    obtain ⟨_, -, rfl⟩ := h
    exact scw fun i hi => by
      simp at hi; subst hi; simp [Instr.writes, Instr.branches, Alu.writes]
  run_cmpI {oracle swap op r w c t} h _ hh _ := by
    simp only [brOps, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨hf, cc, hcc, rfl⟩ := h
    have hw : sext32 w.toUInt32 = w := by simp [fitsI32] at hf; exact hf
    exact ⟨_, runIs_one hh (exec_aluRI _ _), rfl, rfl, trivial, fun _ _ => rfl,
      Sel.Ops.BrStep.run laws (brRun_jcc hcc (by simp [hw]; rfl) r (.imm w))⟩
  run_cmpR {oracle swap op r o c t} h _ hh _ _ := by
    simp only [brOps, Option.map_eq_some_iff] at h
    obtain ⟨cc, hcc, rfl⟩ := h
    exact ⟨_, runIs_one hh (exec_aluRR _), rfl, rfl, trivial, fun _ _ => rfl,
      Sel.Ops.BrStep.run laws (brRun_jcc hcc rfl r o)⟩
  run_jmp {oracle t} _ := by
    intro ρ p q l i e hri hρ hei hpc
    simp only [brOps, SI.resolve, hρ, Option.bind_some,
      Option.map_eq_some_iff] at hri
    obtain ⟨r', hr', rfl⟩ := hri
    cases hei
    refine ⟨_, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => h, ?_, nofun⟩
    show _ + _ + sext32 r' = _
    rw [← rel32_spec hr', ← hpc]; rfl

end Millipede.X64
