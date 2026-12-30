module

public import Millipede.Target.RV.Target
public import Millipede.Backend.SelFixed

/-!
# Shared RISC-V moves on the machine

This module defines `TargetSpec`, which packages the XLEN-dependent parameters distinguishing RV32
and RV64, together with the single-instruction `Runs` constructors and move-pattern soundness
lemmas shared by both RISC-V targets.

## Theorem map

- `Runs.setReg`, `Runs.reg`, `Runs.imm`, `Runs.load`, and `Runs.store` lift single plain
  instructions into `Runs`.
- `movImm_runs` builds any word constant via `addi`, `lui`, or base-`2^11` digit shifts.
- `addressFor_runs`, `loadAt_runs`, `storeAt_runs`, `storeSlot_runs`, and `loadSlot_runs` prove
  frame and base-offset memory accesses through `t4`.
- `toReg_runs`, `moveTo_runs`, and `moveTo_noLabels` discharge `SelTarget.MoveToRuns` and
  `SelTarget.Patterns.moveTo_noLabels` for both RV32 and RV64.
-/

namespace Millipede.RV

open Millipede.Backend (SelTarget Spot Src wordOf loadWord_writeNat)

/-- The target-specific parameters distinguishing RV32 and RV64 for selection and its proof. This
is a mix of data fields specifying the ISA variant and proof fields recording its width laws. -/
public structure TargetSpec where
  /-- memory-access width type supported by the ISA variant -/
  W : Type
  /-- printable representation instance for memory-access widths -/
  [reprW : Repr W]
  /-- register width in bits, either 32 or 64 -/
  xlen : Nat
  /-- maximum number of 11-bit digits used by `movImmWith` -/
  nDigits : Nat
  /-- memory width corresponding to one full machine word -/
  wordWidth : W
  /-- memory width corresponding to one byte -/
  byteWidth : W
  /-- number of bytes in one machine word -/
  wordBytes : Nat
  /-- byte size of each memory width -/
  wBytes : W → Nat
  /-- byte-level machine instruction decoder -/
  decodeBytes : List UInt8 → Option (MachInstr W)
  /-- assembler translating selector instructions to `AsmOut` -/
  assemble : List (Instr W) → Except String Backend.AsmOut
  /-- conversion from Flat memory widths to target memory widths -/
  toWidth : SelCtx → Flat.Width → Except String W
  /-- instruction sequence implementing 32-bit left rotation -/
  rol32Code : Reg → Reg → Reg → List (Instr W)
  /-- the register width is either 32 or 64 bits -/
  xlen_eq : xlen = 32 ∨ xlen = 64
  /-- `nDigits` is 6 for RV64 and 3 for RV32 -/
  nDigits_eq : nDigits = if xlen = 64 then 6 else 3
  /-- `wordBytes` equals `xlen / 8` -/
  wordBytes_eq : wordBytes = xlen / 8
  /-- the word memory width has size `wordBytes` -/
  wBytes_word : wBytes wordWidth = wordBytes
  /-- the byte memory width has size 1 -/
  wBytes_byte : wBytes byteWidth = 1
  /-- every memory width fits within one machine word -/
  wBytes_le : ∀ w : W, wBytes w ≤ wordBytes
  /-- every memory width has strictly positive byte size -/
  wBytes_pos : ∀ w : W, 0 < wBytes w
  /-- a converted Flat memory width preserves its byte size -/
  toWidth_bytes : ∀ {ctx fw w}, toWidth ctx fw = .ok w → wBytes w = fw.bytes

attribute [instance] TargetSpec.reprW

/-- The `SelKit` determined by a `TargetSpec`. -/
@[expose]
public def TargetSpec.kit (spec : TargetSpec) : Backend.SelKit Reg (Instr spec.W) :=
  kitWith spec.xlen spec.nDigits spec.wordWidth spec.wordBytes spec.toWidth spec.rol32Code

/-- The `SelTarget` determined by a `TargetSpec`. -/
public abbrev TargetSpec.target (spec : TargetSpec) : Backend.SelTarget :=
  targetWith spec.xlen spec.wordWidth spec.wordBytes spec.wBytes spec.decodeBytes spec.assemble
    spec.kit

/-! ## Target view -/

/-- The register width of any RISC-V target specification is positive. -/
public theorem TargetSpec.xlen_pos (spec : TargetSpec) : 0 < spec.xlen := by
  rcases spec.xlen_eq with hx | hx <;> omega

/-- The word size in bytes of any RISC-V target specification is positive. -/
private theorem TargetSpec.wordBytes_pos (spec : TargetSpec) : 0 < spec.wordBytes := by
  rw [spec.wordBytes_eq]
  rcases spec.xlen_eq with hx | hx <;> omega

/-- The word size in bytes of any RISC-V target specification is at most 8. -/
public theorem TargetSpec.wordBytes_le_8 (spec : TargetSpec) : spec.wordBytes ≤ 8 := by
  rw [spec.wordBytes_eq]
  rcases spec.xlen_eq with hx | hx <;> omega

/-- The word size in bytes of any RISC-V target specification fits inside a signed 12-bit offset. -/
public theorem TargetSpec.wordBytes_lt_2048 (spec : TargetSpec) : spec.wordBytes < 2048 := by
  have hle := spec.wordBytes_le_8
  omega

/-- The word bit width of `spec.target` is `spec.xlen`. -/
@[simp]
public theorem TargetSpec.target_wordBits (spec : TargetSpec) : spec.target.wordBits = spec.xlen :=
  rfl

/-- The word byte size of `spec.target` is `spec.wordBytes`. -/
@[simp]
public theorem TargetSpec.target_wordBytes (spec : TargetSpec) :
    spec.target.wordBytes = spec.wordBytes := by
  simp [Backend.SelTarget.wordBytes, spec.wordBytes_eq]

/-- Register reads on `spec.target` use `MachState.get`. -/
@[simp]
public theorem TargetSpec.target_regs (spec : TargetSpec) : spec.target.regs = MachState.get :=
  rfl

/-- Memory projection on `spec.target` returns `state.mem`. -/
@[simp]
public theorem TargetSpec.target_mem (spec : TargetSpec) (state : MachState spec.xlen) :
    spec.target.mem state = state.mem :=
  rfl

/-- No byte is undefined in the RISC-V machine model. -/
@[simp]
public theorem TargetSpec.target_undef (spec : TargetSpec) (state : MachState spec.xlen)
    (addr : Nat) : spec.target.undef state addr = false :=
  rfl

/-- World projection on `spec.target` returns `state.world`. -/
@[simp]
public theorem TargetSpec.target_world (spec : TargetSpec) (state : MachState spec.xlen) :
    spec.target.world state = state.world :=
  rfl

/-- Exit status projection on `spec.target` returns `state.exitStatus`. -/
@[simp]
public theorem TargetSpec.target_exitStatus (spec : TargetSpec) (state : MachState spec.xlen) :
    spec.target.exitStatus state = state.exitStatus :=
  rfl

/-- The stack pointer register of `spec.target` is `Reg.sp`. -/
@[simp]
public theorem TargetSpec.target_sp (spec : TargetSpec) : spec.target.sp = .sp :=
  rfl

/-- The frame pointer register of `spec.target` is `Reg.s0`. -/
@[simp]
public theorem TargetSpec.target_fp (spec : TargetSpec) : spec.target.fp = .s0 :=
  rfl

/-- The selection kit of `spec.target` is `spec.kit`. -/
@[simp]
public theorem TargetSpec.target_kit (spec : TargetSpec) : spec.target.kit = spec.kit :=
  rfl

/-- Single-instruction execution on `spec.target` uses `execBasic`. -/
@[simp]
public theorem TargetSpec.target_exec (spec : TargetSpec) (state : MachState spec.xlen)
    (instr : Instr spec.W) :
    spec.target.exec state instr = execBasic spec.xlen spec.wBytes state state.pc instr :=
  rfl

/-- Evidence that an allocatable register is neither `zero`, `sp`, nor a scratch register. This is
proof-only evidence. -/
public structure AllocatableReg (r : Reg) : Prop where
  /-- the register is not hardwired to zero -/
  notZero : r ≠ .zero
  /-- the register is not the stack pointer -/
  notSp : r ≠ .sp
  /-- the register is not a scratch register -/
  notScratch : r ∉ regConv.scratch

/-- An allocatable register is neither `zero`, `sp`, nor any scratch register. -/
public theorem allocatable_ne {r : Reg} (h : r ∈ regConv.allocatable) : AllocatableReg r := by
  have hall : r ≠ .zero ∧ r ≠ .sp ∧ r ∉ regConv.scratch := by
    simpa [and_assoc] using
      List.all_eq_true.mp
        (by decide :
          regConv.allocatable.all (fun r => r != .zero && r != .sp && !regConv.scratch.contains r) =
            true)
        r h
  exact ⟨hall.1, hall.2.1, hall.2.2⟩

/-- Evidence that register `r` can be written as a general destination without touching `zero` or
`sp`. This is proof-only evidence. -/
public structure WritableReg (r : Reg) : Prop where
  /-- the register is not hardwired to zero -/
  notZero : r ≠ .zero
  /-- the register is not the stack pointer -/
  notSp : r ≠ .sp

/-- Evidence that register `r` is one of the two operand scratch registers `t5` or `t6`. This is
proof-only evidence. -/
public structure ScratchReg (r : Reg) : Prop where
  /-- the register is either `t5` or `t6` -/
  isScratch : r = .t5 ∨ r = .t6

/-- Every operand scratch register is writable. -/
private theorem ScratchReg.writable {r : Reg} (h : ScratchReg r) : WritableReg r := by
  rcases h.isScratch with rfl | rfl <;> exact ⟨by decide, by decide⟩

/-! ## Runs of straight code -/

/-- Straight code on RISC-V with what it writes. -/
public abbrev Runs (spec : TargetSpec) (code : List (Instr spec.W)) (regs : List Reg)
    (words : List Nat) (state next : MachState spec.xlen) : Prop :=
  spec.target.Runs code regs words state next

/-- Specification of a single register-register instruction step and its operand words. This is
data. -/
public structure RegStep (spec : TargetSpec) where
  /-- register arithmetic or logic operation -/
  op : RegOp
  /-- destination register -/
  dst : Reg
  /-- left source register -/
  lhs : Reg
  /-- right source register -/
  rhs : Reg
  /-- word held in `lhs` before the step -/
  lhsVal : BitVec spec.xlen
  /-- word held in `rhs` before the step -/
  rhsVal : BitVec spec.xlen

/-- Preconditions for executing a `RegStep` in `state`. This is proof-only evidence. -/
public structure RegStep.Ok {spec : TargetSpec} (step : RegStep spec)
    (state : MachState spec.xlen) : Prop where
  /-- `lhs` holds `step.lhsVal` -/
  lhsHeld : state.get step.lhs = some step.lhsVal
  /-- `rhs` holds `step.rhsVal` -/
  rhsHeld : state.get step.rhs = some step.rhsVal
  /-- the destination register is not `sp` -/
  notSp : step.dst ≠ .sp

/-- Specification of a single immediate instruction step and its source word. This is data. -/
public structure ImmStep (spec : TargetSpec) where
  /-- immediate operation -/
  op : ImmOp
  /-- destination register -/
  dst : Reg
  /-- source register -/
  src : Reg
  /-- signed immediate operand -/
  imm : Int
  /-- word held in `src` before the step -/
  srcVal : BitVec spec.xlen

/-- Preconditions for executing an `ImmStep` in `state`. This is proof-only evidence. -/
public structure ImmStep.Ok {spec : TargetSpec} (step : ImmStep spec)
    (state : MachState spec.xlen) : Prop where
  /-- `src` holds `step.srcVal` -/
  srcHeld : state.get step.src = some step.srcVal
  /-- the destination register is not `sp` -/
  notSp : step.dst ≠ .sp

/-- Specification of a single load instruction step. This is data. -/
private structure LoadStep (spec : TargetSpec) where
  /-- memory width to load -/
  width : spec.W
  /-- destination register -/
  dst : Reg
  /-- base address register -/
  base : Reg
  /-- signed byte offset from `base` -/
  offset : Int
  /-- loaded word -/
  value : BitVec spec.xlen

/-- Specification of a single store instruction step. This is data. -/
public structure StoreStep (spec : TargetSpec) where
  /-- memory width to store -/
  width : spec.W
  /-- register holding the stored word -/
  src : Reg
  /-- base address register -/
  base : Reg
  /-- signed byte offset from `base` -/
  offset : Int
  /-- word held in `src` -/
  value : BitVec spec.xlen
  /-- address held in `base` -/
  baseVal : BitVec spec.xlen

/-- Preconditions for executing a `StoreStep` in `state`. This is proof-only evidence. -/
public structure StoreStep.Ok {spec : TargetSpec} (step : StoreStep spec)
    (state : MachState spec.xlen) : Prop where
  /-- `src` holds `step.value` -/
  srcHeld : state.get step.src = some step.value
  /-- `base` holds `step.baseVal` -/
  baseHeld : state.get step.base = some step.baseVal
  /-- the target address range is writable -/
  writable :
    state.mem.writable (step.baseVal + BitVec.ofInt spec.xlen step.offset).toNat
        (spec.wBytes step.width) =
      true

/-- Specification of a plain instruction that writes `value` into `dst`. This is data. -/
public structure SetRegStep (spec : TargetSpec) where
  /-- instruction to execute -/
  instr : Instr spec.W
  /-- destination register written by `instr` -/
  dst : Reg
  /-- word written to `dst` -/
  value : BitVec spec.xlen

namespace Runs

/-- Empty code writes no registers or memory words. -/
public theorem nil {spec : TargetSpec} {regs : List Reg} {words : List Nat}
    (state : MachState spec.xlen) : Runs spec [] regs words state state :=
  SelTarget.Runs.nil (t := spec.target) state

/-- Writing a register writes only that register and leaves memory and control fields unchanged. -/
public theorem writes_setReg (spec : TargetSpec) (state : MachState spec.xlen) (dst : Reg)
    (value : BitVec spec.xlen) : spec.target.Writes [dst] [] state (state.setReg dst value) :=
  ⟨⟨fun (r : Reg) h => by
      have hne : r ≠ dst := by
        intro heq
        subst heq
        exact h (List.mem_singleton_self _)
      simp [MachState.get_setReg, hne], fun (r : Reg) h => by
      simp only [MachState.get_setReg]
      split <;> simp_all, by simp, by simp⟩,
    fun _ _ => by simp, by simp, fun _ _ => rfl⟩

/-- One plain instruction that writes `step.value` to a register other than `sp` forms a single-step
`Runs` derivation. -/
public theorem setReg {spec : TargetSpec} {state : MachState spec.xlen} {step : SetRegStep spec}
    (plain : spec.target.ctl step.instr = .plain)
    (exec :
      execBasic spec.xlen spec.wBytes state state.pc step.instr =
        some (state.setReg step.dst step.value))
    (notSp : step.dst ≠ .sp) :
    Runs spec [step.instr] [step.dst] [] state (state.setReg step.dst step.value) :=
  ⟨SelTarget.Straight.cons (t := spec.target) step.instr [] state (state.setReg step.dst step.value)
      (state.setReg step.dst step.value) plain exec
      (show (state.setReg step.dst step.value).get .sp = state.get .sp by simp [Ne.symm notSp])
      (.nil _),
    writes_setReg spec state step.dst step.value⟩

/-- Executing a single register-register instruction writes only `step.dst`. -/
public theorem reg {spec : TargetSpec} {state : MachState spec.xlen} {step : RegStep spec}
    (ok : step.Ok state) :
    Runs spec [.reg step.op step.dst step.lhs step.rhs] [step.dst] [] state
      (state.setReg step.dst (RegOp.eval spec.xlen step.op step.lhsVal step.rhsVal)) :=
  setReg (step :=
    ⟨.reg step.op step.dst step.lhs step.rhs, step.dst,
      RegOp.eval spec.xlen step.op step.lhsVal step.rhsVal⟩)
    rfl (by simp [execBasic, ok.lhsHeld, ok.rhsHeld]) ok.notSp

/-- Executing a single immediate instruction writes only `step.dst`. -/
public theorem imm {spec : TargetSpec} {state : MachState spec.xlen} {step : ImmStep spec}
    (ok : step.Ok state) :
    Runs spec [.imm step.op step.dst step.src step.imm] [step.dst] [] state
      (state.setReg step.dst (ImmOp.eval spec.xlen step.op step.srcVal step.imm)) :=
  setReg (step :=
    ⟨.imm step.op step.dst step.src step.imm, step.dst,
      ImmOp.eval spec.xlen step.op step.srcVal step.imm⟩)
    rfl (by simp [execBasic, ok.srcHeld]) ok.notSp

/-- Executing a single load instruction writes only `step.dst`. -/
private theorem load {spec : TargetSpec} {state : MachState spec.xlen} {step : LoadStep spec}
    (hload : state.load spec.wBytes step.width step.base step.offset = some step.value)
    (notSp : step.dst ≠ .sp) :
    Runs spec [.load step.width step.dst step.base step.offset] [step.dst] [] state
      (state.setReg step.dst step.value) :=
  setReg (step := ⟨.load step.width step.dst step.base step.offset, step.dst, step.value⟩) rfl
    (by simp [execBasic, hload]) notSp

/-- Executing a single store instruction writes no register and only the word at its target
address. -/
public theorem store {spec : TargetSpec} {state : MachState spec.xlen} {step : StoreStep spec}
    (ok : step.Ok state) :
    Runs spec [.store step.width step.src step.base step.offset] []
      [(step.baseVal + BitVec.ofInt spec.xlen step.offset).toNat] state
      { state with
        mem :=
          state.mem.writeNat (step.baseVal + BitVec.ofInt spec.xlen step.offset).toNat
            (spec.wBytes step.width) step.value.toNat } := by
  let next : MachState spec.xlen :=
    { state with
      mem :=
        state.mem.writeNat (step.baseVal + BitVec.ofInt spec.xlen step.offset).toNat
          (spec.wBytes step.width) step.value.toNat }
  refine
    ⟨SelTarget.Straight.cons (t := spec.target)
        (Instr.store step.width step.src step.base step.offset) [] state next next rfl ?_ rfl
        (.nil _),
      ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩, fun _ apart =>
        SelTarget.writeNat_bytes_apart _ _
          (by
            have hle := spec.wBytes_le step.width
            simp only [List.mem_singleton, TargetSpec.target_wordBytes] at apart
            rcases apart _ rfl with hlt | hge
            · exact Or.inl hlt
            · exact Or.inr (Nat.le_trans (by omega) hge)),
        rfl, fun _ _ => rfl⟩⟩
  simp only [next, execBasic, MachState.store, MachState.addr, ok.srcHeld, ok.baseHeld, storeWord,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, ok.writable, ite_true]

end Runs

/-! ## Constants -/

/-- The number whose digits in base `2^11` are `digits`, most significant first, after the digits
that make `acc`. -/
private def fromDigits11 (acc : Nat) (digits : List Nat) : Nat :=
  digits.foldl (fun acc digit => acc * 2 ^ 11 + digit) acc

/-- Leading zero digits do not change `fromDigits11`. -/
private theorem fromDigits11_dropWhile :
    ∀ digits : List Nat, fromDigits11 0 (digits.dropWhile (· == 0)) = fromDigits11 0 digits
  | [] => rfl
  | d :: ds => by
    have ih := fromDigits11_dropWhile ds
    cases h : d == 0 <;> simp_all [fromDigits11]

/-- Evaluating the `k` base-`2^11` digits of `n` after `acc` yields
`acc * 2 ^ (11 * k) + n % 2 ^ (11 * k)`. -/
private theorem fromDigits11_range (n acc : Nat) :
    ∀ k,
      fromDigits11 acc ((List.range k).reverse.map fun i => n / 2 ^ (11 * i) % 2 ^ 11) =
        acc * 2 ^ (11 * k) + n % 2 ^ (11 * k)
  | 0 => by simp [fromDigits11, Nat.mod_one]
  | k + 1 => by
    simp only [List.range_succ, List.reverse_append, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.singleton_append, List.map_cons, fromDigits11, List.foldl_cons]
    change fromDigits11 (acc * 2 ^ 11 + n / 2 ^ (11 * k) % 2 ^ 11) _ = _
    rw [fromDigits11_range n _ k, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_add,
      show 11 + 11 * k = 11 * k + 11 by omega, show 11 * (k + 1) = 11 * k + 11 by omega,
      Nat.pow_add 2 (11 * k) 11, Nat.mod_mul, Nat.mul_comm (n / _ % _), Nat.add_assoc,
      Nat.add_comm (n % _)]

/-- Shifting in the digits of `movImm` one at a time leaves the accumulated value in `dst`. -/
private theorem digits_runs {spec : TargetSpec} {dst : Reg} (w : WritableReg dst) :
    ∀ (digits : List Nat) (acc : Nat) (state : MachState spec.xlen),
      state.get dst = some (BitVec.ofNat spec.xlen acc) →
        ∃ next,
          Runs spec
              (digits.flatMap fun (digit : Nat) =>
                .slli dst dst 11 :: (if digit = 0 then [] else [.imm .addi dst dst (digit : Int)]))
              [dst] [] state next ∧
            next.get dst = some (BitVec.ofNat spec.xlen (fromDigits11 acc digits))
  | [], acc, state, holds => ⟨state, .nil state, holds⟩
  | digit :: rest, acc, state, holds => by
    have shift :
      Runs spec [.slli dst dst 11] [dst] [] state
        (state.setReg dst (BitVec.ofNat spec.xlen (acc * 2 ^ 11))) :=
      Runs.setReg (step := ⟨.slli dst dst 11, dst, BitVec.ofNat spec.xlen (acc * 2 ^ 11)⟩) rfl
        (by
          simp [execBasic, holds,
            ←
              show BitVec.ofNat spec.xlen (acc * 2 ^ 11) = BitVec.ofNat spec.xlen acc <<< 11 from
                BitVec.eq_of_toNat_eq (by simp [Nat.shiftLeft_eq])])
        w.notSp
    obtain ⟨mid, add, val⟩ :
      ∃ mid,
        Runs spec (if digit = 0 then [] else [.imm .addi dst dst (digit : Int)]) [dst] []
            (state.setReg dst (BitVec.ofNat spec.xlen (acc * 2 ^ 11))) mid ∧
          mid.get dst = some (BitVec.ofNat spec.xlen (acc * 2 ^ 11 + digit)) :=
      by
      split
      · exact ⟨_, .nil _, by simp [w.notZero, *]⟩
      · exact
          ⟨_,
            Runs.imm (step :=
              ⟨.addi, dst, dst, (digit : Int), BitVec.ofNat spec.xlen (acc * 2 ^ 11)⟩)
              ⟨by simp [w.notZero], w.notSp⟩,
            by simp [w.notZero, ImmOp.eval, BitVec.ofNat_add]⟩
    obtain ⟨next, run, final⟩ := digits_runs w rest _ _ val
    exact
      ⟨next, ((shift.append add).append run).mono (by simp) (by simp), by
        simpa [fromDigits11] using final⟩

/-- `signedOf` followed by `BitVec.ofInt` reproduces `BitVec.ofNat` on any RISC-V word width. -/
private theorem signedOf_wordOf_eq (spec : TargetSpec) (value : Nat) :
    BitVec.ofInt spec.xlen (signedOf spec.xlen (wordOf value spec.xlen)) =
      BitVec.ofNat spec.xlen value := by
  apply BitVec.eq_of_toNat_eq
  unfold signedOf wordOf
  rcases spec.xlen_eq with hx | hx
  · rw [hx]
    split <;> simp <;> omega
  · rw [hx]
    split <;> simp <;> omega

/-- Reconstructing `digits11` recovers `wordOf value spec.xlen`. -/
private theorem fromDigits11_digits11 (spec : TargetSpec) (value : Nat) :
    fromDigits11 0 (digits11 spec.nDigits (wordOf value spec.xlen)) = wordOf value spec.xlen := by
  rw [digits11, fromDigits11_dropWhile, fromDigits11_range _ 0 spec.nDigits, Nat.zero_mul,
    Nat.zero_add]
  have hlt : wordOf value spec.xlen < 2 ^ (11 * spec.nDigits) := by
    rw [spec.nDigits_eq]
    rcases spec.xlen_eq with hx | hx <;> rw [hx]
    · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
    · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  exact Nat.mod_eq_of_lt hlt

/-- `movImmWith` builds any constant modulo `2^xlen` in `dst` and writes no other register. -/
public theorem movImm_runs {spec : TargetSpec} {dst : Reg} (w : WritableReg dst) (value : Nat)
    (state : MachState spec.xlen) :
    ∃ next,
      Runs spec (movImmWith spec.xlen spec.nDigits dst value) [dst] [] state next ∧
        next.get dst = some (BitVec.ofNat spec.xlen value) := by
  have signed := signedOf_wordOf_eq spec value
  dsimp only [movImmWith]
  split
  · exact
      ⟨_,
        Runs.imm (step := ⟨.addi, dst, .zero, signedOf spec.xlen (wordOf value spec.xlen), 0⟩)
          ⟨state.get_zero, w.notSp⟩,
        by simp [w.notZero, ImmOp.eval, signed]⟩
  split
  · generalize signedOf spec.xlen (wordOf value spec.xlen) = s at signed ⊢
    have hmul : (s - low12 s) / 4096 * 4096 = s - low12 s := by
      simp only [low12]
      omega
    have upper :
      Runs spec [.lui dst ((s - low12 s) / 4096)] [dst] [] state
        (state.setReg dst (BitVec.ofInt spec.xlen (s - low12 s))) :=
      Runs.setReg (step :=
        ⟨.lui dst ((s - low12 s) / 4096), dst, BitVec.ofInt spec.xlen (s - low12 s)⟩) rfl
        (by simp [execBasic, hmul]) w.notSp
    split
    · exact ⟨_, upper.mono (by simp) (by simp), by simp_all [w.notZero]⟩
    · exact
        ⟨_,
          (upper.append
                (Runs.imm (step := ⟨.addi, dst, dst, low12 s, BitVec.ofInt spec.xlen (s - low12 s)⟩)
                  ⟨by simp [w.notZero], w.notSp⟩)).mono
            (by simp) (by simp),
          by simp [w.notZero, ImmOp.eval, ← signed, ← BitVec.ofInt_add]⟩
  · have made := fromDigits11_digits11 spec value
    split
    · rename_i hlt_out _ hnil
      rw [hnil] at made
      rcases spec.xlen_eq with hx | hx <;> rw [hx] at hlt_out made <;>
        simp_all [← made, fromDigits11, signedOf]
    · rename_i first rest digits
      rw [digits] at made
      obtain ⟨next, run, final⟩ :=
        digits_runs (spec := spec) w rest first
          (state.setReg dst (ImmOp.eval spec.xlen .addi 0 (first : Int)))
          (by simp [w.notZero, ImmOp.eval, BitVec.ofInt_natCast])
      refine
        ⟨next,
          ((Runs.imm (step := ⟨.addi, dst, .zero, (first : Int), 0⟩)
                    ⟨state.get_zero, w.notSp⟩).append
                run).mono
            (by simp) (by simp),
          ?_⟩
      rw [final,
        show fromDigits11 first rest = wordOf value spec.xlen by simpa [fromDigits11] using made]
      exact congrArg some (BitVec.eq_of_toNat_eq (by simp [wordOf]))

/-! ## Addresses and words of the frame -/

/-- A frame word reads as a `wordBytes`-byte load at its address. -/
public theorem spotValue_slot (spec : TargetSpec) (state : MachState spec.xlen) (offset : Nat) :
    spec.target.spotValue state (.slot offset) =
      (state.get .sp).bind fun sp =>
        loadWord spec.xlen state.mem spec.wordBytes (sp + BitVec.ofNat spec.xlen offset).toNat := by
  simp [SelTarget.spotValue, SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef,
    TargetSpec.target_wordBytes]

/-- Inputs to `addressFor_runs` bundle the base register, its entry word, and the nonnegative byte
offset. This is data. -/
public structure AddrReq (spec : TargetSpec) where
  /-- base address register -/
  base : Reg
  /-- address word held in `base` -/
  baseVal : BitVec spec.xlen
  /-- nonnegative byte offset added to `base` -/
  offset : Nat

/-- Outcome of running `addressForWith` for `req` from `state` to `next`. This is proof-only
evidence. -/
public structure AddrOut {spec : TargetSpec} (req : AddrReq spec)
    (state next : MachState spec.xlen) : Prop where
  /-- the addressing code runs and writes only `t4` -/
  ran :
    Runs spec (addressForWith (W := spec.W) spec.xlen spec.nDigits req.base req.offset).code [.t4]
      [] state next
  /-- the effective base register holds a word that sums with the 12-bit offset to `base + offset`
  -/
  addrHeld :
    ∃ value,
      next.get (addressForWith (W := spec.W) spec.xlen spec.nDigits req.base req.offset).base =
          some value ∧
        value +
            BitVec.ofInt spec.xlen
              (addressForWith (W := spec.W) spec.xlen spec.nDigits req.base req.offset).offset =
          req.baseVal + BitVec.ofNat spec.xlen req.offset

/-- `addressForWith` produces a base register and a 12-bit offset whose sum equals
`req.baseVal + req.offset`, writing only `t4`. -/
public theorem addressFor_runs {spec : TargetSpec} {state : MachState spec.xlen}
    (req : AddrReq spec) (notT4 : req.base ∉ [Reg.t4])
    (holds : state.get req.base = some req.baseVal) : ∃ next, AddrOut req state next := by
  by_cases hfit : req.offset < 2048
  · exact
      ⟨state,
        ⟨by simpa [addressForWith, hfit] using Runs.nil state, req.baseVal, by
          simpa [addressForWith, hfit] using holds, by simp [addressForWith, hfit]⟩⟩
  · obtain ⟨mid, run, value⟩ :=
      movImm_runs (spec := spec) (dst := .t4) ⟨by decide, by decide⟩ req.offset state
    have stepAdd :=
      Runs.reg (step := ⟨.add, .t4, req.base, .t4, req.baseVal, BitVec.ofNat spec.xlen req.offset⟩)
        ⟨(run.writes.regs req.base notT4).trans holds, value, show Reg.t4 ≠ .sp by decide⟩
    refine
      ⟨mid.setReg .t4 (req.baseVal + BitVec.ofNat spec.xlen req.offset),
        ⟨?_, req.baseVal + BitVec.ofNat spec.xlen req.offset, ?_, ?_⟩⟩
    · simpa [addressForWith, hfit, addrScratch, RegOp.eval] using
        (run.append stepAdd).mono (by simp) (by simp)
    · simp [addressForWith, hfit, addrScratch]
    · simp [addressForWith, hfit]

/-- Inputs to `loadAt_runs` bundle the width, base and destination registers, base word, byte offset,
and loaded value. This is data. -/
public structure LoadAtReq (spec : TargetSpec) where
  /-- memory width to load -/
  width : spec.W
  /-- base address register -/
  base : Reg
  /-- destination register -/
  dst : Reg
  /-- address held in `base` -/
  baseVal : BitVec spec.xlen
  /-- nonnegative byte offset from `base` -/
  offset : Nat
  /-- word loaded from memory -/
  value : BitVec spec.xlen

/-- Preconditions for `loadAt_runs` at `state`. This is proof-only evidence. -/
public structure LoadAtReq.Ready {spec : TargetSpec} (req : LoadAtReq spec)
    (state : MachState spec.xlen) : Prop where
  /-- `base` is not the address scratch register `t4` -/
  baseNotT4 : req.base ∉ [Reg.t4]
  /-- `dst` is writable -/
  dstWritable : WritableReg req.dst
  /-- `base` holds `req.baseVal` -/
  baseHeld : state.get req.base = some req.baseVal
  /-- memory holds `req.value` at `req.baseVal + req.offset` -/
  loaded :
    loadWord spec.xlen state.mem (spec.wBytes req.width)
        (req.baseVal + BitVec.ofNat spec.xlen req.offset).toNat =
      some req.value

/-- Loading `req.width` bytes at `req.base + req.offset` through `addressForWith` leaves
`req.value` in `req.dst` and writes only `t4` and `req.dst`. -/
public theorem loadAt_runs {spec : TargetSpec} {state : MachState spec.xlen} (req : LoadAtReq spec)
    (ready : req.Ready state) :
    ∃ next,
      Runs spec
          ((addressForWith (W := spec.W) spec.xlen spec.nDigits req.base req.offset).code ++
            [Instr.load req.width req.dst
                (addressForWith (W := spec.W) spec.xlen spec.nDigits req.base req.offset).base
                (addressForWith (W := spec.W) spec.xlen spec.nDigits req.base req.offset).offset])
          [.t4, req.dst] [] state next ∧
        next.get req.dst = some req.value := by
  obtain ⟨addressed, addrOut⟩ :=
    addressFor_runs ⟨req.base, req.baseVal, req.offset⟩ ready.baseNotT4 ready.baseHeld
  obtain ⟨addrVal, holds', sum⟩ := addrOut.addrHeld
  have mem : addressed.mem = state.mem := addrOut.ran.writes.mem_eq
  have loadStep :=
    Runs.load (spec := spec) (state := addressed) (step :=
      ⟨req.width, req.dst,
        (addressForWith (W := spec.W) spec.xlen spec.nDigits req.base req.offset).base,
        (addressForWith (W := spec.W) spec.xlen spec.nDigits req.base req.offset).offset,
        req.value⟩)
      (by
        simp only [MachState.load, MachState.addr, holds', Option.pure_def, Option.bind_eq_bind,
          Option.bind_some, sum, mem, ready.loaded])
      ready.dstWritable.notSp
  exact
    ⟨_, (addrOut.ran.append loadStep).mono (by simp) (by simp), by simp [ready.dstWritable.notZero]⟩

/-- Inputs to `storeAt_runs` bundle the width, base and source registers, base and source words, and
byte offset. This is data. -/
public structure StoreAtReq (spec : TargetSpec) where
  /-- memory width to store -/
  width : spec.W
  /-- base address register -/
  base : Reg
  /-- register holding the word to store -/
  src : Reg
  /-- address held in `base` -/
  baseVal : BitVec spec.xlen
  /-- word held in `src` -/
  srcVal : BitVec spec.xlen
  /-- nonnegative byte offset from `base` -/
  offset : Nat

/-- Preconditions for `storeAt_runs` at `state`. This is proof-only evidence. -/
public structure StoreAtReq.Ready {spec : TargetSpec} (req : StoreAtReq spec)
    (state : MachState spec.xlen) : Prop where
  /-- `base` is not `t4` -/
  baseNotT4 : req.base ∉ [Reg.t4]
  /-- `src` is not `t4` -/
  srcNotT4 : req.src ∉ [Reg.t4]
  /-- `base` holds `req.baseVal` -/
  baseHeld : state.get req.base = some req.baseVal
  /-- `src` holds `req.srcVal` -/
  srcHeld : state.get req.src = some req.srcVal
  /-- the target address range is writable -/
  writable :
    state.mem.writable (req.baseVal + BitVec.ofNat spec.xlen req.offset).toNat
        (spec.wBytes req.width) =
      true

/-- Storing the low `req.width` bytes of `req.src` at `req.base + req.offset` through
`addressForWith` writes only `t4` and the target word. -/
public theorem storeAt_runs {spec : TargetSpec} {state : MachState spec.xlen}
    (req : StoreAtReq spec) (ready : req.Ready state) :
    ∃ next,
      Runs spec
          ((addressForWith (W := spec.W) spec.xlen spec.nDigits req.base req.offset).code ++
            [Instr.store req.width req.src
                (addressForWith (W := spec.W) spec.xlen spec.nDigits req.base req.offset).base
                (addressForWith (W := spec.W) spec.xlen spec.nDigits req.base req.offset).offset])
          [.t4] [(req.baseVal + BitVec.ofNat spec.xlen req.offset).toNat] state next ∧
        next.mem =
          state.mem.writeNat (req.baseVal + BitVec.ofNat spec.xlen req.offset).toNat
            (spec.wBytes req.width) req.srcVal.toNat := by
  obtain ⟨addressed, addrOut⟩ :=
    addressFor_runs ⟨req.base, req.baseVal, req.offset⟩ ready.baseNotT4 ready.baseHeld
  obtain ⟨addrVal, holds', sum⟩ := addrOut.addrHeld
  have mem : addressed.mem = state.mem := addrOut.ran.writes.mem_eq
  have storeStep :=
    Runs.store (spec := spec) (state := addressed) (step :=
      ⟨req.width, req.src,
        (addressForWith (W := spec.W) spec.xlen spec.nDigits req.base req.offset).base,
        (addressForWith (W := spec.W) spec.xlen spec.nDigits req.base req.offset).offset,
        req.srcVal, addrVal⟩)
      ⟨(addrOut.ran.writes.regs req.src ready.srcNotT4).trans ready.srcHeld, holds', by
        rw [sum, mem]
        exact ready.writable⟩
  dsimp only at storeStep
  rw [sum, mem] at storeStep
  exact ⟨_, (addrOut.ran.append storeStep).mono (by simp) (by simp), rfl⟩

/-- Writing a full word and loading it back returns the same `spec.xlen`-bit word. -/
private theorem loadWord_writeNat_xlen (spec : TargetSpec) {mem : Memory} {addr : Nat}
    (writable : mem.writable addr spec.wordBytes = true) (value : BitVec spec.xlen) :
    loadWord spec.xlen (mem.writeNat addr spec.wordBytes value.toNat) spec.wordBytes addr =
      some value := by
  have read :
    (mem.writeNat addr spec.wordBytes value.toNat).readNat addr spec.wordBytes = value.toNat := by
    rw [Backend.readNat_of_bytes _ addr spec.wordBytes value.toNat fun i lt => by
        rw [SelTarget.writeNat_bytes]
        simp [lt]]
    have hpow : 2 ^ spec.xlen ≤ 256 ^ spec.wordBytes := by
      rw [spec.wordBytes_eq]
      rcases spec.xlen_eq with hx | hx <;> rw [hx] <;> decide
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le value.isLt hpow)
  have readable :=
    (SelTarget.access_of_regions (mem := mem) (mem' := mem.writeNat addr spec.wordBytes value.toNat)
        rfl addr spec.wordBytes).1
  simp [loadWord, readable, Memory.readable_of_writable writable, read]

/-- Inputs to `storeSlot_runs` bundle the frame stack base, frame size, slot offset, source register,
and stored word. This is data. -/
public structure StoreSlotReq (spec : TargetSpec) where
  /-- stack pointer at the bottom of the frame body -/
  base : BitVec spec.xlen
  /-- byte size of the writable frame body -/
  size : Nat
  /-- byte offset of the target slot from `base` -/
  offset : Nat
  /-- register holding the word to store -/
  src : Reg
  /-- word to store in the slot -/
  value : BitVec spec.xlen

/-- Preconditions for `storeSlot_runs` at `state`. This is proof-only evidence. -/
public structure StoreSlotReq.Ready {spec : TargetSpec} (req : StoreSlotReq spec)
    (state : MachState spec.xlen) : Prop where
  /-- the state lies in the frame body -/
  body : spec.target.InBody req.base req.size state
  /-- `src` is not `t4` -/
  srcNotT4 : req.src ≠ .t4
  /-- `src` holds `req.value` -/
  srcHeld : state.get req.src = some req.value
  /-- the slot fits inside the frame body -/
  fits : req.offset + spec.wordBytes ≤ req.size

/-- Storing `req.src` to a frame slot reads back `req.value` and writes only `t4` and that slot
word. -/
public theorem storeSlot_runs {spec : TargetSpec} {state : MachState spec.xlen}
    (req : StoreSlotReq spec) (ready : req.Ready state) :
    ∃ next,
      Runs spec (storeSlotWith spec.xlen spec.nDigits spec.wordWidth req.src req.offset) [.t4]
          [req.base.toNat + req.offset] state next ∧
        spec.target.spotValue next (.slot req.offset) = some req.value := by
  have noWrap : req.base.toNat + req.size < 2 ^ spec.xlen := by simpa using ready.body.noWrap
  have hfits := ready.fits
  have hwbPos := spec.wordBytes_pos
  have addr : (req.base + BitVec.ofNat spec.xlen req.offset).toNat = req.base.toNat + req.offset :=
    SelTarget.wordAt_addr req.base (offset := req.offset)
      (by simpa [TargetSpec.target] using show req.base.toNat + req.offset < 2 ^ spec.xlen by omega)
  have writable : state.mem.writable (req.base.toNat + req.offset) spec.wordBytes = true :=
    SelTarget.writable_sub ready.body.writable (by omega) (by omega)
  obtain ⟨next, run, mem⟩ :=
    storeAt_runs ⟨spec.wordWidth, .sp, req.src, req.base, req.value, req.offset⟩
      { baseNotT4 := show Reg.sp ∉ [Reg.t4] by decide
        srcNotT4 := by simpa using ready.srcNotT4
        baseHeld := ready.body.sp
        srcHeld := ready.srcHeld
        writable := by
          rw [addr, spec.wBytes_word]
          exact writable }
  refine ⟨next, ?_, ?_⟩
  · rw [← addr]
    exact run
  · rw [SelTarget.spotValue_slot_at
        ⟨run.straight.sp.trans ready.body.sp, fun _ => rfl, by
          simpa [TargetSpec.target] using
            show req.base.toNat + req.offset < 2 ^ spec.xlen by omega⟩,
      TargetSpec.target_mem, mem, addr, TargetSpec.target_wordBytes, spec.wBytes_word]
    exact loadWord_writeNat_xlen spec writable req.value

/-- Inputs to `loadSlot_runs` bundle the destination register, slot offset, and word held in the
slot. This is data. -/
public structure LoadSlotReq (spec : TargetSpec) where
  /-- destination register -/
  dst : Reg
  /-- byte offset of the frame slot from `sp` -/
  offset : Nat
  /-- word held in the frame slot -/
  value : BitVec spec.xlen

/-- Loading a frame slot into `req.dst` writes only `t4` and `req.dst` and leaves `req.value` in
`req.dst`. -/
public theorem loadSlot_runs {spec : TargetSpec} {state : MachState spec.xlen}
    (req : LoadSlotReq spec) (w : WritableReg req.dst)
    (holds : spec.target.spotValue state (.slot req.offset) = some req.value) :
    ∃ next,
      Runs spec (loadSlotWith spec.xlen spec.nDigits spec.wordWidth req.dst req.offset)
          [.t4, req.dst] [] state next ∧
        next.get req.dst = some req.value := by
  rw [spotValue_slot] at holds
  obtain ⟨sp, hsp, loaded⟩ := Option.bind_eq_some_iff.mp holds
  exact
    loadAt_runs ⟨spec.wordWidth, .sp, req.dst, sp, req.offset, req.value⟩
      { baseNotT4 := show Reg.sp ∉ [Reg.t4] by decide
        dstWritable := w
        baseHeld := hsp
        loaded := by
          rw [spec.wBytes_word]
          exact loaded }

/-! ## Moves -/

/-- A source operand paired with the word it holds at entry. This is data. -/
public structure SrcVal (spec : TargetSpec) where
  /-- source operand as a register, frame slot, or immediate -/
  src : Src
  /-- word denoted by `src` -/
  value : BitVec spec.xlen

/-- Moving a source operand into a writable register writes only `t4` and that register. -/
private theorem moveToReg_runs {spec : TargetSpec} {state : MachState spec.xlen} {dst : Reg}
    (w : WritableReg dst) {sv : SrcVal spec}
    (holds : spec.target.srcValue state sv.src = some sv.value) :
    ∃ next,
      Runs spec (moveToWith spec.xlen spec.nDigits spec.wordWidth (.reg dst) sv.src) [.t4, dst] []
          state next ∧
        next.get dst = some sv.value := by
  rcases sv with ⟨src, value⟩
  rcases src with (s | offset) | imm
  · by_cases same : dst = s
    · subst same
      exact ⟨state, by simpa [moveToWith] using Runs.nil state, holds⟩
    · exact
        ⟨_, by
          simpa [moveToWith, same] using
            (Runs.imm (step := ⟨.addi, dst, s, 0, value⟩) ⟨holds, w.notSp⟩).mono (by simp)
              (by simp),
          by simp [w.notZero, ImmOp.eval]⟩
  · exact loadSlot_runs ⟨dst, offset, value⟩ w holds
  · obtain ⟨next, run, built⟩ := movImm_runs (spec := spec) w imm state
    cases holds
    exact ⟨next, by simpa [moveToWith] using run.mono (by simp) (by simp), built⟩

/-- Bringing an operand into a register leaves its word in the chosen register and writes only
`scratch` and `t4`. -/
public theorem toReg_runs {spec : TargetSpec} {state : MachState spec.xlen} {scratch : Reg}
    (scratchOk : ScratchReg scratch) {sv : SrcVal spec}
    (holds : spec.target.srcValue state sv.src = some sv.value) :
    ∃ next,
      Runs spec (toRegWith spec.xlen spec.nDigits spec.wordWidth scratch sv.src).code [.t4, scratch]
          [] state next ∧
        next.get (toRegWith spec.xlen spec.nDigits spec.wordWidth scratch sv.src).reg =
          some sv.value := by
  have w := scratchOk.writable
  rcases sv with ⟨src, value⟩
  rcases src with (r | offset) | imm
  · exact ⟨state, .nil state, holds⟩
  · exact moveToReg_runs w (sv := ⟨.loc (.slot offset), value⟩) holds
  · cases holds
    by_cases zero : wordOf imm spec.xlen = 0
    · exact
        ⟨state, by
          simpa [toRegWith, zero] using
            (Runs.nil (spec := spec) state : Runs spec [] [.t4, scratch] [] state state),
          by
          simp only [wordOf] at zero
          simp [toRegWith, wordOf, zero, ← BitVec.toNat_inj]⟩
    · simp only [toRegWith, zero, ite_false]
      exact moveToReg_runs w (sv := ⟨.imm imm, BitVec.ofNat spec.xlen imm⟩) rfl

/-- Outcome of `moveToWith` into `dst`, tracking the modified registers before expanding into
`MoveToRuns`. This is proof-only evidence. -/
private structure MoveCoreOut (spec : TargetSpec) (base : BitVec spec.xlen) (dst : Spot) (src : Src)
    (value : BitVec spec.xlen) (state next : MachState spec.xlen) (regs : List Reg) : Prop where
  /-- the move code runs straight and writes only `regs` and `dst`'s frame word -/
  run :
    Runs spec (moveToWith spec.xlen spec.nDigits spec.wordWidth dst src) regs
      (spec.target.spotWords base dst) state next
  /-- the destination spot holds `value` -/
  valueHeld : spec.target.spotValue next dst = some value
  /-- every written register is `t4`, `dst` itself, or `t6` for a slot store -/
  regsOk : ∀ r ∈ regs, r = .t4 ∨ dst = .reg r ∨ (r = .t6 ∧ ∃ offset, dst = .slot offset)

/-- Inputs to `moveTo_core` bundle the frame stack base, frame size, destination spot, source
operand, and source value. This is data. -/
private structure MoveCoreReq (spec : TargetSpec) where
  /-- stack pointer at the bottom of the frame body -/
  base : BitVec spec.xlen
  /-- byte size of the writable frame body -/
  size : Nat
  /-- destination register or frame slot -/
  dst : Spot
  /-- source operand -/
  src : Src
  /-- word held by `src` -/
  value : BitVec spec.xlen

/-- Preconditions for `moveTo_core` at `state`. This is proof-only evidence. -/
private structure MoveCoreReq.Ready {spec : TargetSpec} (req : MoveCoreReq spec)
    (state : MachState spec.xlen) : Prop where
  /-- the state lies in the frame body -/
  body : spec.target.InBody req.base req.size state
  /-- the destination spot is legal for a move -/
  dstOk : spec.target.DstOk req.size req.dst
  /-- any scratch register used as source is `temp` or `moveScratch` -/
  srcOk :
    ∀ r,
      req.src = .loc (.reg r) →
        r ∈ spec.target.kit.conv.scratch →
        r = spec.target.kit.temp ∨ r = spec.target.kit.moveScratch
  /-- the source operand holds `req.value` -/
  holds : spec.target.srcValue state req.src = some req.value

/-- Helper proving the `MoveCoreOut` summary for moving `req.src` to `req.dst`. -/
private theorem moveTo_core {spec : TargetSpec} {state : MachState spec.xlen}
    (req : MoveCoreReq spec) (ready : req.Ready state) :
    ∃ next regs, MoveCoreOut spec req.base req.dst req.src req.value state next regs := by
  have body := ready.body
  have dstOk := ready.dstOk
  have srcOk := ready.srcOk
  have holds := ready.holds
  by_cases same : req.src = .loc req.dst
  · rw [same] at holds ⊢
    exact ⟨state, [], by cases req.dst <;> simpa [moveToWith] using Runs.nil state, holds, by simp⟩
  cases hdst : req.dst with
  | reg d =>
    rw [hdst] at dstOk
    have w : WritableReg d :=
      dstOk.elim (fun ok => ⟨(allocatable_ne ok).notZero, (allocatable_ne ok).notSp⟩)
        (fun h => by
          rw [h]
          exact ⟨show Reg.t5 ≠ .zero by decide, show Reg.t5 ≠ .sp by decide⟩)
    obtain ⟨next, run, held⟩ := moveToReg_runs w (sv := ⟨req.src, req.value⟩) holds
    exact ⟨next, [.t4, d], by simpa [SelTarget.spotWords] using run, held, by simp⟩
  | slot o =>
    rw [hdst] at dstOk same
    have hsrc :
      (toRegWith spec.xlen spec.nDigits spec.wordWidth .t6 req.src).reg ≠ .t4 ∧
        moveToWith spec.xlen spec.nDigits spec.wordWidth (.slot o) req.src =
          (toRegWith spec.xlen spec.nDigits spec.wordWidth .t6 req.src).code ++
            storeSlotWith spec.xlen spec.nDigits spec.wordWidth
              (toRegWith spec.xlen spec.nDigits spec.wordWidth .t6 req.src).reg o := by
      cases hsrcEq : req.src with
      | loc sp =>
        cases sp with
        | reg s =>
          refine ⟨fun h => ?_, rfl⟩
          subst h
          have hmem := srcOk .t4 hsrcEq (by decide : Reg.t4 ∈ [Reg.t5, .t6, .t4])
          exact absurd hmem (show ¬(Reg.t4 = .t5 ∨ Reg.t4 = .t6) by decide)
        | slot
          f =>
          have hne : o ≠ f := by
            intro heq
            subst heq
            exact same hsrcEq
          simp [moveToWith, toRegWith, scratch1, hne]
      | imm imm =>
        simp only [moveToWith, toRegWith, scratch1]
        split <;> simp
    obtain ⟨loaded, load, value'⟩ :=
      toReg_runs (spec := spec) ⟨.inr rfl⟩ (sv := ⟨req.src, req.value⟩) holds
    obtain ⟨next, store, stored⟩ :=
      storeSlot_runs
        ⟨req.base, req.size, o, (toRegWith spec.xlen spec.nDigits spec.wordWidth .t6 req.src).reg,
          req.value⟩
        { body := body.of_writes ⟨_, _, load.writes, load.straight.sp⟩
          srcNotT4 := hsrc.1
          srcHeld := value'
          fits := by simpa [SelTarget.DstOk, TargetSpec.target_wordBytes] using dstOk }
    refine ⟨next, [.t4, .t6], ?_, stored, by simp⟩
    rw [hsrc.2]
    exact (load.append store).mono (by simp) (by simp [SelTarget.spotWords])

/-- A move puts its source's word in its destination, writing only the destination, `t4`, and `t6`
for a move to memory. -/
public theorem moveTo_runs (spec : TargetSpec) : spec.target.MoveToRuns := by
  intro base size (state : MachState spec.xlen) (dst : Spot) (src : Src) value body dstOk srcOk
    holds
  obtain ⟨next, regs, out⟩ := moveTo_core ⟨base, size, dst, src, value⟩ ⟨body, dstOk, srcOk, holds⟩
  refine ⟨next, out.run.straight, out.valueHeld, regs, out.run.writes, fun r hr => ?_⟩
  rcases out.regsOk r hr with rfl | h | h
  · exact .inr (.inr (by decide : Reg.t4 ∈ [Reg.t5, .t6, .t4] ∧ Reg.t4 ≠ .t5 ∧ Reg.t4 ≠ .t6))
  · subst h
    exact .inl (List.mem_singleton_self _)
  · exact .inr (.inl h)

/-! ## Labels -/

/-- No instruction of the code is a label. -/
@[expose]
public def NoLabel {W : Type} (code : List (Instr W)) : Prop :=
  ∀ instr ∈ code, ∀ l, instr ≠ .label l

/-- The empty instruction list contains no labels. -/
@[simp]
public theorem noLabel_nil {W : Type} : NoLabel (W := W) [] := by simp [NoLabel]

/-- A cons list contains no labels iff its head is not a label and its tail contains no labels. -/
@[simp]
public theorem noLabel_cons {W : Type} (instr : Instr W) (code : List (Instr W)) :
    NoLabel (instr :: code) ↔ (∀ l, instr ≠ .label l) ∧ NoLabel code := by simp [NoLabel]

/-- An appended list contains no labels iff both halves contain no labels. -/
@[simp]
public theorem noLabel_append {W : Type} (first second : List (Instr W)) :
    NoLabel (first ++ second) ↔ NoLabel first ∧ NoLabel second := by
  simp [NoLabel, or_imp, forall_and]

/-- A flat-mapped list contains no labels iff every generated sublist contains no labels. -/
@[simp]
public theorem noLabel_flatMap {W α : Type} (items : List α) (code : α → List (Instr W)) :
    NoLabel (items.flatMap code) ↔ ∀ item ∈ items, NoLabel (code item) :=
  ⟨fun h a ha instr hi => h instr (List.mem_flatMap.mpr ⟨a, ha, hi⟩), fun h instr hi =>
    let ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hi
    h a ha instr hmem⟩

/-- A conditional instruction list contains no labels iff the selected branch contains no labels. -/
@[simp]
public theorem noLabel_ite {W : Type} (c : Prop) [Decidable c] (yes no : List (Instr W)) :
    NoLabel (if c then yes else no) ↔ (c → NoLabel yes) ∧ (¬c → NoLabel no) := by split <;> simp_all

/-- Code none of whose instructions is a label defines no label in `spec.target`. -/
public theorem NoLabel.noLabels {spec : TargetSpec} {code : List (Instr spec.W)}
    (none : NoLabel code) : spec.target.NoLabels code := by
  intro instr mem l hctl
  cases instr <;> simp [TargetSpec.target] at hctl
  exact none _ mem _ rfl

/-- Constant materialization emits no labels. -/
@[simp]
public theorem movImm_noLabel {W : Type} (xlen nDigits : Nat) (dst : Reg) (value : Nat) :
    NoLabel (movImmWith (W := W) xlen nDigits dst value) := by
  simp only [movImmWith]
  split <;> (try split) <;> (try simp) <;> (try split) <;> simp

/-- Address computation emits no labels. -/
@[simp]
public theorem addressFor_noLabel {W : Type} (xlen nDigits : Nat) (base : Reg) (offset : Nat) :
    NoLabel (addressForWith (W := W) xlen nDigits base offset).code := by
  unfold addressForWith
  split <;> simp

/-- Word movement emits no labels. -/
@[simp]
public theorem moveTo_noLabel {W : Type} (xlen nDigits : Nat) (wordWidth : W) (dst : Spot)
    (src : Src) : NoLabel (moveToWith xlen nDigits wordWidth dst src) := by
  unfold moveToWith loadSlotWith storeSlotWith
  split <;> simp

/-- A move defines no label. -/
public theorem moveTo_noLabels (spec : TargetSpec) (dst : Spot) (src : Src) :
    spec.target.NoLabels (spec.target.kit.moveTo dst src) :=
  (moveTo_noLabel spec.xlen spec.nDigits spec.wordWidth dst src).noLabels

end Millipede.RV
