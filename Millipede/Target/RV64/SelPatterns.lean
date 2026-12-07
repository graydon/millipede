module

public import Millipede.Target.RV64.SelectCorrect
public import Millipede.Backend.SelFixed

/-!
# RISC-V moves on the machine

The first part of RISC-V's `Backend.SelTarget.Patterns`: `moveTo_runs`, that a move puts its
source's word in its destination, and `moveTo_noLabels`. Selected code runs as `Runs`, built one
instruction at a time from `Runs.setReg` and `Runs.store`. `movImm_runs` builds any 64-bit
constant, `addressFor_runs` addresses a word beyond a 12-bit offset through `t4`, and
`loadSlot_runs` and `storeSlot_runs` read and write frame words; `moveTo_runs` is proved from them.
-/

@[expose] public section

namespace Millipede.RV64

open Millipede.Backend (SelTarget Spot Src wordOf loadWord_writeNat)

/-! ## The target's view of the state -/

@[simp] theorem target_regs : target.regs = MachState.get := rfl
@[simp] theorem target_mem (state : MachState) : target.mem state = state.mem := rfl
@[simp] theorem target_undef (state : MachState) (addr : Nat) : target.undef state addr = false :=
  rfl
@[simp] theorem target_world (state : MachState) : target.world state = state.world := rfl
@[simp] theorem target_exitStatus (state : MachState) :
    target.exitStatus state = state.exitStatus := rfl
@[simp] theorem target_sp : target.sp = .sp := rfl
@[simp] theorem target_fp : target.fp = .s0 := rfl
@[simp] theorem target_kit : target.kit = kit := rfl
@[simp] theorem target_exec (state : MachState) (instr : Instr) :
    target.exec state instr = execBasic state state.pc instr := rfl

namespace MachState

@[simp] theorem get_zero (state : MachState) : state.get .zero = some 0 := by simp [get]

/-- A register written reads as written, unless it is `zero`; every other reads as before. -/
@[simp] theorem get_setReg (state : MachState) (reg other : Reg) (value : BitVec 64) :
    (state.setReg reg value).get other =
      if other = reg ∧ reg ≠ .zero then some value else state.get other := by
  unfold setReg get; by_cases h : reg = .zero <;> by_cases h' : other = reg <;> simp_all

@[simp] theorem setReg_pc (state : MachState) (reg : Reg) (value : BitVec 64) :
    (state.setReg reg value).pc = state.pc := by unfold setReg; split <;> rfl
@[simp] theorem setReg_mem (state : MachState) (reg : Reg) (value : BitVec 64) :
    (state.setReg reg value).mem = state.mem := by unfold setReg; split <;> rfl
@[simp] theorem setReg_world (state : MachState) (reg : Reg) (value : BitVec 64) :
    (state.setReg reg value).world = state.world := by unfold setReg; split <;> rfl
@[simp] theorem setReg_exitStatus (state : MachState) (reg : Reg) (value : BitVec 64) :
    (state.setReg reg value).exitStatus = state.exitStatus := by unfold setReg; split <;> rfl

/-- Setting the next address of a state with a register written to the address it has changes
nothing. -/
@[simp] theorem setReg_withPc (state : MachState) (reg : Reg) (value : BitVec 64) :
    ({ regs := (state.setReg reg value).regs, pc := state.pc, mem := state.mem,
       world := state.world, exitStatus := state.exitStatus } : MachState) =
      state.setReg reg value := by
  unfold setReg; split <;> rfl

end MachState

/-! ## Runs of straight code -/

/-- Straight code on RISC-V with what it writes. -/
abbrev Runs (code : List Instr) (regs : List Reg) (words : List Nat) (state next : MachState) :
    Prop :=
  target.Runs code regs words state next

namespace Runs

theorem nil {regs : List Reg} {words : List Nat} (state : MachState) :
    Runs [] regs words state state :=
  SelTarget.Runs.nil (t := target) state

theorem append {first second : List Instr} {regs regs' : List Reg} {words words' : List Nat}
    {state middle next : MachState} (one : Runs first regs words state middle)
    (two : Runs second regs' words' middle next) :
    Runs (first ++ second) (regs ++ regs') (words ++ words') state next :=
  SelTarget.Runs.append one two

theorem mono {code : List Instr} {regs regs' : List Reg} {words words' : List Nat}
    {state next : MachState} (run : Runs code regs words state next)
    (subRegs : ∀ r ∈ regs, r ∈ regs') (subWords : ∀ w ∈ words, w ∈ words') :
    Runs code regs' words' state next :=
  SelTarget.Runs.mono run subRegs subWords

/-- A register read in a run keeps its value when the run does not write it. -/
theorem get {code : List Instr} {regs : List Reg} {words : List Nat} {state next : MachState}
    (run : Runs code regs words state next) {r : Reg} (notIn : r ∉ regs) :
    next.get r = state.get r :=
  run.writes.regs r notIn

/-- Writing a register writes it and nothing else. -/
theorem writes_setReg (state : MachState) (dst : Reg) (value : BitVec 64) :
    target.Writes [dst] [] state (state.setReg dst value) :=
  ⟨⟨fun (r : Reg) h => show (state.setReg dst value).get r = _ by
      simp [show r ≠ dst from fun e => h (e ▸ List.mem_singleton_self _)],
    fun (r : Reg) (h : (state.get r).isSome) => show ((state.setReg dst value).get r).isSome by
      simp only [MachState.get_setReg]; split <;> simp_all, by simp, by simp⟩,
    fun _ _ => by simp, by simp, fun _ _ => rfl⟩

/-- One instruction that writes `value` to a register other than `sp`. -/
theorem setReg {instr : Instr} {state : MachState} {dst : Reg} {value : BitVec 64}
    (plain : target.ctl instr = .plain)
    (exec : execBasic state state.pc instr = some (state.setReg dst value)) (notSp : dst ≠ .sp) :
    Runs [instr] [dst] [] state (state.setReg dst value) :=
  ⟨.cons _ _ _ _ _ plain exec (by simp [Ne.symm notSp]) (.nil _), writes_setReg state dst value⟩

theorem reg {state : MachState} {op : RegOp} {dst lhs rhs : Reg} {x y : BitVec 64}
    (hx : state.get lhs = some x) (hy : state.get rhs = some y) (notSp : dst ≠ .sp) :
    Runs [.reg op dst lhs rhs] [dst] [] state (state.setReg dst (op.eval x y)) :=
  setReg rfl (by simp [execBasic, hx, hy]) notSp

theorem imm {state : MachState} {op : ImmOp} {dst src : Reg} {imm : Int} {x : BitVec 64}
    (hx : state.get src = some x) (notSp : dst ≠ .sp) :
    Runs [.imm op dst src imm] [dst] [] state (state.setReg dst (op.eval x imm)) :=
  setReg rfl (by simp [execBasic, hx]) notSp

theorem load {state : MachState} {width : Flat.Width} {dst base : Reg} {offset : Int}
    {value : BitVec 64} (hload : state.load width base offset = some value) (notSp : dst ≠ .sp) :
    Runs [.load width dst base offset] [dst] [] state (state.setReg dst value) :=
  setReg rfl (by simp [execBasic, hload]) notSp

/-- A store of the low `width` bytes of `src` at `base + offset`, which writes no register and
only the word at that address. -/
theorem store {state : MachState} {width : Flat.Width} {src base : Reg} {offset : Int}
    {value at_ : BitVec 64} (hsrc : state.get src = some value) (hbase : state.get base = some at_)
    (writable : state.mem.writable (at_ + BitVec.ofInt 64 offset).toNat width.bytes = true) :
    Runs [.store width src base offset] [] [(at_ + BitVec.ofInt 64 offset).toNat] state
      { state with
        mem := (state.mem.writeNat (at_ + BitVec.ofInt 64 offset).toNat width.bytes value.toNat) } :=
    by
  have small : width.bytes ≤ 8 := by cases width <;> decide
  refine ⟨.cons _ _ _ _ _ rfl ?_ ?_ (.nil _), ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩,
    fun a apart => SelTarget.writeNat_bytes_apart _ _
      (by simp only [List.mem_singleton, forall_eq] at apart; omega), rfl,
    fun _ _ => rfl⟩⟩
  simp only [target_exec, execBasic, MachState.store, MachState.addr, hsrc, hbase, storeWord,
    Option.pure_def, Option.bind_eq_bind, Option.bind_some, writable, ite_true]
  all_goals rfl

end Runs

/-! ## Constants -/

/-- A constant whose word is 0 is the word 0. -/
theorem ofNat_eq_zero {value : Nat} (zero : wordOf value = 0) : BitVec.ofNat 64 value = 0 := by
  apply BitVec.eq_of_toNat_eq; simp only [wordOf] at zero; simp [zero]

/-- The number whose digits in base `2^11` are `digits`, the most significant first, after the
digits that make `acc`. -/
def fromDigits11 (acc : Nat) (digits : List Nat) : Nat :=
  digits.foldl (fun acc digit => acc * 2 ^ 11 + digit) acc

/-- Leading zero digits do not count. -/
theorem fromDigits11_dropWhile : ∀ digits : List Nat,
    fromDigits11 0 (digits.dropWhile (· == 0)) = fromDigits11 0 digits
  | [] => rfl
  | digit :: rest => by
    by_cases h : digit = 0
    · subst h; simpa [List.dropWhile, fromDigits11] using fromDigits11_dropWhile rest
    · have : (digit == 0) = false := by simp [h]
      simp [List.dropWhile, this]

/-- Shifting in the digits of `movImm` one at a time, `slli` then `addi` for a nonzero digit,
leaves the number they make after `acc`. -/
theorem digits_runs {dst : Reg} (notZero : dst ≠ .zero) (notSp : dst ≠ .sp) :
    ∀ (digits : List Nat) (acc : Nat) (state : MachState),
      state.get dst = some (BitVec.ofNat 64 acc) →
      ∃ next, Runs (digits.flatMap fun (digit : Nat) => .slli dst dst 11 ::
          (if digit = 0 then [] else [.imm .addi dst dst (digit : Int)])) [dst] [] state next ∧
        next.get dst = some (BitVec.ofNat 64 (fromDigits11 acc digits))
  | [], acc, state, holds => ⟨state, .nil state, holds⟩
  | digit :: rest, acc, state, holds => by
    -- shift, add the digit when it is not zero, then the rest
    have shift : Runs [.slli dst dst 11] [dst] [] state
        (state.setReg dst (BitVec.ofNat 64 acc <<< 11)) :=
      Runs.setReg rfl (by simp [execBasic, holds]) notSp
    have shifted : (state.setReg dst (BitVec.ofNat 64 acc <<< 11)).get dst =
        some (BitVec.ofNat 64 (acc * 2 ^ 11)) := by
      simp [notZero]; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
    obtain ⟨middle, add, value⟩ : ∃ middle, Runs ((if digit = 0 then [] else
        [.imm .addi dst dst (digit : Int)])) [dst] [] (state.setReg dst (BitVec.ofNat 64 acc <<< 11))
        middle ∧ middle.get dst = some (BitVec.ofNat 64 (acc * 2 ^ 11 + digit)) := by
      split
      · exact ⟨_, .nil _, by simp [*]⟩
      · refine ⟨_, Runs.imm (op := .addi) (imm := (digit : Int)) shifted notSp, ?_⟩
        simp [notZero, ImmOp.eval]; apply BitVec.eq_of_toNat_eq; simp
    obtain ⟨next, run, final⟩ := digits_runs notZero notSp rest _ middle value
    exact ⟨next, ((shift.append add).append run).mono (by simp) (by simp), by
      simpa [fromDigits11] using final⟩

/-- **`movImm` builds any constant**: it leaves `value` modulo `2^64` in its register, writing no
other. It takes one `addi` for a small constant, `lui` and `addi` for one of 32 bits, and otherwise
shifts in its digits in base `2^11`. -/
theorem movImm_runs {dst : Reg} (notZero : dst ≠ .zero) (notSp : dst ≠ .sp) (value : Nat)
    (state : MachState) :
    ∃ next, Runs (movImm dst value) [dst] [] state next ∧
      next.get dst = some (BitVec.ofNat 64 value) := by
  -- a word read as signed and sign-extended back is the word
  have signed : BitVec.ofInt 64 (signedOf (wordOf value)) = BitVec.ofNat 64 value := by
    apply BitVec.eq_of_toNat_eq
    by_cases small : value % 2 ^ 64 < 2 ^ 63 <;> simp [signedOf, wordOf, small] <;> omega
  dsimp only [movImm]
  split
  · exact ⟨_, Runs.imm (op := .addi) (state.get_zero) notSp, by simp [notZero, ImmOp.eval, signed]⟩
  split
  · -- `lui` the high part, a multiple of 4096, then `addi` the low 12 bits
    generalize signedOf (wordOf value) = s at signed ⊢
    have exact : (s - low12 s) / 4096 * 4096 = s - low12 s := by simp only [low12]; omega
    have upper : Runs [.lui dst ((s - low12 s) / 4096)] [dst] [] state
        (state.setReg dst (BitVec.ofInt 64 (s - low12 s))) :=
      Runs.setReg rfl (by simp [execBasic, exact]) notSp
    split
    · exact ⟨_, upper.mono (by simp) (by simp), by simp_all⟩
    · refine ⟨_, (upper.append (Runs.imm (op := .addi) (imm := low12 s)
        (x := BitVec.ofInt 64 (s - low12 s)) (by simp [notZero]) notSp)).mono (by simp) (by simp), ?_⟩
      simp [notZero, ImmOp.eval, ← signed, ← BitVec.ofInt_add]
  · -- the digits, the first from `zero`
    have made : fromDigits11 0 (digits11 (wordOf value)) = wordOf value := by
      have : wordOf value < 2 ^ 64 := Nat.mod_lt _ (by decide)
      rw [digits11, fromDigits11_dropWhile]
      simp [fromDigits11, List.range_succ]
      omega
    split
    · -- no digits, which a word outside 12 bits has
      rename_i outside _ none
      simp only [none, fromDigits11, List.foldl_nil] at made
      simp [← made, signedOf] at outside
    · rename_i first rest digits
      obtain ⟨next, run, final⟩ := digits_runs notZero notSp rest first _
        (by simp [notZero, ImmOp.eval] : (state.setReg dst (ImmOp.eval .addi 0 (first : Int))).get dst = _)
      refine ⟨next, ((Runs.imm (op := .addi) (imm := (first : Int)) (state.get_zero) notSp).append
        run).mono (by simp) (by simp), ?_⟩
      rw [digits] at made
      rw [final, show fromDigits11 first rest = wordOf value by simpa [fromDigits11] using made]
      apply congrArg some; apply BitVec.eq_of_toNat_eq; simp [wordOf]

/-! ## Addresses and words of the frame -/

/-- A frame word reads as an eight-byte load at its address. -/
theorem spotValue_slot (state : MachState) (offset : Nat) :
    target.spotValue state (.slot offset) = (state.get .sp).bind fun sp =>
      loadWord 64 state.mem 8 (sp + BitVec.ofNat 64 offset).toNat := by
  simp [SelTarget.spotValue, SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef]

/-- **A base register and an offset address `base + offset`**: the code `addressFor` gives leaves
a base register and a 12-bit offset that add up to it, writing only `t4`. -/
theorem addressFor_runs {state : MachState} {base : Reg} {at_ : BitVec 64} (notT4 : base ∉ [Reg.t4])
    (holds : state.get base = some at_) (offset : Nat) :
    ∃ next, Runs (addressFor base offset).code [.t4] [] state next ∧
      ∃ value, next.get (addressFor base offset).base = some value ∧
        value + BitVec.ofInt 64 (addressFor base offset).offset = at_ + BitVec.ofNat 64 offset := by
  unfold addressFor
  split
  · exact ⟨state, .nil state, at_, holds, by simp⟩
  · obtain ⟨built, run, value⟩ := movImm_runs (dst := .t4) (by decide) (by decide) offset state
    refine ⟨_, (run.append (Runs.reg (op := .add) (dst := .t4) ((run.get notT4).trans holds) value
      (by decide))).mono (by simp) (by simp), at_ + BitVec.ofNat 64 offset,
      by simp [addrScratch, RegOp.eval], by simp⟩

/-- A load of `width` bytes at `base + offset` into `dst`, through `addressFor`. -/
theorem loadAt_runs {state : MachState} {base dst : Reg} {at_ value : BitVec 64} {width : Flat.Width}
    (notT4 : base ∉ [Reg.t4]) (notZero : dst ≠ .zero) (notSp : dst ≠ .sp)
    (holds : state.get base = some at_) (offset : Nat)
    (loaded : loadWord 64 state.mem width.bytes (at_ + BitVec.ofNat 64 offset).toNat = some value) :
    ∃ next, Runs ((addressFor base offset).code ++ [.load width dst (addressFor base offset).base
        (addressFor base offset).offset]) [.t4, dst] [] state next ∧ next.get dst = some value := by
  obtain ⟨addressed, run, at', holds', sum⟩ := addressFor_runs notT4 holds offset
  have mem : addressed.mem = state.mem := run.writes.mem_eq
  have load := Runs.load (width := width) (dst := dst) (state := addressed) (value := value)
    (base := (addressFor base offset).base) (offset := (addressFor base offset).offset)
    (by simp only [MachState.load, MachState.addr, holds', Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, sum, mem, loaded]) notSp
  exact ⟨_, (run.append load).mono (by simp) (by simp), by simp [notZero]⟩

/-- A store of the low `width` bytes of `src` at `base + offset`, through `addressFor`. -/
theorem storeAt_runs {state : MachState} {base src : Reg} {at_ value : BitVec 64}
    {width : Flat.Width} (notT4 : base ∉ [Reg.t4]) (srcNotT4 : src ∉ [Reg.t4])
    (holds : state.get base = some at_) (holdsSrc : state.get src = some value) (offset : Nat)
    (writable : state.mem.writable (at_ + BitVec.ofNat 64 offset).toNat width.bytes = true) :
    ∃ next, Runs ((addressFor base offset).code ++ [.store width src (addressFor base offset).base
        (addressFor base offset).offset]) [.t4] [(at_ + BitVec.ofNat 64 offset).toNat] state next ∧
      next.mem = state.mem.writeNat (at_ + BitVec.ofNat 64 offset).toNat width.bytes value.toNat := by
  obtain ⟨addressed, run, at', holds', sum⟩ := addressFor_runs notT4 holds offset
  have mem : addressed.mem = state.mem := run.writes.mem_eq
  have store := Runs.store (width := width) (state := addressed) (offset := (addressFor base offset).offset)
    ((run.get srcNotT4).trans holdsSrc) holds' (by rw [sum, mem]; exact writable)
  rw [sum, mem] at store
  exact ⟨_, (run.append store).mono (by simp) (by simp), rfl⟩

/-- **A store to a frame word** reads back from it, writing only `t4` and that word. -/
theorem storeSlot_runs {state : MachState} {base : BitVec 64} {size offset : Nat} {src : Reg}
    {value : BitVec 64} (body : target.InBody base size state) (notT4 : src ≠ .t4)
    (holds : state.get src = some value) (fits : offset + 8 ≤ size) :
    ∃ next, Runs (storeSlot src offset) [.t4] [base.toNat + offset] state next ∧
      target.spotValue next (.slot offset) = some value := by
  have sp : state.get .sp = some base := body.sp
  have addr := SelTarget.wordAt_addr base (offset := offset) (by have := body.noWrap; omega)
  have writable : state.mem.writable (base.toNat + offset) 8 = true :=
    SelTarget.writable_sub body.writable (by omega) (by omega)
  obtain ⟨next, run, mem⟩ := storeAt_runs (width := .w8) (by decide) (by simpa using notT4)
    sp holds offset (by rw [addr]; exact writable)
  rw [addr] at run mem
  refine ⟨next, run, ?_⟩
  have spKept : next.get .sp = state.get .sp := run.straight.sp
  rw [spotValue_slot, spKept, sp, Option.bind_some, addr, mem]
  exact loadWord_writeNat writable value

/-- **A load from a frame word** into `dst`, writing only `t4` and `dst`. -/
theorem loadSlot_runs {state : MachState} {dst : Reg} {offset : Nat} {value : BitVec 64}
    (notZero : dst ≠ .zero) (notSp : dst ≠ .sp)
    (holds : target.spotValue state (.slot offset) = some value) :
    ∃ next, Runs (loadSlot dst offset) [.t4, dst] [] state next ∧ next.get dst = some value := by
  rw [spotValue_slot] at holds
  obtain ⟨sp, hsp, loaded⟩ := Option.bind_eq_some_iff.mp holds
  exact loadAt_runs (width := .w8) (by decide) notZero notSp hsp offset loaded

/-! ## Moves -/

/-- **An operand comes into a register**: its own, `zero` for the constant 0, or `scratch`, loaded
or built there, writing only `scratch` and `t4`. -/
theorem toReg_runs {state : MachState} {scratch : Reg} (scratchOk : scratch = .t5 ∨ scratch = .t6)
    {src : Src} {value : BitVec 64} (holds : target.srcValue state src = some value) :
    ∃ next, Runs (toReg scratch src).code [.t4, scratch] [] state next ∧
      next.get (toReg scratch src).reg = some value := by
  obtain ⟨notZero, notSp⟩ : scratch ≠ .zero ∧ scratch ≠ .sp := by
    rcases scratchOk with rfl | rfl <;> decide
  rcases src with (r | o) | v
  · exact ⟨state, .nil state, holds⟩
  · obtain ⟨next, run, loaded⟩ := loadSlot_runs notZero notSp holds
    exact ⟨next, by simpa [toReg, moveTo] using run, by simpa [toReg] using loaded⟩
  · cases holds
    by_cases zero : wordOf v = 0
    · refine ⟨state, by simpa [toReg, zero] using (.nil state : Runs [] [.t4, scratch] [] state state),
        by simpa [toReg, zero] using (ofNat_eq_zero zero).symm⟩
    · obtain ⟨next, run, built⟩ := movImm_runs notZero notSp v state
      have run := run.mono (regs' := [.t4, scratch]) (words' := []) (by simp) (fun _ h => h)
      exact ⟨next, by simpa [toReg, zero, moveTo] using run, by simpa [toReg, zero] using built⟩

/-- **A move runs**: it puts its source's word in its destination, writing nothing but the
destination, `t4` and, for a move to memory, `t6`. The cases are the forms of `moveTo`. -/
theorem moveTo_runs : target.MoveToRuns := by
  intro base size (state : MachState) (dst : Spot) (src : Src) value body dstOk srcOk holds
  -- a run of `moveTo` that writes only these registers is a move
  suffices ∃ next regs, Runs (moveTo dst src) regs (target.spotWords base dst) state next ∧
      target.spotValue next dst = some value ∧
      ∀ r ∈ regs, r = .t4 ∨ dst = .reg r ∨ (r = .t6 ∧ ∃ offset, dst = .slot offset) by
    obtain ⟨next, regs, run, holds, which⟩ := this
    refine ⟨next, run.straight, holds, regs, run.writes, fun r hr => ?_⟩
    rcases which r hr with rfl | h | h
    · exact .inr (.inr (show Reg.t4 ∈ [Reg.t5, .t6, .t4] ∧ Reg.t4 ≠ .t5 ∧ Reg.t4 ≠ .t6 by decide))
    · subst h; exact .inl (List.mem_singleton_self _)
    · exact .inr (.inl h)
  cases dst with
  | reg d =>
    have ok : d ∈ regConv.allocatable ∨ d = .t5 := dstOk
    obtain ⟨notZero, notSp⟩ : d ≠ .zero ∧ d ≠ .sp := by cases d <;> revert ok <;> decide
    rcases src with (s | o) | v
    · -- from a register: nothing, or `addi d, s, 0`
      have holds : state.get s = some value := holds
      by_cases same : d = s
      · subst same
        have run : Runs [] [] [] state state := .nil state
        exact ⟨state, [], by simpa [moveTo, SelTarget.spotWords] using run, holds, by simp⟩
      · have run := Runs.imm (op := .addi) (imm := 0) holds notSp
        exact ⟨_, [d], by simpa [moveTo, same, SelTarget.spotWords] using run,
          by simp [SelTarget.spotValue, notZero, ImmOp.eval], by simp⟩
    · -- from a frame word
      obtain ⟨next, run, loaded⟩ := loadSlot_runs notZero notSp holds
      exact ⟨next, [.t4, d], by simpa [moveTo, SelTarget.spotWords] using run, loaded, by simp⟩
    · -- a constant
      obtain ⟨next, run, built⟩ := movImm_runs notZero notSp v state
      cases holds
      exact ⟨next, [d], by simpa [moveTo, SelTarget.spotWords] using run, built, by simp⟩
  | slot o =>
    have fits : o + 8 ≤ size := dstOk
    by_cases same : src = .loc (.slot o)
    · subst same
      have run : Runs [] [] [base.toNat + o] state state := .nil state
      exact ⟨state, [], by simpa [moveTo, SelTarget.spotWords] using run, holds, by simp⟩
    -- any other source into `t6`, or its own register or `zero`, which is not `t4`, then stored
    have notT4 : (toReg .t6 src).reg ≠ .t4 := by
      rcases src with (s | f) | v
      · rintro (rfl : s = .t4)
        exact absurd (srcOk .t4 rfl (show Reg.t4 ∈ [Reg.t5, .t6, .t4] by decide))
          (show ¬(Reg.t4 = .t5 ∨ Reg.t4 = .t6) by decide)
      · simp [toReg]
      · simp only [toReg]; split <;> simp
    have code : moveTo (.slot o) src = (toReg .t6 src).code ++ storeSlot (toReg .t6 src).reg o := by
      rcases src with (s | f) | v
      · simp [moveTo, toReg]
      · simp [moveTo, toReg, scratch1, show o ≠ f by rintro rfl; exact same rfl]
      · simp only [moveTo, toReg, scratch1]; split <;> simp
    obtain ⟨loaded, load, value'⟩ := toReg_runs (.inr rfl) holds
    obtain ⟨next, store, stored⟩ := storeSlot_runs (body.of_writes load.writes load.straight.sp)
      notT4 value' fits
    have run := (load.append store).mono (regs' := [.t4, .t6]) (words' := [base.toNat + o])
      (by simp) (by simp)
    exact ⟨next, [.t4, .t6], by rw [code]; exact run, stored, by simp⟩

/-! ## Labels -/

/-- No instruction of the code is a label. -/
def NoLabel (code : List Instr) : Prop := ∀ instr ∈ code, ∀ l, instr ≠ .label l

@[simp] theorem noLabel_nil : NoLabel [] := by simp [NoLabel]
@[simp] theorem noLabel_cons (instr : Instr) (code : List Instr) :
    NoLabel (instr :: code) ↔ (∀ l, instr ≠ .label l) ∧ NoLabel code := by simp [NoLabel]
@[simp] theorem noLabel_append (first second : List Instr) :
    NoLabel (first ++ second) ↔ NoLabel first ∧ NoLabel second := by
  simp [NoLabel, or_imp, forall_and]
@[simp] theorem noLabel_flatMap {α : Type} (items : List α) (code : α → List Instr) :
    NoLabel (items.flatMap code) ↔ ∀ item ∈ items, NoLabel (code item) := by
  simp only [NoLabel, List.mem_flatMap]; grind
@[simp] theorem noLabel_ite (c : Prop) [Decidable c] (yes no : List Instr) :
    NoLabel (if c then yes else no) ↔ (c → NoLabel yes) ∧ (¬ c → NoLabel no) := by
  split <;> simp_all

/-- Code none of whose instructions is a label defines no label. -/
theorem NoLabel.noLabels {code : List Instr} (none : NoLabel code) : target.NoLabels code := by
  intro instr mem l hctl
  cases instr <;> simp [target] at hctl
  exact none _ mem _ rfl

@[simp] theorem movImm_noLabel (dst : Reg) (value : Nat) : NoLabel (movImm dst value) := by
  simp only [movImm]; split <;> (try split) <;> (try simp) <;> (try split) <;> simp

@[simp] theorem addressFor_noLabel (base : Reg) (offset : Nat) :
    NoLabel (addressFor base offset).code := by
  unfold addressFor; split <;> simp

@[simp] theorem moveTo_noLabel (dst : Spot) (src : Src) : NoLabel (moveTo dst src) := by
  unfold moveTo loadSlot storeSlot; split <;> simp

/-- **A move defines no label.** -/
theorem moveTo_noLabels (dst : Spot) (src : Src) : target.NoLabels (target.kit.moveTo dst src) :=
  (moveTo_noLabel dst src).noLabels

end Millipede.RV64
