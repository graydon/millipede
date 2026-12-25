module

public import Millipede.Target.RV32.Target
public import Millipede.Backend.SelFixed

/-!
# RISC-V 32 moves on the machine

The first part of RISC-V 32's `Backend.SelTarget.Patterns`: `moveTo_runs`, that a move puts its
source's word in its destination, and `moveTo_noLabels`. Selected code runs as `Runs`, built one
instruction at a time from `Runs.setReg` and `Runs.store`. `movImm_runs` builds any 32-bit
constant, `addressFor_runs` addresses a word beyond a 12-bit offset through `t4`, and
`loadSlot_runs` and `storeSlot_runs` read and write frame words; `moveTo_runs` is proved from them.
-/

namespace Millipede.RV32

open Millipede.Backend (SelTarget Spot Src)

/-! ## The target's view of the state -/

@[simp]
public theorem target_regs : target.regs = MachState.get :=
  rfl

@[simp]
public theorem target_mem (state : MachState) : target.mem state = state.mem :=
  rfl

@[simp]
public theorem target_undef (state : MachState) (addr : Nat) : target.undef state addr = false :=
  rfl

@[simp]
public theorem target_world (state : MachState) : target.world state = state.world :=
  rfl

@[simp]
public theorem target_exitStatus (state : MachState) : target.exitStatus state = state.exitStatus :=
  rfl

@[simp]
public theorem target_sp : target.sp = .sp :=
  rfl

@[simp]
public theorem target_fp : target.fp = .s0 :=
  rfl

@[simp]
public theorem target_kit : target.kit = kit :=
  rfl

@[simp]
public theorem target_exec (state : MachState) (instr : Instr) :
    target.exec state instr = execBasic state state.pc instr :=
  rfl

namespace MachState

@[simp]
public theorem get_zero (state : MachState) : state.get .zero = some 0 :=
  rfl

/-- A register written reads as written, unless it is `zero`; every other reads as before. -/
@[simp]
public theorem get_setReg (state : MachState) (reg other : Reg) (value : BitVec 32) :
    (state.setReg reg value).get other =
      if other = reg ∧ reg ≠ .zero then some value else state.get other := by
  unfold setReg get; by_cases h : reg = .zero <;> by_cases h' : other = reg <;> simp_all

@[simp]
public theorem setReg_pc (state : MachState) (reg : Reg) (value : BitVec 32) :
    (state.setReg reg value).pc = state.pc := by
  unfold setReg; split <;> rfl

@[simp]
public theorem setReg_mem (state : MachState) (reg : Reg) (value : BitVec 32) :
    (state.setReg reg value).mem = state.mem := by
  unfold setReg; split <;> rfl

@[simp]
public theorem setReg_world (state : MachState) (reg : Reg) (value : BitVec 32) :
    (state.setReg reg value).world = state.world := by
  unfold setReg; split <;> rfl

@[simp]
public theorem setReg_exitStatus (state : MachState) (reg : Reg) (value : BitVec 32) :
    (state.setReg reg value).exitStatus = state.exitStatus := by
  unfold setReg; split <;> rfl

/-- Setting the next address of a state with a register written to the address it has changes
nothing. -/
@[simp]
public theorem setReg_withPc (state : MachState) (reg : Reg) (value : BitVec 32) :
    ({ regs := (state.setReg reg value).regs, pc := state.pc, mem := state.mem,
       world := state.world, exitStatus := state.exitStatus } :
        MachState) =
      state.setReg reg value := by
  unfold setReg; split <;> rfl

end MachState

/-- An allocatable register is neither `zero`, `sp` nor any scratch register. -/
public theorem allocatable_ne {r : Reg} (h : r ∈ regConv.allocatable) :
    r ≠ .zero ∧ r ≠ .sp ∧ r ∉ regConv.scratch := by
  simpa [and_assoc] using
    List.all_eq_true.mp
      (by decide :
        regConv.allocatable.all (fun r => r != .zero && r != .sp && !regConv.scratch.contains r) =
          true)
      r h

/-! ## Runs of straight code -/

/-- Straight code on RISC-V 32 with what it writes. -/
public abbrev Runs (code : List Instr) (regs : List Reg) (words : List Nat) (state next : MachState) :
    Prop :=
  target.Runs code regs words state next

namespace Runs

public theorem nil {regs : List Reg} {words : List Nat} (state : MachState) :
    Runs [] regs words state state :=
  SelTarget.Runs.nil (t := target) state

public theorem append {first second : List Instr} {regs regs' : List Reg} {words words' : List Nat}
    {state middle next : MachState} (one : Runs first regs words state middle)
    (two : Runs second regs' words' middle next) :
    Runs (first ++ second) (regs ++ regs') (words ++ words') state next :=
  SelTarget.Runs.append one two

public theorem mono {code : List Instr} {regs regs' : List Reg} {words words' : List Nat}
    {state next : MachState} (run : Runs code regs words state next)
    (subRegs : ∀ r ∈ regs, r ∈ regs') (subWords : ∀ w ∈ words, w ∈ words') :
    Runs code regs' words' state next :=
  SelTarget.Runs.mono run subRegs subWords

/-- A register read in a run keeps its value when the run does not write it. -/
public theorem get {code : List Instr} {regs : List Reg} {words : List Nat} {state next : MachState}
    (run : Runs code regs words state next) {r : Reg} (notIn : r ∉ regs) :
    next.get r = state.get r :=
  run.writes.regs r notIn

/-- Writing a register writes it and nothing else. -/
public theorem writes_setReg (state : MachState) (dst : Reg) (value : BitVec 32) :
    target.Writes [dst] [] state (state.setReg dst value) :=
  ⟨⟨fun (r : Reg) h => by
      simp [MachState.get_setReg, show r ≠ dst from fun e => h (e ▸ List.mem_singleton_self _)],
      fun (r : Reg) h => by
      simp only [MachState.get_setReg]; split <;> simp_all, by simp, by simp⟩,
    fun _ _ => by simp, by simp, fun _ _ => rfl⟩

/-- One instruction that writes `value` to a register other than `sp`. -/
public theorem setReg {instr : Instr} {state : MachState} {dst : Reg} {value : BitVec 32}
    (plain : target.ctl instr = .plain)
    (exec : execBasic state state.pc instr = some (state.setReg dst value)) (notSp : dst ≠ .sp) :
    Runs [instr] [dst] [] state (state.setReg dst value) :=
  ⟨.cons _ _ _ _ _ plain exec (by simp [Ne.symm notSp]) (.nil _), writes_setReg state dst value⟩

public theorem reg {state : MachState} {op : RegOp} {dst lhs rhs : Reg} {x y : BitVec 32}
    (hx : state.get lhs = some x) (hy : state.get rhs = some y) (notSp : dst ≠ .sp) :
    Runs [.reg op dst lhs rhs] [dst] [] state (state.setReg dst (op.eval x y)) :=
  setReg rfl (by simp [execBasic, hx, hy]) notSp

/-- An immediate operation sets its destination, whatever the next address is. -/
public theorem execBasic_imm {state : MachState} {op : ImmOp} {dst src : Reg} {imm : Int} {x : BitVec 32}
    (hx : state.get src = some x) :
    execBasic state state.pc (.imm op dst src imm) = some (state.setReg dst (op.eval x imm)) := by
  simp [execBasic, hx]

public theorem imm {state : MachState} {op : ImmOp} {dst src : Reg} {imm : Int} {x : BitVec 32}
    (hx : state.get src = some x) (notSp : dst ≠ .sp) :
    Runs [.imm op dst src imm] [dst] [] state (state.setReg dst (op.eval x imm)) :=
  setReg rfl (execBasic_imm hx) notSp

public theorem load {state : MachState} {width : MemWidth} {dst base : Reg} {offset : Int}
    {value : BitVec 32} (hload : state.load width base offset = some value) (notSp : dst ≠ .sp) :
    Runs [.load width dst base offset] [dst] [] state (state.setReg dst value) :=
  setReg rfl (by simp [execBasic, hload]) notSp

/-- A store of the low `width` bytes of `src` at `base + offset`, which writes no register and
only the word at that address. -/
public theorem store {state : MachState} {width : MemWidth} {src base : Reg} {offset : Int}
    {value at_ : BitVec 32} (hsrc : state.get src = some value) (hbase : state.get base = some at_)
    (writable : state.mem.writable (at_ + BitVec.ofInt 32 offset).toNat width.bytes = true) :
    Runs [.store width src base offset] [] [(at_ + BitVec.ofInt 32 offset).toNat] state
      { state with
        mem :=
          (state.mem.writeNat (at_ + BitVec.ofInt 32 offset).toNat width.bytes value.toNat) } := by
  refine
    ⟨.cons _ _ _ _ _ rfl ?_ (by rfl) (.nil _),
      ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩, fun _ apart =>
        SelTarget.writeNat_bytes_apart _ _
          (by cases width <;> simp [MemWidth.bytes] at apart ⊢ <;> omega),
        rfl, fun _ _ => rfl⟩⟩
  simp only [execBasic, MachState.store, MachState.addr, hsrc, hbase, storeWord, Option.pure_def,
    Option.bind_eq_bind, Option.bind_some, writable, ite_true]

end Runs

/-! ## Constants -/

/-- The number whose digits in base `2^11` are `digits`, the most significant first, after the
digits that make `acc`. -/
private def fromDigits11 (acc : Nat) (digits : List Nat) : Nat :=
  digits.foldl (fun acc digit => acc * 2 ^ 11 + digit) acc

/-- Leading zero digits do not count. -/
private theorem fromDigits11_dropWhile :
    ∀ digits : List Nat, fromDigits11 0 (digits.dropWhile (· == 0)) = fromDigits11 0 digits
  | [] => rfl
  | d :: ds => by
    have := fromDigits11_dropWhile ds; cases h : d == 0 <;> simp_all [fromDigits11]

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

/-- Shifting in the digits of `movImm` one at a time, `slli` then `addi` for a nonzero digit,
leaves the number they make after `acc`. -/
private theorem digits_runs {dst : Reg} (notZero : dst ≠ .zero) (notSp : dst ≠ .sp) :
    ∀ (digits : List Nat) (acc : Nat) (state : MachState),
      state.get dst = some (BitVec.ofNat 32 acc) →
        ∃ next,
          Runs
              (digits.flatMap fun (digit : Nat) =>
                .slli dst dst 11 :: (if digit = 0 then [] else [.imm .addi dst dst (digit : Int)]))
              [dst] [] state next ∧
            next.get dst = some (BitVec.ofNat 32 (fromDigits11 acc digits))
  | [], acc, state, holds => ⟨state, .nil state, holds⟩
  | digit :: rest, acc, state, holds => by
    have shift :
      Runs [.slli dst dst 11] [dst] [] state (state.setReg dst (BitVec.ofNat 32 (acc * 2 ^ 11))) :=
      Runs.setReg rfl
        (by
          simp [execBasic, holds,
            ←
              show BitVec.ofNat 32 (acc * 2 ^ 11) = BitVec.ofNat 32 acc <<< 11 from
                BitVec.eq_of_toNat_eq (by simp [Nat.shiftLeft_eq])])
        notSp
    obtain ⟨mid, add, val⟩ :
      ∃ mid,
        Runs (if digit = 0 then [] else [.imm .addi dst dst (digit : Int)]) [dst] []
            (state.setReg dst (BitVec.ofNat 32 (acc * 2 ^ 11))) mid ∧
          mid.get dst = some (BitVec.ofNat 32 (acc * 2 ^ 11 + digit)) :=
      by
      split <;>
        first
        | exact ⟨_, .nil _, by simp [*]⟩
        |
          exact
            ⟨_, Runs.imm (x := BitVec.ofNat 32 (acc * 2 ^ 11)) (by simp [notZero]) notSp, by
              simp [notZero, ImmOp.eval, BitVec.ofNat_add]⟩
    obtain ⟨next, run, final⟩ := digits_runs notZero notSp rest _ _ val
    exact
      ⟨next, ((shift.append add).append run).mono (by simp) (by simp), by
        simpa [fromDigits11] using final⟩

/-- **`movImm` builds any constant**: it leaves `value` modulo `2^32` in its register, writing no
other. It takes one `addi` for a small constant, `lui` and `addi` for one below `2^31 - 2048`,
and otherwise shifts in its digits in base `2^11`. -/
public theorem movImm_runs {dst : Reg} (notZero : dst ≠ .zero) (notSp : dst ≠ .sp) (value : Nat)
    (state : MachState) :
    ∃ next,
      Runs (movImm dst value) [dst] [] state next ∧
        next.get dst = some (BitVec.ofNat 32 value) := by
  have signed : BitVec.ofInt 32 (signedOf (wordOf32 value)) = BitVec.ofNat 32 value := by
    apply BitVec.eq_of_toNat_eq; unfold signedOf wordOf32 Backend.wordOf; split <;> simp <;> omega
  dsimp only [movImm]; split
  · exact ⟨_, Runs.imm (op := .addi) state.get_zero notSp, by simp [notZero, ImmOp.eval, signed]⟩
  split
  · generalize signedOf (wordOf32 value) = s at signed ⊢
    have upper :
      Runs [.lui dst ((s - low12 s) / 4096)] [dst] [] state
        (state.setReg dst (BitVec.ofInt 32 (s - low12 s))) :=
      Runs.setReg rfl
        (by
          simp [execBasic,
            show (s - low12 s) / 4096 * 4096 = s - low12 s by
                simp only [low12]; omega])
        notSp
    split
    · exact ⟨_, upper.mono (by simp) (by simp), by simp_all⟩
    · exact
        ⟨_,
          (upper.append
                (Runs.imm (imm := low12 s) (x := BitVec.ofInt 32 (s - low12 s)) (by simp [notZero])
                  notSp)).mono
            (by simp) (by simp),
          by simp [notZero, ImmOp.eval, ← signed, ← BitVec.ofInt_add]⟩
  · have made : fromDigits11 0 (digits11 (wordOf32 value)) = wordOf32 value := by
      rw [digits11, fromDigits11_dropWhile, fromDigits11_range _ 0 3, Nat.zero_mul, Nat.zero_add]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
    split
    · rename_i out _ h; rw [h] at made; simp [← made, fromDigits11, signedOf] at out
    · rename_i first rest digits; rw [digits] at made
      obtain ⟨next, run, final⟩ :=
        digits_runs notZero notSp rest first (state.setReg dst (ImmOp.eval .addi 0 (first : Int)))
          (by simp [notZero, ImmOp.eval, BitVec.ofInt_natCast])
      refine
        ⟨next,
          ((Runs.imm (op := .addi) (imm := (first : Int)) state.get_zero notSp).append run).mono
            (by simp) (by simp),
          ?_⟩
      rw [final, show fromDigits11 first rest = wordOf32 value by simpa [fromDigits11] using made]
      exact congrArg some (BitVec.eq_of_toNat_eq (by simp [wordOf32, Backend.wordOf]))

/-! ## Addresses and words of the frame -/

/-- A frame word reads as a four-byte load at its address. -/
public theorem spotValue_slot (state : MachState) (offset : Nat) :
    target.spotValue state (.slot offset) =
      (state.get .sp).bind fun sp =>
        loadWord 32 state.mem 4 (sp + BitVec.ofNat 32 offset).toNat := by
  simp [SelTarget.spotValue, SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef,
    target_wordBytes]

/-- **A base register and an offset address `base + offset`**: the code `addressFor` gives leaves
a base register and a 12-bit offset that add up to it, writing only `t4`. -/
private theorem addressFor_runs {state : MachState} {base : Reg} {at_ : BitVec 32} (notT4 : base ∉ [Reg.t4])
    (holds : state.get base = some at_) (offset : Nat) :
    ∃ next,
      Runs (addressFor base offset).code [.t4] [] state next ∧
        ∃ value,
          next.get (addressFor base offset).base = some value ∧
            value + BitVec.ofInt 32 (addressFor base offset).offset =
              at_ + BitVec.ofNat 32 offset := by
  unfold addressFor; split
  · exact ⟨state, .nil state, at_, holds, by simp⟩
  · obtain ⟨_, run, value⟩ := movImm_runs (dst := .t4) (by decide) (by decide) offset state
    exact
      ⟨_,
        (run.append
              (Runs.reg (op := .add) (dst := .t4) ((run.get notT4).trans holds) value
                (by decide))).mono
          (by simp) (by simp),
        at_ + BitVec.ofNat 32 offset, by simp [addrScratch, RegOp.eval], by simp⟩

/-- A load of `width` bytes at `base + offset` into `dst`, through `addressFor`. -/
public theorem loadAt_runs {state : MachState} {base dst : Reg} {at_ value : BitVec 32}
    {width : MemWidth} (notT4 : base ∉ [Reg.t4]) (notZero : dst ≠ .zero) (notSp : dst ≠ .sp)
    (holds : state.get base = some at_) (offset : Nat)
    (loaded : loadWord 32 state.mem width.bytes (at_ + BitVec.ofNat 32 offset).toNat = some value) :
    ∃ next,
      Runs
          ((addressFor base offset).code ++
            [Instr.load width dst (addressFor base offset).base (addressFor base offset).offset])
          [.t4, dst] [] state next ∧
        next.get dst = some value := by
  obtain ⟨addressed, run, _, holds', sum⟩ := addressFor_runs notT4 holds offset
  have mem : addressed.mem = state.mem := run.writes.mem_eq
  exact
    ⟨_,
      (run.append
            (Runs.load (width := width) (dst := dst) (state := addressed) (value := value)
              (by
                simp only [MachState.load, MachState.addr, holds', Option.pure_def,
                  Option.bind_eq_bind, Option.bind_some, sum, mem, loaded])
              notSp)).mono
        (by simp) (by simp),
      by simp [notZero]⟩

/-- A store of the low `width` bytes of `src` at `base + offset`, through `addressFor`. -/
public theorem storeAt_runs {state : MachState} {base src : Reg} {at_ value : BitVec 32}
    {width : MemWidth} (notT4 : base ∉ [Reg.t4]) (srcNotT4 : src ∉ [Reg.t4])
    (holds : state.get base = some at_) (holdsSrc : state.get src = some value) (offset : Nat)
    (writable : state.mem.writable (at_ + BitVec.ofNat 32 offset).toNat width.bytes = true) :
    ∃ next,
      Runs
          ((addressFor base offset).code ++
            [Instr.store width src (addressFor base offset).base (addressFor base offset).offset])
          [.t4] [(at_ + BitVec.ofNat 32 offset).toNat] state next ∧
        next.mem =
          state.mem.writeNat (at_ + BitVec.ofNat 32 offset).toNat width.bytes value.toNat := by
  obtain ⟨addressed, run, _, holds', sum⟩ := addressFor_runs notT4 holds offset
  have mem : addressed.mem = state.mem := run.writes.mem_eq
  have store :=
    Runs.store (width := width) (state := addressed) (offset := (addressFor base offset).offset)
      ((run.get srcNotT4).trans holdsSrc) holds'
      (by
        rw [sum, mem]; exact writable)
  rw [sum, mem] at store; exact ⟨_, (run.append store).mono (by simp) (by simp), rfl⟩

private theorem readNat_of_bytes (mem : Memory) (addr : Nat) :
    ∀ count value : Nat,
      (∀ i < count, mem.bytes (addr + i) = UInt8.ofNat (value / 256 ^ i)) →
        mem.readNat addr count = value % 256 ^ count
  | 0, _, _ => by simp [Memory.readNat, Nat.mod_one]
  | count + 1, value, holds => by
    rw [SelTarget.readNat_succ,
      readNat_of_bytes mem (addr + 1) count (value / 256)
        (fun i lt => by
          have := holds (i + 1) (by omega)
          rw [Nat.add_assoc, Nat.add_comm 1 i, this, Nat.pow_succ', Nat.div_div_eq_div_mul]),
      show mem.bytes addr = _ from holds 0 (by omega), Nat.pow_succ', Nat.mod_mul]
    simp
    omega

private theorem loadWord_writeNat32 {mem : Memory} {addr : Nat} (writable : mem.writable addr 4 = true)
    (value : BitVec 32) : loadWord 32 (mem.writeNat addr 4 value.toNat) 4 addr = some value := by
  have read : (mem.writeNat addr 4 value.toNat).readNat addr 4 = value.toNat := by
    rw [readNat_of_bytes _ addr 4 value.toNat fun i lt => by
        rw [SelTarget.writeNat_bytes]; simp [lt]]
    exact Nat.mod_eq_of_lt (by have := value.isLt; simpa using this)
  have readable :=
    (SelTarget.access_of_regions (mem := mem) (mem' := mem.writeNat addr 4 value.toNat) rfl addr
        4).1
  simp [loadWord, readable, Memory.readable_of_writable writable, read]

/-- **A store to a frame word** reads back from it, writing only `t4` and that word. -/
public theorem storeSlot_runs {state : MachState} {base : BitVec 32} {size offset : Nat} {src : Reg}
    {value : BitVec 32} (body : target.InBody base size state) (notT4 : src ≠ .t4)
    (holds : state.get src = some value) (fits : offset + 4 ≤ size) :
    ∃ next,
      Runs (storeSlot src offset) [.t4] [base.toNat + offset] state next ∧
        target.spotValue next (.slot offset) = some value := by
  have noWrap : base.toNat + size < 2 ^ 32 := by simpa using body.noWrap
  have addr :=
    SelTarget.wordAt_addr base (offset := offset)
      (by simpa [target] using show base.toNat + offset < 2 ^ 32 by omega)
  have writable : state.mem.writable (base.toNat + offset) 4 = true :=
    SelTarget.writable_sub body.writable (by omega) (by omega)
  obtain ⟨next, run, mem⟩ :=
    storeAt_runs (width := .w4) (base := .sp) (by decide) (by simpa using notT4) body.sp holds
      offset (addr ▸ writable)
  exact
    ⟨next, addr ▸ run, by
      rw [SelTarget.spotValue_slot_at (run.straight.sp.trans body.sp) (fun _ => rfl)
          (by simpa [target] using show base.toNat + offset < 2 ^ 32 by omega),
        target_mem, mem, addr];
      exact loadWord_writeNat32 writable value⟩

/-- **A load from a frame word** into `dst`, writing only `t4` and `dst`. -/
public theorem loadSlot_runs {state : MachState} {dst : Reg} {offset : Nat} {value : BitVec 32}
    (notZero : dst ≠ .zero) (notSp : dst ≠ .sp)
    (holds : target.spotValue state (.slot offset) = some value) :
    ∃ next, Runs (loadSlot dst offset) [.t4, dst] [] state next ∧ next.get dst = some value := by
  rw [spotValue_slot] at holds; obtain ⟨_, hsp, loaded⟩ := Option.bind_eq_some_iff.mp holds
  exact loadAt_runs (width := .w4) (by decide) notZero notSp hsp offset loaded

/-! ## Moves -/

private theorem moveToReg_runs {state : MachState} {d : Reg} (notZero : d ≠ .zero) (notSp : d ≠ .sp)
    {src : Src} {value : BitVec 32} (holds : target.srcValue state src = some value) :
    ∃ next, Runs (moveTo (.reg d) src) [.t4, d] [] state next ∧ next.get d = some value := by
  rcases src with (s | _) | v
  · by_cases same : d = s
    · subst same; exact ⟨state, by simpa [moveTo] using Runs.nil state, holds⟩
    · exact
        ⟨_, by
          simpa [moveTo, same] using
            (Runs.imm (op := .addi) (imm := 0) holds notSp).mono (by simp) (by simp),
          by simp [notZero, ImmOp.eval]⟩
  · exact loadSlot_runs notZero notSp holds
  · obtain ⟨next, run, built⟩ := movImm_runs notZero notSp v state
    cases holds; exact ⟨next, by simpa [moveTo] using run.mono (by simp) (by simp), built⟩

/-- **An operand comes into a register**: its own, `zero` for the constant 0, or `scratch`, loaded
or built there, writing only `scratch` and `t4`. -/
public theorem toReg_runs {state : MachState} {scratch : Reg} (scratchOk : scratch = .t5 ∨ scratch = .t6)
    {src : Src} {value : BitVec 32} (holds : target.srcValue state src = some value) :
    ∃ next,
      Runs (toReg scratch src).code [.t4, scratch] [] state next ∧
        next.get (toReg scratch src).reg = some value := by
  obtain ⟨nZ, nS⟩ : scratch ≠ .zero ∧ scratch ≠ .sp := by rcases scratchOk with rfl | rfl <;> decide
  rcases src with (r | _) | v
  · exact ⟨state, .nil state, holds⟩
  · exact moveToReg_runs nZ nS holds
  · cases holds; by_cases zero : wordOf32 v = 0
    · exact
        ⟨state, by
          simpa [toReg, zero] using (Runs.nil state : Runs [] [.t4, scratch] [] state state), by
          simp only [wordOf32, Backend.wordOf] at zero
          simp [toReg, wordOf32, Backend.wordOf, zero, ← BitVec.toNat_inj]⟩
    · simpa [toReg, zero] using moveToReg_runs (src := .imm v) nZ nS rfl

/-- **A move runs**: it puts its source's word in its destination, writing nothing but the
destination, `t4` and, for a move to memory, `t6`. The cases are the forms of `moveTo`. -/
public theorem moveTo_runs : target.MoveToRuns := by
  intro base size (state : MachState) (dst : Spot) (src : Src) value body dstOk srcOk holds
  suffices
    ∃ next regs,
      Runs (moveTo dst src) regs (target.spotWords base dst) state next ∧
        target.spotValue next dst = some value ∧
        ∀ r ∈ regs, r = .t4 ∨ dst = .reg r ∨ (r = .t6 ∧ ∃ offset, dst = .slot offset)
    by
    obtain ⟨next, regs, run, holds, which⟩ := this
    refine ⟨next, run.straight, holds, regs, run.writes, fun r hr => ?_⟩
    rcases which r hr with rfl | h | h
    · exact .inr (.inr (by decide : Reg.t4 ∈ [Reg.t5, .t6, .t4] ∧ Reg.t4 ≠ .t5 ∧ Reg.t4 ≠ .t6))
    · subst h; exact .inl (List.mem_singleton_self _)
    · exact .inr (.inl h)
  by_cases same : src = .loc dst
  · subst same;
    exact ⟨state, [], by cases dst <;> simpa [moveTo] using Runs.nil state, holds, by simp⟩
  cases dst with
  | reg
    d =>
    obtain ⟨nZ, nS⟩ : d ≠ .zero ∧ d ≠ .sp :=
      dstOk.elim (fun ok => ⟨(allocatable_ne ok).1, (allocatable_ne ok).2.1⟩)
        (fun h => h ▸ show Reg.t5 ≠ .zero ∧ Reg.t5 ≠ .sp by decide)
    obtain ⟨next, run, holds⟩ := moveToReg_runs nZ nS holds
    exact ⟨next, [.t4, d], by simpa [SelTarget.spotWords] using run, holds, by simp⟩
  | slot
    o =>
    obtain ⟨notT4, code⟩ :
      (toReg .t6 src).reg ≠ .t4 ∧
        moveTo (.slot o) src = (toReg .t6 src).code ++ storeSlot (toReg .t6 src).reg o :=
      by
      rcases src with (s | f) | v
      · exact
          ⟨fun h =>
            absurd (srcOk .t4 (h ▸ rfl) (by decide : Reg.t4 ∈ [Reg.t5, .t6, .t4]))
              (by decide : ¬(Reg.t4 = .t5 ∨ Reg.t4 = .t6)),
            rfl⟩
      · simp [moveTo, toReg, scratch1,
          show o ≠ f by
              rintro rfl; exact same rfl]
      · simp only [moveTo, toReg, scratch1]; split <;> simp
    obtain ⟨loaded, load, value'⟩ := toReg_runs (.inr rfl) holds
    obtain ⟨next, store, stored⟩ :=
      storeSlot_runs (body.of_writes load.writes load.straight.sp) notT4 value' dstOk
    exact
      ⟨next, [.t4, .t6],
        code.symm ▸ (load.append store).mono (by simp) (by simp [SelTarget.spotWords]), stored, by
        simp⟩

/-! ## Labels -/

/-- No instruction of the code is a label. -/
@[expose] public def NoLabel (code : List Instr) : Prop :=
  ∀ instr ∈ code, ∀ l, instr ≠ .label l

@[simp]
public theorem noLabel_nil : NoLabel [] := by simp [NoLabel]

@[simp]
public theorem noLabel_cons (instr : Instr) (code : List Instr) :
    NoLabel (instr :: code) ↔ (∀ l, instr ≠ .label l) ∧ NoLabel code := by simp [NoLabel]

@[simp]
public theorem noLabel_append (first second : List Instr) :
    NoLabel (first ++ second) ↔ NoLabel first ∧ NoLabel second := by
  simp [NoLabel, or_imp, forall_and]

@[simp]
public theorem noLabel_flatMap {α : Type} (items : List α) (code : α → List Instr) :
    NoLabel (items.flatMap code) ↔ ∀ item ∈ items, NoLabel (code item) :=
  ⟨fun h a ha instr hi => h instr (List.mem_flatMap.mpr ⟨a, ha, hi⟩), fun h instr hi =>
    let ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hi;
    h a ha instr hmem⟩

@[simp]
public theorem noLabel_ite (c : Prop) [Decidable c] (yes no : List Instr) :
    NoLabel (if c then yes else no) ↔ (c → NoLabel yes) ∧ (¬c → NoLabel no) := by split <;> simp_all

/-- Code none of whose instructions is a label defines no label. -/
public theorem NoLabel.noLabels {code : List Instr} (none : NoLabel code) : target.NoLabels code := by
  intro instr mem l hctl; cases instr <;> simp [target] at hctl; exact none _ mem _ rfl

@[simp]
public theorem movImm_noLabel (dst : Reg) (value : Nat) : NoLabel (movImm dst value) := by
  simp only [movImm]; split <;> (try split) <;> (try simp) <;> (try split) <;> simp

@[simp]
public theorem addressFor_noLabel (base : Reg) (offset : Nat) : NoLabel (addressFor base offset).code := by
  unfold addressFor; split <;> simp

@[simp]
public theorem moveTo_noLabel (dst : Spot) (src : Src) : NoLabel (moveTo dst src) := by
  unfold moveTo loadSlot storeSlot; split <;> simp

/-- **A move defines no label.** -/
public theorem moveTo_noLabels (dst : Spot) (src : Src) : target.NoLabels (target.kit.moveTo dst src) :=
  (moveTo_noLabel dst src).noLabels

end Millipede.RV32
