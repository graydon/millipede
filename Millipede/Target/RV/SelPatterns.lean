module

public import Millipede.Target.RV.Target
public import Millipede.Backend.SelFixed

/-!
# Shared RISC-V moves on the machine

`TargetSpec` packages the XLEN-dependent parameters (`32` vs `64`, `MemWidth` vs `Flat.Width`,
3 vs 6 base-`2^11` digits, and `rol32Code`). `SelPatterns` proves `movImm_runs`, `addressFor_runs`,
`loadAt_runs`, `storeAt_runs`, `storeSlot_runs`, `loadSlot_runs`, `toReg_runs`, `moveTo_runs`, and
`moveTo_noLabels` once for any `TargetSpec`.
-/

namespace Millipede.RV

open Millipede.Backend (SelTarget Spot Src wordOf loadWord_writeNat)

/-- The target-specific parameters distinguishing RV32 and RV64 for selection and its proof. -/
public structure TargetSpec (W : Type) (xlen : Nat) where
  nDigits : Nat
  wordWidth : W
  byteWidth : W
  wordBytes : Nat
  wBytes : W → Nat
  decodeBytes : List UInt8 → Option (MachInstr W)
  assemble : List (Instr W) → Except String Backend.AsmOut
  toWidth : SelCtx → Flat.Width → Except String W
  rol32Code : Reg → Reg → Reg → List (Instr W)
  xlen_eq : xlen = 32 ∨ xlen = 64
  nDigits_eq : nDigits = if xlen = 64 then 6 else 3
  wordBytes_eq : wordBytes = xlen / 8
  wBytes_word : wBytes wordWidth = wordBytes
  wBytes_byte : wBytes byteWidth = 1
  wBytes_le : ∀ w : W, wBytes w ≤ wordBytes
  wBytes_pos : ∀ w : W, 0 < wBytes w
  toWidth_bytes : ∀ {ctx fw w}, toWidth ctx fw = .ok w → wBytes w = fw.bytes

/-- The `SelKit` determined by a `TargetSpec`. -/
@[expose] public def TargetSpec.kit {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    Backend.SelKit Reg (Instr W) :=
  kitWith xlen spec.nDigits spec.wordWidth spec.wordBytes spec.toWidth spec.rol32Code

/-- The `SelTarget` determined by a `TargetSpec`. -/
public abbrev TargetSpec.target {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    Backend.SelTarget :=
  targetWith xlen spec.wordWidth spec.wordBytes spec.wBytes spec.decodeBytes spec.assemble spec.kit

/-! ## Target view -/

@[simp]
public theorem TargetSpec.target_wordBits {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    spec.target.wordBits = xlen :=
  rfl

@[simp]
public theorem TargetSpec.target_wordBytes {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    spec.target.wordBytes = spec.wordBytes := by
  simp [Backend.SelTarget.wordBytes, spec.wordBytes_eq]

@[simp]
public theorem TargetSpec.target_regs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    spec.target.regs = MachState.get :=
  rfl

@[simp]
public theorem TargetSpec.target_mem {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    (state : MachState xlen) : spec.target.mem state = state.mem :=
  rfl

@[simp]
public theorem TargetSpec.target_undef {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    (state : MachState xlen) (addr : Nat) : spec.target.undef state addr = false :=
  rfl

@[simp]
public theorem TargetSpec.target_world {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    (state : MachState xlen) : spec.target.world state = state.world :=
  rfl

@[simp]
public theorem TargetSpec.target_exitStatus {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    (state : MachState xlen) : spec.target.exitStatus state = state.exitStatus :=
  rfl

@[simp]
public theorem TargetSpec.target_sp {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    spec.target.sp = .sp :=
  rfl

@[simp]
public theorem TargetSpec.target_fp {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    spec.target.fp = .s0 :=
  rfl

@[simp]
public theorem TargetSpec.target_kit {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    spec.target.kit = spec.kit :=
  rfl

@[simp]
public theorem TargetSpec.target_exec {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    (state : MachState xlen) (instr : Instr W) :
    spec.target.exec state instr = execBasic xlen spec.wBytes state state.pc instr :=
  rfl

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

/-- Straight code on RISC-V with what it writes. -/
public abbrev Runs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) (code : List (Instr W))
    (regs : List Reg) (words : List Nat) (state next : MachState xlen) : Prop :=
  spec.target.Runs code regs words state next

namespace Runs

public theorem nil {W : Type} {xlen : Nat} {spec : TargetSpec W xlen} {regs : List Reg}
    {words : List Nat} (state : MachState xlen) :
    Runs spec [] regs words state state :=
  SelTarget.Runs.nil (t := spec.target) state

public theorem append {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {first second : List (Instr W)} {regs regs' : List Reg} {words words' : List Nat}
    {state middle next : MachState xlen} (one : Runs spec first regs words state middle)
    (two : Runs spec second regs' words' middle next) :
    Runs spec (first ++ second) (regs ++ regs') (words ++ words') state next :=
  SelTarget.Runs.append one two

public theorem mono {W : Type} {xlen : Nat} {spec : TargetSpec W xlen} {code : List (Instr W)}
    {regs regs' : List Reg} {words words' : List Nat} {state next : MachState xlen}
    (run : Runs spec code regs words state next)
    (subRegs : ∀ r ∈ regs, r ∈ regs') (subWords : ∀ w ∈ words, w ∈ words') :
    Runs spec code regs' words' state next :=
  SelTarget.Runs.mono run subRegs subWords

/-- A register read in a run keeps its value when the run does not write it. -/
public theorem get {W : Type} {xlen : Nat} {spec : TargetSpec W xlen} {code : List (Instr W)}
    {regs : List Reg} {words : List Nat} {state next : MachState xlen}
    (run : Runs spec code regs words state next) {r : Reg} (notIn : r ∉ regs) :
    next.get r = state.get r :=
  run.writes.regs r notIn

/-- Writing a register writes it and nothing else. -/
public theorem writes_setReg {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    (state : MachState xlen) (dst : Reg) (value : BitVec xlen) :
    spec.target.Writes [dst] [] state (state.setReg dst value) :=
  ⟨⟨fun (r : Reg) h => by
      simp [MachState.get_setReg, show r ≠ dst from fun e => h (e ▸ List.mem_singleton_self _)],
      fun (r : Reg) h => by
      simp only [MachState.get_setReg]; split <;> simp_all, by simp, by simp⟩,
    fun _ _ => by simp, by simp, fun _ _ => rfl⟩

/-- One instruction that writes `value` to a register other than `sp`. -/
public theorem setReg {W : Type} {xlen : Nat} {spec : TargetSpec W xlen} {instr : Instr W}
    {state : MachState xlen} {dst : Reg} {value : BitVec xlen}
    (plain : spec.target.ctl instr = .plain)
    (exec : execBasic xlen spec.wBytes state state.pc instr = some (state.setReg dst value))
    (notSp : dst ≠ .sp) :
    Runs spec [instr] [dst] [] state (state.setReg dst value) :=
  ⟨.cons _ _ _ _ _ plain exec (by simp [Ne.symm notSp]) (.nil _),
    writes_setReg spec state dst value⟩

public theorem reg {W : Type} {xlen : Nat} {spec : TargetSpec W xlen} {state : MachState xlen}
    {op : RegOp} {dst lhs rhs : Reg} {x y : BitVec xlen}
    (hx : state.get lhs = some x) (hy : state.get rhs = some y) (notSp : dst ≠ .sp) :
    Runs spec [.reg op dst lhs rhs] [dst] [] state (state.setReg dst (RegOp.eval xlen op x y)) :=
  setReg rfl (by simp [execBasic, hx, hy]) notSp

/-- An immediate operation sets its destination, whatever the next address is. -/
public theorem execBasic_imm {W : Type} {xlen : Nat} (wBytes : W → Nat) {state : MachState xlen}
    {op : ImmOp} {dst src : Reg} {imm : Int} {x : BitVec xlen} (hx : state.get src = some x) :
    execBasic xlen wBytes state state.pc (.imm op dst src imm) =
      some (state.setReg dst (ImmOp.eval xlen op x imm)) := by
  simp [execBasic, hx]

public theorem imm {W : Type} {xlen : Nat} {spec : TargetSpec W xlen} {state : MachState xlen}
    {op : ImmOp} {dst src : Reg} {imm : Int} {x : BitVec xlen}
    (hx : state.get src = some x) (notSp : dst ≠ .sp) :
    Runs spec [.imm op dst src imm] [dst] [] state (state.setReg dst (ImmOp.eval xlen op x imm)) :=
  setReg rfl (execBasic_imm spec.wBytes hx) notSp

public theorem load {W : Type} {xlen : Nat} {spec : TargetSpec W xlen} {state : MachState xlen}
    {width : W} {dst base : Reg} {offset : Int} {value : BitVec xlen}
    (hload : state.load spec.wBytes width base offset = some value) (notSp : dst ≠ .sp) :
    Runs spec [.load width dst base offset] [dst] [] state (state.setReg dst value) :=
  setReg rfl (by simp [execBasic, hload]) notSp

/-- A store of the low `width` bytes of `src` at `base + offset`, which writes no register and
only the word at that address. -/
public theorem store {W : Type} {xlen : Nat} {spec : TargetSpec W xlen} {state : MachState xlen}
    {width : W} {src base : Reg} {offset : Int} {value at_ : BitVec xlen}
    (hsrc : state.get src = some value) (hbase : state.get base = some at_)
    (writable : state.mem.writable (at_ + BitVec.ofInt xlen offset).toNat (spec.wBytes width) = true) :
    Runs spec [.store width src base offset] [] [(at_ + BitVec.ofInt xlen offset).toNat] state
      { state with
        mem :=
          (state.mem.writeNat (at_ + BitVec.ofInt xlen offset).toNat (spec.wBytes width)
            value.toNat) } := by
  refine
    ⟨.cons _ _ _ _ _ rfl ?_ (by rfl) (.nil _),
      ⟨⟨fun _ _ => rfl, fun _ h => h, rfl, rfl⟩, fun _ apart =>
        SelTarget.writeNat_bytes_apart _ _
          (by
            have hle := spec.wBytes_le width
            simp only [List.mem_singleton, TargetSpec.target_wordBytes] at apart
            rcases apart _ rfl with hlt | hge
            · exact Or.inl hlt
            · exact Or.inr (Nat.le_trans (by omega) hge)),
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
private theorem digits_runs {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {dst : Reg} (notZero : dst ≠ .zero) (notSp : dst ≠ .sp) :
    ∀ (digits : List Nat) (acc : Nat) (state : MachState xlen),
      state.get dst = some (BitVec.ofNat xlen acc) →
        ∃ next,
          Runs spec
              (digits.flatMap fun (digit : Nat) =>
                .slli dst dst 11 :: (if digit = 0 then [] else [.imm .addi dst dst (digit : Int)]))
              [dst] [] state next ∧
            next.get dst = some (BitVec.ofNat xlen (fromDigits11 acc digits))
  | [], acc, state, holds => ⟨state, .nil state, holds⟩
  | digit :: rest, acc, state, holds => by
    have shift :
      Runs spec [.slli dst dst 11] [dst] [] state
        (state.setReg dst (BitVec.ofNat xlen (acc * 2 ^ 11))) :=
      Runs.setReg rfl
        (by
          simp [execBasic, holds,
            ←
              show BitVec.ofNat xlen (acc * 2 ^ 11) = BitVec.ofNat xlen acc <<< 11 from
                BitVec.eq_of_toNat_eq (by simp [Nat.shiftLeft_eq])])
        notSp
    obtain ⟨mid, add, val⟩ :
      ∃ mid,
        Runs spec (if digit = 0 then [] else [.imm .addi dst dst (digit : Int)]) [dst] []
            (state.setReg dst (BitVec.ofNat xlen (acc * 2 ^ 11))) mid ∧
          mid.get dst = some (BitVec.ofNat xlen (acc * 2 ^ 11 + digit)) :=
      by
      split <;>
        first
        | exact ⟨_, .nil _, by simp [*]⟩
        |
          exact
            ⟨_, Runs.imm (x := BitVec.ofNat xlen (acc * 2 ^ 11)) (by simp [notZero]) notSp, by
              simp [notZero, ImmOp.eval, BitVec.ofNat_add]⟩
    obtain ⟨next, run, final⟩ := digits_runs notZero notSp rest _ _ val
    exact
      ⟨next, ((shift.append add).append run).mono (by simp) (by simp), by
        simpa [fromDigits11] using final⟩

/-- **`movImm` builds any constant**: it leaves `value` modulo `2^xlen` in its register, writing
no other. -/
public theorem movImm_runs {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {dst : Reg} (notZero : dst ≠ .zero) (notSp : dst ≠ .sp) (value : Nat)
    (state : MachState xlen) :
    ∃ next,
      Runs spec (movImmWith xlen spec.nDigits dst value) [dst] [] state next ∧
        next.get dst = some (BitVec.ofNat xlen value) := by
  have hxpos : 0 < xlen := by rcases spec.xlen_eq with rfl | rfl <;> decide
  have signed : BitVec.ofInt xlen (signedOf xlen (wordOf value xlen)) = BitVec.ofNat xlen value := by
    apply BitVec.eq_of_toNat_eq
    unfold signedOf wordOf
    rcases spec.xlen_eq with rfl | rfl <;> (split <;> simp <;> omega)
  dsimp only [movImmWith]; split
  · exact ⟨_, Runs.imm (op := .addi) state.get_zero notSp, by simp [notZero, ImmOp.eval, signed]⟩
  split
  · generalize signedOf xlen (wordOf value xlen) = s at signed ⊢
    have upper :
      Runs spec [.lui dst ((s - low12 s) / 4096)] [dst] [] state
        (state.setReg dst (BitVec.ofInt xlen (s - low12 s))) :=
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
                (Runs.imm (imm := low12 s) (x := BitVec.ofInt xlen (s - low12 s))
                  (by simp [notZero]) notSp)).mono
            (by simp) (by simp),
          by simp [notZero, ImmOp.eval, ← signed, ← BitVec.ofInt_add]⟩
  · have made : fromDigits11 0 (digits11 spec.nDigits (wordOf value xlen)) = wordOf value xlen := by
      rw [digits11, fromDigits11_dropWhile, fromDigits11_range _ 0 spec.nDigits, Nat.zero_mul,
        Nat.zero_add]
      have hlt : wordOf value xlen < 2 ^ (11 * spec.nDigits) := by
        rw [spec.nDigits_eq]
        rcases spec.xlen_eq with rfl | rfl
        · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
        · exact Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
      exact Nat.mod_eq_of_lt hlt
    split
    · rename_i out _ h; rw [h] at made
      rcases spec.xlen_eq with rfl | rfl <;> simp_all [← made, fromDigits11, signedOf]
    · rename_i first rest digits; rw [digits] at made
      obtain ⟨next, run, final⟩ :=
        digits_runs (spec := spec) notZero notSp rest first
          (state.setReg dst (ImmOp.eval xlen .addi 0 (first : Int)))
          (by simp [notZero, ImmOp.eval, BitVec.ofInt_natCast])
      refine
        ⟨next,
          ((Runs.imm (op := .addi) (imm := (first : Int)) state.get_zero notSp).append run).mono
            (by simp) (by simp),
          ?_⟩
      rw [final,
        show fromDigits11 first rest = wordOf value xlen by simpa [fromDigits11] using made]
      exact congrArg some (BitVec.eq_of_toNat_eq (by simp [wordOf]))

/-! ## Addresses and words of the frame -/

/-- A frame word reads as a `wordBytes`-byte load at its address. -/
public theorem spotValue_slot {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    (state : MachState xlen) (offset : Nat) :
    spec.target.spotValue state (.slot offset) =
      (state.get .sp).bind fun sp =>
        loadWord xlen state.mem spec.wordBytes (sp + BitVec.ofNat xlen offset).toNat := by
  simp [SelTarget.spotValue, SelTarget.wordAt, SelTarget.load8, SelTarget.anyUndef,
    TargetSpec.target_wordBytes]

/-- **A base register and an offset address `base + offset`**: the code `addressFor` gives leaves
a base register and a 12-bit offset that add up to it, writing only `t4`. -/
public theorem addressFor_runs {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {state : MachState xlen} {base : Reg} {at_ : BitVec xlen} (notT4 : base ∉ [Reg.t4])
    (holds : state.get base = some at_) (offset : Nat) :
    ∃ next,
      Runs spec (addressForWith (W := W) xlen spec.nDigits base offset).code [.t4] [] state next ∧
        ∃ value,
          next.get (addressForWith (W := W) xlen spec.nDigits base offset).base = some value ∧
            value + BitVec.ofInt xlen (addressForWith (W := W) xlen spec.nDigits base offset).offset =
              at_ + BitVec.ofNat xlen offset := by
  unfold addressForWith; split
  · exact ⟨state, .nil state, at_, holds, by simp⟩
  · obtain ⟨_, run, value⟩ :=
      movImm_runs (spec := spec) (dst := .t4) (by decide) (by decide) offset state
    exact
      ⟨_,
        (run.append
              (Runs.reg (op := .add) (dst := .t4) ((run.get notT4).trans holds) value
                (by decide))).mono
          (by simp) (by simp),
        at_ + BitVec.ofNat xlen offset, by simp [addrScratch, RegOp.eval], by simp⟩

/-- A load of `width` bytes at `base + offset` into `dst`, through `addressFor`. -/
public theorem loadAt_runs {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {state : MachState xlen} {base dst : Reg} {at_ value : BitVec xlen}
    {width : W} (notT4 : base ∉ [Reg.t4]) (notZero : dst ≠ .zero) (notSp : dst ≠ .sp)
    (holds : state.get base = some at_) (offset : Nat)
    (loaded : loadWord xlen state.mem (spec.wBytes width)
      (at_ + BitVec.ofNat xlen offset).toNat = some value) :
    ∃ next,
      Runs spec
          ((addressForWith (W := W) xlen spec.nDigits base offset).code ++
            [Instr.load width dst (addressForWith (W := W) xlen spec.nDigits base offset).base
              (addressForWith (W := W) xlen spec.nDigits base offset).offset])
          [.t4, dst] [] state next ∧
        next.get dst = some value := by
  obtain ⟨addressed, run, _, holds', sum⟩ := addressFor_runs (spec := spec) notT4 holds offset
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
public theorem storeAt_runs {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {state : MachState xlen} {base src : Reg} {at_ value : BitVec xlen}
    {width : W} (notT4 : base ∉ [Reg.t4]) (srcNotT4 : src ∉ [Reg.t4])
    (holds : state.get base = some at_) (holdsSrc : state.get src = some value) (offset : Nat)
    (writable : state.mem.writable (at_ + BitVec.ofNat xlen offset).toNat (spec.wBytes width) = true) :
    ∃ next,
      Runs spec
          ((addressForWith (W := W) xlen spec.nDigits base offset).code ++
            [Instr.store width src (addressForWith (W := W) xlen spec.nDigits base offset).base
              (addressForWith (W := W) xlen spec.nDigits base offset).offset])
          [.t4] [(at_ + BitVec.ofNat xlen offset).toNat] state next ∧
        next.mem =
          state.mem.writeNat (at_ + BitVec.ofNat xlen offset).toNat (spec.wBytes width)
            value.toNat := by
  obtain ⟨addressed, run, _, holds', sum⟩ := addressFor_runs (spec := spec) notT4 holds offset
  have mem : addressed.mem = state.mem := run.writes.mem_eq
  have store :=
    Runs.store (spec := spec) (width := width) (state := addressed)
      (offset := (addressForWith xlen spec.nDigits base offset).offset)
      ((run.get srcNotT4).trans holdsSrc) holds'
      (by rw [sum, mem]; exact writable)
  rw [sum, mem] at store; exact ⟨_, (run.append store).mono (by simp) (by simp), rfl⟩

/-- Writing a full word and loading it back returns the same `xlen`-bit word. -/
private theorem loadWord_writeNat_xlen {xlen wordBytes : Nat} (hx : xlen = 32 ∨ xlen = 64)
    (hwb : wordBytes = xlen / 8) {mem : Memory} {addr : Nat}
    (writable : mem.writable addr wordBytes = true) (value : BitVec xlen) :
    loadWord xlen (mem.writeNat addr wordBytes value.toNat) wordBytes addr = some value := by
  have read : (mem.writeNat addr wordBytes value.toNat).readNat addr wordBytes = value.toNat := by
    rw [Backend.readNat_of_bytes _ addr wordBytes value.toNat fun i lt => by
      rw [SelTarget.writeNat_bytes]; simp [lt]]
    exact Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le value.isLt (by rcases hx with rfl | rfl <;> subst hwb <;> decide))
  have readable :=
    (SelTarget.access_of_regions (mem := mem) (mem' := mem.writeNat addr wordBytes value.toNat) rfl
      addr wordBytes).1
  simp [loadWord, readable, Memory.readable_of_writable writable, read]

/-- **A store to a frame word** reads back from it, writing only `t4` and that word. -/
public theorem storeSlot_runs {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {state : MachState xlen} {base : BitVec xlen} {size offset : Nat} {src : Reg}
    {value : BitVec xlen} (body : spec.target.InBody base size state) (notT4 : src ≠ .t4)
    (holds : state.get src = some value) (fits : offset + spec.wordBytes ≤ size) :
    ∃ next,
      Runs spec (storeSlotWith xlen spec.nDigits spec.wordWidth src offset) [.t4]
          [base.toNat + offset] state next ∧
        spec.target.spotValue next (.slot offset) = some value := by
  have noWrap : base.toNat + size < 2 ^ xlen := by simpa using body.noWrap
  have addr :=
    SelTarget.wordAt_addr base (offset := offset)
      (by simpa [TargetSpec.target] using show base.toNat + offset < 2 ^ xlen by omega)
  have writable : state.mem.writable (base.toNat + offset) spec.wordBytes = true :=
    SelTarget.writable_sub body.writable (by omega) (by omega)
  obtain ⟨next, run, mem⟩ :=
    storeAt_runs (spec := spec) (width := spec.wordWidth) (base := .sp)
      (by decide) (by simpa using notT4) body.sp holds offset
      (by rw [spec.wBytes_word]; exact addr ▸ writable)
  exact
    ⟨next, addr ▸ run, by
      rw [SelTarget.spotValue_slot_at (run.straight.sp.trans body.sp) (fun _ => rfl)
          (by simpa [TargetSpec.target] using show base.toNat + offset < 2 ^ xlen by omega),
        TargetSpec.target_mem, mem, addr, TargetSpec.target_wordBytes, spec.wBytes_word]
      exact loadWord_writeNat_xlen spec.xlen_eq spec.wordBytes_eq writable value⟩

/-- **A load from a frame word** into `dst`, writing only `t4` and `dst`. -/
public theorem loadSlot_runs {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {state : MachState xlen} {dst : Reg} {offset : Nat} {value : BitVec xlen}
    (notZero : dst ≠ .zero) (notSp : dst ≠ .sp)
    (holds : spec.target.spotValue state (.slot offset) = some value) :
    ∃ next,
      Runs spec (loadSlotWith xlen spec.nDigits spec.wordWidth dst offset) [.t4, dst] [] state next ∧
        next.get dst = some value := by
  rw [spotValue_slot] at holds
  obtain ⟨_, hsp, loaded⟩ := Option.bind_eq_some_iff.mp holds
  exact loadAt_runs (spec := spec) (width := spec.wordWidth) (by decide) notZero notSp hsp offset
    (by rw [spec.wBytes_word]; exact loaded)

/-! ## Moves -/

private theorem moveToReg_runs {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {state : MachState xlen} {d : Reg} (notZero : d ≠ .zero) (notSp : d ≠ .sp)
    {src : Src} {value : BitVec xlen} (holds : spec.target.srcValue state src = some value) :
    ∃ next,
      Runs spec (moveToWith xlen spec.nDigits spec.wordWidth (.reg d) src) [.t4, d] [] state next ∧
        next.get d = some value := by
  rcases src with (s | _) | v
  · by_cases same : d = s
    · subst same; exact ⟨state, by simpa [moveToWith] using Runs.nil state, holds⟩
    · exact
        ⟨_, by
          simpa [moveToWith, same] using
            (Runs.imm (spec := spec) (op := .addi) (imm := 0) holds notSp).mono (by simp)
              (by simp),
          by simp [notZero, ImmOp.eval]⟩
  · exact loadSlot_runs (spec := spec) notZero notSp holds
  · obtain ⟨next, run, built⟩ := movImm_runs (spec := spec) notZero notSp v state
    cases holds
    exact ⟨next, by simpa [moveToWith] using run.mono (by simp) (by simp), built⟩

/-- **An operand comes into a register**: its own, `zero` for the constant 0, or `scratch`, loaded
or built there, writing only `scratch` and `t4`. -/
public theorem toReg_runs {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {state : MachState xlen} {scratch : Reg} (scratchOk : scratch = .t5 ∨ scratch = .t6)
    {src : Src} {value : BitVec xlen} (holds : spec.target.srcValue state src = some value) :
    ∃ next,
      Runs spec (toRegWith xlen spec.nDigits spec.wordWidth scratch src).code [.t4, scratch] []
          state next ∧
        next.get (toRegWith xlen spec.nDigits spec.wordWidth scratch src).reg = some value := by
  obtain ⟨nZ, nS⟩ : scratch ≠ .zero ∧ scratch ≠ .sp := by rcases scratchOk with rfl | rfl <;> decide
  rcases src with (r | _) | v
  · exact ⟨state, .nil state, holds⟩
  · exact moveToReg_runs (spec := spec) nZ nS holds
  · cases holds; by_cases zero : wordOf v xlen = 0
    · exact
        ⟨state,
          by
            simpa [toRegWith, zero] using
              (Runs.nil (spec := spec) state : Runs spec [] [.t4, scratch] [] state state),
          by simp only [wordOf] at zero; simp [toRegWith, wordOf, zero, ← BitVec.toNat_inj]⟩
    · simpa [toRegWith, zero] using moveToReg_runs (spec := spec) (src := .imm v) nZ nS rfl

/-- **A move runs**: it puts its source's word in its destination, writing nothing but the
destination, `t4` and, for a move to memory, `t6`. -/
public theorem moveTo_runs {W : Type} {xlen : Nat} (spec : TargetSpec W xlen) :
    spec.target.MoveToRuns := by
  intro base size (state : MachState xlen) (dst : Spot) (src : Src) value body dstOk srcOk holds
  suffices
    ∃ next regs,
      Runs spec (moveToWith xlen spec.nDigits spec.wordWidth dst src) regs
          (spec.target.spotWords base dst) state next ∧
        spec.target.spotValue next dst = some value ∧
        ∀ r ∈ regs, r = .t4 ∨ dst = .reg r ∨ (r = .t6 ∧ ∃ offset, dst = .slot offset)
    by
    obtain ⟨next, regs, run, holds, which⟩ := this
    refine ⟨next, run.straight, holds, regs, run.writes, fun r hr => ?_⟩
    rcases which r hr with rfl | h | h
    · exact .inr (.inr (by decide : Reg.t4 ∈ [Reg.t5, .t6, .t4] ∧ Reg.t4 ≠ .t5 ∧ Reg.t4 ≠ .t6))
    · subst h; exact .inl (List.mem_singleton_self _)
    · exact .inr (.inl h)
  by_cases same : src = .loc dst
  · subst same
    exact ⟨state, [], by cases dst <;> simpa [moveToWith] using Runs.nil state, holds, by simp⟩
  cases dst with
  | reg d =>
    obtain ⟨nZ, nS⟩ : d ≠ .zero ∧ d ≠ .sp :=
      dstOk.elim (fun ok => ⟨(allocatable_ne ok).1, (allocatable_ne ok).2.1⟩)
        (fun h => h ▸ show Reg.t5 ≠ .zero ∧ Reg.t5 ≠ .sp by decide)
    obtain ⟨next, run, holds⟩ := moveToReg_runs (spec := spec) nZ nS holds
    exact ⟨next, [.t4, d], by simpa [SelTarget.spotWords] using run, holds, by simp⟩
  | slot o =>
    obtain ⟨notT4, code⟩ :
      (toRegWith xlen spec.nDigits spec.wordWidth .t6 src).reg ≠ .t4 ∧
        moveToWith xlen spec.nDigits spec.wordWidth (.slot o) src =
          (toRegWith xlen spec.nDigits spec.wordWidth .t6 src).code ++
            storeSlotWith xlen spec.nDigits spec.wordWidth
              (toRegWith xlen spec.nDigits spec.wordWidth .t6 src).reg o :=
      by
      rcases src with (s | f) | v
      · exact
          ⟨fun h =>
            absurd (srcOk .t4 (h ▸ rfl) (by decide : Reg.t4 ∈ [Reg.t5, .t6, .t4]))
              (by decide : ¬(Reg.t4 = .t5 ∨ Reg.t4 = .t6)),
            rfl⟩
      · simp [moveToWith, toRegWith, scratch1, show o ≠ f by rintro rfl; exact same rfl]
      · simp only [moveToWith, toRegWith, scratch1]; split <;> simp
    obtain ⟨loaded, load, value'⟩ := toReg_runs (spec := spec) (.inr rfl) holds
    obtain ⟨next, store, stored⟩ :=
      storeSlot_runs (spec := spec) (body.of_writes load.writes load.straight.sp) notT4 value'
        (by simpa [SelTarget.DstOk, TargetSpec.target_wordBytes] using dstOk)
    exact
      ⟨next, [.t4, .t6],
        code.symm ▸ (load.append store).mono (by simp) (by simp [SelTarget.spotWords]), stored, by
        simp⟩

/-! ## Labels -/

/-- No instruction of the code is a label. -/
@[expose] public def NoLabel {W : Type} (code : List (Instr W)) : Prop :=
  ∀ instr ∈ code, ∀ l, instr ≠ .label l

@[simp]
public theorem noLabel_nil {W : Type} : NoLabel (W := W) [] := by simp [NoLabel]

@[simp]
public theorem noLabel_cons {W : Type} (instr : Instr W) (code : List (Instr W)) :
    NoLabel (instr :: code) ↔ (∀ l, instr ≠ .label l) ∧ NoLabel code := by simp [NoLabel]

@[simp]
public theorem noLabel_append {W : Type} (first second : List (Instr W)) :
    NoLabel (first ++ second) ↔ NoLabel first ∧ NoLabel second := by
  simp [NoLabel, or_imp, forall_and]

@[simp]
public theorem noLabel_flatMap {W α : Type} (items : List α) (code : α → List (Instr W)) :
    NoLabel (items.flatMap code) ↔ ∀ item ∈ items, NoLabel (code item) :=
  ⟨fun h a ha instr hi => h instr (List.mem_flatMap.mpr ⟨a, ha, hi⟩), fun h instr hi =>
    let ⟨a, ha, hmem⟩ := List.mem_flatMap.mp hi
    h a ha instr hmem⟩

@[simp]
public theorem noLabel_ite {W : Type} (c : Prop) [Decidable c] (yes no : List (Instr W)) :
    NoLabel (if c then yes else no) ↔ (c → NoLabel yes) ∧ (¬c → NoLabel no) := by split <;> simp_all

/-- Code none of whose instructions is a label defines no label. -/
public theorem NoLabel.noLabels {W : Type} {xlen : Nat} {spec : TargetSpec W xlen}
    {code : List (Instr W)} (none : NoLabel code) : spec.target.NoLabels code := by
  intro instr mem l hctl; cases instr <;> simp [TargetSpec.target] at hctl; exact none _ mem _ rfl

@[simp]
public theorem movImm_noLabel {W : Type} (xlen nDigits : Nat) (dst : Reg) (value : Nat) :
    NoLabel (movImmWith (W := W) xlen nDigits dst value) := by
  simp only [movImmWith]; split <;> (try split) <;> (try simp) <;> (try split) <;> simp

@[simp]
public theorem addressFor_noLabel {W : Type} (xlen nDigits : Nat) (base : Reg) (offset : Nat) :
    NoLabel (addressForWith (W := W) xlen nDigits base offset).code := by
  unfold addressForWith; split <;> simp

@[simp]
public theorem moveTo_noLabel {W : Type} (xlen nDigits : Nat) (wordWidth : W)
    (dst : Spot) (src : Src) :
    NoLabel (moveToWith xlen nDigits wordWidth dst src) := by
  unfold moveToWith loadSlotWith storeSlotWith; split <;> simp

/-- **A move defines no label.** -/
public theorem moveTo_noLabels {W : Type} {xlen : Nat} (spec : TargetSpec W xlen)
    (dst : Spot) (src : Src) : spec.target.NoLabels (spec.target.kit.moveTo dst src) :=
  (moveTo_noLabel xlen spec.nDigits spec.wordWidth dst src).noLabels

end Millipede.RV
