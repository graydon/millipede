module

public import Millipede.Target.X64.SelOkDiv
public import Millipede.Target.X64.SelOkFrame
public import Millipede.Target.X64.SelOkCall
public import Millipede.Target.X64.SelOkSyscall
public import Millipede.Target.X64.SelOkIdx

/-!
# x86-64 meets what generic selection asks of a target

`patterns : target.Patterns` collects the theorems of `SelOkRun`, `SelOkPieces`, `SelOkBin`,
`SelOkDiv`, `SelOkFrame`, `SelOkCall`, `SelOkSyscall`, and `SelOkIdx`, together with `bin_runs`
and the label-hygiene theorems showing that only a division's pattern defines a label, its own.
-/

namespace Millipede.X64.Sel

open Millipede.Backend
open Millipede.Backend.SelTarget (StraightBin codeAddr)
open Millipede.Lin (Loc)
open Millipede.Flat (BinOp)

/-! ## Binary operations -/

/-- An immediate that `powerOfTwo` accepts holds the word `2^k`, for `k` below 64. -/
private theorem powerOfTwo_held {state : MachState} {src : Src} {k : Nat} {y : BitVec 64}
    (h : powerOfTwo src = some k) (held : target.srcValue state src = some y) :
    y.toNat = 2 ^ k ∧ k < 64 := by
  cases src with
  | loc _ => simp [powerOfTwo] at h
  | imm value =>
    simp only [powerOfTwo] at h
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h
    subst h
    cases held
    rename_i hw
    have pos : wordOf value ≠ 0 := by
      rw [hw]
      exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)
    exact
      ⟨by
        erw [BitVec.toNat_ofNat]
        exact hw, (Nat.log2_lt pos).mpr (Nat.mod_lt _ (Nat.two_pow_pos _))⟩

/-- A multiplication, division, or remainder by the word `2^k` is a shift left, a shift right, or a
mask of `k` bits. -/
private theorem eval_powerOfTwo {x y : BitVec 64} {k : Nat} (hy : y.toNat = 2 ^ k) (hk : k < 64) :
    BinOp.eval .mul x y = BinOp.eval .shl x (BitVec.ofNat 64 k) ∧
      BinOp.eval .udiv x y = BinOp.eval .shr x (BitVec.ofNat 64 k) ∧
      BinOp.eval .urem x y = BinOp.eval .band x (BitVec.ofNat 64 (2 ^ k - 1)) := by
  have ne : y ≠ 0 := fun e => by
    have := Nat.two_pow_pos k
    simp [e] at hy
    omega
  refine ⟨?_, ?_, ?_⟩ <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BinOp.eval, ne, ite_false, BitVec.toNat_mul, BitVec.toNat_shiftLeft,
      BitVec.toNat_udiv, BitVec.toNat_ushiftRight, BitVec.toNat_umod, BitVec.toNat_and,
      BitVec.toNat_ofNat, hy, show k % 2 ^ 64 % 64 = k by omega, Nat.shiftLeft_eq,
      Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt
      (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
        (Nat.pow_le_pow_right (by decide) (by omega))),
    Nat.and_two_pow_sub_one_eq_mod]

/-- Combined preconditions for `bin_runs` and `binQuick_runs`. This is proof-only evidence. -/
private structure BinRunsReady (site : PatSite) (inputs : BinInputs) (dst : Loc Reg) (op : BinOp) :
    Prop where
  /-- the frame uses 8-byte words -/
  wordBytes : site.ctx.frame.wordBytes = 8
  /-- site, binary operands, and kept-register invariants hold -/
  rcx : BinRcxReady site inputs
  /-- save slots are present whenever the binary operation needs them -/
  saves :
    needsSaveSlots (.bin dst op inputs.lhs inputs.rhs) = true →
      site.ctx.frame.saveSlots = saveOrder.length

/-- Maps a `ShiftOp` to its corresponding `BinOp`. -/
private def shiftBinOp : ShiftOp → BinOp
  | .shl => .shl
  | .shr => .shr
  | .sar => .sar

/-- A shift by immediate `k` computes the shift of `inputs.lhsVal` by `k` into `site.dst`. -/
private theorem bin_immShift {site : PatSite} {inputs : BinInputs} (sop : ShiftOp)
    (ready : BinRcxReady site inputs) (k : Nat) :
    BinDoneSite site
      (selectShift (site.ctx.keeps site.pc site.dst .rcx) sop site.dst (site.ctx.src inputs.lhs)
        (.imm k))
      ((shiftBinOp sop).eval inputs.lhsVal (BitVec.ofNat 64 k)) :=
  bin_shift (inputs :=
    { inputs with
      rhs := .imm k, rhsVal := BitVec.ofNat 64 k })
    (op := shiftBinOp sop) (sop := sop)
    ⟨⟨ready.base.siteOk, ⟨ready.base.operands.lhsOk, trivial, ready.base.operands.lhsHeld, rfl⟩⟩,
      ready.kept⟩
    (by cases sop <;> simp [shiftBinOp])

/-- The pattern of every binary operation puts Lin's value in its destination. -/
private theorem bin_runs {site : PatSite} {inputs : BinInputs} {dst : Loc Reg} {op : BinOp}
    (ready : BinRunsReady site inputs dst op) :
    BinDoneSite site
      (selectBin site.ctx site.pc site.dst op (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs))
      (op.eval inputs.lhsVal inputs.rhsVal) := by
  have wideReady : site.ctx.frame.saveSlots = saveOrder.length → WideBinReady site inputs :=
    fun saveSlots =>
    ⟨⟨ready.wordBytes, ready.rcx.base.siteOk, ready.rcx.kept, saveSlots⟩, ready.rcx.base.operands⟩
  cases op
  case add | sub | band | bor | bxor => exact bin_alu ready.rcx.base rfl
  case mulhu => exact bin_mulhu site inputs (wideReady (ready.saves rfl))
  case sdiv => exact bin_div site inputs true false (wideReady (ready.saves rfl))
  case srem => exact bin_div site inputs true true (wideReady (ready.saves rfl))
  case mul =>
    simp only [selectBin]
    cases hk : powerOfTwo (site.ctx.src inputs.rhs) with
    | none => exact bin_mul ready.rcx.base
    | some k =>
      obtain ⟨hy, hk64⟩ := powerOfTwo_held hk ready.rcx.base.operands.rhsHeld
      rw [(eval_powerOfTwo (x := inputs.lhsVal) hy hk64).1]
      exact bin_immShift .shl ready.rcx k
  case udiv =>
    simp only [selectBin]
    cases hk : powerOfTwo (site.ctx.src inputs.rhs) with
    | none => exact bin_div site inputs false false (wideReady (ready.saves rfl))
    | some k =>
      obtain ⟨hy, hk64⟩ := powerOfTwo_held hk ready.rcx.base.operands.rhsHeld
      rw [(eval_powerOfTwo (x := inputs.lhsVal) hy hk64).2.1]
      exact bin_immShift .shr ready.rcx k
  case urem =>
    simp only [selectBin]
    cases hk : powerOfTwo (site.ctx.src inputs.rhs) with
    | none => exact bin_div site inputs false true (wideReady (ready.saves rfl))
    | some k =>
      obtain ⟨hy, hk64⟩ := powerOfTwo_held hk ready.rcx.base.operands.rhsHeld
      rw [(eval_powerOfTwo (x := inputs.lhsVal) hy hk64).2.2]
      exact
        bin_alu (inputs :=
          { inputs with
            rhs := .imm (2 ^ k - 1), rhsVal := BitVec.ofNat 64 (2 ^ k - 1) })
          (op := .band)
          ⟨ready.rcx.base.siteOk,
            ⟨ready.rcx.base.operands.lhsOk, trivial, ready.rcx.base.operands.lhsHeld, rfl⟩⟩
          rfl
  case shl => exact bin_shift (sop := .shl) ready.rcx (.inl ⟨rfl, rfl⟩)
  case shr => exact bin_shift (sop := .shr) ready.rcx (.inr (.inl ⟨rfl, rfl⟩))
  case sar => exact bin_shift (sop := .sar) ready.rcx (.inr (.inr ⟨rfl, rfl⟩))
  case rol32 => exact bin_rol32 ready.rcx
  case eq | ne | ult | ule | slt | sle => exact bin_setcc ready.rcx.base rfl

/-- An immediate that `isLow32Mask` accepts holds the word `2^32 - 1`. -/
private theorem low32Mask_held {state : MachState} {src : Src} {y : BitVec 64}
    (h : isLow32Mask src = true) (held : target.srcValue state src = some y) :
    y = BitVec.ofNat 64 (2 ^ 32 - 1) := by
  cases src with
  | loc _ => simp [isLow32Mask] at h
  | imm value =>
    simp only [isLow32Mask, beq_iff_eq] at h
    cases held
    exact
      BitVec.eq_of_toNat_eq (by simpa [Backend.wordOf, show target.wordBits = 64 from rfl] using h)

/-- A commutative ALU operation gives the same word on swapped operands. -/
private theorem commutesAlu_eval {op : BinOp} (comm : commutesAlu op = true) (a b : BitVec 64) :
    op.eval a b = op.eval b a := by
  cases op <;>
    simp_all [commutesAlu, BinOp.eval, BitVec.add_comm, BitVec.and_comm, BitVec.or_comm,
      BitVec.xor_comm]

/-- A pattern of `selectQuick` puts Lin's value in its destination. -/
private theorem quick_runs {site : PatSite} {inputs : BinInputs} {op : BinOp} {code : List Instr}
    (ready : BinRcxReady site inputs)
    (quick :
      selectQuick site.dst op (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) = some code) :
    BinDoneSite site code (op.eval inputs.lhsVal inputs.rhsVal) := by
  let swapped : BinInputs := ⟨inputs.rhs, inputs.lhs, inputs.rhsVal, inputs.lhsVal⟩
  have swappedReady : PatBinReady site swapped :=
    ⟨ready.base.siteOk,
      ⟨ready.base.operands.rhsOk, ready.base.operands.lhsOk, ready.base.operands.rhsHeld,
        ready.base.operands.lhsHeld⟩⟩
  simp only [selectQuick] at quick
  split at quick
  · obtain ⟨rfl, mask⟩ := ‹_ ∧ _›
    cases quick
    rw [low32Mask_held mask ready.base.operands.rhsHeld]
    exact bin_low32 ready.base.siteOk ready.base.operands.lhsHeld
  split at quick
  · obtain ⟨rfl, mask⟩ := ‹_ ∧ _›
    cases quick
    erw [low32Mask_held mask ready.base.operands.lhsHeld,
      show BinOp.eval .band _ inputs.rhsVal = BinOp.eval .band inputs.rhsVal _ from
        BitVec.and_comm _ _]
    exact bin_low32 ready.base.siteOk ready.base.operands.rhsHeld
  split at quick
  · subst ‹op = .mul›
    cases hk : powerOfTwo (site.ctx.src inputs.lhs) <;>
      simp only [hk, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at quick
    subst quick
    obtain ⟨hx, hk64⟩ := powerOfTwo_held hk ready.base.operands.lhsHeld
    erw [show
        BinOp.eval .mul inputs.lhsVal inputs.rhsVal = BinOp.eval .mul inputs.rhsVal inputs.lhsVal
        from BitVec.mul_comm _ _,
      (eval_powerOfTwo (x := inputs.rhsVal) hx hk64).1]
    exact bin_immShift (inputs := swapped) .shl ⟨swappedReady, ready.kept⟩ _
  split at quick
  · obtain ⟨comm, -⟩ := ‹_ ∧ _›
    cases quick
    erw [commutesAlu_eval comm]
    cases op <;> simp [commutesAlu] at comm <;> exact bin_alu swappedReady rfl
  · cases quick

/-- The pattern of every binary operation puts Lin's value in its destination, whether
`selectQuick` gives it or `selectBin`. -/
private theorem binQuick_runs {site : PatSite} {inputs : BinInputs} {dst : Loc Reg} {op : BinOp}
    (ready : BinRunsReady site inputs dst op) :
    BinDoneSite site
      (selectBinQuick site.ctx site.pc site.dst op (site.ctx.src inputs.lhs)
        (site.ctx.src inputs.rhs))
      (op.eval inputs.lhsVal inputs.rhsVal) := by
  unfold selectBinQuick
  cases quick : selectQuick site.dst op (site.ctx.src inputs.lhs) (site.ctx.src inputs.rhs) with
  | some _ => exact quick_runs ready.rcx quick
  | none => exact bin_runs ready

/-! ## Labels -/

/-- Whether an instruction is not a label. -/
private def notLabel (instr : Instr) : Bool :=
  match ctlOf instr with
  | .label _ => false
  | _ => true

/-- Code with no `label` instruction defines no label. -/
private theorem noLabels_of {code : List Instr} (h : code.all notLabel = true) :
    target.NoLabels code := by
  intro instr hi l e
  have hall := List.all_eq_true.mp h instr hi
  change ctlOf instr = .label l at e
  cases instr <;> simp [notLabel, ctlOf] at hall e

/-- `moveTo`, `toReg`, `toAluSrc`, and `aluInstr` emit no labels. -/
private theorem helper_notLabel :
    (∀ dst src, (moveTo dst src).all notLabel = true) ∧
      (∀ scratch src, (toReg scratch src).code.all notLabel = true) ∧
      (∀ scratch src, (toAluSrc scratch src).code.all notLabel = true) ∧
      ∀ op dst operand, notLabel (aluInstr op dst operand) = true := by
  have hmove : ∀ dst src, (moveTo dst src).all notLabel = true := fun dst src => by
    cases dst <;> rcases src with (s | o) | imm <;> simp only [moveTo] <;> (try split) <;>
      simp [notLabel, ctlOf]
  have htoReg : ∀ scratch src, (toReg scratch src).code.all notLabel = true := fun s src => by
    rcases src with (r | o) | imm <;> simp [toReg, hmove]
  exact
    ⟨hmove, htoReg, fun s src => by
      rcases src with (r | o) | imm <;> simp only [toAluSrc] <;> (try split) <;>
        simp [htoReg, notLabel, ctlOf],
      fun _ _ operand => by cases operand <;> rfl⟩

/-- A parallel move is a sequence of moves, so it emits no labels. -/
private theorem parallelMove_notLabel {temp : Reg} {ms : List (Backend.Move Spot)}
    {code : List Instr} (h : moves.parallelMove temp ms = .ok code) : code.all notLabel = true := by
  obtain ⟨seq, _, rfl⟩ :=
    SelTarget.parallelMove_seq (t := { target with kit := { kit with temp } }) h
  change (seq.flatMap fun m => moveTo m.dst m.src).all notLabel = true
  rw [List.all_eq_true]
  intro instr hi
  obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp hi
  exact List.all_eq_true.mp (helper_notLabel.1 m.dst m.src) instr hm

/-- Code that is no label is a label only where it is `label l`. -/
private theorem all_notLabel {code : List Instr} (q : Instr → Bool) (h : code.all notLabel = true) :
    code.all (fun i => notLabel i || q i) = true :=
  List.all_eq_true.mpr fun i hi => by simp [List.all_eq_true.mp h i hi]

/-- Parameters describing a binary instruction selection site for label checks. This is data. -/
private structure BinSelectSite where
  /-- selection context -/
  ctx : SelCtx
  /-- linear instruction index -/
  pc : Nat
  /-- destination spot -/
  dst : Spot
  /-- binary operation -/
  op : BinOp
  /-- left source operand -/
  lhs : Src
  /-- right source operand -/
  rhs : Src

/-- Only a division's pattern defines a label, its own, whether `selectQuick` gives the pattern or
`selectBin`. -/
private theorem binQuick_labels (s : BinSelectSite) :
    ∀ instr ∈ selectBinQuick s.ctx s.pc s.dst s.op s.lhs s.rhs,
      ∀ l, ctlOf instr = .label l → l = s.ctx.freshBase + s.pc := by
  obtain ⟨hmove, htoReg, hrest⟩ := helper_notLabel
  obtain ⟨htoAlu, halu⟩ := hrest
  unfold selectBinQuick
  cases quick : selectQuick s.dst s.op s.lhs s.rhs with
  | some code =>
    refine fun i hi l e => (noLabels_of ?_ i hi l e).elim
    simp only [selectQuick] at quick
    repeat' split at quick
    all_goals
      first
      |
        (cases hk : powerOfTwo s.lhs <;>
            simp only [hk, Option.map_none, Option.map_some, reduceCtorEq,
              Option.some.injEq] at quick)
      | simp only [reduceCtorEq, Option.some.injEq] at quick
    all_goals subst quick
    all_goals
      simp [selectLow32, selectShift, selectAlu, hmove, htoReg, htoAlu, ↓halu, notLabel, ctlOf]
  | none =>
    have key :
      (selectBin s.ctx s.pc s.dst s.op s.lhs s.rhs).all
          (fun i => notLabel i || i == .label (s.ctx.freshBase + s.pc)) =
        true := by
      cases s.op <;> simp only [selectBin, selectShift, selectRotl32] <;> (repeat' split) <;>
        simp only [selectAlu, selectMul, selectSetcc, selectDiv, signFix, selectMulHi, wideStart,
          wideRestore, Sel.finish, List.all_append, List.all_cons, List.all_nil, List.all_map,
          Function.comp_def, all_notLabel _ (hmove _ _), all_notLabel _ (htoReg _ _),
          all_notLabel _ (htoAlu _ _), halu] <;>
        simp [notLabel, ctlOf, List.all_eq_true]
    intro instr hi l e
    rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp key instr hi) with h | h
    · cases instr <;> simp [notLabel, ctlOf] at h e
    · rw [beq_iff_eq.mp h] at e
      cases e
      rfl

/-- The pieces other than binary operations and labels define no label. -/
private theorem pieces_noLabels (ctx : SelCtx) :
    (∀ dst total code, selectFrameAddr ctx dst total = .ok code → target.NoLabels code) ∧
      (∀ dst width addr offset code,
        selectLoad ctx dst width addr offset = .ok code → target.NoLabels code) ∧
      (∀ width addr offset src code,
        selectStore ctx width addr offset src = .ok code → target.NoLabels code) ∧
      (∀ src l, target.NoLabels (kit.jnz src l)) ∧
      (∀ cmp lhs rhs l, target.NoLabels (kit.jcmp cmp lhs rhs l)) ∧
      (∀ args code, syscallSetup ctx args = .ok code → target.NoLabels code) ∧
      target.NoLabels [Instr.movRR .r11 .rax] ∧
      (∀ frame, target.NoLabels (enter frame)) ∧ (∀ frame, target.NoLabels (leave frame)) := by
  obtain ⟨hmove, htoReg, hrest⟩ := helper_notLabel
  obtain ⟨htoAlu, halu⟩ := hrest
  refine
    ⟨fun _dst _total _code h => noLabels_of ?_, fun _dst width _addr _off _code h => noLabels_of ?_,
      fun width _addr _off _src _code h => noLabels_of ?_, fun _src _lbl => noLabels_of ?_,
      fun _cmp _lhs _rhs _lbl => noLabels_of ?_, fun _args _code h =>
      noLabels_of
        (by
          obtain ⟨ok⟩ := syscallSetup_ok h
          rw [ok.codeEq]
          simp only [List.all_append, parallelMove_notLabel ok.moved, Bool.true_and, r10Copy]
          split <;> simp [hmove]),
      noLabels_of rfl, fun _ => noLabels_of ?_, fun _ => noLabels_of ?_⟩
  all_goals
    try (
        have h := disp_bind_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at h
        subst h)
  all_goals
    (try cases width) <;>
      simp [kit, enter, leave, hmove, htoReg, htoAlu, ↓halu, loadInstr, storeInstr, notLabel, ctlOf]

/-- The indexed accesses define no label. -/
private theorem idx_noLabels (ctx : SelCtx) :
    (∀ dst width b i scale offset code,
        selectLoadIdx ctx dst width b i scale offset = .ok code → target.NoLabels code) ∧
      (∀ width b i scale offset src code,
        selectStoreIdx ctx width b i scale offset src = .ok code → target.NoLabels code) := by
  have hmove := helper_notLabel.1
  have htoReg := helper_notLabel.2.1
  refine
    ⟨fun _dst width _b _i _sc _off _code h => noLabels_of ?_,
      fun width _b _i _sc _off _src _code h => noLabels_of ?_⟩
  all_goals
    have h := disp_bind_ok h
    repeat' split at h
    all_goals simp only [pure, Except.pure, Except.ok.injEq] at h
    all_goals subst h
  all_goals cases width <;> simp [hmove, htoReg, loadInstr, storeInstr, notLabel, ctlOf]

/-! ## Assembly into `target.Patterns` -/

/-- Unpacks `StraightBin` into the postcondition expected by `target.Patterns`. -/
private theorem straightBin_toPost {site : PatSite} {code : List Instr} {val : BitVec 64}
    {next : MachState} (o : StraightBin site code val next) :
    target.Straight code site.state next ∧
      target.spotValue next site.dst = some val ∧
      target.PatDone site.ctx site.pc site.base site.dst site.state next :=
  ⟨o.run, o.valueHeld, o.patDone⟩

/-- Unpacks `StorePatOut` into the postcondition expected by `target.Patterns`. -/
private theorem store_toPost {code : List Instr} {state next : MachState} {mem : Memory}
    (o : StorePatOut code state mem next) :
    target.Straight code state next ∧
      next.mem = mem ∧
      (∀ a, next.undef a = false) ∧
      ∃ regs, target.RegWrites regs state next ∧ ∀ r ∈ regs, r ∈ scratchRegs :=
  ⟨o.straight, o.memEq, o.defined, o.regWrites⟩

/-- Unpacks `BranchPatOut` into the postcondition expected by `target.Patterns`. -/
private theorem branch_toPost {code : List Instr} {label : Nat} {state : MachState} {taken : Bool}
    (o : BranchPatOut code label state taken) :
    code = o.pre ++ [o.branch] ∧
      ctlOf o.branch = .branch o.holds label ∧
      target.Straight o.pre state o.next ∧
      o.holds o.next = some taken ∧
      ∃ regs, target.Writes regs [] state o.next ∧ ∀ r ∈ regs, r ∈ scratchRegs :=
  ⟨o.codeEq, o.ctl, o.straight, o.holdsNext, o.scratchWrites⟩

/-- Unpacks `RetOut` into the postcondition expected by `target.Patterns`. -/
private theorem ret_toPost {site : StepAt} {retAddr sp : BitVec 64} {next : MachState}
    (o : RetOut site retAddr sp next) :
    step site.env site.state = some next ∧
      next.rip = retAddr ∧
      next.regs .rsp = some (sp + BitVec.ofNat 64 8) ∧
      (∀ r, r ≠ .rsp → next.regs r = site.state.regs r) ∧
      next.mem = site.state.mem ∧
      next.undef = site.state.undef ∧ next.world = site.state.world ∧ next.exitStatus = none :=
  ⟨o.stepped, o.rip, o.rsp, o.regs, o.mem, o.undef, o.world, o.running⟩

/-- Unpacks `CallOut` into the postcondition expected by `target.Patterns`. -/
private theorem call_toPost {site : StepAt} {addr : Nat} {sp : BitVec 64} {next : MachState}
    (o : CallOut site addr sp next) :
    step site.env site.state = some next ∧
      next.rip = BitVec.ofNat 64 addr ∧
      next.regs .rsp = some (sp - BitVec.ofNat 64 8) ∧
      next.load 8 (Sel.slotMem 0) = some (codeAddr site.placement site.asm (site.pc + 1)) ∧
      (∀ hiddenResult r,
        r ∈ target.kit.conv.argRegs hiddenResult ∨ r ∈ Reg.rbp :: calleeSaved →
          next.regs r = site.state.regs r) ∧
      (∀ a, inRange (sp.toNat - 8) 8 a = false → next.mem.bytes a = site.state.mem.bytes a) ∧
      next.mem.regions = site.state.mem.regions ∧
      (∀ a, next.undef a = false) ∧ next.world = site.state.world ∧ next.exitStatus = none :=
  ⟨o.stepped, o.rip, o.rsp, o.retLoad, o.keptRegs, o.bytes, o.regions, o.defined, o.world,
    o.running⟩

/-- Unpacks `TrapReturnOut` into the post-trap copy postcondition expected by `target.Patterns`. -/
private theorem trapReturn_toPost {site : StepAt} {out : CallOutcome 64} {next : MachState}
    (r : TrapReturnOut site out next) :
    target.Straight [.movRR .r11 .rax] next r.final ∧
      r.final.regs .r11 = out.results.head? ∧
      (∀ reg, reg ∉ saveOrder → reg ∉ scratchRegs → r.final.regs reg = site.state.regs reg) ∧
      (∀ reg, (site.state.regs reg).isSome → (r.final.regs reg).isSome) ∧
      r.final.mem = out.mem ∧
      (∀ a, r.final.undef a = false) ∧ r.final.world = out.world ∧ r.final.exitStatus = none :=
  ⟨r.straight, r.r11, r.keptRegs, r.defRegs, r.mem, r.defined, r.world, r.finalRunning⟩

/-- Builds a `PatSite` from a Lin destination location. -/
private abbrev patSite (ctx : SelCtx) (pc : Nat) (base : BitVec 64) (dst : Loc Reg)
    (state : MachState) : PatSite :=
  ⟨ctx, pc, base, ctx.spot dst, state⟩

/-- Builds a dummy-destination `PatSite` for stores and conditional branches. -/
private abbrev scratchSite (ctx : SelCtx) (base : BitVec 64) (state : MachState) : PatSite :=
  ⟨ctx, 0, base, .reg .r11, state⟩

/-- The pieces of x86-64's selector run on the machine as generic selection asks. -/
public theorem patterns : target.Patterns where
  moveTo_runs := moveTo_runs
  moveTo_noLabels dst src := noLabels_of (helper_notLabel.1 dst src)
  bin_runs ctx pc base st dst op lhs rhs x y body ok lOk rOk lH rH kept saves hwb :=
    (binQuick_runs (site := patSite ctx pc base dst st) (inputs := ⟨lhs, rhs, x, y⟩)
        ⟨hwb, ⟨⟨PatReady.ofLoc rfl body ok, ⟨lOk, rOk, lH, rH⟩⟩, kept⟩, saves⟩).toBinRuns
  bin_labels ctx pc dst op lhs rhs := binQuick_labels ⟨ctx, pc, dst, op, lhs, rhs⟩
  frameAddr_runs ctx pc base st dst total code sel body ok :=
    Exists.imp (fun _ => straightBin_toPost)
      (frameAddr_runs (site := patSite ctx pc base dst st) (PatReady.ofLoc rfl body ok) sel)
  load_runs ctx pc base st dst w addr off code a val sel body ok _ aH ld :=
    Exists.imp (fun _ => straightBin_toPost)
      (load_runs (site := patSite ctx pc base dst st) (op := ⟨w, addr, off, a, val, code⟩)
        (PatReady.ofLoc rfl body ok) sel aH ld)
  store_runs ctx base st w addr off src code a val mem sel body aOk sOk aH sH stW :=
    Exists.imp (fun _ => store_toPost)
      (store_runs (site := scratchSite ctx base st) (inputs := ⟨addr, src, a, val⟩) (op :=
        ⟨w, off, code, mem⟩) ⟨body.defined, ⟨aOk, sOk, aH, sH⟩⟩ sel stW)
  loadIdx_runs ctx pc base st dst w b i sc off code x y val sel body ok bOk iOk bH iH ld :=
    Exists.imp (fun _ => straightBin_toPost)
      (loadIdx_runs (site := patSite ctx pc base dst st) (inputs := ⟨b, i, x, y⟩) (op :=
        ⟨w, sc, off, val, code⟩) ⟨PatReady.ofLoc rfl body ok, ⟨bOk, iOk, bH, iH⟩⟩ sel ld)
  storeIdx_runs ctx base st w b i sc off src code x y val mem sel body bOk iOk sOk bH iH sH stW :=
    Exists.imp (fun _ => store_toPost)
      (storeIdx_runs (site := scratchSite ctx base st) (inputs := ⟨b, i, x, y⟩) (op :=
        ⟨w, sc, off, src, val, code, mem⟩) ⟨body.defined, ⟨bOk, iOk, bH, iH⟩, sOk, sH, stW⟩ sel)
  idx_noLabels := idx_noLabels
  jnz_runs ctx _ st loc l val _ _ held :=
    let ⟨o⟩ := jnz_runs (ctx := ctx) (label := l) held
    ⟨o.pre, o.branch, o.holds, o.next, branch_toPost o⟩
  jcmp_runs ctx _ st cmp lhs rhs l x y body lOk rOk lH rH :=
    let ⟨o⟩ :=
      jcmp_runs (site := scratchSite ctx 0 st) (inputs := ⟨lhs, rhs, x, y⟩) (cmp := cmp) (label :=
        l) body.defined ⟨lOk, rOk, lH, rH⟩
    ⟨o.pre, o.branch, o.holds, o.next, branch_toPost o⟩
  pieces_noLabels := pieces_noLabels
  enter_runs := enter_runs
  leave_runs := leave_runs
  ret_step env pl ins asm st i ra sp pl' g rip run retL spH :=
    Exists.imp (fun _ => ret_toPost)
      (ret_step (site := ⟨env, pl, ins, asm, st, i⟩) ⟨pl', g, rip, run⟩ ⟨retL, spH⟩)
  call_step env pl ins asm st i sym tgt sp pl' g rip run sA notC spH _ rm wr df :=
    Exists.imp (fun _ => call_toPost)
      (call_step (site := ⟨env, pl, ins, asm, st, i⟩) ⟨pl', g, rip, run⟩
        ⟨sA, notC, spH, rm, wr, df⟩)
  ccall_step env pl ins asm st i sym tgt sp m args lm hid out pl' g rip run sA cC _ spH al rm wr df
    _ aAt vw
    mOk :=
    ccall_step (site := ⟨env, pl, ins, asm, st, i⟩) (c := ⟨sym, tgt, sp, m, args, lm, hid, out⟩)
      ⟨pl', g, rip, run⟩ ⟨sA, cC, spH, al, rm, wr, df, aAt, vw, mOk⟩
  hccall_step env pl ins asm st i sym tgt sp m args lm hid out isSome := absurd isSome (by decide)
  setup_runs := setup_runs
  trap_step env pl ins asm st i vals out pl' g rip run rdy df perf :=
    let ⟨n, o⟩ := trap_step (site := ⟨env, pl, ins, asm, st, i⟩) ⟨pl', g, rip, run⟩ ⟨rdy, df, perf⟩
    ⟨n, o.stepped, o.rsp, o.world, o.onExit, fun ex =>
      let ⟨r⟩ := o.onReturn ex
      ⟨r.running, r.rip, r.final, trapReturn_toPost r⟩⟩

end Millipede.X64.Sel
