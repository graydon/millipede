module

public import Millipede.Link.Machine
public import Millipede.Target.X64.Toolchain
public import Millipede.Target.X64.CallEntry

/-!
# The reactor's code on the machine

The reactor, `X64.reactorInstrs`, is the program's entry. This file runs it on the machine model
with `X64.assembledRuns`, which says that the assembled and patched bytes run as the instructions
do. `prologue_runs` runs it from the state Linux starts the program in to its first call: it
defines `rbp` and the callee-saved registers, links the frame, reserves the root and sets it to
zero. `call_runs` runs the move of the root's address and the call that follows it into the
callee's entry, where the callee's convention holds, as `X64.EntryOk` asks. `loop_runs` runs the
loop's jump back to the label, from where the next call of `step` starts.

Each run is counted, so that the reactor's own instructions add up to the numbers
`X64.reactorSteps` gives, and keeps the stack pointer within bounds.
-/

@[expose] public section

namespace Millipede.Link

open X64
open Millipede.Backend (roundUp16 Placement CodePiece MemView inRange withMachineBlock callSyms)

/-! ## Counted runs of an instruction list -/

/-- `CodeRun code low high count pc state pc' state'`: `count` steps of `stepCode` over `code`
lead from index `pc` and `state` to index `pc'` and `state'`, each from a state whose `rsp` lies in
`[low, high]`. This is proof-only evidence. -/
inductive CodeRun (code : List Instr) (low high : Nat) :
    Nat → Nat → MachState → Nat → MachState → Prop where
  /-- no step -/
  | refl (pc : Nat) (state : MachState) : CodeRun code low high 0 pc state pc state
  /-- one step from a state whose `rsp` is in bounds, then more -/
  | step {count pc : Nat} {state : MachState} {next : CodeStep} {pc' : Nat} {state' : MachState} :
      RspIn low high state → stepCode code pc state = some next →
      CodeRun code low high count next.pc next.state pc' state' →
      CodeRun code low high (count + 1) pc state pc' state'

/-- Two counted runs make one. -/
theorem CodeRun.trans {code : List Instr} {low high : Nat} {count count' pc pc' pc'' : Nat}
    {state state' state'' : MachState} (first : CodeRun code low high count pc state pc' state')
    (second : CodeRun code low high count' pc' state' pc'' state'') :
    CodeRun code low high (count + count') pc state pc'' state'' := by
  induction first with
  | refl => simpa using second
  | step inBounds stepped _ ih =>
    rw [Nat.add_right_comm]
    exact .step inBounds stepped (ih second)

/-- A counted run of one step. -/
theorem CodeRun.single {code : List Instr} {low high pc : Nat} {state : MachState}
    {next : CodeStep} (inBounds : RspIn low high state) (stepped : stepCode code pc state = some next) :
    CodeRun code low high 1 pc state next.pc next.state :=
  .step inBounds stepped (.refl _ _)

/-- **A counted run of the reactor's instructions is a run of the machine of at most as many
steps.** When the patched bytes of the assembled instructions are a placed piece of code, a run of
`stepCode` is a run of the machine from the address of its first instruction to the address of
its last, of at most as many steps, which keeps `rsp` in bounds in every state. The proof is
`X64.CodeStepsIn.machine`'s, counting the steps `X64.assembledRuns` takes. -/
theorem CodeRun.machine {env : MachEnv} {placement : Placement} {instrs : List Instr}
    {asm : AsmOut} {bytes : List UInt8} {low high : Nat}
    (hasm : assemble instrs = .ok asm) (hpatch : patchedBytes placement asm = some bytes)
    (hpiece : ⟨placement.codeBase, bytes⟩ ∈ placement.code)
    {count pc : Nat} {state : MachState} {pc' : Nat} {state' : MachState}
    (run : CodeRun instrs low high count pc state pc' state') :
    CodeIn env state.mem placement.code → state.exitStatus = none → RspIn low high state' →
    ∃ steps : Nat, steps ≤ count ∧ stepN env steps { state with rip := codeAddr placement asm pc } =
        some { state' with rip := codeAddr placement asm pc' } ∧
      RspWithin env { state with rip := codeAddr placement asm pc } steps low high := by
  induction run with
  | refl pc state =>
    intro _ _ hend
    exact ⟨0, Nat.le_refl _, rfl, RspWithin.zero hend⟩
  | @step count pc state next pc' state' hin hstep _ ih =>
    intro hcode hrun hend
    have hstepAt := stepCode_withRip instrs pc state (codeAddr placement asm pc)
    rw [hstep, Option.map_some] at hstepAt
    have hplaced := hcode _ hpiece
    have hassembled : AssembledAt env placement instrs asm bytes state.mem :=
      ⟨hasm, hpatch, ⟨hplaced.1, hplaced.2, hplaced.3, hplaced.4⟩, hplaced.4⟩
    obtain ⟨first, hle, hfirst⟩ := assembledRuns env placement instrs asm bytes
      { state with rip := codeAddr placement asm pc } pc _ hassembled hrun rfl hstepAt
    have hkept := MemKept.of_stepN first hfirst
    obtain ⟨rest, hcount, hrest, hwithin⟩ :=
      ih (CodeIn.of_kept hcode hkept) ((stepCode_exitStatus hstep).trans hrun) hend
    refine ⟨first + rest, by omega, ?_, ?_⟩
    · rw [stepN_add, hfirst, Option.bind_some]
      exact hrest
    · refine RspWithin.append (RspWithin.upToOne hin hfirst hle ?_) hfirst hwithin
      exact hwithin 0 _ (Nat.zero_le _) rfl

/-- A plain instruction is one counted step, to the state `execPlain` gives. -/
theorem CodeRun.plain {code : List Instr} {low high pc : Nat} {state next : MachState}
    {instr : Instr} (hget : code[pc]? = some instr) (plain : instr.isPlainStep = true)
    (inBounds : RspIn low high state) (exec : execPlain state state.rip instr = some next) :
    CodeRun code low high 1 pc state (pc + 1) next := by
  have stepped := stepCode_plain code pc state instr hget plain
  rw [exec, Option.map_some] at stepped
  exact CodeRun.single inBounds stepped

/-! ## Stores of zero -/

/-- What a store of `rax`, holding zero, at `[rsp + disp]` leaves, and what it keeps. This is
proof-only evidence. -/
structure ZeroStored (state next : MachState) (addr width : Nat) : Prop where
  /-- the registers, the rip, the events and the exit status are kept -/
  same : next.regs = state.regs ∧ next.rip = state.rip ∧ next.world = state.world ∧
    next.exitStatus = state.exitStatus
  /-- the regions are kept -/
  regions : next.mem.regions = state.mem.regions
  /-- the stored bytes are zero and the others kept -/
  bytes : ∀ a, next.mem.bytes a = if addr ≤ a ∧ a < addr + width then 0 else state.mem.bytes a
  /-- the stored bytes are defined and the others keep their marks -/
  undef : ∀ a, next.undef a = if addr ≤ a ∧ a < addr + width then false else state.undef a

/-- A store of zero of `width` bytes at `[rsp + offset]`, which may be written. -/
theorem store_zero {state : MachState} {rsp : BitVec 64} {offset width : Nat}
    (held : state.regs .rsp = some rsp)
    (fits : rsp.toNat + offset < 2 ^ 64)
    (writable : state.mem.writable (rsp.toNat + offset) width = true) :
    ∃ next, state.store width { base := .rsp, disp := (offset : Int) } 0 = some next ∧
      ZeroStored state next (rsp.toNat + offset) width := by
  refine ⟨state.stored width (rsp.toNat + offset) 0, ?_, ?_⟩
  · simp only [MachState.store, MachState.addr_rsp held offset fits, bind, Option.bind_some]
    exact MachState.storeAt_some 0 writable
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, fun a => ?_, fun a => MachState.stored_undef _ _ _ _ a⟩
    rw [MachState.stored_mem, Memory.writeNat_bytes]
    split <;> simp

/-- A run of stores of zero, `width` bytes each, at `[rsp + start + width * i]` for `i < count`,
from the instructions at `base + i`, sets the bytes they cover to zero and keeps everything else
but the marks of those bytes, which it clears. `store` is the store instruction of the width. -/
theorem zeroStores_run {code : List Instr} {low high base start width : Nat}
    (store : Mem → Reg → Instr)
    (storeExec : ∀ (state st : MachState) (rip value : BitVec 64) (m : Mem),
      state.regs .rax = some value → state.store width m value = some st →
      execPlain state rip (store m .rax) = some { st with rip := rip })
    (storePlain : ∀ m, (store m .rax).isPlainStep = true) {state : MachState} {rsp : BitVec 64}
    (held : state.regs .rsp = some rsp) (zero : state.regs .rax = some 0)
    (inBounds : low ≤ rsp.toNat ∧ rsp.toNat ≤ high) :
    ∀ count : Nat,
      (∀ i, i < count →
        code[base + i]? = some (store { base := .rsp, disp := ((start + width * i : Nat) : Int) } .rax)) →
      rsp.toNat + start + width * count < 2 ^ 64 →
      state.mem.writable (rsp.toNat + start) (width * count) = true →
      ∃ next, CodeRun code low high count base state (base + count) next ∧
        ZeroStored state next (rsp.toNat + start) (width * count)
  | 0, _, _, _ =>
    ⟨state, .refl _ _, ⟨rfl, rfl, rfl, rfl⟩, rfl, fun a => by split <;> first | rfl | omega,
      fun a => by split <;> first | rfl | omega⟩
  | count + 1, hget, fits, writable => by
    obtain ⟨middle, run, stored⟩ := zeroStores_run store storeExec storePlain held zero inBounds
      count (fun i lt => hget i (by omega)) (by rw [Nat.mul_succ] at fits; omega)
      (Memory.writable_sub writable (Nat.le_refl _) (by rw [Nat.mul_succ]; omega))
    have heldM : middle.regs .rsp = some rsp := by rw [stored.same.1]; exact held
    have zeroM : middle.regs .rax = some 0 := by rw [stored.same.1]; exact zero
    have writableM : middle.mem.writable (rsp.toNat + (start + width * count)) width = true := by
      have := Memory.writable_sub writable (at_ := rsp.toNat + (start + width * count))
        (size := width) (by omega) (by rw [Nat.mul_succ]; omega)
      simpa [Memory.writable, stored.regions] using this
    obtain ⟨next, storeOk, last⟩ := store_zero heldM (by rw [Nat.mul_succ] at fits; omega) writableM
    have exec := storeExec middle next middle.rip 0 _ zeroM storeOk
    refine ⟨{ next with rip := middle.rip }, run.trans (CodeRun.plain (hget count (by omega))
      (storePlain _) ⟨rsp, heldM, inBounds⟩ exec), ?_⟩
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, fun a => ?_, fun a => ?_⟩
    · exact last.same.1.trans stored.same.1
    · exact stored.same.2.1
    · exact last.same.2.2.1.trans stored.same.2.2.1
    · exact last.same.2.2.2.trans stored.same.2.2.2
    · exact last.regions.trans stored.regions
    · show next.mem.bytes a = _
      rw [last.bytes, stored.bytes, Nat.mul_succ]
      repeat' split
      all_goals first | rfl | omega
    · show next.undef a = _
      rw [last.undef, stored.undef, Nat.mul_succ]
      repeat' split
      all_goals first | rfl | omega

/-! ## The reactor's layout -/

/-- Where the reactor runs: the machine, the reactor's stub and its assembled, patched and placed
code, among the pieces of the program's code, and the stack region `[stackLow, stackTop)`. This
is data. -/
structure ReactorLayout where
  /-- the machine -/
  env : MachEnv
  /-- the symbols of `init` and `step` and the size of the root -/
  stub : ReactorStub
  /-- the assembled reactor -/
  asm : AsmOut
  /-- its patched bytes -/
  bytes : List UInt8
  /-- where they sit, what the calls reach, and the program's code -/
  placement : Placement
  /-- the top of the stack, where `rsp` starts -/
  stackTop : Nat
  /-- the bottom of the stack region -/
  stackLow : Nat

namespace ReactorLayout

/-- The reactor's instructions. -/
abbrev instrs (layout : ReactorLayout) : List Instr := reactorInstrs layout.stub

/-- The address of the root, and `rsp` between the reactor's calls. -/
def rootAddr (layout : ReactorLayout) : Nat := layout.stackTop - reactorStack layout.stub.rootBytes

/-- The index of the move of the root's address before the call of `init`. -/
def initIndex (layout : ReactorLayout) : Nat := 10 + (zeroRoot layout.stub.rootBytes).length

/-- The index of the loop's label. -/
def loopIndex (layout : ReactorLayout) : Nat := layout.initIndex + 2

/-- The address of the instruction of index `pc`. -/
abbrev addr (layout : ReactorLayout) (pc : Nat) : BitVec 64 :=
  codeAddr layout.placement layout.asm pc

end ReactorLayout

/-- What the reactor's layout must satisfy: its code assembled, patched and among the program's
pieces, and its frame within a stack whose top is aligned to 16 bytes and below `2^63`. This is
proof-only evidence. -/
structure ReactorLayout.Placed (layout : ReactorLayout) : Prop where
  /-- the reactor assembles -/
  assembled : assemble layout.instrs = .ok layout.asm
  /-- its relocations are patched -/
  patched : patchedBytes layout.placement layout.asm = some layout.bytes
  /-- its bytes are a piece of the program's code -/
  piece : ⟨layout.placement.codeBase, layout.bytes⟩ ∈ layout.placement.code
  /-- the top of the stack is aligned -/
  aligned : layout.stackTop % 16 = 0
  /-- the stack lies below `2^63` -/
  below : layout.stackTop < 2 ^ 63
  /-- the reactor's frame fits in the stack -/
  frame : layout.stackLow + reactorStack layout.stub.rootBytes ≤ layout.stackTop

/-- A state inside the reactor's frame, between its calls: the process runs, `rsp` is at the
root, `rbp` and the callee-saved registers hold values, the stack region may be written, no byte
is undefined, and the program's code is placed. This is proof-only evidence. -/
structure ReactorLayout.InFrame (layout : ReactorLayout) (state : MachState) : Prop where
  /-- the process runs -/
  running : state.exitStatus = none
  /-- `rsp` is at the root -/
  rsp : state.regs .rsp = some (BitVec.ofNat 64 layout.rootAddr)
  /-- `rbp` and the callee-saved registers hold values -/
  saved : ∀ r ∈ Reg.rbp :: calleeSaved, (state.regs r).isSome
  /-- the stack may be written -/
  stack : state.mem.writable layout.stackLow (layout.stackTop - layout.stackLow) = true
  /-- no byte is undefined -/
  defined : ∀ a, state.undef a = false
  /-- the code is placed -/
  code : CodeIn layout.env state.mem layout.placement.code

/-! ## The prologue -/

/-- The subtraction of numbers whose difference does not wrap. -/
theorem ofNat_sub_ofNat {a b : Nat} (le : b ≤ a) (lt : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- A move of a constant is one counted step. -/
theorem CodeRun.movRI {code : List Instr} {low high pc : Nat} {state : MachState} {dst : Reg}
    {imm : Nat} (hget : code[pc]? = some (.movRI dst imm)) (inBounds : RspIn low high state) :
    CodeRun code low high 1 pc state (pc + 1)
      { state.setReg dst (BitVec.ofNat 64 imm) with rip := state.rip } :=
  CodeRun.plain hget rfl inBounds rfl

/-- A move of a register that holds a value is one counted step. -/
theorem CodeRun.movRR {code : List Instr} {low high pc : Nat} {state : MachState} {dst src : Reg}
    {value : BitVec 64} (hget : code[pc]? = some (.movRR dst src)) (held : state.regs src = some value)
    (inBounds : RspIn low high state) :
    CodeRun code low high 1 pc state (pc + 1) { state.setReg dst value with rip := state.rip } :=
  CodeRun.plain hget rfl inBounds (by simp [execPlain, held])

/-- A push of a register that holds a value, onto a writable word, is one counted step. -/
theorem CodeRun.push {code : List Instr} {low high pc : Nat} {state : MachState} {src : Reg}
    {value rsp : BitVec 64} (hget : code[pc]? = some (.push src))
    (held : state.regs src = some value) (heldRsp : state.regs .rsp = some rsp)
    (writable : state.mem.writable (rsp - 8).toNat 8 = true) (inBounds : RspIn low high state) :
    CodeRun code low high 1 pc state (pc + 1)
      { (state.setReg .rsp (rsp - 8)).stored 8 (rsp - 8).toNat value with rip := state.rip } := by
  refine CodeRun.plain hget rfl inBounds ?_
  have pushed := push_eq value heldRsp writable
  simp only [MachState.push] at pushed
  simp [execPlain, held, pushed]

/-- A subtraction of a constant from a register that holds a value is one counted step. -/
theorem CodeRun.subRI {code : List Instr} {low high pc : Nat} {state : MachState} {dst : Reg}
    {imm : Int} {value : BitVec 64} (hget : code[pc]? = some (.aluRI .sub dst imm))
    (held : state.regs dst = some value) (inBounds : RspIn low high state) :
    CodeRun code low high 1 pc state (pc + 1)
      { state.setReg dst (value - BitVec.ofInt 64 imm) with
        flags := (AluOp.sub.eval value (BitVec.ofInt 64 imm)).flags, rip := state.rip } :=
  CodeRun.plain hget rfl inBounds (by simp [execPlain, held, AluOp.eval])

/-- The instructions of the reactor, split where the stores of zero begin and end. -/
theorem reactorInstrs_eq (stub : ReactorStub) :
    reactorInstrs stub =
      [.movRI .rbp 0, .movRI .rbx 0, .movRI .r12 0, .movRI .r13 0, .movRI .r14 0, .movRI .r15 0,
        .push .rbp, .movRR .rbp .rsp, .aluRI .sub .rsp (rootReserve stub.rootBytes),
        .movRI .rax 0] ++
      ((List.range (stub.rootBytes / 8)).map (fun i => .store64 { base := .rsp, disp := 8 * i } .rax) ++
        (List.range (stub.rootBytes % 8)).map fun i =>
          .store8 { base := .rsp, disp := 8 * (stub.rootBytes / 8) + i } .rax) ++
      [.movRR .rdi .rsp, .call stub.init, .label 0, .movRR .rdi .rsp, .call stub.step, .jmp 0] :=
  rfl

/-- The number of stores of zero. -/
theorem zeroRoot_length (rootBytes : Nat) :
    (zeroRoot rootBytes).length = rootBytes / 8 + rootBytes % 8 := by
  simp [zeroRoot]

/-- **The reactor's prologue runs.** From a state at the reactor's first instruction with `rsp` at
the top of the stack, the machine runs the prologue in at most `10` steps and one more per store,
to the move before the call of `init`, inside the reactor's frame with the root's bytes zero and no
event, keeping `rsp` between the root and the top of the stack. -/
theorem prologue_runs {layout : ReactorLayout} (placed : layout.Placed) {start : MachState}
    (rip : start.rip = layout.addr 0) (running : start.exitStatus = none)
    (rsp : start.regs .rsp = some (BitVec.ofNat 64 layout.stackTop))
    (stack : start.mem.writable layout.stackLow (layout.stackTop - layout.stackLow) = true)
    (defined : ∀ a, start.undef a = false)
    (code : CodeIn layout.env start.mem layout.placement.code) :
    ∃ (steps : Nat) (state : MachState), steps ≤ 10 + (zeroRoot layout.stub.rootBytes).length ∧
      stepN layout.env steps start = some state ∧ state.rip = layout.addr layout.initIndex ∧
      layout.InFrame state ∧ state.world = start.world ∧
      state.mem.readBytes layout.rootAddr layout.stub.rootBytes =
        List.replicate layout.stub.rootBytes 0 ∧
      RspWithin layout.env start steps layout.rootAddr layout.stackTop := by
  have frame := placed.frame
  have below := placed.below
  have top : (BitVec.ofNat 64 layout.stackTop).toNat = layout.stackTop := by
    simp only [BitVec.toNat_ofNat]; omega
  have reserve : reactorStack layout.stub.rootBytes = 8 + rootReserve layout.stub.rootBytes := rfl
  have reserveFits : layout.stub.rootBytes + 8 ≤ rootReserve layout.stub.rootBytes := by
    simp only [rootReserve, roundUp16]; omega
  have zeroLength := zeroRoot_length layout.stub.rootBytes
  -- the instructions before the stores, and the stores
  have getPre : ∀ i (instr : Instr), i < 10 →
      ([.movRI .rbp 0, .movRI .rbx 0, .movRI .r12 0, .movRI .r13 0, .movRI .r14 0, .movRI .r15 0,
        .push .rbp, .movRR .rbp .rsp, .aluRI .sub .rsp (rootReserve layout.stub.rootBytes),
        .movRI .rax 0] : List Instr)[i]? = some instr → layout.instrs[i]? = some instr := by
    intro i instr lt found
    rw [ReactorLayout.instrs, reactorInstrs_eq, List.append_assoc, List.getElem?_append_left
      (by simp; omega)]
    exact found
  let low : Nat := layout.rootAddr
  have inTop : ∀ state : MachState, state.regs .rsp = some (BitVec.ofNat 64 layout.stackTop) →
      RspIn low layout.stackTop state :=
    fun state held => ⟨_, held, by simp only [top, low, ReactorLayout.rootAddr]; omega,
      by simp only [top]; omega⟩
  -- the six moves of zero
  have zeroRegs : ∀ r, r ∈ Reg.rbp :: calleeSaved → r ≠ .rsp := by decide
  obtain ⟨s6, run6, regs6, mem6⟩ : ∃ s6, CodeRun layout.instrs low layout.stackTop 6 0 start 6 s6 ∧
      (∀ r, s6.regs r = if r ∈ Reg.rbp :: calleeSaved then some 0 else start.regs r) ∧
      s6.mem = start.mem ∧ s6.undef = start.undef ∧ s6.world = start.world ∧
        s6.exitStatus = start.exitStatus ∧ s6.rip = start.rip := by
    refine ⟨_, ((((((CodeRun.movRI (low := low) (high := layout.stackTop)
      (getPre 0 _ (by omega) rfl) (inTop start rsp)).trans
      (CodeRun.movRI (getPre 1 _ (by omega) rfl) (inTop _ (by simp [MachState.setReg, rsp])))).trans
      (CodeRun.movRI (getPre 2 _ (by omega) rfl) (inTop _ (by simp [MachState.setReg, rsp])))).trans
      (CodeRun.movRI (getPre 3 _ (by omega) rfl) (inTop _ (by simp [MachState.setReg, rsp])))).trans
      (CodeRun.movRI (getPre 4 _ (by omega) rfl) (inTop _ (by simp [MachState.setReg, rsp])))).trans
      (CodeRun.movRI (getPre 5 _ (by omega) rfl) (inTop _ (by simp [MachState.setReg, rsp])))),
      fun r => ?_, rfl, rfl, rfl, rfl, rfl⟩
    cases r <;> simp [MachState.setReg, calleeSaved]
  obtain ⟨undef6, world6, exit6, rip6⟩ := mem6.2
  replace mem6 := mem6.1
  have rsp6 : s6.regs .rsp = some (BitVec.ofNat 64 layout.stackTop) := by
    rw [regs6]; simp [calleeSaved, rsp]
  -- the push of the zero `rbp`, the link of the frame and the reserve of the root
  have minus8 : BitVec.ofNat 64 layout.stackTop - 8 = BitVec.ofNat 64 (layout.stackTop - 8) :=
    ofNat_sub_ofNat (b := 8) (by omega) (by omega)
  have minus8' : BitVec.ofNat 64 layout.stackTop - 8#64 =
      BitVec.ofNat 64 (layout.stackTop - 8) := minus8
  have pushWritable : s6.mem.writable (BitVec.ofNat 64 layout.stackTop - 8).toNat 8 = true := by
    rw [minus8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), mem6]
    exact Memory.writable_sub stack (by omega) (by omega)
  have rootAt : BitVec.ofNat 64 (layout.stackTop - 8) -
      BitVec.ofNat 64 (rootReserve layout.stub.rootBytes) = BitVec.ofNat 64 layout.rootAddr := by
    rw [ofNat_sub_ofNat (by omega) (by omega)]
    simp only [ReactorLayout.rootAddr, reserve]
    congr 1
    omega
  have inLow : ∀ (state : MachState) (value : Nat), state.regs .rsp = some (BitVec.ofNat 64 value) →
      layout.rootAddr ≤ value → value ≤ layout.stackTop → RspIn low layout.stackTop state :=
    fun state value held above atMost => ⟨_, held, by
      simp only [BitVec.toNat_ofNat, low]; rw [Nat.mod_eq_of_lt (by omega)]; omega, by
      simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
  obtain ⟨s10, run10, regs10, mem10⟩ : ∃ s10,
      CodeRun layout.instrs low layout.stackTop (6 + 4) 0 start 10 s10 ∧
      (∀ r, r ∈ Reg.rbp :: calleeSaved → (s10.regs r).isSome) ∧
      s10.regs .rsp = some (BitVec.ofNat 64 layout.rootAddr) ∧ s10.regs .rax = some 0 ∧
      s10.mem.regions = start.mem.regions ∧ (∀ a, s10.undef a = false) ∧
      s10.world = start.world ∧ s10.exitStatus = start.exitStatus ∧ s10.rip = start.rip := by
    refine ⟨_, (((run6.trans (CodeRun.push (getPre 6 _ (by omega) rfl)
        (by rw [regs6]; rfl) rsp6 pushWritable (inTop _ rsp6))).trans
      (CodeRun.movRR (value := BitVec.ofNat 64 layout.stackTop - 8) (getPre 7 _ (by omega) rfl)
        (by simp [MachState.setReg]) ?_)).trans
      (CodeRun.subRI (value := BitVec.ofNat 64 layout.stackTop - 8) (getPre 8 _ (by omega) rfl)
        (by simp [MachState.setReg]) ?_)).trans
      (CodeRun.movRI (getPre 9 _ (by omega) rfl) ?_), ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact inLow _ (layout.stackTop - 8) (by simp [MachState.setReg, minus8'])
        (by simp only [ReactorLayout.rootAddr]; omega) (by omega)
    · exact inLow _ (layout.stackTop - 8) (by simp [MachState.setReg, minus8'])
        (by simp only [ReactorLayout.rootAddr]; omega) (by omega)
    · exact inLow _ layout.rootAddr (by simp [MachState.setReg, minus8', rootAt]) (Nat.le_refl _)
        (by simp only [ReactorLayout.rootAddr]; omega)
    · intro r member
      have := zeroRegs r member
      cases r <;> simp_all [MachState.setReg, calleeSaved]
    · simp [MachState.setReg, minus8', rootAt]
    · simp [MachState.setReg, mem6]
    · intro a
      simp only [MachState.stored_undef, MachState.setReg]
      split <;> simp [undef6, defined]
    · simp [MachState.setReg, world6]
    · simp [MachState.setReg, exit6]
    · simp [MachState.setReg, rip6]
  obtain ⟨rsp10, rax10, regions10, undef10, world10, exit10, rip10⟩ := mem10
  have rootFits : layout.rootAddr + layout.stub.rootBytes + 8 ≤ layout.stackTop := by
    simp only [ReactorLayout.rootAddr]; omega
  have rspNat : (BitVec.ofNat 64 layout.rootAddr).toNat = layout.rootAddr := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have stack10 : s10.mem.writable layout.stackLow (layout.stackTop - layout.stackLow) = true := by
    simpa [Memory.writable, regions10] using stack
  -- the stores of zero, words and then bytes
  have getStore : ∀ i (instr : Instr), i < (zeroRoot layout.stub.rootBytes).length →
      (zeroRoot layout.stub.rootBytes)[i]? = some instr → layout.instrs[10 + i]? = some instr := by
    intro i instr lt found
    rw [ReactorLayout.instrs, reactorInstrs_eq, List.append_assoc,
      List.getElem?_append_right (by simp), List.getElem?_append_left (by simpa [zeroRoot] using lt)]
    simpa [zeroRoot] using found
  have wordAt : ∀ i, i < layout.stub.rootBytes / 8 → (zeroRoot layout.stub.rootBytes)[i]? =
      some (.store64 { base := .rsp, disp := ((0 + 8 * i : Nat) : Int) } .rax) := by
    intro i lt
    rw [zeroRoot, List.getElem?_append_left (by simpa using lt)]
    simp [lt]
  have wordsWritable : s10.mem.writable ((BitVec.ofNat 64 layout.rootAddr).toNat + 0)
      (8 * (layout.stub.rootBytes / 8)) = true := by
    rw [rspNat]
    exact Memory.writable_sub stack10 (by simp only [ReactorLayout.rootAddr]; omega)
      (by simp only [ReactorLayout.rootAddr]; omega)
  obtain ⟨s11, run11, words⟩ := zeroStores_run (code := layout.instrs) (low := low)
    (high := layout.stackTop) (base := 10) (start := 0) (width := 8) Instr.store64
    (fun state st rip value m held stored => by simp [execPlain, held, stored])
    (fun _ => rfl) rsp10 rax10 (by rw [rspNat]; omega) (layout.stub.rootBytes / 8)
    (fun i lt => getStore i _ (by rw [zeroLength]; omega) (wordAt i lt))
    (by rw [rspNat]; omega) wordsWritable
  have byteAt : ∀ i, i < layout.stub.rootBytes % 8 → (zeroRoot layout.stub.rootBytes)[layout.stub.rootBytes / 8 + i]? =
      some (.store8 { base := .rsp, disp := ((8 * (layout.stub.rootBytes / 8) + 1 * i : Nat) : Int) } .rax) := by
    intro i lt
    rw [zeroRoot, List.getElem?_append_right (by simp)]
    simp [lt]
  have bytesWritable : s11.mem.writable ((BitVec.ofNat 64 layout.rootAddr).toNat +
      8 * (layout.stub.rootBytes / 8)) (1 * (layout.stub.rootBytes % 8)) = true := by
    rw [rspNat]
    have := Memory.writable_sub stack10 (at_ := layout.rootAddr + 8 * (layout.stub.rootBytes / 8))
      (size := 1 * (layout.stub.rootBytes % 8)) (by simp only [ReactorLayout.rootAddr]; omega)
      (by simp only [ReactorLayout.rootAddr]; omega)
    simpa [Memory.writable, words.regions] using this
  obtain ⟨s12, run12, bytes⟩ := zeroStores_run (code := layout.instrs) (low := low)
    (high := layout.stackTop) (base := 10 + layout.stub.rootBytes / 8)
    (start := 8 * (layout.stub.rootBytes / 8)) (width := 1) Instr.store8
    (fun state st rip value m held stored => by simp [execPlain, held, stored])
    (fun _ => rfl) (by rw [words.same.1]; exact rsp10) (by rw [words.same.1]; exact rax10)
    (by rw [rspNat]; omega) (layout.stub.rootBytes % 8)
    (fun i lt => by
      rw [Nat.add_assoc]
      exact getStore _ _ (by rw [zeroLength]; omega) (byteAt i lt))
    (by rw [rspNat]; omega) bytesWritable
  -- the whole run, on the machine
  have run := (run10.trans run11).trans run12
  have atInit : 10 + layout.stub.rootBytes / 8 + layout.stub.rootBytes % 8 = layout.initIndex := by
    simp only [ReactorLayout.initIndex, zeroLength]; omega
  rw [atInit] at run
  have rsp12 : s12.regs .rsp = some (BitVec.ofNat 64 layout.rootAddr) := by
    rw [bytes.same.1, words.same.1]; exact rsp10
  obtain ⟨steps, fewer, ran, within⟩ := CodeRun.machine (env := layout.env) placed.assembled
    placed.patched placed.piece run code running (inLow _ _ rsp12 (Nat.le_refl _)
      (by simp only [ReactorLayout.rootAddr]; omega))
  have startIs : { start with rip := layout.addr 0 } = start := by rw [← rip]
  rw [startIs] at ran within
  have kept := MemKept.of_stepN steps ran
  refine ⟨steps, _, by rw [zeroLength]; omega, ran, rfl, ?_, ?_, ?_, within⟩
  · refine ⟨?_, rsp12, fun r member => ?_, ?_, fun a => ?_, CodeIn.of_kept code kept⟩
    · show s12.exitStatus = none
      rw [bytes.same.2.2.2, words.same.2.2.2, exit10, running]
    · show (s12.regs r).isSome
      rw [bytes.same.1, words.same.1]; exact regs10 r member
    · show s12.mem.writable _ _ = true
      simpa [Memory.writable, bytes.regions, words.regions] using stack10
    · show s12.undef a = false
      rw [bytes.undef, words.undef]
      split <;> first | rfl | (split <;> first | rfl | exact undef10 a)
  · show s12.world = start.world
    rw [bytes.same.2.2.1, words.same.2.2.1, world10]
  · show s12.mem.readBytes layout.rootAddr layout.stub.rootBytes = List.replicate layout.stub.rootBytes 0
    apply List.ext_getElem (by simp [Memory.readBytes])
    intro i lt _
    have within : i < layout.stub.rootBytes := by simpa [Memory.readBytes] using lt
    have split8 := Nat.div_add_mod layout.stub.rootBytes 8
    simp only [Memory.readBytes, List.getElem_map, List.getElem_range, List.getElem_replicate]
    rw [bytes.bytes, words.bytes, rspNat]
    repeat' split
    all_goals first | rfl | omega

/-! ## A call of `init` or `step` -/

/-- The root's address is aligned to 16 bytes, since the top of the stack and the reactor's frame
are. -/
theorem ReactorLayout.rootAddr_aligned {layout : ReactorLayout} (placed : layout.Placed) :
    layout.rootAddr % 16 = 0 := by
  have := placed.aligned
  have := placed.frame
  simp only [ReactorLayout.rootAddr, reactorStack, rootReserve, roundUp16] at *
  omega

/-- What the reactor's call of a symbol needs: the symbol placed at `addr` and not the entry of a
C function, and `need` bytes of stack below the root, at least the return address's word, within
the stack region, above its eighth byte. This is proof-only evidence. -/
structure ReactorLayout.CallOk (layout : ReactorLayout) (sym : String) (addr need : Nat) : Prop where
  /-- the symbol's address -/
  symAt : layout.placement.symbolAddr sym = some addr
  /-- the machine has no C entries -/
  noC : layout.env.cEntries = []
  /-- the callee's stack holds at least the return address -/
  room : 8 ≤ need
  /-- the callee's stack lies within the stack region -/
  fits : layout.stackLow + need ≤ layout.rootAddr
  /-- the stack region starts above address `8` -/
  above : 8 ≤ layout.stackLow

/-- **The reactor's call enters its callee.** From a state inside the reactor's frame at the move
of the root's address before a call of `sym`, two steps reach the callee's entry under the C
convention, with the root's address as the one argument word and the instruction after the call
as the return address. The entry keeps the events, the regions, every register but `rsp` and
`rdi`, and every byte but the return address's, and no byte is undefined. -/
theorem call_enters {layout : ReactorLayout} (placed : layout.Placed) {state : MachState}
    {pc : Nat} {sym : String} {addr need : Nat} (frame : layout.InFrame state)
    (rip : state.rip = layout.addr pc)
    (moveAt : layout.instrs[pc]? = some (.movRR .rdi .rsp))
    (callAt : layout.instrs[pc + 1]? = some (.call sym)) (call : layout.CallOk sym addr need) :
    ∃ (steps : Nat) (entry : MachState), 0 < steps ∧ steps ≤ 2 ∧
      stepN layout.env steps state = some entry ∧
      EntryOk addr [BitVec.ofNat 64 layout.rootAddr] (layout.addr (pc + 2)) need entry
        (BitVec.ofNat 64 layout.rootAddr - 8) ∧
      entry.world = state.world ∧ (∀ a, entry.undef a = false) ∧
      entry.mem.regions = state.mem.regions ∧
      (∀ r, r ≠ .rsp → r ≠ .rdi → entry.regs r = state.regs r) ∧
      (∀ a, layout.rootAddr ≤ a → entry.mem.bytes a = state.mem.bytes a) ∧
      RspWithin layout.env state steps (layout.rootAddr - 8) layout.rootAddr := by
  have frameFits := placed.frame
  have below := placed.below
  have aligned := layout.rootAddr_aligned placed
  have fits := call.fits
  have above := call.above
  have room := call.room
  have rootBelow : layout.rootAddr ≤ layout.stackTop := by
    simp only [ReactorLayout.rootAddr]; omega
  have rootNat : (BitVec.ofNat 64 layout.rootAddr).toNat = layout.rootAddr := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have inRoot : ∀ st : MachState, st.regs .rsp = some (BitVec.ofNat 64 layout.rootAddr) →
      RspIn (layout.rootAddr - 8) layout.rootAddr st :=
    fun st held => ⟨_, held, by omega, by omega⟩
  -- the move of the root's address
  have move := CodeRun.movRR moveAt frame.rsp (inRoot state frame.rsp)
  let moving : MachState :=
    { state.setReg .rdi (BitVec.ofNat 64 layout.rootAddr) with rip := layout.addr (pc + 1) }
  have movingRsp : moving.regs .rsp = some (BitVec.ofNat 64 layout.rootAddr) := by
    simp [moving, MachState.setReg, frame.rsp]
  obtain ⟨first, fewer, moved, movedWithin⟩ := CodeRun.machine (env := layout.env)
    placed.assembled placed.patched placed.piece move frame.code frame.running
    (inRoot _ movingRsp)
  have stateIs : { state with rip := layout.addr pc } = state := by rw [← rip]
  rw [stateIs] at moved movedWithin
  change stepN layout.env first state = some moving at moved
  -- the call
  have movingCode : CodeIn layout.env moving.mem layout.placement.code :=
    CodeIn.of_kept frame.code (MemKept.of_stepN first moved)
  have movingPlaced := movingCode _ placed.piece
  have callStep := call_step placed.assembled placed.patched
    ⟨movingPlaced.1, movingPlaced.2, movingPlaced.3, movingPlaced.4⟩ callAt call.symAt
    frame.running rfl
  have writable : moving.mem.writable ((BitVec.ofNat 64 layout.rootAddr).toNat - need) need =
      true := by
    show state.mem.writable _ _ = true
    rw [rootNat]
    exact Memory.writable_sub frame.stack (by omega) (by omega)
  have pushWritable : moving.mem.writable (BitVec.ofNat 64 layout.rootAddr - 8).toNat 8 = true := by
    rw [toNat_sub_eight (by omega)]
    rw [rootNat] at writable ⊢
    exact Memory.writable_sub writable (by omega) (by omega)
  have entered : step layout.env moving =
      some (calleeEntry moving (BitVec.ofNat 64 layout.rootAddr) (layout.addr (pc + 2)) addr) := by
    have target : moving.rip + BitVec.ofInt 64 ((addr : Int) -
        (layout.placement.codeBase + layout.asm.offsets.getD (pc + 1) 0)) = BitVec.ofNat 64 addr :=
      callRel_target _ _ _
    rw [callStep]
    simp only [exec, call.noC, List.find?_nil, bind, Option.bind]
    rw [push_eq _ movingRsp pushWritable, target]
    rfl
  have oneStep : stepN layout.env 1 moving =
      some (calleeEntry moving (BitVec.ofNat 64 layout.rootAddr) (layout.addr (pc + 2)) addr) := by
    simp [stepN, entered]
  obtain ⟨world, -, regions, defined, kept, entryRsp, bytesKept⟩ :=
    calleeEntry_facts moving (BitVec.ofNat 64 layout.rootAddr) (layout.addr (pc + 2)) addr
  refine ⟨first + 1, _, by omega, by omega, by rw [stepN_add, moved, Option.bind_some, oneStep], ?_,
    world,
    defined frame.defined, regions, fun r notRsp notRdi => by
      rw [kept r notRsp]; simp [moving, MachState.setReg, notRdi],
    fun a above => bytesKept a (Or.inr (by rw [toNat_sub_eight (by omega), rootNat]; omega)), ?_⟩
  · -- the reactor hides nothing from a Lin view, so the view is one with no regions
    let callFrom : CallFrom :=
      { state := moving, rsp := BitVec.ofNat 64 layout.rootAddr, next := layout.addr (pc + 2),
        sym, addr, need, args := [BitVec.ofNat 64 layout.rootAddr],
        linMem := { moving.mem with regions := [] }, hidden := fun _ => true }
    refine calleeEntry_ok callFrom ⟨frame.running, movingRsp, ?_, room, ?_, writable, frame.defined,
      ?_, ?_, ?_, ?_, ?_, fun _ _ => rfl⟩ <;> try dsimp only [callFrom]
    · rw [rootNat]; exact aligned
    · rw [rootNat]; omega
    · intro i lt lt'
      obtain rfl : i = 0 := by simp at lt'; omega
      simp [moving, MachState.setReg, argRegs]
    · intro i lt ge; simp at lt; simp [argRegs] at ge; omega
    · rw [rootNat]; simp; omega
    · intro r member
      have notRdi : r ≠ .rdi := by
        simp [calleeSaved] at member; rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      simpa [moving, MachState.setReg, notRdi] using frame.saved r member
    · exact ⟨fun _ hid => by simp at hid,
        fun _ readable => by simp [Memory.readable] at readable,
        fun _ writable => by simp [Memory.writable] at writable⟩
  · refine RspWithin.append movedWithin moved (RspWithin.upToOne (inRoot moving movingRsp) oneStep
      (Nat.le_refl _) ⟨_, entryRsp, ?_, ?_⟩)
    · rw [toNat_sub_eight (by omega), rootNat]; omega
    · rw [toNat_sub_eight (by omega), rootNat]; omega

/-! ## The reactor's loop -/

/-- The reactor's instructions from the move before the call of `init` on. -/
theorem ReactorLayout.instrs_tail (layout : ReactorLayout) (k : Nat) :
    layout.instrs[layout.initIndex + k]? =
      ([.movRR .rdi .rsp, .call layout.stub.init, .label 0, .movRR .rdi .rsp,
        .call layout.stub.step, .jmp 0] : List Instr)[k]? := by
  rw [ReactorLayout.instrs, reactorInstrs_eq, List.append_assoc,
    ← List.append_assoc _ _ [_, _, _, _, _, _],
    List.getElem?_append_right (by simp [ReactorLayout.initIndex, zeroRoot_length]; omega)]
  congr 1
  simp [ReactorLayout.initIndex, zeroRoot_length]
  omega

/-- The loop's label is the first label `0` of the reactor. -/
theorem ReactorLayout.labelIndex_loop (layout : ReactorLayout) :
    labelIndex layout.instrs 0 = some layout.loopIndex := by
  unfold labelIndex
  rw [List.findIdx?_eq_some_iff_getElem]
  have tail : layout.instrs[layout.loopIndex]? = some (.label 0) := layout.instrs_tail 2
  obtain ⟨length, isLabel⟩ := List.getElem?_eq_some_iff.mp tail
  refine ⟨length, by simp [isLabel], fun j lt => ?_⟩
  -- every instruction before the label is a move, a push, a subtraction, a store or a call
  generalize instrIs : layout.instrs[j] = instr
  have found : layout.instrs[j]? = some instr := by rw [← instrIs]; exact List.getElem?_eq_getElem _
  simp only [ReactorLayout.loopIndex, ReactorLayout.initIndex, zeroRoot_length] at lt
  by_cases stores : j < 10 + (zeroRoot layout.stub.rootBytes).length
  · rw [ReactorLayout.instrs, reactorInstrs_eq, List.append_assoc] at found
    by_cases pre : j < 10
    · rw [List.getElem?_append_left (by simp; omega)] at found
      have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by
        omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp at found <;> simp [← found]
    · rw [List.getElem?_append_right (by simp; omega),
        List.getElem?_append_left (by simp [zeroRoot] at stores ⊢; omega)] at found
      by_cases words : j - 10 < layout.stub.rootBytes / 8
      · rw [List.getElem?_append_left (by simpa using words)] at found
        simp [words] at found
        simp [← found]
      · rw [List.getElem?_append_right (by simp; omega)] at found
        simp at found
        obtain ⟨_, -, found⟩ := found
        simp [← found]
  · have tail := layout.instrs_tail (j - (10 + (zeroRoot layout.stub.rootBytes).length))
    rw [show layout.initIndex + (j - (10 + (zeroRoot layout.stub.rootBytes).length)) = j by
      simp only [ReactorLayout.initIndex]; omega, found] at tail
    simp only [zeroRoot_length] at stores tail
    have : j - (10 + (layout.stub.rootBytes / 8 + layout.stub.rootBytes % 8)) = 0 ∨
        j - (10 + (layout.stub.rootBytes / 8 + layout.stub.rootBytes % 8)) = 1 := by omega
    rcases this with same | same <;> rw [same] at tail <;> simp at tail <;> simp [tail]

end Millipede.Link
