module

public import Millipede.Link.ReactorCall
public import Millipede.Link.Built
public import Millipede.Target.X64.LinkFacts
public import Millipede.Target.X64.CallEntry

/-!
# The x86-64 reactor's run

`X64.reactorRun` proves `ReactorRun X64.link`: the run of the instructions of `X64.reactorInstrs`
on the x86-64 machine model. The prologue sets `rbp` and the callee-saved registers to zero, pushes
`rbp` as the null link, reserves the root and sets it to zero, and is a run of plain instructions,
`prologue_state`, whose steps `RunsIn.machine_le` counts in `reactor_initPrologue`. The call of `init`
or `step` moves the root's address into `rdi`, which is one step, and then calls, which is
`ReactorCode.call_enters` of `Link/ReactorCall.lean` for the target's `call_step`. The jump back to
the loop is `Sel.codeStep`. `Compose.x64_headline` is the headline theorem of x86-64 Linux,
`Compose.link_headline` for `X64.link` with the simulation `reactorSim` builds from `reactorRun`.
-/

namespace Millipede.X64

open Millipede.Backend (roundUp16)
open Millipede.Backend.SelTarget (SpWithin SpIn codeAddr PieceAt)
open Millipede.Link

/-! ## Stores of zero -/

/-- What a store of `rax`, holding zero, at `[rsp + disp]` leaves, and what it keeps. This is
proof-only evidence. -/
private structure ZeroStored (state next : MachState) (addr width : Nat) : Prop where
  /-- the registers are kept -/
  regs : next.regs = state.regs
  /-- `rip` is kept -/
  rip : next.rip = state.rip
  /-- the world is kept -/
  world : next.world = state.world
  /-- the exit status is kept -/
  exitStatus : next.exitStatus = state.exitStatus
  /-- the regions are kept -/
  regions : next.mem.regions = state.mem.regions
  /-- the stored bytes are zero and the others kept -/
  bytes : ∀ a, next.mem.bytes a = if addr ≤ a ∧ a < addr + width then 0 else state.mem.bytes a
  /-- the stored bytes are defined and the others keep their marks -/
  undef : ∀ a, next.undef a = if addr ≤ a ∧ a < addr + width then false else state.undef a

/-- Adjacent interval conditionals with the same value merge into a single interval conditional. -/
private theorem ite_split {α : Type} {v : α} {f : Nat → α} {lo mid hi a : Nat} (h : lo ≤ mid)
    (h' : mid ≤ hi) :
    (if mid ≤ a ∧ a < hi then v else if lo ≤ a ∧ a < mid then v else f a) =
      if lo ≤ a ∧ a < hi then v else f a := by
  split <;> (try split) <;> (try split) <;>
    first
    | rfl
    | omega

/-- Reading bytes from a zeroed range returns a list of zero bytes. -/
private theorem readBytes_zero_of {mem : Memory} {base len : Nat}
    (h : ∀ a, base ≤ a → a < base + len → mem.bytes a = 0) :
    mem.readBytes base len = List.replicate len 0 := by
  refine List.ext_getElem (by simp [Memory.readBytes]) fun i lt _ => ?_
  simp only [Memory.readBytes, List.getElem_map, List.getElem_range, List.getElem_replicate]
  exact
    h _ (by omega)
      (by
        simp only [Memory.readBytes, List.length_map, List.length_range] at lt
        omega)

/-- A store of zero of `width` bytes at `[rsp + offset]`, which may be written. -/
private theorem store_zero {state : MachState} {rsp : BitVec 64} {offset width : Nat}
    (held : state.regs .rsp = some rsp) (fits : rsp.toNat + offset < 2 ^ 64)
    (writable : state.mem.writable (rsp.toNat + offset) width = true) :
    ∃ next,
      state.store width { base := .rsp, disp := (offset : Int) } 0 = some next ∧
        ZeroStored state next (rsp.toNat + offset) width :=
  ⟨state.stored width (rsp.toNat + offset) 0, by
    simp only [MachState.store, MachState.addr_rsp held offset fits]
    exact MachState.storeAt_some 0 writable, rfl, rfl, rfl, rfl, rfl, fun a => by
    simp only [MachState.stored_mem, Backend.SelTarget.writeNat_bytes]
    split
    · simp [Nat.zero_div]
    · rfl, fun a => MachState.stored_undef state width (rsp.toNat + offset) 0 a⟩

/-- Parameters describing a sequence of zero stores from `rax` into `[rsp + start + width * i]`.
This is data. -/
private structure ZeroStoreOp where
  /-- lower stack pointer bound -/
  low : Nat
  /-- upper stack pointer bound -/
  high : Nat
  /-- initial byte offset from `rsp` -/
  start : Nat
  /-- byte width of each store -/
  width : Nat
  /-- store instruction constructor for `width` -/
  store : Mem → Reg → Instr
  /-- displacement of the `i`-th store -/
  disp : Nat → Int
  /-- entry machine state -/
  state : MachState
  /-- stack pointer word held in `rsp` -/
  rsp : BitVec 64

/-- Preconditions for `zeroStores_runs`. This is proof-only evidence. -/
private structure ZeroStoreReady (op : ZeroStoreOp) : Prop where
  /-- `op.disp i` equals `op.start + op.width * i` -/
  atDisp : ∀ i, op.disp i = ((op.start + op.width * i : Nat) : Int)
  /-- `op.store` executes by storing `rax` at `op.width` bytes -/
  storeExec :
    ∀ (state st : MachState) (rip value : BitVec 64) (m : Mem),
      state.regs .rax = some value →
        state.store op.width m value = some st →
        execPlain state rip (op.store m .rax) = some { st with rip := rip }
  /-- `op.store` is a plain instruction -/
  storePlain : ∀ m, ctlOf (op.store m .rax) = .plain
  /-- `rsp` holds `op.rsp` in `op.state` -/
  held : op.state.regs .rsp = some op.rsp
  /-- `rax` holds zero in `op.state` -/
  zero : op.state.regs .rax = some 0
  /-- `op.rsp` lies within `[op.low, op.high]` -/
  inBounds : op.low ≤ op.rsp.toNat ∧ op.rsp.toNat ≤ op.high

/-- Preconditions for appending one more zero store to a `ZeroStored` prefix. This is proof-only
evidence. -/
private structure ZeroStoreStepReady (op : ZeroStoreOp) (count : Nat) (middle : MachState) :
    Prop where
  /-- the zero-store configuration is valid -/
  ready : ZeroStoreReady op
  /-- the extended zero range does not wrap past `2 ^ 64` -/
  fits : op.rsp.toNat + op.start + op.width * (count + 1) < 2 ^ 64
  /-- the extended zero range is writable in `op.state` -/
  writable : op.state.mem.writable (op.rsp.toNat + op.start) (op.width * (count + 1)) = true
  /-- the first `count` stores run to `middle` -/
  run :
    target.RunsIn op.low op.high
      ((List.range count).map fun i => op.store { base := .rsp, disp := op.disp i } .rax :
        List Instr)
      op.state middle
  /-- `middle` holds zero in the first `count` slots -/
  stored : ZeroStored op.state middle (op.rsp.toNat + op.start) (op.width * count)

/-- A single store of zero appends to an existing `ZeroStored` run over the preceding slots. -/
private theorem zeroStores_step {op : ZeroStoreOp} {count : Nat} {middle : MachState}
    (s : ZeroStoreStepReady op count middle) :
    ∃ next : MachState,
      target.RunsIn op.low op.high
          ((List.range (count + 1)).map fun i => op.store { base := .rsp, disp := op.disp i } .rax :
            List Instr)
          op.state next ∧
        ZeroStored op.state next (op.rsp.toNat + op.start) (op.width * (count + 1)) := by
  have heldM : middle.regs .rsp = some op.rsp := by
    rw [s.stored.regs]
    exact s.ready.held
  have zeroM : middle.regs .rax = some 0 := by
    rw [s.stored.regs]
    exact s.ready.zero
  have fits := s.fits
  rw [Nat.mul_succ] at fits
  obtain ⟨next, storeOk, last⟩ :=
    store_zero (offset := op.start + op.width * count) heldM (by omega)
      (by
        simpa [Memory.writable, s.stored.regions] using
          Backend.SelTarget.writable_sub s.writable (at_ :=
            op.rsp.toNat + (op.start + op.width * count)) (size := op.width) (by omega)
            (by
              rw [Nat.mul_succ]
              omega))
  rw [← s.ready.atDisp] at storeOk
  have heldNext : next.regs .rsp = some op.rsp := by
    rw [last.regs]
    exact heldM
  refine
    ⟨{ next with rip := middle.rip }, ?_, last.regs.trans s.stored.regs, s.stored.rip,
      last.world.trans s.stored.world, last.exitStatus.trans s.stored.exitStatus,
      last.regions.trans s.stored.regions, fun a => ?_, fun a => ?_⟩
  · rw [List.range_succ, List.map_append, List.map_singleton]
    exact
      s.run.append
        (.cons (t := target) (op.store { base := .rsp, disp := op.disp count } .rax)
          ([] : List Instr) middle { next with rip := middle.rip } { next with rip := middle.rip }
          ⟨op.rsp, heldM, s.ready.inBounds⟩ (s.ready.storePlain _)
          (s.ready.storeExec middle next middle.rip 0 _ zeroM storeOk)
          (.nil _ ⟨op.rsp, heldNext, s.ready.inBounds⟩))
  · change next.mem.bytes a = _
    rw [last.bytes, s.stored.bytes, Nat.mul_succ,
      Nat.add_assoc op.rsp.toNat op.start (op.width * count),
      show
        op.rsp.toNat + op.start + (op.width * count + op.width) =
          op.rsp.toNat + (op.start + op.width * count) + op.width
        by omega]
    exact ite_split (by omega) (by omega)
  · change next.undef a = _
    rw [last.undef, s.stored.undef, Nat.mul_succ,
      Nat.add_assoc op.rsp.toNat op.start (op.width * count),
      show
        op.rsp.toNat + op.start + (op.width * count + op.width) =
          op.rsp.toNat + (op.start + op.width * count) + op.width
        by omega]
    exact ite_split (by omega) (by omega)

/-- A run of stores of zero, `op.width` bytes each, at `[rsp + op.start + op.width * i]` for
`i < count` sets the bytes they cover to zero and keeps everything else except clearing their
undefinedness marks. -/
private theorem zeroStores_runs (op : ZeroStoreOp) (ready : ZeroStoreReady op) :
    ∀ count : Nat,
      op.rsp.toNat + op.start + op.width * count < 2 ^ 64 →
        op.state.mem.writable (op.rsp.toNat + op.start) (op.width * count) = true →
        ∃ next : MachState,
          target.RunsIn op.low op.high
              ((List.range count).map fun i => op.store { base := .rsp, disp := op.disp i } .rax :
                List Instr)
              op.state next ∧
            ZeroStored op.state next (op.rsp.toNat + op.start) (op.width * count)
  | 0, _, _ =>
    ⟨op.state, .nil _ ⟨op.rsp, ready.held, ready.inBounds⟩, rfl, rfl, rfl, rfl, rfl, fun _ => by
      rw [Nat.mul_zero, Nat.add_zero]
      split <;>
        first
        | omega
        | rfl,
      fun _ => by
      rw [Nat.mul_zero, Nat.add_zero]
      split <;>
        first
        | omega
        | rfl⟩
  | count + 1, fits, writable => by
    obtain ⟨middle, run, stored⟩ :=
      zeroStores_runs op ready count
        (by
          rw [Nat.mul_succ] at fits
          omega)
        (Backend.SelTarget.writable_sub writable (Nat.le_refl _)
          (by
            rw [Nat.mul_succ]
            omega))
    exact zeroStores_step ⟨ready, fits, writable, run, stored⟩

/-! ## The reactor's instructions -/

/-- The reactor's prologue: zero `rbp` and the callee-saved registers, push `rbp` as the null link,
link the frame, reserve the root and set it to zero. -/
@[expose]
public def prologue (rootBytes : Nat) : List Instr :=
  [.movRI .rbp 0, .movRI .rbx 0, .movRI .r12 0, .movRI .r13 0, .movRI .r14 0, .movRI .r15 0,
      .push .rbp, .movRR .rbp .rsp, .aluRI .sub .rsp (rootReserve rootBytes), .movRI .rax 0] ++
    zeroRoot rootBytes

/-- The index of the move of the root's address before the call of `init`. -/
public abbrev initIndex (rootBytes : Nat) : Nat :=
  (prologue rootBytes).length

/-- The index of the loop's label. -/
public abbrev loopIndex (rootBytes : Nat) : Nat :=
  initIndex rootBytes + 2

/-- The reactor's instructions are its prologue, the call of `init` and the loop. -/
private theorem reactorInstrs_eq (stub : ReactorStub) :
    reactorInstrs stub =
      prologue stub.rootBytes ++ [.movRR .rdi .rsp, .call stub.init] ++ [.label 0] ++
        [.movRR .rdi .rsp, .call stub.step, .jmp 0] := by
  simp [reactorInstrs, prologue]

/-- The prologue has ten instructions and one store of zero per word and per byte of the root. -/
public theorem prologue_length (rootBytes : Nat) :
    (prologue rootBytes).length = 10 + rootBytes / 8 + rootBytes % 8 := by
  simp [prologue, zeroRoot]
  omega

/-- The reactor's instructions from the move before the call of `init` on. -/
public theorem reactorInstrs_tail (stub : ReactorStub) (k : Nat) :
    (reactorInstrs stub)[initIndex stub.rootBytes + k]? =
      ([.movRR .rdi .rsp, .call stub.init, .label 0, .movRR .rdi .rsp, .call stub.step, .jmp 0] :
          List Instr)[k]? := by
  rw [reactorInstrs_eq, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

/-- The reactor's prologue is where the instructions say. -/
public theorem reactorInstrs_pieceAt (stub : ReactorStub) :
    PieceAt (reactorInstrs stub) (prologue stub.rootBytes) 0 := fun i lt => by
  rw [reactorInstrs_eq, Nat.zero_add, List.append_assoc, List.append_assoc,
    List.getElem?_append_left lt, List.getElem?_eq_getElem lt]

/-- The loop's label is the first label of the reactor. -/
public theorem reactorInstrs_labelIndex (stub : ReactorStub) :
    target.labelIndex (reactorInstrs stub) 0 = some (loopIndex stub.rootBytes) := by
  have noLabel :
    ∀ i ∈ prologue stub.rootBytes ++ [.movRR .rdi .rsp, .call stub.init], ctlOf i ≠ .label 0 := by
    intro i hi
    simp only [prologue, zeroRoot, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil,
      or_false, or_assoc] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, -, rfl⟩ |
        ⟨_, -, rfl⟩ | rfl | rfl <;>
      simp [ctlOf]
  rw [reactorInstrs_eq]
  erw [Backend.SelTarget.labelIndex_append (k := 0)
      (fun i hi => by simpa [target] using noLabel i hi)
      (by simp [Backend.SelTarget.labelIndex, target, ctlOf])]
  simp [loopIndex, initIndex]
  erw [List.length_append]
  rfl

/-- Outcome of zeroing a list of registers other than `rsp`. This is proof-only evidence. -/
private structure ZeroRegsOut (regs : List Reg) (state next : MachState) : Prop where
  /-- the `movRI` sequence runs straight-line -/
  straight : target.Straight (regs.map (.movRI · 0)) state next
  /-- listed registers become zero and all others are unchanged -/
  regs : ∀ r, next.regs r = if r ∈ regs then some 0 else state.regs r
  /-- memory is unchanged -/
  mem : next.mem = state.mem
  /-- undefinedness marks are unchanged -/
  undef : next.undef = state.undef
  /-- world is unchanged -/
  world : next.world = state.world
  /-- exit status is unchanged -/
  exitStatus : next.exitStatus = state.exitStatus

/-- Zeroing a list of registers other than `rsp` leaves them `0` and keeps every other register,
the memory, the definedness, the world and the exit status. -/
private theorem zeroRegs_runs :
    ∀ (regs : List Reg) (state : MachState),
      .rsp ∉ regs → ∃ next : MachState, ZeroRegsOut regs state next
  | [], state, _ => ⟨state, .nil _, by simp, rfl, rfl, rfl, rfl⟩
  | r :: rest, state, notRsp => by
    have notR : r ≠ .rsp := fun h => by
      subst h
      exact notRsp List.mem_cons_self
    have head : target.Straight [.movRI r 0] state { state.setReg r 0 with rip := state.rip } :=
      .cons (t := target) (Instr.movRI r 0) ([] : List Instr) state
        { state.setReg r 0 with rip := state.rip } { state.setReg r 0 with rip := state.rip } rfl
        rfl (by simp [target, MachState.setReg, notR.symm]) (.nil _)
    obtain ⟨next, tail⟩ :=
      zeroRegs_runs rest { state.setReg r 0 with rip := state.rip }
        (fun h => notRsp (List.mem_cons_of_mem _ h))
    refine
      ⟨next, head.append tail.straight, fun r' => ?_, tail.mem, tail.undef, tail.world,
        tail.exitStatus⟩
    rw [tail.regs r']
    by_cases e : r' = r
    · subst e
      simp [MachState.setReg]
    · simp [MachState.setReg, e]

/-- The reactor's frame holds the root. -/
public theorem frameHoldsRoot (rootBytes : Nat) : rootBytes ≤ reactorStack rootBytes := by
  simp only [reactorStack, rootReserve, roundUp16]
  omega

/-! ## The prologue -/

/-- Inputs describing an execution of the reactor's prologue. This is data. -/
public structure PrologueSite where
  /-- machine state at entry to the prologue -/
  start : MachState
  /-- initial stack pointer address at the top of the stack -/
  top : Nat
  /-- lowest writable address in the stack region -/
  low : Nat
  /-- byte size of the reactor root state -/
  rootBytes : Nat

/-- Preconditions for `prologue_state`. This is proof-only evidence. -/
public structure PrologueReady (s : PrologueSite) : Prop where
  /-- `rsp` starts at `s.top` -/
  rsp : s.start.regs .rsp = some (BitVec.ofNat 64 s.top)
  /-- `s.top` lies below `2 ^ 63` -/
  below : s.top < 2 ^ 63
  /-- the reactor stack frame fits between `s.low` and `s.top` -/
  frame : s.low + reactorStack s.rootBytes ≤ s.top
  /-- the stack region `[s.low, s.top)` is writable -/
  stack : s.start.mem.writable s.low (s.top - s.low) = true
  /-- every byte in `s.start` is defined -/
  defined : ∀ a, s.start.undef a = false

/-- Outcome of executing the reactor's prologue from `s.start` to `final`. This is proof-only
evidence. -/
public structure PrologueOut (s : PrologueSite) (final : MachState) : Prop where
  /-- `prologue s.rootBytes` runs within `[s.top - reactorStack s.rootBytes, s.top]` -/
  ran : target.RunsIn (s.top - reactorStack s.rootBytes) s.top (prologue s.rootBytes) s.start final
  /-- `rsp` points at the base of the reserved root -/
  rsp : final.regs .rsp = some (BitVec.ofNat 64 (s.top - reactorStack s.rootBytes))
  /-- `rbp` and all callee-saved registers hold defined values -/
  kept : ∀ r ∈ Reg.rbp :: calleeSaved, (final.regs r).isSome
  /-- memory regions are preserved -/
  regions : final.mem.regions = s.start.mem.regions
  /-- every byte in `final` is defined -/
  defined : ∀ a, final.undef a = false
  /-- world state is preserved -/
  world : final.world = s.start.world
  /-- exit status is preserved -/
  exitStatus : final.exitStatus = s.start.exitStatus
  /-- the root bytes are all zero -/
  rootZero :
    final.mem.readBytes (s.top - reactorStack s.rootBytes) s.rootBytes =
      List.replicate s.rootBytes 0

/-- Outcome of the 10-instruction prologue prefix before zeroing the root memory. This is
proof-only evidence. -/
private structure ProloguePrefixOut (s : PrologueSite) (s10 : MachState) : Prop where
  /-- the 10-instruction prefix runs within the prologue stack bounds -/
  ran :
    target.RunsIn (s.top - reactorStack s.rootBytes) s.top
      [.movRI .rbp 0, .movRI .rbx 0, .movRI .r12 0, .movRI .r13 0, .movRI .r14 0, .movRI .r15 0,
        .push .rbp, .movRR .rbp .rsp, .aluRI .sub .rsp (rootReserve s.rootBytes), .movRI .rax 0]
      s.start s10
  /-- `rsp` points at the reserved root base -/
  rsp : s10.regs .rsp = some (BitVec.ofNat 64 (s.top - reactorStack s.rootBytes))
  /-- `rax` holds zero for the subsequent root-zeroing stores -/
  rax : s10.regs .rax = some 0
  /-- `rbp` and all callee-saved registers hold defined values -/
  kept : ∀ r ∈ Reg.rbp :: calleeSaved, (s10.regs r).isSome
  /-- memory regions are preserved -/
  regions : s10.mem.regions = s.start.mem.regions
  /-- every byte in `s10` is defined -/
  defined : ∀ a, s10.undef a = false
  /-- world state is preserved -/
  world : s10.world = s.start.world
  /-- exit status is preserved -/
  exitStatus : s10.exitStatus = s.start.exitStatus

/-- Outcome of pushing the null frame link and setting `rbp := rsp` after the saved registers are
zeroed. This is proof-only evidence. -/
private structure PrologueLinkOut (s : PrologueSite) (s6 s8 : MachState) : Prop where
  /-- `push rbp` and `mov rbp, rsp` run within the prologue stack bounds -/
  ran : target.RunsIn (s.top - reactorStack s.rootBytes) s.top [.push .rbp, .movRR .rbp .rsp] s6 s8
  /-- `rsp` sits at `s.top - 8` -/
  rsp : s8.regs .rsp = some (BitVec.ofNat 64 (s.top - 8))
  /-- `rbp` and all callee-saved registers hold defined values -/
  kept : ∀ r ∈ Reg.rbp :: calleeSaved, (s8.regs r).isSome
  /-- memory regions match `s.start` -/
  regions : s8.mem.regions = s.start.mem.regions
  /-- every byte in `s8` is defined -/
  defined : ∀ a, s8.undef a = false
  /-- world state matches `s.start` -/
  world : s8.world = s.start.world
  /-- exit status matches `s.start` -/
  exitStatus : s8.exitStatus = s.start.exitStatus

/-- Pushing `rbp` as the null link and copying `rsp` into `rbp` establishes `PrologueLinkOut`. -/
private theorem prologue_push_link {s : PrologueSite} (ready : PrologueReady s) {s6 : MachState}
    (z6 : ZeroRegsOut (Reg.rbp :: calleeSaved) s.start s6) :
    ∃ s8 : MachState, PrologueLinkOut s s6 s8 := by
  have reserve : reactorStack s.rootBytes = 8 + rootReserve s.rootBytes := rfl
  have below := ready.below
  have frame := ready.frame
  let rootAt := s.top - reactorStack s.rootBytes
  have rsp6 : s6.regs .rsp = some (BitVec.ofNat 64 s.top) := by
    simp [z6.regs, calleeSaved, ready.rsp]
  have minus8 : BitVec.ofNat 64 s.top - 8 = BitVec.ofNat 64 (s.top - 8) :=
    ofNat_sub_ofNat (b := 8) (by omega) (by omega)
  have pushed :=
    push_eq 0 rsp6
      (by
        rw [minus8, Backend.SelTarget.ofNat_toNat_of_lt (by omega), z6.mem]
        exact Backend.SelTarget.writable_sub ready.stack (by omega) (by omega))
  simp only [MachState.push] at pushed
  have rbp6 : s6.regs .rbp = some 0 := by
    rw [z6.regs]
    rfl
  let s7 : MachState :=
    { (s6.setReg .rsp (BitVec.ofNat 64 s.top - 8)).stored 8 (BitVec.ofNat 64 s.top - 8).toNat 0 with
      rip := s6.rip }
  let s8 : MachState := { s7.setReg .rbp (BitVec.ofNat 64 (s.top - 8)) with rip := s7.rip }
  have rsp7 : s7.regs .rsp = some (BitVec.ofNat 64 (s.top - 8)) := by
    simpa [s7, MachState.stored, MachState.markBytes, MachState.setReg] using congrArg some minus8
  have rsp8 : s8.regs .rsp = some (BitVec.ofNat 64 (s.top - 8)) := by
    simpa [s8, MachState.setReg] using rsp7
  refine
    ⟨s8,
      { ran :=
          .cons (Instr.push .rbp) _ s6 s7 s8
            (Sel.spIn_ofNat rsp6 (by omega) (by omega) (Nat.le_refl _)) rfl
            (by
              show execPlain s6 s6.rip (.push .rbp) = _
              rw [execPlain, rbp6, pushed]
              rfl)
            (.cons (Instr.movRR .rbp .rsp) ([] : List Instr) s7 s8 s8
              (Sel.spIn_ofNat rsp7 (by omega) (by omega) (by omega)) rfl
              (by simp [target, execPlain, rsp7, s8])
              (.nil _ (Sel.spIn_ofNat rsp8 (by omega) (by omega) (by omega))))
        rsp := rsp8
        kept := fun r member => by
          rcases List.mem_cons.mp member with rfl | member
          · simp [s8, MachState.setReg]
          · have hne : r ≠ .rsp ∧ r ≠ .rbp := by
              revert r
              decide
            simp [s8, s7, MachState.setReg, hne, z6.regs, member]
        regions := by simp [s8, s7, MachState.setReg, z6.mem]
        defined := fun a => by
          simp only [s8, s7, MachState.stored_undef, MachState.setReg]
          split <;> simp [z6.undef, ready.defined]
        world := by simp [s8, s7, MachState.setReg, z6.world]
        exitStatus := by simp [s8, s7, MachState.setReg, z6.exitStatus] }⟩

/-- Subtracting `rootReserve` from `rsp` and clearing `rax` finishes the prologue prefix. -/
private theorem prologue_reserve_clear {s : PrologueSite} (ready : PrologueReady s)
    {s6 s8 : MachState} (z6 : ZeroRegsOut (Reg.rbp :: calleeSaved) s.start s6)
    (link : PrologueLinkOut s s6 s8) : ∃ s10 : MachState, ProloguePrefixOut s s10 := by
  have reserve : reactorStack s.rootBytes = 8 + rootReserve s.rootBytes := rfl
  have below := ready.below
  have frame := ready.frame
  let rootAt := s.top - reactorStack s.rootBytes
  let s9 : MachState :=
    { s8.setReg .rsp
        (BitVec.ofNat 64 (s.top - 8) -
          BitVec.ofInt 64
            (rootReserve
              s.rootBytes)) with
      flags :=
        (AluOp.sub.eval (BitVec.ofNat 64 (s.top - 8))
            (BitVec.ofInt 64 (rootReserve s.rootBytes))).flags
      rip := s8.rip }
  let s10 : MachState := { s9.setReg .rax 0 with rip := s9.rip }
  have rsp9 : s9.regs .rsp = some (BitVec.ofNat 64 rootAt) := by
    have hsub :
      BitVec.ofNat 64 (s.top - 8) - BitVec.ofNat 64 (rootReserve s.rootBytes) =
        BitVec.ofNat 64 rootAt := by
      dsimp only [rootAt]
      rw [ofNat_sub_ofNat (by omega) (by omega), reserve]
      congr 1
      omega
    simp [s9, MachState.setReg, hsub]
  have rsp10 : s10.regs .rsp = some (BitVec.ofNat 64 rootAt) := by
    simpa [s10, MachState.setReg] using rsp9
  have tailRan :
    target.RunsIn rootAt s.top [.aluRI .sub .rsp (rootReserve s.rootBytes), .movRI .rax 0] s8 s10 :=
    .cons (Instr.aluRI .sub .rsp (rootReserve s.rootBytes)) _ s8 s9 s10
      (Sel.spIn_ofNat link.rsp (by omega) (by omega) (by omega)) rfl
      (by simp [target, execPlain, link.rsp, s9, AluOp.eval])
      (.cons (Instr.movRI .rax 0) ([] : List Instr) s9 s10 s10
        (Sel.spIn_ofNat rsp9 (by omega) (Nat.le_refl _) (by omega)) rfl rfl
        (.nil _ (Sel.spIn_ofNat rsp10 (by omega) (Nat.le_refl _) (by omega))))
  refine
    ⟨s10,
      { ran :=
          ((z6.straight.runsIn
                    (Sel.spIn_ofNat ready.rsp (by omega) (by omega) (Nat.le_refl _))).append
                link.ran).append
            tailRan
        rsp := rsp10
        rax := by simp [s10, MachState.setReg]
        kept := fun r member => by
          have hne : r ≠ .rax ∧ r ≠ .rsp := by
            revert r
            decide
          simpa [s10, s9, MachState.setReg, hne] using link.kept r member
        regions := link.regions
        defined := link.defined
        world := link.world
        exitStatus := link.exitStatus }⟩

/-- The first ten instructions of the reactor prologue zero the saved registers, push the null
frame link, reserve the root, and clear `rax`. -/
private theorem prologue_prefix {s : PrologueSite} (ready : PrologueReady s) :
    ∃ s10 : MachState, ProloguePrefixOut s s10 := by
  obtain ⟨s6, z6⟩ := zeroRegs_runs (Reg.rbp :: calleeSaved) s.start (by decide)
  obtain ⟨s8, link⟩ := prologue_push_link ready z6
  exact prologue_reserve_clear ready z6 link

/-- Adjacent zero-store ranges combine into one `ZeroStored` covering their union. -/
private theorem ZeroStored.append {s0 s1 s2 : MachState} {base len1 len2 : Nat}
    (h1 : ZeroStored s0 s1 base len1) (h2 : ZeroStored s1 s2 (base + len1) len2) :
    ZeroStored s0 s2 base (len1 + len2) :=
  ⟨h2.regs.trans h1.regs, h2.rip.trans h1.rip, h2.world.trans h1.world,
    h2.exitStatus.trans h1.exitStatus, h2.regions.trans h1.regions, fun a => by
    rw [h2.bytes, h1.bytes, Nat.add_assoc]
    exact ite_split (Nat.le_add_right _ _) (by omega), fun a => by
    rw [h2.undef, h1.undef, Nat.add_assoc]
    exact ite_split (Nat.le_add_right _ _) (by omega)⟩

/-- Zeroing the trailing `s.rootBytes % 8` bytes of the root runs the byte-store suffix of
`zeroRoot s.rootBytes`. -/
private theorem prologue_zero_tail {s : PrologueSite} (ready : PrologueReady s)
    {s10 s11 : MachState} (p10 : ProloguePrefixOut s s10)
    (words : ZeroStored s10 s11 (s.top - reactorStack s.rootBytes) (8 * (s.rootBytes / 8))) :
    ∃ s12 : MachState,
      target.RunsIn (s.top - reactorStack s.rootBytes) s.top
          (List.range (s.rootBytes % 8) |>.map fun i =>
            Instr.store8 { base := .rsp, disp := (8 * (s.rootBytes / 8) + i : Nat) } .rax)
          s11 s12 ∧
        ZeroStored s11 s12 (s.top - reactorStack s.rootBytes + 8 * (s.rootBytes / 8))
          (s.rootBytes % 8) := by
  have htop : s.top < 2 ^ 63 := ready.below
  have hframe : s.low + reactorStack s.rootBytes ≤ s.top := ready.frame
  have hres : s.rootBytes + 8 ≤ reactorStack s.rootBytes := by
    simp only [reactorStack, rootReserve, roundUp16]
    omega
  let rootAt := s.top - reactorStack s.rootBytes
  have hroot : s.low ≤ rootAt ∧ rootAt + s.rootBytes ≤ s.top := by
    dsimp only [rootAt]
    omega
  have rspNat : (BitVec.ofNat 64 rootAt).toNat = rootAt :=
    Backend.SelTarget.ofNat_toNat_of_lt (by omega)
  have stack10 : s10.mem.writable s.low (s.top - s.low) = true := by
    simpa [Memory.writable, p10.regions] using ready.stack
  obtain ⟨s12, run12, bytes⟩ :=
    zeroStores_runs
      { low := rootAt, high := s.top, start := 8 * (s.rootBytes / 8), width := 1
        store := Instr.store8, disp := fun i => 8 * (s.rootBytes / 8) + i, state := s11
        rsp := BitVec.ofNat 64 rootAt }
      { atDisp := fun _ => by
          dsimp only
          omega
        storeExec := fun st st' rip val m held stored => by simp [execPlain, held, stored]
        storePlain := fun _ => rfl
        held := by
          rw [words.regs]
          exact p10.rsp
        zero := by
          rw [words.regs]
          exact p10.rax
        inBounds := by
          dsimp only
          rw [rspNat]
          omega }
      (s.rootBytes % 8)
      (by
        dsimp only
        rw [rspNat]
        omega)
      (by
        dsimp only
        rw [rspNat]
        simpa [Memory.writable, words.regions] using
          Backend.SelTarget.writable_sub stack10 (at_ := rootAt + 8 * (s.rootBytes / 8)) (size :=
            1 * (s.rootBytes % 8)) (by omega) (by omega))
  dsimp only at bytes
  rw [rspNat, Nat.one_mul] at bytes
  exact ⟨s12, run12, bytes⟩

/-- Zeroing the word-aligned prefix and trailing bytes of the root runs `zeroRoot s.rootBytes`
and clears all `s.rootBytes` bytes starting at `s.top - reactorStack s.rootBytes`. -/
private theorem prologue_zero_root {s : PrologueSite} (ready : PrologueReady s) {s10 : MachState}
    (p10 : ProloguePrefixOut s s10) :
    ∃ final : MachState,
      target.RunsIn (s.top - reactorStack s.rootBytes) s.top (zeroRoot s.rootBytes) s10 final ∧
        ZeroStored s10 final (s.top - reactorStack s.rootBytes) s.rootBytes := by
  have htop : s.top < 2 ^ 63 := ready.below
  have hframe : s.low + reactorStack s.rootBytes ≤ s.top := ready.frame
  have hres : s.rootBytes + 8 ≤ reactorStack s.rootBytes := by
    simp only [reactorStack, rootReserve, roundUp16]
    omega
  let rootAt := s.top - reactorStack s.rootBytes
  have hroot : s.low ≤ rootAt ∧ rootAt + s.rootBytes ≤ s.top := by
    dsimp only [rootAt]
    omega
  have rspNat : (BitVec.ofNat 64 rootAt).toNat = rootAt :=
    Backend.SelTarget.ofNat_toNat_of_lt (by omega)
  have stack10 : s10.mem.writable s.low (s.top - s.low) = true := by
    simpa [Memory.writable, p10.regions] using ready.stack
  obtain ⟨s11, run11, words⟩ :=
    zeroStores_runs
      { low := rootAt, high := s.top, start := 0, width := 8, store := Instr.store64
        disp := fun i => 8 * i, state := s10, rsp := BitVec.ofNat 64 rootAt }
      { atDisp := fun _ => by
          dsimp only
          omega
        storeExec := fun st st' rip val m held stored => by simp [execPlain, held, stored]
        storePlain := fun _ => rfl
        held := p10.rsp, zero := p10.rax
        inBounds := by
          dsimp only
          rw [rspNat]
          omega }
      (s.rootBytes / 8)
      (by
        dsimp only
        rw [rspNat]
        omega)
      (by
        dsimp only
        rw [rspNat]
        exact Backend.SelTarget.writable_sub stack10 (by omega) (by omega))
  dsimp only at words
  rw [rspNat, Nat.add_zero] at words
  obtain ⟨s12, run12, bytes⟩ := prologue_zero_tail ready p10 words
  have hsum : 8 * (s.rootBytes / 8) + s.rootBytes % 8 = s.rootBytes := by omega
  refine ⟨s12, run11.append run12, ?_⟩
  have happ := words.append bytes
  rw [hsum] at happ
  exact happ

/-- The reactor's prologue runs from a state whose `rsp` is at the top of a writable stack with no
undefined byte: it keeps `rsp` between the root and the top of the stack, and ends with `rsp` at
the root, `rbp` and the callee-saved registers defined, the root's bytes zero, no byte undefined,
and the regions, the events and the exit status kept. -/
public theorem prologue_state {s : PrologueSite} (ready : PrologueReady s) :
    ∃ final, PrologueOut s final := by
  obtain ⟨s10, p10⟩ := prologue_prefix ready
  obtain ⟨final, runZero, z⟩ := prologue_zero_root ready p10
  refine
    ⟨final, p10.ran.append runZero, by rw [z.regs, p10.rsp], fun r member => by
      rw [z.regs]
      exact p10.kept r member, by rw [z.regions, p10.regions], fun a => by
      rw [z.undef]
      split
      · rfl
      · exact p10.defined a, by rw [z.world, p10.world], by rw [z.exitStatus, p10.exitStatus],
      readBytes_zero_of fun a lo hi => by
        rw [z.bytes]
        have hmem :
          s.top - reactorStack s.rootBytes ≤ a ∧
            a < s.top - reactorStack s.rootBytes + s.rootBytes :=
          ⟨lo, hi⟩
        simp [hmem]⟩

/-! ## The reactor's code placed -/

/-- The reactor's code is placed in any memory that holds the program's code. -/
private theorem reactor_placed {run : HeadlineRun} (code : ReactorCode link run) {mem : Memory}
    (codeIn : link.CodeIn (run.env link) mem code.placement.code) :
    target.Placed (run.env link) code.placement (reactorInstrs run.stub) code.asm mem :=
  ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, codeIn⟩

/-- Named view of a bounded `stepN` transition keeping the stack pointer inside `[low, high]`.
This is proof-only evidence. -/
public structure StepWithinOut {t : Backend.SelTarget} (env : t.Env) (state next : t.State)
    (bound low high steps : Nat) : Prop where
  /-- step count does not exceed `bound` -/
  fewer : steps ≤ bound
  /-- stepping `steps` times reaches `next` -/
  ran : t.stepN env steps state = some next
  /-- the stack pointer stays within `[low, high]` throughout -/
  within : t.SpWithin env state steps low high

/-- A bounded `stepN` witness with `SpWithin` unpacks into `StepWithinOut`. -/
public theorem stepWithin_of {t : Backend.SelTarget} {env : t.Env} {state next : t.State}
    {bound low high : Nat}
    (h :
      ∃ steps,
        steps ≤ bound ∧ t.stepN env steps state = some next ∧ t.SpWithin env state steps low high) :
    ∃ steps, StepWithinOut env state next bound low high steps := by
  obtain ⟨steps, hbody⟩ := h
  exact ⟨steps, by constructor <;> simp_all⟩

/-- Named view of `Loader.StackPlaced residue` for a loaded headline image. This is proof-only
evidence. -/
public structure LoadedStackInfo (residue : Nat) (run : HeadlineRun) : Prop where
  /-- `stackTop` has alignment `residue` modulo 16 -/
  aligned : run.config.stackTop % 16 = residue
  /-- `stackSize` does not exceed `stackTop` -/
  sized : run.config.stackSize ≤ run.config.stackTop
  /-- at least 4096 bytes lie below `stackTop - stackSize` -/
  low : 4096 ≤ run.config.stackTop - run.config.stackSize
  /-- `stackTop` fits within `2 ^ 47` -/
  below : run.config.stackTop ≤ 2 ^ 47
  /-- loaded initial stack pointer equals `stackTop` -/
  pointer : run.loaded.stackPointer = run.config.stackTop
  /-- loaded stack memory region is writable -/
  writable :
    run.loaded.memory.writable (run.config.stackTop - run.config.stackSize) run.config.stackSize =
      true

/-- `Loader.StackPlaced` unpacks into `LoadedStackInfo`. -/
public theorem loadedStackInfo_of {residue : Nat} {run : HeadlineRun}
    (h : Loader.StackPlaced residue run.config run.loaded) : LoadedStackInfo residue run := by
  unfold Loader.StackPlaced at h
  constructor <;> simp_all

/-- `load_stack` yields `LoadedStackInfo 0` for the loaded ELF image. -/
private theorem load_stack_info {run : HeadlineRun} (assumptions : run.Assumptions link.target) :
    LoadedStackInfo 0 run :=
  loadedStackInfo_of (load_stack (L := link) assumptions.loads)

/-- The root's address is a multiple of 16, since the top of the stack and the reactor's frame
are. -/
private theorem reactor_aligned {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) : run.rootAddr link % 16 = 0 := by
  have info := load_stack_info assumptions
  have aligned := info.aligned
  have sized := info.sized
  have fits := code.initCode.fits
  simp only [HeadlineRun.rootAddr, reactorStack, rootReserve, roundUp16] at *
  omega

/-- The loop's label takes no bytes, so it sits where the move after it does. -/
private theorem reactor_addr_loop {run : HeadlineRun} (code : ReactorCode link run) :
    codeAddr code.placement code.asm (loopIndex run.rootBytes) =
      codeAddr code.placement code.asm (loopIndex run.rootBytes + 1) := by
  have assembled : assemble (reactorInstrs run.stub) = .ok code.asm := by
    simpa only [X64.target_assemble, X64.link_reactorInstrs, show link.width = .w64 from rfl] using
      code.assembled
  have asmLayout := X64.AsmOut.layout_of_holds code.asm _ (assemble_holds _ _ assembled)
  have ok := asmLayout.instrOk (loopIndex run.rootBytes) (.label 0) (reactorInstrs_tail run.stub 2)
  simp only [X64.AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq] at ok
  simp only [codeAddr, ok.1]

/-! ## The calls and the loop -/

/-- Inputs describing a move-and-call sequence entering a reactor callee for link target `L`. This
is data. -/
public structure ReactorEnterSite (L : LinkTarget) (run : HeadlineRun)
    (code : ReactorCode L run) where
  /-- target callee, `init` or `step` -/
  callee : Callee
  /-- current machine state in the reactor frame -/
  state : L.State
  /-- index of `mov rdi, rsp` in `reactorInstrs run.stub` -/
  pc : Nat

/-- Preconditions for stepping a move-and-call sequence into `s.callee`, where `off` is the number
of leading instructions before `reactorInstrs run.stub`. This is proof-only evidence. -/
public structure ReactorEnterReady {L : LinkTarget} {run : HeadlineRun} {code : ReactorCode L run}
    (s : ReactorEnterSite L run code) (off : Nat) : Prop where
  /-- the call target is reachable in the linked image -/
  reaches : code.CallReaches s.callee
  /-- `s.state` satisfies `code.InFrame` -/
  frame : code.InFrame s.state
  /-- `rip` points to the move instruction at `s.pc + off` -/
  atMove : L.pc s.state = codeAddr code.placement code.asm (s.pc + off) L.wordBits
  /-- `mov rdi, rsp` sits at `s.pc` in `reactorInstrs run.stub` -/
  getMove : (reactorInstrs run.stub)[s.pc]? = some (.movRR .rdi .rsp)
  /-- `call s.callee.sym` sits at `s.pc + 1` in `reactorInstrs run.stub` -/
  getCall : (reactorInstrs run.stub)[s.pc + 1]? = some (.call s.callee.sym)

/-- Outcome of stepping a move-and-call sequence into `s.callee`, where `off` is the number of
leading instructions before `reactorInstrs run.stub`. This is proof-only evidence. -/
public structure ReactorEnterOut {L : LinkTarget} {run : HeadlineRun} {code : ReactorCode L run}
    (s : ReactorEnterSite L run code) (off steps : Nat) (entry : L.State) : Prop where
  /-- at least one step is taken -/
  positive : 0 < steps
  /-- at most two steps are taken -/
  fewer : steps ≤ 2
  /-- stepping `steps` times reaches `entry` -/
  ran : L.stepN (run.env L) steps s.state = some entry
  /-- `entry` has entered `s.callee` with the return address at `s.pc + off + 2` -/
  entered :
    code.Entered s.callee (codeAddr code.placement code.asm (s.pc + off + 2) L.wordBits) entry
  /-- world state is preserved -/
  world : L.world entry = L.world s.state
  /-- every byte from `run.rootAddr L` up is preserved -/
  bytes : ∀ a, run.rootAddr L ≤ a → (L.mem entry).bytes a = (L.mem s.state).bytes a
  /-- `rsp` stays within `[rootAddr - 8, rootAddr]` throughout -/
  within : L.SpWithin (run.env L) s.state steps (run.rootAddr L - 8) (run.rootAddr L)

/-- The reactor's move and call enter the callee. From a state in the reactor's frame at the move
of `rsp` into `rdi`, the move and the call after it take at most two steps and enter the callee
under the C convention with the root's address as the one argument word, keeping the events and
every byte from the root up. -/
private theorem reactor_enter {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    {code : ReactorCode link run} {s : ReactorEnterSite link run code}
    (ready : ReactorEnterReady s 0) :
    ∃ (steps : Nat) (entry : MachState), ReactorEnterOut s 0 steps entry := by
  have fits := code.stackFits link_facts frameHoldsRoot assumptions
  have below := fits.below
  have root := fits.root
  let mid0 : MachState :=
    { s.state.setReg .rdi (BitVec.ofNat 64 (run.rootAddr link)) with rip := s.state.rip }
  let mid : MachState := target.withPc mid0 (codeAddr code.placement code.asm (s.pc + 1))
  have sp : s.state.regs .rsp = some (BitVec.ofNat 64 (run.rootAddr link)) := ready.frame.sp
  have frameMid : code.InFrame mid :=
    ⟨ready.frame.running, by simp [target, mid, mid0, MachState.setReg, sp], fun (r : Reg) m => by
      have hne : r ≠ .rdi := fun h => by
        subst h
        change Reg.rdi ∈ [Reg.rbp, .rbx, .r12, .r13, .r14, .r15] at m
        exact absurd m (by decide)
      simpa [target, mid, mid0, MachState.setReg, hne] using ready.frame.kept r m,
      ready.frame.stack, ready.frame.defined, ready.frame.code⟩
  have spIn (st : MachState) (h : st.regs .rsp = some (BitVec.ofNat 64 (run.rootAddr link))) :
    link.SpIn (run.rootAddr link - 8) (run.rootAddr link) st :=
    Sel.spIn_ofNat h (by omega) (by omega) (by omega)
  obtain ⟨first, movOut⟩ :=
    stepWithin_of
      ((Sel.oneStep (run.env link) code.placement _ code.asm s.state s.pc _ mid0
            (reactor_placed code ready.frame.code) ready.frame.running ready.atMove ready.getMove
            rfl (by simp [target, mid0, execPlain, sp])).within
        (spIn _ sp) (spIn _ frameMid.sp))
  obtain ⟨entry, callOut⟩ :=
    ReactorCode.call_enters
      ⟨Sel.laws, Sel.patterns, fits, reactor_aligned assumptions code, by decide⟩ code
      ⟨ready.reaches, frameMid, rfl, ready.getCall,
        ⟨.rdi, rfl, by simp [target, mid, mid0, MachState.setReg]⟩⟩
  have hf := movOut.fewer
  refine
    ⟨first + 1, entry, by omega, by omega, ?_, callOut.entered, callOut.world, callOut.memKept,
      SpWithin.append movOut.within ⟨_, movOut.ran, callOut.spWithin⟩⟩
  rw [Backend.SelTarget.stepN_add target (run.env link) first 1 s.state, movOut.ran,
    Option.bind_some]
  simpa [target, mid, Backend.SelTarget.stepN] using callOut.stepped

/-- Outcome of running the Linux reactor prologue from `startState run.loaded`. This is proof-only
evidence. -/
private structure ReactorPrologueOut (run : HeadlineRun) (code : ReactorCode link run)
    (steps1 : Nat) (final : MachState) : Prop where
  /-- step count does not exceed the prologue instruction count -/
  fewer : steps1 ≤ (prologue run.rootBytes).length
  /-- stepping `steps1` times reaches `final` at `initIndex run.rootBytes` -/
  ran :
    link.stepN (run.env link) steps1 (startState run.loaded) =
      some (target.withPc final (codeAddr code.placement code.asm (initIndex run.rootBytes)))
  /-- the reached state satisfies `code.InFrame` -/
  inFrame :
    code.InFrame (target.withPc final (codeAddr code.placement code.asm (initIndex run.rootBytes)))
  /-- the prologue preserves the event log -/
  world : final.world = (startState run.loaded).world
  /-- the root bytes are zeroed -/
  rootZero : final.mem.readBytes (run.rootAddr link) run.rootBytes = List.replicate run.rootBytes 0
  /-- `rsp` stays within `[rootAddr, stackTop]` throughout -/
  within :
    link.SpWithin (run.env link) (startState run.loaded) steps1 (run.rootAddr link)
      run.config.stackTop

/-- Running the x86-64 Linux reactor prologue from `startState run.loaded` reaches `code.InFrame`
with the root region zeroed. -/
private theorem reactor_initPrologue {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) :
    ∃ (steps1 : Nat) (final : MachState), ReactorPrologueOut run code steps1 final := by
  have info := load_stack_info assumptions
  have sized := info.sized
  have pointer := info.pointer
  have writable := info.writable
  have hsf := code.stackFits link_facts frameHoldsRoot assumptions
  have belowBits := hsf.belowBits
  have below := hsf.below
  have frameFits := hsf.frame
  have stubFits := code.initCode.fits
  simp only [HeadlineRun.rootAddr, HeadlineRun.stackLow,
    show link.width = .w64 from rfl] at frameFits stubFits
  have stackStart :
    (startState run.loaded).mem.writable run.stackLow (run.config.stackTop - run.stackLow) =
      true := by
    show
      run.loaded.memory.writable (run.config.stackTop - run.config.stackSize)
          (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) =
        true
    rwa [show
        run.config.stackTop - (run.config.stackTop - run.config.stackSize) = run.config.stackSize by
        omega]
  obtain ⟨final, pro⟩ :=
    prologue_state (s :=
      { start := startState run.loaded
        top := run.config.stackTop
        low := run.stackLow
        rootBytes := run.rootBytes })
      { rsp := by simp [startState, pointer]
        below := by
          dsimp only
          omega
        frame := by
          simp only [HeadlineRun.stackLow]
          omega
        stack := stackStart
        defined := fun _ => rfl }
  obtain ⟨steps1, run1⟩ :=
    stepWithin_of
      (Backend.SelTarget.RunsIn.machine_le Sel.laws Sel.oneStep (site :=
        ⟨run.env X64.link, code.placement, reactorInstrs run.stub, code.asm,
          run.config.stackTop - reactorStack run.stub.rootBytes, run.config.stackTop⟩)
        (slice := ⟨prologue run.stub.rootBytes, 0, startState run.loaded, final⟩)
        ⟨pro.ran, reactorInstrs_pieceAt run.stub, reactor_placed code code.codeIn, rfl⟩)
  have hstartPc :
    target.withPc (startState run.loaded) (codeAddr code.placement code.asm 0) =
      startState run.loaded := by
    erw [code.start]
    rfl
  have ran1 := run1.ran
  have within1 := run1.within
  erw [hstartPc] at ran1 within1
  rw [Nat.zero_add] at ran1
  have frame1 :
    code.InFrame
      (target.withPc final (codeAddr code.placement code.asm (initIndex run.rootBytes))) :=
    ⟨pro.exitStatus, pro.rsp, pro.kept, by
      simpa [target, Memory.writable, pro.regions] using stackStart, pro.defined,
      code.codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN Sel.laws _ ran1)⟩
  exact ⟨steps1, final, run1.fewer, ran1, frame1, pro.world, pro.rootZero, within1⟩

/-- Outcome of running the x86-64 Linux reactor prologue and initial call into `code.init`. This is
proof-only evidence. -/
private structure InitEntersOut {run : HeadlineRun} (code : ReactorCode link run) (steps : Nat)
    (entry : MachState) : Prop where
  /-- at least one step is taken -/
  positive : 0 < steps
  /-- `steps` obeys the stub prologue-and-call step bound -/
  fewer : steps ≤ (link.stubSteps run.rootBytes).1
  /-- stepping `steps` times from the start state reaches `entry` -/
  ran : link.stepN (run.env link) steps (link.start run.loaded) = some entry
  /-- `entry` has entered `code.init` with return address at `loopIndex run.rootBytes` -/
  entered :
    code.Entered code.init (codeAddr code.placement code.asm (loopIndex run.rootBytes)) entry
  /-- world state matches the initial world -/
  world : link.world entry = link.world (link.start run.loaded)
  /-- the root region in `entry` is zero-initialized -/
  rootZero :
    (link.mem entry).readBytes (run.rootAddr link) run.rootBytes = List.replicate run.rootBytes 0
  /-- `rsp` stays within `[rootAddr - retBytes, stackTop]` throughout -/
  within :
    link.SpWithin (run.env link) (link.start run.loaded) steps (run.rootAddr link - link.retBytes)
      run.config.stackTop

/-- The x86-64 Linux reactor prologue and initial call enter `code.init` within the stub step
bound. -/
private theorem reactor_initEnters {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) (reaches : code.CallReaches code.init) :
    ∃ (steps : Nat) (entry : MachState), InitEntersOut code steps entry := by
  have hsf := code.stackFits link_facts frameHoldsRoot assumptions
  have root := hsf.root
  obtain ⟨steps1, final, pro⟩ := reactor_initPrologue assumptions code
  obtain ⟨steps2, entry, ent⟩ :=
    reactor_enter assumptions (s := ⟨_, _, initIndex run.rootBytes⟩)
      { reaches
        frame := pro.inFrame
        atMove := rfl
        getMove := reactorInstrs_tail run.stub 0
        getCall := by
          rw [code.initSym]
          exact reactorInstrs_tail run.stub 1 }
  have hpos := ent.positive
  have hfew := ent.fewer
  refine
    ⟨steps1 + steps2, entry, by omega, by
      have hle := Nat.le_trans pro.fewer (Nat.le_of_eq (prologue_length run.rootBytes))
      simp only [reactorSteps]
      omega, by
      rw [Backend.SelTarget.stepN_add target (run.env X64.link) steps1 steps2 _, pro.ran,
        Option.bind_some]
      exact ent.ran, ent.entered, ent.world.trans pro.world,
      (Memory.readBytes_congr fun i _ => ent.bytes _ (Nat.le_add_right _ _)).trans pro.rootZero,
      SpWithin.append
        (pro.within.widen
          (by
            simp only [HeadlineRun.rootAddr, show X64.link.width = .w64 from rfl,
              show target.retBytes = 8 from rfl]
            omega)
          (Nat.le_refl _))
        ⟨_, pro.ran,
          ent.within.widen
            (by
              simp only [target]
              omega)
            (by
              simp only [HeadlineRun.rootAddr]
              omega)⟩⟩

end Millipede.X64

namespace Millipede.Link

open X64
open Millipede.Backend (roundUp16)
open Millipede.Backend.SelTarget (SpWithin)

/-- x86-64 runs its own reactor. The prologue is `reactor_initPrologue`, the move of the root's
address and the call of `init` or `step` are `reactor_enter`, and the jump back to the loop's label
is one step of `Sel.codeStep`. -/
public def X64.reactorRun : ReactorRun X64.link where
  loopAddr {run} code :=
    Backend.SelTarget.codeAddr code.placement code.asm (loopIndex run.rootBytes)
  stepRet {run} code :=
    Backend.SelTarget.codeAddr code.placement code.asm (loopIndex run.rootBytes + 3)
  tailSteps _ := 1
  frameHoldsRoot := X64.frameHoldsRoot
  start {run} assumptions := by
    have info := load_stack_info assumptions
    exact
      ⟨rfl, rfl, by
        show (startState run.loaded).regs .rsp = _
        simp [startState, info.pointer]
        rfl⟩
  initEnters {run} assumptions code reaches := by
    obtain ⟨steps, entry, out⟩ := reactor_initEnters assumptions code reaches
    exact
      ⟨steps, entry, out.positive, out.fewer, out.ran, out.entered, out.world, out.rootZero,
        out.within⟩
  stepEnters {run} assumptions code reaches state frame atLoop := by
    obtain ⟨steps, entry, ent⟩ :=
      reactor_enter assumptions (s := ⟨_, state, loopIndex run.rootBytes + 1⟩)
        { reaches
          frame
          atMove := atLoop.trans (reactor_addr_loop code)
          getMove := reactorInstrs_tail run.stub 3
          getCall := by
            rw [code.stepSym]
            exact reactorInstrs_tail run.stub 4 }
    have hfew := ent.fewer
    exact
      ⟨steps, entry, ent.positive, by
        simp only [reactorSteps]
        show steps + 1 ≤ 3
        omega, ent.ran, ent.entered, ent.world, ent.bytes, ent.within⟩
  stepReturns {run} assumptions code state frame atRet := by
    have hsf := code.stackFits link_facts frameHoldsRoot assumptions
    have below := hsf.below
    have root := hsf.root
    have jumpAt :
      (reactorInstrs run.stub : List target.Instr)[loopIndex run.rootBytes + 3]? = some (.jmp 0) :=
      reactorInstrs_tail run.stub 5
    have stepped :
      target.stepCode (reactorInstrs run.stub) (loopIndex run.rootBytes + 3) state =
        some { pc := loopIndex run.rootBytes, state } := by
      unfold Backend.SelTarget.stepCode
      erw [jumpAt]
      dsimp only [target, ctlOf]
      erw [reactorInstrs_labelIndex]
      rfl
    have spAt :=
      Sel.spIn_ofNat frame.sp
        (by
          simp only [HeadlineRun.rootAddr] at *
          omega)
        (Nat.le_refl _) (Nat.le_refl _)
    obtain ⟨steps, csOut⟩ :=
      stepWithin_of
        ((Sel.codeStep
              { env := run.env X64.link
                placement := code.placement
                instrs := reactorInstrs run.stub
                asm := code.asm
                state
                pc := loopIndex run.rootBytes + 3
                next := { pc := loopIndex run.rootBytes, state } }
              { placed := reactor_placed code frame.code
                running := frame.running
                rip := atRet
                stepped }).within
          spAt spAt)
    exact
      ⟨steps, _, csOut.fewer, csOut.ran,
        ⟨frame.running, frame.sp, frame.kept, frame.stack, frame.defined, frame.code⟩, rfl, rfl,
        rfl, csOut.within⟩

/-- The machine's call of C on x86-64 is Core's extern call. The entry the table marks at an
address for a symbol and signature is `CEntry.ofSig` of them, and the target's call of it means
`cCallMeaning`, so `Pending.CCall.of_table` gives the claim. -/
public theorem Compose.x64_ccall : Pending.CCall.Statement X64.link :=
  Pending.CCall.of_table X64.cEntryAt (fun _env _addr _sym _sig made => made)
    (fun _env _entry => rfl)

/-- The headline theorem of x86-64 Linux: `Compose.link_headline` for `X64.link`, whose machine
`reactorSim` proves simulates the source reactor. -/
public theorem Compose.x64_headline : Headline.Statement X64.linux :=
  Compose.link_headline X64.link_facts (fun h => reactorSim X64.link_facts X64.reactorRun h)

end Millipede.Link
