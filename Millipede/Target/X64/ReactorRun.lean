module

public import Millipede.Link.ReactorCall
public import Millipede.Link.Built
import Millipede.Backend.ReactorMem
public import Millipede.Target.X64.LinkFacts
public import Millipede.Target.X64.CallEntry

/-!
# The x86-64 reactor's run

`X64.reactorRun` proves `ReactorRun X64.link`: the run of the instructions of `X64.reactorInstrs`
on the x86-64 machine model. The prologue sets `rbp` and the callee-saved registers to zero via
`ReactorMem.ZeroRegsSpec`, pushes `rbp` as the null link, reserves the root and sets it to zero via
`ReactorMem.ZeroLoop`, and is a run of plain instructions, `prologue_state`, whose steps
`RunsIn.machine_le` counts via `StubCore.prologueMachine`. The call of `init` or `step` moves the
root's address into `rdi`, which is one step, and then calls, which is `ReactorCode.call_enters` of
`Link/ReactorCall.lean` for the target's `call_step`. The jump back to the loop is `Sel.codeStep`.
`Compose.x64_headline` is the headline theorem of x86-64 Linux, `Compose.link_headline` for
`X64.link` with the simulation `reactorSim` builds from `reactorRun`.
-/

namespace Millipede.X64

open Millipede.Backend (roundUp16)
open Millipede.Backend.ReactorMem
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
  /-- the stored bytes are zero and regions and other bytes are kept -/
  zeroMem : ZeroMem state.mem next.mem addr width
  /-- the stored bytes are defined and the others keep their marks -/
  zeroUndef : ZeroUndef state.undef next.undef addr width

/-- Adjacent zero-store ranges combine into one `ZeroStored` covering their union. -/
private theorem ZeroStored.append {s0 s1 s2 : MachState} {base len1 len2 : Nat}
    (h1 : ZeroStored s0 s1 base len1) (h2 : ZeroStored s1 s2 (base + len1) len2) :
    ZeroStored s0 s2 base (len1 + len2) :=
  ⟨h2.regs.trans h1.regs, h2.rip.trans h1.rip, h2.world.trans h1.world,
    h2.exitStatus.trans h1.exitStatus, h1.zeroMem.append h2.zeroMem,
    h1.zeroUndef.append h2.zeroUndef⟩

/-- A store of zero of `width` bytes at `[rsp + offset]`, which may be written. -/
private theorem store_zero {state : MachState} {rsp : BitVec 64} {offset width : Nat}
    (held : state.regs .rsp = some rsp) (fits : rsp.toNat + offset < 2 ^ 64)
    (writable : state.mem.writable (rsp.toNat + offset) width = true) :
    ∃ next,
      state.store width { base := .rsp, disp := (offset : Int) } 0 = some next ∧
        ZeroStored state next (rsp.toNat + offset) width :=
  ⟨state.stored width (rsp.toNat + offset) 0, by
    simp only [MachState.store, MachState.addr_rsp held offset fits]
    exact MachState.storeAt_some 0 writable, rfl, rfl, rfl, rfl,
    ZeroMem.of_writeNat state.mem (rsp.toNat + offset) width,
    ⟨fun a => MachState.stored_undef state width (rsp.toNat + offset) 0 a⟩⟩

/-- Parameters and preconditions for a sequence of zero stores from `rax` into
`[rsp + start + width * i]`. This mixes data parameters with proof-only obligations. -/
private structure ZeroStoreSpec (count : Nat) where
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
  /-- `disp i` equals `start + width * i` -/
  atDisp : ∀ i, disp i = ((start + width * i : Nat) : Int)
  /-- `store` executes by storing `rax` at `width` bytes -/
  storeExec :
    ∀ (state st : MachState) (rip value : BitVec 64) (m : Mem),
      state.regs .rax = some value →
        state.store width m value = some st →
        execPlain state rip (store m .rax) = some { st with rip := rip }
  /-- `store` is a plain instruction -/
  storePlain : ∀ m, ctlOf (store m .rax) = .plain
  /-- `rsp` holds `rsp` in `state` -/
  held : state.regs .rsp = some rsp
  /-- `rax` holds zero in `state` -/
  zero : state.regs .rax = some 0
  /-- `rsp` lies within `[low, high]` -/
  inBounds : low ≤ rsp.toNat ∧ rsp.toNat ≤ high
  /-- the zeroed range fits below `2 ^ 64` -/
  fits : rsp.toNat + start + width * count < 2 ^ 64
  /-- the zeroed range is writable in `state` -/
  writable : state.mem.writable (rsp.toNat + start) (width * count) = true

/-- A run of stores of zero, `op.width` bytes each, at `[rsp + op.start + op.width * i]` for
`i < count` sets the bytes they cover to zero and keeps everything else except clearing their
undefinedness marks. -/
private theorem zeroStores_runs {count : Nat} (op : ZeroStoreSpec count) :
    ∃ next : MachState,
      target.RunsIn op.low op.high
          ((List.range count).map fun i => op.store { base := .rsp, disp := op.disp i } .rax :
            List Instr)
          op.state next ∧
        ZeroStored op.state next (op.rsp.toNat + op.start) (op.width * count) := by
  let loop : ZeroLoop MachState :=
    { memOf := MachState.mem
      start := op.state
      base := op.rsp.toNat + op.start
      stride := op.width
      limit := 2 ^ 64
      Rel := fun iter cur =>
        target.RunsIn op.low op.high
            ((List.range iter).map fun i => op.store { base := .rsp, disp := op.disp i } .rax :
              List Instr)
            op.state cur ∧
          ZeroStored op.state cur (op.rsp.toNat + op.start) (op.width * iter)
      rel_zero :=
        ⟨.nil _ ⟨op.rsp, op.held, op.inBounds⟩, rfl, rfl, rfl, rfl, ZeroMem.refl _ _,
          ZeroUndef.refl _ _⟩
      step := fun iter mid hRel _ hFits hWr => by
        obtain ⟨hRun, hStored⟩ := hRel
        have heldM : mid.regs .rsp = some op.rsp := by
          rw [hStored.regs]
          exact op.held
        have zeroM : mid.regs .rax = some 0 := by
          rw [hStored.regs]
          exact op.zero
        obtain ⟨next, storeOk, last⟩ :=
          store_zero (offset := op.start + op.width * iter) heldM (by omega)
            (by simpa [Nat.add_assoc] using hWr)
        rw [← op.atDisp] at storeOk
        have heldNext : next.regs .rsp = some op.rsp := by
          rw [last.regs]
          exact heldM
        have last' :
          ZeroStored mid { next with rip := mid.rip } (op.rsp.toNat + op.start + op.width * iter)
            op.width :=
          ⟨last.regs, rfl, last.world, last.exitStatus, by simpa [Nat.add_assoc] using last.zeroMem,
            by simpa [Nat.add_assoc] using last.zeroUndef⟩
        refine
          ⟨{ next with rip := mid.rip },
            ⟨by
              rw [List.range_succ, List.map_append, List.map_singleton]
              exact
                hRun.append
                  (.cons (t := target) (op.store { base := .rsp, disp := op.disp iter } .rax)
                    ([] : List Instr) mid { next with rip := mid.rip } { next with rip := mid.rip }
                    ⟨op.rsp, heldM, op.inBounds⟩ (op.storePlain _)
                    (op.storeExec mid next mid.rip 0 _ zeroM storeOk)
                    (.nil _ ⟨op.rsp, heldNext, op.inBounds⟩)),
              by
              rw [Nat.mul_succ]
              exact hStored.append last'⟩,
            last'.zeroMem⟩ }
  exact (loop.run count op.fits op.writable).imp fun _ h => h.1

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

/-- Straight-line register-zeroing specification for x86-64 `mov r, 0`. -/
private abbrev zeroRegsSpec : ZeroRegsSpec target where
  zeroInstr r := .movRI r 0
  setZero state r := { state.setReg r 0 with rip := state.rip }
  step_straight state r hne := by
    have hne' : r ≠ .rsp := hne
    refine straight_single rfl rfl ?_
    simp only [target, MachState.setReg]
    exact ite_eq_right hne'.symm
  regs_setZero state r other := by
    simp [target, MachState.setReg]
    rfl
  mem_setZero _ _ := rfl
  undef_setZero _ _ := rfl
  world_setZero _ _ := rfl
  exitStatus_setZero _ _ := rfl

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
    (z6 : ZeroRegsOut zeroRegsSpec (Reg.rbp :: calleeSaved) s.start s6) :
    ∃ s8 : MachState, PrologueLinkOut s s6 s8 := by
  have reserve : reactorStack s.rootBytes = 8 + rootReserve s.rootBytes := rfl
  have below := ready.below
  have frame := ready.frame
  have rsp6 : s6.regs .rsp = some (BitVec.ofNat 64 s.top) := by
    have h := z6.regs .rsp
    simp [target, calleeSaved, ready.rsp] at h
    exact h
  have minus8 : BitVec.ofNat 64 s.top - 8 = BitVec.ofNat 64 (s.top - 8) :=
    ofNat_sub_ofNat (b := 8) (by omega) (by omega)
  have pushed :=
    push_eq 0 rsp6
      (by
        rw [minus8, Backend.SelTarget.ofNat_toNat_of_lt (by omega),
          show s6.mem = s.start.mem from z6.mem]
        exact Backend.SelTarget.writable_sub ready.stack (by omega) (by omega))
  simp only [MachState.push] at pushed
  have rbp6 : s6.regs .rbp = some 0 := z6.mem_zero List.mem_cons_self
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
            have hz : s6.regs r = some 0 := z6.mem_zero (List.mem_cons_of_mem _ member)
            simp [s8, s7, MachState.setReg, hne, hz]
        regions := by simp [s8, s7, MachState.setReg, show s6.mem = s.start.mem from z6.mem]
        defined := fun a => by
          simp only [s8, s7, MachState.stored_undef, MachState.setReg]
          split <;> simp [show s6.undef = s.start.undef from z6.undef, ready.defined]
        world := by simp [s8, s7, MachState.setReg, show s6.world = s.start.world from z6.world]
        exitStatus := by
          simp [s8, s7, MachState.setReg,
            show s6.exitStatus = s.start.exitStatus from z6.exitStatus] }⟩

/-- Subtracting `rootReserve` from `rsp` and clearing `rax` finishes the prologue prefix. -/
private theorem prologue_reserve_clear {s : PrologueSite} (ready : PrologueReady s)
    {s6 s8 : MachState} (z6 : ZeroRegsOut zeroRegsSpec (Reg.rbp :: calleeSaved) s.start s6)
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

/-- Zeroing the word-aligned prefix and trailing bytes of the root runs `zeroRoot s.rootBytes`
and clears all `s.rootBytes` bytes starting at `s.top - reactorStack s.rootBytes`. -/
private theorem prologue_zero_root {s : PrologueSite} (ready : PrologueReady s) {s10 : MachState}
    (p10 : ProloguePrefixOut s s10) :
    ∃ final : MachState,
      target.RunsIn (s.top - reactorStack s.rootBytes) s.top (zeroRoot s.rootBytes) s10 final ∧
        ZeroStored s10 final (s.top - reactorStack s.rootBytes) s.rootBytes := by
  have htop := ready.below
  have hframe := ready.frame
  have hres : s.rootBytes + 8 ≤ reactorStack s.rootBytes := by
    simp only [reactorStack, rootReserve, roundUp16]
    omega
  let rootAt := s.top - reactorStack s.rootBytes
  have rspNat : (BitVec.ofNat 64 rootAt).toNat = rootAt :=
    Backend.SelTarget.ofNat_toNat_of_lt (by omega)
  have stack10 : s10.mem.writable s.low (s.top - s.low) = true :=
    writable_of_regions p10.regions ready.stack (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨s11, run11, words⟩ :=
    zeroStores_runs (count := s.rootBytes / 8)
      { low := rootAt, high := s.top, start := 0, width := 8, store := Instr.store64
        disp := fun i => 8 * i, state := s10, rsp := BitVec.ofNat 64 rootAt
        atDisp := fun _ => by omega
        storeExec := fun st st' rip val mem held stored => by simp [execPlain, held, stored]
        storePlain := fun _ => rfl
        held := p10.rsp, zero := p10.rax
        inBounds := by
          rw [rspNat]
          omega
        fits := by
          rw [rspNat]
          omega
        writable := by
          rw [rspNat]
          exact Backend.SelTarget.writable_sub stack10 (by omega) (by omega) }
  dsimp only at run11 words
  rw [rspNat, Nat.add_zero] at words
  obtain ⟨s12, run12, bytes⟩ :=
    zeroStores_runs (count := s.rootBytes % 8)
      { low := rootAt, high := s.top, start := 8 * (s.rootBytes / 8), width := 1
        store := Instr.store8, disp := fun i => 8 * (s.rootBytes / 8) + i, state := s11
        rsp := BitVec.ofNat 64 rootAt
        atDisp := fun _ => by omega
        storeExec := fun st st' rip val mem held stored => by simp [execPlain, held, stored]
        storePlain := fun _ => rfl
        held := by rw [words.regs, p10.rsp]
        zero := by rw [words.regs, p10.rax]
        inBounds := by
          rw [rspNat]
          omega
        fits := by
          rw [rspNat]
          omega
        writable := by
          rw [rspNat]
          exact words.zeroMem.writable stack10 (by omega) (by omega) }
  dsimp only at run12 bytes
  rw [rspNat, Nat.one_mul] at bytes
  have happ := words.append bytes
  rw [show 8 * (s.rootBytes / 8) + s.rootBytes % 8 = s.rootBytes by omega] at happ
  exact ⟨s12, run11.append run12, happ⟩

/-- The reactor's prologue runs from a state whose `rsp` is at the top of a writable stack with no
undefined byte: it keeps `rsp` between the root and the top of the stack, and ends with `rsp` at
the root, `rbp` and the callee-saved registers defined, the root's bytes zero, no byte undefined,
and the regions, the events and the exit status kept. -/
public theorem prologue_state {s : PrologueSite} (ready : PrologueReady s) :
    ∃ final, PrologueOut s final := by
  have z6 := zeroRegsSpec.run (Reg.rbp :: calleeSaved) s.start (by decide)
  obtain ⟨s8, link⟩ := prologue_push_link ready z6
  obtain ⟨s10, p10⟩ := prologue_reserve_clear ready z6 link
  obtain ⟨final, runZero, z⟩ := prologue_zero_root ready p10
  refine
    ⟨final, p10.ran.append runZero, by rw [z.regs, p10.rsp], fun r member => by
      rw [z.regs]
      exact p10.kept r member, z.zeroMem.regions.trans p10.regions, fun a => by
      rw [z.zeroUndef.at_]
      split
      · rfl
      · exact p10.defined a, z.world.trans p10.world, z.exitStatus.trans p10.exitStatus,
      z.zeroMem.readBytes⟩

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
    (h : Loader.StackPlaced residue run.config run.loaded) : LoadedStackInfo residue run :=
  let info := StackInfo.ofPlaced h
  ⟨info.topAligned, info.sized, info.low, info.below, info.pointer, info.writable⟩

/-- Shared `StubCore` instance for Linux x86-64. -/
private abbrev stubCore : StubCore link where
  laws := Sel.laws
  patterns := Sel.patterns
  oneStep := Sel.oneStep
  facts := link_facts
  isElfLinux := ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  frameHoldsRoot := frameHoldsRoot
  stubStack_mod16 rootBytes := by
    show (8 + rootReserve rootBytes) % 16 = 0
    simp only [rootReserve, roundUp16]
    omega
  retBytes_le := by decide
  argReg := .rdi
  argReg_at0 := rfl
  startMem _ := rfl

/-- Executing `mov rdi, rsp` satisfies `MoveStep` for Linux x86-64. -/
private def x64_moveStep {run : HeadlineRun} {s : MoveCallSite link run}
    (frame : s.code.InFrame s.state)
    (getMove : (reactorInstrs run.stub)[s.pc]? = some (.movRR .rdi .rsp)) : MoveStep stubCore s :=
  let sp : s.state.regs .rsp = some (BitVec.ofNat 64 (run.rootAddr link)) := frame.sp
  let mid : MachState :=
    { s.state.setReg .rdi (BitVec.ofNat 64 (run.rootAddr link)) with rip := s.state.rip }
  { instr := .movRR .rdi .rsp
    mid := mid
    getMove := getMove
    plain := rfl
    exec := by simp [target, mid, execPlain, sp]
    frame :=
      ⟨frame.running, by simp [target, mid, MachState.setReg, sp], fun (r : Reg) m => by
        have hne : r ≠ .rdi := by
          rintro rfl
          change Reg.rdi ∈ [Reg.rbp, .rbx, .r12, .r13, .r14, .r15] at m
          exact absurd m (by decide)
        simpa [target, mid, MachState.setReg, hne] using frame.kept r m, frame.stack, frame.defined,
        frame.code⟩
    arg := by simp [target, mid, MachState.setReg]
    world := rfl
    mem := rfl }

/-- The reactor's loop label sits at the same address as the move instruction after it. -/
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

end Millipede.X64

namespace Millipede.Link

open X64
open Millipede.Backend (roundUp16)
open Millipede.Backend.ReactorMem

/-- x86-64 runs its own reactor via `StubCore`: the prologue is `prologue_state` lifted by
`prologueMachine`, the move of the root's address and call of `init` or `step` use `initEnters_move`
and `stepEnters_move`, and the jump back to the loop's label is `Sel.codeStep` through
`stepReturns_of`. -/
public def X64.reactorRun : ReactorRun X64.link where
  loopAddr {run} code :=
    Backend.SelTarget.codeAddr code.placement code.asm (loopIndex run.rootBytes)
  stepRet {run} code :=
    Backend.SelTarget.codeAddr code.placement code.asm (loopIndex run.rootBytes + 3)
  tailSteps _ := 1
  frameHoldsRoot := X64.frameHoldsRoot
  start {run} assumptions := by
    have info := StackInfo.ofPlaced (load_stack (L := link) assumptions.loads stubCore.isElfLinux)
    exact
      ⟨rfl, rfl, by
        show (startState run.loaded).regs .rsp = _
        simp [startState, info.pointer]
        rfl⟩
  initEnters {run} assumptions code reaches := by
    have info := StackInfo.ofPlaced (load_stack (L := link) assumptions.loads stubCore.isElfLinux)
    have below : run.config.stackTop ≤ 2 ^ 47 := info.below
    have hstack := startStack_writable info.sized info.writable
    have stubFits : reactorStack run.rootBytes + code.init.need ≤ run.config.stackSize :=
      code.initCode.fits
    have sized := info.sized
    obtain ⟨final, pro⟩ :=
      prologue_state (s :=
        ⟨startState run.loaded, run.config.stackTop, run.stackLow, run.rootBytes⟩)
        { rsp := by simp [startState, info.pointer]
          below := by
            dsimp only
            omega
          frame := by
            dsimp only [HeadlineRun.stackLow]
            omega
          stack := hstack
          defined := fun _ => rfl }
    obtain ⟨steps1, proM⟩ :=
      stubCore.prologueMachine (code := code) (pref := prologue run.rootBytes) (final := final)
        { runsIn := pro.ran
          pieceAt := reactorInstrs_pieceAt run.stub
          startRunning := rfl
          startPc := code.start.symm
          finalRunning := pro.exitStatus
          finalSp := pro.rsp
          finalKept := pro.kept
          finalStack := writable_of_regions pro.regions hstack (Nat.le_refl _) (Nat.le_refl _)
          finalDefined := pro.defined
          finalWorld := pro.world
          finalRootZero := pro.rootZero }
    exact
      stubCore.initEnters_move assumptions proM
        { assumptions := assumptions
          reaches := reaches
          frame := proM.frame
          atMove := proM.pcAt
          moveStep := x64_moveStep proM.frame (reactorInstrs_tail run.stub 0)
          getCall := by
            rw [code.initSym]
            exact reactorInstrs_tail run.stub 1 }
        (by
          have hwidth : link.width = .w64 := rfl
          rw [hwidth, initIndex, prologue_length]
          simp only [reactorSteps]
          omega)
  stepEnters {run} assumptions code reaches :=
    stubCore.stepEnters_move (pc := loopIndex run.rootBytes + 1) (Nat.le_refl 3)
      fun state frame atLoop =>
      { assumptions := assumptions
        reaches := reaches
        frame := frame
        atMove := atLoop.trans (reactor_addr_loop code)
        moveStep := x64_moveStep frame (reactorInstrs_tail run.stub 3)
        getCall := by
          rw [code.stepSym]
          exact reactorInstrs_tail run.stub 4 }
  stepReturns {run} assumptions code :=
    stubCore.stepReturns_of assumptions fun state frame atRet =>
      Sel.codeStep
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
          stepped := by
            have jumpAt :
              (reactorInstrs run.stub : List target.Instr)[loopIndex run.rootBytes + 3]? =
                some (.jmp 0) :=
              reactorInstrs_tail run.stub 5
            unfold Backend.SelTarget.stepCode
            erw [jumpAt]
            dsimp only [target, ctlOf]
            erw [reactorInstrs_labelIndex]
            rfl }

/-- The machine's call of C on x86-64 is Core's extern call. The entry the table marks at an
address for a symbol and signature is `CEntry.ofSig` of them, and the target's call of it means
`cCallMeaning`, so `Pending.CCall.of_table` gives the claim. -/
public theorem Compose.x64_ccall : Pending.CCall.Statement X64.link :=
  Pending.CCall.of_table X64.cEntryAt (fun _env _addr _sym _sig made => made)
    (fun _env _entry => rfl)

/-- The headline theorem of x86-64 Linux: `Compose.link_headline` for `X64.link`, whose machine
`reactorSim` proves simulates the source reactor. -/
public theorem Compose.x64_headline : Headline.Statement X64.linux :=
  Compose.link_headline X64.link_facts
    (fun h =>
      reactorSim X64.link_facts X64.reactorRun h ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩)
    ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

end Millipede.Link
