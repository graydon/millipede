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
`prologue_state`, whose steps `RunsIn.machine_le` counts in `reactor_prologue`. The call of `init`
or `step` moves the root's address into `rdi`, which is one step, and then calls, which is
`ReactorCode.call_enters` of `Link/ReactorCall.lean` for the target's `call_step`. The jump back to
the loop is `Sel.codeStep`. `Compose.x64_headline` is the headline theorem of x86-64 Linux,
`Compose.link_headline` for `X64.link` with the simulation `reactorSim` builds from `reactorRun`.
-/

@[expose] public section

namespace Millipede.X64

open Millipede.Backend (roundUp16)
open Millipede.Backend.SelTarget (SpWithin SpIn codeAddr PieceAt)
open Millipede.Link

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
    rw [MachState.stored_mem, Backend.SelTarget.writeNat_bytes]
    split <;> simp

/-- A run of stores of zero, `width` bytes each, at `[rsp + start + width * i]` for `i < count`
sets the bytes they cover to zero and keeps everything else but the marks of those bytes, which it
clears. `store` is the store instruction of the width, and `disp i` the displacement of store `i`. -/
theorem zeroStores_runs {low high start width : Nat} (store : Mem → Reg → Instr) (disp : Nat → Int)
    (atDisp : ∀ i, disp i = ((start + width * i : Nat) : Int))
    (storeExec : ∀ (state st : MachState) (rip value : BitVec 64) (m : Mem),
      state.regs .rax = some value → state.store width m value = some st →
      execPlain state rip (store m .rax) = some { st with rip := rip })
    (storePlain : ∀ m, ctlOf (store m .rax) = .plain) {state : MachState} {rsp : BitVec 64}
    (held : state.regs .rsp = some rsp) (zero : state.regs .rax = some 0)
    (inBounds : low ≤ rsp.toNat ∧ rsp.toNat ≤ high) :
    ∀ count : Nat, rsp.toNat + start + width * count < 2 ^ 64 →
      state.mem.writable (rsp.toNat + start) (width * count) = true →
      ∃ next : MachState, target.RunsIn low high
          ((List.range count).map fun i => store { base := .rsp, disp := disp i } .rax : List Instr)
          state next ∧
        ZeroStored state next (rsp.toNat + start) (width * count)
  | 0, _, _ =>
    ⟨state, .nil _ ⟨rsp, held, inBounds⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl,
      fun a => by split <;> first | rfl | omega, fun a => by split <;> first | rfl | omega⟩
  | count + 1, fits, writable => by
    obtain ⟨middle, run, stored⟩ := zeroStores_runs store disp atDisp storeExec storePlain held zero
      inBounds count (by rw [Nat.mul_succ] at fits; omega)
      (Backend.SelTarget.writable_sub writable (Nat.le_refl _) (by rw [Nat.mul_succ]; omega))
    have heldM : middle.regs .rsp = some rsp := by rw [stored.same.1]; exact held
    have zeroM : middle.regs .rax = some 0 := by rw [stored.same.1]; exact zero
    have writableM : middle.mem.writable (rsp.toNat + (start + width * count)) width = true := by
      have := Backend.SelTarget.writable_sub writable (at_ := rsp.toNat + (start + width * count))
        (size := width) (by omega) (by rw [Nat.mul_succ]; omega)
      simpa [Memory.writable, stored.regions] using this
    obtain ⟨next, storeOk, last⟩ := store_zero heldM (by rw [Nat.mul_succ] at fits; omega) writableM
    rw [← atDisp] at storeOk
    have exec := storeExec middle next middle.rip 0 _ zeroM storeOk
    refine ⟨{ next with rip := middle.rip }, ?_, ?_⟩
    · rw [List.range_succ, List.map_append]
      exact run.append (.cons _ _ _ _ _ ⟨rsp, heldM, inBounds⟩ (storePlain _) exec
        (.nil _ ⟨rsp, by show next.regs .rsp = _; rw [last.same.1]; exact heldM, inBounds⟩))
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

/-! ## The reactor's instructions -/

/-- The reactor's prologue: zero `rbp` and the callee-saved registers, push `rbp` as the null link,
link the frame, reserve the root and set it to zero. -/
def prologue (rootBytes : Nat) : List Instr :=
  [.movRI .rbp 0, .movRI .rbx 0, .movRI .r12 0, .movRI .r13 0, .movRI .r14 0, .movRI .r15 0,
    .push .rbp, .movRR .rbp .rsp, .aluRI .sub .rsp (rootReserve rootBytes), .movRI .rax 0] ++
  zeroRoot rootBytes

/-- The index of the move of the root's address before the call of `init`. -/
abbrev initIndex (rootBytes : Nat) : Nat := (prologue rootBytes).length

/-- The index of the loop's label. -/
abbrev loopIndex (rootBytes : Nat) : Nat := initIndex rootBytes + 2

/-- The reactor's instructions are its prologue, the call of `init` and the loop. -/
theorem reactorInstrs_eq (stub : ReactorStub) :
    reactorInstrs stub = prologue stub.rootBytes ++ [.movRR .rdi .rsp, .call stub.init] ++
      [.label 0] ++ [.movRR .rdi .rsp, .call stub.step, .jmp 0] := by
  simp [reactorInstrs, prologue]

/-- The prologue has ten instructions and one store of zero per word and per byte of the root. -/
theorem prologue_length (rootBytes : Nat) :
    (prologue rootBytes).length = 10 + rootBytes / 8 + rootBytes % 8 := by
  simp [prologue, zeroRoot]; omega

/-- The reactor's instructions from the move before the call of `init` on. -/
theorem reactorInstrs_tail (stub : ReactorStub) (k : Nat) :
    (reactorInstrs stub)[initIndex stub.rootBytes + k]? =
      ([.movRR .rdi .rsp, .call stub.init, .label 0, .movRR .rdi .rsp, .call stub.step, .jmp 0] :
        List Instr)[k]? := by
  rw [reactorInstrs_eq, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (Nat.le_add_right _ _)]
  simp

/-- The reactor's prologue is where the instructions say. -/
theorem reactorInstrs_pieceAt (stub : ReactorStub) :
    PieceAt (reactorInstrs stub) (prologue stub.rootBytes) 0 := fun i lt => by
  rw [reactorInstrs_eq, Nat.zero_add, List.append_assoc, List.append_assoc,
    List.getElem?_append_left lt]
  exact List.getElem?_eq_getElem lt

/-- The loop's label is the first label of the reactor. -/
theorem reactorInstrs_labelIndex (stub : ReactorStub) :
    target.labelIndex (reactorInstrs stub) 0 = some (loopIndex stub.rootBytes) := by
  have noLabel : ∀ i ∈ prologue stub.rootBytes ++ [.movRR .rdi .rsp, .call stub.init],
      ctlOf i ≠ .label 0 := by
    simp [prologue, zeroRoot, ctlOf, or_imp, forall_and]
  rw [reactorInstrs_eq]
  refine (Backend.SelTarget.labelIndex_append (t := target) noLabel rfl).trans ?_
  show some ((prologue stub.rootBytes ++ [.movRR .rdi .rsp, .call stub.init] : List Instr).length + 0) = _
  simp

/-- Zeroing a list of registers other than `rsp` leaves them `0` and keeps every other register,
the memory, the definedness, the world and the exit status. -/
theorem zeroRegs_runs : ∀ (regs : List Reg) (state : MachState), .rsp ∉ regs →
    ∃ next : MachState, target.Straight (regs.map (.movRI · 0)) state next ∧
      (∀ r, next.regs r = if r ∈ regs then some 0 else state.regs r) ∧
      next.mem = state.mem ∧ next.undef = state.undef ∧
      next.world = state.world ∧ next.exitStatus = state.exitStatus
  | [], state, _ => ⟨state, .nil _, by simp, rfl, rfl, rfl, rfl⟩
  | r :: rest, state, notRsp => by
    have notR : r ≠ .rsp := fun h => notRsp (h ▸ List.mem_cons_self)
    have head : target.Straight [.movRI r 0] state { state.setReg r 0 with rip := state.rip } :=
      .cons _ _ _ _ _ rfl rfl (by simp [target, MachState.setReg, notR.symm]) (.nil _)
    obtain ⟨next, run, regs, mem, undef, world, exit⟩ :=
      zeroRegs_runs rest { state.setReg r 0 with rip := state.rip }
        (fun h => notRsp (List.mem_cons_of_mem _ h))
    refine ⟨next, head.append run, fun r' => ?_, mem, undef, world, exit⟩
    rw [regs r']
    by_cases m : r' ∈ rest <;> by_cases e : r' = r <;> simp_all [MachState.setReg]

/-- The reactor's frame holds the root. -/
theorem frameHoldsRoot (rootBytes : Nat) : rootBytes ≤ reactorStack rootBytes := by
  simp only [reactorStack, rootReserve, roundUp16]; omega

/-! ## The prologue -/

/-- **The reactor's prologue runs** from a state whose `rsp` is at the top of a writable stack
with no undefined byte: it keeps `rsp` between the root and the top of the stack, and ends with
`rsp` at the root, `rbp` and the callee-saved registers defined, the root's bytes zero, no byte
undefined, and the regions, the events and the exit status kept. -/
theorem prologue_state {start : MachState} {top low rootBytes : Nat}
    (rsp : start.regs .rsp = some (BitVec.ofNat 64 top)) (below : top < 2 ^ 63)
    (frame : low + reactorStack rootBytes ≤ top) (stack : start.mem.writable low (top - low) = true)
    (defined : ∀ a, start.undef a = false) :
    ∃ final, target.RunsIn (top - reactorStack rootBytes) top (prologue rootBytes) start final ∧
      final.regs .rsp = some (BitVec.ofNat 64 (top - reactorStack rootBytes)) ∧
      (∀ r ∈ Reg.rbp :: calleeSaved, (final.regs r).isSome) ∧
      final.mem.regions = start.mem.regions ∧ (∀ a, final.undef a = false) ∧
      final.world = start.world ∧ final.exitStatus = start.exitStatus ∧
      final.mem.readBytes (top - reactorStack rootBytes) rootBytes =
        List.replicate rootBytes 0 := by
  have reserve : reactorStack rootBytes = 8 + rootReserve rootBytes := rfl
  have reserveFits : rootBytes + 8 ≤ rootReserve rootBytes := by
    simp only [rootReserve, roundUp16]; omega
  have inBounds : ∀ (state : MachState) (value : Nat), state.regs .rsp = some (BitVec.ofNat 64 value) →
      top - reactorStack rootBytes ≤ value → value ≤ top →
      target.SpIn (top - reactorStack rootBytes) top state :=
    fun state value held above atMost => ⟨_, held, by
      simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega, by
      simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩
  -- the six moves of zero keep `rsp`
  obtain ⟨s6, run6, regs6, mem6, undef6, world6, exit6⟩ :=
    zeroRegs_runs (Reg.rbp :: calleeSaved) start (by decide)
  have rsp6 : s6.regs .rsp = some (BitVec.ofNat 64 top) := by
    rw [regs6]; simp [calleeSaved, rsp]
  -- the push of the zero `rbp`, the link of the frame, the reserve of the root and the zero `rax`
  have minus8 : BitVec.ofNat 64 top - 8 = BitVec.ofNat 64 (top - 8) :=
    ofNat_sub_ofNat (b := 8) (by omega) (by omega)
  have pushWritable : s6.mem.writable (BitVec.ofNat 64 top - 8).toNat 8 = true := by
    rw [minus8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), mem6]
    exact Backend.SelTarget.writable_sub stack (by omega) (by omega)
  have rootAt : BitVec.ofNat 64 (top - 8) - BitVec.ofNat 64 (rootReserve rootBytes) =
      BitVec.ofNat 64 (top - reactorStack rootBytes) := by
    rw [ofNat_sub_ofNat (by omega) (by omega), reserve]; congr 1; omega
  have pushed := push_eq 0 rsp6 pushWritable
  simp only [MachState.push] at pushed
  have rbp6 : s6.regs .rbp = some 0 := by rw [regs6]; rfl
  let s7 : MachState := { (s6.setReg .rsp (BitVec.ofNat 64 top - 8)).stored 8
    (BitVec.ofNat 64 top - 8).toNat 0 with rip := s6.rip }
  let s8 : MachState := { s7.setReg .rbp (BitVec.ofNat 64 (top - 8)) with rip := s7.rip }
  let s9 : MachState := { s8.setReg .rsp (BitVec.ofNat 64 (top - 8) -
      BitVec.ofInt 64 (rootReserve rootBytes)) with
    flags := (AluOp.sub.eval (BitVec.ofNat 64 (top - 8))
      (BitVec.ofInt 64 (rootReserve rootBytes))).flags, rip := s8.rip }
  let s10 : MachState := { s9.setReg .rax 0 with rip := s9.rip }
  have rsp7 : s7.regs .rsp = some (BitVec.ofNat 64 (top - 8)) := by
    simp [s7, MachState.setReg,
      show BitVec.ofNat 64 top - 8#64 = BitVec.ofNat 64 (top - 8) from minus8]
  have rsp8 : s8.regs .rsp = some (BitVec.ofNat 64 (top - 8)) := by
    simpa [s8, MachState.setReg] using rsp7
  have rsp9 : s9.regs .rsp = some (BitVec.ofNat 64 (top - reactorStack rootBytes)) := by
    simp [s9, MachState.setReg, rootAt]
  have rsp10 : s10.regs .rsp = some (BitVec.ofNat 64 (top - reactorStack rootBytes)) := by
    simpa [s10, MachState.setReg] using rsp9
  have rax10 : s10.regs .rax = some 0 := by simp [s10, MachState.setReg]
  have regions10 : s10.mem.regions = start.mem.regions := by
    simp [s10, s9, s8, s7, MachState.setReg, mem6]
  have world10 : s10.world = start.world := by simp [s10, s9, s8, s7, MachState.setReg, world6]
  have exit10 : s10.exitStatus = start.exitStatus := by
    simp [s10, s9, s8, s7, MachState.setReg, exit6]
  have regs10 : ∀ r ∈ Reg.rbp :: calleeSaved, (s10.regs r).isSome := by
    intro r member
    rcases List.mem_cons.mp member with rfl | member
    · simp [s10, s9, s8, MachState.setReg]
    · have hne : r ≠ .rax ∧ r ≠ .rsp ∧ r ≠ .rbp := by revert r; decide
      simp [s10, s9, s8, s7, MachState.setReg, hne, regs6, member]
  have undef10 : ∀ a, s10.undef a = false := fun a => by
    simp only [s10, s9, s8, s7, MachState.stored_undef, MachState.setReg]
    split <;> simp [undef6, defined]
  have run10 : target.RunsIn (top - reactorStack rootBytes) top
      [.movRI .rbp 0, .movRI .rbx 0, .movRI .r12 0, .movRI .r13 0, .movRI .r14 0, .movRI .r15 0,
        .push .rbp, .movRR .rbp .rsp, .aluRI .sub .rsp (rootReserve rootBytes), .movRI .rax 0]
      start s10 :=
    (run6.runsIn (inBounds _ _ rsp (by omega) (Nat.le_refl _))).append
      (.cons _ _ _ s7 _ (inBounds _ _ rsp6 (by omega) (Nat.le_refl _)) rfl
        (by show execPlain s6 s6.rip (.push .rbp) = _; rw [execPlain, rbp6, pushed]; rfl)
      (.cons _ _ _ s8 _ (inBounds _ _ rsp7 (by omega) (by omega)) rfl
        (by simp [target, execPlain, rsp7, s8])
      (.cons _ _ _ s9 _ (inBounds _ _ rsp8 (by omega) (by omega)) rfl
        (by simp [target, execPlain, rsp8, s9, AluOp.eval])
      (.cons _ _ _ s10 _ (inBounds _ _ rsp9 (Nat.le_refl _) (by omega)) rfl rfl
      (.nil _ (inBounds _ _ rsp10 (Nat.le_refl _) (by omega)))))))
  -- the stores of zero, words and then bytes
  have rootFits : top - reactorStack rootBytes + rootBytes + 8 ≤ top := by omega
  have rspNat : (BitVec.ofNat 64 (top - reactorStack rootBytes)).toNat = top - reactorStack rootBytes := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have stack10 : s10.mem.writable low (top - low) = true := by
    simpa [Memory.writable, regions10] using stack
  obtain ⟨s11, run11, words⟩ := zeroStores_runs (low := top - reactorStack rootBytes) (high := top)
    (start := 0) (width := 8) Instr.store64 (fun i => 8 * i) (fun i => by omega)
    (fun state st rip value m held stored => by simp [execPlain, held, stored])
    (fun _ => rfl) rsp10 rax10 (by rw [rspNat]; omega) (rootBytes / 8)
    (by rw [rspNat]; omega)
    (by rw [rspNat]; exact Backend.SelTarget.writable_sub stack10 (by omega) (by omega))
  obtain ⟨s12, run12, bytes⟩ := zeroStores_runs (low := top - reactorStack rootBytes) (high := top)
    (start := 8 * (rootBytes / 8)) (width := 1) Instr.store8 (fun i => 8 * (rootBytes / 8) + i)
    (fun i => by omega) (fun state st rip value m held stored => by simp [execPlain, held, stored])
    (fun _ => rfl) (by rw [words.same.1]; exact rsp10) (by rw [words.same.1]; exact rax10)
    (by rw [rspNat]; omega) (rootBytes % 8) (by rw [rspNat]; omega) (by
      rw [rspNat]
      have := Backend.SelTarget.writable_sub stack10 (at_ := top - reactorStack rootBytes + 8 * (rootBytes / 8))
        (size := 1 * (rootBytes % 8)) (by omega) (by omega)
      simpa [Memory.writable, words.regions] using this)
  refine ⟨s12, ?_, ?_, fun r member => ?_, ?_, fun a => ?_, ?_, ?_, ?_⟩
  · exact run10.append (run11.append run12)
  · rw [bytes.same.1, words.same.1]; exact rsp10
  · rw [bytes.same.1, words.same.1]; exact regs10 r member
  · rw [bytes.regions, words.regions, regions10]
  · rw [bytes.undef, words.undef]
    split <;> first | rfl | (split <;> first | rfl | exact undef10 a)
  · rw [bytes.same.2.2.1, words.same.2.2.1, world10]
  · rw [bytes.same.2.2.2, words.same.2.2.2, exit10]
  · apply List.ext_getElem (by simp [Memory.readBytes])
    intro i lt _
    have within : i < rootBytes := by simpa [Memory.readBytes] using lt
    have split8 := Nat.div_add_mod rootBytes 8
    simp only [Memory.readBytes, List.getElem_map, List.getElem_range, List.getElem_replicate]
    rw [bytes.bytes, words.bytes, rspNat]
    repeat' split
    all_goals first | rfl | omega

/-! ## The reactor's code placed -/

section Placed

variable {run : HeadlineRun}

/-- The reactor's code is placed in any memory that holds the program's code. -/
theorem reactor_placed (code : ReactorCode link run) {mem : Memory}
    (codeIn : link.CodeIn (run.env link) mem code.placement.code) :
    target.Placed (run.env link) code.placement (reactorInstrs run.stub) code.asm mem :=
  ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, codeIn⟩

/-- The root's address is a multiple of 16, since the top of the stack and the reactor's frame
are. -/
theorem reactor_aligned (assumptions : run.Assumptions link.target) (code : ReactorCode link run) :
    run.rootAddr link % 16 = 0 := by
  obtain ⟨aligned, sized, -, -, -⟩ := load_stack (L := link) assumptions.loads
  have fits := code.initCode.fits
  simp only [HeadlineRun.rootAddr, reactorStack, rootReserve, roundUp16] at *
  omega

/-- The loop's label takes no bytes, so it sits where the move after it does. -/
theorem reactor_addr_loop (code : ReactorCode link run) :
    codeAddr code.placement code.asm (loopIndex run.rootBytes) =
      codeAddr code.placement code.asm (loopIndex run.rootBytes + 1) := by
  have assembled : assemble (reactorInstrs run.stub) = .ok code.asm := by
    simpa only [X64.target_assemble, X64.link_reactorInstrs] using code.assembled
  have asmLayout := X64.AsmOut.layout_of_holds code.asm _ (assemble_holds _ _ assembled)
  have ok := asmLayout.instrOk (loopIndex run.rootBytes) (.label 0) (reactorInstrs_tail run.stub 2)
  simp only [X64.AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq] at ok
  simp only [codeAddr, ok.1]

end Placed

/-! ## The calls and the loop -/

section Calls

variable {run : HeadlineRun}

/-- **The reactor's move and call enter the callee.** From a state in the reactor's frame at the
move of `rsp` into `rdi`, the move and the call after it, at most two steps, enter the callee under
the C convention with the root's address as the one argument word, keeping the events and every
byte from the root up. -/
theorem reactor_enter (assumptions : run.Assumptions link.target) (code : ReactorCode link run)
    {callee : Callee} (reaches : code.CallReaches callee) {state : MachState}
    (frame : code.InFrame state) {pc : Nat}
    (atMove : state.rip = codeAddr code.placement code.asm pc)
    (getMove : (reactorInstrs run.stub)[pc]? = some (.movRR .rdi .rsp))
    (getCall : (reactorInstrs run.stub)[pc + 1]? = some (.call callee.sym)) :
    ∃ (steps : Nat) (entry : MachState), 0 < steps ∧ steps ≤ 2 ∧
      link.stepN (run.env link) steps state = some entry ∧
      code.Entered callee (codeAddr code.placement code.asm (pc + 2)) entry ∧
      entry.world = state.world ∧
      (∀ a, run.rootAddr link ≤ a → entry.mem.bytes a = state.mem.bytes a) ∧
      link.SpWithin (run.env link) state steps (run.rootAddr link - 8) (run.rootAddr link) := by
  have fits := code.stackFits frameHoldsRoot assumptions
  have below := fits.below
  have rootFits := fits.root
  have rootNat : (BitVec.ofNat 64 (run.rootAddr link)).toNat = run.rootAddr link := by
    simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  -- the move of the root's address, one step at most
  let mid : MachState :=
    { state.setReg .rdi (BitVec.ofNat 64 (run.rootAddr link)) with
      rip := codeAddr code.placement code.asm (pc + 1) }
  have sp : state.regs .rsp = some (BitVec.ofNat 64 (run.rootAddr link)) := frame.sp
  have frameMid : code.InFrame mid := by
    refine ⟨frame.running, by show mid.regs .rsp = _; simp [mid, MachState.setReg, sp],
      fun r member => ?_, frame.stack, frame.defined, frame.code⟩
    have member' : r ∈ Reg.rbp :: calleeSaved := member
    have notRdi : r ≠ .rdi := by rintro rfl; exact absurd member' (by decide)
    have kept : (state.regs r).isSome := frame.kept r member
    show (mid.regs r).isSome
    simp only [mid, MachState.setReg]
    split
    · exact absurd ‹_› notRdi
    · exact kept
  have spIn : ∀ st : MachState, st.regs .rsp = some (BitVec.ofNat 64 (run.rootAddr link)) →
      link.SpIn (run.rootAddr link - 8) (run.rootAddr link) st :=
    fun st held => ⟨_, held, by rw [rootNat]; omega, by rw [rootNat]; omega⟩
  have movExec : execPlain state state.rip (.movRR .rdi .rsp) =
      some { state.setReg .rdi (BitVec.ofNat 64 (run.rootAddr link)) with rip := state.rip } := by
    simp [execPlain, sp]
  obtain ⟨first, fewer, moved, within⟩ := (Sel.oneStep (run.env link) code.placement _ code.asm state
    pc _ _ (reactor_placed code frame.code) frame.running atMove getMove rfl movExec).within
      (spIn _ sp) (spIn _ frameMid.sp)
  -- the call
  obtain ⟨entry, stepped, entered, world, bytes, within'⟩ := ReactorCode.call_enters Sel.laws
    Sel.patterns code fits reaches (reactor_aligned assumptions code) (by decide) frameMid rfl
    getCall ⟨.rdi, rfl, by show mid.regs .rdi = _; simp [mid, MachState.setReg]⟩
  refine ⟨first + 1, entry, by omega, by omega, ?_, entered, world, fun a above => ?_,
    SpWithin.append within moved within'⟩
  · refine (Backend.SelTarget.stepN_add target (run.env link) first 1 state).trans ?_
    rw [moved, Option.bind_some]
    show (target.step (run.env link) mid).bind (target.stepN (run.env link) 0) = _
    rw [show target.step (run.env link) mid = some entry from stepped]
    rfl
  · exact (bytes a above).trans rfl

end Calls

end Millipede.X64

namespace Millipede.Link

open X64
open Millipede.Backend (roundUp16)
open Millipede.Backend.SelTarget (SpWithin)

/-- **x86-64 runs its own reactor.** The prologue is `reactor_prologue`, the move of the root's
address and the call of `init` or `step` are `reactor_enter`, and the jump back to the loop's label
is one step of `Sel.codeStep`. -/
def X64.reactorRun : ReactorRun X64.link where
  loopAddr {run} code := Backend.SelTarget.codeAddr code.placement code.asm (loopIndex run.rootBytes)
  stepRet {run} code := Backend.SelTarget.codeAddr code.placement code.asm (loopIndex run.rootBytes + 3)
  tailSteps _ := 1
  frameHoldsRoot := X64.frameHoldsRoot
  start {run} assumptions := by
    obtain ⟨-, -, -, pointer, -⟩ := load_stack (L := X64.link) assumptions.loads
    exact ⟨rfl, rfl, by show (startState run.loaded).regs .rsp = _; simp [startState, pointer]⟩
  initEnters {run} assumptions code reaches := by
    have fits := code.stackFits frameHoldsRoot assumptions
    obtain ⟨-, sized, -, pointer, writable⟩ := load_stack (L := X64.link) assumptions.loads
    obtain ⟨-, -, below, frameFits, -⟩ := fits
    have initFits := code.initCode.fits
    have rootIs : run.rootAddr X64.link = run.config.stackTop - reactorStack run.rootBytes := rfl
    have stackStart : (startState run.loaded).mem.writable run.stackLow
        (run.config.stackTop - run.stackLow) = true := by
      show run.loaded.memory.writable (run.config.stackTop - run.config.stackSize)
        (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) = true
      rw [show run.config.stackTop - (run.config.stackTop - run.config.stackSize) =
        run.config.stackSize by omega]
      exact writable
    -- the prologue, on the machine
    obtain ⟨final, run1, rsp1, kept1, regions1, undef1, world1, exit1, root1⟩ :=
      prologue_state (start := startState run.loaded) (top := run.config.stackTop)
        (low := run.stackLow) (rootBytes := run.rootBytes) (by simp [startState, pointer])
        (by omega) (by simp only [HeadlineRun.rootAddr, HeadlineRun.stackLow] at *; omega)
        stackStart (fun _ => rfl)
    obtain ⟨steps1, fewer1, ran1, within1⟩ := Backend.SelTarget.RunsIn.machine_le Sel.laws
      Sel.oneStep (env := run.env X64.link) (placement := code.placement)
      (instrs := reactorInstrs run.stub) (asm := code.asm) run1 (start := 0)
      (reactorInstrs_pieceAt run.stub) (reactor_placed code code.codeIn) rfl
    have atStart : target.withPc (startState run.loaded)
        (Backend.SelTarget.codeAddr code.placement code.asm 0) = startState run.loaded := by
      rw [code.start]; rfl
    rw [atStart] at ran1 within1
    rw [Nat.zero_add] at ran1
    have frame1 : code.InFrame (target.withPc final
        (Backend.SelTarget.codeAddr code.placement code.asm (initIndex run.rootBytes))) :=
      ⟨exit1, rsp1, kept1, by
        show final.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true
        simpa [Memory.writable, regions1] using stackStart, undef1,
        code.codeIn.of_kept (Backend.SelTarget.MemKept.of_stepN Sel.laws _ ran1)⟩
    -- the move and the call
    obtain ⟨steps2, entry, positive, fewer2, ran2, entered, world2, bytes2, within2⟩ :=
      reactor_enter assumptions code reaches frame1 rfl (reactorInstrs_tail run.stub 0)
        (by rw [code.initSym]; exact reactorInstrs_tail run.stub 1)
    refine ⟨steps1 + steps2, entry, by omega, ?_, ?_, entered, world2.trans world1, ?_, ?_⟩
    · show steps1 + steps2 ≤ 12 + run.rootBytes / 8 + run.rootBytes % 8
      have := Nat.le_trans fewer1 (Nat.le_of_eq (prologue_length run.rootBytes))
      omega
    · refine (Backend.SelTarget.stepN_add target (run.env X64.link) steps1 steps2 _).trans ?_
      rw [ran1, Option.bind_some]; exact ran2
    · exact (Memory.readBytes_congr fun i _ => bytes2 _ (Nat.le_add_right _ _)).trans root1
    · exact SpWithin.append (within1.widen (by omega) (Nat.le_refl _)) ran1
        (within2.widen (Nat.le_refl _) (by omega))
  stepEnters {run} assumptions code reaches state frame atLoop := by
    obtain ⟨steps, entry, positive, fewer, ran, entered, world, bytes, within⟩ :=
      reactor_enter assumptions code reaches frame (atLoop.trans (reactor_addr_loop code))
        (reactorInstrs_tail run.stub 3) (by rw [code.stepSym]; exact reactorInstrs_tail run.stub 4)
    exact ⟨steps, entry, positive, by show steps + 1 ≤ 3; omega, ran, entered, world, bytes, within⟩
  stepReturns {run} assumptions code state frame atRet := by
    obtain ⟨-, -, below, -, root⟩ := code.stackFits frameHoldsRoot assumptions
    have jumpAt : (reactorInstrs run.stub : List target.Instr)[loopIndex run.rootBytes + 3]? =
        some (Instr.jmp 0) :=
      reactorInstrs_tail run.stub 5
    have stepped : target.stepCode (reactorInstrs run.stub) (loopIndex run.rootBytes + 3) state =
        some { pc := loopIndex run.rootBytes, state } := by
      unfold Backend.SelTarget.stepCode
      erw [jumpAt]
      dsimp only [target, ctlOf]
      erw [reactorInstrs_labelIndex]
      rfl
    have rootNat : (BitVec.ofNat 64 (run.rootAddr X64.link)).toNat = run.rootAddr X64.link := by
      simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
    have spAt : X64.link.SpIn (run.rootAddr X64.link) (run.rootAddr X64.link) state :=
      ⟨_, frame.sp, by rw [rootNat]; exact Nat.le_refl _, by rw [rootNat]; exact Nat.le_refl _⟩
    obtain ⟨steps, fewer, ran, within⟩ :=
      (Sel.codeStep (reactor_placed code frame.code) frame.running atRet stepped).within spAt spAt
    exact ⟨steps, _, fewer, ran, ⟨frame.running, frame.sp, frame.kept, frame.stack, frame.defined,
      frame.code⟩, rfl, rfl, rfl, within⟩

/-- **The machine's call of C on x86-64 is Core's extern call.** The entry the table marks at an
address for a symbol and signature is `CEntry.ofSig` of them, and the target's call of it means
`cCallMeaning`, so `Pending.CCall.of_table` gives the claim. -/
theorem Compose.x64_ccall : Pending.CCall.Statement X64.link :=
  Pending.CCall.of_table X64.cEntryAt (fun _ _ _ _ made => made) fun _ _ => rfl

/-- **The headline theorem of x86-64 Linux**: it is
`Compose.link_headline` for `X64.link`, whose machine `reactorSim` proves simulates the source
reactor. -/
theorem Compose.x64_headline : Headline.Statement X64.linux :=
  Compose.link_headline X64.link_facts (reactorSim X64.link_facts X64.reactorRun)

end Millipede.Link
