module

public import Millipede.Link.Reactor
public import Millipede.Link.Built
public import Millipede.Backend.SelCount
public import Millipede.Target.A64.LinkFacts

/-!
# The AArch64 reactor's run

`A64.reactorRun` proves `ReactorRun A64.link` from runs of the reactor's own instructions on the
AArch64 machine model.
-/

@[expose] public section

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (RunsIn PieceAt)

/-! ## Stores of zero -/

/-- A store of `x0`, which holds zero, at `[sp + offset]` writes zeros there and nothing else. -/
theorem str_zero {state : MachState} {rsp : BitVec 64} {width : Flat.Width} {offset : Nat}
    (held : state.regs .sp = some rsp) (aligned : rsp.toNat % 16 = 0)
    (zero : state.regs .x0 = some 0) (fits : rsp.toNat + offset + width.bytes < 2 ^ 64)
    (writable : state.mem.writable (rsp.toNat + offset) width.bytes = true) :
    execBasic state state.pc (.str width .x0 .sp offset) =
      some { state with mem := state.mem.writeNat (rsp.toNat + offset) width.bytes 0 } := by
  have addr : (rsp + BitVec.ofNat 64 offset).toNat = rsp.toNat + offset := by
    have : offset < 2 ^ 64 := by omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this]
    exact Nat.mod_eq_of_lt (by omega)
  have sp : (rsp.toNat % 16 != 0) = false := by simp [aligned]
  simp only [execBasic, MachState.store, MachState.addr, held, zero, sp, addr, storeWord, writable,
    bind, Option.bind_some, Bool.and_false, Bool.false_eq_true, ↓reduceIte, pure]
  rfl

/-- The store of a zero word or byte that clears `[sp + offset, sp + offset + width)`. -/
def storeInstr (store : Flat.Width × Nat) : Instr := .str store.1 .x0 .sp store.2

/-- **A run of stores of zero** at `[sp + offset]` for each `(width, offset)` of a list, from a state
whose `sp` is `rsp`, a multiple of 16 inside `[low, high]`, and `x0` holds zero, keeps everything
but the memory, whose regions it keeps, and clears the bytes the stores cover. -/
theorem zeroStores_runs {low high : Nat} {rsp : BitVec 64} (aligned : rsp.toNat % 16 = 0)
    (inBounds : low ≤ rsp.toNat ∧ rsp.toNat ≤ high) :
    ∀ (stores : List (Flat.Width × Nat)) (state : MachState), state.regs .sp = some rsp →
      state.regs .x0 = some 0 →
      (∀ store ∈ stores, rsp.toNat + store.2 + store.1.bytes < 2 ^ 64 ∧
        state.mem.writable (rsp.toNat + store.2) store.1.bytes = true) →
      ∃ mem, target.RunsIn low high (stores.map storeInstr) state { state with mem } ∧
        mem.regions = state.mem.regions ∧
        (∀ a, (∃ store ∈ stores, rsp.toNat + store.2 ≤ a ∧ a < rsp.toNat + store.2 + store.1.bytes) →
          mem.bytes a = 0) ∧
        (∀ a, (¬ ∃ store ∈ stores, rsp.toNat + store.2 ≤ a ∧ a < rsp.toNat + store.2 + store.1.bytes) →
          mem.bytes a = state.mem.bytes a)
  | [], state, held, _, _ =>
    ⟨state.mem, .nil _ ⟨rsp, held, inBounds⟩, rfl, by simp, by simp⟩
  | store :: stores, state, held, zero, fits => by
    obtain ⟨inFrame, writable⟩ := fits store List.mem_cons_self
    have exec := str_zero held aligned zero inFrame writable
    obtain ⟨mem, run, regions, covered, kept⟩ := zeroStores_runs aligned inBounds stores
      { state with mem := state.mem.writeNat (rsp.toNat + store.2) store.1.bytes 0 } held zero
      (fun other member => ⟨(fits other (List.mem_cons_of_mem _ member)).1, by
        have := (fits other (List.mem_cons_of_mem _ member)).2
        rwa [(SelTarget.access_of_regions (mem := state.mem) (mem' := state.mem.writeNat _ _ 0)
          rfl _ _).2]⟩)
    refine ⟨mem, .cons _ _ _ _ _ ⟨rsp, held, inBounds⟩ rfl exec run, regions, fun a ⟨other, member, within⟩ => ?_,
      fun a none => ?_⟩
    · by_cases head : rsp.toNat + store.2 ≤ a ∧ a < rsp.toNat + store.2 + store.1.bytes
      · by_cases rest : ∃ other ∈ stores, rsp.toNat + other.2 ≤ a ∧ a < rsp.toNat + other.2 + other.1.bytes
        · exact covered a rest
        · rw [kept a rest, SelTarget.writeNat_bytes]
          simp [head]
      · rcases List.mem_cons.mp member with rfl | member
        · exact absurd within head
        · exact covered a ⟨other, member, within⟩
    · have notHead : ¬ (rsp.toNat + store.2 ≤ a ∧ a < rsp.toNat + store.2 + store.1.bytes) :=
        fun h => none ⟨store, List.mem_cons_self, h⟩
      rw [kept a fun ⟨other, member, within⟩ => none ⟨other, List.mem_cons_of_mem _ member, within⟩,
        SelTarget.writeNat_bytes]
      simp [notHead]

/-! ## The reactor's instructions -/

/-- The instructions before the call of `init`: zero the registers, push the frame record, reserve
and zero the root, and put the root's address in `x0`. -/
def prologue (rootBytes : Nat) : List Instr :=
  zeroedRegs.map (fun r => .movz r 0 0) ++ pushRecord ++ moveSp true (roundUp16 rootBytes) ++
    zeroRoot rootBytes ++ [.addImm .x0 .sp 0]

/-- The reactor's instructions are the prologue, the call of `init`, and the loop. -/
theorem reactorInstrs_eq (stub : ReactorStub) :
    reactorInstrs stub = prologue stub.rootBytes ++
      [.bl stub.init, .label 0, .addImm .x0 .sp 0, .bl stub.step, .b 0] := by
  simp [reactorInstrs, prologue]

/-- The frame of the reactor: the record and the root, which is its data block. -/
def reactorFrame (rootBytes : Nat) : Frame :=
  { savedRegs := [], outArgWords := 0, saveSlots := 0, spillSlots := 0, dataBytes := rootBytes }

/-- The reactor's frame occupies the bytes `reactorStack` gives. -/
theorem reactorFrame_stackBytes (rootBytes : Nat) :
    (reactorFrame rootBytes).stackBytes = reactorStack rootBytes := by
  simp [reactorFrame, Frame.stackBytes, Frame.rbpOffset, Frame.bodyBytes, Frame.dataOffset,
    reactorStack, roundUp16]
  omega

/-- The head of the reactor's prologue is the prologue of its frame. -/
theorem enter_reactorFrame (rootBytes : Nat) :
    target.kit.enter (reactorFrame rootBytes) = pushRecord ++ moveSp true (roundUp16 rootBytes) := by
  simp [kit, enter, reactorFrame, Frame.bodyBytes, Frame.dataOffset, roundUp16]

/-! ## The prologue -/

/-- **Moves of zero** into registers other than `sp` run straight and set those registers. -/
theorem zeroRegs_runs : ∀ (regs : List Reg) (state : MachState), .sp ∉ regs →
    ∃ regs', target.Straight (regs.map fun r => .movz r 0 0) state { state with regs := regs' } ∧
      ∀ r, regs' r = if r ∈ regs then some 0 else state.regs r
  | [], state, _ => ⟨state.regs, .nil _, by simp⟩
  | reg :: regs, state, notSp => by
    have notHead : reg ≠ .sp := fun h => notSp (h ▸ List.mem_cons_self)
    obtain ⟨regs', run, value⟩ := zeroRegs_runs regs (state.setReg reg 0)
      (fun h => notSp (List.mem_cons_of_mem _ h))
    refine ⟨regs', .cons _ _ _ (state.setReg reg 0) _ rfl ?_ ?_ run, fun r => ?_⟩
    · simp [execBasic, MachState.setReg]
    · simp [MachState.setReg, Ne.symm notHead]
    · rw [value]
      by_cases head : r = reg <;> by_cases member : r ∈ regs <;> simp [head, member, MachState.setReg]

/-- Every register but `sp` is zeroed by the reactor. -/
theorem mem_zeroedRegs (r : Reg) (notSp : r ≠ .sp) : r ∈ zeroedRegs := by
  cases r <;> first | exact absurd rfl notSp | decide

/-- The stores of zero that clear the root: `(width, offset)` of each. -/
def zeroStores (rootBytes : Nat) : List (Flat.Width × Nat) :=
  (List.range (rootBytes / 8)).map (fun i => (.w8, 8 * i)) ++
    (List.range (rootBytes % 8)).map fun i => (.w1, 8 * (rootBytes / 8) + i)

/-- The instructions that clear the root are the stores of `zeroStores`. -/
theorem zeroRoot_eq (rootBytes : Nat) :
    zeroRoot rootBytes = (zeroStores rootBytes).map storeInstr := by
  simp [zeroRoot, zeroStores, storeInstr, List.map_map, Function.comp_def]

/-- Each store lies inside the root. -/
theorem zeroStores_le {rootBytes : Nat} {store : Flat.Width × Nat}
    (member : store ∈ zeroStores rootBytes) : store.2 + store.1.bytes ≤ rootBytes := by
  simp only [zeroStores, List.mem_append, List.mem_map, List.mem_range] at member
  rcases member with ⟨i, lt, rfl⟩ | ⟨i, lt, rfl⟩ <;> simp [Flat.Width.bytes] <;> omega

/-- Every byte of the root is cleared by one of the stores. -/
theorem zeroStores_cover {rootBytes a : Nat} (lt : a < rootBytes) :
    ∃ store ∈ zeroStores rootBytes, store.2 ≤ a ∧ a < store.2 + store.1.bytes := by
  by_cases word : a < 8 * (rootBytes / 8)
  · exact ⟨(.w8, 8 * (a / 8)), by
      simp only [zeroStores, List.mem_append, List.mem_map, List.mem_range]
      exact .inl ⟨a / 8, by omega, rfl⟩, by simp [Flat.Width.bytes]; omega⟩
  · exact ⟨(.w1, a), by
      simp only [zeroStores, List.mem_append, List.mem_map, List.mem_range]
      exact .inr ⟨a - 8 * (rootBytes / 8), by omega, by simp; omega⟩, by simp [Flat.Width.bytes]⟩

/-- **The reactor's prologue runs.** From the state Linux starts the program in, at the reactor's
first instruction with `sp` at the top of the stack, the prologue takes at most as many steps as it
has instructions. It leaves the process running at the call of `init`, with `sp` and `x0` at the
root, the root's bytes zero, every register that a call keeps defined, and no event, keeping `sp`
between the root and the top of the stack. -/
theorem prologue_runs {env : MachEnv} {placement : Placement} {asm : AsmOut} {stub : ReactorStub}
    {top stackLow : Nat} {start : MachState}
    (placed : target.Placed env placement (reactorInstrs stub) asm start.mem)
    (pc : start.pc = SelTarget.codeAddr placement asm 0) (running : start.exitStatus = none)
    (sp : start.regs .sp = some (BitVec.ofNat 64 top)) (aligned : top % 16 = 0)
    (below : top < 2 ^ 63) (frame : stackLow + reactorStack stub.rootBytes ≤ top)
    (stack : start.mem.writable stackLow (top - stackLow) = true) :
    ∃ (steps : Nat) (final : MachState), steps ≤ (prologue stub.rootBytes).length ∧
      target.stepN env steps start = some final ∧
      final.pc = SelTarget.codeAddr placement asm (prologue stub.rootBytes).length ∧
      final.exitStatus = none ∧
      final.regs .sp = some (BitVec.ofNat 64 (top - reactorStack stub.rootBytes)) ∧
      final.regs .x0 = some (BitVec.ofNat 64 (top - reactorStack stub.rootBytes)) ∧
      (∀ r ∈ target.keptRegs, (final.regs r).isSome) ∧ final.world = start.world ∧
      final.mem.regions = start.mem.regions ∧
      final.mem.readBytes (top - reactorStack stub.rootBytes) stub.rootBytes =
        List.replicate stub.rootBytes 0 ∧
      target.SpWithin env start steps (top - reactorStack stub.rootBytes) top := by
  have topNat : (BitVec.ofNat 64 top).toNat = top := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have stackBytes := reactorFrame_stackBytes stub.rootBytes
  have reserve : reactorStack stub.rootBytes = 16 + roundUp16 stub.rootBytes := rfl
  have roundUp : stub.rootBytes ≤ roundUp16 stub.rootBytes := by simp [roundUp16]; omega
  have rootNat : (BitVec.ofNat 64 (top - reactorStack stub.rootBytes)).toNat =
      top - reactorStack stub.rootBytes := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have rootAligned : (top - reactorStack stub.rootBytes) % 16 = 0 := by
    simp only [reserve, roundUp16]; omega
  -- every register but `sp` is zeroed
  obtain ⟨zregs, zrun, zval⟩ := zeroRegs_runs zeroedRegs start (by decide)
  have zeroed : ∀ r, r ≠ .sp → zregs r = some 0 := fun r notSp => by
    rw [zval]; simp [mem_zeroedRegs r notSp]
  have zsp : zregs .sp = some (BitVec.ofNat 64 top) := by
    rw [zval]; simpa [show Reg.sp ∉ zeroedRegs by decide] using sp
  let zeroedState : MachState := { start with regs := zregs }
  -- the head of the prologue: the record, and the reserve of the root
  obtain ⟨entered, enterRun, enterSp, enterFp, enterRegs, -, -, enterRegions, -, enterWorld,
    enterExit⟩ := enter_runs (reactorFrame stub.rootBytes) zeroedState top 0
    (by simpa [SelTarget.retBytes] using zsp) (zeroed .x30 (by decide)) (by omega)
    (by omega) aligned
    (by rw [stackBytes]; exact SelTarget.writable_sub stack (by omega) (by omega))
    (fun _ => rfl)
    (fun r member => by
      have notSp : r ≠ .sp := by
        simp only [SelTarget.keptRegs, List.mem_cons] at member
        rcases member with rfl | member
        · decide
        · revert r; decide
      show (zregs r).isSome = true
      rw [zeroed r notSp]; rfl)
    (fun _ h => absurd h (by simp [reactorFrame]))
  rw [enter_reactorFrame, stackBytes] at enterRun
  replace enterSp : entered.regs .sp = some (BitVec.ofNat 64 (top - reactorStack stub.rootBytes)) := by
    rw [← stackBytes]; exact enterSp
  have spIn : ∀ state : MachState, state.regs .sp = some (BitVec.ofNat 64 (top - reactorStack stub.rootBytes)) →
      target.SpIn (top - reactorStack stub.rootBytes) top state :=
    fun state held => ⟨_, held, by rw [rootNat]; omega, by rw [rootNat]; omega⟩
  have enterX0 : entered.regs .x0 = some 0 := by
    exact (enterRegs .x0 (by decide) (by decide) (by decide)).trans (zeroed .x0 (by decide))
  -- the stores of zero over the root
  have storesFit : ∀ store ∈ zeroStores stub.rootBytes,
      (top - reactorStack stub.rootBytes) + store.2 + store.1.bytes < 2 ^ 64 ∧
      entered.mem.writable ((top - reactorStack stub.rootBytes) + store.2) store.1.bytes = true :=
    fun store member => by
      have := zeroStores_le member
      refine ⟨by omega, SelTarget.writable_sub (mem := entered.mem) (addr := stackLow)
        (count := top - stackLow) ?_ (by omega) (by omega)⟩
      rw [(SelTarget.access_of_regions enterRegions _ _).2]; exact stack
  obtain ⟨stored, storeRun, storeRegions, storeZero, storeKept⟩ := zeroStores_runs
    (low := top - reactorStack stub.rootBytes) (high := top) (rsp := BitVec.ofNat 64 (top - reactorStack stub.rootBytes))
    (by rw [rootNat]; exact rootAligned) (by rw [rootNat]; omega) (zeroStores stub.rootBytes) entered
    enterSp enterX0 (by rw [rootNat]; exact storesFit)
  rw [rootNat] at storeZero storeKept
  -- the move of the root's address into `x0`
  let storedState : MachState := { entered with mem := stored }
  let final : MachState := storedState.setReg .x0 (BitVec.ofNat 64 (top - reactorStack stub.rootBytes))
  have moveRun : target.RunsIn (top - reactorStack stub.rootBytes) top [Instr.addImm .x0 .sp 0]
      storedState { final with pc := storedState.pc } :=
    .cons _ _ _ _ _ (spIn _ enterSp) rfl (by simp [execBasic, final, storedState, enterSp])
      (.nil _ (spIn _ (by simp [final, storedState, MachState.setReg, enterSp])))
  -- the whole prologue as one run, and as a run of the machine
  have pieces : prologue stub.rootBytes = zeroedRegs.map (fun r => .movz r 0 0) ++
      ((pushRecord ++ moveSp true (roundUp16 stub.rootBytes)) ++
        ((zeroStores stub.rootBytes).map storeInstr ++ [.addImm .x0 .sp 0])) := by
    simp [prologue, zeroRoot_eq]
  have whole : target.RunsIn (top - reactorStack stub.rootBytes) top (prologue stub.rootBytes) start
      { final with pc := storedState.pc } := by
    rw [pieces]
    exact (zrun.runsIn ⟨_, sp, by rw [topNat]; omega, by rw [topNat]; omega⟩).append
      (enterRun.append (storeRun.append moveRun))
  have pieceAt : PieceAt (reactorInstrs stub) (prologue stub.rootBytes) 0 := fun i h => by
    rw [reactorInstrs_eq, Nat.zero_add, List.getElem?_append_left h]
    exact List.getElem?_eq_getElem h
  obtain ⟨steps, fewer, ran, within⟩ := SelTarget.RunsIn.machine_le laws oneStep whole pieceAt
    placed running
  have startIs : target.withPc start (SelTarget.codeAddr placement asm 0) = start := by
    rw [← pc]
  rw [startIs] at ran within
  simp only [Nat.zero_add] at ran
  have calleeSaved : ∀ r ∈ target.kit.conv.calleeSaved,
      r ≠ .sp ∧ r ≠ .x29 ∧ r ∉ target.kit.conv.scratch := by decide
  refine ⟨steps, _, fewer, ran, rfl, ?_, ?_, ?_, fun r member => ?_, ?_, ?_, ?_, within⟩
  · exact enterExit.trans running
  · simp [final, storedState, MachState.setReg, enterSp]
  · simp [final, storedState, MachState.setReg]
  · by_cases isX0 : r = .x0
    · simp [final, storedState, MachState.setReg, isX0]
    · simp only [final, storedState, MachState.setReg, isX0, ↓reduceIte]
      rcases List.mem_cons.mp member with rfl | member
      · exact enterFp
      · obtain ⟨notSp, notFp, notScratch⟩ := calleeSaved r member
        have := enterRegs r notSp notFp notScratch
        show (entered.regs r).isSome = true
        rw [show entered.regs r = zregs r from this, zeroed r notSp]; rfl
  · exact enterWorld
  · exact storeRegions.trans enterRegions
  · apply List.ext_getElem (by simp [Memory.readBytes])
    intro i lt _
    have inside : i < stub.rootBytes := by simpa [Memory.readBytes] using lt
    obtain ⟨store, member, low, high⟩ := zeroStores_cover inside
    simp only [Memory.readBytes, List.getElem_map, List.getElem_range, List.getElem_replicate]
    exact storeZero _ ⟨store, member, by omega, by omega⟩

/-- No instruction of the prologue is a label. -/
theorem prologue_noLabel (rootBytes l : Nat) : Instr.label l ∉ prologue rootBytes := by
  have moveSp : Instr.label l ∉ moveSp true (roundUp16 rootBytes) := by
    rw [(moveSp_eq true _).1]; simp
  simp [prologue, pushRecord, moveSp, zeroRoot]

/-- The loop's label is the first label of the reactor, after the prologue and the call of
`init`. -/
theorem labelIndex_loop (stub : ReactorStub) :
    target.labelIndex (reactorInstrs stub) 0 = some ((prologue stub.rootBytes).length + 1) := by
  unfold SelTarget.labelIndex
  rw [List.findIdx?_eq_some_iff_getElem]
  have instrs := reactorInstrs_eq stub
  have length : (prologue stub.rootBytes).length + 1 < (reactorInstrs stub).length := by
    rw [instrs]; simp
  refine ⟨length, ?_, fun j lt => ?_⟩
  · simp [instrs]
  · by_cases inside : j < (prologue stub.rootBytes).length
    · have : (reactorInstrs stub)[j] = (prologue stub.rootBytes)[j] := by
        simp only [instrs]; exact List.getElem_append_left inside
      rw [this]
      have notLabel := prologue_noLabel stub.rootBytes
      cases member : (prologue stub.rootBytes)[j] <;> simp <;>
        first | rfl | (exfalso; apply prologue_noLabel stub.rootBytes _; rw [← member]; exact List.getElem_mem _)
    · obtain rfl : j = (prologue stub.rootBytes).length := by omega
      simp [instrs, target]

end Millipede.A64

namespace Millipede.Link

open A64
open Millipede.Backend

namespace ReactorCode

variable {run : HeadlineRun}

/-- The reactor's code is placed in a memory that holds the program's code. -/
theorem placed (code : ReactorCode A64.link run) {mem : Memory}
    (codeIn : target.CodeIn (run.env A64.link) mem code.placement.code) :
    target.Placed (run.env A64.link) code.placement (reactorInstrs run.stub) code.asm mem :=
  ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, codeIn⟩

/-- The callee's stack pointer at its entry is the root's address, since a call takes no stack for
its return address. -/
theorem _root_.Millipede.Link.HeadlineRun.entrySp_eq (run : HeadlineRun) :
    run.entrySp A64.link = BitVec.ofNat 64 (run.rootAddr A64.link) := by
  simp [HeadlineRun.entrySp]

/-- **The reactor's call enters its callee.** From a state in the reactor's frame, with `x0` at the
root, at a `bl` of the callee's symbol, one step reaches the callee's entry under AAPCS64, with
the root's address as the one argument and the instruction after the call as the return address.
The step keeps the events and every byte. -/
theorem call_entered (code : ReactorCode A64.link run) (loads : Loader.StackPlaced 0 run.config run.loaded)
    {callee : Callee} (reaches : code.CallReaches callee) {state : MachState} {i : Nat}
    (running : state.exitStatus = none)
    (sp : state.regs .sp = some (BitVec.ofNat 64 (run.rootAddr A64.link)))
    (kept : ∀ r ∈ target.keptRegs, (state.regs r).isSome)
    (x0 : state.regs .x0 = some (BitVec.ofNat 64 (run.rootAddr A64.link)))
    (stack : state.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true)
    (codeIn : target.CodeIn (run.env A64.link) state.mem code.placement.code)
    (at_ : (reactorInstrs run.stub)[i]? = some (.bl callee.sym))
    (pc : state.pc = SelTarget.codeAddr code.placement code.asm i) :
    ∃ entry, A64.step (run.env A64.link) state = some entry ∧
      code.Entered callee (SelTarget.codeAddr code.placement code.asm (i + 1)) entry ∧
      entry.world = state.world ∧ (∀ a, entry.mem.bytes a = state.mem.bytes a) ∧
      entry.exitStatus = none := by
  obtain ⟨topAligned, sized, ⟨low, below⟩, -, -⟩ := loads
  have fits := reaches.fits
  have above := reaches.above
  have reserve : run.rootAddr A64.link = run.config.stackTop - (16 + roundUp16 run.rootBytes) := rfl
  have rootBelow : run.rootAddr A64.link ≤ run.config.stackTop := by omega
  have rootNat : (BitVec.ofNat 64 (run.rootAddr A64.link)).toNat = run.rootAddr A64.link := by
    simp only [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have aligned : run.rootAddr A64.link % 16 = 0 := by
    rw [reserve]; simp only [roundUp16]; omega
  have placed := code.placed codeIn
  have noC : target.cCall (run.env A64.link) callee.addr = none := reaches.noC
  obtain ⟨entry, stepped, entryPc, entrySp, retAt, kept', mem, regions, -, world, exit⟩ :=
    A64.call_step (run.env A64.link) code.placement _ code.asm state i callee.sym callee.addr _ placed
      at_ pc running reaches.placed noC sp (by rw [rootNat]; exact aligned) (by simp)
      (by simp [Memory.writable]) (fun _ => rfl)
  have entrySp' := HeadlineRun.entrySp_eq run
  have entryNat : (run.entrySp A64.link).toNat = run.rootAddr A64.link := by
    rw [entrySp', rootNat]
  have stackEntry : entry.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true := by
    rw [(SelTarget.access_of_regions (mem := state.mem) (mem' := entry.mem) regions _ _).2]; exact stack
  have retZero : link.retBytes = 0 := rfl
  refine ⟨entry, stepped, ⟨⟨?_, exit, ?_, ?_, retAt, ⟨fun j hj hj' => ?_, fun j hj hge => ?_⟩, ?_, ?_, ?_⟩,
    fun _ => rfl, ?_, ?_⟩, world, fun a => mem a (by simp [inRange]), exit⟩
  · exact entryPc
  · rw [entrySp']; simpa using entrySp
  · simp only [Nat.add_zero]; rw [entryNat]; exact aligned
  · obtain rfl : j = 0 := by simp at hj'; omega
    exact (kept' .x0 (.inl (by decide))).trans x0
  · exact absurd hj (by
      have : link.kit.conv.args.length = 8 := rfl
      have : [BitVec.ofNat 64 (run.rootAddr A64.link)].length = 1 := rfl
      omega)
  · exact fun r member => by
      rw [show link.regs entry r = state.regs r from kept' r (.inr member)]; exact kept r member
  · refine ⟨by rw [entryNat]; simp only [HeadlineRun.stackLow] at *; omega, ?_⟩
    rw [entryNat, retZero]
    exact SelTarget.writable_sub stackEntry (by simp only [HeadlineRun.stackLow] at *; omega)
      (by simp only [HeadlineRun.stackLow] at *; omega)
  · rw [entryNat, retZero]; omega
  · exact stackEntry
  · exact SelTarget.CodeIn.of_kept codeIn (laws.step_kept _ _ _ stepped)

end ReactorCode

end Millipede.Link

namespace Millipede.A64

open Millipede.Link
open Millipede.Backend

/-- The address of the reactor's loop, the label after the call of `init`. -/
def loopAddr {run : HeadlineRun} (code : ReactorCode link run) : BitVec 64 :=
  SelTarget.codeAddr code.placement code.asm ((prologue run.rootBytes).length + 1)

/-- The address `step` returns to, the jump back to the loop. -/
def stepRet {run : HeadlineRun} (code : ReactorCode link run) : BitVec 64 :=
  SelTarget.codeAddr code.placement code.asm ((prologue run.rootBytes).length + 4)

/-- **The reactor's prologue and call of `init` are run.** -/
theorem initEnters {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) (reaches : code.CallReaches code.init) :
    InitEnters code (loopAddr code) := by
  have loads := load_stack (L := link) assumptions.loads
  obtain ⟨topAligned, sized, ⟨low, below⟩, pointer, writable⟩ := loads
  have fits : reactorStack run.rootBytes + code.init.need ≤ run.config.stackSize :=
    code.initCode.fits
  have retZero : link.retBytes = 0 := rfl
  have stubSteps : (link.stubSteps run.rootBytes).1 = (prologue run.rootBytes).length + 1 := by
    simp [reactorSteps, prologue, pushRecord, zeroRoot, zeroedRegs]; omega
  have stack : (startState run.loaded).mem.writable run.stackLow
      (run.config.stackTop - run.stackLow) = true := by
    show run.loaded.memory.writable (run.config.stackTop - run.config.stackSize)
      (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) = true
    rw [show run.config.stackTop - (run.config.stackTop - run.config.stackSize) =
      run.config.stackSize by omega]
    exact writable
  obtain ⟨steps, started, fewer, ran, pcM, exitM, spM, x0M, keptM, worldM, regionsM, rootM, within⟩ :=
    prologue_runs (env := run.env link) (placement := code.placement) (asm := code.asm)
      (stub := run.stub) (top := run.config.stackTop) (stackLow := run.stackLow)
      (start := startState run.loaded) (code.placed code.codeIn) code.start.symm rfl
      (by simp [startState, pointer]) topAligned (by omega) (by simp only [HeadlineRun.stackLow]; omega)
      stack
  replace fewer : steps ≤ (prologue run.rootBytes).length := fewer
  replace spM : started.regs .sp = some (BitVec.ofNat 64 (run.rootAddr link)) := spM
  replace x0M : started.regs .x0 = some (BitVec.ofNat 64 (run.rootAddr link)) := x0M
  have stackM : started.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true := by
    rw [(SelTarget.access_of_regions (mem := (startState run.loaded).mem) regionsM _ _).2]; exact stack
  have codeM : target.CodeIn (run.env link) started.mem code.placement.code :=
    SelTarget.CodeIn.of_kept code.codeIn (SelTarget.MemKept.of_stepN laws steps ran)
  have atCall : (reactorInstrs run.stub)[(prologue run.rootBytes).length]? =
      some (.bl code.init.sym) := by
    rw [reactorInstrs_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, code.initSym]
    rfl
  obtain ⟨entry, stepped, entered, worldE, bytesE, exitE⟩ := code.call_entered
    ⟨topAligned, sized, ⟨low, below⟩, pointer, writable⟩ reaches exitM spM keptM x0M stackM codeM
    atCall pcM
  have rootNat : (BitVec.ofNat 64 (run.rootAddr link)).toNat = run.rootAddr link := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simp only [HeadlineRun.rootAddr]; omega)
  have rootLe : run.rootAddr link ≤ run.config.stackTop := by simp only [HeadlineRun.rootAddr]; omega
  have oneStep : target.stepN (run.env link) 1 started = some entry := by simp [SelTarget.stepN, stepped]
  refine ⟨steps + 1, entry, by omega, by omega, ?_, entered, worldE.trans worldM, ?_, ?_⟩
  · rw [SelTarget.stepN_add, ran, Option.bind_some]; exact oneStep
  · exact (Memory.readBytes_congr (mem := started.mem) fun i _ => bytesE _).trans rootM
  · refine SelTarget.SpWithin.append (within.widen (Nat.le_of_eq (by simp [HeadlineRun.rootAddr])) (Nat.le_refl _)) ran
      (SelTarget.SpWithin.one ⟨_, spM, by rw [rootNat]; omega, by rw [rootNat]; omega⟩ stepped
        ⟨_, by rw [entered.entryOk.spAt, HeadlineRun.entrySp_eq], by rw [rootNat]; omega,
          by rw [rootNat]; omega⟩)

/-- The reactor's instructions, with the size of the root as the run has it. -/
theorem instrs_eq (run : HeadlineRun) :
    reactorInstrs run.stub = prologue run.rootBytes ++
      [.bl run.stub.init, .label 0, .addImm .x0 .sp 0, .bl run.stub.step, .b 0] :=
  reactorInstrs_eq _

/-- The reactor's loop starts with a label, which takes no bytes, so the instruction after it is
where the label is. -/
theorem addr_label {run : HeadlineRun} (code : ReactorCode link run) :
    SelTarget.codeAddr code.placement code.asm ((prologue run.rootBytes).length + 2) =
      loopAddr code := by
  have labelAt : (reactorInstrs run.stub)[(prologue run.rootBytes).length + 1]? = some (.label 0) := by
    rw [instrs_eq run, List.getElem?_append_right (by omega)]; simp
  rw [loopAddr, FixedAsm.codeAddr_succ (placedFixed (code.placed code.codeIn)).assembled labelAt]
  simp [fixedAsm]

/-- **The reactor's call of `step` is run.** -/
theorem stepEnters {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) (reaches : code.CallReaches code.step) :
    StepEnters code (loopAddr code) (stepRet code) 1 := by
  intro state frame atLoop
  have loads := load_stack (L := link) assumptions.loads
  obtain ⟨topAligned, sized, ⟨low, below⟩, pointer, writable⟩ := loads
  have fits := reaches.fits
  have above := reaches.above
  have retZero : link.retBytes = 0 := rfl
  have moveAt : (reactorInstrs run.stub)[(prologue run.rootBytes).length + 2]? =
      some (.addImm .x0 .sp 0) := by
    rw [instrs_eq run, List.getElem?_append_right (by omega)]; simp
  have callAt : (reactorInstrs run.stub)[(prologue run.rootBytes).length + 3]? =
      some (.bl code.step.sym) := by
    rw [instrs_eq run, List.getElem?_append_right (by omega), code.stepSym]; simp
  have placed := code.placed frame.code
  have sp : state.regs .sp = some (BitVec.ofNat 64 (run.rootAddr link)) := frame.sp
  have pcMove : state.pc = SelTarget.codeAddr code.placement code.asm
      ((prologue run.rootBytes).length + 2) := atLoop.trans (addr_label code).symm
  have rootNat : (BitVec.ofNat 64 (run.rootAddr link)).toNat = run.rootAddr link := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by simp only [HeadlineRun.rootAddr]; omega)
  have rootLe : run.rootAddr link ≤ run.config.stackTop := by simp only [HeadlineRun.rootAddr]; omega
  have spIn : ∀ s : MachState, s.regs .sp = some (BitVec.ofNat 64 (run.rootAddr link)) →
      target.SpIn (run.rootAddr link - link.retBytes) (run.rootAddr link) s :=
    fun s held => ⟨_, held, by rw [rootNat, retZero]; omega, by rw [rootNat]; omega⟩
  -- the move of the root's address into `x0`
  let moved : MachState := state.setReg .x0 (BitVec.ofNat 64 (run.rootAddr link))
  have moveRun : target.RunsIn (run.rootAddr link - link.retBytes) (run.rootAddr link)
      [Instr.addImm .x0 .sp 0] state { moved with pc := state.pc } :=
    .cons _ _ _ _ _ (spIn _ sp) rfl (by simp [execBasic, moved, sp])
      (.nil _ (spIn _ (by simp [moved, MachState.setReg, sp])))
  have pieceAt : SelTarget.PieceAt (reactorInstrs run.stub) [Instr.addImm .x0 .sp 0]
      ((prologue run.rootBytes).length + 2) := fun i h => by
    obtain rfl : i = 0 := by simp at h; omega
    simpa using moveAt
  obtain ⟨steps, fewer, ran, within⟩ := SelTarget.RunsIn.machine_le laws oneStep moveRun pieceAt
    placed frame.running
  have startIs : target.withPc state (SelTarget.codeAddr code.placement code.asm
      ((prologue run.rootBytes).length + 2)) = state := by rw [← pcMove]
  rw [startIs] at ran within
  have keptRegs : ∀ r ∈ target.keptRegs, r ≠ .x0 := by decide
  -- the call
  obtain ⟨entry, stepped, entered, worldE, bytesE, exitE⟩ := code.call_entered
    ⟨topAligned, sized, ⟨low, below⟩, pointer, writable⟩ reaches
    (state := target.withPc { moved with pc := state.pc }
      (SelTarget.codeAddr code.placement code.asm ((prologue run.rootBytes).length + 2 + 1)))
    (i := (prologue run.rootBytes).length + 3) frame.running (by simp [moved, MachState.setReg, sp])
    (fun r member => by
      simp only [moved, MachState.setReg, keptRegs r member, ↓reduceIte]
      exact frame.kept r member)
    (by simp [moved, MachState.setReg]) frame.stack frame.code callAt rfl
  have oneStep : target.stepN (run.env link) 1
      (target.withPc { moved with pc := state.pc }
        (SelTarget.codeAddr code.placement code.asm ((prologue run.rootBytes).length + 2 + 1))) =
      some entry := by simp [SelTarget.stepN, stepped]
  refine ⟨steps + 1, entry, by omega, ?_, ?_, entered, worldE, fun a _ => bytesE a, ?_⟩
  · show steps + 1 + 1 ≤ 3
    simp at fewer
    omega
  · rw [SelTarget.stepN_add, ran, Option.bind_some]; exact oneStep
  · refine SelTarget.SpWithin.append within ran (SelTarget.SpWithin.one (spIn _ ?_) stepped ?_)
    · simp [moved, MachState.setReg, sp]
    · exact spIn _ (by have := entered.entryOk.spAt; rw [HeadlineRun.entrySp_eq] at this; exact this)

/-- **The reactor's return to its loop is run**: `step` returns to the jump back to the loop's
label, which one step takes. -/
theorem stepReturns {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) : StepReturns code (stepRet code) (loopAddr code) 1 := by
  intro state frame atRet
  obtain ⟨-, sized, ⟨low, below⟩, -, -⟩ := load_stack (L := link) assumptions.loads
  have jumpAt : (reactorInstrs run.stub)[(prologue run.rootBytes).length + 4]? = some (.b 0) := by
    rw [instrs_eq run, List.getElem?_append_right (by omega)]; simp
  have stepped : target.stepCode (reactorInstrs run.stub) ((prologue run.rootBytes).length + 4)
      state = some { pc := (prologue run.rootBytes).length + 1, state := state } := by
    simp [SelTarget.stepCode, jumpAt, target, labelIndex_loop]
  obtain ⟨steps, fewer, ran, keeps⟩ := oneStep (run.env link) code.placement _ code.asm state _ _
    (code.placed frame.code) frame.running atRet stepped
  have spIn : target.SpIn (run.rootAddr link) (run.rootAddr link) state := by
    have rootNat : (BitVec.ofNat 64 (run.rootAddr link)).toNat = run.rootAddr link := by
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by simp only [HeadlineRun.rootAddr]; omega)
    exact ⟨_, frame.sp, by rw [rootNat]; omega, by rw [rootNat]; omega⟩
  refine ⟨steps, _, fewer, ran, ⟨frame.running, frame.sp, frame.kept, frame.stack, frame.defined,
    frame.code⟩, rfl, rfl, rfl, fun k reached hk hreach => ?_⟩
  by_cases before : k < steps
  · exact spIn.of_sp (keeps k reached before hreach)
  · obtain rfl : k = steps := by omega
    rw [ran, Option.some.injEq] at hreach
    exact hreach ▸ spIn.of_sp rfl

/-- **The loader starts the machine** with the process running, no event and `sp` at the top of the
stack. -/
theorem start {run : HeadlineRun} (assumptions : run.Assumptions link.target) : StartOk link run := by
  obtain ⟨-, -, -, pointer, -⟩ := load_stack (L := link) assumptions.loads
  exact ⟨rfl, rfl, by simp [startState, pointer]⟩

/-- **AArch64 runs its own reactor.** The prologue is `prologue_runs` and the calls are
`call_entered`, whose steps the instructions of the reactor add up to, and the jump back to the
loop's label is one step of `oneStep`. -/
def reactorRun : ReactorRun link where
  loopAddr code := loopAddr code
  stepRet code := stepRet code
  tailSteps _ := 1
  frameHoldsRoot rootBytes := by
    show rootBytes ≤ 16 + roundUp16 rootBytes
    simp only [roundUp16]; omega
  start assumptions := start assumptions
  initEnters assumptions code reaches := initEnters assumptions code reaches
  stepEnters assumptions code reaches := stepEnters assumptions code reaches
  stepReturns assumptions code := stepReturns assumptions code

end Millipede.A64

namespace Millipede.Link.Compose

/-- **The headline theorem of AArch64 Linux**, from the claims of the passes: it is
`Compose.link_headline` for `A64.link`, whose machine `reactorSim` proves simulates the source
reactor. -/
theorem a64_headline (claims : PassClaims A64.link) : Headline.Statement A64.linux :=
  Compose.link_headline A64.link_facts claims (reactorSim A64.link_facts A64.reactorRun)

/-- **The machine's call of C on AArch64 is Core's extern call.** The entry the table marks at an
address for a symbol and signature is `CEntry.ofSig` of them, and the target's call of it means
`cCallMeaning`, so `Pending.CCall.of_table` gives the claim. -/
theorem a64_ccall : Pending.CCall.Statement A64.link :=
  Pending.CCall.of_table Backend.MachEnv.cEntryAt (fun _ _ _ _ made => made) fun _ _ => rfl

end Millipede.Link.Compose
