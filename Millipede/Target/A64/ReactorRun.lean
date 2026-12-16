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

/-- Writability transfers across memory states with the same region layout. -/
private theorem writable_of_regions {mem mem' : Memory} (regions : mem'.regions = mem.regions)
    {low size at_ count : Nat} (writable : mem.writable low size = true)
    (lo : low ≤ at_) (hi : at_ + count ≤ low + size) : mem'.writable at_ count = true := by
  rw [(SelTarget.access_of_regions regions _ _).2]; exact SelTarget.writable_sub writable lo hi

/-- One store of `x0`, holding zero, at `[x16 + offset]` writes `width` zero bytes there and
keeps every register, flag, event, exit status and memory region. -/
theorem str_x16_zero {state : MachState} {base : Nat} {width : Flat.Width} {offset : Nat}
    (held : state.regs .x16 = some (BitVec.ofNat 64 base)) (zero : state.regs .x0 = some 0)
    (fits : base + offset + width.bytes < 2 ^ 64)
    (writable : state.mem.writable (base + offset) width.bytes = true) :
    execBasic state state.pc (.str width .x0 .x16 offset) =
      some { state with mem := state.mem.writeNat (base + offset) width.bytes 0 } := by
  have addr : (BitVec.ofNat 64 base + BitVec.ofNat 64 offset).toNat = base + offset := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have notSp : (decide (Reg.x16 = Reg.sp)) = false := rfl
  simp only [execBasic, MachState.store, MachState.addr, held, zero, notSp, addr, storeWord, writable,
    bind, Option.bind_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure]
  rfl

/-- **A chunk of stores of zero** through `x16` clears `count` values of `width` bytes from `base`,
keeping every register, region, event and exit status. The proof runs by induction on `count`,
clearing the prefix first and storing the final value with `str_x16_zero`. -/
theorem zeroChunk_runs (width : Flat.Width) (base : Nat) :
    ∀ (count : Nat) (state : MachState), state.regs .x16 = some (BitVec.ofNat 64 base) →
      state.regs .x0 = some 0 → base + width.bytes * count < 2 ^ 64 →
      state.mem.writable base (width.bytes * count) = true →
      ∃ mem, target.Straight (zeroChunk width count) state { state with mem } ∧
        mem.regions = state.mem.regions ∧
        (∀ a, mem.bytes a =
          if base ≤ a ∧ a < base + width.bytes * count then 0 else state.mem.bytes a)
  | 0, state, _, _, _, _ => ⟨state.mem, .nil _, rfl, fun a => by simp; omega⟩
  | count + 1, state, held, zero, fits, writable => by
    obtain ⟨midMem, run, regions, bytes⟩ := zeroChunk_runs width base count state held zero
      (by rw [Nat.mul_succ] at fits; omega)
      (SelTarget.writable_sub writable (Nat.le_refl _) (by rw [Nat.mul_succ]; omega))
    have exec := str_x16_zero (state := { state with mem := midMem }) (width := width)
      (offset := width.bytes * count) held zero
      (by rw [Nat.mul_succ] at fits; omega)
      (writable_of_regions regions writable (by omega) (by rw [Nat.mul_succ]; omega))
    refine ⟨midMem.writeNat (base + width.bytes * count) width.bytes 0, ?_, regions, fun a => ?_⟩
    · simpa [zeroChunk, List.range_succ] using
        run.append (.cons _ _ _ { state with mem := midMem.writeNat (base + width.bytes * count) width.bytes 0 } _
          rfl exec rfl (.nil _))
    · rw [SelTarget.writeNat_bytes, bytes a, Nat.mul_succ]
      simp only [Nat.zero_div, show UInt8.ofNat 0 = 0 from rfl]
      repeat' split
      all_goals first | rfl | omega

/-- **Stepping `x16` forward** by `bytes` through `x17` adds `bytes` to `x16` and keeps memory,
events, exit status and every register other than `x16` and `x17`. -/
theorem stepBase_runs {state : MachState} {base : Nat} (bytes : Nat)
    (held : state.regs .x16 = some (BitVec.ofNat 64 base)) :
    ∃ next, target.Straight (stepBase bytes) state next ∧
      next.regs .x16 = some (BitVec.ofNat 64 (base + bytes)) ∧
      (∀ r, r ≠ .x16 → r ≠ .x17 → next.regs r = state.regs r) ∧
      next.mem = state.mem ∧ next.world = state.world ∧ next.exitStatus = state.exitStatus := by
  have r1 := Runs.setReg (instr := .movz .x17 bytes 0) (state := state) (r := .x17)
    (value := BitVec.ofNat 64 bytes) rfl (by simp [execBasic, MachState.setReg]) (by decide)
  have r2 := Runs.setReg (instr := .reg .add .x16 .x16 .x17)
    (state := state.setReg .x17 (BitVec.ofNat 64 bytes)) (r := .x16)
    (value := BitVec.ofNat 64 (base + bytes)) rfl
    (by simp [execBasic, held, RegOp.eval, BitVec.ofNat_add]; rfl) (by decide)
  have both := (r1.append r2).mono (regs' := ([Reg.x16, Reg.x17] : List Reg)) (words' := [])
    (by decide) (by simp)
  exact ⟨_, both.1, by simp [MachState.setReg],
    fun r h16 h17 => both.2.regs r (by simp [h16, h17]),
    both.2.mem_eq, both.2.world, both.2.exitStatus⟩

/-- **Clearing full chunks** of 4096 eight-byte words from `x16` clears `32768 * chunks` bytes
from `base` and leaves `x16` at `base + 32768 * chunks`, keeping every register other than `x16`
and `x17`, memory regions, events and exit status. Each step runs `zeroChunk_runs` and then
`stepBase_runs`. -/
theorem zeroChunks_runs (base : Nat) :
    ∀ (chunks : Nat) (state : MachState), state.regs .x16 = some (BitVec.ofNat 64 base) →
      state.regs .x0 = some 0 → base + 32768 * chunks < 2 ^ 64 →
      state.mem.writable base (32768 * chunks) = true →
      ∃ next, target.Straight
          ((List.range chunks).flatMap fun _ =>
            zeroChunk .w8 zeroChunkWords ++ stepBase (8 * zeroChunkWords))
          state next ∧
        next.regs .x16 = some (BitVec.ofNat 64 (base + 32768 * chunks)) ∧
        (∀ r, r ≠ .x16 → r ≠ .x17 → next.regs r = state.regs r) ∧
        next.mem.regions = state.mem.regions ∧
        (∀ a, next.mem.bytes a =
          if base ≤ a ∧ a < base + 32768 * chunks then 0 else state.mem.bytes a) ∧
        next.world = state.world ∧ next.exitStatus = state.exitStatus
  | 0, state, held, _, _, _ =>
    ⟨state, .nil _, held, fun _ _ _ => rfl, rfl, fun a => by simp; omega, rfl, rfl⟩
  | chunks + 1, state, held, zero, fits, writable => by
    -- clear the prefix chunks, then one 32 KiB chunk and step `x16` past it
    obtain ⟨mid, runMid, x16Mid, regsMid, regMid, bytesMid, worldMid, exitMid⟩ :=
      zeroChunks_runs base chunks state held zero (by rw [Nat.mul_succ] at fits; omega)
        (SelTarget.writable_sub writable (Nat.le_refl _) (by rw [Nat.mul_succ]; omega))
    obtain ⟨memChunk, runChunk, regChunk, bytesChunk⟩ :=
      zeroChunk_runs .w8 (base + 32768 * chunks) zeroChunkWords mid x16Mid
        ((regsMid .x0 (by decide) (by decide)).trans zero)
        (by
          rw [show Flat.Width.w8.bytes * zeroChunkWords = 32768 from rfl]
          rw [Nat.mul_succ, ← Nat.add_assoc] at fits
          exact fits)
        (writable_of_regions regMid writable (by omega)
          (by
            rw [show Flat.Width.w8.bytes * zeroChunkWords = 32768 from rfl,
              Nat.mul_succ, ← Nat.add_assoc]
            exact Nat.le_refl _))
    obtain ⟨next, runStep, x16Step, regsStep, memStep, worldStep, exitStep⟩ :=
      stepBase_runs (state := { mid with mem := memChunk }) (8 * zeroChunkWords) x16Mid
    refine ⟨next, ?_, ?_, fun r h16 h17 => (regsStep r h16 h17).trans (regsMid r h16 h17),
      memStep ▸ regChunk.trans regMid, fun a => ?_, worldStep.trans worldMid, exitStep.trans exitMid⟩
    · simpa [List.range_succ, List.flatMap_append] using runMid.append (runChunk.append runStep)
    · simpa [show 8 * zeroChunkWords = 32768 from rfl,
        show base + 32768 * chunks + 32768 = base + 32768 * (chunks + 1) by omega] using x16Step
    · rw [memStep, bytesChunk, bytesMid, show Flat.Width.w8.bytes * zeroChunkWords = 32768 from rfl]
      repeat' split
      all_goals first | rfl | omega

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

/-- The number of instructions `zeroRoot` emits. -/
theorem zeroRoot_length (rootBytes : Nat) :
    (zeroRoot rootBytes).length =
      1 + rootBytes / 8 / zeroChunkWords * (zeroChunkWords + 2) +
        rootBytes / 8 % zeroChunkWords +
        if rootBytes % 8 = 0 then 0 else 2 + rootBytes % 8 := by
  have flatLen : ∀ (n : Nat) (body : List Instr),
      ((List.range n).flatMap fun _ => body).length = n * body.length := by
    intro n body
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, ih, Nat.succ_mul]
  simp only [zeroRoot, flatLen, List.length_append, List.length_cons, List.length_nil]
  split <;> simp [zeroChunk, stepBase] <;> omega

/-- **Clearing the root** with `zeroRoot` writes zero to `[rootAddr, rootAddr + rootBytes)` and
keeps `sp`, memory regions, events, exit status and every register other than `x16` and `x17`. The
proof copies `sp` into `x16`, runs `zeroChunks_runs` for the full 32 KiB chunks, `zeroChunk_runs`
for the remaining words, and `stepBase_runs` plus `zeroChunk_runs` for any trailing bytes. -/
theorem zeroRoot_runs (rootAddr rootBytes : Nat) (state : MachState)
    (sp : state.regs .sp = some (BitVec.ofNat 64 rootAddr)) (zero : state.regs .x0 = some 0)
    (fits : rootAddr + rootBytes < 2 ^ 64)
    (writable : state.mem.writable rootAddr rootBytes = true) :
    ∃ next, target.Straight (zeroRoot rootBytes) state next ∧
      (∀ r, r ≠ .x16 → r ≠ .x17 → next.regs r = state.regs r) ∧
      next.mem.regions = state.mem.regions ∧
      (∀ a, next.mem.bytes a =
        if rootAddr ≤ a ∧ a < rootAddr + rootBytes then 0 else state.mem.bytes a) ∧
      next.world = state.world ∧ next.exitStatus = state.exitStatus := by
  let words := rootBytes / 8
  let chunks := words / zeroChunkWords
  let remWords := words % zeroChunkWords
  have splitWords : 32768 * chunks + 8 * remWords = 8 * words := by
    simp only [chunks, remWords, zeroChunkWords]; omega
  -- copy `sp` into `x16`, clear full 32 KiB chunks, then clear the remaining eight-byte words
  let s1 : MachState := state.setReg .x16 (BitVec.ofNat 64 rootAddr)
  have r1 : target.Straight [.addImm .x16 .sp 0] state s1 :=
    .cons _ _ _ _ _ rfl (by simp [execBasic, sp, s1]; rfl) (by simp [s1, MachState.setReg]) (.nil _)
  have x0S1 : s1.regs .x0 = some 0 := by simpa [s1, MachState.setReg] using zero
  obtain ⟨s2, r2, x16S2, regsS2, regS2, bytesS2, worldS2, exitS2⟩ :=
    zeroChunks_runs rootAddr chunks s1 (by simp [s1]) x0S1 (by omega)
      (SelTarget.writable_sub writable (Nat.le_refl _) (by omega))
  obtain ⟨mem3, r3, regS3, bytesS3⟩ :=
    zeroChunk_runs .w8 (rootAddr + 32768 * chunks) remWords s2 x16S2
      ((regsS2 .x0 (by decide) (by decide)).trans x0S1)
      (by rw [show Flat.Width.w8.bytes = 8 from rfl]; omega)
      (writable_of_regions regS2 writable (by omega)
        (by rw [show Flat.Width.w8.bytes = 8 from rfl]; omega))
  let s3 : MachState := { s2 with mem := mem3 }
  have r123 : target.Straight ([.addImm .x16 .sp 0] ++
      ((List.range chunks).flatMap fun _ =>
        zeroChunk .w8 zeroChunkWords ++ stepBase (8 * zeroChunkWords)) ++
      zeroChunk .w8 remWords) state s3 := by
    simpa [List.append_assoc] using r1.append (r2.append r3)
  have regsS3 : ∀ r, r ≠ .x16 → r ≠ .x17 → s3.regs r = state.regs r := fun r h16 h17 => by
    show s2.regs r = state.regs r
    rw [regsS2 r h16 h17]; simp [s1, MachState.setReg, h16]
  have bytes3 : ∀ a, s3.mem.bytes a =
      if rootAddr ≤ a ∧ a < rootAddr + 8 * words then 0 else state.mem.bytes a := fun a => by
    change mem3.bytes a = _
    rw [bytesS3, bytesS2, show Flat.Width.w8.bytes = 8 from rfl]
    change (if rootAddr + 32768 * chunks ≤ a ∧ a < rootAddr + 32768 * chunks + 8 * remWords then 0
      else if rootAddr ≤ a ∧ a < rootAddr + 32768 * chunks then 0 else state.mem.bytes a) = _
    repeat' split
    all_goals first | rfl | omega
  -- clear any trailing bytes after the words
  by_cases tail : rootBytes % 8 = 0
  · refine ⟨s3, ?_, regsS3, regS3.trans regS2, fun a => ?_, worldS2, exitS2⟩
    · simpa [zeroRoot, words, chunks, remWords, tail] using r123
    · rw [bytes3, show 8 * words = rootBytes by simp only [words]; omega]
  · obtain ⟨s4, r4, x16S4, regsS4, memS4, worldS4, exitS4⟩ :=
      stepBase_runs (state := s3) (8 * remWords) x16S2
    have regS4 : s4.mem.regions = state.mem.regions := by rw [memS4]; exact regS3.trans regS2
    obtain ⟨mem5, r5, regS5, bytesS5⟩ :=
      zeroChunk_runs .w1 (rootAddr + 8 * words) (rootBytes % 8) s4
        (by simpa [show rootAddr + 32768 * chunks + 8 * remWords = rootAddr + 8 * words by omega] using x16S4)
        ((regsS4 .x0 (by decide) (by decide)).trans ((regsS3 .x0 (by decide) (by decide)).trans zero))
        (by rw [show Flat.Width.w1.bytes = 1 from rfl]; omega)
        (writable_of_regions regS4 writable (by omega)
          (by rw [show Flat.Width.w1.bytes = 1 from rfl]; omega))
    refine ⟨{ s4 with mem := mem5 }, ?_,
      fun r h16 h17 => (regsS4 r h16 h17).trans (regsS3 r h16 h17),
      regS5.trans regS4, fun a => ?_, worldS4.trans worldS2, exitS4.trans exitS2⟩
    · simpa [zeroRoot, words, chunks, remWords, tail, List.append_assoc] using
        r123.append (r4.append r5)
    · change mem5.bytes a = _
      rw [bytesS5, memS4]
      change (if rootAddr + 8 * words ≤ a ∧ a < rootAddr + 8 * words + 1 * (rootBytes % 8) then 0
        else s3.mem.bytes a) = _
      rw [bytes3]
      repeat' split
      all_goals first | rfl | omega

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
  obtain ⟨storedState, zeroRun, storedRegs, storedRegions, storedBytes, storedWorld, storedExit⟩ :=
    zeroRoot_runs (top - reactorStack stub.rootBytes) stub.rootBytes entered enterSp enterX0
      (by omega) (writable_of_regions enterRegions stack (by omega) (by omega))
  have storedSp : storedState.regs .sp = some (BitVec.ofNat 64 (top - reactorStack stub.rootBytes)) :=
    zeroRun.sp.trans enterSp
  -- the move of the root's address into `x0`
  let final : MachState := storedState.setReg .x0 (BitVec.ofNat 64 (top - reactorStack stub.rootBytes))
  have moveRun : target.RunsIn (top - reactorStack stub.rootBytes) top [Instr.addImm .x0 .sp 0]
      storedState final :=
    .cons _ _ _ _ _ (spIn _ storedSp) rfl (by simp [execBasic, final, storedSp]; rfl)
      (.nil _ (spIn _ (by simp [final, MachState.setReg, storedSp])))
  -- the whole prologue as one run, and as a run of the machine
  have pieces : prologue stub.rootBytes = zeroedRegs.map (fun r => .movz r 0 0) ++
      ((pushRecord ++ moveSp true (roundUp16 stub.rootBytes)) ++
        (zeroRoot stub.rootBytes ++ [.addImm .x0 .sp 0])) := by
    simp [prologue]
  have whole : target.RunsIn (top - reactorStack stub.rootBytes) top (prologue stub.rootBytes) start
      final := by
    rw [pieces]
    exact (zrun.runsIn ⟨_, sp, by rw [topNat]; omega, by rw [topNat]; omega⟩).append
      (enterRun.append ((zeroRun.runsIn (spIn _ enterSp)).append moveRun))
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
  have keptNotScratch : ∀ r ∈ target.keptRegs, r ≠ .x16 ∧ r ≠ .x17 := by decide
  refine ⟨steps, _, fewer, ran, rfl, ?_, ?_, ?_, fun r member => ?_, ?_, ?_, ?_, within⟩
  · exact storedExit.trans (enterExit.trans running)
  · simp [final, MachState.setReg, storedSp]
  · simp [final, MachState.setReg]
  · by_cases isX0 : r = .x0
    · simp [final, MachState.setReg, isX0]
    · obtain ⟨notX16, notX17⟩ := keptNotScratch r member
      simp only [final, MachState.setReg, isX0, ↓reduceIte]
      show (storedState.regs r).isSome = true
      rw [storedRegs r notX16 notX17]
      rcases List.mem_cons.mp member with rfl | member
      · exact enterFp
      · obtain ⟨notSp, notFp, notScratch⟩ := calleeSaved r member
        have := enterRegs r notSp notFp notScratch
        show (entered.regs r).isSome = true
        rw [show entered.regs r = zregs r from this, zeroed r notSp]; rfl
  · exact storedWorld.trans enterWorld
  · exact storedRegions.trans enterRegions
  · apply List.ext_getElem (by simp [Memory.readBytes])
    intro i lt _
    have inside : i < stub.rootBytes := by simpa [Memory.readBytes] using lt
    simp only [Memory.readBytes, List.getElem_map, List.getElem_range, List.getElem_replicate]
    rw [show final.mem.bytes (top - reactorStack stub.rootBytes + i) =
      storedState.mem.bytes (top - reactorStack stub.rootBytes + i) from rfl, storedBytes]
    simp [show top - reactorStack stub.rootBytes ≤ top - reactorStack stub.rootBytes + i by omega,
      show top - reactorStack stub.rootBytes + i < top - reactorStack stub.rootBytes + stub.rootBytes by omega]

/-- No instruction of the prologue is a label. -/
theorem prologue_noLabel (rootBytes l : Nat) : Instr.label l ∉ prologue rootBytes := by
  have moveSp : Instr.label l ∉ moveSp true (roundUp16 rootBytes) := by
    rw [(moveSp_eq true _).1]; simp
  simp only [prologue, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  simp [pushRecord, moveSp, zeroRoot, zeroChunk, stepBase]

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
    exact (kept' false .x0 (.inl (by decide))).trans x0
  · exact absurd hj (by
      have : (link.kit.conv.argRegs false).length = 8 := rfl
      have : [BitVec.ofNat 64 (run.rootAddr A64.link)].length = 1 := rfl
      omega)
  · exact fun r member => by
      rw [show link.regs entry r = state.regs r from kept' false r (.inr member)]; exact kept r member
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
    simp [reactorSteps, prologue, pushRecord, zeroRoot_length, zeroedRegs]; omega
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
  have spIn : target.SpIn (run.rootAddr link) (run.rootAddr link) state := by
    have rootNat : (BitVec.ofNat 64 (run.rootAddr link)).toNat = run.rootAddr link := by
      simp only [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by simp only [HeadlineRun.rootAddr]; omega)
    exact ⟨_, frame.sp, by rw [rootNat]; omega, by rw [rootNat]; omega⟩
  obtain ⟨steps, fewer, ran, within⟩ :=
    (codeStep (code.placed frame.code) frame.running atRet stepped).within spIn (spIn.of_sp rfl)
  exact ⟨steps, _, fewer, ran, ⟨frame.running, frame.sp, frame.kept, frame.stack, frame.defined,
    frame.code⟩, rfl, rfl, rfl, within⟩

/-- **The loader starts the machine** with the process running, no event and `sp` at the top of the
stack. -/
theorem start {run : HeadlineRun} (assumptions : run.Assumptions link.target) : StartOk link run := by
  obtain ⟨-, -, -, pointer, -⟩ := load_stack (L := link) assumptions.loads
  exact ⟨rfl, rfl, by simp [startState, pointer]⟩

/-- **AArch64 runs its own reactor.** The prologue is `prologue_runs` and the calls are
`call_entered`, whose steps the instructions of the reactor add up to, and the jump back to the
loop's label is one step of `codeStep`. -/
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

/-- **The headline theorem of AArch64 Linux**: it is
`Compose.link_headline` for `A64.link`, whose machine `reactorSim` proves simulates the source
reactor. -/
theorem a64_headline : Headline.Statement A64.linux :=
  Compose.link_headline A64.link_facts (reactorSim A64.link_facts A64.reactorRun)

/-- **The machine's call of C on AArch64 is Core's extern call.** The entry the table marks at an
address for a symbol and signature is `CEntry.ofSig` of them, and the target's call of it means
`cCallMeaning`, so `Pending.CCall.of_table` gives the claim. -/
theorem a64_ccall : Pending.CCall.Statement A64.link :=
  Pending.CCall.of_table Backend.MachEnv.cEntryAt (fun _ _ _ _ made => made) fun _ _ => rfl

end Millipede.Link.Compose
