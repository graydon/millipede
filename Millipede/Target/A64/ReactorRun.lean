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

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (RunsIn PieceAt)

/-! ## Stores of zero -/

/-- Writability transfers across memory states with the same region layout. -/
private theorem writable_of_regions {mem mem' : Memory} (regions : mem'.regions = mem.regions)
    {low size at_ count : Nat} (writable : mem.writable low size = true) (lo : low ≤ at_)
    (hi : at_ + count ≤ low + size) : mem'.writable at_ count = true := by
  rw [(SelTarget.access_of_regions regions _ _).2]; exact SelTarget.writable_sub writable lo hi

private theorem ite_split {α : Type} (v : α) (f : Nat → α) (lo mid hi a : Nat) (h : lo ≤ mid)
    (h' : mid ≤ hi) :
    (if mid ≤ a ∧ a < hi then v else if lo ≤ a ∧ a < mid then v else f a) =
      if lo ≤ a ∧ a < hi then v else f a := by
  split <;> (try split) <;> (try split) <;>
    first
    | rfl
    | omega

private theorem readBytes_zero_of {mem : Memory} {base len : Nat}
    (h : ∀ a, base ≤ a → a < base + len → mem.bytes a = 0) :
    mem.readBytes base len = List.replicate len 0 := by
  refine List.ext_getElem (by simp [Memory.readBytes]) fun i lt _ => ?_
  simp only [Memory.readBytes, List.getElem_map, List.getElem_range, List.getElem_replicate]
  exact
    h _ (by omega)
      (by
        simp only [Memory.readBytes, List.length_map, List.length_range] at lt; omega)

/-- One store of `x0`, holding zero, at `[x16 + offset]` writes `width` zero bytes there and
keeps every register, flag, event, exit status and memory region. -/
private theorem str_x16_zero {state : MachState} {base : Nat} {width : Flat.Width} {offset : Nat}
    (held : state.regs .x16 = some (BitVec.ofNat 64 base)) (zero : state.regs .x0 = some 0)
    (fits : base + offset + width.bytes < 2 ^ 64)
    (writable : state.mem.writable (base + offset) width.bytes = true) :
    execBasic state state.pc (.str width .x0 .x16 offset) =
      some { state with mem := state.mem.writeNat (base + offset) width.bytes 0 } := by
  have addr : (BitVec.ofNat 64 base + BitVec.ofNat 64 offset).toNat = base + offset := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have notSp : (decide (Reg.x16 = Reg.sp)) = false := rfl
  simp only [execBasic, MachState.store, MachState.addr, held, zero, notSp, addr, storeWord,
    writable, bind, Option.bind_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte, pure]
  rfl

/-- **A chunk of stores of zero** through `x16` clears `count` values of `width` bytes from `base`,
keeping every register, region, event and exit status. The proof runs by induction on `count`,
clearing the prefix first and storing the final value with `str_x16_zero`. -/
private theorem zeroChunk_runs (width : Flat.Width) (base : Nat) :
    ∀ (count : Nat) (state : MachState),
      state.regs .x16 = some (BitVec.ofNat 64 base) →
        state.regs .x0 = some 0 →
        base + width.bytes * count < 2 ^ 64 →
        state.mem.writable base (width.bytes * count) = true →
        ∃ mem,
          target.Straight (zeroChunk width count) state { state with mem } ∧
            mem.regions = state.mem.regions ∧
            (∀ a,
              mem.bytes a =
                if base ≤ a ∧ a < base + width.bytes * count then 0 else state.mem.bytes a)
  | 0, state, _, _, _, _ =>
    ⟨state.mem, .nil _, rfl, fun _ => by
      rw [Nat.mul_zero, Nat.add_zero];
      split <;>
        first
        | omega
        | rfl⟩
  | count + 1, state, held, zero, fits, writable => by
    obtain ⟨midMem, run, regions, bytes⟩ :=
      zeroChunk_runs width base count state held zero
        (by
          rw [Nat.mul_succ] at fits; omega)
        (SelTarget.writable_sub writable (Nat.le_refl _)
          (by
            rw [Nat.mul_succ]; omega))
    let nextMem := midMem.writeNat (base + width.bytes * count) width.bytes 0
    have exec :=
      str_x16_zero (state := { state with mem := midMem }) (width := width) (offset :=
        width.bytes * count) held zero
        (by
          rw [Nat.mul_succ] at fits; omega)
        (writable_of_regions regions writable (by omega)
          (by
            rw [Nat.mul_succ]; omega))
    refine ⟨nextMem, ?_, regions, fun a => ?_⟩
    · simpa [zeroChunk, List.range_succ] using
        run.append (.cons _ _ _ { state with mem := nextMem } _ rfl exec rfl (.nil _))
    · rw [SelTarget.writeNat_bytes, bytes a, Nat.mul_succ, ← Nat.add_assoc base _ width.bytes]
      simp only [Nat.zero_div, show UInt8.ofNat 0 = 0 from rfl]
      exact
        ite_split _ _ base (base + width.bytes * count) (base + width.bytes * count + width.bytes) a
          (by omega) (by omega)

/-- **Stepping `x16` forward** by `bytes` through `x17` adds `bytes` to `x16` and keeps memory,
events, exit status and every register other than `x16` and `x17`. -/
private theorem stepBase_runs {state : MachState} {base : Nat} (bytes : Nat)
    (held : state.regs .x16 = some (BitVec.ofNat 64 base)) :
    ∃ next,
      target.Straight (stepBase bytes) state next ∧
        next.regs .x16 = some (BitVec.ofNat 64 (base + bytes)) ∧
        (∀ r, r ≠ .x16 → r ≠ .x17 → next.regs r = state.regs r) ∧
        next.mem = state.mem ∧ next.world = state.world ∧ next.exitStatus = state.exitStatus := by
  have r1 :=
    Runs.setReg (instr := .movz .x17 bytes 0) (state := state) (r := .x17) (value :=
      BitVec.ofNat 64 bytes) rfl (by simp [execBasic, MachState.setReg]) (by decide)
  have r2 :=
    Runs.setReg (instr := .reg .add .x16 .x16 .x17) (state :=
      state.setReg .x17 (BitVec.ofNat 64 bytes)) (r := .x16) (value :=
      BitVec.ofNat 64 (base + bytes)) rfl
      (by
        simp [execBasic, held, RegOp.eval, BitVec.ofNat_add]; rfl)
      (by decide)
  have both :=
    (r1.append r2).mono (regs' := ([Reg.x16, Reg.x17] : List Reg)) (words' := []) (by decide)
      (by simp)
  exact
    ⟨_, both.1, by simp [MachState.setReg], fun r h16 h17 => both.2.regs r (by simp [h16, h17]),
      both.2.mem_eq, both.2.world, both.2.exitStatus⟩

/-- **Clearing full chunks** of 4096 eight-byte words from `x16` clears `32768 * chunks` bytes
from `base` and leaves `x16` at `base + 32768 * chunks`, keeping every register other than `x16`
and `x17`, memory regions, events and exit status. Each step runs `zeroChunk_runs` and then
`stepBase_runs`. -/
private theorem zeroChunks_runs (base : Nat) :
    ∀ (chunks : Nat) (state : MachState),
      state.regs .x16 = some (BitVec.ofNat 64 base) →
        state.regs .x0 = some 0 →
        base + 32768 * chunks < 2 ^ 64 →
        state.mem.writable base (32768 * chunks) = true →
        ∃ next,
          target.Straight
              ((List.range chunks).flatMap fun _ =>
                zeroChunk .w8 zeroChunkWords ++ stepBase (8 * zeroChunkWords))
              state next ∧
            next.regs .x16 = some (BitVec.ofNat 64 (base + 32768 * chunks)) ∧
            (∀ r, r ≠ .x16 → r ≠ .x17 → next.regs r = state.regs r) ∧
            next.mem.regions = state.mem.regions ∧
            (∀ a,
              next.mem.bytes a =
                if base ≤ a ∧ a < base + 32768 * chunks then 0 else state.mem.bytes a) ∧
            next.world = state.world ∧ next.exitStatus = state.exitStatus
  | 0, state, held, _, _, _ =>
    ⟨state, .nil _, held, fun _ _ _ => rfl, rfl, fun _ => by
      rw [Nat.mul_zero, Nat.add_zero];
      split <;>
        first
        | omega
        | rfl,
      rfl, rfl⟩
  | chunks + 1, state, held, zero, fits, writable => by
    have chunk32 : Flat.Width.w8.bytes * zeroChunkWords = 32768 := rfl
    obtain ⟨mid, runMid, x16Mid, regsMid, regMid, bytesMid, worldMid, exitMid⟩ :=
      zeroChunks_runs base chunks state held zero
        (by
          rw [Nat.mul_succ] at fits; omega)
        (SelTarget.writable_sub writable (Nat.le_refl _)
          (by
            rw [Nat.mul_succ]; omega))
    obtain ⟨memChunk, runChunk, regChunk, bytesChunk⟩ :=
      zeroChunk_runs .w8 (base + 32768 * chunks) zeroChunkWords mid x16Mid
        ((regsMid .x0 (by decide) (by decide)).trans zero)
        (by
          rw [chunk32]; rw [Nat.mul_succ, ← Nat.add_assoc] at fits; exact fits)
        (writable_of_regions regMid writable (by omega)
          (by
            rw [chunk32, Nat.mul_succ, ← Nat.add_assoc]; exact Nat.le_refl _))
    obtain ⟨next, runStep, x16Step, regsStep, memStep, worldStep, exitStep⟩ :=
      stepBase_runs (state := { mid with mem := memChunk }) (8 * zeroChunkWords) x16Mid
    refine
      ⟨next, by
        simpa only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
          List.append_assoc] using runMid.append (runChunk.append runStep),
        by
        simpa [show 8 * zeroChunkWords = 32768 from rfl,
          show base + 32768 * chunks + 32768 = base + 32768 * (chunks + 1) by omega] using x16Step,
        fun r h16 h17 => (regsStep r h16 h17).trans (regsMid r h16 h17),
        memStep ▸ regChunk.trans regMid, fun a => ?_, worldStep.trans worldMid,
        exitStep.trans exitMid⟩
    rw [memStep, bytesChunk, bytesMid, chunk32, Nat.mul_succ, ← Nat.add_assoc]
    exact
      ite_split _ _ base (base + 32768 * chunks) (base + 32768 * chunks + 32768) a (by omega)
        (by omega)

/-! ## The reactor's instructions -/

/-- The instructions before the call of `init`: zero the registers, push the frame record, reserve
and zero the root, and put the root's address in `x0`. -/
@[expose] public def prologue (rootBytes : Nat) : List Instr :=
  zeroedRegs.map (fun r => .movz r 0 0) ++ pushRecord ++ moveSp true (roundUp16 rootBytes) ++
    zeroRoot rootBytes ++
    [.addImm .x0 .sp 0]

/-- The reactor's instructions are the prologue, the call of `init`, and the loop. -/
public theorem reactorInstrs_eq (stub : ReactorStub) :
    reactorInstrs stub =
      prologue stub.rootBytes ++
        [.bl stub.init, .label 0, .addImm .x0 .sp 0, .bl stub.step, .b 0] := by
  simp [reactorInstrs, prologue]

/-- The frame of the reactor: the record and the root, which is its data block. -/
@[expose] public def reactorFrame (rootBytes : Nat) : Frame :=
  { savedRegs := [], outArgWords := 0, saveSlots := 0, spillSlots := 0, dataBytes := rootBytes }

/-- The reactor's frame occupies the bytes `reactorStack` gives. -/
public theorem reactorFrame_stackBytes (rootBytes : Nat) :
    (reactorFrame rootBytes).stackBytes = reactorStack rootBytes := by
  simp [reactorFrame, Frame.stackBytes, Frame.rbpOffset, Frame.bodyBytes, Frame.dataOffset,
    reactorStack, roundUp16]
  omega

/-- The head of the reactor's prologue is the prologue of its frame. -/
public theorem enter_reactorFrame (rootBytes : Nat) :
    target.kit.enter (reactorFrame rootBytes) =
      pushRecord ++ moveSp true (roundUp16 rootBytes) := by
  simp [kit, enter, reactorFrame, Frame.bodyBytes, Frame.dataOffset, roundUp16]

/-! ## The prologue -/

/-- **Moves of zero** into registers other than `sp` run straight and set those registers. -/
public theorem zeroRegs_runs :
    ∀ (regs : List Reg) (state : MachState),
      .sp ∉ regs →
        ∃ regs',
          target.Straight (regs.map fun r => .movz r 0 0) state { state with regs := regs' } ∧
            ∀ r, regs' r = if r ∈ regs then some 0 else state.regs r
  | [], state, _ => ⟨state.regs, .nil _, by simp⟩
  | reg :: regs, state, notSp => by
    have notHead : reg ≠ .sp := fun h => notSp (h ▸ List.mem_cons_self)
    obtain ⟨regs', run, value⟩ :=
      zeroRegs_runs regs (state.setReg reg 0) (fun h => notSp (List.mem_cons_of_mem _ h))
    refine ⟨regs', .cons _ _ _ (state.setReg reg 0) _ rfl ?_ ?_ run, fun r => ?_⟩
    · simp [execBasic, MachState.setReg]
    · simp [MachState.setReg, Ne.symm notHead]
    · rw [value]
      by_cases head : r = reg <;> by_cases member : r ∈ regs <;>
        simp [head, member, MachState.setReg]

/-- Every register but `sp` is zeroed by the reactor. -/
public theorem mem_zeroedRegs (r : Reg) (notSp : r ≠ .sp) : r ∈ zeroedRegs := by
  cases r <;>
    first
    | exact absurd rfl notSp
    | decide

/-- The number of instructions `zeroRoot` emits. -/
public theorem zeroRoot_length (rootBytes : Nat) :
    (zeroRoot rootBytes).length =
      1 + rootBytes / 8 / zeroChunkWords * (zeroChunkWords + 2) + rootBytes / 8 % zeroChunkWords +
        if rootBytes % 8 = 0 then 0 else 2 + rootBytes % 8 := by
  have flatLen :
    ∀ (n : Nat) (body : List Instr),
      ((List.range n).flatMap fun _ => body).length = n * body.length :=
    fun n body => by
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, ih, Nat.succ_mul]
  simp only [zeroRoot, flatLen, List.length_append, List.length_cons, List.length_nil]
  split <;> simp [zeroChunk, stepBase] <;> omega

/-- **Clearing the root** with `zeroRoot` writes zero to `[rootAddr, rootAddr + rootBytes)` and
keeps `sp`, memory regions, events, exit status and every register other than `x16` and `x17`. The
proof copies `sp` into `x16`, runs `zeroChunks_runs` for the full 32 KiB chunks, `zeroChunk_runs`
for the remaining words, and `stepBase_runs` plus `zeroChunk_runs` for any trailing bytes. -/
public theorem zeroRoot_runs (rootAddr rootBytes : Nat) (state : MachState)
    (sp : state.regs .sp = some (BitVec.ofNat 64 rootAddr)) (zero : state.regs .x0 = some 0)
    (fits : rootAddr + rootBytes < 2 ^ 64)
    (writable : state.mem.writable rootAddr rootBytes = true) :
    ∃ next,
      target.Straight (zeroRoot rootBytes) state next ∧
        (∀ r, r ≠ .x16 → r ≠ .x17 → next.regs r = state.regs r) ∧
        next.mem.regions = state.mem.regions ∧
        (∀ a,
          next.mem.bytes a =
            if rootAddr ≤ a ∧ a < rootAddr + rootBytes then 0 else state.mem.bytes a) ∧
        next.world = state.world ∧ next.exitStatus = state.exitStatus := by
  let words := rootBytes / 8; let chunks := words / zeroChunkWords;
  let remWords := words % zeroChunkWords
  have splitWords : 32768 * chunks + 8 * remWords = 8 * words := by
    simp only [chunks, remWords, zeroChunkWords]; omega
  have w8 : Flat.Width.w8.bytes = 8 := rfl; have w1 : Flat.Width.w1.bytes = 1 := rfl
  let s1 : MachState := state.setReg .x16 (BitVec.ofNat 64 rootAddr)
  have r1 : target.Straight [.addImm .x16 .sp 0] state s1 :=
    .cons _ _ _ _ _ rfl
      (by
        simp [execBasic, sp, s1]; rfl)
      (by simp [s1, MachState.setReg]) (.nil _)
  obtain ⟨s2, r2, x16S2, regsS2, regS2, bytesS2, worldS2, exitS2⟩ :=
    zeroChunks_runs rootAddr chunks s1 (by simp [s1]) (by simpa [s1, MachState.setReg] using zero)
      (by omega) (SelTarget.writable_sub writable (Nat.le_refl _) (by omega))
  obtain ⟨mem3, r3, regS3, bytesS3⟩ :=
    zeroChunk_runs .w8 (rootAddr + 32768 * chunks) remWords s2 x16S2
      ((regsS2 .x0 (by decide) (by decide)).trans (by simpa [s1, MachState.setReg] using zero))
      (by
        rw [w8]; omega)
      (writable_of_regions regS2 writable (by omega)
        (by
          rw [w8]; omega))
  let s3 : MachState := { s2 with mem := mem3 }
  have r123 :
    target.Straight
      ([.addImm .x16 .sp 0] ++
        ((List.range chunks).flatMap fun _ =>
          zeroChunk .w8 zeroChunkWords ++ stepBase (8 * zeroChunkWords)) ++
        zeroChunk .w8 remWords)
      state s3 := by
    simpa only [List.append_assoc] using r1.append (r2.append r3)
  have regsS3 : ∀ r, r ≠ .x16 → r ≠ .x17 → s3.regs r = state.regs r := fun r h16 h17 => by
    show s2.regs r = state.regs r; rw [regsS2 r h16 h17]; simp [s1, MachState.setReg, h16]
  have bytes3 :
    ∀ a,
      s3.mem.bytes a = if rootAddr ≤ a ∧ a < rootAddr + 8 * words then 0 else state.mem.bytes a :=
    fun a => by
    change mem3.bytes a = _
    rw [bytesS3, bytesS2, w8,
      show rootAddr + 32768 * chunks + 8 * remWords = rootAddr + 8 * words by omega]
    exact
      ite_split _ _ rootAddr (rootAddr + 32768 * chunks) (rootAddr + 8 * words) a
        (Nat.le_add_right _ _) (by omega)
  by_cases tail : rootBytes % 8 = 0
  · refine
      ⟨s3, by
        simpa only [zeroRoot, words, chunks, remWords, tail, ↓reduceIte, List.append_nil] using
          r123,
        regsS3, regS3.trans regS2, fun a => by rw [bytes3, show 8 * words = rootBytes by omega],
        worldS2, exitS2⟩
  · obtain ⟨s4, r4, x16S4, regsS4, memS4, worldS4, exitS4⟩ :=
      stepBase_runs (state := s3) (8 * remWords) x16S2
    have regS4 : s4.mem.regions = state.mem.regions := by
      rw [memS4]; exact regS3.trans regS2
    obtain ⟨mem5, r5, regS5, bytesS5⟩ :=
      zeroChunk_runs .w1 (rootAddr + 8 * words) (rootBytes % 8) s4
        (by
          simpa [show rootAddr + 32768 * chunks + 8 * remWords = rootAddr + 8 * words by
                omega] using
            x16S4)
        ((regsS4 .x0 (by decide) (by decide)).trans
          ((regsS3 .x0 (by decide) (by decide)).trans zero))
        (by
          rw [w1]; omega)
        (writable_of_regions regS4 writable (by omega)
          (by
            rw [w1]; omega))
    refine
      ⟨{ s4 with mem := mem5 }, by
        simpa only [zeroRoot, words, chunks, remWords, tail, Bool.false_eq_true, ↓reduceIte,
          List.append_assoc] using r123.append (r4.append r5),
        fun r h16 h17 => (regsS4 r h16 h17).trans (regsS3 r h16 h17), regS5.trans regS4, fun a =>
        ?_, worldS4.trans worldS2, exitS4.trans exitS2⟩
    change mem5.bytes a = _
    rw [bytesS5, memS4, bytes3, w1,
      show rootAddr + 8 * words + 1 * (rootBytes % 8) = rootAddr + rootBytes by omega]
    exact
      ite_split _ _ rootAddr (rootAddr + 8 * words) (rootAddr + rootBytes) a (Nat.le_add_right _ _)
        (by omega)

/-- **The reactor's prologue runs straight within the frame**, zeroing registers and the root. -/
public theorem prologue_runsIn {rootBytes top stackLow : Nat} {start : MachState}
    (sp : start.regs .sp = some (BitVec.ofNat 64 top)) (aligned : top % 16 = 0)
    (below : top < 2 ^ 63) (frame : stackLow + reactorStack rootBytes ≤ top)
    (stack : start.mem.writable stackLow (top - stackLow) = true) :
    ∃ final : MachState,
      target.RunsIn (top - reactorStack rootBytes) top (prologue rootBytes) start final ∧
        final.exitStatus = start.exitStatus ∧
        final.regs .sp = some (BitVec.ofNat 64 (top - reactorStack rootBytes)) ∧
        final.regs .x0 = some (BitVec.ofNat 64 (top - reactorStack rootBytes)) ∧
        (∀ r ∈ target.keptRegs, (final.regs r).isSome) ∧
        final.world = start.world ∧
        final.mem.regions = start.mem.regions ∧
        final.mem.readBytes (top - reactorStack rootBytes) rootBytes =
          List.replicate rootBytes 0 := by
  have stackBytes := reactorFrame_stackBytes rootBytes
  have reserve : reactorStack rootBytes = 16 + roundUp16 rootBytes := rfl
  have roundUp : rootBytes ≤ roundUp16 rootBytes := by simp [roundUp16]; omega
  have rootNat :=
    SelTarget.ofNat_toNat_of_lt (wordBits := 64) (n := top - reactorStack rootBytes) (by omega)
  obtain ⟨zregs, zrun, zval⟩ := zeroRegs_runs zeroedRegs start (by decide)
  have zeroed : ∀ r, r ≠ .sp → zregs r = some 0 := fun r notSp => by
    rw [zval]; simp [mem_zeroedRegs r notSp]
  have zsp : zregs .sp = some (BitVec.ofNat 64 top) := by
    rw [zval]; simpa [show Reg.sp ∉ zeroedRegs by decide] using sp
  obtain
    ⟨entered, enterRun, enterSp, enterFp, enterRegs, -, -, enterRegions, -, enterWorld,
      enterExit⟩ :=
    enter_runs (reactorFrame rootBytes) { start with regs := zregs } top 0 rfl
      (by simpa [SelTarget.retBytes] using zsp) (zeroed .x30 (by decide)) (by omega) (by omega)
      aligned (by rw [stackBytes]; exact SelTarget.writable_sub stack (by omega) (by omega))
      (fun _ => rfl)
      (fun (r : Reg) member => by
        have notSp : r ≠ .sp :=
          (by decide : ∀ r ∈ (Reg.x29 :: target.kit.conv.calleeSaved), r ≠ .sp) r member
        show (zregs r).isSome = true; rw [zeroed r notSp]; rfl)
      (fun _ h => absurd h (by simp [reactorFrame]))
  rw [enter_reactorFrame, stackBytes] at enterRun
  replace enterSp : entered.regs .sp = some (BitVec.ofNat 64 (top - reactorStack rootBytes)) := by
    rw [← stackBytes]; exact enterSp
  have spIn :
    ∀ state : MachState,
      state.regs .sp = some (BitVec.ofNat 64 (top - reactorStack rootBytes)) →
        target.SpIn (top - reactorStack rootBytes) top state := fun _ held =>
    ⟨_, held, by rw [rootNat]; omega, by rw [rootNat]; omega⟩
  obtain ⟨storedState, zeroRun, storedRegs, storedRegions, storedBytes, storedWorld, storedExit⟩ :=
    zeroRoot_runs (top - reactorStack rootBytes) rootBytes entered enterSp
      ((enterRegs .x0 (by decide) (by decide) (by decide)).trans (zeroed .x0 (by decide)))
      (by omega)
      (writable_of_regions enterRegions stack (by omega) (by simp only [reserve, roundUp16]; omega))
  have storedSp : storedState.regs .sp = some (BitVec.ofNat 64 (top - reactorStack rootBytes)) :=
    zeroRun.sp.trans enterSp
  let final : MachState := storedState.setReg .x0 (BitVec.ofNat 64 (top - reactorStack rootBytes))
  refine ⟨final, ?_, storedExit.trans enterExit, by simp [final, MachState.setReg, storedSp],
    by simp [final, MachState.setReg], fun (r : Reg) member => ?_, storedWorld.trans enterWorld,
    storedRegions.trans enterRegions, ?_⟩
  · rw [show
        prologue rootBytes =
          zeroedRegs.map (fun r => .movz r 0 0) ++
            ((pushRecord ++ moveSp true (roundUp16 rootBytes)) ++
              (zeroRoot rootBytes ++ [.addImm .x0 .sp 0]))
        from by simp [prologue]]
    exact
      (zrun.runsIn ⟨_, sp, by rw [SelTarget.ofNat_toNat_of_lt (wordBits := 64) (by omega)]; omega,
          by rw [SelTarget.ofNat_toNat_of_lt (wordBits := 64) (by omega)]; omega⟩).append
        (enterRun.append ((zeroRun.runsIn (spIn _ enterSp)).append
          (.cons _ _ _ _ _ (spIn _ storedSp) rfl (by simp [execBasic, final, storedSp]; rfl)
            (.nil _ (spIn _ (by simp [final, MachState.setReg, storedSp]))))))
  · by_cases isX0 : r = .x0
    · simp [final, MachState.setReg, isX0]
    · obtain ⟨notX16, notX17⟩ :=
        (by decide : ∀ r ∈ (Reg.x29 :: target.kit.conv.calleeSaved), r ≠ .x16 ∧ r ≠ .x17) r member
      simp only [final, MachState.setReg, isX0, ↓reduceIte]
      show (storedState.regs r).isSome = true
      rw [storedRegs r notX16 notX17]
      rcases List.mem_cons.mp member with rfl | member
      · exact enterFp
      · obtain ⟨notSp, notFp, notScratch⟩ :=
          (by decide :
              ∀ r ∈ target.kit.conv.calleeSaved, r ≠ .sp ∧ r ≠ .x29 ∧ r ∉ target.kit.conv.scratch)
            r member
        show (entered.regs r).isSome = true
        rw [show entered.regs r = zregs r from enterRegs r notSp notFp notScratch, zeroed r notSp]; rfl
  · refine readBytes_zero_of fun a lo hi => ?_
    rw [show final.mem.bytes a = storedState.mem.bytes a from rfl, storedBytes]
    have hmem : top - reactorStack rootBytes ≤ a ∧ a < top - reactorStack rootBytes + rootBytes :=
      ⟨lo, hi⟩
    simp [hmem]

private theorem prologue_runs {env : MachEnv} {placement : Placement} {asm : AsmOut} {stub : ReactorStub}
    {top stackLow : Nat} {start : MachState}
    (placed : target.Placed env placement (reactorInstrs stub) asm start.mem)
    (pc : start.pc = SelTarget.codeAddr placement asm 0) (running : start.exitStatus = none)
    (sp : start.regs .sp = some (BitVec.ofNat 64 top)) (aligned : top % 16 = 0)
    (below : top < 2 ^ 63) (frame : stackLow + reactorStack stub.rootBytes ≤ top)
    (stack : start.mem.writable stackLow (top - stackLow) = true) :
    ∃ (steps : Nat) (final : MachState),
      steps ≤ (prologue stub.rootBytes).length ∧
        target.stepN env steps start = some final ∧
        final.pc = SelTarget.codeAddr placement asm (prologue stub.rootBytes).length ∧
        final.exitStatus = none ∧
        final.regs .sp = some (BitVec.ofNat 64 (top - reactorStack stub.rootBytes)) ∧
        final.regs .x0 = some (BitVec.ofNat 64 (top - reactorStack stub.rootBytes)) ∧
        (∀ r ∈ target.keptRegs, (final.regs r).isSome) ∧
        final.world = start.world ∧
        final.mem.regions = start.mem.regions ∧
        final.mem.readBytes (top - reactorStack stub.rootBytes) stub.rootBytes =
          List.replicate stub.rootBytes 0 ∧
        target.SpWithin env start steps (top - reactorStack stub.rootBytes) top := by
  obtain ⟨final, whole, hexit, hsp, hx0, hkept, hworld, hreg, hbytes⟩ :=
    prologue_runsIn sp aligned below frame stack
  obtain ⟨steps, fewer, ran, within⟩ :=
    SelTarget.RunsIn.machine_le laws oneStep whole
      (fun i h => by
        rw [reactorInstrs_eq, Nat.zero_add, List.getElem?_append_left h, List.getElem?_eq_getElem h])
      placed running
  rw [show target.withPc start (SelTarget.codeAddr placement asm 0) = start from by rw [← pc]]
    at ran within
  simp only [Nat.zero_add] at ran
  exact ⟨steps, _, fewer, ran, rfl, hexit.trans running, hsp, hx0, hkept, hworld, hreg, hbytes, within⟩

/-- No instruction of the prologue is a label. -/
private theorem prologue_noLabel (rootBytes l : Nat) : Instr.label l ∉ prologue rootBytes := by
  have moveSp : Instr.label l ∉ moveSp true (roundUp16 rootBytes) := by
    rw [(moveSp_eq true _).1]; simp
  simp only [prologue, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false]
  simp [pushRecord, moveSp, zeroRoot, zeroChunk, stepBase]

/-- The loop's label is the first label of the reactor, after the prologue and the call of
`init`. -/
public theorem labelIndex_loop (stub : ReactorStub) :
    target.labelIndex (reactorInstrs stub) 0 = some ((prologue stub.rootBytes).length + 1) := by
  unfold SelTarget.labelIndex
  rw [List.findIdx?_eq_some_iff_getElem]
  have instrs := reactorInstrs_eq stub
  have length : (prologue stub.rootBytes).length + 1 < (reactorInstrs stub).length := by
    rw [instrs]; simp
  refine ⟨length, by simp [instrs], fun j lt => ?_⟩
  by_cases inside : j < (prologue stub.rootBytes).length
  · simp only [instrs, List.getElem_append_left inside]
    cases member : (prologue stub.rootBytes)[j] <;>
      first
      | exact Bool.false_ne_true
      | (exfalso; exact prologue_noLabel stub.rootBytes _ (member ▸ List.getElem_mem _))
  · obtain rfl : j = (prologue stub.rootBytes).length := by omega
    simp only [instrs, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
    exact Bool.false_ne_true

end Millipede.A64

namespace Millipede.Link

open A64
open Millipede.Backend

namespace ReactorCode

variable {run : HeadlineRun}

/-- The reactor's code is placed in a memory that holds the program's code. -/
public theorem placed (code : ReactorCode A64.link run) {mem : Memory}
    (codeIn : target.CodeIn (run.env A64.link) mem code.placement.code) :
    target.Placed (run.env A64.link) code.placement (reactorInstrs run.stub) code.asm mem :=
  ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, codeIn⟩

/-- The callee's stack pointer at its entry is the root's address, since a call takes no stack for
its return address. -/
private theorem _root_.Millipede.Link.HeadlineRun.entrySp_eq (run : HeadlineRun) :
    run.entrySp A64.link = BitVec.ofNat 64 (run.rootAddr A64.link) := by simp [HeadlineRun.entrySp]

/-- **The reactor's call enters its callee.** From a state in the reactor's frame, with `x0` at the
root, at a `bl` of the callee's symbol, one step reaches the callee's entry under AAPCS64, with
the root's address as the one argument and the instruction after the call as the return address.
The step keeps the events and every byte. -/
private theorem call_entered (code : ReactorCode A64.link run)
    (loads : Loader.StackPlaced 0 run.config run.loaded) {callee : Callee}
    (reaches : code.CallReaches callee) {state : MachState} {i : Nat}
    (running : state.exitStatus = none)
    (sp : state.regs .sp = some (BitVec.ofNat 64 (run.rootAddr A64.link)))
    (kept : ∀ r ∈ target.keptRegs, (state.regs r).isSome)
    (x0 : state.regs .x0 = some (BitVec.ofNat 64 (run.rootAddr A64.link)))
    (stack : state.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true)
    (codeIn : target.CodeIn (run.env A64.link) state.mem code.placement.code)
    (at_ : (reactorInstrs run.stub)[i]? = some (.bl callee.sym))
    (pc : state.pc = SelTarget.codeAddr code.placement code.asm i) :
    ∃ entry,
      A64.step (run.env A64.link) state = some entry ∧
        code.Entered callee (SelTarget.codeAddr code.placement code.asm (i + 1)) entry ∧
        entry.world = state.world ∧
        (∀ a, entry.mem.bytes a = state.mem.bytes a) ∧ entry.exitStatus = none := by
  obtain ⟨topAligned, sized, ⟨low, below⟩, -, -⟩ := loads
  have fits := reaches.fits; have above := reaches.above
  have reserve : run.rootAddr A64.link = run.config.stackTop - (16 + roundUp16 run.rootBytes) := rfl
  have rootNat : (BitVec.ofNat 64 (run.rootAddr A64.link)).toNat = run.rootAddr A64.link :=
    SelTarget.ofNat_toNat_of_lt (by omega)
  have aligned : run.rootAddr A64.link % 16 = 0 := by
    rw [reserve]; simp only [roundUp16]; omega
  obtain ⟨entry, stepped, entryPc, entrySp, retAt, kept', mem, regions, -, world, exit⟩ :=
    A64.call_step (run.env A64.link) code.placement _ code.asm state i callee.sym callee.addr _
      (code.placed codeIn) at_ pc running reaches.placed reaches.noC sp
      (by
        rw [rootNat]; exact aligned)
      (by simp) (by simp [Memory.writable]) (fun _ => rfl)
  have entryNat : (run.entrySp A64.link).toNat = run.rootAddr A64.link := by
    rw [HeadlineRun.entrySp_eq, rootNat]
  have stackEntry := writable_of_regions regions stack (Nat.le_refl _) (Nat.le_refl _)
  have retZero : link.retBytes = 0 := rfl
  refine
    ⟨entry, stepped,
      ⟨⟨entryPc, exit,
          (by
            rw [HeadlineRun.entrySp_eq]; simpa using entrySp),
          (by
            simp only [Nat.add_zero]; rw [entryNat]; exact aligned),
          retAt,
          ⟨(fun j hj hj' => by
              obtain rfl : j = 0 := by
                simp at hj'; omega
              exact (kept' false .x0 (.inl (by decide))).trans x0),
            (fun j hj _ =>
              absurd hj
                (by
                  have : (link.kit.conv.argRegs false).length = 8 := rfl
                  have : [BitVec.ofNat link.wordBits (run.rootAddr A64.link)].length = 1 := rfl;
                  omega))⟩,
          (fun r member => by
            rw [show link.regs entry r = state.regs r from kept' false r (.inr member)];
            exact kept r member),
          ⟨(by
              rw [entryNat]; simp only [HeadlineRun.stackLow] at *; omega),
            (by
              rw [entryNat, retZero]; simp only [HeadlineRun.stackLow] at *
              exact SelTarget.writable_sub stackEntry (by omega) (by omega))⟩,
          (by
            rw [entryNat, retZero]; omega)⟩,
        fun _ => rfl, stackEntry, SelTarget.CodeIn.of_kept codeIn (laws.step_kept _ _ _ stepped)⟩,
      world, fun a => mem a (by simp [inRange]), exit⟩

end ReactorCode

end Millipede.Link

namespace Millipede.A64

open Millipede.Link
open Millipede.Backend

/-- The address of the reactor's loop, the label after the call of `init`. -/
public def loopAddr {run : HeadlineRun} (code : ReactorCode link run) : BitVec 64 :=
  SelTarget.codeAddr code.placement code.asm ((prologue run.rootBytes).length + 1)

/-- The address `step` returns to, the jump back to the loop. -/
public def stepRet {run : HeadlineRun} (code : ReactorCode link run) : BitVec 64 :=
  SelTarget.codeAddr code.placement code.asm ((prologue run.rootBytes).length + 4)

/-- **The reactor's prologue and call of `init` are run.** -/
public theorem initEnters {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) (reaches : code.CallReaches code.init) :
    InitEnters code (loopAddr code) := by
  have loads := load_stack (L := link) assumptions.loads
  obtain ⟨topAligned, _, ⟨low, below⟩, pointer, writable⟩ :=
    load_stack (L := link) assumptions.loads
  change run.config.stackTop ≤ 2 ^ 47 at below
  have fits : reactorStack run.rootBytes + code.init.need ≤ run.config.stackSize :=
    code.initCode.fits
  have stubSteps : (link.stubSteps run.rootBytes).1 = (prologue run.rootBytes).length + 1 := by
    simp [reactorSteps, prologue, pushRecord, zeroRoot_length, zeroedRegs]; omega
  have stack :
    (startState run.loaded).mem.writable run.stackLow (run.config.stackTop - run.stackLow) =
      true := by
    show
      run.loaded.memory.writable (run.config.stackTop - run.config.stackSize)
          (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) =
        true
    rwa [show
        run.config.stackTop - (run.config.stackTop - run.config.stackSize) = run.config.stackSize by
        omega]
  obtain
    ⟨steps, started, fewer, ran, pcM, exitM, spM, x0M, keptM, worldM, regionsM, rootM, within⟩ :=
    prologue_runs (env := run.env link) (placement := code.placement) (asm := code.asm) (stub :=
      run.stub) (top := run.config.stackTop) (stackLow := run.stackLow) (start :=
      startState run.loaded) (code.placed code.codeIn) code.start.symm rfl
      (by simp [startState, pointer]) topAligned (by omega)
      (by
        simp only [HeadlineRun.stackLow]; omega)
      stack
  have spM' : started.regs .sp = some (BitVec.ofNat 64 (run.rootAddr link)) := spM
  obtain ⟨entry, stepped, entered, worldE, bytesE, _⟩ :=
    code.call_entered loads reaches exitM spM' keptM x0M
      (writable_of_regions regionsM stack (Nat.le_refl _) (Nat.le_refl _))
      (SelTarget.CodeIn.of_kept code.codeIn (SelTarget.MemKept.of_stepN laws steps ran))
      (by
        rw [reactorInstrs_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          code.initSym];
        rfl)
      pcM
  have rootLe : run.rootAddr link ≤ run.config.stackTop := by
    simp only [HeadlineRun.rootAddr]; omega
  have rootNat : (BitVec.ofNat 64 (run.rootAddr link)).toNat = run.rootAddr link :=
    SelTarget.ofNat_toNat_of_lt (by omega)
  have fewer' : steps ≤ (prologue run.rootBytes).length := fewer
  have stubStepsEq :
    (link.stubSteps (run.rootBytes link.width)).1 = (prologue run.rootBytes).length + 1 := by
    have : link.width = .w64 := by simp [LinkTarget.width]
    rw [this]; exact stubSteps
  refine
    ⟨steps + 1, entry, by omega, by omega, ?_, entered, worldE.trans worldM,
      (Memory.readBytes_congr (mem := started.mem) fun i _ => bytesE _).trans rootM,
      SelTarget.SpWithin.append
        (within.widen (Nat.le_of_eq (by simp [HeadlineRun.rootAddr])) (Nat.le_refl _)) ran
        (SelTarget.SpWithin.one
          ⟨_, spM', by
            rw [rootNat]; omega, by
            rw [rootNat]; omega⟩
          stepped
          ⟨_, by rw [entered.entryOk.spAt, HeadlineRun.entrySp_eq], by
            rw [rootNat]; omega, by
            rw [rootNat]; omega⟩)⟩
  rw [SelTarget.stepN_add, ran, Option.bind_some]; simp [SelTarget.stepN, stepped]

/-- The reactor's instructions, with the size of the root as the run has it. -/
private theorem instrs_eq (run : HeadlineRun) :
    reactorInstrs run.stub =
      prologue run.rootBytes ++
        [.bl run.stub.init, .label 0, .addImm .x0 .sp 0, .bl run.stub.step, .b 0] :=
  reactorInstrs_eq _

/-- The reactor's loop starts with a label, which takes no bytes, so the instruction after it is
where the label is. -/
private theorem addr_label {run : HeadlineRun} (code : ReactorCode link run) :
    SelTarget.codeAddr code.placement code.asm ((prologue run.rootBytes).length + 2) =
      loopAddr code := by
  have labelAt :
    (reactorInstrs run.stub)[(prologue run.rootBytes).length + 1]? = some (.label 0) := by
    rw [instrs_eq run, List.getElem?_append_right (by omega)]; simp
  rw [loopAddr, FixedAsm.codeAddr_succ (placedFixed (code.placed code.codeIn)).assembled labelAt]
  simp [fixedAsm]

/-- **The reactor's call of `step` is run.** -/
public theorem stepEnters {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) (reaches : code.CallReaches code.step) :
    StepEnters code (loopAddr code) (stepRet code) 1 := by
  intro state frame atLoop
  have loads := load_stack (L := link) assumptions.loads
  obtain ⟨_, _, ⟨_, below⟩, _, _⟩ := load_stack (L := link) assumptions.loads
  change run.config.stackTop ≤ 2 ^ 47 at below
  have sp : state.regs .sp = some (BitVec.ofNat 64 (run.rootAddr link)) := frame.sp
  have rootLe : run.rootAddr link ≤ run.config.stackTop := by
    simp only [HeadlineRun.rootAddr]; omega
  have rootNat : (BitVec.ofNat 64 (run.rootAddr link)).toNat = run.rootAddr link :=
    SelTarget.ofNat_toNat_of_lt (by omega)
  have spIn (s : MachState) (held : s.regs .sp = some (BitVec.ofNat 64 (run.rootAddr link))) :
    target.SpIn (run.rootAddr link - link.retBytes) (run.rootAddr link) s :=
    ⟨_, held, by
      rw [rootNat, show link.retBytes = 0 from rfl]; omega, by
      rw [rootNat]; omega⟩
  let moved : MachState := state.setReg .x0 (BitVec.ofNat 64 (run.rootAddr link))
  have moveRun :
    target.RunsIn (run.rootAddr link - link.retBytes) (run.rootAddr link) [Instr.addImm .x0 .sp 0]
      state { moved with pc := state.pc } :=
    .cons _ _ _ _ _ (spIn _ sp) rfl (by simp [execBasic, moved, sp])
      (.nil _ (spIn _ (by simp [moved, MachState.setReg, sp])))
  obtain ⟨steps, fewer, ran, within⟩ :=
    SelTarget.RunsIn.machine_le laws oneStep moveRun (start := (prologue run.rootBytes).length + 2)
      (fun i h => by
        simp only [List.length_singleton, Nat.lt_one_iff] at h; subst h
        rw [instrs_eq run, List.getElem?_append_right (by omega)]; simp)
      (code.placed frame.code) frame.running
  rw [show
      target.withPc state
          (SelTarget.codeAddr code.placement code.asm ((prologue run.rootBytes).length + 2)) =
        state
      from by rw [← atLoop.trans (addr_label code).symm]] at ran within
  obtain ⟨entry, stepped, entered, worldE, bytesE, _⟩ :=
    code.call_entered loads reaches (state :=
      target.withPc { moved with pc := state.pc }
        (SelTarget.codeAddr code.placement code.asm ((prologue run.rootBytes).length + 2 + 1)))
      (i := (prologue run.rootBytes).length + 3) frame.running
      (by simp [moved, MachState.setReg, sp])
      (fun r member => by
        have hne := (by decide : ∀ r ∈ target.keptRegs, r ≠ .x0) r member
        simp only [moved, MachState.setReg, hne, ↓reduceIte]; exact frame.kept r member)
      (by simp [moved, MachState.setReg]) frame.stack frame.code
      (by
        rw [instrs_eq run, List.getElem?_append_right (by omega), code.stepSym]; simp)
      rfl
  refine
    ⟨steps + 1, entry, by omega, by
      show steps + 1 + 1 ≤ 3; simp at fewer; omega, ?_, entered, worldE, fun a _ => bytesE a,
      SelTarget.SpWithin.append within ran
        (SelTarget.SpWithin.one (spIn _ (by simp [moved, MachState.setReg, sp])) stepped
          (spIn _
            (by
              have := entered.entryOk.spAt; rwa [HeadlineRun.entrySp_eq] at this)))⟩
  rw [SelTarget.stepN_add, ran, Option.bind_some]; simp [SelTarget.stepN, stepped]

/-- **The reactor's return to its loop is run**: `step` returns to the jump back to the loop's
label, which one step takes. -/
public theorem stepReturns {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) : StepReturns code (stepRet code) (loopAddr code) 1 := by
  intro state frame atRet
  obtain ⟨-, -, ⟨_, below⟩, -, -⟩ := load_stack (L := link) assumptions.loads
  change run.config.stackTop ≤ 2 ^ 47 at below
  have stepped :
    target.stepCode (reactorInstrs run.stub) ((prologue run.rootBytes).length + 4) state =
      some { pc := (prologue run.rootBytes).length + 1, state := state } := by
    have jumpAt : (reactorInstrs run.stub)[(prologue run.rootBytes).length + 4]? = some (.b 0) := by
      rw [instrs_eq run, List.getElem?_append_right (by omega)]; simp
    simp [SelTarget.stepCode, jumpAt, target, labelIndex_loop]
  have rootNat :=
    SelTarget.ofNat_toNat_of_lt (wordBits := 64) (n := run.rootAddr link)
      (by
        simp only [HeadlineRun.rootAddr]; omega)
  have spIn : target.SpIn (run.rootAddr link) (run.rootAddr link) state :=
    ⟨_, frame.sp, by
      rw [rootNat]; exact Nat.le_refl _, by
      rw [rootNat]; exact Nat.le_refl _⟩
  obtain ⟨steps, fewer, ran, within⟩ :=
    (codeStep (code.placed frame.code) frame.running atRet stepped).within spIn (spIn.of_sp rfl)
  exact
    ⟨steps, _, fewer, ran,
      ⟨frame.running, frame.sp, frame.kept, frame.stack, frame.defined, frame.code⟩, rfl, rfl, rfl,
      within⟩

/-- **The loader starts the machine** with the process running, no event and `sp` at the top of the
stack. -/
public theorem start {run : HeadlineRun} (assumptions : run.Assumptions link.target) :
    StartOk link run := by
  obtain ⟨-, -, -, pointer, -⟩ := load_stack (L := link) assumptions.loads
  exact ⟨rfl, rfl, by simp [startState, pointer]⟩

/-- **AArch64 runs its own reactor.** The prologue is `prologue_runs` and the calls are
`call_entered`, whose steps the instructions of the reactor add up to, and the jump back to the
loop's label is one step of `codeStep`. -/
public def reactorRun : ReactorRun link where
  loopAddr := loopAddr
  stepRet := stepRet
  tailSteps _ := 1
  frameHoldsRoot rootBytes := by
    show rootBytes ≤ 16 + roundUp16 rootBytes; simp only [roundUp16]; omega
  start := start
  initEnters := initEnters
  stepEnters := stepEnters
  stepReturns := stepReturns

end Millipede.A64

namespace Millipede.Link.Compose

/-- **The headline theorem of AArch64 Linux**: it is
`Compose.link_headline` for `A64.link`, whose machine `reactorSim` proves simulates the source
reactor. -/
public theorem a64_headline : Headline.Statement A64.linux :=
  Compose.link_headline A64.link_facts (fun h => reactorSim A64.link_facts A64.reactorRun h)

/-- **The machine's call of C on AArch64 is Core's extern call.** The entry the table marks at an
address for a symbol and signature is `CEntry.ofSig` of them, and the target's call of it means
`cCallMeaning`, so `Pending.CCall.of_table` gives the claim. -/
public theorem a64_ccall : Pending.CCall.Statement A64.link :=
  Pending.CCall.of_table Backend.MachEnv.cEntryAt (fun _ _ _ _ made => made) (fun _ _ => rfl)

end Millipede.Link.Compose
