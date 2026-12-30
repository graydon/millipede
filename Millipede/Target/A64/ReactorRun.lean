module

public import Millipede.Link.Reactor
public import Millipede.Link.Built
public import Millipede.Backend.SelCount
public import Millipede.Target.A64.LinkFacts

/-!
# The AArch64 reactor's run

`A64.reactorRun` proves `ReactorRun A64.link` from runs of the reactor's own instructions on the
AArch64 machine model. `prologue_runsIn` establishes the straight-line prologue run, `initEnters`
runs the prologue and first call into `init`, `stepEnters` enters `step` at the top of the loop,
`stepReturns` branches back to the loop label, `a64_ccall` connects external C entries to
`cCallMeaning`, and `a64_headline` combines `reactorRun` with `Link.headline` to prove the Linux
AArch64 end-to-end theorem.
-/

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.SelTarget (RunsIn PieceAt)

/-! ## Stack placement view -/

/-- Proof-only view of `Loader.StackPlaced` with named fields for the stack's alignment, bounds,
initial stack pointer, and writability. -/
public structure StackInfo (residue : Nat) (config : Loader.LoadConfig) (loaded : Loader.Loaded)
    (maxTop : Nat := 2 ^ 47) : Prop where
  /-- the top of the stack has the expected residue modulo 16 -/
  topAligned : config.stackTop % 16 = residue
  /-- the stack size does not exceed the stack top -/
  sized : config.stackSize ≤ config.stackTop
  /-- the base of the stack lies at or above the first page -/
  low : 4096 ≤ config.stackTop - config.stackSize
  /-- the top of the stack lies at or below `maxTop` -/
  below : config.stackTop ≤ maxTop
  /-- the loaded stack pointer starts at the top of the stack -/
  pointer : loaded.stackPointer = config.stackTop
  /-- the stack region is writable in the loaded memory -/
  writable : loaded.memory.writable (config.stackTop - config.stackSize) config.stackSize = true

/-- Every `Loader.StackPlaced` guarantee provides the named `StackInfo` bundle. -/
public theorem StackInfo.ofPlaced {residue : Nat} {config : Loader.LoadConfig}
    {loaded : Loader.Loaded} {maxTop : Nat}
    (placed : Loader.StackPlaced residue config loaded maxTop) :
    StackInfo residue config loaded maxTop := by
  unfold Loader.StackPlaced at placed
  constructor <;> simp_all

/-! ## Stores of zero -/

/-- Writability transfers across memory states with the same region layout. -/
private theorem writable_of_regions {mem mem' : Memory} (regions : mem'.regions = mem.regions)
    {low size at_ count : Nat} (writable : mem.writable low size = true) (lo : low ≤ at_)
    (hi : at_ + count ≤ low + size) : mem'.writable at_ count = true := by
  rw [(SelTarget.access_of_regions regions _ _).2]
  exact SelTarget.writable_sub writable lo hi

/-- Adjacent constant-value range overrides collapse into a single range override. -/
private theorem ite_split {α : Type} {v : α} {f : Nat → α} {lo mid hi a : Nat} (h : lo ≤ mid)
    (h' : mid ≤ hi) :
    (if mid ≤ a ∧ a < hi then v else if lo ≤ a ∧ a < mid then v else f a) =
      if lo ≤ a ∧ a < hi then v else f a := by
  split <;> (try split) <;> (try split) <;>
    first
    | rfl
    | omega

/-- Reading bytes from a zeroed range yields `List.replicate len 0`. -/
private theorem readBytes_zero_of {mem : Memory} {base len : Nat}
    (h : ∀ a, base ≤ a → a < base + len → mem.bytes a = 0) :
    mem.readBytes base len = List.replicate len 0 := by
  refine List.ext_getElem (by simp [Memory.readBytes]) fun i lt _ => ?_
  simp only [Memory.readBytes, List.getElem_map, List.getElem_range, List.getElem_replicate]
  refine h _ (by omega) ?_
  simp only [Memory.readBytes, List.length_map, List.length_range] at lt
  omega

/-- A single plain instruction that preserves `sp` forms a one-element `Straight` run. -/
private theorem straight_single {instr : Instr} {state next : MachState}
    (plain : target.ctl instr = .plain) (ran : target.exec state instr = some next)
    (spKept : target.regs next target.sp = target.regs state target.sp) :
    target.Straight [instr] state next :=
  SelTarget.Straight.cons (t := target) instr [] state next next plain ran spKept (.nil _)

/-- Preconditions for storing zero from `x0` into `[x16 + offset]`. This is proof-only
evidence. -/
private structure ZeroStoreReady (state : MachState) (base : Nat) (width : Flat.Width)
    (offset : Nat) : Prop where
  /-- `x16` holds `base` -/
  held : state.regs .x16 = some (BitVec.ofNat 64 base)
  /-- `x0` holds zero -/
  zero : state.regs .x0 = some 0
  /-- the stored range fits below `2 ^ 64` -/
  fits : base + offset + width.bytes < 2 ^ 64
  /-- the stored range is writable -/
  writable : state.mem.writable (base + offset) width.bytes = true

/-- One store of `x0`, holding zero, at `[x16 + offset]` writes `width` zero bytes there and
keeps every register, flag, event, exit status, and memory region. -/
private theorem str_x16_zero {state : MachState} {base : Nat} {width : Flat.Width} {offset : Nat}
    (ready : ZeroStoreReady state base width offset) :
    execBasic state state.pc (.str width .x0 .x16 offset) =
      some { state with mem := state.mem.writeNat (base + offset) width.bytes 0 } := by
  have addr : (BitVec.ofNat 64 base + BitVec.ofNat 64 offset).toNat = base + offset := by
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    have hfits := ready.fits
    omega
  have notSp : (decide (Reg.x16 = Reg.sp)) = false := rfl
  simp only [execBasic, MachState.store, MachState.addr, ready.held, ready.zero, notSp, addr,
    storeWord, ready.writable, bind, Option.bind_some, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte, pure]
  rfl

/-- Preconditions for clearing `count` values of width `width` from `base` via `zeroChunk`. This is
proof-only evidence. -/
private structure ZeroChunkReady (width : Flat.Width) (base count : Nat) (state : MachState) :
    Prop where
  /-- `x16` holds `base` -/
  held : state.regs .x16 = some (BitVec.ofNat 64 base)
  /-- `x0` holds zero -/
  zero : state.regs .x0 = some 0
  /-- the cleared range fits below `2 ^ 64` -/
  fits : base + width.bytes * count < 2 ^ 64
  /-- the cleared range is writable -/
  writable : state.mem.writable base (width.bytes * count) = true

/-- Outcome of running `zeroChunk width count` from `state`. This is proof-only evidence. -/
private structure ZeroChunkOut (width : Flat.Width) (base count : Nat) (state : MachState)
    (mem : Memory) : Prop where
  /-- the chunk instructions run straight to `{ state with mem }` -/
  run : target.Straight (zeroChunk width count) state { state with mem }
  /-- memory regions are unchanged -/
  regions : mem.regions = state.mem.regions
  /-- bytes in `[base, base + width.bytes * count)` become zero and all others are unchanged -/
  bytes :
    ∀ a, mem.bytes a = if base ≤ a ∧ a < base + width.bytes * count then 0 else state.mem.bytes a

/-- A chunk of stores of zero through `x16` clears `count` values of `width` bytes from `base`,
keeping every register, region, event, and exit status. -/
private theorem zeroChunk_runs (width : Flat.Width) (base count : Nat) {state : MachState}
    (ready : ZeroChunkReady width base count state) :
    ∃ mem, ZeroChunkOut width base count state mem := by
  induction count generalizing state with
  | zero =>
    refine ⟨state.mem, .nil _, rfl, fun a => ?_⟩
    rw [Nat.mul_zero, Nat.add_zero]
    split <;>
      first
      | omega
      | rfl
  | succ count ih =>
    have hfits := ready.fits
    rw [Nat.mul_succ] at hfits
    have hmul : width.bytes * (count + 1) = width.bytes * count + width.bytes := Nat.mul_succ _ _
    obtain ⟨midMem, mid⟩ :=
      ih {
          held := ready.held
          zero := ready.zero
          fits := by omega
          writable := SelTarget.writable_sub ready.writable (Nat.le_refl _) (by omega) }
    let nextMem := midMem.writeNat (base + width.bytes * count) width.bytes 0
    have exec :=
      str_x16_zero (state := { state with mem := midMem }) (width := width) (offset :=
        width.bytes * count)
        { held := ready.held
          zero := ready.zero
          fits := by omega
          writable := writable_of_regions mid.regions ready.writable (by omega) (by omega) }
    refine ⟨nextMem, ?_, mid.regions, fun a => ?_⟩
    · simpa [zeroChunk, List.range_succ] using
        mid.run.append (straight_single (next := { state with mem := nextMem }) rfl exec rfl)
    · rw [SelTarget.writeNat_bytes, mid.bytes a, Nat.mul_succ, ← Nat.add_assoc base _ width.bytes]
      simp only [Nat.zero_div, show UInt8.ofNat 0 = 0 from rfl]
      exact
        ite_split (lo := base) (mid := base + width.bytes * count) (hi :=
          base + width.bytes * count + width.bytes) (by omega) (by omega)

/-- Outcome of stepping `x16` forward by `bytes` through `x17`. This is proof-only evidence. -/
private structure StepBaseOut (base bytes : Nat) (state next : MachState) : Prop where
  /-- `stepBase bytes` runs straight from `state` to `next` -/
  run : target.Straight (stepBase bytes) state next
  /-- `x16` holds `base + bytes` -/
  x16 : next.regs .x16 = some (BitVec.ofNat 64 (base + bytes))
  /-- every register other than `x16` and `x17` is unchanged -/
  regs : ∀ r, r ≠ .x16 → r ≠ .x17 → next.regs r = state.regs r
  /-- memory is unchanged -/
  mem : next.mem = state.mem
  /-- the event log is unchanged -/
  world : next.world = state.world
  /-- the exit status is unchanged -/
  exitStatus : next.exitStatus = state.exitStatus

/-- Stepping `x16` forward by `bytes` through `x17` adds `bytes` to `x16` and keeps memory,
events, exit status, and every register other than `x16` and `x17`. -/
private theorem stepBase_runs {state : MachState} {base : Nat} (bytes : Nat)
    (held : state.regs .x16 = some (BitVec.ofNat 64 base)) :
    ∃ next, StepBaseOut base bytes state next := by
  have r1 :=
    Runs.setReg (u := ⟨.movz .x17 bytes 0, .x17, BitVec.ofNat 64 bytes⟩) (state := state)
      ⟨rfl, by simp [execBasic, MachState.setReg], show Reg.x17 ≠ .sp by decide⟩
  have r2 :=
    Runs.setReg (u := ⟨.reg .add .x16 .x16 .x17, .x16, BitVec.ofNat 64 (base + bytes)⟩) (state :=
      state.setReg .x17 (BitVec.ofNat 64 bytes))
      ⟨rfl, by
        simp [execBasic, held, RegOp.eval, BitVec.ofNat_add]
        rfl, show Reg.x16 ≠ .sp by decide⟩
  have both :=
    (r1.append r2).mono (regs' := ([Reg.x16, Reg.x17] : List Reg)) (words' := [])
      (show ∀ r ∈ ([Reg.x17, Reg.x16] : List Reg), r ∈ ([Reg.x16, Reg.x17] : List Reg) by decide)
      (by simp)
  exact
    ⟨_, {
        run := both.1
        x16 := by simp [MachState.setReg]
        regs := fun r h16 h17 => both.2.regs r (by simp [h16, h17])
        mem := both.2.mem_eq
        world := both.2.world
        exitStatus := both.2.exitStatus }⟩

/-- Preconditions for clearing `chunks` full 32 KiB chunks starting at `base`. This is proof-only
evidence. -/
private structure ZeroChunksReady (base chunks : Nat) (state : MachState) : Prop where
  /-- `x16` holds `base` -/
  held : state.regs .x16 = some (BitVec.ofNat 64 base)
  /-- `x0` holds zero -/
  zero : state.regs .x0 = some 0
  /-- the cleared range fits below `2 ^ 64` -/
  fits : base + 32768 * chunks < 2 ^ 64
  /-- the cleared range is writable -/
  writable : state.mem.writable base (32768 * chunks) = true

/-- Outcome of clearing `chunks` full 32 KiB chunks starting at `base`. This is proof-only
evidence. -/
private structure ZeroChunksOut (base chunks : Nat) (state next : MachState) : Prop where
  /-- the chunk loop runs straight from `state` to `next` -/
  run :
    target.Straight
      ((List.range chunks).flatMap fun _ =>
        zeroChunk .w8 zeroChunkWords ++ stepBase (8 * zeroChunkWords))
      state next
  /-- `x16` advances to `base + 32768 * chunks` -/
  x16 : next.regs .x16 = some (BitVec.ofNat 64 (base + 32768 * chunks))
  /-- every register other than `x16` and `x17` is unchanged -/
  regs : ∀ r, r ≠ .x16 → r ≠ .x17 → next.regs r = state.regs r
  /-- memory regions are unchanged -/
  regions : next.mem.regions = state.mem.regions
  /-- bytes in `[base, base + 32768 * chunks)` become zero and all others are unchanged -/
  bytes :
    ∀ a, next.mem.bytes a = if base ≤ a ∧ a < base + 32768 * chunks then 0 else state.mem.bytes a
  /-- the event log is unchanged -/
  world : next.world = state.world
  /-- the exit status is unchanged -/
  exitStatus : next.exitStatus = state.exitStatus

/-- Clearing full chunks of 4096 eight-byte words from `x16` clears `32768 * chunks` bytes from
`base` and leaves `x16` at `base + 32768 * chunks`, keeping every register other than `x16` and
`x17`, memory regions, events, and exit status. -/
private theorem zeroChunks_runs (base chunks : Nat) {state : MachState}
    (ready : ZeroChunksReady base chunks state) : ∃ next, ZeroChunksOut base chunks state next := by
  induction chunks generalizing state with
  | zero =>
    refine ⟨state, .nil _, ready.held, fun _ _ _ => rfl, rfl, fun a => ?_, rfl, rfl⟩
    rw [Nat.mul_zero, Nat.add_zero]
    split <;>
      first
      | omega
      | rfl
  | succ chunks ih =>
    have chunk32 : Flat.Width.w8.bytes * zeroChunkWords = 32768 := rfl
    have hmul : 32768 * (chunks + 1) = 32768 * chunks + 32768 := Nat.mul_succ _ _
    have hfits := ready.fits
    obtain ⟨mid, midOut⟩ :=
      ih {
          held := ready.held
          zero := ready.zero
          fits := by omega
          writable := SelTarget.writable_sub ready.writable (Nat.le_refl _) (by omega) }
    have chunkFits : base + 32768 * chunks + Flat.Width.w8.bytes * zeroChunkWords < 2 ^ 64 := by
      rw [chunk32]
      rw [Nat.mul_succ, ← Nat.add_assoc] at hfits
      exact hfits
    have chunkWritable :
      mid.mem.writable (base + 32768 * chunks) (Flat.Width.w8.bytes * zeroChunkWords) = true := by
      rw [chunk32]
      refine writable_of_regions midOut.regions ready.writable (Nat.le_add_right _ _) ?_
      rw [Nat.mul_succ, ← Nat.add_assoc]
      exact Nat.le_refl _
    obtain ⟨memChunk, chunkOut⟩ :=
      zeroChunk_runs .w8 (base + 32768 * chunks) zeroChunkWords (state := mid)
        { held := midOut.x16
          zero := (midOut.regs .x0 (by decide) (by decide)).trans ready.zero
          fits := chunkFits
          writable := chunkWritable }
    obtain ⟨next, stepOut⟩ :=
      stepBase_runs (state := { mid with mem := memChunk }) (8 * zeroChunkWords) midOut.x16
    refine
      ⟨next,
        { run := by
            simpa only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
              List.append_assoc] using midOut.run.append (chunkOut.run.append stepOut.run)
          x16 := by
            simpa [show 8 * zeroChunkWords = 32768 from rfl,
              show base + 32768 * chunks + 32768 = base + 32768 * (chunks + 1) by omega] using
              stepOut.x16
          regs := fun r h16 h17 => (stepOut.regs r h16 h17).trans (midOut.regs r h16 h17)
          regions := by
            rw [stepOut.mem]
            exact chunkOut.regions.trans midOut.regions
          bytes := fun a => by
            rw [stepOut.mem, chunkOut.bytes, midOut.bytes, chunk32, Nat.mul_succ, ← Nat.add_assoc]
            exact
              ite_split (lo := base) (mid := base + 32768 * chunks) (hi :=
                base + 32768 * chunks + 32768) (by omega) (by omega)
          world := stepOut.world.trans midOut.world
          exitStatus := stepOut.exitStatus.trans midOut.exitStatus }⟩

/-! ## The reactor's instructions -/

/-- The instructions before the call of `init`: zero the registers, push the frame record, reserve
and zero the root, and put the root's address in `x0`. -/
@[expose]
public def prologue (rootBytes : Nat) : List Instr :=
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
@[expose]
public def reactorFrame (rootBytes : Nat) : Frame :=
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

/-- Moves of zero into registers other than `sp` run straight and set those registers. -/
public theorem zeroRegs_runs (regs : List Reg) (state : MachState) (notSp : .sp ∉ regs) :
    ∃ regs',
      target.Straight (regs.map fun r => .movz r 0 0) state { state with regs := regs' } ∧
        ∀ r, regs' r = if r ∈ regs then some 0 else state.regs r := by
  induction regs generalizing state with
  | nil => exact ⟨state.regs, .nil _, by simp⟩
  | cons reg regs
    ih =>
    have notHead : reg ≠ .sp := by
      intro h
      subst h
      exact notSp List.mem_cons_self
    obtain ⟨regs', run, value⟩ :=
      ih (state.setReg reg 0) (fun h => notSp (List.mem_cons_of_mem _ h))
    refine
      ⟨regs',
        SelTarget.Straight.cons (t := target) (.movz reg 0 0) (regs.map fun r => .movz r 0 0) state
          (state.setReg reg 0) { state with regs := regs' } rfl ?_ ?_ run,
        fun r => ?_⟩
    · simp [execBasic, MachState.setReg]
    · simp [MachState.setReg, Ne.symm notHead]
    · rw [value]
      by_cases head : r = reg <;> by_cases member : r ∈ regs <;>
        simp [head, member, MachState.setReg]

/-- Every register other than `sp` is zeroed by the reactor. -/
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
      ((List.range n).flatMap fun _ => body).length = n * body.length := by
    intro n body
    induction n with
    | zero => simp
    | succ n ih => simp [List.range_succ, ih, Nat.succ_mul]
  simp only [zeroRoot, flatLen, List.length_append, List.length_cons, List.length_nil]
  split <;> simp [zeroChunk, stepBase] <;> omega

/-- Preconditions for zeroing `rootBytes` at `rootAddr` using `zeroRoot`. This is proof-only
evidence. -/
private structure ZeroRootReady (rootAddr rootBytes : Nat) (state : MachState) : Prop where
  /-- `sp` holds `rootAddr` -/
  sp : state.regs .sp = some (BitVec.ofNat 64 rootAddr)
  /-- `x0` holds zero -/
  zero : state.regs .x0 = some 0
  /-- the root region fits below `2 ^ 64` -/
  fits : rootAddr + rootBytes < 2 ^ 64
  /-- the root region is writable -/
  writable : state.mem.writable rootAddr rootBytes = true

/-- Outcome of running `zeroRoot rootBytes` from `state`. This is proof-only evidence. -/
private structure ZeroRootOut (rootAddr rootBytes : Nat) (state next : MachState) : Prop where
  /-- `zeroRoot rootBytes` runs straight from `state` to `next` -/
  run : target.Straight (zeroRoot rootBytes) state next
  /-- every register other than `x16` and `x17` is unchanged -/
  regs : ∀ r, r ≠ .x16 → r ≠ .x17 → next.regs r = state.regs r
  /-- memory regions are unchanged -/
  regions : next.mem.regions = state.mem.regions
  /-- bytes in `[rootAddr, rootAddr + rootBytes)` become zero and all others are unchanged -/
  bytes :
    ∀ a, next.mem.bytes a = if rootAddr ≤ a ∧ a < rootAddr + rootBytes then 0 else state.mem.bytes a
  /-- the event log is unchanged -/
  world : next.world = state.world
  /-- the exit status is unchanged -/
  exitStatus : next.exitStatus = state.exitStatus

/-- Intermediate state after `zeroRoot` clears all full eight-byte words. This is proof-only
evidence. -/
private structure ZeroWordsOut (rootAddr rootBytes : Nat) (state s3 : MachState) : Prop where
  /-- the word-clearing prefix runs straight from `state` to `s3` -/
  run :
    target.Straight
      ([.addImm .x16 .sp 0] ++
        ((List.range (rootBytes / 8 / zeroChunkWords)).flatMap fun _ =>
          zeroChunk .w8 zeroChunkWords ++ stepBase (8 * zeroChunkWords)) ++
        zeroChunk .w8 (rootBytes / 8 % zeroChunkWords))
      state s3
  /-- `x16` holds the base of the final partial chunk -/
  x16 : s3.regs .x16 = some (BitVec.ofNat 64 (rootAddr + 32768 * (rootBytes / 8 / zeroChunkWords)))
  /-- every register other than `x16` and `x17` is unchanged -/
  regs : ∀ r, r ≠ .x16 → r ≠ .x17 → s3.regs r = state.regs r
  /-- memory regions are unchanged -/
  regions : s3.mem.regions = state.mem.regions
  /-- all full eight-byte words are zeroed and all other bytes are unchanged -/
  bytes :
    ∀ a,
      s3.mem.bytes a =
        if rootAddr ≤ a ∧ a < rootAddr + 8 * (rootBytes / 8) then 0 else state.mem.bytes a
  /-- the event log is unchanged -/
  world : s3.world = state.world
  /-- the exit status is unchanged -/
  exitStatus : s3.exitStatus = state.exitStatus

/-- The word-clearing prefix of `zeroRoot` clears `8 * (rootBytes / 8)` bytes starting at
`rootAddr`. -/
private theorem zeroRoot_words_runs {rootAddr rootBytes : Nat} {state : MachState}
    (ready : ZeroRootReady rootAddr rootBytes state) :
    ∃ s3, ZeroWordsOut rootAddr rootBytes state s3 := by
  let words := rootBytes / 8
  let chunks := words / zeroChunkWords
  let remWords := words % zeroChunkWords
  have splitWords : 32768 * chunks + 8 * remWords = 8 * words := by
    simp only [chunks, remWords, zeroChunkWords]
    omega
  have w8 : Flat.Width.w8.bytes = 8 := rfl
  let s1 : MachState := state.setReg .x16 (BitVec.ofNat 64 rootAddr)
  have r1 : target.Straight [.addImm .x16 .sp 0] state s1 :=
    straight_single rfl
      (by
        simp [execBasic, ready.sp, s1]
        rfl)
      (by simp [s1, MachState.setReg])
  have hfits := ready.fits
  obtain ⟨s2, s2Out⟩ :=
    zeroChunks_runs rootAddr chunks (state := s1)
      { held := by simp [s1]
        zero := by simpa [s1, MachState.setReg] using ready.zero
        fits := by omega
        writable := SelTarget.writable_sub ready.writable (Nat.le_refl _) (by omega) }
  have remFits : rootAddr + 32768 * chunks + Flat.Width.w8.bytes * remWords < 2 ^ 64 := by
    rw [w8]
    omega
  have remWritable :
    s2.mem.writable (rootAddr + 32768 * chunks) (Flat.Width.w8.bytes * remWords) = true := by
    rw [w8]
    exact writable_of_regions s2Out.regions ready.writable (by omega) (by omega)
  obtain ⟨mem3, s3Out⟩ :=
    zeroChunk_runs .w8 (rootAddr + 32768 * chunks) remWords (state := s2)
      { held := s2Out.x16
        zero :=
          (s2Out.regs .x0 (by decide) (by decide)).trans
            (by simpa [s1, MachState.setReg] using ready.zero)
        fits := remFits
        writable := remWritable }
  refine
    ⟨{ s2 with mem := mem3 },
      { run := by simpa only [List.append_assoc] using r1.append (s2Out.run.append s3Out.run)
        x16 := s2Out.x16
        regs := fun r h16 h17 => by
          show s2.regs r = state.regs r
          rw [s2Out.regs r h16 h17]
          simp [s1, MachState.setReg, h16]
        regions := s3Out.regions.trans s2Out.regions
        bytes := fun a => by
          change mem3.bytes a = _
          rw [s3Out.bytes, s2Out.bytes, w8,
            show rootAddr + 32768 * chunks + 8 * remWords = rootAddr + 8 * words by omega]
          exact
            ite_split (lo := rootAddr) (mid := rootAddr + 32768 * chunks) (hi :=
              rootAddr + 8 * words) (Nat.le_add_right _ _) (by omega)
        world := s2Out.world
        exitStatus := s2Out.exitStatus }⟩

/-- The trailing-byte suffix of `zeroRoot` clears the final `rootBytes % 8` bytes when `rootBytes`
is not a multiple of 8. -/
private theorem zeroRoot_tail_runs {rootAddr rootBytes : Nat} {state s3 : MachState}
    (ready : ZeroRootReady rootAddr rootBytes state)
    (wordsOut : ZeroWordsOut rootAddr rootBytes state s3) (tail : rootBytes % 8 ≠ 0) :
    ∃ next, ZeroRootOut rootAddr rootBytes state next := by
  let words := rootBytes / 8
  let chunks := words / zeroChunkWords
  let remWords := words % zeroChunkWords
  have splitWords : 32768 * chunks + 8 * remWords = 8 * words := by
    simp only [chunks, remWords, zeroChunkWords]
    omega
  have w1 : Flat.Width.w1.bytes = 1 := rfl
  have hfits := ready.fits
  obtain ⟨s4, s4Out⟩ := stepBase_runs (state := s3) (8 * remWords) wordsOut.x16
  have regS4 : s4.mem.regions = state.mem.regions := by
    rw [s4Out.mem]
    exact wordsOut.regions
  have tailFits : rootAddr + 8 * words + Flat.Width.w1.bytes * (rootBytes % 8) < 2 ^ 64 := by
    rw [w1]
    omega
  have tailWritable :
    s4.mem.writable (rootAddr + 8 * words) (Flat.Width.w1.bytes * (rootBytes % 8)) = true := by
    rw [w1]
    exact writable_of_regions regS4 ready.writable (by omega) (by omega)
  have tailHeld : s4.regs .x16 = some (BitVec.ofNat 64 (rootAddr + 8 * words)) := by
    have hx16 := s4Out.x16
    have heq :
      rootAddr + 32768 * (rootBytes / 8 / zeroChunkWords) + 8 * remWords =
        rootAddr + 8 * words := by
      dsimp only [words, chunks, remWords] at splitWords ⊢
      omega
    rw [heq] at hx16
    exact hx16
  obtain ⟨mem5, s5Out⟩ :=
    zeroChunk_runs .w1 (rootAddr + 8 * words) (rootBytes % 8) (state := s4)
      { held := tailHeld
        zero :=
          (s4Out.regs .x0 (by decide) (by decide)).trans
            ((wordsOut.regs .x0 (by decide) (by decide)).trans ready.zero)
        fits := tailFits
        writable := tailWritable }
  refine
    ⟨{ s4 with mem := mem5 },
      { run := by
          simpa only [zeroRoot, words, chunks, remWords, tail, Bool.false_eq_true, ↓reduceIte,
            List.append_assoc] using wordsOut.run.append (s4Out.run.append s5Out.run)
        regs := fun r h16 h17 => (s4Out.regs r h16 h17).trans (wordsOut.regs r h16 h17)
        regions := s5Out.regions.trans regS4
        bytes := fun a => by
          change mem5.bytes a = _
          rw [s5Out.bytes, s4Out.mem, wordsOut.bytes, w1,
            show rootAddr + 8 * words + 1 * (rootBytes % 8) = rootAddr + rootBytes by omega]
          exact
            ite_split (lo := rootAddr) (mid := rootAddr + 8 * words) (hi := rootAddr + rootBytes)
              (Nat.le_add_right _ _) (by omega)
        world := s4Out.world.trans wordsOut.world
        exitStatus := s4Out.exitStatus.trans wordsOut.exitStatus }⟩

/-- Clearing the root with `zeroRoot` writes zero to `[rootAddr, rootAddr + rootBytes)` and keeps
`sp`, memory regions, events, exit status, and every register other than `x16` and `x17`. -/
private theorem zeroRoot_runs {rootAddr rootBytes : Nat} {state : MachState}
    (ready : ZeroRootReady rootAddr rootBytes state) :
    ∃ next, ZeroRootOut rootAddr rootBytes state next := by
  obtain ⟨s3, wordsOut⟩ := zeroRoot_words_runs ready
  by_cases tail : rootBytes % 8 = 0
  · refine
      ⟨s3,
        { run := by simpa only [zeroRoot, tail, ↓reduceIte, List.append_nil] using wordsOut.run
          regs := wordsOut.regs
          regions := wordsOut.regions
          bytes := fun a => by rw [wordsOut.bytes, show 8 * (rootBytes / 8) = rootBytes by omega]
          world := wordsOut.world
          exitStatus := wordsOut.exitStatus }⟩
  · exact zeroRoot_tail_runs ready wordsOut tail

/-- Outcome of running the frame entry sequence on the reactor's frame. This is proof-only
evidence. -/
private structure EnterReactorOut (rootBytes top : Nat) (state entered : MachState) : Prop where
  /-- the frame entry instructions run within `[top - reactorStack rootBytes, top]` -/
  run :
    target.RunsIn (top - reactorStack rootBytes) top
      (pushRecord ++ moveSp true (roundUp16 rootBytes)) state entered
  /-- `sp` moves to `top - reactorStack rootBytes` -/
  sp : entered.regs .sp = some (BitVec.ofNat 64 (top - reactorStack rootBytes))
  /-- the frame pointer `x29` is defined -/
  fp : (entered.regs .x29).isSome
  /-- registers outside `sp`, `x29`, and scratch are unchanged -/
  regs : ∀ r, r ≠ .sp → r ≠ .x29 → r ∉ target.kit.conv.scratch → entered.regs r = state.regs r
  /-- memory regions are unchanged -/
  regions : entered.mem.regions = state.mem.regions
  /-- the event log is unchanged -/
  world : entered.world = state.world
  /-- the exit status is unchanged -/
  exitStatus : entered.exitStatus = state.exitStatus

/-- Preconditions for running the reactor's prologue from `start`. This is proof-only
evidence. -/
public structure PrologueReady (rootBytes top stackLow : Nat) (start : MachState) : Prop where
  /-- `sp` starts at `top` -/
  sp : start.regs .sp = some (BitVec.ofNat 64 top)
  /-- `top` is 16-byte aligned -/
  aligned : top % 16 = 0
  /-- `top` fits in signed 63-bit addresses -/
  below : top < 2 ^ 63
  /-- the stack region has room for the reactor's frame -/
  frame : stackLow + reactorStack rootBytes ≤ top
  /-- the stack region is writable -/
  stack : start.mem.writable stackLow (top - stackLow) = true

/-- Outcome of running the reactor's prologue within its stack frame. This is proof-only
evidence. -/
public structure PrologueInOut (rootBytes top : Nat) (start final : MachState) : Prop where
  /-- the prologue runs within `[top - reactorStack rootBytes, top]` -/
  run : target.RunsIn (top - reactorStack rootBytes) top (prologue rootBytes) start final
  /-- the exit status is unchanged -/
  exitStatus : final.exitStatus = start.exitStatus
  /-- `sp` points to the root at the bottom of the reactor's frame -/
  sp : final.regs .sp = some (BitVec.ofNat 64 (top - reactorStack rootBytes))
  /-- `x0` holds the root's address -/
  x0 : final.regs .x0 = some (BitVec.ofNat 64 (top - reactorStack rootBytes))
  /-- every kept register is defined -/
  kept : ∀ r ∈ target.keptRegs, (final.regs r).isSome
  /-- the event log is unchanged -/
  world : final.world = start.world
  /-- memory regions are unchanged -/
  regions : final.mem.regions = start.mem.regions
  /-- the root bytes are all zero -/
  rootZero :
    final.mem.readBytes (top - reactorStack rootBytes) rootBytes = List.replicate rootBytes 0

/-- Running `enter_runs` on `reactorFrame rootBytes` after zeroing registers produces the named
`EnterReactorOut` view. -/
private theorem enter_reactor_runs {rootBytes top stackLow : Nat} {start : MachState}
    {zregs : Reg → Option (BitVec 64)} (ready : PrologueReady rootBytes top stackLow start)
    (zeroed : ∀ r, r ≠ .sp → zregs r = some 0) (zsp : zregs .sp = some (BitVec.ofNat 64 top)) :
    ∃ entered, EnterReactorOut rootBytes top { start with regs := zregs } entered := by
  have stackBytes := reactorFrame_stackBytes rootBytes
  have hbelow := ready.below
  have hframe := ready.frame
  have htop64 : top < 2 ^ target.wordBits := by
    show top < 2 ^ 64
    omega
  have hstackWr :
    start.mem.writable (top - (reactorFrame rootBytes).stackBytes)
        (reactorFrame rootBytes).stackBytes =
      true := by
    rw [stackBytes]
    exact SelTarget.writable_sub ready.stack (by omega) (by omega)
  have raw :=
    enter_runs (reactorFrame rootBytes) { start with regs := zregs } top 0 rfl
      (by simpa [SelTarget.retBytes] using zsp) (zeroed .x30 (by decide)) htop64 (by omega)
      ready.aligned hstackWr (fun _ => rfl)
      (fun (r : Reg) member => by
        have notSp : r ≠ .sp :=
          (by decide : ∀ r ∈ (Reg.x29 :: target.kit.conv.calleeSaved), r ≠ .sp) r member
        show (zregs r).isSome = true
        rw [zeroed r notSp]
        rfl)
      (fun _ h => absurd h (by simp [reactorFrame]))
  obtain ⟨entered, h⟩ := raw
  rw [enter_reactorFrame, stackBytes] at h
  refine ⟨entered, ?_⟩
  constructor <;> simp_all

/-- Every kept register remains defined after the prologue sets `x0` to the root's address. -/
private theorem prologue_keptRegs {rootBytes top : Nat} {start entered storedState : MachState}
    {zregs : Reg → Option (BitVec 64)} (zeroed : ∀ r, r ≠ .sp → zregs r = some 0)
    (enterOut : EnterReactorOut rootBytes top { start with regs := zregs } entered)
    (storedRegs : ∀ r, r ≠ .x16 → r ≠ .x17 → storedState.regs r = entered.regs r) :
    ∀ r ∈ target.keptRegs,
      ((storedState.setReg .x0 (BitVec.ofNat 64 (top - reactorStack rootBytes))).regs
          r).isSome := by
  intro r member
  by_cases isX0 : r = .x0
  · simp [MachState.setReg, isX0]
  · obtain ⟨notX16, notX17⟩ :=
      (by decide : ∀ r ∈ (Reg.x29 :: target.kit.conv.calleeSaved), r ≠ .x16 ∧ r ≠ .x17) r member
    simp only [MachState.setReg, isX0, ↓reduceIte]
    show (storedState.regs r).isSome = true
    rw [storedRegs r notX16 notX17]
    rcases List.mem_cons.mp member with rfl | member
    · exact enterOut.fp
    · obtain ⟨notSp, notFp, notScratch⟩ :=
        (by decide :
            ∀ r ∈ target.kit.conv.calleeSaved, r ≠ .sp ∧ r ≠ .x29 ∧ r ∉ target.kit.conv.scratch)
          r member
      show (entered.regs r).isSome = true
      rw [show entered.regs r = zregs r from enterOut.regs r notSp notFp notScratch, zeroed r notSp]
      rfl

/-- Intermediate states produced across the four stages of the reactor prologue. This is data. -/
private structure PrologueTrace where
  /-- initial machine state before the prologue -/
  start : MachState
  /-- register file after zeroing all general-purpose registers -/
  zregs : Reg → Option (BitVec 64)
  /-- state after `pushRecord` and `moveSp` -/
  entered : MachState
  /-- state after zeroing the root bytes -/
  stored : MachState

/-- Composing the four stages of the reactor's prologue yields a `RunsIn` derivation for `prologue`. -/
private theorem prologue_compose_runsIn {rootBytes top stackLow : Nat} {tr : PrologueTrace}
    (ready : PrologueReady rootBytes top stackLow tr.start)
    (zrun :
      target.Straight (zeroedRegs.map fun r => .movz r 0 0) tr.start
        { tr.start with regs := tr.zregs })
    (enterOut : EnterReactorOut rootBytes top { tr.start with regs := tr.zregs } tr.entered)
    (zeroRun : target.Straight (zeroRoot rootBytes) tr.entered tr.stored) :
    target.RunsIn (top - reactorStack rootBytes) top (prologue rootBytes) tr.start
      (tr.stored.setReg .x0 (BitVec.ofNat 64 (top - reactorStack rootBytes))) := by
  have hbelow := ready.below
  have rootNat :=
    SelTarget.ofNat_toNat_of_lt (wordBits := 64) (n := top - reactorStack rootBytes) (by omega)
  have topNat := SelTarget.ofNat_toNat_of_lt (wordBits := 64) (n := top) (by omega)
  have spIn :
    ∀ state : MachState,
      state.regs .sp = some (BitVec.ofNat 64 (top - reactorStack rootBytes)) →
        target.SpIn (top - reactorStack rootBytes) top state :=
    fun _ held =>
    ⟨_, held, by
      rw [rootNat]
      omega, by
      rw [rootNat]
      omega⟩
  have startIn : target.SpIn (top - reactorStack rootBytes) top tr.start :=
    ⟨_, ready.sp, by
      rw [topNat]
      omega, by
      rw [topNat]
      omega⟩
  have storedSp : tr.stored.regs .sp = some (BitVec.ofNat 64 (top - reactorStack rootBytes)) :=
    zeroRun.sp.trans enterOut.sp
  let final := tr.stored.setReg .x0 (BitVec.ofNat 64 (top - reactorStack rootBytes))
  have addRun :
    target.RunsIn (top - reactorStack rootBytes) top [.addImm .x0 .sp 0] tr.stored final :=
    (straight_single rfl
          (by
            simp [execBasic, final, storedSp]
            rfl)
          (by simp [final, MachState.setReg])).runsIn
      (spIn _ storedSp)
  rw [show
      prologue rootBytes =
        zeroedRegs.map (fun r => .movz r 0 0) ++
          ((pushRecord ++ moveSp true (roundUp16 rootBytes)) ++
            (zeroRoot rootBytes ++ [.addImm .x0 .sp 0]))
      from by simp [prologue]]
  exact
    (zrun.runsIn startIn).append
      (enterOut.run.append ((zeroRun.runsIn (spIn _ enterOut.sp)).append addRun))

/-- The reactor's prologue runs straight within the frame, zeroing registers and the root. -/
public theorem prologue_runsIn {rootBytes top stackLow : Nat} {start : MachState}
    (ready : PrologueReady rootBytes top stackLow start) :
    ∃ final : MachState, PrologueInOut rootBytes top start final := by
  have reserve : reactorStack rootBytes = 16 + roundUp16 rootBytes := rfl
  have roundUp : rootBytes ≤ roundUp16 rootBytes := by
    simp [roundUp16]
    omega
  have hbelow := ready.below
  have hframe := ready.frame
  obtain ⟨zregs, zrun, zval⟩ := zeroRegs_runs zeroedRegs start (by decide)
  have zeroed : ∀ r, r ≠ .sp → zregs r = some 0 := fun r notSp => by
    rw [zval]
    simp [mem_zeroedRegs r notSp]
  have zsp : zregs .sp = some (BitVec.ofNat 64 top) := by
    rw [zval]
    simpa [show Reg.sp ∉ zeroedRegs by decide] using ready.sp
  obtain ⟨entered, enterOut⟩ := enter_reactor_runs ready zeroed zsp
  have rootWritable : entered.mem.writable (top - reactorStack rootBytes) rootBytes = true :=
    writable_of_regions enterOut.regions ready.stack (by omega) (by omega)
  obtain ⟨storedState, zeroOut⟩ :=
    zeroRoot_runs (rootAddr := top - reactorStack rootBytes) (rootBytes := rootBytes) (state :=
      entered)
      { sp := enterOut.sp
        zero :=
          (enterOut.regs .x0 (by decide) (by decide) (by decide)).trans (zeroed .x0 (by decide))
        fits := by omega
        writable := rootWritable }
  have storedSp : storedState.regs .sp = some (BitVec.ofNat 64 (top - reactorStack rootBytes)) :=
    zeroOut.run.sp.trans enterOut.sp
  let final : MachState := storedState.setReg .x0 (BitVec.ofNat 64 (top - reactorStack rootBytes))
  refine
    ⟨final,
      { run :=
          prologue_compose_runsIn (tr := ⟨start, zregs, entered, storedState⟩) ready zrun enterOut
            zeroOut.run
        exitStatus := zeroOut.exitStatus.trans enterOut.exitStatus
        sp := by simp [final, MachState.setReg, storedSp]
        x0 := by simp [final, MachState.setReg]
        kept := prologue_keptRegs zeroed enterOut zeroOut.regs
        world := zeroOut.world.trans enterOut.world
        regions := zeroOut.regions.trans enterOut.regions
        rootZero := by
          refine readBytes_zero_of fun a lo hi => ?_
          rw [show final.mem.bytes a = storedState.mem.bytes a from rfl, zeroOut.bytes]
          have hmem :
            top - reactorStack rootBytes ≤ a ∧ a < top - reactorStack rootBytes + rootBytes :=
            ⟨lo, hi⟩
          simp [hmem] }⟩

/-- Data for running the placed reactor prologue on an AArch64 machine model with environment type
`Env`. This is data. -/
public structure PrologueSite (Env : Type) where
  /-- machine environment -/
  env : Env
  /-- placement of the reactor stub -/
  placement : Placement
  /-- assembled output of the reactor stub -/
  asm : AsmOut
  /-- reactor stub metadata -/
  stub : ReactorStub
  /-- initial stack top address -/
  top : Nat
  /-- lower bound of the writable stack region -/
  stackLow : Nat
  /-- initial machine state -/
  start : MachState

/-- Preconditions for stepping the placed reactor prologue under placement predicate `placedFn`.
This is proof-only evidence. -/
public structure ProloguePlaced {Env : Type}
    (placedFn : Env → Placement → List Instr → AsmOut → Memory → Prop) (s : PrologueSite Env) :
    Prop where
  /-- the reactor's instructions are placed in `s.start.mem` -/
  placed : placedFn s.env s.placement (reactorInstrs s.stub) s.asm s.start.mem
  /-- `s.start.pc` is at the start of the reactor -/
  pc : s.start.pc = SelTarget.codeAddr s.placement s.asm 0
  /-- `s.start` has not exited -/
  running : s.start.exitStatus = none
  /-- the stack and registers satisfy the prologue preconditions -/
  ready : PrologueReady s.stub.rootBytes s.top s.stackLow s.start

/-- Outcome of stepping the placed reactor prologue under `stepN` and `spWithin`. This is
proof-only evidence. -/
public structure PrologueRunOut {Env : Type} (stepN : Env → Nat → MachState → Option MachState)
    (spWithin : Env → MachState → Nat → Nat → Nat → Prop) (s : PrologueSite Env) (final : MachState)
    (steps : Nat) : Prop where
  /-- the prologue runs in at most `(prologue s.stub.rootBytes).length` steps -/
  fewer : steps ≤ (prologue s.stub.rootBytes).length
  /-- `steps` machine steps reach `final` -/
  ran : stepN s.env steps s.start = some final
  /-- `final.pc` lands at the call of `init` right after the prologue -/
  pc : final.pc = SelTarget.codeAddr s.placement s.asm (prologue s.stub.rootBytes).length
  /-- `final` is still running -/
  running : final.exitStatus = none
  /-- `sp` points to the root -/
  sp : final.regs .sp = some (BitVec.ofNat 64 (s.top - reactorStack s.stub.rootBytes))
  /-- `x0` holds the root's address -/
  x0 : final.regs .x0 = some (BitVec.ofNat 64 (s.top - reactorStack s.stub.rootBytes))
  /-- every kept register is defined -/
  kept : ∀ r ∈ target.keptRegs, (final.regs r).isSome
  /-- the event log is unchanged -/
  world : final.world = s.start.world
  /-- memory regions are unchanged -/
  regions : final.mem.regions = s.start.mem.regions
  /-- the root bytes are all zero -/
  rootZero :
    final.mem.readBytes (s.top - reactorStack s.stub.rootBytes) s.stub.rootBytes =
      List.replicate s.stub.rootBytes 0
  /-- the stack pointer stays within the reactor's frame throughout the prologue -/
  within : spWithin s.env s.start steps (s.top - reactorStack s.stub.rootBytes) s.top

/-- The placed reactor prologue runs in at most `(prologue s.stub.rootBytes).length` machine steps
and lands at the call of `init`. -/
private theorem prologue_runs {s : PrologueSite MachEnv} (req : ProloguePlaced target.Placed s) :
    ∃ (steps : Nat) (final : MachState),
      PrologueRunOut target.stepN target.SpWithin s final steps := by
  obtain ⟨final, whole⟩ := prologue_runsIn req.ready
  obtain ⟨steps, fewer, ranWithin⟩ :=
    SelTarget.RunsIn.machine_le laws oneStep (site :=
      ⟨s.env, s.placement, reactorInstrs s.stub, s.asm, s.top - reactorStack s.stub.rootBytes,
        s.top⟩)
      (slice := ⟨prologue s.stub.rootBytes, 0, s.start, final⟩)
      { run := whole.run
        at_ := fun i h => by
          rw [reactorInstrs_eq, Nat.zero_add, List.getElem?_append_left h,
            List.getElem?_eq_getElem h]
        placed := req.placed
        running := req.running }
  have withPcEq : target.withPc s.start (SelTarget.codeAddr s.placement s.asm 0) = s.start := by
    rw [← req.pc]
  rw [withPcEq] at ranWithin
  simp only [Nat.zero_add] at ranWithin
  exact
    ⟨steps, _,
      { fewer := fewer
        ran := ranWithin.1
        pc := rfl
        running := whole.exitStatus.trans req.running
        sp := whole.sp
        x0 := whole.x0
        kept := whole.kept
        world := whole.world
        regions := whole.regions
        rootZero := whole.rootZero
        within := ranWithin.2 }⟩

/-- No instruction of the prologue is a label. -/
private theorem prologue_noLabel (rootBytes l : Nat) : Instr.label l ∉ prologue rootBytes := by
  have moveSp : Instr.label l ∉ moveSp true (roundUp16 rootBytes) := by
    rw [(moveSp_eq true _).1]
    simp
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
    rw [instrs]
    simp
  refine ⟨length, by simp [instrs], fun j lt => ?_⟩
  by_cases inside : j < (prologue stub.rootBytes).length
  · simp only [instrs, List.getElem_append_left inside]
    cases member : (prologue stub.rootBytes)[j] with
    | label _ =>
      exfalso
      have hmem : (prologue stub.rootBytes)[j] ∈ prologue stub.rootBytes := List.getElem_mem _
      rw [member] at hmem
      exact prologue_noLabel stub.rootBytes _ hmem
    | _ => exact Bool.false_ne_true
  · obtain rfl : j = (prologue stub.rootBytes).length := by omega
    simp only [instrs, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem_cons_zero]
    exact Bool.false_ne_true

end Millipede.A64

namespace Millipede.Link

open A64
open Millipede.Backend

namespace ReactorCode

/-- The reactor's code is placed in a memory that holds the program's code. -/
public theorem placed {run : HeadlineRun} (code : ReactorCode A64.link run) {mem : Memory}
    (codeIn : target.CodeIn (run.env A64.link) mem code.placement.code) :
    target.Placed (run.env A64.link) code.placement (reactorInstrs run.stub) code.asm mem :=
  ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, codeIn⟩

/-- The callee's stack pointer at its entry is the root's address, since a call takes no stack for
its return address. -/
private theorem _root_.Millipede.Link.HeadlineRun.entrySp_eq (run : HeadlineRun) :
    run.entrySp A64.link = BitVec.ofNat 64 (run.rootAddr A64.link) := by simp [HeadlineRun.entrySp]

/-- Call site data for stepping a `bl` instruction in the reactor into a callee. This is data. -/
private structure CallEnteredSite where
  /-- target callee descriptor -/
  callee : Callee
  /-- machine state before the `bl` instruction -/
  state : MachState
  /-- instruction index of the `bl` instruction -/
  i : Nat

/-- Preconditions for stepping a `bl` call in the reactor into `s.callee`. This is proof-only
evidence. -/
private structure CallEnteredReady {run : HeadlineRun} (code : ReactorCode A64.link run)
    (s : CallEnteredSite) : Prop where
  /-- the stack placement satisfies the loader's invariants -/
  loads : Loader.StackPlaced 0 run.config run.loaded
  /-- the call reaches `s.callee` with sufficient stack room -/
  reaches : code.CallReaches s.callee
  /-- `s.state` is running -/
  running : s.state.exitStatus = none
  /-- `sp` points to the root -/
  sp : s.state.regs .sp = some (BitVec.ofNat 64 (run.rootAddr A64.link))
  /-- every kept register is defined -/
  kept : ∀ r ∈ target.keptRegs, (s.state.regs r).isSome
  /-- `x0` holds the root's address -/
  x0 : s.state.regs .x0 = some (BitVec.ofNat 64 (run.rootAddr A64.link))
  /-- the stack region is writable -/
  stack : s.state.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true
  /-- the reactor's code is present in `s.state.mem` -/
  codeIn : target.CodeIn (run.env A64.link) s.state.mem code.placement.code
  /-- instruction `s.i` of the reactor is `bl s.callee.sym` -/
  at_ : (reactorInstrs run.stub)[s.i]? = some (.bl s.callee.sym)
  /-- `s.state.pc` is at instruction `s.i` -/
  pc : s.state.pc = SelTarget.codeAddr code.placement code.asm s.i

/-- Outcome of stepping a `bl` call in the reactor into `s.callee`. This is proof-only evidence. -/
private structure CallEnteredOut {run : HeadlineRun} (code : ReactorCode A64.link run)
    (s : CallEnteredSite) (entry : MachState) : Prop where
  /-- one machine step reaches `entry` -/
  stepped : A64.step (run.env A64.link) s.state = some entry
  /-- `entry` satisfies `code.Entered` with the next instruction as return address -/
  entered : code.Entered s.callee (SelTarget.codeAddr code.placement code.asm (s.i + 1)) entry
  /-- the event log is unchanged -/
  world : entry.world = s.state.world
  /-- every byte in memory is unchanged -/
  bytes : ∀ a, entry.mem.bytes a = s.state.mem.bytes a
  /-- `entry` is running -/
  running : entry.exitStatus = none

/-- A callee entered from a reactor `bl` step satisfies `A64.link.EntryOk`. -/
private theorem call_entered_entryOk {run : HeadlineRun} {code : ReactorCode A64.link run}
    {s : CallEnteredSite} {entry : MachState} (req : CallEnteredReady code s)
    (out :
      A64.CallOut ⟨run.env A64.link, code.placement, reactorInstrs run.stub, code.asm⟩ s.state
        ⟨s.i, s.callee.sym, s.callee.addr, req.at_, req.reaches.placed⟩
        (BitVec.ofNat 64 (run.rootAddr A64.link)) entry) :
    A64.link.EntryOk s.callee.addr false [BitVec.ofNat 64 (run.rootAddr A64.link)]
      (SelTarget.codeAddr code.placement code.asm (s.i + 1)) s.callee.need entry
      (run.entrySp A64.link) := by
  have info := StackInfo.ofPlaced req.loads
  have fits := req.reaches.fits
  have above := req.reaches.above
  have htopAligned := info.topAligned
  have hsized := info.sized
  have hlow := info.low
  have hbelow := info.below
  have reserve : run.rootAddr A64.link = run.config.stackTop - (16 + roundUp16 run.rootBytes) := rfl
  have rootNat : (BitVec.ofNat 64 (run.rootAddr A64.link)).toNat = run.rootAddr A64.link :=
    SelTarget.ofNat_toNat_of_lt (by omega)
  have aligned : run.rootAddr A64.link % 16 = 0 := by
    rw [reserve]
    simp only [roundUp16]
    omega
  have entryNat : (run.entrySp A64.link).toNat = run.rootAddr A64.link := by
    rw [HeadlineRun.entrySp_eq, rootNat]
  have stackEntry := writable_of_regions out.regions req.stack (Nat.le_refl _) (Nat.le_refl _)
  have retZero : link.retBytes = 0 := rfl
  have hsp : link.regs entry link.sp = some (run.entrySp A64.link) := by
    rw [HeadlineRun.entrySp_eq]
    simpa using out.sp
  have haligned : ((run.entrySp A64.link).toNat + link.retBytes) % 16 = 0 := by
    simp only [Nat.add_zero]
    rw [entryNat]
    exact aligned
  have hroom : s.callee.need ≤ (run.entrySp A64.link).toNat := by
    rw [entryNat]
    simp only [HeadlineRun.stackLow] at *
    omega
  have hwritable :
    (link.mem entry).writable ((run.entrySp A64.link).toNat + link.retBytes - s.callee.need)
        s.callee.need =
      true := by
    rw [entryNat, retZero]
    simp only [HeadlineRun.stackLow] at *
    exact SelTarget.writable_sub stackEntry (by omega) (by omega)
  have hnoWrap : (run.entrySp A64.link).toNat + link.retBytes < 2 ^ 64 := by
    rw [entryNat, retZero]
    omega
  refine
    ⟨out.pc, out.running, hsp, haligned, out.retAt,
      ⟨fun j hj hj' => by
        obtain rfl : j = 0 := by
          simp at hj'
          omega
        exact (out.regs false .x0 (.inl (by decide))).trans req.x0, fun j hj _ =>
        absurd hj
          (by
            have h1 : (link.kit.conv.argRegs false).length = 8 := rfl
            have h2 : [BitVec.ofNat 64 (run.rootAddr A64.link)].length = 1 := rfl
            omega)⟩,
      fun r member => by
      rw [show link.regs entry r = s.state.regs r from out.regs false r (.inr member)]
      exact req.kept r member, ⟨hroom, hwritable⟩, hnoWrap⟩

/-- The reactor's call enters its callee in one step under AAPCS64, passing the root's address as
the sole argument and placing the next instruction's address in `x30`. -/
private theorem call_entered {run : HeadlineRun} (code : ReactorCode A64.link run)
    {s : CallEnteredSite} (req : CallEnteredReady code s) :
    ∃ entry, CallEnteredOut code s entry := by
  let pcode : PlacedCode :=
    { env := run.env A64.link
      placement := code.placement
      instrs := reactorInstrs run.stub
      asm := code.asm }
  let site : A64.CallSite pcode :=
    { pc := s.i
      sym := s.callee.sym
      callee := s.callee.addr
      atPc := req.at_
      symAddr := req.reaches.placed }
  obtain ⟨entry, out⟩ :=
    A64.call_step (code := pcode) (state := s.state) (site := site) (sp :=
      BitVec.ofNat 64 (run.rootAddr A64.link))
      { placed := code.placed req.codeIn, running := req.running, pcAt := req.pc }
      { notC := req.reaches.noC, spAt := req.sp }
  have stackEntry := writable_of_regions out.regions req.stack (Nat.le_refl _) (Nat.le_refl _)
  exact
    ⟨entry,
      { stepped := out.stepped
        entered :=
          ⟨call_entered_entryOk req out, fun _ => rfl, stackEntry,
            SelTarget.CodeIn.of_kept req.codeIn (laws.step_kept _ _ _ out.stepped)⟩
        world := out.world
        bytes := fun a => out.bytes a (by simp [inRange])
        running := out.running }⟩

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

/-- The initial loaded stack region is writable over `[run.stackLow, run.config.stackTop)`. -/
private theorem startStack_writable {run : HeadlineRun} (info : StackInfo 0 run.config run.loaded) :
    (startState run.loaded).mem.writable run.stackLow (run.config.stackTop - run.stackLow) =
      true := by
  have hsized := info.sized
  show
    run.loaded.memory.writable (run.config.stackTop - run.config.stackSize)
        (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) =
      true
  rw [show run.config.stackTop - (run.config.stackTop - run.config.stackSize) = run.config.stackSize
      by omega]
  exact info.writable

/-- A state whose `sp` holds `run.rootAddr link` satisfies `SpIn` over the reactor's call frame. -/
private theorem root_spIn {run : HeadlineRun} {s : MachState} (below : run.config.stackTop ≤ 2 ^ 47)
    (held : s.regs .sp = some (BitVec.ofNat 64 (run.rootAddr link))) :
    target.SpIn (run.rootAddr link - link.retBytes) (run.rootAddr link) s := by
  have rootLe : run.rootAddr link ≤ run.config.stackTop := by
    simp only [HeadlineRun.rootAddr]
    omega
  have rootNat : (BitVec.ofNat 64 (run.rootAddr link)).toNat = run.rootAddr link :=
    SelTarget.ofNat_toNat_of_lt (by omega)
  have retZero : link.retBytes = 0 := rfl
  refine ⟨_, held, ?_, ?_⟩
  · rw [rootNat, retZero]
    omega
  · rw [rootNat]
    omega

/-- Running the reactor's prologue from `startState run.loaded` produces a `PrologueRunOut` at the
`bl init` instruction. -/
private theorem initEnters_prologue {run : HeadlineRun} (code : ReactorCode link run)
    (info : StackInfo 0 run.config run.loaded) :
    ∃ (steps : Nat) (started : MachState),
      PrologueRunOut target.stepN target.SpWithin
        ⟨run.env link, code.placement, code.asm, run.stub, run.config.stackTop, run.stackLow,
          startState run.loaded⟩
        started steps := by
  have hbelow : run.config.stackTop ≤ 2 ^ 47 := info.below
  have hsized := info.sized
  have fits : reactorStack run.rootBytes + code.init.need ≤ run.config.stackSize :=
    code.initCode.fits
  have hframe : run.stackLow + reactorStack run.stub.rootBytes ≤ run.config.stackTop := by
    simp only [HeadlineRun.stackLow]
    omega
  exact
    prologue_runs (s :=
      ⟨run.env link, code.placement, code.asm, run.stub, run.config.stackTop, run.stackLow,
        startState run.loaded⟩)
      { placed := code.placed code.codeIn
        pc := code.start.symm
        running := rfl
        ready :=
          { sp := by simp [startState, info.pointer]
            aligned := info.topAligned
            below := show run.config.stackTop < 2 ^ 63 by omega
            frame := hframe
            stack := startStack_writable info } }

/-- The reactor's prologue and call of `init` enter `init` with zeroed root bytes and the stack
pointer staying within the reactor's frame. -/
public theorem initEnters {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) (reaches : code.CallReaches code.init) :
    InitEnters code (loopAddr code) := by
  have loads := load_stack (L := link) assumptions.loads
  have info := StackInfo.ofPlaced loads
  have hbelow : run.config.stackTop ≤ 2 ^ 47 := info.below
  have stubSteps : (link.stubSteps run.rootBytes).1 = (prologue run.rootBytes).length + 1 := by
    simp [reactorSteps, prologue, pushRecord, zeroRoot_length, zeroedRegs]
    omega
  obtain ⟨steps, started, proOut⟩ := initEnters_prologue code info
  have spM' : started.regs .sp = some (BitVec.ofNat 64 (run.rootAddr link)) := proOut.sp
  obtain ⟨entry, callOut⟩ :=
    code.call_entered (s := ⟨code.init, started, (prologue run.rootBytes).length⟩)
      { loads := loads
        reaches := reaches
        running := proOut.running
        sp := spM'
        kept := proOut.kept
        x0 := proOut.x0
        stack :=
          writable_of_regions proOut.regions (startStack_writable info) (Nat.le_refl _)
            (Nat.le_refl _)
        codeIn :=
          SelTarget.CodeIn.of_kept code.codeIn (SelTarget.MemKept.of_stepN laws steps proOut.ran)
        at_ := by
          rw [reactorInstrs_eq, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            code.initSym]
          rfl
        pc := proOut.pc }
  have fewer' : steps ≤ (prologue run.rootBytes).length := proOut.fewer
  have stubStepsEq :
    (link.stubSteps (run.rootBytes link.width)).1 = (prologue run.rootBytes).length + 1 := by
    have hwidth : link.width = .w64 := by simp [LinkTarget.width]
    rw [hwidth]
    exact stubSteps
  have rootLe : run.rootAddr link ≤ run.config.stackTop := by
    simp only [HeadlineRun.rootAddr]
    omega
  have entrySp : entry.regs .sp = some (BitVec.ofNat 64 (run.rootAddr link)) := by
    have hsp := callOut.entered.entryOk.spAt
    rwa [HeadlineRun.entrySp_eq] at hsp
  have callWithin :
    target.SpWithin (run.env link) started 1 (run.rootAddr link) run.config.stackTop :=
    (SelTarget.SpWithin.one
          ⟨entry, root_spIn hbelow spM', callOut.stepped, root_spIn hbelow entrySp⟩).widen
      (by
        show run.rootAddr link ≤ run.rootAddr link - 0
        omega)
      rootLe
  refine
    ⟨steps + 1, entry, by omega, by omega, ?_, callOut.entered, callOut.world.trans proOut.world,
      (Memory.readBytes_congr (mem := started.mem) fun i _ => callOut.bytes _).trans
        proOut.rootZero,
      SelTarget.SpWithin.append
        (proOut.within.widen (Nat.le_of_eq (by simp [HeadlineRun.rootAddr])) (Nat.le_refl _))
        ⟨started, proOut.ran, callWithin⟩⟩
  rw [SelTarget.stepN_add, proOut.ran, Option.bind_some]
  simp [SelTarget.stepN, callOut.stepped]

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
    rw [instrs_eq run, List.getElem?_append_right (by omega)]
    simp
  rw [loopAddr,
    FixedAsm.codeAddr_succ ⟨_, _, (placedFixed (code.placed code.codeIn)).assembled⟩
      ⟨_, _, labelAt⟩]
  simp [fixedAsm]

/-- Stepping the `addImm .x0 .sp 0` instruction at the start of the reactor's loop reaches the
`bl step` instruction in at most 1 step. -/
private theorem stepEnters_move {run : HeadlineRun} {code : ReactorCode link run}
    {state : MachState} (below : run.config.stackTop ≤ 2 ^ 47) (frame : code.InFrame state)
    (atLoop : state.pc = loopAddr code) :
    ∃ steps ≤ 1,
      target.stepN (run.env link) steps state =
          some
            (target.withPc
              { state.setReg .x0 (BitVec.ofNat 64 (run.rootAddr link)) with pc := state.pc }
              (SelTarget.codeAddr code.placement code.asm
                ((prologue run.rootBytes).length + 2 + 1))) ∧
        target.SpWithin (run.env link) state steps (run.rootAddr link - link.retBytes)
          (run.rootAddr link) := by
  have sp : state.regs .sp = some (BitVec.ofNat 64 (run.rootAddr link)) := frame.sp
  let moved : MachState := state.setReg .x0 (BitVec.ofNat 64 (run.rootAddr link))
  have moveRun :
    target.RunsIn (run.rootAddr link - link.retBytes) (run.rootAddr link) [Instr.addImm .x0 .sp 0]
      state { moved with pc := state.pc } :=
    (straight_single rfl (by simp [execBasic, moved, sp])
          (by simp [moved, MachState.setReg])).runsIn
      (root_spIn below sp)
  obtain ⟨steps, fewer, ranWithin⟩ :=
    SelTarget.RunsIn.machine_le laws oneStep (site :=
      ⟨run.env link, code.placement, reactorInstrs run.stub, code.asm,
        run.rootAddr link - link.retBytes, run.rootAddr link⟩)
      (slice :=
      ⟨[Instr.addImm .x0 .sp 0], (prologue run.rootBytes).length + 2, state,
        { moved with pc := state.pc }⟩)
      { run := moveRun
        at_ := fun i h => by
          obtain rfl : i = 0 := by simpa using h
          dsimp only
          rw [instrs_eq run, List.getElem?_append_right (by omega)]
          simp
        placed := code.placed frame.code
        running := frame.running }
  have withPcEq :
    target.withPc state
        (SelTarget.codeAddr code.placement code.asm ((prologue run.rootBytes).length + 2)) =
      state := by
    rw [← atLoop.trans (addr_label code).symm]
  rw [withPcEq] at ranWithin
  exact ⟨steps, by simpa using fewer, ranWithin⟩

/-- The reactor's call of `step` reloads `x0` from `sp` and enters `step` with the jump back to
the loop as its return address. -/
public theorem stepEnters {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) (reaches : code.CallReaches code.step) :
    StepEnters code (loopAddr code) (stepRet code) 1 := by
  intro state frame atLoop
  have loads := load_stack (L := link) assumptions.loads
  have hbelow : run.config.stackTop ≤ 2 ^ 47 := (StackInfo.ofPlaced loads).below
  have sp : state.regs .sp = some (BitVec.ofNat 64 (run.rootAddr link)) := frame.sp
  let moved : MachState := state.setReg .x0 (BitVec.ofNat 64 (run.rootAddr link))
  obtain ⟨steps, fewer, ranWithin⟩ := stepEnters_move hbelow frame atLoop
  obtain ⟨entry, callOut⟩ :=
    code.call_entered (s :=
      ⟨code.step,
        target.withPc { moved with pc := state.pc }
          (SelTarget.codeAddr code.placement code.asm ((prologue run.rootBytes).length + 2 + 1)),
        (prologue run.rootBytes).length + 3⟩)
      { loads := loads
        reaches := reaches
        running := frame.running
        sp := by simp [moved, MachState.setReg, sp]
        kept := fun r member => by
          have hne := (by decide : ∀ r ∈ target.keptRegs, r ≠ .x0) r member
          simp only [moved, MachState.setReg, hne, ↓reduceIte]
          exact frame.kept r member
        x0 := by simp [moved, MachState.setReg]
        stack := frame.stack
        codeIn := frame.code
        at_ := by
          dsimp only
          rw [instrs_eq run, List.getElem?_append_right (by omega), code.stepSym]
          simp
        pc := rfl }
  have hbound : steps + 1 + 1 ≤ (link.stubSteps (run.rootBytes link.width)).2 := by
    show steps + 1 + 1 ≤ 3
    omega
  have hstep :
    target.step (run.env link)
        (target.withPc
          { state.setReg .x0 (BitVec.ofNat 64 (run.rootAddr link)) with pc := state.pc }
          (SelTarget.codeAddr code.placement code.asm ((prologue run.rootBytes).length + 2 + 1))) =
      some entry :=
    callOut.stepped
  refine
    ⟨steps + 1, entry, by omega, hbound, ?_, callOut.entered, callOut.world, fun a _ =>
      callOut.bytes a,
      SelTarget.SpWithin.append ranWithin.2
        ⟨_, ranWithin.1,
          SelTarget.SpWithin.one
            ⟨entry, root_spIn hbelow (by simp [MachState.setReg, sp]), hstep,
              root_spIn hbelow
                (by
                  have hsp := callOut.entered.entryOk.spAt
                  rwa [HeadlineRun.entrySp_eq] at hsp)⟩⟩⟩
  rw [SelTarget.stepN_add, ranWithin.1, Option.bind_some]
  change Option.bind _ some = some entry
  rw [hstep]
  rfl

/-- When `step` returns to the branch at `stepRet`, one step jumps back to the loop's label. -/
public theorem stepReturns {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) : StepReturns code (stepRet code) (loopAddr code) 1 := by
  intro state frame atRet
  have hbelow : run.config.stackTop ≤ 2 ^ 47 :=
    (StackInfo.ofPlaced (load_stack (L := link) assumptions.loads)).below
  have stepped :
    target.stepCode (reactorInstrs run.stub) ((prologue run.rootBytes).length + 4) state =
      some { pc := (prologue run.rootBytes).length + 1, state := state } := by
    have jumpAt : (reactorInstrs run.stub)[(prologue run.rootBytes).length + 4]? = some (.b 0) := by
      rw [instrs_eq run, List.getElem?_append_right (by omega)]
      simp
    simp [SelTarget.stepCode, jumpAt, target, labelIndex_loop]
  have rootLt : run.rootAddr link < 2 ^ 64 := by
    simp only [HeadlineRun.rootAddr]
    omega
  have rootNat := SelTarget.ofNat_toNat_of_lt (wordBits := 64) (n := run.rootAddr link) rootLt
  have hle : run.rootAddr link ≤ (BitVec.ofNat 64 (run.rootAddr link)).toNat := by
    rw [rootNat]
    exact Nat.le_refl _
  have hge : (BitVec.ofNat 64 (run.rootAddr link)).toNat ≤ run.rootAddr link := by
    rw [rootNat]
    exact Nat.le_refl _
  have spIn : target.SpIn (run.rootAddr link) (run.rootAddr link) state := ⟨_, frame.sp, hle, hge⟩
  let pcode : PlacedCode :=
    { env := run.env link
      placement := code.placement
      instrs := reactorInstrs run.stub
      asm := code.asm }
  obtain ⟨steps, fewer, ranWithin⟩ :=
    (codeStep (code := pcode)
          { placed := code.placed frame.code, running := frame.running, pcAt := atRet }
          stepped).within
      spIn (spIn.of_sp rfl)
  exact
    ⟨steps, _, fewer, ranWithin.1,
      ⟨frame.running, frame.sp, frame.kept, frame.stack, frame.defined, frame.code⟩, rfl, rfl, rfl,
      ranWithin.2⟩

/-- The loader starts the machine with the process running, no events, and `sp` at the top of the
stack. -/
public theorem start {run : HeadlineRun} (assumptions : run.Assumptions link.target) :
    StartOk link run := by
  have info := StackInfo.ofPlaced (load_stack (L := link) assumptions.loads)
  exact ⟨rfl, rfl, by simp [startState, info.pointer]⟩

/-- AArch64 runs its own reactor from the initial loader state through `init` and the `step`
loop. -/
public def reactorRun : ReactorRun link where
  loopAddr := loopAddr
  stepRet := stepRet
  tailSteps _ := 1
  frameHoldsRoot rootBytes := by
    show rootBytes ≤ 16 + roundUp16 rootBytes
    simp only [roundUp16]
    omega
  start := start
  initEnters := initEnters
  stepEnters := stepEnters
  stepReturns := stepReturns

end Millipede.A64

namespace Millipede.Link.Compose

/-- The headline theorem of AArch64 Linux instantiates `Compose.link_headline` with `A64.link_facts`
and `A64.reactorRun`. -/
public theorem a64_headline : Headline.Statement A64.linux :=
  Compose.link_headline A64.link_facts (fun h => reactorSim A64.link_facts A64.reactorRun h)

/-- The machine's call of C on AArch64 matches Core's extern call via `Backend.MachEnv.cEntryAt`. -/
public theorem a64_ccall : Pending.CCall.Statement A64.link :=
  Pending.CCall.of_table Backend.MachEnv.cEntryAt (fun _env _addr _sym _sig made => made)
    (fun _env _addr => rfl)

end Millipede.Link.Compose
