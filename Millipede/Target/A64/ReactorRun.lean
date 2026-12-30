module

public import Millipede.Link.Reactor
public import Millipede.Link.Built
public import Millipede.Backend.SelCount
public import Millipede.Backend.ReactorMem
public import Millipede.Target.A64.LinkFacts

/-!
# The AArch64 reactor's run

`A64.reactorRun` proves `ReactorRun A64.link` from runs of the reactor's own instructions on the
AArch64 machine model. `prologue_runsIn` establishes the straight-line prologue run via
`ReactorMem.ZeroLoop` and `ReactorMem.ZeroRegsSpec`, `initEnters` runs the prologue and first call
into `init` via `ReactorCode.call_enters`, `stepEnters` enters `step` at the top of the loop,
`stepReturns` branches back to the loop label, `a64_ccall` connects external C entries to
`cCallMeaning`, and `a64_headline` combines `reactorRun` with `Link.headline` to prove the Linux
AArch64 end-to-end theorem.
-/

namespace Millipede.A64

open Millipede.Backend
open Millipede.Backend.ReactorMem
open Millipede.Backend.SelTarget (RunsIn PieceAt)

/-! ## Stack placement view -/

/-- Proof-only view of `Loader.StackPlaced` with named fields for the stack's alignment, bounds,
initial stack pointer, and writability. -/
public abbrev StackInfo (residue : Nat) (config : Loader.LoadConfig) (loaded : Loader.Loaded)
    (maxTop : Nat := 2 ^ 47) :=
  ReactorMem.StackInfo residue config loaded maxTop

/-- Every `Loader.StackPlaced` guarantee provides the named `StackInfo` bundle. -/
public theorem StackInfo.ofPlaced {residue : Nat} {config : Loader.LoadConfig}
    {loaded : Loader.Loaded} {maxTop : Nat}
    (placed : Loader.StackPlaced residue config loaded maxTop) :
    StackInfo residue config loaded maxTop :=
  ReactorMem.StackInfo.ofPlaced placed

/-! ## Stores of zero -/

/-- Preconditions for zeroing `len` bytes from `[x16 + offset]` with `x0` holding zero. This is
proof-only evidence. -/
private structure ZeroBaseReady (base offset len : Nat) (state : MachState) : Prop where
  /-- `x16` holds `base` -/
  held : state.regs .x16 = some (BitVec.ofNat 64 base)
  /-- `x0` holds zero -/
  zero : state.regs .x0 = some 0
  /-- the zeroed range fits below `2 ^ 64` -/
  fits : base + offset + len < 2 ^ 64
  /-- the zeroed range is writable -/
  writable : state.mem.writable (base + offset) len = true

/-- One store of `x0`, holding zero, at `[x16 + offset]` writes `width` zero bytes there and
keeps every register, flag, event, exit status, and memory region. -/
private theorem str_x16_zero {state : MachState} {base offset : Nat} {width : Flat.Width}
    (ready : ZeroBaseReady base offset width.bytes state) :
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

/-- A chunk of stores of zero through `x16` clears `count` values of `width` bytes from `base`,
keeping every register, region, event, and exit status. -/
private theorem zeroChunk_runs (width : Flat.Width) (base count : Nat) {state : MachState}
    (ready : ZeroBaseReady base 0 (width.bytes * count) state) :
    ∃ mem,
      target.Straight (zeroChunk width count) state { state with mem } ∧
        ZeroMem state.mem mem base (width.bytes * count) := by
  let loop : ZeroLoop Memory :=
    { memOf := id
      start := state.mem
      base := base
      stride := width.bytes
      limit := 2 ^ 64
      Rel := fun iter mem => target.Straight (zeroChunk width iter) state { state with mem }
      rel_zero := .nil _
      step := fun iter midMem hRun _ hFits hWr =>
        let nextMem := midMem.writeNat (base + width.bytes * iter) width.bytes 0
        have hExec :=
          str_x16_zero (state := { state with mem := midMem }) ⟨ready.held, ready.zero, hFits, hWr⟩
        ⟨nextMem, by
          simpa [zeroChunk, List.range_succ] using
            hRun.append (straight_single (next := { state with mem := nextMem }) rfl hExec rfl),
          ZeroMem.of_writeNat midMem (base + width.bytes * iter) width.bytes⟩ }
  exact loop.run count (by simpa [loop] using ready.fits) (by simpa [loop] using ready.writable)

/-- Straight-line AArch64 execution clearing `[base, base + len)` while touching only `x16`,
`x17`, and memory. This is proof-only evidence. -/
private structure ZeroRun (instrs : List Instr) (base len : Nat) (state next : MachState) :
    Prop where
  /-- `instrs` runs straight from `state` to `next` -/
  run : target.Straight instrs state next
  /-- every register other than `x16` and `x17` is unchanged -/
  regs : ∀ r, r ≠ .x16 → r ≠ .x17 → next.regs r = state.regs r
  /-- memory is zeroed over `[base, base + len)` -/
  zeroMem : ZeroMem state.mem next.mem base len
  /-- the event log is unchanged -/
  world : next.world = state.world
  /-- the exit status is unchanged -/
  exitStatus : next.exitStatus = state.exitStatus

/-- A zero-length `ZeroMem` proof applies at any base address. -/
private theorem zeroMem_retarget {m1 m2 : Memory} {a b : Nat} (zm : ZeroMem m1 m2 a 0) :
    ZeroMem m1 m2 b 0 :=
  ⟨zm.regions, fun addr => by
    have h := zm.bytes addr
    simp only [Nat.add_zero] at h ⊢
    split
    · omega
    · split at h
      · omega
      · exact h⟩

/-- Adjacent `ZeroRun` stages compose by appending their instructions and zeroed memory ranges. -/
private theorem ZeroRun.append {i1 i2 : List Instr} {base len1 len2 : Nat} {s0 s1 s2 : MachState}
    (h1 : ZeroRun i1 base len1 s0 s1) (h2 : ZeroRun i2 (base + len1) len2 s1 s2) :
    ZeroRun (i1 ++ i2) base (len1 + len2) s0 s2 :=
  ⟨h1.run.append h2.run, fun r h16 h17 => (h2.regs r h16 h17).trans (h1.regs r h16 h17),
    h1.zeroMem.append h2.zeroMem, h2.world.trans h1.world, h2.exitStatus.trans h1.exitStatus⟩

/-- Wrapping `zeroChunk_runs` as a `ZeroRun` preserving all registers. -/
private theorem zeroChunk_zeroRun (width : Flat.Width) (base count : Nat) {state : MachState}
    (ready : ZeroBaseReady base 0 (width.bytes * count) state) :
    ∃ mem, ZeroRun (zeroChunk width count) base (width.bytes * count) state { state with mem } := by
  obtain ⟨mem, run, zm⟩ := zeroChunk_runs width base count ready
  exact ⟨mem, run, fun _ _ _ => rfl, zm, rfl, rfl⟩

/-- Stepping `x16` forward by `bytes` through `x17` adds `bytes` to `x16` and keeps memory,
events, exit status, and every register other than `x16` and `x17`. -/
private theorem stepBase_runs {state : MachState} {base : Nat} (bytes : Nat)
    (held : state.regs .x16 = some (BitVec.ofNat 64 base)) :
    ∃ next,
      ZeroRun (stepBase bytes) base 0 state next ∧
        next.regs .x16 = some (BitVec.ofNat 64 (base + bytes)) := by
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
    ⟨_,
      ⟨both.1, fun r h16 h17 => both.2.regs r (by simp [h16, h17]), ZeroMem.refl state.mem base,
        both.2.world, both.2.exitStatus⟩,
      by simp [MachState.setReg]⟩

/-- Clearing full chunks of 4096 eight-byte words from `x16` clears `32768 * chunks` bytes from
`base` and leaves `x16` at `base + 32768 * chunks`, keeping every register other than `x16` and
`x17`, memory regions, events, and exit status. -/
private theorem zeroChunks_runs (base chunks : Nat) {state : MachState}
    (ready : ZeroBaseReady base 0 (32768 * chunks) state) :
    ∃ next,
      ZeroRun
          ((List.range chunks).flatMap fun _ =>
            zeroChunk .w8 zeroChunkWords ++ stepBase (8 * zeroChunkWords))
          base (32768 * chunks) state next ∧
        next.regs .x16 = some (BitVec.ofNat 64 (base + 32768 * chunks)) := by
  let loop : ZeroLoop MachState :=
    { memOf := MachState.mem
      start := state
      base := base
      stride := 32768
      limit := 2 ^ 64
      Rel := fun iter cur =>
        ZeroRun
            ((List.range iter).flatMap fun _ =>
              zeroChunk .w8 zeroChunkWords ++ stepBase (8 * zeroChunkWords))
            base (32768 * iter) state cur ∧
          cur.regs .x16 = some (BitVec.ofNat 64 (base + 32768 * iter))
      rel_zero := ⟨⟨.nil _, fun _ _ _ => rfl, ZeroMem.refl _ _, rfl, rfl⟩, ready.held⟩
      step := fun iter mid hMid _ hFits hWr => by
        obtain ⟨midRun, midX16⟩ := hMid
        have chunk32 : Flat.Width.w8.bytes * zeroChunkWords = 32768 := rfl
        obtain ⟨memChunk, chunkRun⟩ :=
          zeroChunk_zeroRun .w8 (base + 32768 * iter) zeroChunkWords (state := mid)
            ⟨midX16, (midRun.regs .x0 (by decide) (by decide)).trans ready.zero, by
              simpa [chunk32] using hFits, by simpa [chunk32] using hWr⟩
        obtain ⟨next, stepRun, stepX16⟩ :=
          stepBase_runs (state := { mid with mem := memChunk }) (8 * zeroChunkWords) midX16
        have hChunk :
          ZeroRun (zeroChunk .w8 zeroChunkWords ++ stepBase (8 * zeroChunkWords))
            (base + 32768 * iter) 32768 mid next := by
          have h1 :
            ZeroRun (zeroChunk .w8 zeroChunkWords) (base + 32768 * iter) 32768 mid
              { mid with mem := memChunk } := by
            simpa [chunk32] using chunkRun
          have h2 :
            ZeroRun (stepBase (8 * zeroChunkWords)) (base + 32768 * iter + 32768) 0
              { mid with mem := memChunk } next :=
            ⟨stepRun.run, stepRun.regs, zeroMem_retarget stepRun.zeroMem, stepRun.world,
              stepRun.exitStatus⟩
          simpa using h1.append h2
        have hZm : ZeroMem mid.mem next.mem (base + 32768 * iter) 32768 := hChunk.zeroMem
        refine ⟨next, ⟨?_, ?_⟩, hZm⟩
        · simpa only [List.range_succ, List.flatMap_append, List.flatMap_singleton,
            Nat.mul_succ] using midRun.append hChunk
        · simpa [show 8 * zeroChunkWords = 32768 from rfl,
            show base + 32768 * iter + 32768 = base + 32768 * (iter + 1) by omega] using stepX16 }
  exact
    (loop.run chunks (by simpa using ready.fits) (by simpa using ready.writable)).imp fun _ h => h.1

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

/-- Straight-line register-zeroing specification for AArch64 `movz r, 0`. -/
private abbrev zeroRegsSpec : ZeroRegsSpec target where
  zeroInstr r := .movz r 0 0
  setZero state r := state.setReg r 0
  step_straight state r hne :=
    straight_single rfl (by simp [execBasic, MachState.setReg])
      (by simp [MachState.setReg, Ne.symm hne])
  regs_setZero state r other := by simp [MachState.setReg]
  mem_setZero _ _ := rfl
  undef_setZero _ _ := rfl
  world_setZero _ _ := rfl
  exitStatus_setZero _ _ := rfl

/-- Moves of zero into registers other than `sp` run straight and set those registers. -/
public theorem zeroRegs_runs (regs : List Reg) (state : MachState) (notSp : .sp ∉ regs) :
    ∃ regs',
      target.Straight (regs.map fun r => .movz r 0 0) state { state with regs := regs' } ∧
        ∀ r, regs' r = if r ∈ regs then some 0 else state.regs r := by
  have out := zeroRegsSpec.run regs state notSp
  have hshape :
    regs.foldl zeroRegsSpec.setZero state =
      { state with regs := (regs.foldl zeroRegsSpec.setZero state).regs } :=
    zeroRegsSpec.foldl_inv (inv := fun s => s = { state with regs := s.regs })
      (fun s r hs => by
        rw [hs]
        rfl)
      regs state rfl
  exact
    ⟨(regs.foldl zeroRegsSpec.setZero state).regs, by simpa only [← hshape] using out.straight,
      out.regs⟩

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

/-- The word-clearing prefix of `zeroRoot` clears `8 * (rootBytes / 8)` bytes starting at
`rootAddr`. -/
private theorem zeroRoot_words_runs {rootAddr rootBytes : Nat} {state : MachState}
    (sp : state.regs .sp = some (BitVec.ofNat 64 rootAddr))
    (ready : ZeroBaseReady rootAddr 0 rootBytes (state.setReg .x16 (BitVec.ofNat 64 rootAddr))) :
    ∃ s3,
      ZeroRun
          ([.addImm .x16 .sp 0] ++
            ((List.range (rootBytes / 8 / zeroChunkWords)).flatMap fun _ =>
              zeroChunk .w8 zeroChunkWords ++ stepBase (8 * zeroChunkWords)) ++
            zeroChunk .w8 (rootBytes / 8 % zeroChunkWords))
          rootAddr (8 * (rootBytes / 8)) state s3 ∧
        s3.regs .x16 =
          some (BitVec.ofNat 64 (rootAddr + 32768 * (rootBytes / 8 / zeroChunkWords))) := by
  let words := rootBytes / 8
  let chunks := words / zeroChunkWords
  let remWords := words % zeroChunkWords
  have splitWords : 32768 * chunks + 8 * remWords = 8 * words := by
    simp only [chunks, remWords, zeroChunkWords]
    omega
  have w8 : Flat.Width.w8.bytes = 8 := rfl
  let s1 : MachState := state.setReg .x16 (BitVec.ofNat 64 rootAddr)
  have r1 : ZeroRun [.addImm .x16 .sp 0] rootAddr 0 state s1 :=
    ⟨straight_single rfl
        (by
          simp [execBasic, sp, s1]
          rfl)
        (by simp [s1, MachState.setReg]),
      fun r h16 _ => by simp [s1, MachState.setReg, h16], ZeroMem.refl _ _, rfl, rfl⟩
  have hfits := ready.fits
  obtain ⟨s2, s2Run, s2X16⟩ :=
    zeroChunks_runs rootAddr chunks (state := s1)
      ⟨ready.held, ready.zero, by omega,
        SelTarget.writable_sub ready.writable (Nat.le_refl _) (by omega)⟩
  obtain ⟨mem3, r3⟩ :=
    zeroChunk_zeroRun .w8 (rootAddr + 32768 * chunks) remWords (state := s2)
      ⟨s2X16, (s2Run.regs .x0 (by decide) (by decide)).trans ready.zero, by
        rw [w8]
        omega, by
        rw [w8]
        simpa using s2Run.zeroMem.writable ready.writable (by omega) (by omega)⟩
  have h12 :
    ZeroRun
      ([.addImm .x16 .sp 0] ++
        (List.range chunks).flatMap fun _ =>
          zeroChunk .w8 zeroChunkWords ++ stepBase (8 * zeroChunkWords))
      rootAddr (32768 * chunks) state s2 := by
    simpa only [Nat.add_zero, Nat.zero_add] using r1.append s2Run
  refine ⟨{ s2 with mem := mem3 }, ?_, s2X16⟩
  rw [← splitWords]
  exact h12.append (by simpa [w8] using r3)

/-- Clearing the root with `zeroRoot` writes zero to `[rootAddr, rootAddr + rootBytes)` and keeps
`sp`, memory regions, events, exit status, and every register other than `x16` and `x17`. -/
private theorem zeroRoot_runs {rootAddr rootBytes : Nat} {state : MachState}
    (sp : state.regs .sp = some (BitVec.ofNat 64 rootAddr))
    (ready : ZeroBaseReady rootAddr 0 rootBytes (state.setReg .x16 (BitVec.ofNat 64 rootAddr))) :
    ∃ next, ZeroRun (zeroRoot rootBytes) rootAddr rootBytes state next := by
  obtain ⟨s3, wordsRun, wordsX16⟩ := zeroRoot_words_runs sp ready
  by_cases tail : rootBytes % 8 = 0
  · exact
      ⟨s3, by
        simpa only [zeroRoot, tail, ↓reduceIte, List.append_nil,
          show 8 * (rootBytes / 8) = rootBytes by omega] using wordsRun⟩
  · let words := rootBytes / 8
    let chunks := words / zeroChunkWords
    let remWords := words % zeroChunkWords
    have splitWords : 32768 * chunks + 8 * remWords = 8 * words := by
      simp only [chunks, remWords, zeroChunkWords]
      omega
    have w1 : Flat.Width.w1.bytes = 1 := rfl
    have hfits := ready.fits
    obtain ⟨s4, s4Run, s4X16⟩ := stepBase_runs (state := s3) (8 * remWords) wordsX16
    have tailHeld : s4.regs .x16 = some (BitVec.ofNat 64 (rootAddr + 8 * words)) := by
      have heq : rootAddr + 32768 * chunks + 8 * remWords = rootAddr + 8 * words := by omega
      rwa [heq] at s4X16
    have h34 :
      ZeroRun
        ([.addImm .x16 .sp 0] ++
          ((List.range chunks).flatMap fun _ =>
            zeroChunk .w8 zeroChunkWords ++ stepBase (8 * zeroChunkWords)) ++
          zeroChunk .w8 remWords ++
          stepBase (8 * remWords))
        rootAddr (8 * words) state s4 := by
      have hStep : ZeroRun (stepBase (8 * remWords)) (rootAddr + 8 * words) 0 s3 s4 :=
        ⟨s4Run.run, s4Run.regs, zeroMem_retarget s4Run.zeroMem, s4Run.world, s4Run.exitStatus⟩
      simpa only [Nat.add_zero] using wordsRun.append hStep
    obtain ⟨mem5, r5⟩ :=
      zeroChunk_zeroRun .w1 (rootAddr + 8 * words) (rootBytes % 8) (state := s4)
        ⟨tailHeld,
          (h34.regs .x0 (by decide) (by decide)).trans
            (by simpa [MachState.setReg] using ready.zero),
          by
          rw [w1]
          omega, by
          rw [w1]
          simpa using h34.zeroMem.writable ready.writable (by omega) (by omega)⟩
    have hAll := h34.append (by simpa [w1] using r5)
    rw [show 8 * words + rootBytes % 8 = rootBytes by omega] at hAll
    refine ⟨{ s4 with mem := mem5 }, ?_⟩
    simpa only [zeroRoot, words, chunks, remWords, tail, Bool.false_eq_true, ↓reduceIte,
      List.append_assoc] using hAll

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

/-- A state with `sp` equal to `BitVec.ofNat 64 addr` in `[lo, hi]` with `hi < 2 ^ 63` satisfies
`SpIn lo hi`. -/
private theorem spIn_ofNat {lo hi addr : Nat} {st : MachState}
    (held : st.regs .sp = some (BitVec.ofNat 64 addr)) (hLo : lo ≤ addr) (hHiLo : addr ≤ hi)
    (hHi : hi < 2 ^ 63) : target.SpIn lo hi st := by
  have hNat := SelTarget.ofNat_toNat_of_lt (wordBits := 64) (n := addr) (by omega)
  refine ⟨_, held, ?_, ?_⟩
  · rw [hNat]
    exact hLo
  · rw [hNat]
    exact hHiLo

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
      entered) enterOut.sp
      ⟨by simp [MachState.setReg], by
        simpa [MachState.setReg] using
          (enterOut.regs .x0 (by decide) (by decide) (by decide)).trans (zeroed .x0 (by decide)),
        by omega, by simpa [MachState.setReg] using rootWritable⟩
  have storedSp : storedState.regs .sp = some (BitVec.ofNat 64 (top - reactorStack rootBytes)) :=
    zeroOut.run.sp.trans enterOut.sp
  let final : MachState := storedState.setReg .x0 (BitVec.ofNat 64 (top - reactorStack rootBytes))
  have addRun :
    target.RunsIn (top - reactorStack rootBytes) top [.addImm .x0 .sp 0] storedState final :=
    (straight_single rfl
          (by
            simp [execBasic, final, storedSp]
            rfl)
          (by simp [final, MachState.setReg])).runsIn
      (spIn_ofNat storedSp (Nat.le_refl _) (by omega) hbelow)
  have hProRun :
    target.RunsIn (top - reactorStack rootBytes) top (prologue rootBytes) start final := by
    rw [show
        prologue rootBytes =
          zeroedRegs.map (fun r => .movz r 0 0) ++
            ((pushRecord ++ moveSp true (roundUp16 rootBytes)) ++
              (zeroRoot rootBytes ++ [.addImm .x0 .sp 0]))
        from by simp [prologue]]
    exact
      (zrun.runsIn (spIn_ofNat ready.sp (by omega) (Nat.le_refl _) hbelow)).append
        (enterOut.run.append
          ((zeroOut.run.runsIn (spIn_ofNat enterOut.sp (Nat.le_refl _) (by omega) hbelow)).append
            addRun))
  exact
    ⟨final, hProRun, zeroOut.exitStatus.trans enterOut.exitStatus, by
      simp [final, MachState.setReg, storedSp], by simp [final, MachState.setReg],
      prologue_keptRegs zeroed enterOut zeroOut.regs, zeroOut.world.trans enterOut.world,
      zeroOut.zeroMem.regions.trans enterOut.regions, zeroOut.zeroMem.readBytes⟩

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
  have noLbl : ∀ instr ∈ prologue stub.rootBytes, target.ctl instr ≠ .label 0 := fun instr hi h =>
    by
    cases instr <;> simp [target] at h
    subst h
    exact prologue_noLabel stub.rootBytes _ hi
  have htail :
    target.labelIndex [.bl stub.init, .label 0, .addImm .x0 .sp 0, .bl stub.step, .b 0] 0 =
      some 1 := by
    rw [labelIndex_cons_ne (by simp [target]), labelIndex_cons_eq rfl]
    rfl
  rw [reactorInstrs_eq]
  simpa only [List.append_nil] using
    SelTarget.labelIndex_append (t := target) (after := []) noLbl htail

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

end ReactorCode

end Millipede.Link

namespace Millipede.A64

open Millipede.Link
open Millipede.Backend
open Millipede.Backend.ReactorMem

/-- The address of the reactor's loop, the label after the call of `init`. -/
public def loopAddr {run : HeadlineRun} (code : ReactorCode link run) : BitVec 64 :=
  SelTarget.codeAddr code.placement code.asm ((prologue run.rootBytes).length + 1)

/-- The address `step` returns to, the jump back to the loop. -/
public def stepRet {run : HeadlineRun} (code : ReactorCode link run) : BitVec 64 :=
  SelTarget.codeAddr code.placement code.asm ((prologue run.rootBytes).length + 4)

/-- The reactor's frame holds the root. -/
private theorem frameHoldsRoot (rootBytes : Nat) : rootBytes ≤ reactorStack rootBytes := by
  show rootBytes ≤ 16 + roundUp16 rootBytes
  simp only [roundUp16]
  omega

/-- Executing `add x0, sp, #0` in a reactor frame loads `rootAddr` into `x0`. -/
private theorem a64_argMoveStep {run : HeadlineRun} {code : ReactorCode link run}
    {state : MachState} (frame : code.InFrame state) :
    ∃ mid, ArgMoveOut code .x0 (.addImm .x0 .sp 0) state mid := by
  have sp : state.regs .sp = some (BitVec.ofNat 64 (run.rootAddr link)) := frame.sp
  let moved : MachState := state.setReg .x0 (BitVec.ofNat 64 (run.rootAddr link))
  refine
    ⟨moved, by simp [target, execBasic, moved, MachState.setReg, sp], ?_, by
      simp [moved, MachState.setReg], rfl, rfl⟩
  refine
    ⟨frame.running, by simp [moved, MachState.setReg, sp], fun r member => ?_, frame.stack, fun _ =>
      rfl, frame.code⟩
  have hne := (by decide : ∀ r ∈ target.keptRegs, r ≠ .x0) r member
  simp only [moved, MachState.setReg, hne, ↓reduceIte]
  exact frame.kept r member

/-- Running the AArch64 reactor prologue from `startState run.loaded` satisfies `PrologueRunSpec`. -/
private theorem a64_prologueRuns {run : HeadlineRun} (code : ReactorCode link run)
    (hLoaded : Loader.StackPlaced 0 run.config run.loaded link.stackMaxTop) :
    ∃ final,
      PrologueRunSpec (L := link) run (prologue (run.rootBytes link.width)) .x0 true final := by
  have info := StackInfo.ofPlaced hLoaded
  have hbelow : run.config.stackTop ≤ 2 ^ 47 := info.below
  have hsized := info.sized
  have fits : reactorStack run.rootBytes + code.init.need ≤ run.config.stackSize :=
    code.initCode.fits
  have hstack := startStack_writable hsized info.writable
  obtain ⟨final, whole⟩ :=
    prologue_runsIn (rootBytes := run.rootBytes) (top := run.config.stackTop) (stackLow :=
      run.stackLow) (start := startState run.loaded)
      { sp := by simp [startState, info.pointer]
        aligned := info.topAligned
        below := by omega
        frame := by
          simp only [HeadlineRun.stackLow]
          omega
        stack := hstack }
  exact
    ⟨final, whole.run, whole.exitStatus, whole.sp, whole.kept, whole.regions, fun _ => rfl,
      whole.world, whole.rootZero, fun _ => whole.x0⟩

/-- The loop label takes zero bytes, so `loopPc` and `loopPc + 1` share one address. -/
private theorem a64_labelAddrEq {run : HeadlineRun} (code : ReactorCode link run) :
    SelTarget.codeAddr code.placement code.asm
        ((prologue (run.rootBytes link.width)).length + 0 + 1) link.wordBits =
      SelTarget.codeAddr code.placement code.asm
        ((prologue (run.rootBytes link.width)).length + 0 + 2) link.wordBits := by
  have labelAt :
    (reactorInstrs run.stub)[(prologue run.rootBytes).length + 1]? = some (.label 0) := by
    rw [reactorInstrs_eq, List.getElem?_append_right (by simp)]
    simp
  have h :=
    FixedAsm.codeAddr_succ ⟨_, _, (placedFixed (code.placed code.codeIn)).assembled⟩ ⟨_, _, labelAt⟩
      code.placement
  simp only [fixedAsm] at h
  exact (by simpa using h.symm)

/-- One step from the AArch64 loop back-branch returns to the loop label address. -/
private theorem a64_loopBack {run : HeadlineRun} (code : ReactorCode link run) (state : MachState)
    (frame : code.InFrame state)
    (atRet :
      link.pc state =
        SelTarget.codeAddr code.placement code.asm
          ((prologue (run.rootBytes link.width)).length + 0 + 4) link.wordBits) :
    link.RunsToIn (run.env link) state
      (link.withPc state
        (SelTarget.codeAddr code.placement code.asm
          ((prologue (run.rootBytes link.width)).length + 0 + 1) link.wordBits))
      1 :=
  codeStep (code := ⟨run.env link, code.placement, reactorInstrs run.stub, code.asm⟩) (next :=
    ⟨(prologue run.rootBytes).length + 1, state⟩) ⟨code.placed frame.code, frame.running, atRet⟩
    (by
      have jumpAt :
        (reactorInstrs run.stub)[(prologue run.rootBytes).length + 4]? = some (.b 0) := by
        rw [reactorInstrs_eq, List.getElem?_append_right (by simp)]
        simp
      simp [SelTarget.stepCode, jumpAt, target, labelIndex_loop])

/-- Shared `ReactorRunSpec` for Linux AArch64. -/
private def reactorRunSpec : ReactorRunSpec link where
  laws := laws
  patterns := patterns
  oneStep := oneStep
  facts := link_facts
  isElfLinux := ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩
  frameHoldsRoot := frameHoldsRoot
  stubStack_mod16 rootBytes := by
    show (16 + roundUp16 rootBytes) % 16 = 0
    simp only [roundUp16]
    omega
  retBytes_le := by decide
  argReg := .x0
  argReg_at0 := rfl
  startRunning _ := rfl
  startWorld _ := rfl
  startSp loaded := by simp [startState]
  startPc _ := rfl
  startMem _ := rfl
  initPreloaded := true
  prefixInstrs := prologue
  argMoveInstr := .addImm .x0 .sp 0
  labelInstr := .label 0
  jumpInstr := .b 0
  argMovePlain := rfl
  reactorInstrsEq stub := by
    show reactorInstrs stub = _
    rw [reactorInstrs_eq]
    simp only [↓reduceIte, List.append_nil]
    rfl
  argMoveStep := a64_argMoveStep
  prologueRuns _ code _ hLoaded := a64_prologueRuns code hLoaded
  initStepsLe rootBytes := by
    show (prologue rootBytes).length + 1 ≤ (reactorSteps rootBytes).1
    simp only [reactorSteps, prologue, pushRecord, zeroRoot_length, zeroedRegs, List.length_append,
      List.length_map, List.length_cons, List.length_nil]
    omega
  stepStepsLe _ := Nat.le_refl 3
  labelAddrEq := a64_labelAddrEq
  loopBack := a64_loopBack

/-- AArch64 runs its own reactor from the initial loader state through `init` and the `step`
loop. -/
public def reactorRun : ReactorRun link :=
  reactorRunSpec.toReactorRun

/-- The reactor's prologue and call of `init` enter `init` with zeroed root bytes and the stack
pointer staying within the reactor's frame. -/
public theorem initEnters {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) (reaches : code.CallReaches code.init) :
    InitEnters code (loopAddr code) := by
  have h := reactorRun.initEnters assumptions code reaches
  rw [reactorRun, ReactorRunSpec.toReactorRun_loopAddr] at h
  simpa [reactorRunSpec, ReactorRunSpec.loopPc, ReactorRunSpec.initCallPc, loopAddr] using h

/-- The reactor's call of `step` reloads `x0` from `sp` and enters `step` with the jump back to
the loop as its return address. -/
public theorem stepEnters {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) (reaches : code.CallReaches code.step) :
    StepEnters code (loopAddr code) (stepRet code) 1 := by
  have h := reactorRun.stepEnters assumptions code reaches
  rw [reactorRun, ReactorRunSpec.toReactorRun_loopAddr, ReactorRunSpec.toReactorRun_stepRet,
    ReactorRunSpec.toReactorRun_tailSteps] at h
  simpa [reactorRunSpec, ReactorRunSpec.loopPc, ReactorRunSpec.stepRetPc, ReactorRunSpec.initCallPc,
    loopAddr, stepRet] using h

/-- When `step` returns to the branch at `stepRet`, one step jumps back to the loop's label. -/
public theorem stepReturns {run : HeadlineRun} (assumptions : run.Assumptions link.target)
    (code : ReactorCode link run) : StepReturns code (stepRet code) (loopAddr code) 1 := by
  have h := reactorRun.stepReturns assumptions code
  rw [reactorRun, ReactorRunSpec.toReactorRun_loopAddr, ReactorRunSpec.toReactorRun_stepRet,
    ReactorRunSpec.toReactorRun_tailSteps] at h
  simpa [reactorRunSpec, ReactorRunSpec.loopPc, ReactorRunSpec.stepRetPc, ReactorRunSpec.initCallPc,
    loopAddr, stepRet] using h

/-- The loader starts the machine with the process running, no events, and `sp` at the top of the
stack. -/
public theorem start {run : HeadlineRun} (assumptions : run.Assumptions link.target) :
    StartOk link run :=
  reactorRun.start assumptions

end Millipede.A64

namespace Millipede.Link.Compose

/-- The headline theorem of AArch64 Linux instantiates `Compose.link_headline` with `A64.link_facts`
and `A64.reactorRun`. -/
public theorem a64_headline : Headline.Statement A64.linux :=
  Compose.link_headline A64.link_facts
    (fun h =>
      reactorSim A64.link_facts A64.reactorRun h ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩)
    ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The machine's call of C on AArch64 matches Core's extern call via `Backend.MachEnv.cEntryAt`. -/
public theorem a64_ccall : Pending.CCall.Statement A64.link :=
  Pending.CCall.of_table Backend.MachEnv.cEntryAt (fun _env _addr _sym _sig made => made)
    (fun _env _addr => rfl)

end Millipede.Link.Compose
