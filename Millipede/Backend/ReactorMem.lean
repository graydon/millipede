module

public import Millipede.Backend.SelRuns
public import Millipede.Backend.SelCount
public import Millipede.Object.Loader
public import Millipede.Link.ReactorCall

/-!
# Shared reactor memory, zero-store loop, and stub-run proofs

This module factors the memory, stack-placement, register-zeroing, inductive zero-store loop, and
reactor-stub execution proofs shared across the AArch64, RISC-V, and x86-64 reactor run proofs.

## Theorem map

- `writable_of_regions`, `straight_single`, `startStack_writable`, `labelIndex_cons_eq`, and
  `labelIndex_cons_ne` provide target-independent interval, writability, and single-step helpers.
- `StackInfo` and `StackInfo.ofPlaced` unpack `Loader.StackPlaced` into named projections.
- `ZeroMem` and `ZeroUndef` capture zeroed byte and definedness intervals with `refl`, `append`,
  `of_writeNat`, `readBytes`, and `writable` combinators.
- `ZeroLoop` and `ZeroLoop.run` prove inductive fixed-stride memory-zeroing loops once for all
  targets.
- `ZeroRegsSpec` and `ZeroRegsSpec.run` prove straight-line register-zeroing loops once for all
  targets.
- `StubCore` provides `prologueMachine`, `initEnters_call`, `initEnters_move`, `stepEnters_move`,
  and `stepReturns_of` to construct `Link.ReactorRun` across all Linux targets.
-/

namespace Millipede.Backend.ReactorMem

open Millipede.Backend

/-- Adjacent constant-value interval overrides collapse into a single interval override. -/
private theorem ite_split {α : Type} {val : α} {base : Nat → α} {lo mid hi addr : Nat}
    (hlo : lo ≤ mid) (hhi : mid ≤ hi) :
    (if mid ≤ addr ∧ addr < hi then val else if lo ≤ addr ∧ addr < mid then val else base addr) =
      if lo ≤ addr ∧ addr < hi then val else base addr := by
  split <;> (try split) <;> (try split) <;>
    first
    | rfl
    | omega

/-- Reading bytes from a zeroed address range yields `List.replicate len 0`. -/
private theorem readBytes_zero_of {mem : Memory} {base len : Nat}
    (allZero : ∀ addr, base ≤ addr → addr < base + len → mem.bytes addr = 0) :
    mem.readBytes base len = List.replicate len 0 := by
  refine List.ext_getElem (by simp [Memory.readBytes]) fun idx hlt _ => ?_
  simp only [Memory.readBytes, List.getElem_map, List.getElem_range, List.getElem_replicate]
  refine allZero _ (by omega) ?_
  simp only [Memory.readBytes, List.length_map, List.length_range] at hlt
  omega

/-- Writability transfers to any subrange across memory states with the same region layout. -/
public theorem writable_of_regions {mem mem' : Memory} (regions : mem'.regions = mem.regions)
    {low size addr count : Nat} (writable : mem.writable low size = true) (hlo : low ≤ addr)
    (hhi : addr + count ≤ low + size) : mem'.writable addr count = true := by
  rw [(SelTarget.access_of_regions regions _ _).2]
  exact SelTarget.writable_sub writable hlo hhi

/-- A single plain instruction that preserves `sp` forms a one-instruction `Straight` run. -/
public theorem straight_single {t : SelTarget} {instr : t.Instr} {state next : t.State}
    (plain : t.ctl instr = .plain) (ran : t.exec state instr = some next)
    (spKept : t.regs next t.sp = t.regs state t.sp) : t.Straight [instr] state next :=
  SelTarget.Straight.cons (t := t) instr [] state next next plain ran spKept (.nil _)

/-- A writable stack region `[top - size, top)` is writable over `[top - size, top - (top - size))`
when `size ≤ top`. -/
public theorem startStack_writable {mem : Memory} {top size : Nat} (hsized : size ≤ top)
    (hwritable : mem.writable (top - size) size = true) :
    mem.writable (top - size) (top - (top - size)) = true := by
  rwa [show top - (top - size) = size by omega]

/-- `labelIndex` returns `some 0` when the head instruction is `.label l`. -/
public theorem labelIndex_cons_eq {t : SelTarget} {instr : t.Instr} {rest : List t.Instr} {l : Nat}
    (h : t.ctl instr = .label l) : t.labelIndex (instr :: rest) l = some 0 := by
  simp [SelTarget.labelIndex, List.findIdx?_cons, h]

/-- `labelIndex` shifts by one past a head instruction whose control is not `.label l`. -/
public theorem labelIndex_cons_ne {t : SelTarget} {instr : t.Instr} {rest : List t.Instr} {l : Nat}
    (h : t.ctl instr ≠ .label l) :
    t.labelIndex (instr :: rest) l = (t.labelIndex rest l).map (· + 1) := by
  rw [SelTarget.labelIndex, SelTarget.labelIndex, List.findIdx?_cons]
  cases hctl : t.ctl instr with
  | label
    l' =>
    have hne : l' ≠ l := by
      rintro rfl
      exact h hctl
    simp [hne]
  | _ => rfl

/-- Proof-only view of `Loader.StackPlaced` with named projections for stack alignment, bounds,
initial stack pointer, and writability. -/
public structure StackInfo (residue : Nat) (config : Loader.LoadConfig) (loaded : Loader.Loaded)
    (maxTop : Nat := 2 ^ 47) : Prop where
  /-- the top of the stack has residue `residue` modulo 16 -/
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

/-- Unpacks `Loader.StackPlaced` into a named `StackInfo` record. -/
public theorem StackInfo.ofPlaced {residue : Nat} {config : Loader.LoadConfig}
    {loaded : Loader.Loaded} {maxTop : Nat}
    (placed : Loader.StackPlaced residue config loaded maxTop) :
    StackInfo residue config loaded maxTop := by
  unfold Loader.StackPlaced at placed
  constructor <;> simp_all

/-! ## Zeroed byte and definedness intervals -/

/-- Proof-only evidence that `mem` preserves the regions of `mem0`, zeroes every byte in
`[base, base + len)`, and leaves all other bytes unchanged. -/
public structure ZeroMem (mem0 mem : Memory) (base len : Nat) : Prop where
  /-- memory regions are unchanged -/
  regions : mem.regions = mem0.regions
  /-- bytes inside `[base, base + len)` are zero and all other bytes agree with `mem0` -/
  bytes : ∀ addr, mem.bytes addr = if base ≤ addr ∧ addr < base + len then 0 else mem0.bytes addr

/-- An empty zeroed interval holds reflexively on any memory state. -/
public theorem ZeroMem.refl (mem : Memory) (base : Nat) : ZeroMem mem mem base 0 where
  regions := rfl
  bytes addr := by
    rw [Nat.add_zero]
    split <;>
      first
      | omega
      | rfl

/-- Writing `0` of width `width` at `addr` via `writeNat` zeroes `[addr, addr + width)`. -/
public theorem ZeroMem.of_writeNat (mem : Memory) (addr width : Nat) :
    ZeroMem mem (mem.writeNat addr width 0) addr width
    where
  regions := rfl
  bytes addr' := by
    rw [SelTarget.writeNat_bytes]
    simp only [Nat.zero_div, show UInt8.ofNat 0 = 0 from rfl]

/-- Two adjacent `ZeroMem` ranges compose into one covering their combined length. -/
public theorem ZeroMem.append {mem0 mem1 mem2 : Memory} {base len1 len2 : Nat}
    (first : ZeroMem mem0 mem1 base len1) (second : ZeroMem mem1 mem2 (base + len1) len2) :
    ZeroMem mem0 mem2 base (len1 + len2)
    where
  regions := second.regions.trans first.regions
  bytes addr := by
    rw [second.bytes, first.bytes, Nat.add_assoc]
    exact ite_split (Nat.le_add_right base len1) (by omega)

/-- Reading the zeroed interval of a `ZeroMem` proof returns `List.replicate len 0`. -/
public theorem ZeroMem.readBytes {mem0 mem : Memory} {base len : Nat}
    (zm : ZeroMem mem0 mem base len) : mem.readBytes base len = List.replicate len 0 :=
  readBytes_zero_of fun addr hlo hhi => by
    rw [zm.bytes]
    have hmem : base ≤ addr ∧ addr < base + len := ⟨hlo, hhi⟩
    simp [hmem]

/-- Writability transfers across a `ZeroMem` update onto any subrange. -/
public theorem ZeroMem.writable {mem0 mem : Memory} {base len low size addr count : Nat}
    (zm : ZeroMem mem0 mem base len) (hwritable : mem0.writable low size = true) (hlo : low ≤ addr)
    (hhi : addr + count ≤ low + size) : mem.writable addr count = true :=
  writable_of_regions zm.regions hwritable hlo hhi

/-- Proof-only evidence that `undef` clears undefinedness marks inside `[base, base + len)` and
preserves all other marks from `undef0`. -/
public structure ZeroUndef (undef0 undef : Nat → Bool) (base len : Nat) : Prop where
  /-- marks inside `[base, base + len)` are `false` and all other marks agree with `undef0` -/
  at_ : ∀ addr, undef addr = if base ≤ addr ∧ addr < base + len then false else undef0 addr

/-- An empty definedness update holds reflexively. -/
public theorem ZeroUndef.refl (undef : Nat → Bool) (base : Nat) : ZeroUndef undef undef base 0 where
  at_ addr := by
    rw [Nat.add_zero]
    split <;>
      first
      | omega
      | rfl

/-- Two adjacent `ZeroUndef` updates compose into one covering their combined length. -/
public theorem ZeroUndef.append {undef0 undef1 undef2 : Nat → Bool} {base len1 len2 : Nat}
    (first : ZeroUndef undef0 undef1 base len1)
    (second : ZeroUndef undef1 undef2 (base + len1) len2) :
    ZeroUndef undef0 undef2 base (len1 + len2)
    where
  at_ addr := by
    rw [second.at_, first.at_, Nat.add_assoc]
    exact ite_split (Nat.le_add_right base len1) (by omega)

/-! ## Inductive fixed-stride zeroing loop -/

/-- Specification of an inductive loop that zeroes `stride` bytes per iteration starting at `base`
while maintaining a target-specific relation `Rel`. This is a mix of data parameters and proof-only
step obligations. -/
public structure ZeroLoop (S : Type) where
  /-- extracts machine memory from loop state -/
  memOf : S → Memory
  /-- starting loop state before iteration zero -/
  start : S
  /-- starting byte address of the zeroed region -/
  base : Nat
  /-- number of bytes zeroed on each iteration -/
  stride : Nat
  /-- exclusive upper bound on zeroed addresses -/
  limit : Nat
  /-- loop invariant holding after `iter` iterations -/
  Rel : Nat → S → Prop
  /-- invariant holds before the first iteration -/
  rel_zero : Rel 0 start
  /-- one iteration zeroes `[base + stride * iter, base + stride * iter + stride)` and advances
  `Rel` -/
  step :
    ∀ iter state,
      Rel iter state →
        ZeroMem (memOf start) (memOf state) base (stride * iter) →
        base + stride * iter + stride < limit →
        (memOf state).writable (base + stride * iter) stride = true →
        ∃ next,
          Rel (iter + 1) next ∧ ZeroMem (memOf state) (memOf next) (base + stride * iter) stride

/-- Running a `ZeroLoop` for `count` iterations zeroes `[loop.base, loop.base + loop.stride * count)`
and preserves `loop.Rel count`. -/
public theorem ZeroLoop.run {S : Type} (loop : ZeroLoop S) :
    ∀ count,
      loop.base + loop.stride * count < loop.limit →
        (loop.memOf loop.start).writable loop.base (loop.stride * count) = true →
        ∃ final,
          loop.Rel count final ∧
            ZeroMem (loop.memOf loop.start) (loop.memOf final) loop.base (loop.stride * count)
  | 0, _, _ => ⟨loop.start, loop.rel_zero, ZeroMem.refl _ _⟩
  | count + 1, fits, writable => by
    have hmul : loop.stride * (count + 1) = loop.stride * count + loop.stride := Nat.mul_succ _ _
    have fitsPrev : loop.base + loop.stride * count < loop.limit := by omega
    have wrPrev : (loop.memOf loop.start).writable loop.base (loop.stride * count) = true :=
      SelTarget.writable_sub writable (Nat.le_refl _) (by omega)
    obtain ⟨mid, hRelMid, hZmMid⟩ := loop.run count fitsPrev wrPrev
    have wrStep : (loop.memOf mid).writable (loop.base + loop.stride * count) loop.stride = true :=
      hZmMid.writable writable (Nat.le_add_right _ _) (by omega)
    obtain ⟨next, hRelNext, hZmStep⟩ := loop.step count mid hRelMid hZmMid (by omega) wrStep
    refine ⟨next, hRelNext, ?_⟩
    rw [hmul]
    exact hZmMid.append hZmStep

/-! ## Straight-line register zeroing loop -/

/-- Specification of a straight-line loop that zeroes each register in a list without touching `sp`.
This is a mix of data functions and proof-only step facts. -/
public structure ZeroRegsSpec (t : SelTarget) where
  /-- instruction that sets register `reg` to zero -/
  zeroInstr : t.Reg → t.Instr
  /-- state transformer setting register `reg` to zero -/
  setZero : t.State → t.Reg → t.State
  /-- `zeroInstr reg` runs straight from `state` to `setZero state reg` when `reg ≠ t.sp` -/
  step_straight : ∀ state reg, reg ≠ t.sp → t.Straight [zeroInstr reg] state (setZero state reg)
  /-- `setZero state reg` writes `some 0` to `reg` and leaves all other registers unchanged -/
  regs_setZero :
    ∀ state reg other,
      t.regs (setZero state reg) other = if other = reg then some 0 else t.regs state other
  /-- `setZero` preserves memory -/
  mem_setZero : ∀ state reg, t.mem (setZero state reg) = t.mem state
  /-- `setZero` preserves undefinedness marks -/
  undef_setZero : ∀ state reg, t.undef (setZero state reg) = t.undef state
  /-- `setZero` preserves world events -/
  world_setZero : ∀ state reg, t.world (setZero state reg) = t.world state
  /-- `setZero` preserves exit status -/
  exitStatus_setZero : ∀ state reg, t.exitStatus (setZero state reg) = t.exitStatus state

/-- Proof-only outcome of zeroing a list of registers with `ZeroRegsSpec`. -/
public structure ZeroRegsOut {t : SelTarget} (spec : ZeroRegsSpec t) (regs : List t.Reg)
    (state next : t.State) : Prop where
  /-- the register-zeroing sequence runs straight from `state` to `next` -/
  straight : t.Straight (regs.map spec.zeroInstr) state next
  /-- listed registers become zero and all other registers keep their values -/
  regs : ∀ reg, t.regs next reg = if reg ∈ regs then some 0 else t.regs state reg
  /-- memory is unchanged -/
  mem : t.mem next = t.mem state
  /-- undefinedness marks are unchanged -/
  undef : t.undef next = t.undef state
  /-- world events are unchanged -/
  world : t.world next = t.world state
  /-- exit status is unchanged -/
  exitStatus : t.exitStatus next = t.exitStatus state

/-- Any register in `regs` holds `0` after `ZeroRegsSpec.run`. -/
public theorem ZeroRegsOut.mem_zero {t : SelTarget} {spec : ZeroRegsSpec t} {regs : List t.Reg}
    {state next : t.State} (out : ZeroRegsOut spec regs state next) :
    ∀ {r : t.Reg}, r ∈ regs → t.regs next r = some 0 := by
  intro r h
  have hr := out.regs r
  split at hr
  · exact hr
  · exact absurd h ‹_›

/-- Any state property preserved by `spec.setZero` is preserved across `regs.foldl spec.setZero`. -/
public theorem ZeroRegsSpec.foldl_inv {t : SelTarget} (spec : ZeroRegsSpec t) {inv : t.State → Prop}
    (step : ∀ state reg, inv state → inv (spec.setZero state reg)) :
    ∀ (regs : List t.Reg) (state : t.State), inv state → inv (regs.foldl spec.setZero state)
  | [], _, h => h
  | reg :: rest, state, h => spec.foldl_inv step rest (spec.setZero state reg) (step state reg h)

/-- Zeroing any list of registers excluding `t.sp` runs straight to `regs.foldl spec.setZero state`
and sets those registers to zero while preserving all other state. -/
public theorem ZeroRegsSpec.run {t : SelTarget} (spec : ZeroRegsSpec t) :
    ∀ (regs : List t.Reg) (state : t.State),
      t.sp ∉ regs → ZeroRegsOut spec regs state (regs.foldl spec.setZero state)
  | [], state, _ => ⟨.nil _, by simp, rfl, rfl, rfl, rfl⟩
  | reg :: rest, state, notSp => by
    have hne : reg ≠ t.sp := by
      rintro rfl
      exact notSp List.mem_cons_self
    have head := spec.step_straight state reg hne
    have tail := spec.run rest (spec.setZero state reg) (fun h => notSp (List.mem_cons_of_mem _ h))
    refine
      ⟨head.append tail.straight, fun other => ?_, tail.mem.trans (spec.mem_setZero state reg),
        tail.undef.trans (spec.undef_setZero state reg),
        tail.world.trans (spec.world_setZero state reg),
        tail.exitStatus.trans (spec.exitStatus_setZero state reg)⟩
    simp only [List.foldl_cons]
    rw [tail.regs other, spec.regs_setZero]
    by_cases hmem : other ∈ rest <;> by_cases heq : other = reg <;> simp [hmem, heq]

/-! ## Shared Linux reactor stub execution -/

section Stub

open Millipede.Link
open Millipede.Backend.SelTarget (SpWithin SpIn codeAddr PieceAt)

/-- Target-level laws, stack invariants, and argument register needed to run a Linux reactor stub
and build `Link.ReactorRun`. This is a mix of data fields and proof-only laws. -/
public structure StubCore (L : LinkTarget) where
  /-- machine selection laws for `L` -/
  laws : L.Laws
  /-- instruction-selection patterns for `L` -/
  patterns : L.Patterns
  /-- single-step execution of plain instructions -/
  oneStep : L.OneStep
  /-- link composition facts for `L` -/
  facts : LinkTarget.Facts L
  /-- the reactor frame is large enough to hold the root -/
  frameHoldsRoot : ∀ rootBytes, rootBytes ≤ L.stubStack rootBytes
  /-- the reactor frame size is a multiple of 16 bytes -/
  stubStack_mod16 : ∀ rootBytes, L.stubStack rootBytes % 16 = 0
  /-- return-address stack slot is at most 8 bytes -/
  retBytes_le : L.retBytes ≤ 8
  /-- first C-ABI argument register receiving the root address -/
  argReg : L.Reg
  /-- `argReg` is argument register 0 -/
  argReg_at0 : L.kit.conv.args[0]? = some argReg
  /-- initial machine state memory equals the loaded image memory -/
  startMem : ∀ loaded, L.mem (L.start loaded) = loaded.memory
  /-- evidence that `L` targets Linux ELF -/
  isElfLinux : IsElfLinux L

/-- Every `StubCore` satisfies `ReactorCode.CallEntersEnv` for any valid `HeadlineRun`. -/
private theorem StubCore.callEntersEnv {L : LinkTarget} (core : StubCore L) {run : HeadlineRun}
    (assumptions : run.Assumptions L.target) (code : ReactorCode L run) :
    ReactorCode.CallEntersEnv L run := by
  have info := StackInfo.ofPlaced (load_stack (L := L) assumptions.loads core.isElfLinux)
  have htop := info.topAligned
  have hmod := core.stubStack_mod16 (run.rootBytes L.width)
  have fits :=
    code.stackFits_of
      (ReactorCode.StackBoundsReady.linux core.facts core.frameHoldsRoot core.isElfLinux)
      assumptions
  have hroot := fits.root
  refine ⟨core.laws, core.patterns, fits, ?_, core.retBytes_le⟩
  simp only [HeadlineRun.rootAddr] at hroot ⊢
  omega

/-- Replacing `pc` in a state inside `code.InFrame` preserves `code.InFrame`. -/
private theorem StubCore.inFrame_withPc {L : LinkTarget} (core : StubCore L) {run : HeadlineRun}
    {code : ReactorCode L run} {state : L.State} (frame : code.InFrame state) :
    ∀ addr, code.InFrame (L.withPc state addr) := fun addr =>
  ⟨(core.laws.exitStatus_withPc state addr).trans frame.running,
    (congrFun (core.laws.regs_withPc state addr) L.sp).trans frame.sp, fun r hr => by
    rw [core.laws.regs_withPc]
    exact frame.kept r hr, by
    rw [core.laws.mem_withPc]
    exact frame.stack, fun a =>
    (congrFun (core.laws.undef_withPc state addr) a).trans (frame.defined a), by
    rw [core.laws.mem_withPc]
    exact frame.code⟩

/-- A state in `code.InFrame` has its stack pointer inside `[low, run.rootAddr L]` whenever
`low ≤ run.rootAddr L`. -/
private theorem StubCore.rootSpIn {L : LinkTarget} (core : StubCore L) {run : HeadlineRun}
    (assumptions : run.Assumptions L.target) {code : ReactorCode L run} :
    ∀ {state : L.State},
      code.InFrame state →
        ∀ {low : Nat}, low ≤ run.rootAddr L → L.SpIn low (run.rootAddr L) state := by
  intro state frame low hlow
  have fits :=
    code.stackFits_of
      (ReactorCode.StackBoundsReady.linux core.facts core.frameHoldsRoot core.isElfLinux)
      assumptions
  have hbelow := fits.belowBits
  have hroot := fits.root
  have rootNat : (BitVec.ofNat L.wordBits (run.rootAddr L)).toNat = run.rootAddr L :=
    SelTarget.ofNat_toNat_of_lt (by omega)
  refine ⟨_, frame.sp, ?_, ?_⟩
  · rw [rootNat]
    exact hlow
  · rw [rootNat]
    exact Nat.le_refl _

/-- Outcome of running a placed reactor prologue prefix on the machine. This is proof-only
evidence. -/
public structure PrologueMachineOut {L : LinkTarget} {run : HeadlineRun} (code : ReactorCode L run)
    (prefLen steps : Nat) (mid : L.State) : Prop where
  /-- step count does not exceed `prefLen` -/
  fewer : steps ≤ prefLen
  /-- `steps` machine steps reach `mid` from `L.start run.loaded` -/
  ran : L.stepN (run.env L) steps (L.start run.loaded) = some mid
  /-- `mid` satisfies `code.InFrame` -/
  frame : code.InFrame mid
  /-- `pc` points to instruction `prefLen` -/
  pcAt : L.pc mid = codeAddr code.placement code.asm prefLen L.wordBits
  /-- world events match the initial state -/
  world : L.world mid = L.world (L.start run.loaded)
  /-- the root region is zeroed -/
  rootZero :
    (L.mem mid).readBytes (run.rootAddr L) (run.rootBytes L.width) =
      List.replicate (run.rootBytes L.width) 0
  /-- `sp` stayed within `[rootAddr, stackTop]` throughout the prologue -/
  within : L.SpWithin (run.env L) (L.start run.loaded) steps (run.rootAddr L) run.config.stackTop

/-- Preconditions for lifting a `RunsIn` prologue run onto the placed machine code via
`RunsIn.machine_le`. This is proof-only evidence. -/
public structure PrologueLiftReady {L : LinkTarget} {run : HeadlineRun} (code : ReactorCode L run)
    (pref : List L.Instr) (final : L.State) : Prop where
  /-- `pref` runs within `[rootAddr, stackTop]` from `L.start run.loaded` to `final` -/
  runsIn : L.RunsIn (run.rootAddr L) run.config.stackTop pref (L.start run.loaded) final
  /-- `pref` sits at index 0 of the reactor's instructions -/
  pieceAt : PieceAt (L.reactorInstrs (run.stub L.width)) pref 0
  /-- `L.start run.loaded` is running -/
  startRunning : L.exitStatus (L.start run.loaded) = none
  /-- `L.start run.loaded` has its `pc` at instruction 0 -/
  startPc : L.pc (L.start run.loaded) = codeAddr code.placement code.asm 0 L.wordBits
  /-- `final` remains running -/
  finalRunning : L.exitStatus final = none
  /-- `final` has `sp` at `rootAddr` -/
  finalSp : L.regs final L.sp = some (BitVec.ofNat L.wordBits (run.rootAddr L))
  /-- every kept register is defined in `final` -/
  finalKept : ∀ r ∈ L.keptRegs, (L.regs final r).isSome
  /-- the stack region is writable in `final` -/
  finalStack : (L.mem final).writable run.stackLow (run.config.stackTop - run.stackLow) = true
  /-- no byte is undefined in `final` -/
  finalDefined : ∀ a, L.undef final a = false
  /-- `final` preserves the world -/
  finalWorld : L.world final = L.world (L.start run.loaded)
  /-- `final` has zeroed root bytes -/
  finalRootZero :
    (L.mem final).readBytes (run.rootAddr L) (run.rootBytes L.width) =
      List.replicate (run.rootBytes L.width) 0

/-- Lifts a `RunsIn` prologue execution onto the placed reactor code using `RunsIn.machine_le`. -/
public theorem StubCore.prologueMachine {L : LinkTarget} (core : StubCore L) {run : HeadlineRun}
    {code : ReactorCode L run} :
    ∀ {pref : List L.Instr} {final : L.State},
      PrologueLiftReady code pref final →
        ∃ steps,
          PrologueMachineOut code pref.length steps
            (L.withPc final (codeAddr code.placement code.asm pref.length L.wordBits)) := by
  intro pref final ready
  have hStartCode : L.CodeIn (run.env L) (L.mem (L.start run.loaded)) code.placement.code := by
    rw [core.startMem]
    exact code.codeIn
  have placed :
    L.Placed (run.env L) code.placement (L.reactorInstrs (run.stub L.width)) code.asm
      (L.mem (L.start run.loaded)) :=
    ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, hStartCode⟩
  obtain ⟨steps, fewer, hPair⟩ :=
    SelTarget.RunsIn.machine_le core.laws core.oneStep (site :=
      ⟨run.env L, code.placement, L.reactorInstrs (run.stub L.width), code.asm, run.rootAddr L,
        run.config.stackTop⟩)
      (slice := ⟨pref, 0, L.start run.loaded, final⟩)
      ⟨ready.runsIn, ready.pieceAt, placed, ready.startRunning⟩
  have hStart :
    L.withPc (L.start run.loaded) (codeAddr code.placement code.asm 0 L.wordBits) =
      L.start run.loaded := by
    rw [← ready.startPc, core.laws.withPc_pc]
  obtain ⟨ran, within⟩ := hPair
  rw [hStart, Nat.zero_add] at ran
  rw [hStart] at within
  have hKept := SelTarget.MemKept.of_stepN core.laws steps ran
  rw [core.laws.mem_withPc] at hKept
  have hFinalFrame : code.InFrame final :=
    ⟨ready.finalRunning, ready.finalSp, ready.finalKept, ready.finalStack, ready.finalDefined,
      hStartCode.of_kept hKept⟩
  refine
    ⟨steps, fewer, ran, core.inFrame_withPc hFinalFrame _, core.laws.pc_withPc final _,
      (core.laws.world_withPc final _).trans ready.finalWorld, ?_, within⟩
  rw [core.laws.mem_withPc]
  exact ready.finalRootZero

/-- Site data for executing a one-instruction move of `rootAddr` into `core.argReg` followed by a
reactor `call` into `callee`. This is data. -/
public structure MoveCallSite (L : LinkTarget) (run : HeadlineRun) where
  /-- placed reactor code -/
  code : ReactorCode L run
  /-- target callee, `init` or `step` -/
  callee : Callee
  /-- current machine state in `code.InFrame` -/
  state : L.State
  /-- index of the move instruction in `reactorInstrs` -/
  pc : Nat

/-- Witness that instruction `s.pc` is a plain move placing `run.rootAddr L` into `core.argReg`
while preserving the reactor frame, world, and memory. This mixes data with proof-only evidence. -/
public structure MoveStep {L : LinkTarget} (core : StubCore L) {run : HeadlineRun}
    (s : MoveCallSite L run) where
  /-- the move instruction at `s.pc` -/
  instr : L.Instr
  /-- the state produced by executing `instr` -/
  mid : L.State
  /-- `instr` sits at index `s.pc` in `reactorInstrs` -/
  getMove : (L.reactorInstrs (run.stub L.width))[s.pc]? = some instr
  /-- `instr` is a plain instruction -/
  plain : L.ctl instr = .plain
  /-- executing `instr` on `s.state` succeeds with `mid` -/
  exec : L.exec s.state instr = some mid
  /-- `mid` remains in the reactor frame -/
  frame : s.code.InFrame mid
  /-- `core.argReg` holds `run.rootAddr L` in `mid` -/
  arg : L.regs mid core.argReg = some (BitVec.ofNat L.wordBits (run.rootAddr L))
  /-- world events are unchanged -/
  world : L.world mid = L.world s.state
  /-- memory is unchanged -/
  mem : L.mem mid = L.mem s.state

/-- Preconditions for `StubCore.moveAndCall`. This mixes data with proof-only evidence. -/
public structure MoveCallReady {L : LinkTarget} (core : StubCore L) {run : HeadlineRun}
    (s : MoveCallSite L run) where
  /-- headline assumptions hold -/
  assumptions : run.Assumptions L.target
  /-- `s.callee` is reachable from the linked image -/
  reaches : s.code.CallReaches s.callee
  /-- `s.state` is inside the reactor frame -/
  frame : s.code.InFrame s.state
  /-- `pc` points to instruction `s.pc` -/
  atMove : L.pc s.state = codeAddr s.code.placement s.code.asm s.pc L.wordBits
  /-- instruction `s.pc` moves `rootAddr` into `core.argReg` -/
  moveStep : MoveStep core s
  /-- instruction `s.pc + 1` is `call s.callee.sym` -/
  getCall : (L.reactorInstrs (run.stub L.width))[s.pc + 1]? = some (L.kit.call s.callee.sym)

/-- Proof-only outcome of executing a move-root-argument instruction followed by `call s.callee`. -/
private structure MoveCallOut {L : LinkTarget} {run : HeadlineRun} (s : MoveCallSite L run)
    (steps : Nat) (entry : L.State) : Prop where
  /-- at least one machine step is taken -/
  positive : 0 < steps
  /-- at most two machine steps are taken -/
  fewer : steps ≤ 2
  /-- `steps` machine steps reach `entry` -/
  ran : L.stepN (run.env L) steps s.state = some entry
  /-- `entry` has entered `s.callee` with return address at `s.pc + 2` -/
  entered :
    s.code.Entered s.callee (codeAddr s.code.placement s.code.asm (s.pc + 2) L.wordBits) entry
  /-- world events are unchanged -/
  world : L.world entry = L.world s.state
  /-- bytes at and above `rootAddr` are unchanged -/
  bytes : ∀ a, run.rootAddr L ≤ a → (L.mem entry).bytes a = (L.mem s.state).bytes a
  /-- `sp` stayed within `[rootAddr - retBytes, rootAddr]` throughout -/
  within : L.SpWithin (run.env L) s.state steps (run.rootAddr L - L.retBytes) (run.rootAddr L)

/-- Runs a plain move-root instruction via `oneStep` followed by `ReactorCode.call_enters`. -/
private theorem StubCore.moveAndCall {L : LinkTarget} (core : StubCore L) {run : HeadlineRun}
    {s : MoveCallSite L run} (ready : MoveCallReady core s) :
    ∃ steps entry, MoveCallOut s steps entry := by
  let mv := ready.moveStep
  let mid := L.withPc mv.mid (codeAddr s.code.placement s.code.asm (s.pc + 1) L.wordBits)
  have hPlaced :
    L.Placed (run.env L) s.code.placement (L.reactorInstrs (run.stub L.width)) s.code.asm
      (L.mem s.state) :=
    ⟨s.code.assembled, s.code.aligned, ⟨s.code.bytes, s.code.patched, s.code.piece⟩,
      ready.frame.code⟩
  have hMidFrame : s.code.InFrame mid := core.inFrame_withPc mv.frame _
  have hSpIn0 :=
    core.rootSpIn ready.assumptions ready.frame (low := run.rootAddr L - L.retBytes)
      (Nat.sub_le _ _)
  have hSpIn1 :=
    core.rootSpIn ready.assumptions hMidFrame (low := run.rootAddr L - L.retBytes) (Nat.sub_le _ _)
  obtain ⟨first, hFirstLe, hFirstPair⟩ :=
    (core.oneStep (run.env L) s.code.placement _ s.code.asm s.state s.pc mv.instr mv.mid hPlaced
          ready.frame.running ready.atMove mv.getMove mv.plain mv.exec).within
      hSpIn0 hSpIn1
  obtain ⟨hFirstRan, hFirstWithin⟩ := hFirstPair
  obtain ⟨entry, callOut⟩ :=
    s.code.call_enters (core.callEntersEnv ready.assumptions s.code) (callee := s.callee) (state :=
      mid) (pc := s.pc + 1)
      ⟨ready.reaches, hMidFrame, core.laws.pc_withPc mv.mid _, ready.getCall,
        ⟨core.argReg, core.argReg_at0,
          (congrFun (core.laws.regs_withPc mv.mid _) core.argReg).trans mv.arg⟩⟩
  refine
    ⟨first + 1, entry, by omega, by omega, ?_, callOut.entered,
      callOut.world.trans ((core.laws.world_withPc mv.mid _).trans mv.world), fun a ha => by
      rw [callOut.memKept a ha, core.laws.mem_withPc, mv.mem],
      SpWithin.append hFirstWithin ⟨mid, hFirstRan, callOut.spWithin⟩⟩
  rw [SelTarget.stepN_add, hFirstRan, Option.bind_some]
  simpa [SelTarget.stepN] using callOut.stepped

/-- Builds `InitEnters` from a `PrologueMachineOut` followed directly by a `call` into `code.init`
when `core.argReg` already holds `run.rootAddr L`. -/
public theorem StubCore.initEnters_call {L : LinkTarget} (core : StubCore L) {run : HeadlineRun}
    (assumptions : run.Assumptions L.target) {code : ReactorCode L run} :
    ∀ {prefLen steps1 : Nat} {mid : L.State},
      PrologueMachineOut code prefLen steps1 mid →
        code.CallReaches code.init →
        (L.reactorInstrs (run.stub L.width))[prefLen]? = some (L.kit.call code.init.sym) →
        L.regs mid core.argReg = some (BitVec.ofNat L.wordBits (run.rootAddr L)) →
        prefLen + 1 ≤ (L.stubSteps (run.rootBytes L.width)).1 →
        InitEnters code (codeAddr code.placement code.asm (prefLen + 1) L.wordBits) := by
  intro prefLen steps1 mid pro reaches getCall hArg bound
  have fits :=
    code.stackFits_of
      (ReactorCode.StackBoundsReady.linux core.facts core.frameHoldsRoot core.isElfLinux)
      assumptions
  have hroot := fits.root
  obtain ⟨entry, callOut⟩ :=
    code.call_enters (core.callEntersEnv assumptions code) (callee := code.init) (state := mid)
      (pc := prefLen) ⟨reaches, pro.frame, pro.pcAt, getCall, ⟨core.argReg, core.argReg_at0, hArg⟩⟩
  have hFewer := pro.fewer
  refine
    ⟨steps1 + 1, entry, by omega, by omega, ?_, callOut.entered, callOut.world.trans pro.world,
      (Memory.readBytes_congr fun _ _ => callOut.memKept _ (Nat.le_add_right _ _)).trans
        pro.rootZero,
      SpWithin.append (pro.within.widen (Nat.sub_le _ _) (Nat.le_refl _))
        ⟨mid, pro.ran, callOut.spWithin.widen (Nat.le_refl _) (by omega)⟩⟩
  rw [SelTarget.stepN_add, pro.ran, Option.bind_some]
  simpa [SelTarget.stepN] using callOut.stepped

/-- Builds `InitEnters` from a `PrologueMachineOut` followed immediately by a move-and-call into
`code.init`. -/
public theorem StubCore.initEnters_move {L : LinkTarget} (core : StubCore L) {run : HeadlineRun}
    (assumptions : run.Assumptions L.target) {code : ReactorCode L run} :
    ∀ {prefLen steps1 : Nat} {mid : L.State},
      PrologueMachineOut code prefLen steps1 mid →
        MoveCallReady core ⟨code, code.init, mid, prefLen⟩ →
        prefLen + 2 ≤ (L.stubSteps (run.rootBytes L.width)).1 →
        InitEnters code (codeAddr code.placement code.asm (prefLen + 2) L.wordBits) := by
  intro prefLen steps1 mid pro ready bound
  obtain ⟨steps2, entry, ent⟩ := core.moveAndCall ready
  have fits :=
    code.stackFits_of
      (ReactorCode.StackBoundsReady.linux core.facts core.frameHoldsRoot core.isElfLinux)
      assumptions
  have hroot := fits.root
  have hFewer1 := pro.fewer
  have hPos2 := ent.positive
  have hFewer2 := ent.fewer
  refine
    ⟨steps1 + steps2, entry, by omega, by omega, ?_, ent.entered, ent.world.trans pro.world,
      (Memory.readBytes_congr fun _ _ => ent.bytes _ (Nat.le_add_right _ _)).trans pro.rootZero,
      SpWithin.append (pro.within.widen (Nat.sub_le _ _) (Nat.le_refl _))
        ⟨mid, pro.ran, ent.within.widen (Nat.le_refl _) (by omega)⟩⟩
  rw [SelTarget.stepN_add, pro.ran, Option.bind_some]
  exact ent.ran

/-- Builds `StepEnters` from a per-state `MoveCallReady` witness at `pc` when the step budget is at
least `3`. -/
public theorem StubCore.stepEnters_move {L : LinkTarget} (core : StubCore L) {run : HeadlineRun}
    {code : ReactorCode L run} {loop : BitVec L.wordBits} {pc : Nat} :
    3 ≤ (L.stubSteps (run.rootBytes L.width)).2 →
      (∀ state,
        code.InFrame state → L.pc state = loop → MoveCallReady core ⟨code, code.step, state, pc⟩) →
      StepEnters code loop (codeAddr code.placement code.asm (pc + 2) L.wordBits) 1 := by
  intro bound mkReady state frame atLoop
  obtain ⟨steps, entry, ent⟩ := core.moveAndCall (mkReady state frame atLoop)
  have hFewer := ent.fewer
  exact
    ⟨steps, entry, ent.positive, by omega, ent.ran, ent.entered, ent.world, ent.bytes, ent.within⟩

/-- Builds `StepReturns` from a `RunsToIn 1` back-jump taking `state` to `L.withPc state loop`. -/
public theorem StubCore.stepReturns_of {L : LinkTarget} (core : StubCore L) {run : HeadlineRun}
    (assumptions : run.Assumptions L.target) {code : ReactorCode L run} :
    ∀ {ret loop : BitVec L.wordBits},
      (∀ state,
          code.InFrame state →
            L.pc state = ret → L.RunsToIn (run.env L) state (L.withPc state loop) 1) →
        StepReturns code ret loop 1 := by
  intro ret loop jump state frame atRet
  have hSp := core.rootSpIn assumptions frame (Nat.le_refl _)
  have hSpNext : L.SpIn (run.rootAddr L) (run.rootAddr L) (L.withPc state loop) :=
    hSp.of_sp (congrFun (core.laws.regs_withPc state loop) L.sp)
  obtain ⟨steps, hLe, hPair⟩ := (jump state frame atRet).within hSp hSpNext
  obtain ⟨hRan, hWithin⟩ := hPair
  exact
    ⟨steps, L.withPc state loop, hLe, hRan, core.inFrame_withPc frame loop,
      core.laws.pc_withPc state loop, core.laws.world_withPc state loop,
      core.laws.mem_withPc state loop, hWithin⟩

end Stub

end Millipede.Backend.ReactorMem
