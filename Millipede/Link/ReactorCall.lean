module

public import Millipede.Link.Reactor
public import Millipede.Backend.SelCount

/-!
# The reactor's call and generic Linux reactor run

`ReactorCode.call_enters` runs the reactor's call of `init` or `step` on any target whose calls
leave the return address in `retBytes` of stack or in a register: from a state in the reactor's
frame, at a `call` instruction of the reactor's code whose first argument register holds the root's
address, one machine step enters the callee under the C convention, as `Entered` says.

`ReactorRunSpec` packages the minimal target-specific obligations of a Linux ELF reactor stub
(initial state, prologue `RunsIn`, root-address argument move, label alignment, and loop back-jump),
and `ReactorRunSpec.toReactorRun` constructs `ReactorRun L` once for all Linux targets.
-/

namespace Millipede.Link

open Millipede.Backend (inRange)
open Millipede.Backend.SelTarget (SpWithin SpIn codeAddr PieceAt MemKept)

namespace ReactorCode

variable {L : LinkTarget} {run : HeadlineRun}

/-- Proof-only outcome of one reactor `call` step entering `callee`. -/
public structure CallEntersOutcome (code : ReactorCode L run) (callee : Callee) (state : L.State)
    (pc : Nat) (entry : L.State) : Prop where
  /-- the call instruction steps to `entry` -/
  stepped : L.step (run.env L) state = some entry
  /-- `entry` satisfies `Entered` -/
  entered : code.Entered callee (codeAddr code.placement code.asm (pc + 1) L.wordBits) entry
  /-- the step preserves the world -/
  world : L.world entry = L.world state
  /-- the step preserves memory from `rootAddr` upward -/
  memKept : ∀ a, run.rootAddr L ≤ a → (L.mem entry).bytes a = (L.mem state).bytes a
  /-- the stack pointer stays between `rootAddr - retBytes` and `rootAddr` -/
  spWithin : L.SpWithin (run.env L) state 1 (run.rootAddr L - L.retBytes) (run.rootAddr L)

/-- A single reactor `call` step keeps the stack pointer between `rootAddr - retBytes` and
`rootAddr`. -/
private theorem call_enters_spWithin {state entry : L.State}
    (stepped : L.step (run.env L) state = some entry)
    (frameSp : L.regs state L.sp = some (BitVec.ofNat L.wordBits (run.rootAddr L)))
    (spEntry : L.regs entry L.sp = some (run.entrySp L))
    (hNat :
      (BitVec.ofNat L.wordBits (run.rootAddr L)).toNat = run.rootAddr L ∧
        (run.entrySp L).toNat = run.rootAddr L - L.retBytes) :
    L.SpWithin (run.env L) state 1 (run.rootAddr L - L.retBytes) (run.rootAddr L) := by
  intro k reached hk ran
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simp only [Backend.SelTarget.stepN, Option.some.injEq] at ran
    subst ran
    refine ⟨_, frameSp, ?_, ?_⟩
    · rw [hNat.1]
      omega
    · rw [hNat.1]
      exact Nat.le_refl _
  · simp only [Backend.SelTarget.stepN, stepped, Option.bind_some, Option.some.injEq] at ran
    subst ran
    refine ⟨_, spEntry, ?_, ?_⟩
    · rw [hNat.2]
      omega
    · rw [hNat.2]
      omega

/-- The single root-address argument of a reactor call satisfies `ArgsAt`. -/
private theorem call_enters_argsIn {state entry : L.State} {argReg : L.Reg}
    (argAt : L.kit.conv.args[0]? = some argReg)
    (argHeld : L.regs state argReg = some (BitVec.ofNat L.wordBits (run.rootAddr L)))
    (keptRegs :
      ∀ r, r ∈ L.kit.conv.argRegs false ∨ r ∈ L.keptRegs → L.regs entry r = L.regs state r) :
    L.ArgsAt false entry (run.entrySp L + BitVec.ofNat L.wordBits L.retBytes)
      [BitVec.ofNat L.wordBits (run.rootAddr L)] := by
  refine ⟨fun i h h' => ?_, fun i h ge => ?_⟩
  · obtain rfl : i = 0 := by
      simp at h'
      omega
    obtain ⟨hLt, hr⟩ := List.getElem?_eq_some_iff.mp argAt
    simp only [Backend.RegConv.argRegs, hr]
    have memArg : argReg ∈ L.kit.conv.argRegs false := by
      simp only [Backend.RegConv.argRegs]
      rw [← hr]
      exact List.getElem_mem hLt
    rw [keptRegs argReg (.inl memArg)]
    simpa using argHeld
  · exfalso
    simp at h
    change L.kit.conv.args.length ≤ i at ge
    have : L.kit.conv.args.length ≤ 0 := by omega
    simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp this)] at argAt

/-- Target and stack preconditions for executing one reactor `call` instruction. This is
proof-only evidence. -/
public structure CallEntersEnv (L : LinkTarget) (run : HeadlineRun) : Prop where
  /-- the target's machine laws -/
  laws : L.Laws
  /-- the target's instruction patterns -/
  patterns : L.Patterns
  /-- the stack layout fits the target bounds -/
  fits : StackFits L run
  /-- `rootAddr` is 16-byte aligned -/
  aligned : run.rootAddr L % 16 = 0
  /-- `retBytes` fits in one 64-bit word -/
  retBytes_le : L.retBytes ≤ 8

/-- Call-site preconditions at instruction index `pc` for entering `callee` from `state`. This is
proof-only evidence. -/
public structure CallEntersSite (code : ReactorCode L run) (callee : Callee) (state : L.State)
    (pc : Nat) : Prop where
  /-- the reactor's code reaches `callee` -/
  reaches : code.CallReaches callee
  /-- `state` is in the reactor's frame -/
  frame : code.InFrame state
  /-- the program counter is at instruction `pc` -/
  atCall : L.pc state = codeAddr code.placement code.asm pc L.wordBits
  /-- instruction `pc` is a `call` to `callee.sym` -/
  getAt : (L.reactorInstrs (run.stub L.width))[pc]? = some (L.kit.call callee.sym)
  /-- the first argument register holds the root's address -/
  argument :
    ∃ r,
      L.kit.conv.args[0]? = some r ∧
        L.regs state r = some (BitVec.ofNat L.wordBits (run.rootAddr L))

/-- Proof-only stack-pointer and return-slot arithmetic bounds for `call_enters`. -/
private structure CallEntersBounds (L : LinkTarget) (run : HeadlineRun) : Prop where
  /-- `BitVec.ofNat` of `rootAddr` does not wrap -/
  rootNat : (BitVec.ofNat L.wordBits (run.rootAddr L)).toNat = run.rootAddr L
  /-- `entrySp` represents `rootAddr - retBytes` without wrapping -/
  entrySpNat : (run.entrySp L).toNat = run.rootAddr L - L.retBytes
  /-- `retBytes` fits below `rootAddr` -/
  room : L.retBytes ≤ run.rootAddr L
  /-- at least 8 bytes lie below the return slot -/
  above8 : 8 ≤ run.rootAddr L - L.retBytes
  /-- the return slot starts at or above `stackLow` -/
  lowLe : run.stackLow ≤ run.rootAddr L - L.retBytes
  /-- the return slot ends within the stack region -/
  hiLe :
    run.rootAddr L - L.retBytes + L.retBytes ≤ run.stackLow + (run.config.stackTop - run.stackLow)

/-- Stack-pointer and return-slot arithmetic facts for `call_enters`. -/
private theorem call_enters_bounds {code : ReactorCode L run} {callee : Callee}
    (env : CallEntersEnv L run) (reaches : code.CallReaches callee) : CallEntersBounds L run := by
  have := env.fits.belowBits
  have := env.fits.root
  have := env.fits.frame
  have := reaches.room
  have := reaches.fits
  have := reaches.above
  have hRootLt : run.rootAddr L < 2 ^ L.wordBits := by omega
  have hRoom : L.retBytes ≤ run.rootAddr L := by omega
  refine ⟨Backend.SelTarget.ofNat_toNat_of_lt hRootLt, ?_, hRoom, by omega, by omega, by omega⟩
  simp only [HeadlineRun.entrySp]
  rw [ofNat_sub_ofNat hRoom hRootLt, Backend.SelTarget.ofNat_toNat_of_lt (by omega)]

/-- The reactor's call enters its callee. From a state in the reactor's frame at a `call` of the
callee's symbol, whose first argument register holds the root's address, one step reaches the
callee's entry under the C convention, with the root's address as the one argument word and the
instruction after the call as the return address. The step keeps the events and every byte from
the root up, and the stack pointer stays between the callee's entry and the root. -/
public theorem call_enters (env : CallEntersEnv L run) (code : ReactorCode L run) {callee : Callee}
    {state : L.State} {pc : Nat} (site : CallEntersSite code callee state pc) :
    ∃ entry, CallEntersOutcome code callee state pc entry := by
  have b := call_enters_bounds env site.reaches
  obtain ⟨entry, stepped, hStep⟩ :=
    env.patterns.call_step (run.env L) code.placement _ code.asm state pc callee.sym callee.addr
      (BitVec.ofNat L.wordBits (run.rootAddr L))
      ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, site.frame.code⟩
      site.getAt site.atCall site.frame.running site.reaches.placed site.reaches.noC site.frame.sp
      (by
        rw [b.rootNat]
        exact env.aligned)
      (by
        rw [b.rootNat]
        exact b.room)
      (by
        rw [b.rootNat]
        exact Backend.SelTarget.writable_sub site.frame.stack b.lowLe b.hiLe)
      site.frame.defined
  obtain ⟨pcEntry, spEntry, hStep⟩ := hStep
  obtain ⟨retAt, keptAll, hStep⟩ := hStep
  obtain ⟨bytes, regions, hStep⟩ := hStep
  obtain ⟨defined, world, exit⟩ := hStep
  obtain ⟨argReg, argAt, argHeld⟩ := site.argument
  have stackWritable :
    (L.mem entry).writable run.stackLow (run.config.stackTop - run.stackLow) = true := by
    simpa [Memory.writable, regions] using site.frame.stack
  have hBelow := env.fits.belowBits
  have hRoot := env.fits.root
  have hFrame := env.fits.frame
  have hAligned := env.aligned
  have hRetLe := env.retBytes_le
  have hCalFits := site.reaches.fits
  have hCalAbove := site.reaches.above
  have hRoom := b.room
  have hAbove8 := b.above8
  refine
    ⟨entry, stepped, ?_, world, ?_,
      call_enters_spWithin stepped site.frame.sp spEntry ⟨b.rootNat, b.entrySpNat⟩⟩
  · refine
      ⟨⟨pcEntry, exit, spEntry, ?_, retAt, call_enters_argsIn argAt argHeld (keptAll false),
          fun r member => by
          rw [keptAll false r (.inr member)]
          exact site.frame.kept r member, ⟨?_, ?_⟩, ?_⟩,
        defined, stackWritable, site.frame.code.of_kept (env.laws.step_kept _ _ _ stepped)⟩
    · rw [b.entrySpNat]
      omega
    · rw [b.entrySpNat]
      omega
    · rw [b.entrySpNat, Nat.sub_add_cancel hRoom]
      exact Backend.SelTarget.writable_sub stackWritable (by omega) (by omega)
    · rw [b.entrySpNat]
      omega
  · intro a aboveRoot
    exact
      bytes a
        (by
          simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not, b.rootNat]
          omega)

end ReactorCode

/-! ## Generic Linux ELF reactor run -/

/-- Outcome of running the reactor's prologue prefix from `L.start run.loaded` to `final` inside
`[run.rootAddr L, run.config.stackTop]`. This is proof-only evidence. -/
public structure PrologueRunSpec {L : LinkTarget} (run : HeadlineRun) (pref : List L.Instr)
    (argReg : L.Reg) (initPreloaded : Bool) (final : L.State) : Prop where
  /-- the prologue prefix runs straight within `[rootAddr, stackTop]` -/
  runsIn : L.RunsIn (run.rootAddr L) run.config.stackTop pref (L.start run.loaded) final
  /-- `final` is still running -/
  running : L.exitStatus final = none
  /-- `final` places `sp` at `rootAddr` -/
  sp : L.regs final L.sp = some (BitVec.ofNat L.wordBits (run.rootAddr L))
  /-- every kept register is defined in `final` -/
  kept : ∀ r ∈ L.keptRegs, (L.regs final r).isSome
  /-- memory regions are preserved -/
  regions : (L.mem final).regions = (L.mem (L.start run.loaded)).regions
  /-- no byte is undefined in `final` -/
  defined : ∀ a, L.undef final a = false
  /-- world events are preserved -/
  world : L.world final = L.world (L.start run.loaded)
  /-- the root bytes at `rootAddr` are zeroed -/
  rootZero :
    (L.mem final).readBytes (run.rootAddr L) (run.rootBytes L.width) =
      List.replicate (run.rootBytes L.width) 0
  /-- when `initPreloaded = true`, `argReg` already holds `rootAddr` -/
  argReady :
    initPreloaded = true → L.regs final argReg = some (BitVec.ofNat L.wordBits (run.rootAddr L))

/-- Outcome of executing the single plain instruction moving `rootAddr` into `argReg`. This is
proof-only evidence. -/
public structure ArgMoveOut {L : LinkTarget} {run : HeadlineRun} (code : ReactorCode L run)
    (argReg : L.Reg) (instr : L.Instr) (state mid : L.State) : Prop where
  /-- executing `instr` on `state` yields `mid` -/
  exec : L.exec state instr = some mid
  /-- `mid` remains in `code.InFrame` -/
  frame : code.InFrame mid
  /-- `argReg` holds `rootAddr` in `mid` -/
  arg : L.regs mid argReg = some (BitVec.ofNat L.wordBits (run.rootAddr L))
  /-- world events are unchanged -/
  world : L.world mid = L.world state
  /-- memory is unchanged -/
  mem : L.mem mid = L.mem state

/-- Minimal target-specific obligations needed to construct `ReactorRun L` for a Linux ELF target.
When `initPreloaded` is `true`, the prologue prefix already places `rootAddr` in `argReg` so `init`
is called directly at `prefixInstrs.length`; when `false`, `argMoveInstr` precedes `call init`.
This is a mix of data fields and proof-only obligations. -/
public structure ReactorRunSpec (L : LinkTarget) where
  /-- target machine laws -/
  laws : L.Laws
  /-- target instruction patterns -/
  patterns : L.Patterns
  /-- single-step execution of plain instructions -/
  oneStep : L.OneStep
  /-- link composition facts for `L` -/
  facts : LinkTarget.Facts L
  /-- evidence that `L` targets Linux ELF -/
  isElfLinux : IsElfLinux L
  /-- the reactor frame holds the root -/
  frameHoldsRoot : ∀ rootBytes, rootBytes ≤ L.stubStack rootBytes
  /-- the reactor frame size is a multiple of 16 bytes -/
  stubStack_mod16 : ∀ rootBytes, L.stubStack rootBytes % 16 = 0
  /-- return-address stack slot is at most 8 bytes -/
  retBytes_le : L.retBytes ≤ 8
  /-- first C-ABI argument register receiving the root address -/
  argReg : L.Reg
  /-- `argReg` is argument register 0 -/
  argReg_at0 : L.kit.conv.args[0]? = some argReg
  /-- initial state is running -/
  startRunning : ∀ loaded, L.exitStatus (L.start loaded) = none
  /-- initial state has an empty world -/
  startWorld : ∀ loaded, L.world (L.start loaded) = []
  /-- initial state sets `sp` to `loaded.stackPointer` -/
  startSp :
    ∀ loaded, L.regs (L.start loaded) L.sp = some (BitVec.ofNat L.wordBits loaded.stackPointer)
  /-- initial state sets `pc` to `loaded.entry` -/
  startPc : ∀ loaded, L.pc (L.start loaded) = BitVec.ofNat L.wordBits loaded.entry
  /-- initial state memory equals `loaded.memory` -/
  startMem : ∀ loaded, L.mem (L.start loaded) = loaded.memory
  /-- whether the prologue prefix already loads `rootAddr` into `argReg` before calling `init` -/
  initPreloaded : Bool
  /-- prologue prefix instructions placed at index 0 of `reactorInstrs` -/
  prefixInstrs : Nat → List L.Instr
  /-- plain instruction loading `rootAddr` from `sp` into `argReg` -/
  argMoveInstr : L.Instr
  /-- loop label instruction `.label 0` -/
  labelInstr : L.Instr
  /-- back-jump instruction jumping to label `0` -/
  jumpInstr : L.Instr
  /-- `argMoveInstr` is a plain instruction -/
  argMovePlain : L.ctl argMoveInstr = .plain
  /-- `L.reactorInstrs stub` splits into `prefixInstrs` followed by the call/loop tail -/
  reactorInstrsEq :
    ∀ stub,
      L.reactorInstrs stub =
        prefixInstrs stub.rootBytes ++ (if initPreloaded then [] else [argMoveInstr]) ++
          [L.kit.call stub.init, labelInstr, argMoveInstr, L.kit.call stub.step, jumpInstr]
  /-- executing `argMoveInstr` in a reactor frame loads `rootAddr` into `argReg` -/
  argMoveStep :
    ∀ {run : HeadlineRun} {code : ReactorCode L run} {state : L.State},
      code.InFrame state → ∃ mid, ArgMoveOut code argReg argMoveInstr state mid
  /-- prologue prefix execution from `L.start run.loaded` -/
  prologueRuns :
    ∀ {run : HeadlineRun},
      run.Assumptions L.target →
        (code : ReactorCode L run) →
          StackFits L run →
            Loader.StackPlaced 0 run.config run.loaded L.stackMaxTop →
            ∃ final,
              PrologueRunSpec run (prefixInstrs (run.rootBytes L.width)) argReg initPreloaded final
  /-- prologue plus first call fit in `(L.stubSteps rootBytes).1` -/
  initStepsLe :
    ∀ rootBytes,
      (prefixInstrs rootBytes).length + (if initPreloaded then 1 else 2) ≤ (L.stubSteps rootBytes).1
  /-- loop round budget is at least 3 steps -/
  stepStepsLe : ∀ rootBytes, 3 ≤ (L.stubSteps rootBytes).2
  /-- the loop label takes zero bytes, so `loopPc` and `loopPc + 1` share one address -/
  labelAddrEq :
    ∀ {run : HeadlineRun} (code : ReactorCode L run),
      codeAddr code.placement code.asm
          ((prefixInstrs (run.rootBytes L.width)).length + (if initPreloaded then 0 else 1) + 1)
          L.wordBits =
        codeAddr code.placement code.asm
          ((prefixInstrs (run.rootBytes L.width)).length + (if initPreloaded then 0 else 1) + 2)
          L.wordBits
  /-- one step from the back-jump instruction returns to the loop address -/
  loopBack :
    ∀ {run : HeadlineRun} (code : ReactorCode L run) (state : L.State),
      code.InFrame state →
        L.pc state =
          codeAddr code.placement code.asm
            ((prefixInstrs (run.rootBytes L.width)).length + (if initPreloaded then 0 else 1) + 4)
            L.wordBits →
        L.RunsToIn (run.env L) state
          (L.withPc state
            (codeAddr code.placement code.asm
              ((prefixInstrs (run.rootBytes L.width)).length + (if initPreloaded then 0 else 1) + 1)
              L.wordBits))
          1

namespace ReactorRunSpec

variable {L : LinkTarget} (spec : ReactorRunSpec L)

/-- Instruction index of `call init` in `L.reactorInstrs`. -/
@[expose]
public def initCallPc (rootBytes : Nat) : Nat :=
  (spec.prefixInstrs rootBytes).length + if spec.initPreloaded then 0 else 1

/-- Instruction index of the loop label `.label 0` in `L.reactorInstrs`. -/
@[expose]
public def loopPc (rootBytes : Nat) : Nat :=
  spec.initCallPc rootBytes + 1

/-- Instruction index of the loop back-jump in `L.reactorInstrs`. -/
@[expose]
public def stepRetPc (rootBytes : Nat) : Nat :=
  spec.loopPc rootBytes + 3

/-- The prologue prefix sits at index `0` of `L.reactorInstrs stub`. -/
private theorem prefixAt (stub : ReactorStub) :
    PieceAt (L.reactorInstrs stub) (spec.prefixInstrs stub.rootBytes) 0 := fun i lt => by
  rw [spec.reactorInstrsEq, List.append_assoc, Nat.zero_add, List.getElem?_append_left lt,
    List.getElem?_eq_getElem lt]

/-- Indexing at `initCallPc + k` reaches the five-instruction call/loop tail. -/
private theorem tailAt (stub : ReactorStub) (k : Nat) :
    (L.reactorInstrs stub)[spec.initCallPc stub.rootBytes + k]? =
      ([L.kit.call stub.init, spec.labelInstr, spec.argMoveInstr, L.kit.call stub.step,
            spec.jumpInstr] :
          List L.Instr)[k]? := by
  have hLen :
    (spec.prefixInstrs stub.rootBytes ++
          if spec.initPreloaded then [] else [spec.argMoveInstr]).length =
      spec.initCallPc stub.rootBytes := by
    cases h : spec.initPreloaded <;> simp [initCallPc, h]
  rw [spec.reactorInstrsEq, List.getElem?_append_right (by omega), hLen, Nat.add_sub_cancel_left]

/-- When `initPreloaded = false`, `argMoveInstr` sits right after `prefixInstrs`. -/
private theorem initMoveAt (hPre : spec.initPreloaded = false) (stub : ReactorStub) :
    (L.reactorInstrs stub)[(spec.prefixInstrs stub.rootBytes).length]? =
      some spec.argMoveInstr := by
  rw [spec.reactorInstrsEq, hPre, ite_eq_right Bool.false_ne_true, List.append_assoc,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
  rfl

/-- Replacing `pc` in a state inside `code.InFrame` preserves `code.InFrame`. -/
private theorem inFrame_withPc (spec : ReactorRunSpec L) {run : HeadlineRun}
    {code : ReactorCode L run} {state : L.State} (frame : code.InFrame state)
    (addr : BitVec L.wordBits) : code.InFrame (L.withPc state addr) :=
  ⟨(spec.laws.exitStatus_withPc state addr).trans frame.running,
    (congrFun (spec.laws.regs_withPc state addr) L.sp).trans frame.sp, fun r hr => by
    rw [spec.laws.regs_withPc]
    exact frame.kept r hr, by
    rw [spec.laws.mem_withPc]
    exact frame.stack, fun a =>
    (congrFun (spec.laws.undef_withPc state addr) a).trans (frame.defined a), by
    rw [spec.laws.mem_withPc]
    exact frame.code⟩

/-- Every `ReactorRunSpec` gives `StackFits L run` under `HeadlineRun.Assumptions`. -/
private theorem stackFits (spec : ReactorRunSpec L) {run : HeadlineRun}
    (assumptions : run.Assumptions L.target) (code : ReactorCode L run) : StackFits L run :=
  code.stackFits_of
    (ReactorCode.StackBoundsReady.linux spec.facts spec.frameHoldsRoot spec.isElfLinux) assumptions

/-- Every `ReactorRunSpec` satisfies `ReactorCode.CallEntersEnv` for any valid `HeadlineRun`. -/
private theorem callEntersEnv (spec : ReactorRunSpec L) {run : HeadlineRun}
    (assumptions : run.Assumptions L.target) (code : ReactorCode L run) :
    ReactorCode.CallEntersEnv L run := by
  have hTop := (load_stack (L := L) assumptions.loads spec.isElfLinux).1
  have hMod := spec.stubStack_mod16 (run.rootBytes L.width)
  have fits := spec.stackFits assumptions code
  have hRoot := fits.root
  refine ⟨spec.laws, spec.patterns, fits, ?_, spec.retBytes_le⟩
  simp only [HeadlineRun.rootAddr] at hRoot ⊢
  omega

/-- A state in `code.InFrame` has `sp` at `run.rootAddr L`. -/
private theorem rootSpIn (spec : ReactorRunSpec L) {run : HeadlineRun}
    (assumptions : run.Assumptions L.target) {code : ReactorCode L run} {state : L.State}
    (frame : code.InFrame state) : L.SpIn (run.rootAddr L) (run.rootAddr L) state := by
  have fits := spec.stackFits assumptions code
  have hBelow := fits.belowBits
  have hRoot := fits.root
  have rootNat : (BitVec.ofNat L.wordBits (run.rootAddr L)).toNat = run.rootAddr L :=
    Backend.SelTarget.ofNat_toNat_of_lt (by omega)
  exact ⟨_, frame.sp, by simp [rootNat], by simp [rootNat]⟩

/-- Proof-only outcome of entering `callee` from `state` with return address `retAddr`. -/
private structure MoveCallOut {run : HeadlineRun} (code : ReactorCode L run) (callee : Callee)
    (state : L.State) (retAddr : BitVec L.wordBits) (steps : Nat) (entry : L.State) : Prop where
  /-- at least one step is taken -/
  pos : 0 < steps
  /-- at most two steps are taken -/
  fewer : steps ≤ 2
  /-- `steps` machine steps reach `entry` -/
  ran : L.stepN (run.env L) steps state = some entry
  /-- `entry` has entered `callee` with return address `retAddr` -/
  entered : code.Entered callee retAddr entry
  /-- world events are unchanged -/
  world : L.world entry = L.world state
  /-- bytes at and above `rootAddr` are unchanged -/
  bytes : ∀ a, run.rootAddr L ≤ a → (L.mem entry).bytes a = (L.mem state).bytes a
  /-- `sp` stays within `[rootAddr - retBytes, rootAddr]` throughout -/
  within : L.SpWithin (run.env L) state steps (run.rootAddr L - L.retBytes) (run.rootAddr L)

/-- Call-site inputs for executing `spec.argMoveInstr` followed by `call callee`. This is a mix of
data and proof-only evidence. -/
private structure MoveCallSite (spec : ReactorRunSpec L) (run : HeadlineRun) where
  /-- placed reactor code -/
  code : ReactorCode L run
  /-- target callee, `init` or `step` -/
  callee : Callee
  /-- current machine state in `code.InFrame` -/
  state : L.State
  /-- index of `spec.argMoveInstr` in `reactorInstrs` -/
  pc : Nat
  /-- `callee` is reachable from `code` -/
  reaches : code.CallReaches callee
  /-- `state` is in `code.InFrame` -/
  frame : code.InFrame state
  /-- `pc` points to instruction `pc` -/
  atMove : L.pc state = codeAddr code.placement code.asm pc L.wordBits
  /-- instruction `pc` is `spec.argMoveInstr` -/
  getMove : (L.reactorInstrs (run.stub L.width))[pc]? = some spec.argMoveInstr
  /-- instruction `pc + 1` is `call callee.sym` -/
  getCall : (L.reactorInstrs (run.stub L.width))[pc + 1]? = some (L.kit.call callee.sym)

/-- Executes `spec.argMoveInstr` at `site.pc` followed by `call site.callee` at `site.pc + 1`. -/
private theorem moveAndCall {run : HeadlineRun} (assumptions : run.Assumptions L.target)
    (site : MoveCallSite spec run) :
    ∃ steps entry,
      MoveCallOut site.code site.callee site.state
        (codeAddr site.code.placement site.code.asm (site.pc + 2) L.wordBits) steps entry := by
  obtain ⟨mid0, mv⟩ := spec.argMoveStep site.frame
  let mid := L.withPc mid0 (codeAddr site.code.placement site.code.asm (site.pc + 1) L.wordBits)
  have hPlaced :
    L.Placed (run.env L) site.code.placement (L.reactorInstrs (run.stub L.width)) site.code.asm
      (L.mem site.state) :=
    ⟨site.code.assembled, site.code.aligned, ⟨site.code.bytes, site.code.patched, site.code.piece⟩,
      site.frame.code⟩
  have hMidFrame : site.code.InFrame mid := spec.inFrame_withPc mv.frame _
  obtain ⟨first, hFirstLe, hFirstPair⟩ :=
    (spec.oneStep (run.env L) site.code.placement _ site.code.asm site.state site.pc
          spec.argMoveInstr mid0 hPlaced site.frame.running site.atMove site.getMove
          spec.argMovePlain mv.exec).within
      ((spec.rootSpIn assumptions site.frame).widen (Nat.sub_le _ _) (Nat.le_refl _))
      ((spec.rootSpIn assumptions hMidFrame).widen (Nat.sub_le _ _) (Nat.le_refl _))
  obtain ⟨hFirstRan, hFirstWithin⟩ := hFirstPair
  obtain ⟨entry, callOut⟩ :=
    site.code.call_enters (spec.callEntersEnv assumptions site.code) (callee := site.callee)
      (state := mid) (pc := site.pc + 1)
      ⟨site.reaches, hMidFrame, spec.laws.pc_withPc mid0 _, site.getCall,
        ⟨spec.argReg, spec.argReg_at0,
          (congrFun (spec.laws.regs_withPc mid0 _) spec.argReg).trans mv.arg⟩⟩
  refine
    ⟨first + 1, entry, by omega, by omega, ?_, callOut.entered,
      callOut.world.trans ((spec.laws.world_withPc mid0 _).trans mv.world), fun a ha => by
      rw [callOut.memKept a ha, spec.laws.mem_withPc, mv.mem],
      SpWithin.append hFirstWithin ⟨mid, hFirstRan, callOut.spWithin⟩⟩
  rw [Backend.SelTarget.stepN_add, hFirstRan, Option.bind_some]
  simpa [Backend.SelTarget.stepN] using callOut.stepped

/-- A memory with the same regions as a loaded Linux stack keeps the stack region writable. -/
private theorem stack_writable_of_regions {run : HeadlineRun} {mem : Memory}
    (hLoaded : Loader.StackPlaced 0 run.config run.loaded L.stackMaxTop)
    (hReg : mem.regions = run.loaded.memory.regions) :
    mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true := by
  obtain ⟨_, hSized, hRest⟩ := hLoaded
  obtain ⟨_, _, hRest2⟩ := hRest
  have hWr :
    run.loaded.memory.writable run.stackLow (run.config.stackTop - run.stackLow) = true := by
    rw [show run.config.stackTop - run.stackLow = run.config.stackSize
        by
        simp only [HeadlineRun.stackLow]
        omega]
    exact hRest2
  simpa [Memory.writable, hReg] using hWr

/-- Outcome of running the prologue prefix on the placed machine code. This is a mix: `steps` is
data and the remaining fields are proof-only evidence. -/
private structure LiftedPrefix {run : HeadlineRun} (code : ReactorCode L run)
    (final : L.State) where
  /-- number of machine steps taken by the prefix -/
  steps : Nat
  /-- step count does not exceed the prefix length -/
  fewer : steps ≤ (spec.prefixInstrs (run.rootBytes L.width)).length
  /-- `steps` machine steps reach `L.withPc final ...` from `L.start run.loaded` -/
  ran :
    L.stepN (run.env L) steps (L.start run.loaded) =
      some
        (L.withPc final
          (codeAddr code.placement code.asm (spec.prefixInstrs (run.rootBytes L.width)).length
            L.wordBits))
  /-- the post-prefix state is in `code.InFrame` -/
  frame :
    code.InFrame
      (L.withPc final
        (codeAddr code.placement code.asm (spec.prefixInstrs (run.rootBytes L.width)).length
          L.wordBits))
  /-- the prologue preserves the event log and zeros the root bytes -/
  pro :
    PrologueRunSpec run (spec.prefixInstrs (run.rootBytes L.width)) spec.argReg spec.initPreloaded
      final
  /-- `sp` stays in `[rootAddr, stackTop]` throughout -/
  within : L.SpWithin (run.env L) (L.start run.loaded) steps (run.rootAddr L) run.config.stackTop

/-- Lifts `spec.prologueRuns` onto the placed reactor code via `RunsIn.machine_le`. -/
private theorem liftPrefix {run : HeadlineRun} (assumptions : run.Assumptions L.target)
    (code : ReactorCode L run) : ∃ final, Nonempty (spec.LiftedPrefix code final) := by
  have fits := spec.stackFits assumptions code
  have hLoaded := load_stack (L := L) assumptions.loads spec.isElfLinux
  obtain ⟨final, pro⟩ := spec.prologueRuns assumptions code fits hLoaded
  have hStartCode : L.CodeIn (run.env L) (L.mem (L.start run.loaded)) code.placement.code := by
    rw [spec.startMem]
    exact code.codeIn
  let pref := spec.prefixInstrs (run.rootBytes L.width)
  obtain ⟨steps1, hFewer1, hPair1⟩ :=
    Backend.SelTarget.RunsIn.machine_le spec.laws spec.oneStep (site :=
      ⟨run.env L, code.placement, L.reactorInstrs (run.stub L.width), code.asm, run.rootAddr L,
        run.config.stackTop⟩)
      (slice := ⟨pref, 0, L.start run.loaded, final⟩)
      ⟨pro.runsIn, spec.prefixAt _,
        ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, hStartCode⟩,
        spec.startRunning _⟩
  obtain ⟨hRan1, hWithin1⟩ := hPair1
  have hStart :
    L.withPc (L.start run.loaded) (codeAddr code.placement code.asm 0 L.wordBits) =
      L.start run.loaded := by
    rw [code.start, ← spec.startPc, spec.laws.withPc_pc]
  rw [hStart, Nat.zero_add] at hRan1
  rw [hStart] at hWithin1
  have hKept := MemKept.of_stepN spec.laws steps1 hRan1
  rw [spec.laws.mem_withPc] at hKept
  exact
    ⟨final,
      ⟨⟨steps1, hFewer1, hRan1,
          spec.inFrame_withPc
            ⟨pro.running, pro.sp, pro.kept,
              stack_writable_of_regions hLoaded
                (pro.regions.trans (congrArg Memory.regions (spec.startMem _))),
              pro.defined, hStartCode.of_kept hKept⟩
            _,
          pro, hWithin1⟩⟩⟩

/-- Enters `code.init` from the state reached at the end of `prefixInstrs`. -/
private theorem initCall_tail {run : HeadlineRun} {code : ReactorCode L run} {final : L.State}
    (assumptions : run.Assumptions L.target) (reaches : code.CallReaches code.init)
    (lp : spec.LiftedPrefix code final) :
    ∃ steps2 entry,
      steps2 ≤ (if spec.initPreloaded then 1 else 2) ∧
        MoveCallOut code code.init
          (L.withPc final
            (codeAddr code.placement code.asm (spec.prefixInstrs (run.rootBytes L.width)).length
              L.wordBits))
          (codeAddr code.placement code.asm (spec.loopPc (run.rootBytes L.width)) L.wordBits) steps2
          entry := by
  let pref := spec.prefixInstrs (run.rootBytes L.width)
  let mid := L.withPc final (codeAddr code.placement code.asm pref.length L.wordBits)
  have hCall :
    (L.reactorInstrs (run.stub L.width))[spec.initCallPc (run.rootBytes L.width)]? =
      some (L.kit.call code.init.sym) := by
    rw [code.initSym]
    simpa [Nat.add_zero] using spec.tailAt (run.stub L.width) 0
  cases hPre : spec.initPreloaded with
  | true =>
    have hPc : spec.initCallPc (run.rootBytes L.width) = pref.length := by
      simp [initCallPc, hPre, pref]
    rw [hPc] at hCall
    obtain ⟨entry, out⟩ :=
      code.call_enters (spec.callEntersEnv assumptions code) (callee := code.init) (state := mid)
        (pc := pref.length)
        ⟨reaches, lp.frame, spec.laws.pc_withPc final _, hCall,
          ⟨spec.argReg, spec.argReg_at0,
            (congrFun (spec.laws.regs_withPc final _) spec.argReg).trans (lp.pro.argReady hPre)⟩⟩
    refine
      ⟨1, entry, Nat.le_refl _, Nat.one_pos, by omega, by
        simpa [Backend.SelTarget.stepN, mid, pref] using out.stepped, ?_, out.world, out.memKept,
        out.spWithin⟩
    rw [loopPc, hPc]
    exact out.entered
  | false =>
    have hPc : spec.initCallPc (run.rootBytes L.width) = pref.length + 1 := by
      simp [initCallPc, hPre, pref]
    rw [hPc] at hCall
    obtain ⟨steps2, entry, ent⟩ :=
      spec.moveAndCall assumptions
        ⟨code, code.init, mid, pref.length, reaches, lp.frame, spec.laws.pc_withPc final _,
          spec.initMoveAt hPre _, hCall⟩
    refine
      ⟨steps2, entry, ent.fewer, ent.pos, ent.fewer, ent.ran, ?_, ent.world, ent.bytes, ent.within⟩
    rw [loopPc, hPc]
    exact ent.entered

/-- Runs the prologue prefix and enters `init`, handling both `initPreloaded = true` and `false`. -/
private theorem initEnters_of {run : HeadlineRun} (assumptions : run.Assumptions L.target)
    (code : ReactorCode L run) (reaches : code.CallReaches code.init) :
    InitEnters code
      (codeAddr code.placement code.asm (spec.loopPc (run.rootBytes L.width)) L.wordBits) := by
  obtain ⟨final, ⟨lp⟩⟩ := spec.liftPrefix assumptions code
  let mid :=
    L.withPc final
      (codeAddr code.placement code.asm (spec.prefixInstrs (run.rootBytes L.width)).length
        L.wordBits)
  obtain ⟨steps2, entry, hTailRest⟩ := spec.initCall_tail assumptions reaches lp
  obtain ⟨hFewer2, ent⟩ := hTailRest
  have := lp.fewer
  have := ent.pos
  have := (spec.stackFits assumptions code).root
  have := spec.initStepsLe (run.rootBytes L.width)
  exact
    ⟨lp.steps + steps2, entry, by omega, by omega, by
      rw [Backend.SelTarget.stepN_add, lp.ran, Option.bind_some]
      exact ent.ran, ent.entered,
      ent.world.trans ((spec.laws.world_withPc final _).trans lp.pro.world),
      (Memory.readBytes_congr fun _ _ =>
            (ent.bytes _ (Nat.le_add_right _ _)).trans
              (congrFun (congrArg Memory.bytes (spec.laws.mem_withPc final _)) _)).trans
        lp.pro.rootZero,
      SpWithin.append (lp.within.widen (Nat.sub_le _ _) (Nat.le_refl _))
        ⟨mid, lp.ran, ent.within.widen (Nat.le_refl _) (by omega)⟩⟩

/-- Builds `ReactorRun L` once from any Linux ELF `ReactorRunSpec L`. -/
public def toReactorRun : ReactorRun L where
  loopAddr {run} code :=
    codeAddr code.placement code.asm (spec.loopPc (run.rootBytes L.width)) L.wordBits
  stepRet {run} code :=
    codeAddr code.placement code.asm (spec.stepRetPc (run.rootBytes L.width)) L.wordBits
  tailSteps _ := 1
  frameHoldsRoot := spec.frameHoldsRoot
  start {run} assumptions := by
    obtain ⟨_, _, hRest⟩ := load_stack (L := L) assumptions.loads spec.isElfLinux
    obtain ⟨_, hPtr, _⟩ := hRest
    exact ⟨spec.startRunning _, spec.startWorld _, by rw [spec.startSp, hPtr]⟩
  initEnters {run} assumptions code reaches := spec.initEnters_of assumptions code reaches
  stepEnters {run} assumptions code reaches := by
    intro state frame atLoop
    have hBound := spec.stepStepsLe (run.rootBytes L.width)
    obtain ⟨steps, entry, ent⟩ :=
      spec.moveAndCall assumptions
        ⟨code, code.step, state, spec.loopPc (run.rootBytes L.width) + 1, reaches, frame,
          atLoop.trans (spec.labelAddrEq code), by
          simpa [loopPc, Nat.add_assoc] using spec.tailAt (run.stub L.width) 2, by
          rw [code.stepSym]
          simpa [loopPc, Nat.add_assoc] using spec.tailAt (run.stub L.width) 3⟩
    have hFewer := ent.fewer
    exact ⟨steps, entry, ent.pos, by omega, ent.ran, ent.entered, ent.world, ent.bytes, ent.within⟩
  stepReturns {run} assumptions code := by
    intro state frame atRet
    let loop := codeAddr code.placement code.asm (spec.loopPc (run.rootBytes L.width)) L.wordBits
    have hSp := spec.rootSpIn assumptions frame
    have hSpNext : L.SpIn (run.rootAddr L) (run.rootAddr L) (L.withPc state loop) :=
      hSp.of_sp (congrFun (spec.laws.regs_withPc state loop) L.sp)
    obtain ⟨steps, hLe, hPair⟩ := (spec.loopBack code state frame atRet).within hSp hSpNext
    obtain ⟨hRan, hWithin⟩ := hPair
    exact
      ⟨steps, L.withPc state loop, hLe, hRan, spec.inFrame_withPc frame loop,
        spec.laws.pc_withPc state loop, spec.laws.world_withPc state loop,
        spec.laws.mem_withPc state loop, hWithin⟩

/-- `toReactorRun`'s `loopAddr` is `codeAddr` at `spec.loopPc`. -/
public theorem toReactorRun_loopAddr {run : HeadlineRun} (code : ReactorCode L run) :
    spec.toReactorRun.loopAddr code =
      codeAddr code.placement code.asm (spec.loopPc (run.rootBytes L.width)) L.wordBits :=
  (rfl)

/-- `toReactorRun`'s `stepRet` is `codeAddr` at `spec.stepRetPc`. -/
public theorem toReactorRun_stepRet {run : HeadlineRun} (code : ReactorCode L run) :
    spec.toReactorRun.stepRet code =
      codeAddr code.placement code.asm (spec.stepRetPc (run.rootBytes L.width)) L.wordBits :=
  (rfl)

/-- `toReactorRun`'s `tailSteps` is identically `1`. -/
public theorem toReactorRun_tailSteps (rootBytes : Nat) :
    spec.toReactorRun.tailSteps rootBytes = 1 :=
  (rfl)

end ReactorRunSpec

end Millipede.Link
