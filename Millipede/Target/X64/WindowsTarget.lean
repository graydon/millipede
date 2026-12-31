module

public import Millipede.Target.X64.WindowsProofs
public import Millipede.Target.X64.LinkFacts
public import Millipede.Link.CHeadline
public import Millipede.Link.ImportLink
public import Millipede.Backend.OsProofs
import Millipede.Target.X64.SelOk
import Millipede.Target.X64.StubExec
import Millipede.Backend.SelOverlay
import Millipede.Link.Realise

/-!
# Windows target lifting and runtime service stub realisation

Lifts `X64.target` laws, instruction-selection patterns, and single-step lemmas to `windowsTarget`
via `SelTarget.Overlay`, establishes per-step event tracking for `windowsStep`, and proves
`callServiceStub_realises` showing that placed Windows runtime stubs `__mp_read`, `__mp_write`,
and `__mp_exit` realise `windowsServiceCalls` within 30 steps.
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

/-! ## Target lifting and Windows step laws -/

/-- No loaded PE import entry lies inside `[addr, addr + count)`. -/
@[expose]
public def windowsImportFree (imports : List Loader.LoadedImport) (addr count : Nat) : Bool :=
  Link.importFree imports addr count

/-- Selection target for `x86_64-windows` whose execution steps via `windowsStep`. -/
@[expose]
public def windowsTarget : Backend.SelTarget :=
  { X64.target with
    Env := MachEnv × Loader.Loaded
    oracle := fun env => env.1.oracle
    syscalls := fun env => env.1.syscalls
    executable := fun env addr count =>
      executable env.1 addr count && windowsImportFree env.2.imports addr count
    cCall := fun env addr => X64.target.cCall env.1 addr
    cHiddenAt := fun env addr => X64.target.cHiddenAt env.1 addr
    step := fun env state => windowsStep env.1 env.2 state }

/-- A successful `kernel32Call` ends in a `GetStdHandle`, `ReadFile`/`WriteFile`, or `ExitProcess`
outcome. This is proof-only evidence. -/
private inductive Kernel32Outcome (env : MachEnv) (state next : MachState) : Prop
  |
  getStd (mem : next.mem = state.mem) (world : next.world = state.world)
    (exitStatus : next.exitStatus = state.exitStatus)
  |
  transfer (num : Nat) (args : List (BitVec 64)) (called counted : MachState) (addr : Nat)
    (val : Option (BitVec 64)) (num01 : num = 0 ∨ num = 1)
    (sysEq : systemCall env state num args = some called)
    (storeEq : called.storeAt 4 addr val = some counted) (memEq : next.mem = counted.mem)
    (worldEq : next.world = counted.world) (exitEq : next.exitStatus = counted.exitStatus)
  | exit (args : List (BitVec 64)) (sysEq : systemCall env state 60 args = some next)

/-- Every successful `kernel32Call` either leaves memory, world, and exit status unchanged, performs
Linux syscall `0` or `1` and stores the byte count, or performs Linux syscall `60`. -/
private theorem kernel32Call_cases {env : MachEnv} {handles : List Nat} {sym : String}
    {state next : MachState} (h : kernel32Call env handles sym state = some next) :
    Kernel32Outcome env state next := by
  unfold kernel32Call at h
  simp only [bind, pure, Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  split at h
  · simp at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, h⟩ := h
  by_cases h1 : sym = "GetStdHandle"
  · subst h1
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨_, _, hnext⟩ := h
    cases hnext
    exact .getStd rfl rfl rfl
  · by_cases h2 : sym = "ReadFile" ∨ sym = "WriteFile"
    · rcases h2 with rfl | rfl <;>
        · simp only [Option.bind_eq_some_iff] at h
          obtain ⟨_, _, h⟩ := h
          obtain ⟨_, _, h⟩ := h
          obtain ⟨_, _, h⟩ := h
          obtain ⟨_, _, h⟩ := h
          split at h
          · simp at h
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨_, _, h⟩ := h
          obtain ⟨called, hsys, h⟩ := h
          obtain ⟨r9, _, h⟩ := h
          obtain ⟨counted, hst, hnext⟩ := h
          cases hnext
          exact
            .transfer _ _ called counted r9.toNat (called.regs .rax) (by simp) hsys hst rfl rfl rfl
    · by_cases h3 : sym = "ExitProcess"
      · subst h3
        obtain ⟨_, _, hsys⟩ := Option.bind_eq_some_iff.mp h
        exact .exit _ hsys
      · simp [show sym ≠ "ReadFile" from fun hs => h2 (.inl hs),
          show sym ≠ "WriteFile" from fun hs => h2 (.inr hs)] at h

/-- Witness that `state.rip` lies in `[addr, addr + count)`. This is proof-only evidence. -/
private structure PcInRange (state : MachState) (addr count : Nat) : Prop where
  /-- lower bound on `state.rip` -/
  lo : addr ≤ state.rip.toNat
  /-- upper bound on `state.rip` -/
  hi : state.rip.toNat < addr + count

/-- On an import-free instruction range, `windowsStep` agrees with `X64.step`. -/
private theorem windowsStep_eq_on_guard {env : MachEnv} {loaded : Loader.Loaded} {state : MachState}
    {addr count : Nat} (hfree : windowsImportFree loaded.imports addr count = true)
    (hrange : PcInRange state addr count) : windowsStep env loaded state = step env state := by
  unfold windowsStep step
  cases state.exitStatus.isSome with
  | true => simp
  | false =>
    have hnone : loaded.imports.find? (fun imp => BitVec.ofNat 64 imp.entry == state.rip) = none :=
      List.find?_eq_none.mpr fun imp himp heq => by
        have hfree' := List.all_eq_true.mp hfree imp himp
        have hin : Backend.inRange addr count (BitVec.ofNat 64 imp.entry).toNat = true := by
          rw [beq_iff_eq.mp heq]
          simp only [Backend.inRange, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hrange.lo, hrange.hi⟩
        simp_all
    simp [hnone]

/-- `windowsStep` preserves read-only memory and memory regions. -/
private theorem windowsStep_kept {env : MachEnv} {loaded : Loader.Loaded} {state next : MachState}
    (stepped : windowsStep env loaded state = some next) :
    SelTarget.MemKept state.mem next.mem := by
  simp only [windowsStep] at stepped
  split at stepped
  · cases stepped
  split at stepped
  · exact X64.Sel.laws.step_kept env state next stepped
  · cases kernel32Call_cases stepped with
    | getStd hm _ _ =>
      rw [hm]
      exact SelTarget.MemKept.refl _
    | transfer _num _args _called _counted _addr _val _num01 hsys hst hm _hw
      _hex =>
      rw [hm]
      exact (memKept_of_systemCall hsys).trans (MemKept.of_storeAt hst).1
    | exit _ hsys => exact memKept_of_systemCall hsys

/-- Overlay constructing `windowsTarget` from `X64.target` and `windowsStep`. -/
private def windowsOverlay : SelTarget.Overlay X64.target where
  Extra := Loader.Loaded
  guard loaded addr count := windowsImportFree loaded.imports addr count
  step := windowsStep
  step_eq_on_guard _ _ _ _ _ hfree hlo hhi := windowsStep_eq_on_guard hfree ⟨hlo, hhi⟩
  step_kept _ _ _ _ stepped := windowsStep_kept stepped
  nonLabel_offset_lt placement instrs asm bytes pc instr hasm hpatch hget hnl :=
    nonLabel_offset_lt (code := ⟨placement, instrs, asm, bytes⟩)
      ⟨X64.AsmOut.layout_of_holds asm instrs (X64.assemble_holds instrs asm hasm), hpatch⟩ hget
      fun l hl => hnl l (congrArg ctlOf hl)
  label_offset_eq instrs asm pc instr l hasm hget hlabel := by
    have hok :=
      (X64.AsmOut.layout_of_holds asm instrs (X64.assemble_holds instrs asm hasm)).instrOk pc instr
        hget
    cases instr <;> simp [X64.target, ctlOf] at hlabel
    simp only [AsmOut.instrOk, Bool.and_eq_true, beq_iff_eq] at hok
    exact hok.1
  base_codeStep env placement instrs asm state pc next placed running hrip hstep :=
    X64.Sel.codeStep { env, placement, instrs, asm, state, pc, next }
      { placed, running, rip := hrip, stepped := hstep }

/-- `windowsTarget.labelIndex` agrees pointwise with `X64.target.labelIndex`. -/
public theorem labelIndex_pt (instrs : List Instr) (l : Nat) :
    windowsTarget.labelIndex instrs l = X64.target.labelIndex instrs l :=
  congrFun (congrFun windowsOverlay.labelIndex_eq instrs) l

/-- Each assembled instruction of `windowsTarget` runs as `stepCode` in at most one
`windowsStep`. -/
public theorem windows_codeStep {s : X64.Sel.CodeStepSite windowsTarget}
    (ready : X64.Sel.CodeStepReady s) :
    windowsTarget.RunsToIn s.env s.state
      (windowsTarget.withPc s.next.state (SelTarget.codeAddr s.placement s.asm s.next.pc)) 1 :=
  windowsOverlay.codeStep X64.Sel.laws (site :=
    ⟨s.env, s.placement, s.instrs, s.asm, s.state, s.pc, s.next⟩)
    ⟨ready.placed, ready.running, ready.rip, ready.stepped⟩

/-- Machine laws for `windowsTarget`, lifted from `X64.Sel.laws`. -/
public theorem windows_laws : windowsTarget.Laws :=
  windowsOverlay.laws X64.Sel.laws

/-- Every plain instruction of `windowsTarget` takes at most one `windowsStep`. -/
public theorem windows_oneStep : windowsTarget.OneStep :=
  windowsOverlay.oneStep X64.Sel.laws

/-- `X64.target.RunsIn` lifts to `windowsTarget.RunsIn`. -/
public theorem lift_runsIn {low high : Nat} {code : List Instr} {state next : MachState}
    (run : X64.target.RunsIn low high code state next) :
    windowsTarget.RunsIn low high code state next :=
  windowsOverlay.runsIn_lift run

/-- Instruction-selection pattern correctness for `windowsTarget`, lifted from `X64.Sel.patterns`. -/
public theorem windows_patterns : windowsTarget.Patterns :=
  windowsOverlay.patterns X64.Sel.laws X64.Sel.patterns

/-- Instruction selection correctness within a step bound on `windowsTarget`. -/
public theorem windows_select_within : windowsTarget.SelectCorrectWithin :=
  windowsOverlay.selectCorrectWithin X64.Sel.laws X64.Sel.patterns

/-! ## Events and runtime service stub realisation -/

/-- A Linux `systemCall` appends a single valid `StepEvents` event matching `called.exitStatus`. -/
private theorem systemCall_events {env : MachEnv} {state called : MachState} {num : Nat}
    {args : List (BitVec 64)}
    (hsys : systemCall { env with syscalls := SyscallSpec.linux } state num args = some called)
    (hn64 : num < 2 ^ 64) :
    ∃ event,
      called.world = state.world ++ [event] ∧ Link.StepEvents [event] called.exitStatus.isSome := by
  simp only [systemCall, bind, Option.bind_eq_some_iff, pure] at hsys
  obtain ⟨effect, heff, hsys'⟩ := hsys
  have hmem : called.world = effect.world ∧ called.exitStatus = effect.exitStatus := by
    split at hsys'
    · cases hsys'
    cases hbuf : effect.buffers.output <;> simp only [hbuf, Option.some.injEq] at hsys' <;>
      rw [← hsys'] <;>
      exact ⟨rfl, rfl⟩
  simp only [linuxSyscall, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at heff
  obtain ⟨numBv, hnum, h1⟩ := heff
  obtain ⟨_, _, h2⟩ := h1
  obtain ⟨_, _, h3⟩ := h2
  obtain ⟨_, hperf, h4⟩ := h3
  obtain ⟨_, _, hEffEq⟩ := h4
  have hnumEq : numBv = BitVec.ofNat 64 num := by simpa using hnum.symm
  obtain ⟨d, hu⟩ :=
    SelTarget.perform_unpacked (c := ⟨SyscallSpec.linux, env.oracle, state.world, state.mem, _⟩)
      hperf
  have hname : d.call.call.name = .syscall num := by
    rw [hu.callShape.nameEq, (List.cons.inj hu.callShape.argsEq).1.symm, hnumEq, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn64]
  have hexits : called.exitStatus.isSome = linuxSyscallExits num := by
    rw [hmem.2, ← hEffEq]
    cases hEx : linuxSyscallExits num <;>
      simp [hnumEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, hEx]
  refine
    ⟨d.call,
      hmem.1.trans
        (by
          rw [← hEffEq]
          exact hu.callShape.worldEq),
      ?_⟩
  simp only [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, hname, hexits]
  cases linuxSyscallExits num <;> simp

/-- Every step of `windowsStep` under `SyscallSpec.linux` appends valid `StepEvents` to `world`. -/
public theorem windowsStep_events {env : MachEnv} (hs : env.syscalls = SyscallSpec.linux)
    {loaded : Loader.Loaded} {state next : MachState}
    (stepped : windowsStep env loaded state = some next) :
    state.exitStatus = none ∧
      ∃ events,
        next.world = state.world ++ events ∧ Link.StepEvents events next.exitStatus.isSome := by
  unfold windowsStep at stepped
  cases hrun : state.exitStatus with
  | some _ => simp [hrun] at stepped
  | none =>
    simp only [hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at stepped
    split at stepped
    · have h := X64.step_events stepped
      rwa [hrun] at h
    · refine ⟨rfl, ?_⟩
      cases kernel32Call_cases stepped with
      | getStd _ hw hex =>
        exact ⟨[], by simp [hw], by simp [Link.StepEvents, Link.Reactor.cutAtExit, hex, hrun]⟩
      | transfer num _args _called _counted _addr _val h01 hsys hst _ hm
        hex =>
        obtain ⟨ev, hwev, hstepEv⟩ :=
          systemCall_events (by rwa [← hs]) (by rcases h01 with h | h <;> rw [h] <;> decide)
        have hmk := MemKept.of_storeAt hst
        exact ⟨[ev], by rw [hm, hmk.2.2, hwev], by rwa [hex, hmk.2.1]⟩
      | exit _
        hsys =>
        obtain ⟨ev, hwev, hstepEv⟩ := systemCall_events (by rwa [← hs]) (by decide)
        exact ⟨[ev], hwev, hstepEv⟩

/-- An ended Windows process takes no step. -/
public theorem windowsStep_ended {env : MachEnv} {loaded : Loader.Loaded} {state : MachState}
    (halted : state.exitStatus.isSome = true) : windowsStep env loaded state = none := by
  simp [windowsStep, halted]

/-- Maps `__mp_read`, `__mp_write`, and `__mp_exit` to Linux syscall numbers `0`, `1`, and `60`. -/
@[expose]
public def windowsService (sym : String) : Option Nat :=
  ((Os.windows.serviceCalls.getD []).find? (·.2 == sym)).map (·.1)

/-- Exhaustive cases for `windowsService sym = some num`. -/
public theorem windowsService_cases {sym : String} {num : Nat} (h : windowsService sym = some num) :
    (num = 0 ∧ sym = "__mp_read") ∨
      (num = 1 ∧ sym = "__mp_write") ∨ (num = 60 ∧ sym = "__mp_exit") := by
  obtain ⟨pair, hf, rfl⟩ := Option.map_eq_some_iff.mp h
  have hs : pair.2 = sym := by simpa using List.find?_some hf
  have hm := List.mem_of_find?_eq_some hf
  simp only [Os.windows, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h0 | h1 | h60 <;> rw [‹pair = _›] at hs ⊢ <;> simp [hs.symm]

/-- Membership in `Os.windows`'s service-call symbol list is equivalent to `windowsService`
returning `some`. -/
public theorem windowsService_mem_iff {sym : String} :
    sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd ↔ ∃ num, windowsService sym = some num :=
  ⟨fun h => by
    simp only [Os.windows, Option.getD_some, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact ⟨_, rfl⟩, fun ⟨_, h⟩ => by
    rcases windowsService_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide⟩

/-- The three Windows runtime functions resolve to Linux syscalls on `oracle` when `read` and `write`
use standard streams with `fd < 3` and 32-bit lengths below `2 ^ 32`, while all other symbols defer
to `calls`. -/
@[expose]
public def windowsServiceCalls (oracle : Oracle) (calls : CallEnv 64) (sym : String) (world : World)
    (args : List (BitVec 64)) (mem : Memory) : Option (CallOutcome 64) :=
  match windowsService sym with
  | some number =>
    if ∃ arity, linuxSyscallArity number = some arity ∧ args.length = arity then
      if number = 60 ∨ ∃ fd buf len, args = [fd, buf, len] ∧ fd.toNat < 3 ∧ len.toNat < 2 ^ 32 then
        SyscallSpec.linux.perform oracle world mem (BitVec.ofNat 64 number :: args)
      else none
    else none
  | none => calls sym world args mem

/-- Data and proofs showing that a Windows runtime function, `__mp_read`, `__mp_write`, or
`__mp_exit`, is placed in `code` at `placement.codeBase` with its kernel32 calls resolved to
`loaded.imports`. This mixes data and proofs. -/
public structure RuntimeStubPlaced (loaded : Loader.Loaded) (code : List CodePiece)
    (placement : Placement) (number : Nat) where
  /-- runtime function symbol name -/
  symbol : String
  /-- instruction list of the runtime function -/
  instrs : List Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut
  /-- patched machine bytes for `placement` -/
  bytes : List UInt8
  /-- `number` maps to `symbol` in `Os.windows.serviceCalls` -/
  service : (Os.windows.serviceCalls.getD []).lookup number = some symbol
  /-- `symbol` maps to `instrs` in `runtimeFns` -/
  runtimeFn : runtimeFns.lookup symbol = some instrs
  /-- `instrs` assembles to `asm` -/
  assembled : assemble instrs = .ok asm
  /-- patching `asm` for `placement` produces `bytes` -/
  patched : Backend.patchedBytes placement asm = some bytes
  /-- the patched code slice belongs to `code` -/
  piece : { base := placement.codeBase, bytes := bytes } ∈ code
  /-- every imported symbol resolved by `placement` matches an entry of `loaded.imports` -/
  thunks :
    ∀ sym addr,
      placement.symbolAddr sym = some addr →
        loaded.imports.find? (fun imp => BitVec.ofNat 64 imp.entry == BitVec.ofNat 64 addr) =
          some { symbol := sym, entry := addr }

/-- `windowsRun` equals `windowsTarget.stepN`. -/
private theorem windowsRun_eq_stepN (env : MachEnv) (loaded : Loader.Loaded) :
    ∀ (steps : Nat) (state : MachState),
      windowsRun env loaded steps state = windowsTarget.stepN (env, loaded) steps state
  | 0, _ => rfl
  | steps + 1, state => by
    dsimp only [windowsRun, SelTarget.stepN, windowsTarget]
    cases windowsStep env loaded state with
    | none => rfl
    | some nxt => exact windowsRun_eq_stepN env loaded steps nxt

/-- A writable or readable range in `linMem` transfers to `machMem` under `MemView`. -/
private theorem memView_access_range {linMem machMem : Memory} {mask : Nat → Bool}
    (hview : MemView linMem machMem mask) {addr len : Nat} :
    (linMem.writable addr len = true → machMem.writable addr len = true) ∧
      (linMem.readable addr len = true → machMem.readable addr len = true) :=
  ⟨fun hw => by
    simp only [Memory.writable, List.all_eq_true, List.mem_range]
    intro i hi
    simpa [Memory.writable] using
      hview.writable (addr + i) (SelTarget.writable_sub hw (by omega) (by omega)),
    fun hr => by
    simp only [Memory.readable, List.all_eq_true, List.mem_range] at hr ⊢
    intro i hi
    simpa [Memory.readable] using
      (hview.readable (addr + i) (by simpa [Memory.readable] using hr i hi)).1⟩

/-- A nonempty readable buffer in `linMem` is disjoint from every nonempty hidden stack range
`[lo, lo + n)`. -/
private theorem memView_disjoint_inRange {linMem machMem : Memory} {hidden : Nat → Bool}
    {lo n addr len : Nat} (hview : MemView linMem machMem (fun a => hidden a || inRange lo n a))
    (hr : linMem.readable addr len = true) (hpos : 0 < len) :
    n = 0 ∨ addr + len ≤ lo ∨ lo + n ≤ addr := by
  by_cases hn : n = 0
  · exact .inl hn
  refine .inr (Classical.byContradiction fun hnot => ?_)
  let a := max addr lo
  have hlinRead : linMem.readable a 1 = true := by
    simp only [Memory.readable, List.all_eq_true, List.mem_range] at hr ⊢
    intro j hj
    simpa [show a + j = addr + (a - addr) by omega] using hr (a - addr) (by omega)
  have hnotHid := (hview.readable a hlinRead).2
  simp only [Bool.or_eq_false_iff, Backend.inRange, Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at hnotHid
  rcases hnotHid.2 with hlt | hge <;> omega

/-- Inputs identifying a placed Windows runtime stub and the calling context for
`callServiceStub_realises`. This mixes data and proofs. -/
public structure ServiceStubSite where
  /-- machine execution environment -/
  env : MachEnv
  /-- loaded PE image -/
  loaded : Loader.Loaded
  /-- code pieces in the linked image -/
  code : List CodePiece
  /-- placement of the runtime stub -/
  rtPlacement : Placement
  /-- Linux syscall number, `0`, `1`, or `60` -/
  number : Nat
  /-- underlying call environment for non-service symbols -/
  calls : CallEnv 64
  /-- stack bytes required by the call -/
  need : Nat
  /-- placement witness for the runtime stub -/
  placed : RuntimeStubPlaced loaded code rtPlacement number

/-- Preconditions for `callServiceStub_realises`. This is proof-only evidence. -/
public structure ServiceStubReady (s : ServiceStubSite) : Prop where
  /-- the environment runs `SyscallSpec.linux` -/
  syscalls : s.env.syscalls = SyscallSpec.linux
  /-- the three standard handles are distinct and fit in 64 bits -/
  handles : RuntimeCall.HandlesReady s.loaded
  /-- every imported thunk entry fits in 64 bits -/
  imp64 : ∀ imp ∈ s.loaded.imports, imp.entry < 2 ^ 64
  /-- the oracle returns 32-bit byte counts for `read` and `write` -/
  oracle32 : ∀ w c, (c.name = .syscall 0 ∨ c.name = .syscall 1) → (s.env.oracle w c).result < 2 ^ 32
  /-- no C entry sits at any symbol resolved by `s.rtPlacement` -/
  noC :
    ∀ sym addr,
      s.rtPlacement.symbolAddr sym = some addr →
        s.env.cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none
  /-- at least 136 bytes of stack room are available -/
  needGe : 136 ≤ s.need

/-- Per-call entry data for a call to a Windows runtime service stub. This is data. -/
private structure ServiceCallData where
  /-- machine state at entry to the stub -/
  entry : MachState
  /-- stack pointer at entry -/
  sp : BitVec 64
  /-- return address on the stack -/
  retAddr : BitVec 64
  /-- argument words passed to the stub -/
  args : List (BitVec 64)
  /-- Lin memory view before the call -/
  linMem : Memory
  /-- hidden memory mask -/
  hidden : Nat → Bool
  /-- syscall outcome on `linMem` -/
  outcome : CallOutcome 64

/-- Per-call preconditions linking `ServiceStubSite` and `ServiceCallData`. This is proof-only
evidence. -/
private structure ServiceCallReady (s : ServiceStubSite) (c : ServiceCallData) : Prop where
  /-- `s.number` is one of `0`, `1`, or `60` -/
  numSet : s.number = 0 ∨ s.number = 1 ∨ s.number = 60
  /-- `read`/`write` arguments use standard streams and 32-bit lengths -/
  bounds : s.number = 60 ∨ ∃ fd buf len, c.args = [fd, buf, len] ∧ fd.toNat < 3 ∧ len.toNat < 2 ^ 32
  /-- `c.args` matches the Linux syscall arity of `s.number` -/
  arityOk : ∃ arity, linuxSyscallArity s.number = some arity ∧ c.args.length = arity
  /-- the linked code pieces reside in `c.entry.mem` -/
  codeIn : windowsTarget.CodeIn (s.env, s.loaded) c.entry.mem s.code
  /-- `c.entry` satisfies the calling convention entry contract -/
  entryOk : windowsTarget.EntryOk s.rtPlacement.codeBase false c.args c.retAddr s.need c.entry c.sp
  /-- `c.linMem` is a view of `c.entry.mem` outside the call's stack frame -/
  view :
    MemView c.linMem c.entry.mem
      (fun a => c.hidden a || inRange (c.sp.toNat + windowsTarget.retBytes - s.need) s.need a)
  /-- every byte in `c.entry` is defined -/
  undef : ∀ a, c.entry.undef a = false
  /-- `SyscallSpec.linux.perform` succeeds on `c.linMem` with `c.outcome` -/
  call :
    SyscallSpec.linux.perform s.env.oracle c.entry.world c.linMem
        (BitVec.ofNat 64 s.number :: c.args) =
      some c.outcome

/-- `windowsTarget.EntryOk` places the return address at `[c.sp]`. -/
private theorem entryOk_retAt {s : ServiceStubSite} {c : ServiceCallData}
    (hentry :
      windowsTarget.EntryOk s.rtPlacement.codeBase false c.args c.retAddr s.need c.entry c.sp) :
    c.entry.loadAt 8 c.sp.toNat = some (some c.retAddr) := by
  have hr := hentry.retAt
  change
    (c.entry.addr (Sel.slotMem 0)).bind (fun a => (c.entry.loadAt 8 a).bind id) =
      some c.retAddr at hr
  rw [show c.entry.addr (Sel.slotMem 0) = some c.sp.toNat by
      simp [MachState.addr, show c.entry.regs .rsp = some c.sp from hentry.spAt, Sel.slotMem],
    Option.bind_some] at hr
  cases hld : c.entry.loadAt 8 c.sp.toNat <;> simp_all

/-- Extracts linear-memory accessibility for a Linux `read` or `write` service call. -/
private theorem callServiceStub_bufAcc {s : ServiceStubSite} {c : ServiceCallData}
    {fd buf len : BitVec 64} (cReady : ServiceCallReady s c) (hArgsEq : c.args = [fd, buf, len]) :
    (s.number = 0 → c.linMem.writable buf.toNat len.toNat = true) ∧
      (s.number = 1 → c.linMem.readable buf.toNat len.toNat = true) := by
  have hcall := cReady.call
  rw [hArgsEq] at hcall
  have hof (n : Nat) (hn : s.number = n) (hlt : n < 2 ^ 64) :
    (SyscallSpec.linux.buffers n [fd.toNat, buf.toNat, len.toNat]).accessible
        [fd.toNat, buf.toNat, len.toNat] c.linMem =
      true := by
    rw [hn] at hcall
    simp only [SyscallSpec.perform, List.map_cons, List.map_nil] at hcall
    split at hcall
    · rename_i h
      simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] using h
    · cases hcall
  exact
    ⟨fun hn => by
      simpa [SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.accessible, SyscallBuffers.writes,
        Buffer.ofSlot, Buffer.addr] using hof 0 hn (by decide),
      fun hn => by
      simpa [SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.accessible, SyscallBuffers.writes,
        Buffer.ofSlot, Buffer.addr] using hof 1 hn (by decide)⟩

/-- A call to a Windows runtime service stub satisfies `RuntimeCall.ArgsReady`, and its ABI argument
registers match `c.args`. -/
private theorem callServiceStub_args {s : ServiceStubSite} {c : ServiceCallData}
    (sReady : ServiceStubReady s) (cReady : ServiceCallReady s c) :
    RuntimeCall.ArgsReady
        ⟨s.number, { s.env with cEntries := [] }, s.loaded, s.rtPlacement, c.entry⟩ ∧
      (if s.number = 60 then [(c.entry.regs .rdi).getD 0]
        else [(c.entry.regs .rdi).getD 0, (c.entry.regs .rsi).getD 0, (c.entry.regs .rdx).getD 0]) =
        c.args := by
  have hentry := cReady.entryOk
  have hview := cReady.view
  have hundef := cReady.undef
  dsimp only [windowsTarget, X64.target] at hentry hview hundef
  have hargRegs := hentry.args.regArgs
  obtain ⟨arity, har, hlen⟩ := cReady.arityOk
  rcases cReady.bounds with h60 | ⟨fd, buf, hRest⟩
  · rw [h60] at har
    simp only [linuxSyscallArity, linuxBufferSlots, Option.map_some, Option.some.injEq] at har
    rcases hargs : c.args with _ | ⟨a0, _ | _⟩ <;> simp [hargs] at hlen <;> try omega
    have h0 : c.entry.regs .rdi = some a0 := by
      have hp : 0 < c.args.length := by simp [hargs]
      simpa [hargs] using
        (show c.entry.regs .rdi = some (c.args[0]'hp) from hargRegs 0 (by decide) hp)
    exact ⟨⟨by simp [h0], fun hne => absurd h60 hne⟩, by simp [h60, h0]⟩
  · obtain ⟨len, hArgsEq, hBnds⟩ := hRest
    have hne : s.number ≠ 60 := fun h60 => by
      rw [h60] at har
      rw [hArgsEq] at hlen
      simp [linuxSyscallArity, linuxBufferSlots] at har hlen
      omega
    have hlen3 : c.args.length = 3 := by simp [hArgsEq]
    have h0 : c.entry.regs .rdi = some fd := by
      simpa [hArgsEq] using
        (show c.entry.regs .rdi = some c.args[0] from hargRegs 0 (by decide) (by omega))
    have h1 : c.entry.regs .rsi = some buf := by
      simpa [hArgsEq] using
        (show c.entry.regs .rsi = some c.args[1] from hargRegs 1 (by decide) (by omega))
    have h2 : c.entry.regs .rdx = some len := by
      simpa [hArgsEq] using
        (show c.entry.regs .rdx = some c.args[2] from hargRegs 2 (by decide) (by omega))
    have hnum01 : s.number = 0 ∨ s.number = 1 :=
      cReady.numSet.elim .inl fun h => h.elim .inr (fun h60 => absurd h60 hne)
    obtain ⟨hacc0, hacc1⟩ := callServiceStub_bufAcc cReady hArgsEq
    refine
      ⟨⟨by simp [h0], fun _ =>
          ⟨⟨fd, buf, len⟩,
            ⟨h0, hBnds.1, h1, h2, hBnds.2, fun hn0 => (memView_access_range hview).1 (hacc0 hn0),
              fun hn1 =>
              ⟨(memView_access_range hview).2 (hacc1 hn1), by simp [MachState.anyUndef, hundef]⟩,
              fun rsp hrsp hpos => by
              rw [← Option.some.inj (hentry.spAt.symm.trans hrsp)]
              have hneed := sReady.needGe
              have hneedLe : s.need ≤ c.sp.toNat := hentry.stackRoom.1
              have hdisj :=
                memView_disjoint_inRange hview
                  (hnum01.elim (fun h => Memory.readable_of_writable (hacc0 h)) hacc1) hpos
              dsimp only
              omega⟩⟩⟩,
        by simp [hne, h0, h1, h2, hArgsEq]⟩

/-- A call to a Windows runtime service stub establishes `RuntimeCall.Entered`. -/
private theorem callServiceStub_entered {s : ServiceStubSite} {c : ServiceCallData}
    (sReady : ServiceStubReady s) (cReady : ServiceCallReady s c) :
    RuntimeCall.Entered
      ⟨s.number, { s.env with cEntries := [] }, s.loaded, s.rtPlacement, c.entry⟩ := by
  have hneed := sReady.needGe
  have hentry := cReady.entryOk
  have hcp := cReady.codeIn _ s.placed.piece
  have hfetch := (Bool.and_eq_true _ _ |>.mp hcp.fetchable)
  have hsp8 : c.sp.toNat % 16 = 8 := by
    have hal := hentry.aligned
    change (c.sp.toNat + 8) % 16 = 0 at hal
    omega
  have hroom := hentry.stackRoom
  change s.need ≤ c.sp.toNat ∧ c.entry.mem.writable (c.sp.toNat + 8 - s.need) s.need = true at hroom
  refine
    { code :=
        ⟨⟨s.placed.symbol, s.placed.instrs, s.placed.asm, s.placed.bytes⟩,
          ⟨s.placed.service, s.placed.runtimeFn, s.placed.assembled, s.placed.patched, hcp.bytesAt,
            hfetch.1, hentry.pc, hcp.noWrap, hcp.readOnly, fun off hoff =>
            List.find?_eq_none.mpr fun imp himp heq => by
              dsimp only at hoff
              have h1 := List.all_eq_true.mp hfetch.2 imp himp
              have h2 := sReady.imp64 imp himp
              have hnw : s.rtPlacement.codeBase + s.placed.bytes.length < 2 ^ 64 := hcp.noWrap
              have hb := congrArg BitVec.toNat (beq_iff_eq.mp heq)
              simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2,
                Nat.mod_eq_of_lt (by omega : s.rtPlacement.codeBase + off < 2 ^ 64)] at hb
              simp [Backend.inRange, Nat.mod_eq_of_lt h2] at h1
              omega⟩⟩
      thunks := s.placed.thunks
      machine := ⟨hentry.running, rfl, sReady.syscalls⟩
      stack :=
        ⟨c.sp, c.retAddr,
          ⟨hentry.spAt, hsp8, by omega, hentry.noWrap,
            SelTarget.writable_sub hroom.2 (by omega) (by omega), entryOk_retAt hentry⟩⟩
      args := (callServiceStub_args sReady cReady).1
      saved := hentry.keptDefined
      handles := sReady.handles }

/-- Witness that a non-exiting Windows service call has been realised and matched to `PerformView`.
This is proof-only evidence. -/
private structure ServiceRetReady (s : ServiceStubSite) (c : ServiceCallData)
    (out' : CallOutcome 64) (res : RuntimeCall.RealisedOut) : Prop where
  /-- entry call preconditions for `c` -/
  callReady : ServiceCallReady s c
  /-- syscall number is `0` or `1` -/
  num01 : s.number = 0 ∨ s.number = 1
  /-- linear/machine `PerformView` for the syscall -/
  pv :
    SelTarget.PerformView SyscallSpec.linux s.env.oracle c.entry.world c.linMem c.entry.mem
      (fun a => c.hidden a || inRange (c.sp.toNat + windowsTarget.retBytes - s.need) s.need a)
      (BitVec.ofNat 64 s.number :: c.args) c.outcome out'
  /-- runtime outcome equals the translated view outcome -/
  outEq : res.outcome = out'
  /-- runtime stub execution satisfies `RuntimeCall.Realised` -/
  realised :
    RuntimeCall.Realised ⟨s.number, s.env, s.loaded, s.rtPlacement, c.entry⟩ res.steps res.final
      res.outcome res.event

/-- Extracts the single 32-bit return value word from a non-exiting Windows service call event. -/
private theorem callServiceStub_retEvent {s : ServiceStubSite} {c : ServiceCallData}
    {out' : CallOutcome 64} {res : RuntimeCall.RealisedOut} (sReady : ServiceStubReady s)
    (h : ServiceRetReady s c out' res) :
    c.outcome.results = [BitVec.ofNat 64 res.event.answer.result] ∧
      res.event.answer.result < 2 ^ 32 := by
  have hperf' := h.pv.perform
  unfold SyscallSpec.perform at hperf'
  simp only at hperf'
  split at hperf'
  · simp only [Option.some.injEq] at hperf'
    have hwOut := h.realised.outcomeWorld
    rw [h.outEq] at hwOut
    have hevEq : res.event = { call := _, answer := s.env.oracle c.entry.world _ } :=
      (List.cons.inj
          (List.append_cancel_left
            (hwOut.symm.trans
              (by simpa [World.callExtern] using (congrArg CallOutcome.world hperf').symm)))).1
    refine
      ⟨by
        rw [← h.pv.results, ← hperf']
        simp [World.callExtern, hevEq], ?_⟩
    have hname : res.event.call.name = .syscall 0 ∨ res.event.call.name = .syscall 1 := by
      rw [h.realised.eventName]
      rcases h.num01 with hn | hn <;> rw [hn] <;> simp
    rw [show res.event.answer = s.env.oracle c.entry.world res.event.call by rw [hevEq]]
    exact sReady.oracle32 c.entry.world res.event.call hname
  · cases hperf'

/-- Translating a realised non-exit Windows service stub call yields `windowsTarget.ExitOk`. -/
private theorem callServiceStub_retView {s : ServiceStubSite} {c : ServiceCallData}
    {out' : CallOutcome 64} {res : RuntimeCall.RealisedOut} (sReady : ServiceStubReady s)
    (h : ServiceRetReady s c out' res) :
    windowsTarget.ExitOk c.entry c.sp c.retAddr s.need c.hidden c.outcome res.final := by
  have hresEv := callServiceStub_retEvent sReady h
  have h60 : s.number ≠ 60 := by rcases h.num01 with hn | hn <;> rw [hn] <;> decide
  have hfin := h.realised.finish
  simp only [h60, ↓reduceIte] at hfin
  obtain ⟨hrun, hrip, hfin2⟩ := hfin
  obtain ⟨hrsp, hrax, hkept⟩ := hfin2
  have hspAt : c.entry.regs .rsp = some c.sp := h.callReady.entryOk.spAt
  have hrsp0 : (c.entry.regs .rsp).getD 0 = c.sp := by simp [hspAt]
  exact
    { pc := by
        rw [hrsp0, entryOk_retAt h.callReady.entryOk] at hrip
        exact (Option.some.inj (Option.some.inj hrip)).symm
      running := hrun
      spKept := by
        change res.final.regs .rsp = some (c.sp + 8)
        rw [hrsp, hspAt]
        rfl
      kept := hkept
      results := fun i hi _ => by
        obtain rfl : i = 0 := Nat.lt_one_iff.mp (by rwa [hresEv.1] at hi)
        change res.final.regs .rax = some (c.outcome.results[0]'hi)
        simp only [hrax hresEv.2, hresEv.1]
        rfl
      world :=
        h.realised.finalWorld.trans
          (by
            rw [h.outEq]
            exact h.pv.world)
      mem := fun a ha => by
        have hneedGe := sReady.needGe
        have hneedLe : s.need ≤ c.sp.toNat := h.callReady.entryOk.stackRoom.1
        have hmemOut := h.realised.memOutside
        dsimp only at hmemOut
        rw [hrsp0, h.outEq] at hmemOut
        change inRange (c.sp.toNat + 8 - s.need) s.need a = false at ha
        simp only [Backend.inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha
        have ha1 : a < c.sp.toNat + 8 - s.need ∨ c.sp.toNat + 8 ≤ a :=
          ha.elim (fun _ => .inl (by omega)) (fun _ => .inr (by omega))
        have hm1 := hmemOut a (ha1.elim (fun _ => .inl (by omega)) (fun _ => .inr (by omega)))
        cases hhid : c.hidden a
        · rw [ite_eq_right Bool.false_ne_true]
          refine hm1.trans (h.pv.view.agree a ?_)
          simp only [hhid, Backend.inRange, Bool.false_or, Bool.and_eq_false_iff,
            decide_eq_false_iff_not, show windowsTarget.retBytes = 8 from rfl]
          exact ha1.elim (fun _ => .inl (by omega)) (fun _ => .inr (by omega))
        · rw [ite_eq_left rfl]
          exact hm1.trans (h.pv.hiddenEq a (by simp [hhid]))
      regions := h.realised.regions
      defined := fun a => h.realised.undefAll h60 h.callReady.undef a
      readable := fun a ha =>
        ⟨by
          change res.final.mem.readable a 1 = true
          simpa [Memory.readable, h.realised.regions, ← h.pv.regions] using
            (h.pv.view.readable a ha).1,
          by
          have hr2 := (h.pv.view.readable a ha).2
          cases hh : c.hidden a <;> simp_all⟩
      writable := fun a ha => by
        change res.final.mem.writable a 1 = true
        simpa [Memory.writable, h.realised.regions, ← h.pv.regions] using h.pv.view.writable a ha }

/-- Classifies a placed Windows service stub into `(0, "__mp_read")`, `(1, "__mp_write")`, or
`(60, "__mp_exit")`. -/
private theorem placed_service_spec {s : ServiceStubSite} :
    (s.number = 0 ∨ s.number = 1 ∨ s.number = 60) ∧
      windowsService s.placed.symbol = some s.number := by
  have hsvc :
    (s.number = 0 ∧ s.placed.symbol = "__mp_read") ∨
      (s.number = 1 ∧ s.placed.symbol = "__mp_write") ∨
      (s.number = 60 ∧ s.placed.symbol = "__mp_exit") := by
    obtain ⟨_, _, hsplit⟩ := List.lookup_eq_some_iff.mp s.placed.service
    simpa [Os.windows] using
      show (s.number, s.placed.symbol) ∈ Os.windows.serviceCalls.getD []
        by
        rw [hsplit.1]
        exact List.mem_append_right _ List.mem_cons_self
  exact
    ⟨by rcases hsvc with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h], by
      rcases hsvc with ⟨hn, hs'⟩ | ⟨hn, hs'⟩ | ⟨hn, hs'⟩ <;> rw [hs', hn] <;> rfl⟩

/-- Calling a placed Windows runtime function realises the corresponding Linux syscall within 30
steps on `windowsStep`, provided `oracle` returns 32-bit counts for `read`/`write`, `need ≥ 136`,
and `loaded.stdHandles` are 64-bit. -/
public theorem callServiceStub_realises {s : ServiceStubSite} (ready : ServiceStubReady s) :
    windowsTarget.RealisesWithin (s.env, s.loaded) s.code s.rtPlacement.codeBase s.need false
      (some 30)
      (fun _ _ world args mem outcome =>
        windowsServiceCalls s.env.oracle s.calls s.placed.symbol world args mem =
          some outcome) := by
  intro entry sp retAddr args linMem hidden outcome hcodeIn hentry hview hundef hcall
  dsimp only [windowsTarget, X64.target] at entry hcodeIn hentry hview hundef hcall
  obtain ⟨hnumSet, hsvcNum⟩ := placed_service_spec (s := s)
  simp only [windowsServiceCalls, hsvcNum] at hcall
  split at hcall
  case isFalse => cases hcall
  split at hcall
  case isFalse => cases hcall
  rename_i harity hbounds
  let c : ServiceCallData := ⟨entry, sp, retAddr, args, linMem, hidden, outcome⟩
  have cReady : ServiceCallReady s c :=
    ⟨hnumSet, hbounds, harity, hcodeIn, hentry, hview, hundef, hcall⟩
  obtain ⟨out', pv⟩ :=
    SelTarget.perform_view (c :=
      ⟨SyscallSpec.linux, s.env.oracle, entry.world, linMem, BitVec.ofNat 64 s.number :: args⟩)
      (target := ⟨entry.mem, fun a => hidden a || inRange (sp.toNat + 8 - s.need) s.need a⟩) hview
      hcall
  obtain ⟨res, hrunR, hr⟩ :=
    X64.runtimeCall_realises_c ⟨s.number, s.env, s.loaded, s.rtPlacement, entry⟩
      (callServiceStub_entered ready cReady) ready.noC
  have houtEq : res.outcome = out' :=
    Option.some.inj
      (hr.syscall.symm.trans
        (by
          rw [(callServiceStub_args ready cReady).2]
          exact pv.perform))
  refine
    ⟨res.steps, res.final, (windowsRun_eq_stepN s.env s.loaded res.steps entry).symm.trans hrunR,
      ?_, fun k mid hk hstepMid => ?_, fun _ hb => by
      cases hb
      exact hr.stepsBound⟩
  · by_cases h60 : s.number = 60
    · have hfin := hr.finish
      simp only [h60, ↓reduceIte] at hfin
      exact
        .inr
          ⟨hfin, by
            change res.final.world <+: outcome.world
            rw [hr.finalWorld, houtEq, ← pv.world]
            exact List.prefix_refl _, 60, by
            change (res.final.world.getLast?.map (·.call.name)) = some (.syscall 60)
            rw [hr.finalWorld, hr.outcomeWorld]
            simp [hr.eventName, h60], rfl⟩
    · exact
        .inl
          (callServiceStub_retView ready
            ⟨cReady, hnumSet.elim .inl fun h => h.elim .inr fun h' => absurd h' h60, pv, houtEq,
              hr⟩)
  · obtain ⟨spMid, hspMid, hspBounds⟩ :=
      hr.spWithin k mid hk ((windowsRun_eq_stepN s.env s.loaded k entry).trans hstepMid)
    rw [show (entry.regs .rsp).getD 0 = sp
        by
        rw [show entry.regs .rsp = some sp from hentry.spAt]
        rfl] at hspBounds
    have hneedLe : s.need ≤ sp.toNat := hentry.stackRoom.1
    have hneedGe := ready.needGe
    exact
      ⟨spMid, hspMid,
        Nat.le_trans (show sp.toNat + 8 - s.need ≤ sp.toNat - 128 by omega) hspBounds.1,
        hspBounds.2⟩

end Millipede.X64
