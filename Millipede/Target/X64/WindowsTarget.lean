module

public import Millipede.Target.X64.WindowsProofs
public import Millipede.Target.X64.LinkFacts
public import Millipede.Link.CHeadline
public import Millipede.Backend.OsProofs
import Millipede.Target.X64.SelOk
import Millipede.Backend.SelOverlay
import Millipede.Link.Realise

/-!
# Windows target lifting and runtime service stub realisation

Lifts `X64.target` laws, instruction-selection patterns, and single-step lemmas to `windowsTarget`
via `SelTarget.Overlay`, establishes per-step event tracking for `windowsStep`, and proves
`callServiceStub_realises` showing that placed Windows runtime stubs (`__mp_read`, `__mp_write`,
`__mp_exit`) realise `windowsServiceCalls` within 30 steps.
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

/-! ## Target lifting and Windows step laws -/

/-- No loaded PE import entry lies inside `[addr, addr + count)`. -/
@[expose]
public def windowsImportFree (imports : List Loader.LoadedImport) (addr count : Nat) : Bool :=
  imports.all fun imp => !Backend.inRange addr count (BitVec.ofNat 64 imp.entry).toNat

/-- On any import-free code range `[addr, addr + count)`, `windowsStep` equals `X64.step`. -/
private theorem windowsStep_eq_step {env : MachEnv} {loaded : Loader.Loaded} {state : MachState}
    {addr count : Nat} (hfree : windowsImportFree loaded.imports addr count = true)
    (hbounds : addr ≤ state.rip.toNat ∧ state.rip.toNat < addr + count) :
    windowsStep env loaded state = step env state := by
  unfold windowsStep step
  cases state.exitStatus.isSome with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnone : loaded.imports.find? (fun imp => BitVec.ofNat 64 imp.entry == state.rip) = none :=
      List.find?_eq_none.mpr fun imp himp heq => by
        have hfree' := List.all_eq_true.mp hfree imp himp
        have hin : Backend.inRange addr count (BitVec.ofNat 64 imp.entry).toNat = true := by
          rw [beq_iff_eq.mp heq]
          simp [Backend.inRange, hbounds.1, hbounds.2]
        simp_all
    simp [hnone]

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

/-- Every encoded x86-64 machine instruction has positive byte length. -/
private theorem enc_pos' {i : MachInstr} {e : List UInt8} (h : encode i = some e) :
    0 < e.length := by
  have hd := decode_encode i e [] h
  cases e with
  | nil => simp [decode, decodeParsed, readPrefixes, decodeOpcode] at hd
  | cons _ _ => exact Nat.zero_lt_succ _

/-- Data witnessing a `ReadFile` or `WriteFile` transition inside `kernel32Call`. This is data. -/
private structure Kernel32TransferData where
  /-- Linux syscall number, `0` for `ReadFile` or `1` for `WriteFile` -/
  num : Nat
  /-- Linux syscall argument words -/
  args : List (BitVec 64)
  /-- state returned by `systemCall` -/
  called : MachState
  /-- address of the 4-byte count output slot -/
  addr : Nat
  /-- word written to the count output slot -/
  val : Option (BitVec 64)
  /-- state after storing the 4-byte count -/
  counted : MachState

/-- Evidence characterizing a `ReadFile` or `WriteFile` step of `kernel32Call`. This is proof-only
evidence. -/
private structure Kernel32Transfer (env : MachEnv) (state next : MachState)
    (d : Kernel32TransferData) : Prop where
  /-- `d.num` is `0` (`read`) or `1` (`write`) -/
  num01 : d.num = 0 ∨ d.num = 1
  /-- `systemCall` transitions `state` to `d.called` -/
  sysEq : systemCall env state d.num d.args = some d.called
  /-- storing the 4-byte count transitions `d.called` to `d.counted` -/
  storeEq : d.called.storeAt 4 d.addr d.val = some d.counted
  /-- final memory matches `d.counted.mem` -/
  memEq : next.mem = d.counted.mem
  /-- final world matches `d.counted.world` -/
  worldEq : next.world = d.counted.world
  /-- final exit status matches `d.counted.exitStatus` -/
  exitEq : next.exitStatus = d.counted.exitStatus

/-- A successful `kernel32Call` ends in a `GetStdHandle`, `ReadFile`/`WriteFile`, or `ExitProcess`
outcome. This is proof-only evidence. -/
private inductive Kernel32Outcome (env : MachEnv) (state next : MachState) : Prop
  |
  getStd (mem : next.mem = state.mem) (world : next.world = state.world)
    (exitStatus : next.exitStatus = state.exitStatus)
  | transfer (d : Kernel32TransferData) (ok : Kernel32Transfer env state next d)
  | exit (args : List (BitVec 64)) (sysEq : systemCall env state 60 args = some next)

/-- The `"ReadFile"` or `"WriteFile"` branch of `kernel32Call` produces `Kernel32Outcome.transfer`. -/
private theorem kernel32Call_transfer_ok {env : MachEnv} {handles : List Nat} {sym : String}
    {state next : MachState} (hsym : sym = "ReadFile" ∨ sym = "WriteFile") :
    ∀ {rsp ra : BitVec 64},
      (do
            let stream ← handles.idxOf? (← state.regs .rcx).toNat
            let length : Nat := (← state.regs .r8).toNat % 2 ^ 32
            if (← state.loadAt 8 (rsp.toNat + 40)) ≠ some 0 then
              none
            let called ←
              systemCall env state (if sym = "ReadFile" then 0 else 1)
                  [BitVec.ofNat 64 stream, ← state.regs .rdx, BitVec.ofNat 64 length]
            let counted ← called.storeAt 4 (← state.regs .r9).toNat (called.regs .rax)
            pure
                { ((counted.forgetRegs win64Volatile).setReg .rax 1).setReg .rsp
                    (rsp + 8) with
                  rip := ra
                  flags := Flags.undefined
                  undef := (counted.markBytes (rsp.toNat + 8) 32 true).undef }) =
          some next →
        Kernel32Outcome env state next := by
  intro rsp ra h
  simp only [bind, pure, Option.bind_eq_some_iff] at h
  obtain ⟨rcx, _, h⟩ := h
  obtain ⟨stream, _, h⟩ := h
  obtain ⟨r8, _, h⟩ := h
  obtain ⟨ld, _, h⟩ := h
  split at h
  · simp at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨rdx, _, h⟩ := h
  obtain ⟨called, hsys, h⟩ := h
  obtain ⟨r9, _, h⟩ := h
  obtain ⟨counted, hst, hnext⟩ := h
  cases hnext
  exact
    .transfer ⟨if sym = "ReadFile" then 0 else 1, _, called, r9.toNat, called.regs .rax, counted⟩
      ⟨by rcases hsym with rfl | rfl <;> simp, hsys, hst, rfl, rfl, rfl⟩

/-- Every successful `kernel32Call` either leaves memory, world, and exit status unchanged, performs
Linux syscall `0` or `1` and stores the byte count, or performs Linux syscall `60`. -/
private theorem kernel32Call_cases {env : MachEnv} {handles : List Nat} {sym : String}
    {state next : MachState} (h : kernel32Call env handles sym state = some next) :
    Kernel32Outcome env state next := by
  unfold kernel32Call at h
  simp only [bind, pure, Option.bind_eq_some_iff] at h
  obtain ⟨rsp, _, h⟩ := h
  split at h
  · simp at h
  simp only [Option.bind_eq_some_iff] at h
  obtain ⟨popped, _, h⟩ := h
  obtain ⟨ra, _, h⟩ := h
  by_cases h1 : sym = "GetStdHandle"
  · subst h1
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨_, _, h⟩ := h
    obtain ⟨_, _, hnext⟩ := h
    cases hnext
    exact .getStd rfl rfl rfl
  · by_cases h2 : sym = "ReadFile" ∨ sym = "WriteFile"
    · have hbr :
        (do
            let stream ← handles.idxOf? (← state.regs .rcx).toNat
            let length : Nat := (← state.regs .r8).toNat % 2 ^ 32
            if (← state.loadAt 8 (rsp.toNat + 40)) ≠ some 0 then
              none
            let called ←
              systemCall env state (if sym = "ReadFile" then 0 else 1)
                  [BitVec.ofNat 64 stream, ← state.regs .rdx, BitVec.ofNat 64 length]
            let counted ← called.storeAt 4 (← state.regs .r9).toNat (called.regs .rax)
            pure
                { ((counted.forgetRegs win64Volatile).setReg .rax 1).setReg .rsp
                    (rsp + 8) with
                  rip := ra
                  flags := Flags.undefined
                  undef := (counted.markBytes (rsp.toNat + 8) 32 true).undef }) =
          some next := by
        rcases h2 with rfl | rfl <;> exact h
      exact kernel32Call_transfer_ok h2 hbr
    · by_cases h3 : sym = "ExitProcess"
      · subst h3
        obtain ⟨_, _, hsys⟩ := Option.bind_eq_some_iff.mp h
        exact .exit _ hsys
      · have hne : sym ≠ "ReadFile" ∧ sym ≠ "WriteFile" :=
          ⟨fun hs => h2 (.inl hs), fun hs => h2 (.inr hs)⟩
        simp [hne.1, hne.2] at h

/-- `systemCall` preserves read-only memory and memory regions. -/
private theorem memKept_of_systemCall {env : MachEnv} {s t : MachState} {n : Nat}
    {a : List (BitVec 64)} (h : systemCall env s n a = some t) : SelTarget.MemKept s.mem t.mem := by
  simp only [systemCall, bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨_, he, h⟩ := h
  split at h <;> cases h
  exact MemKept.of_linuxSyscall (inp := ⟨env.syscalls, env.oracle, s.world, s.mem, _⟩) he

/-- Every `windowsStep` preserves read-only memory and memory regions. -/
private theorem windows_step_kept (env : MachEnv) (loaded : Loader.Loaded) (state next : MachState)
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
    | transfer _ ok =>
      rw [ok.memEq]
      exact (memKept_of_systemCall ok.sysEq).trans (MemKept.of_storeAt ok.storeEq).1
    | exit _ hsys => exact memKept_of_systemCall hsys

/-- Overlay constructing `windowsTarget` from `X64.target` and `windowsStep`. -/
private def windowsOverlay : SelTarget.Overlay X64.target where
  Extra := Loader.Loaded
  guard loaded addr count := windowsImportFree loaded.imports addr count
  step := windowsStep
  step_eq_on_guard env loaded state addr count hfree hlo hhi := windowsStep_eq_step hfree ⟨hlo, hhi⟩
  step_kept := windows_step_kept
  nonLabel_offset_lt placement instrs asm bytes pc instr hasm hpatch hget hnl := by
    have hlayout := X64.AsmOut.layout_of_holds asm instrs (X64.assemble_holds instrs asm hasm)
    have hok := hlayout.instrOk pc instr hget
    unfold AsmOut.instrOk at hok
    cases h : instr with
    | label l =>
      rw [h] at hnl
      exact absurd rfl (hnl l)
    | _ =>
      rw [h] at hok
      dsimp only at hok
      split at hok <;> try cases hok
      split at hok <;> try cases hok
      rename_i enc henc
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
      have hpos := enc_pos' henc
      have hidx : pc < (instrs : List Instr).length := (List.getElem?_eq_some_iff.mp hget).1
      have hle := hlayout.le_length (pc + 1) (Nat.succ_le_of_lt hidx)
      have hlen :=
        (patched_keeps (code := ⟨placement, instrs, asm, bytes⟩) ⟨hlayout, hpatch⟩ asm.bytes.length
            fun _ hr => .inr (hlayout.reloc_fit _ hr)).1
      change bytes.length = asm.bytes.length at hlen
      omega
  label_offset_eq instrs asm pc instr l hasm hget hlabel := by
    have hlayout := X64.AsmOut.layout_of_holds asm instrs (X64.assemble_holds instrs asm hasm)
    have hok := hlayout.instrOk pc instr hget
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

/-- Outcome of a Linux `systemCall` event on `world` and `exitStatus`. This is proof-only
evidence. -/
private structure SyscallEventOut (state called : MachState) (n : Nat) (event : Event) : Prop where
  /-- the event is appended to `state.world` -/
  world : called.world = state.world ++ [event]
  /-- the event names Linux syscall `n` -/
  name : event.call.name = .syscall n
  /-- process exit status matches `linuxSyscallExits n` -/
  exits : called.exitStatus.isSome = linuxSyscallExits n

/-- A Linux `systemCall` appends a single syscall event and exits exactly when
`linuxSyscallExits num` holds. -/
private theorem systemCall_events {env : MachEnv} {state called : MachState} {num : Nat}
    {args : List (BitVec 64)}
    (ready :
      env.syscalls = SyscallSpec.linux ∧
        num < 2 ^ 64 ∧ systemCall env state num args = some called) :
    ∃ event, SyscallEventOut state called num event := by
  obtain ⟨hs, hn64, hsys⟩ := ready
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
  obtain ⟨outcome, hperf, h4⟩ := h3
  obtain ⟨_, _, hEffEq⟩ := h4
  have hnumEq : numBv = BitVec.ofNat 64 num := by simpa using hnum.symm
  rw [hs] at hperf
  obtain ⟨d, hu⟩ :=
    SelTarget.perform_unpacked (c := ⟨SyscallSpec.linux, env.oracle, state.world, state.mem, _⟩)
      hperf
  have hdNum : d.number = numBv := (List.cons.inj hu.callShape.argsEq).1.symm
  refine
    ⟨d.call,
      hmem.1.trans
        (by
          rw [← hEffEq]
          exact hu.callShape.worldEq),
      by rw [hu.callShape.nameEq, hdNum, hnumEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64], ?_⟩
  rw [hmem.2, ← hEffEq]
  cases hEx : linuxSyscallExits num <;>
    simp [hnumEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64, hEx]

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
      rw [hrun] at h
      exact h
    · refine ⟨rfl, ?_⟩
      cases kernel32Call_cases stepped with
      | getStd _ hw hex =>
        exact ⟨[], by simp [hw], by simp [Link.StepEvents, Link.Reactor.cutAtExit, hex, hrun]⟩
      | transfer d
        ok =>
        obtain ⟨ev, sev⟩ :=
          systemCall_events ⟨hs, by rcases ok.num01 with h | h <;> rw [h] <;> decide, ok.sysEq⟩
        have hmk := MemKept.of_storeAt ok.storeEq
        have hnotEx : linuxSyscallExits d.num = false := by
          rcases ok.num01 with h | h <;> rw [h] <;> rfl
        exact
          ⟨[ev], by rw [ok.worldEq, hmk.2.2, sev.world], by
            simp [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, sev.name, ok.exitEq,
              hmk.2.1, sev.exits, hnotEx]⟩
      | exit _ hsys =>
        obtain ⟨ev, sev⟩ := systemCall_events ⟨hs, by decide, hsys⟩
        exact
          ⟨[ev], sev.world, by
            simp only [Link.StepEvents, Link.Reactor.cutAtExit, Backend.linuxExits, sev.name,
              sev.exits]
            split <;> simp_all⟩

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
  simp only [windowsService, Option.map_eq_some_iff] at h
  obtain ⟨pair, hf, rfl⟩ := h
  have hs : pair.2 = sym := by simpa using List.find?_some hf
  have hm := List.mem_of_find?_eq_some hf
  simp only [Os.windows, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h0 | h1 | h60 <;> rw [‹pair = _›] at hs ⊢
  · exact .inl ⟨rfl, hs.symm⟩
  · exact .inr (.inl ⟨rfl, hs.symm⟩)
  · exact .inr (.inr ⟨rfl, hs.symm⟩)

/-- Membership in `Os.windows`'s service-call symbol list is equivalent to `windowsService`
returning `some`. -/
public theorem windowsService_mem_iff {sym : String} :
    sym ∈ (Os.windows.serviceCalls.getD []).map Prod.snd ↔
      ∃ num, windowsService sym = some num := by
  constructor
  · intro h
    simp only [Os.windows, Option.getD_some, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  · rintro ⟨num, h⟩
    rcases windowsService_cases h with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide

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
      (linMem.readable addr len = true → machMem.readable addr len = true) := by
  refine ⟨fun hw => ?_, fun hr => ?_⟩
  · simp only [Memory.writable, List.all_eq_true, List.mem_range]
    intro i hi
    have hw1 := hview.writable (addr + i) (SelTarget.writable_sub hw (by omega) (by omega))
    simp only [Memory.writable, List.all_eq_true, List.mem_range] at hw1
    simpa [Nat.add_zero] using hw1 0 (by omega)
  · simp only [Memory.readable, List.all_eq_true, List.mem_range] at hr ⊢
    intro i hi
    have hr1 :=
      (hview.readable (addr + i)
          (by
            simp only [Memory.readable, List.all_eq_true, List.mem_range]
            intro j hj
            rw [Nat.add_assoc]
            exact hr (i + j) (by omega))).1
    simp only [Memory.readable, List.all_eq_true, List.mem_range] at hr1
    simpa [Nat.add_zero] using hr1 0 (by omega)

/-- A nonempty readable buffer in `linMem` is disjoint from every sub-interval `[subLo, subHi)`
of the hidden stack range `[lo, lo + n)`. -/
private theorem memView_disjoint_inRange {linMem machMem : Memory} {hidden : Nat → Bool}
    {lo n addr len subLo subHi : Nat}
    (hview : MemView linMem machMem (fun a => hidden a || inRange lo n a))
    (hr : linMem.readable addr len = true)
    (hbounds : 0 < len ∧ lo ≤ subLo ∧ subHi ≤ lo + n ∧ subLo < subHi) :
    addr + len ≤ subLo ∨ subHi ≤ addr :=
  Classical.byContradiction fun hnot => by
    let a := if addr ≤ subLo then subLo else addr
    have ha1 : addr ≤ a ∧ a < addr + len := by
      dsimp [a]
      split <;> exact ⟨by omega, by omega⟩
    have ha2 : lo ≤ a ∧ a < lo + n := by
      dsimp [a]
      split <;> omega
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

/-- Decoded `(fd, buf, len)` arguments for a Windows `read`/`write` service stub call with
standard-stream and 32-bit length bounds. This mixes data and proofs. -/
private structure ServiceTransferArgs (args : List (BitVec 64)) where
  /-- file descriptor argument (`0`, `1`, or `2`) -/
  fd : BitVec 64
  /-- buffer address argument -/
  buf : BitVec 64
  /-- transfer length argument -/
  len : BitVec 64
  /-- `args` is `[fd, buf, len]` -/
  argsEq : args = [fd, buf, len]
  /-- `fd` selects `stdin`, `stdout`, or `stderr` -/
  fdLt : fd.toNat < 3
  /-- `len` fits in a 32-bit `DWORD` -/
  lenLt : len.toNat < 2 ^ 32

/-- Unpacks the existential `read`/`write` argument guard into `ServiceTransferArgs`. -/
private theorem serviceTransferArgs_of {args : List (BitVec 64)}
    (h : ∃ fd buf len, args = [fd, buf, len] ∧ fd.toNat < 3 ∧ len.toNat < 2 ^ 32) :
    Nonempty (ServiceTransferArgs args) := by
  obtain ⟨fd, buf, hRest⟩ := h
  obtain ⟨len, hEq, hBounds⟩ := hRest
  exact ⟨⟨fd, buf, len, hEq, hBounds.1, hBounds.2⟩⟩

/-- Per-call preconditions linking `ServiceStubSite` and `ServiceCallData`. This is proof-only
evidence. -/
private structure ServiceCallReady (s : ServiceStubSite) (c : ServiceCallData) : Prop where
  /-- `s.number` is one of `0`, `1`, or `60` -/
  numSet : s.number = 0 ∨ s.number = 1 ∨ s.number = 60
  /-- `read`/`write` arguments use standard streams and 32-bit lengths -/
  bounds : s.number = 60 ∨ Nonempty (ServiceTransferArgs c.args)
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

/-- `SyscallSpec.linux.perform` implies buffer writability for `read` and readability for `write` on
`c.linMem`. -/
private theorem callServiceStub_bufAccess {s : ServiceStubSite} {c : ServiceCallData}
    {fd buf len : BitVec 64} (hnum01 : s.number = 0 ∨ s.number = 1)
    (hargsEq : c.args = [fd, buf, len])
    (hcall :
      SyscallSpec.linux.perform s.env.oracle c.entry.world c.linMem
          (BitVec.ofNat 64 s.number :: c.args) =
        some c.outcome) :
    (s.number = 0 → c.linMem.writable buf.toNat len.toNat = true) ∧
      (s.number = 1 → c.linMem.readable buf.toNat len.toNat = true) := by
  have hacc :
    (SyscallSpec.linux.buffers s.number [fd.toNat, buf.toNat, len.toNat]).accessible
        [fd.toNat, buf.toNat, len.toNat] c.linMem =
      true := by
    rw [hargsEq] at hcall
    rcases hnum01 with hn0 | hn1 <;> rw [‹s.number = _›] at hcall ⊢ <;>
      simp only [SyscallSpec.perform, List.map_cons, List.map_nil] at hcall <;>
      split at hcall <;>
      first
      | assumption
      | cases hcall
  constructor <;> intro hn <;> rw [hn] at hacc <;>
    simpa [SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.accessible, SyscallBuffers.writes,
      Buffer.ofSlot, Buffer.addr] using hacc

/-- A call to a Windows runtime service stub satisfies `RuntimeCall.ArgsReady`. -/
private theorem callServiceStub_args {s : ServiceStubSite} {c : ServiceCallData}
    (sReady : ServiceStubReady s) (cReady : ServiceCallReady s c) :
    RuntimeCall.ArgsReady
      ⟨s.number, { s.env with cEntries := [] }, s.loaded, s.rtPlacement, c.entry⟩ := by
  have hentry := cReady.entryOk
  have hview := cReady.view
  have hundef := cReady.undef
  dsimp only [windowsTarget, X64.target] at hentry hview hundef
  have hargRegs := hentry.args.regArgs
  have hargsPos : 0 < c.args.length := by
    obtain ⟨arity, har, hlen⟩ := cReady.arityOk
    rcases cReady.bounds with h60 | hta
    · rw [h60] at har
      simp [linuxSyscallArity, linuxBufferSlots] at har
      omega
    · obtain ⟨ta⟩ := hta
      rw [ta.argsEq]
      exact Nat.zero_lt_succ 2
  refine
    ⟨by simp [show c.entry.regs .rdi = some c.args[0] from hargRegs 0 (by decide) hargsPos],
      fun hne => ?_⟩
  rcases cReady.bounds with h60 | hta
  · exact absurd h60 hne
  obtain ⟨ta⟩ := hta
  have hnum01 : s.number = 0 ∨ s.number = 1 :=
    cReady.numSet.elim Or.inl fun h => h.elim Or.inr (fun h60 => absurd h60 hne)
  have haccBuf := callServiceStub_bufAccess hnum01 ta.argsEq cReady.call
  have hlen3 : c.args.length = 3 := by simp [ta.argsEq]
  refine
    ⟨⟨ta.fd, ta.buf, ta.len⟩,
      { fdEq := by
          have h : c.entry.regs .rdi = some (c.args[0]'(by omega)) :=
            hargRegs 0 (by decide) (by omega)
          simpa [ta.argsEq] using h
        fdLt := ta.fdLt
        bufEq := by
          have h : c.entry.regs .rsi = some (c.args[1]'(by omega)) :=
            hargRegs 1 (by decide) (by omega)
          simpa [ta.argsEq] using h
        lenEq := by
          have h : c.entry.regs .rdx = some (c.args[2]'(by omega)) :=
            hargRegs 2 (by decide) (by omega)
          simpa [ta.argsEq] using h
        lenLt := ta.lenLt
        readWritable := fun hn0 => (memView_access_range hview).1 (haccBuf.1 hn0)
        writeReadable := fun hn1 =>
          ⟨(memView_access_range hview).2 (haccBuf.2 hn1), by simp [MachState.anyUndef, hundef]⟩
        disjoint := fun rsp hrsp hpos => by
          have hrspEq : c.sp = rsp := Option.some.inj (hentry.spAt.symm.trans hrsp)
          rw [← hrspEq]
          have hneed := sReady.needGe
          have hneedLe : s.need ≤ c.sp.toNat := hentry.stackRoom.1
          exact
            memView_disjoint_inRange hview
              (hnum01.elim (fun h => Memory.readable_of_writable (haccBuf.1 h))
                (fun h => haccBuf.2 h))
              ⟨hpos, by omega, by omega, by omega⟩ }⟩

/-- `windowsTarget.EntryOk` places the return address at `[c.sp]`. -/
private theorem entryOk_retAt {s : ServiceStubSite} {c : ServiceCallData}
    (hentry :
      windowsTarget.EntryOk s.rtPlacement.codeBase false c.args c.retAddr s.need c.entry c.sp) :
    c.entry.loadAt 8 c.sp.toNat = some (some c.retAddr) := by
  have haddr0 : c.entry.addr (Sel.slotMem 0) = some c.sp.toNat := by
    simp [MachState.addr, show c.entry.regs .rsp = some c.sp from hentry.spAt, Sel.slotMem]
  have hr := hentry.retAt
  change
    (c.entry.addr (Sel.slotMem 0)).bind (fun a => (c.entry.loadAt 8 a).bind id) =
      some c.retAddr at hr
  rw [haddr0, Option.bind_some] at hr
  cases hld : c.entry.loadAt 8 c.sp.toNat with
  | none => simp [hld] at hr
  | some v =>
    simp [hld] at hr
    subst hr
    rfl

/-- A placed Windows runtime stub satisfies `RuntimeCall.CodeReady`. -/
private theorem callServiceStub_codeReady {s : ServiceStubSite} {c : ServiceCallData}
    (sReady : ServiceStubReady s) (cReady : ServiceCallReady s c) :
    RuntimeCall.CodeReady
      ⟨s.number, { s.env with cEntries := [] }, s.loaded, s.rtPlacement, c.entry⟩
      ⟨s.placed.symbol, s.placed.instrs, s.placed.asm, s.placed.bytes⟩ := by
  have hcp := cReady.codeIn _ s.placed.piece
  have hfetch := (Bool.and_eq_true _ _ |>.mp hcp.fetchable)
  refine
    ⟨s.placed.service, s.placed.runtimeFn, s.placed.assembled, s.placed.patched, hcp.bytesAt,
      hfetch.1, cReady.entryOk.pc, hcp.noWrap, hcp.readOnly, fun off hoff => ?_⟩
  have hall := List.all_eq_true.mp hfetch.2
  exact
    List.find?_eq_none.mpr fun imp himp heq => by
      dsimp only at hoff
      have h1 := hall imp himp
      have h2 := sReady.imp64 imp himp
      have hnw : s.rtPlacement.codeBase + s.placed.bytes.length < 2 ^ 64 := hcp.noWrap
      have hb := congrArg BitVec.toNat (beq_iff_eq.mp heq)
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2,
        Nat.mod_eq_of_lt (by omega : s.rtPlacement.codeBase + off < 2 ^ 64)] at hb
      simp [Backend.inRange, Nat.mod_eq_of_lt h2] at h1
      omega

/-- The stub argument registers match `c.args`. -/
private theorem callServiceStub_argsMatch {s : ServiceStubSite} {c : ServiceCallData}
    (cReady : ServiceCallReady s c) :
    (if s.number = 60 then [(c.entry.regs .rdi).getD 0]
      else [(c.entry.regs .rdi).getD 0, (c.entry.regs .rsi).getD 0, (c.entry.regs .rdx).getD 0]) =
      c.args := by
  obtain ⟨arity, har, hlen⟩ := cReady.arityOk
  have hargRegs := cReady.entryOk.args.regArgs
  dsimp only [windowsTarget, X64.target] at hargRegs
  rcases cReady.bounds with h60 | hta
  · rw [h60] at har ⊢
    simp only [linuxSyscallArity, linuxBufferSlots, Option.map_some, Option.some.injEq] at har
    rcases hargs : c.args with _ | ⟨a0, _ | _⟩ <;> simp [hargs] at hlen <;> try omega
    have hregRdi : c.entry.regs .rdi = some a0 := by
      have h : c.entry.regs .rdi = some (c.args[0]'(by simp [hargs])) :=
        hargRegs 0 (by decide) (by simp [hargs])
      simpa [hargs] using h
    simp [hregRdi]
  · obtain ⟨ta⟩ := hta
    have hne : s.number ≠ 60 := by
      intro h60
      rw [h60] at har
      rw [ta.argsEq] at hlen
      simp [linuxSyscallArity, linuxBufferSlots] at har hlen
      omega
    have hlen3 : c.args.length = 3 := by simp [ta.argsEq]
    have h0' : c.entry.regs .rdi = some ta.fd := by
      have h : c.entry.regs .rdi = some (c.args[0]'(by omega)) := hargRegs 0 (by decide) (by omega)
      simpa [ta.argsEq] using h
    have h1' : c.entry.regs .rsi = some ta.buf := by
      have h : c.entry.regs .rsi = some (c.args[1]'(by omega)) := hargRegs 1 (by decide) (by omega)
      simpa [ta.argsEq] using h
    have h2' : c.entry.regs .rdx = some ta.len := by
      have h : c.entry.regs .rdx = some (c.args[2]'(by omega)) := hargRegs 2 (by decide) (by omega)
      simpa [ta.argsEq] using h
    simp [hne, h0', h1', h2', ta.argsEq]

/-- A call to a Windows runtime service stub establishes `RuntimeCall.Entered`. -/
private theorem callServiceStub_entered {s : ServiceStubSite} {c : ServiceCallData}
    (sReady : ServiceStubReady s) (cReady : ServiceCallReady s c) :
    RuntimeCall.Entered
      ⟨s.number, { s.env with cEntries := [] }, s.loaded, s.rtPlacement, c.entry⟩ := by
  have hneed := sReady.needGe
  have hentry := cReady.entryOk
  have hsp8 : c.sp.toNat % 16 = 8 := by
    have hal := hentry.aligned
    change (c.sp.toNat + 8) % 16 = 0 at hal
    omega
  have hroom := hentry.stackRoom
  change s.need ≤ c.sp.toNat ∧ c.entry.mem.writable (c.sp.toNat + 8 - s.need) s.need = true at hroom
  exact
    { code := ⟨_, callServiceStub_codeReady sReady cReady⟩
      thunks := s.placed.thunks
      machine := ⟨hentry.running, rfl, sReady.syscalls⟩
      stack :=
        ⟨c.sp, c.retAddr,
          ⟨hentry.spAt, hsp8, by omega, hentry.noWrap,
            SelTarget.writable_sub hroom.2 (by omega) (by omega), entryOk_retAt hentry⟩⟩
      args := callServiceStub_args sReady cReady
      saved := hentry.keptDefined
      handles := sReady.handles }

/-- Looking up a service symbol in `Os.windows.serviceCalls` yields one of the three runtime
syscalls. -/
private theorem windowsService_of_lookup {n : Nat} {sym : String}
    (h : (Os.windows.serviceCalls.getD []).lookup n = some sym) :
    (n = 0 ∧ sym = "__mp_read") ∨ (n = 1 ∧ sym = "__mp_write") ∨ (n = 60 ∧ sym = "__mp_exit") := by
  obtain ⟨_, _, hsplit⟩ := List.lookup_eq_some_iff.mp h
  have hmem : (n, sym) ∈ Os.windows.serviceCalls.getD [] := by
    rw [hsplit.1]
    exact List.mem_append_right _ List.mem_cons_self
  simpa [Os.windows] using hmem

/-- Preconditions linking a realised non-exit runtime stub call back to `windowsTarget.ExitOk`.
This is proof-only evidence. -/
private structure ServiceRetReady (s : ServiceStubSite) (c : ServiceCallData)
    (out' : CallOutcome 64) (res : RuntimeCall.RealisedOut) : Prop where
  /-- stub preconditions -/
  sReady : ServiceStubReady s
  /-- entry preconditions -/
  cReady : ServiceCallReady s c
  /-- `s.number` is `0` (`read`) or `1` (`write`) -/
  num01 : s.number = 0 ∨ s.number = 1
  /-- return address at `[c.sp]` -/
  retAt : c.entry.loadAt 8 c.sp.toNat = some (some c.retAddr)
  /-- view relationship between `c.outcome` and `out'` -/
  performView :
    SelTarget.PerformView SyscallSpec.linux s.env.oracle c.entry.world c.linMem c.entry.mem
      (fun a => c.hidden a || inRange (c.sp.toNat + windowsTarget.retBytes - s.need) s.need a)
      (BitVec.ofNat 64 s.number :: c.args) c.outcome out'
  /-- `res.outcome` equals `out'` -/
  outEq : res.outcome = out'
  /-- realised postcondition for the stub call -/
  realised :
    RuntimeCall.Realised ⟨s.number, s.env, s.loaded, s.rtPlacement, c.entry⟩ res.steps res.final
      res.outcome res.event

/-- Memory outside the call's stack frame agrees with `c.outcome.mem` on non-hidden addresses and
with `c.entry.mem` on hidden addresses. -/
private theorem callServiceStub_retMem {s : ServiceStubSite} {c : ServiceCallData}
    {out' : CallOutcome 64} {res : RuntimeCall.RealisedOut} (ready : ServiceRetReady s c out' res) :
    ∀ a,
      inRange (c.sp.toNat + windowsTarget.retBytes - s.need) s.need a = false →
        res.final.mem.bytes a =
          if c.hidden a = true then c.entry.mem.bytes a else c.outcome.mem.bytes a := by
  have hneedGe := ready.sReady.needGe
  have hneedLe : s.need ≤ c.sp.toNat := ready.cReady.entryOk.stackRoom.1
  have hrsp0 : (c.entry.regs .rsp).getD 0 = c.sp := by
    rw [show c.entry.regs .rsp = some c.sp from ready.cReady.entryOk.spAt]
    rfl
  have hmemOut := ready.realised.memOutside
  rw [hrsp0, ready.outEq] at hmemOut
  intro a ha
  have hrb8 : windowsTarget.retBytes = 8 := rfl
  rw [hrb8] at ha
  simp only [Backend.inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not] at ha
  have hle8 : c.sp.toNat + 8 - s.need + s.need = c.sp.toNat + 8 :=
    Nat.sub_add_cancel (Nat.le_trans hneedLe (Nat.le_add_right _ 8))
  have ha1 : a < c.sp.toNat + 8 - s.need ∨ c.sp.toNat + 8 ≤ a :=
    ha.elim (fun h1 => Or.inl (Nat.lt_of_not_ge h1)) fun h2 =>
      Or.inr
        (by
          rw [← hle8]
          exact Nat.le_of_not_lt h2)
  have hm1 := hmemOut a (ha1.elim (fun h => Or.inl (by omega)) (fun h => Or.inr (by omega)))
  cases hhid : c.hidden a
  · rw [ite_eq_right Bool.false_ne_true]
    refine hm1.trans (ready.performView.view.agree a ?_)
    simp only [hhid, Backend.inRange, Bool.false_or, Bool.and_eq_false_iff, decide_eq_false_iff_not,
      hrb8]
    exact
      ha1.elim (fun h1 => Or.inl (Nat.not_le_of_gt h1)) fun h2 =>
        Or.inr
          (Nat.not_lt_of_ge
            (by
              rw [hle8]
              exact h2))
  · rw [ite_eq_left rfl]
    exact hm1.trans (ready.performView.hiddenEq a (by simp [hhid]))

/-- A non-exit service stub call yields a single result word within the 32-bit oracle bound. -/
private theorem callServiceStub_retResult {s : ServiceStubSite} {c : ServiceCallData}
    {out' : CallOutcome 64} {res : RuntimeCall.RealisedOut} (ready : ServiceRetReady s c out' res) :
    c.outcome.results = [BitVec.ofNat 64 res.event.answer.result] ∧
      res.event.answer.result < 2 ^ 32 := by
  have hperf' := ready.performView.perform
  unfold SyscallSpec.perform at hperf'
  simp only at hperf'
  split at hperf'
  · simp only [Option.some.injEq] at hperf'
    have hwOut := ready.realised.outcomeWorld
    rw [ready.outEq] at hwOut
    have hwEq :
      c.entry.world ++ [res.event] =
        c.entry.world ++ [{ call := _, answer := s.env.oracle c.entry.world _ }] :=
      hwOut.symm.trans (by simpa [World.callExtern] using (congrArg CallOutcome.world hperf').symm)
    have hevEq := (List.cons.inj (List.append_cancel_left hwEq)).1
    refine ⟨?_, ?_⟩
    · rw [← ready.performView.results, ← hperf']
      simp [World.callExtern, hevEq]
    · have hname : res.event.call.name = .syscall 0 ∨ res.event.call.name = .syscall 1 := by
        rw [ready.realised.eventName]
        rcases ready.num01 with h | h <;> rw [h] <;> simp
      have hans : res.event.answer = s.env.oracle c.entry.world res.event.call := by rw [hevEq]
      rw [hans]
      exact ready.sReady.oracle32 c.entry.world res.event.call hname
  · cases hperf'

/-- Named post-return state facts unpacked from `RuntimeCall.Realised.finish` for a non-exit
Windows runtime stub (`read`/`write`). This is proof-only evidence. -/
private structure NonExitFinish (entry final : MachState) (event : Event) : Prop where
  /-- the process is still running -/
  running : final.exitStatus = none
  /-- `rip` was popped from `[rsp]` at entry -/
  retAddr : entry.loadAt 8 ((entry.regs .rsp).getD 0).toNat = some (some final.rip)
  /-- `rsp` advanced by 8 bytes -/
  rsp : final.regs .rsp = (entry.regs .rsp).map (· + 8)
  /-- `rax` holds the 32-bit result count when the oracle result fits in 32 bits -/
  rax : event.answer.result < 2 ^ 32 → final.regs .rax = some (BitVec.ofNat 64 event.answer.result)
  /-- callee-saved registers and `rbp` are preserved -/
  kept : ∀ r ∈ X64.target.keptRegs, final.regs r = entry.regs r

/-- Unpacks the non-exit branch of `RuntimeCall.Realised.finish` into `NonExitFinish`. -/
private theorem nonExitFinish_of {entry final : MachState} {event : Event}
    (h :
      final.exitStatus = none ∧
        entry.loadAt 8 ((entry.regs .rsp).getD 0).toNat = some (some final.rip) ∧
        final.regs .rsp = (entry.regs .rsp).map (· + 8) ∧
        (event.answer.result < 2 ^ 32 →
          final.regs .rax = some (BitVec.ofNat 64 event.answer.result)) ∧
        ∀ r ∈ X64.target.keptRegs, final.regs r = entry.regs r) :
    NonExitFinish entry final event := by
  obtain ⟨running, retAddr, hRest⟩ := h
  obtain ⟨rsp, rax, kept⟩ := hRest
  exact ⟨running, retAddr, rsp, rax, kept⟩

/-- Translating a realised non-exit Windows service stub call yields `windowsTarget.ExitOk`. -/
private theorem callServiceStub_retView {s : ServiceStubSite} {c : ServiceCallData}
    {out' : CallOutcome 64} {res : RuntimeCall.RealisedOut} (ready : ServiceRetReady s c out' res) :
    windowsTarget.ExitOk c.entry c.sp c.retAddr s.need c.hidden c.outcome res.final := by
  have h60 : s.number ≠ 60 := by rcases ready.num01 with h | h <;> rw [h] <;> decide
  have hfinRaw := ready.realised.finish
  simp only [h60, ↓reduceIte] at hfinRaw
  have hfin := nonExitFinish_of hfinRaw
  have hspAt : c.entry.regs .rsp = some c.sp := ready.cReady.entryOk.spAt
  have hrsp0 : (c.entry.regs .rsp).getD 0 = c.sp := by
    rw [hspAt]
    rfl
  have hripEq : res.final.rip = c.retAddr := by
    have hrip := hfin.retAddr
    rw [hrsp0, ready.retAt] at hrip
    exact (Option.some.inj (Option.some.inj hrip)).symm
  have hwFin := ready.realised.finalWorld
  rw [ready.outEq] at hwFin
  obtain ⟨hres0, hevLt⟩ := callServiceStub_retResult ready
  exact
    { pc := hripEq
      running := hfin.running
      spKept := by
        change res.final.regs .rsp = some (c.sp + 8)
        rw [hfin.rsp, hspAt]
        rfl
      kept := fun r hr => hfin.kept r hr
      results := fun i hi _ => by
        have hi1 : i < 1 := by
          rw [hres0] at hi
          exact hi
        obtain rfl : i = 0 := by omega
        change res.final.regs .rax = some (c.outcome.results[0]'hi)
        simp only [hfin.rax hevLt, hres0]
        rfl
      world := hwFin.trans ready.performView.world
      mem := callServiceStub_retMem ready
      regions := ready.realised.regions
      defined := fun a => ready.realised.undefAll h60 ready.cReady.undef a
      readable := fun a ha => by
        have hr1 := ready.performView.view.readable a ha
        refine
          ⟨by
            change
              ((List.range 1).all fun i => res.final.mem.regions.any fun r => r.contains (a + i)) =
                true
            rw [ready.realised.regions, ← ready.performView.regions]
            exact hr1.1, ?_⟩
        cases hh : c.hidden a <;> simp_all
      writable := fun a ha => by
        change res.final.mem.writable a 1 = true
        simp only [Memory.writable, ready.realised.regions, ← ready.performView.regions]
        exact ready.performView.view.writable a ha }

/-- Widens the runtime stub's 128-byte `SpWithin` bound to the caller's `s.need`-byte stack
window. -/
private theorem callServiceStub_spWithin {s : ServiceStubSite} {c : ServiceCallData}
    {res : RuntimeCall.RealisedOut} (sReady : ServiceStubReady s) (cReady : ServiceCallReady s c)
    (hr :
      RuntimeCall.Realised ⟨s.number, s.env, s.loaded, s.rtPlacement, c.entry⟩ res.steps res.final
        res.outcome res.event) :
    windowsTarget.SpWithin (s.env, s.loaded) c.entry res.steps
      (c.sp.toNat + windowsTarget.retBytes - s.need) (c.sp.toNat + windowsTarget.retBytes) := by
  intro k mid hk hstepMid
  obtain ⟨spMid, hspMid, hspBounds⟩ :=
    hr.spWithin k mid hk ((windowsRun_eq_stepN s.env s.loaded k c.entry).trans hstepMid)
  have hrsp0 : (c.entry.regs .rsp).getD 0 = c.sp := by
    rw [show c.entry.regs .rsp = some c.sp from cReady.entryOk.spAt]
    rfl
  rw [hrsp0] at hspBounds
  have hneedLe : s.need ≤ c.sp.toNat := cReady.entryOk.stackRoom.1
  have hneedGe := sReady.needGe
  exact
    ⟨spMid, hspMid,
      Nat.le_trans (show c.sp.toNat + 8 - s.need ≤ c.sp.toNat - 128 by omega) hspBounds.1,
      hspBounds.2⟩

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
  have hsvcCases := windowsService_of_lookup s.placed.service
  have hnumSet : s.number = 0 ∨ s.number = 1 ∨ s.number = 60 := by
    rcases hsvcCases with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> simp
  have hsvcNum : windowsService s.placed.symbol = some s.number := by
    rcases hsvcCases with ⟨hn, hs'⟩ | ⟨hn, hs'⟩ | ⟨hn, hs'⟩ <;> rw [hs', hn] <;> rfl
  simp only [windowsServiceCalls, hsvcNum] at hcall
  split at hcall
  case isFalse => cases hcall
  split at hcall
  case isFalse => cases hcall
  rename_i harity hbounds
  let c : ServiceCallData := ⟨entry, sp, retAddr, args, linMem, hidden, outcome⟩
  have cReady : ServiceCallReady s c :=
    ⟨hnumSet, hbounds.elim Or.inl fun h => Or.inr (serviceTransferArgs_of h), harity, hcodeIn,
      hentry, hview, hundef, hcall⟩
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
          rw [callServiceStub_argsMatch cReady]
          exact pv.perform))
  refine
    ⟨res.steps, res.final, (windowsRun_eq_stepN s.env s.loaded res.steps entry).symm.trans hrunR,
      ?_, callServiceStub_spWithin ready cReady hr, fun _ hb => by
      cases hb
      exact hr.stepsBound⟩
  by_cases h60 : s.number = 60
  · have hfin := hr.finish
    simp only [h60, ↓reduceIte] at hfin
    refine .inr ⟨hfin, ?_, 60, ?_, rfl⟩
    · change res.final.world <+: outcome.world
      rw [hr.finalWorld, houtEq, ← pv.world]
      exact List.prefix_refl _
    · change (res.final.world.getLast?.map (·.call.name)) = some (.syscall 60)
      rw [hr.finalWorld, hr.outcomeWorld]
      simp [hr.eventName, h60]
  · exact
      .inl
        (callServiceStub_retView
          ⟨ready, cReady, hnumSet.elim Or.inl fun h => h.elim Or.inr fun h' => absurd h' h60,
            entryOk_retAt hentry, pv, houtEq, hr⟩)

end Millipede.X64
