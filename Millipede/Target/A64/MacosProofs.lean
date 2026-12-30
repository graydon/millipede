module

public import Millipede.Target.A64.Macos
public import Millipede.Target.A64.ReactorRun
public import Millipede.Target.A64.LinkFacts
public import Millipede.Link.CHeadline
public import Millipede.Link.ImportLink
public import Millipede.Object.LinkProofs
public import Millipede.Object.MachOLoadProofs
import Millipede.Backend.SelOverlay
import Millipede.Link.ReactorCall

/-!
# Correctness proofs for `arm64-macos`

Lifts `A64.target` laws and instruction-selection patterns to `A64.macosTarget`, proves that the
four Mach-O libSystem stubs realise Linux syscalls `0`, `1`, `60`, and `231` in one step on
`A64.macosStep`, connects `ObjectFormat.macho.link` and `MachO.load` layout invariants to
`Link.LinkFormat macosLink`, runs the reactor via `macosReactorRun`, and instantiates
`Link.Compose.link_headline_of` and `Link.Compose.link_cheadline_of` to prove `a64_macos_headline`
and `a64_macos_cheadline`.
-/

namespace Millipede.A64

open Millipede.Backend
open Millipede.Core

/-! ## Target lifting and libSystem stubs -/

/-- No loaded Mach-O import entry lies inside `[addr, addr + count)`. -/
@[expose]
public def macosImportFree (imports : List Loader.LoadedImport) (addr count : Nat) : Bool :=
  Link.importFree imports addr count

/-- Selection target for `arm64-macos` whose execution steps via `macosStep`. -/
@[expose]
public def macosTarget : Backend.SelTarget :=
  { A64.target with
    Env := MachEnv × List Loader.LoadedImport
    oracle := fun env => env.1.oracle
    syscalls := fun env => env.1.syscalls
    executable := fun env addr count =>
      MachEnv.executable env.1 addr count && macosImportFree env.2 addr count
    cCall := fun env addr => A64.target.cCall env.1 addr
    cHiddenAt := fun env addr => A64.target.cHiddenAt env.1 addr
    step := fun env state => macosStep env.1 env.2 state }

/-- Taking a prefix of a list of natural numbers does not increase its sum. -/
private theorem list_sum_take_le : ∀ (l : List Nat) (n : Nat), (l.take n).sum ≤ l.sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: xs, n + 1 => by
    simp [List.take_succ_cons]
    exact list_sum_take_le xs n

/-- Any Linux syscall effect produced by `performService` preserves `SelTarget.MemKept`. -/
private theorem memKept_of_performService {spec : SyscallSpec} {oracle : Oracle}
    {machine : Backend.SyscallMachine Reg} {number : Nat} {effect : Backend.SyscallEffect 64}
    (h : Backend.performService spec oracle machine A64.syscallArgRegs number = some effect) :
    SelTarget.MemKept machine.mem effect.mem := by
  simp only [Backend.performService, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨_, _, h⟩ := h
  obtain ⟨_, _, h⟩ := h
  obtain ⟨out, hOut, h⟩ := h
  obtain ⟨_, _, rfl⟩ := h
  simp only [SyscallSpec.perform] at hOut
  split at hOut
  · rename_i hacc
    cases hOut
    split
    · exact ⟨rfl, fun _ _ => rfl⟩
    · rename_i hout
      simp only [SyscallBuffers.accessible, SyscallBuffers.writes, hout, Option.toList_some,
        List.cons_append, List.all_cons, Bool.and_eq_true] at hacc
      exact SelTarget.MemKept.of_writeBytes _ hacc.2.1 (List.length_take_le _ _)
  · cases hOut

/-- Overlay constructing `macosTarget` from `A64.target` and `macosStep`. -/
private def macosOverlay : SelTarget.Overlay A64.target where
  Extra := List Loader.LoadedImport
  guard := macosImportFree
  step := macosStep
  step_eq_on_guard env imports state addr count hfree hlo hhi := by
    change macosStep env imports state = step env state
    unfold macosStep step
    cases state.exitStatus.isSome with
    | true => simp
    | false =>
      have hnone : imports.find? (fun imp => BitVec.ofNat 64 imp.entry == state.pc) = none :=
        List.find?_eq_none.mpr fun imp himp heq => by
          have hfree' := List.all_eq_true.mp hfree imp himp
          have hin : Backend.inRange addr count (BitVec.ofNat 64 imp.entry).toNat = true := by
            rw [beq_iff_eq.mp heq]
            simp [Backend.inRange, hlo, hhi]
          simp_all
      simp [hnone]
  step_kept env imports state next stepped := by
    simp only [macosStep] at stepped
    split at stepped
    · cases stepped
    · split at stepped
      · exact A64.laws.step_kept env state next stepped
      · rcases Option.bind_eq_some_iff.mp stepped with ⟨_, _, rest⟩
        rcases Option.bind_eq_some_iff.mp rest with ⟨_, hperf, rest'⟩
        rcases Option.bind_eq_some_iff.mp rest' with ⟨_, _, retEq⟩
        cases retEq
        exact memKept_of_performService hperf
  nonLabel_offset_lt placement instrs asm bytes pc instr hasm hpatch hget hnl := by
    have hplen : bytes.length = asm.bytes.length :=
      (FixedAsm.patched_of_ok A64.fixedAsm_sound ⟨_, _, hasm⟩ ⟨_, _, hpatch⟩).1
    obtain ⟨hoff, _, htail⟩ := FixedAsm.assembled_of_ok hasm
    have hlt : pc < instrs.length := (List.getElem?_eq_some_iff.mp hget).1
    have hsucc : asm.offsets.getD (pc + 1) 0 = asm.offsets.getD pc 0 + A64.fixedAsm.size instr :=
      FixedAsm.offset_succ ⟨_, _, hasm⟩ ⟨pc, _, hget⟩
    have hoff_s := FixedAsm.offsets_getD A64.fixedAsm instrs 0 (pc + 1) hlt
    have hle : asm.offsets.getD (pc + 1) 0 ≤ asm.bytes.length := by
      rw [(htail.2 A64.fixedAsm_sound).1, hoff, hoff_s, Nat.zero_add]
      simpa [List.map_take] using list_sum_take_le (instrs.map A64.fixedAsm.size) (pc + 1)
    have hnz : A64.fixedAsm.size instr ≠ 0 := by
      cases instr <;> simp [A64.fixedAsm, A64.instrLength]
      exact absurd rfl (hnl _)
    have hpos : 0 < A64.fixedAsm.size instr := Nat.pos_of_ne_zero hnz
    omega
  label_offset_eq instrs asm pc instr l hasm hget hlabel := by
    have hsucc := FixedAsm.offset_succ ⟨_, _, hasm⟩ ⟨pc, _, hget⟩
    cases instr <;> simp [A64.target] at hlabel
    simpa [A64.fixedAsm, A64.instrLength] using hsucc
  base_codeStep env placement instrs asm state pc next placed running hpc hstep :=
    A64.codeStep (code := ⟨env, placement, instrs, asm⟩) ⟨placed, running, hpc⟩ hstep

/-- Machine laws for `macosTarget`, lifted from `A64.laws`. -/
private theorem macos_laws : macosTarget.Laws :=
  macosOverlay.laws A64.laws

/-- Pattern soundness for `macosTarget`, lifted from `A64.patterns`. -/
private theorem macos_patterns : macosTarget.Patterns :=
  macosOverlay.patterns A64.laws A64.patterns

/-- Each plain instruction of `macosTarget` takes at most one machine step. -/
private theorem macos_oneStep : macosTarget.OneStep :=
  macosOverlay.oneStep A64.laws

/-- Runtime call semantics seen on macOS: the four libSystem service names resolve to Linux syscalls
on `oracle`, while all other symbols defer to `calls`. -/
@[expose]
public def macosServiceCalls (oracle : Oracle) (calls : CallEnv macosTarget.wordBits) (sym : String)
    (world : World) (args : List (BitVec macosTarget.wordBits)) (mem : Memory) :
    Option (CallOutcome macosTarget.wordBits) :=
  match macosService sym with
  | some number =>
    if ∃ arity, linuxSyscallArity number = some arity ∧ args.length = arity then
      SyscallSpec.linux.perform oracle world mem (BitVec.ofNat macosTarget.wordBits number :: args)
    else none
  | none => calls sym world args mem

/-- Post-state of a single `macosStep` executing a libSystem service stub. -/
private def serviceStubNext (entry : MachState) (retAddr res : BitVec 64) (out : CallOutcome 64)
    (number : Nat) (args : List (BitVec 64)) : MachState :=
  { regs := fun reg =>
      if reg = Reg.x0 then some res
      else if A64.callClobbered.contains reg then none else entry.regs reg
    pc := retAddr
    flags := Flags.undefined
    mem := out.mem
    world := out.world
    exitStatus := if linuxSyscallExits number then some ((args.headD 0).toNat % 256) else none }

/-- Call-site data for a single `macosStep` at a libSystem service stub. This is data. -/
private structure MacosStubSite where
  /-- machine environment -/
  env : MachEnv
  /-- loaded Mach-O import table -/
  imports : List Loader.LoadedImport
  /-- loaded import stub at `entry.pc` -/
  imp : Loader.LoadedImport
  /-- Linux syscall number corresponding to `imp.symbol` -/
  number : Nat
  /-- syscall argument arity -/
  arity : Nat
  /-- machine state at stub entry -/
  entry : MachState
  /-- entry stack pointer -/
  sp : BitVec 64
  /-- return address in `x30` -/
  retAddr : BitVec 64
  /-- syscall argument words -/
  args : List (BitVec 64)
  /-- stack room required by the caller -/
  need : Nat
  /-- source Lin memory -/
  linMem : Memory
  /-- predicate identifying hidden stack bytes -/
  hidden : Nat → Bool
  /-- syscall outcome on `linMem` -/
  outcome : CallOutcome 64
  /-- syscall outcome on `entry.mem` -/
  out : CallOutcome 64
  /-- single result word in `out.results` -/
  res : BitVec 64

/-- Post-state produced by `s`. -/
private abbrev MacosStubSite.next (s : MacosStubSite) : MachState :=
  serviceStubNext s.entry s.retAddr s.res s.out s.number s.args

/-- Hidden-byte mask on `s.entry.mem` combining `s.hidden` and the caller's stack room. -/
private abbrev MacosStubSite.mask (s : MacosStubSite) : Nat → Bool := fun a =>
  s.hidden a || inRange (s.sp.toNat + macosTarget.retBytes - s.need) s.need a

/-- Service-table readiness for calling a loaded macOS libSystem stub. This is proof-only
evidence. -/
private structure MacosSvcReady (env : MachEnv) (imports : List Loader.LoadedImport)
    (imp : Loader.LoadedImport) (number : Nat) : Prop where
  /-- environment uses Linux syscall semantics -/
  syscalls : env.syscalls = SyscallSpec.linux
  /-- `imp` is found by its entry address in `imports` -/
  findImport :
    imports.find? (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 imp.entry) = some imp
  /-- `imp.symbol` maps to `number` in `macosService` -/
  service : macosService imp.symbol = some number

/-- Call-site readiness for stepping a macOS libSystem service stub. This is proof-only
evidence. -/
private structure MacosStubReady (s : MacosStubSite) : Prop where
  /-- service-table readiness -/
  svc : MacosSvcReady s.env s.imports s.imp s.number
  /-- Linux syscall arity for `s.number` -/
  arityOk : linuxSyscallArity s.number = some s.arity
  /-- argument count matches `s.arity` -/
  argsLen : s.args.length = s.arity
  /-- entry state satisfies `macosTarget.EntryOk` -/
  entryOk : macosTarget.EntryOk s.imp.entry false s.args s.retAddr s.need s.entry s.sp
  /-- `SyscallSpec.linux.perform` produces `s.out` -/
  perform :
    SyscallSpec.linux.perform s.env.oracle s.entry.world s.entry.mem
        (BitVec.ofNat 64 s.number :: s.args) =
      some s.out
  /-- `s.out.results` is the singleton `[s.res]` -/
  resultsEq : s.out.results = [s.res]

/-- The first `s.arity` AArch64 syscall argument registers hold `s.args` at service stub entry. -/
private theorem callServiceStub_argRegs {s : MacosStubSite} (r : MacosStubReady s) :
    (A64.syscallArgRegs.take s.arity).mapM s.entry.regs = some s.args := by
  have har6 : s.arity ≤ 6 := (linuxSyscallArity_bounds r.arityOk).2
  refine
    Backend.mapM_regs s.entry.regs (A64.syscallArgRegs.take s.arity) s.args
      (by
        simp [A64.syscallArgRegs, har6]
        exact r.argsLen.symm)
      fun i hi1 hi2 => ?_
  have hi6 : i < 6 := by
    rw [List.length_take] at hi1
    have hlen6 : A64.syscallArgRegs.length = 6 := rfl
    omega
  have hreg :
    (A64.syscallArgRegs.take s.arity)[i] =
      (macosTarget.kit.conv.argRegs false)[i]'(by
          have hlen8 : (macosTarget.kit.conv.argRegs false).length = 8 := rfl
          omega) := by
    rw [List.getElem_take]
    rcases i with _ | _ | _ | _ | _ | _ | i <;>
      first
      | rfl
      | omega
  rw [hreg]
  exact
    r.entryOk.args.regArgs i
      (by
        have : (macosTarget.kit.conv.argRegs false).length = 8 := rfl
        omega)
      hi2

/-- Executing a libSystem service stub advances `macosStep` to `s.next` and preserves `sp`. -/
private theorem callServiceStub_step {s : MacosStubSite} (r : MacosStubReady s) :
    macosStep s.env s.imports s.entry = some s.next ∧ s.next.regs Reg.sp = some s.sp := by
  have hperfSvc :
    Backend.performService s.env.syscalls s.env.oracle
        { regs := s.entry.regs, mem := s.entry.mem, world := s.entry.world } A64.syscallArgRegs
        s.number =
      some
        { result := s.res, mem := s.out.mem, world := s.out.world
          exitStatus :=
            if linuxSyscallExits s.number then some ((s.args.headD 0).toNat % 256) else none } := by
    have hperf'' :
      s.env.syscalls.perform s.env.oracle s.entry.world s.entry.mem
          (BitVec.ofNat 64 s.number :: s.args) =
        some s.out := by
      rw [r.svc.syscalls]
      exact r.perform
    have hres0' : s.out.results.head? = some s.res := by
      rw [r.resultsEq]
      rfl
    simp only [Backend.performService, bind, pure, r.arityOk, Option.bind_some]
    erw [callServiceStub_argRegs r]
    dsimp only [Option.bind]
    erw [hperf'']
    dsimp only [Option.bind]
    erw [hres0']
  refine ⟨?_, ?_⟩
  · unfold macosStep MacosStubSite.next serviceStubNext
    have hrun : s.entry.exitStatus.isSome = false := by
      simp [show s.entry.exitStatus = none from r.entryOk.running]
    have hfind' :
      s.imports.find? (fun i => BitVec.ofNat 64 i.entry == s.entry.pc) = some s.imp := by
      rw [show s.entry.pc = BitVec.ofNat 64 s.imp.entry from r.entryOk.pc]
      exact r.svc.findImport
    have hretAt : s.entry.regs Reg.x30 = some s.retAddr := r.entryOk.retAt
    simp only [hrun, Bool.false_eq_true, ↓reduceIte, hfind', bind, pure, r.svc.service, hperfSvc,
      hretAt, Option.bind_some]
  · simp only [MacosStubSite.next, serviceStubNext, show ¬(Reg.sp = Reg.x0) by decide, ↓reduceIte,
      show A64.callClobbered.contains Reg.sp = false by decide, Bool.false_eq_true]
    exact r.entryOk.spAt

/-- A non-exiting libSystem stub step satisfies `macosTarget.ExitOk`. -/
private theorem callServiceStub_exitOk {s : MacosStubSite}
    (pv :
      SelTarget.PerformView SyscallSpec.linux s.env.oracle s.entry.world s.linMem s.entry.mem s.mask
        (BitVec.ofNat 64 s.number :: s.args) s.outcome s.out)
    (hres : s.out.results = [s.res]) (hsp : s.next.regs Reg.sp = some s.sp)
    (hex : linuxSyscallExits s.number = false) :
    macosTarget.ExitOk s.entry s.sp s.retAddr s.need s.hidden s.outcome s.next := by
  have hkeptNC : ∀ r ∈ A64.target.keptRegs, r ≠ Reg.x0 ∧ A64.callClobbered.contains r = false := by
    decide
  have hres0 : s.outcome.results = [s.res] := pv.results.symm.trans hres
  exact
    { pc := rfl
      running := by simp [MacosStubSite.next, serviceStubNext, macosTarget, hex]
      spKept := by
        change s.next.regs Reg.sp = some (s.sp + BitVec.ofNat 64 0)
        simpa [BitVec.add_zero] using hsp
      kept := fun r hr => by
        obtain ⟨h1, h2⟩ := hkeptNC r hr
        change s.next.regs r = s.entry.regs r
        dsimp only [MacosStubSite.next, serviceStubNext]
        rw [ite_eq_right h1, ite_eq_right (by simp [h2])]
      results := fun i hi1 _ => by
        obtain rfl : i = 0 := Nat.lt_one_iff.mp (by rwa [hres0] at hi1)
        change s.next.regs Reg.x0 = some (s.outcome.results[0]'hi1)
        simp only [hres0, MacosStubSite.next, serviceStubNext]
        rfl
      world := pv.world
      mem := fun a ha => by
        have hv := pv.view
        dsimp only [MacosStubSite.next, serviceStubNext, MacosStubSite.mask, macosTarget,
          A64.target] at ha hv ⊢
        cases hhid : s.hidden a
        · rw [ite_eq_right Bool.false_ne_true]
          exact
            hv.agree a
              (by
                change (s.hidden a || inRange (s.sp.toNat + 0 - s.need) s.need a) = false
                simpa [hhid] using ha)
        · rw [ite_eq_left rfl]
          exact pv.hiddenEq a (by simp [hhid])
      regions := pv.regions
      defined := fun _ => rfl
      readable := fun a hra => by
        have hr1 := pv.view.readable a hra
        exact ⟨hr1.1, by cases hh : s.hidden a <;> simp_all⟩
      writable := pv.view.writable }

/-- A single `macosStep` preserving `sp` satisfies `SpWithin` on `[sp - need, sp]`. -/
private theorem macos_spWithin_one (s : MacosStubSite)
    (hstep : macosStep s.env s.imports s.entry = some s.next)
    (hspIn : s.entry.regs Reg.sp = some s.sp) (hspOut : s.next.regs Reg.sp = some s.sp) :
    macosTarget.SpWithin (s.env, s.imports) s.entry 1 (s.sp.toNat + macosTarget.retBytes - s.need)
      (s.sp.toNat + macosTarget.retBytes) := by
  intro k nxt hk hstepN
  have hbounds :
    s.sp.toNat + macosTarget.retBytes - s.need ≤ s.sp.toNat ∧
      s.sp.toNat ≤ s.sp.toNat + macosTarget.retBytes := by
    change s.sp.toNat + 0 - s.need ≤ s.sp.toNat ∧ s.sp.toNat ≤ s.sp.toNat + 0
    omega
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · cases hstepN
    exact ⟨s.sp, hspIn, hbounds.1, hbounds.2⟩
  · obtain ⟨_, hsub, hsubEq⟩ := Option.bind_eq_some_iff.mp hstepN
    cases hsubEq
    rw [← Option.some.inj (hstep.symm.trans hsub)]
    exact ⟨s.sp, hspOut, hbounds.1, hbounds.2⟩

/-- Calling a loaded Mach-O libSystem stub realises the corresponding Linux syscall in at most 1
step. -/
private theorem callServiceStub_realises {env : MachEnv} {imports : List Loader.LoadedImport}
    {imp : Loader.LoadedImport} {number need : Nat} {code : List CodePiece}
    (hsvc : MacosSvcReady env imports imp number) :
    ∀ calls : CallEnv macosTarget.wordBits,
      macosTarget.RealisesWithin (env, imports) code imp.entry need false (some 1)
        (fun _ _ world args mem outcome =>
          macosServiceCalls env.oracle calls imp.symbol world args mem = some outcome) := by
  intro calls entry sp retAddr args linMem hidden outcome _ hentry hview _ hcall
  simp only [macosServiceCalls, hsvc.service] at hcall
  split at hcall
  case isFalse => cases hcall
  case isTrue harity =>
    obtain ⟨arity, har, hlen⟩ := harity
    obtain ⟨out', pv⟩ :=
      SelTarget.perform_view (c :=
        ⟨SyscallSpec.linux, env.oracle, entry.world, linMem, BitVec.ofNat 64 number :: args⟩)
        (target := ⟨entry.mem, fun a => hidden a || inRange (sp.toNat + 0 - need) need a⟩) hview
        hcall
    obtain ⟨pd, pu⟩ :=
      SelTarget.perform_unpacked (c :=
        ⟨env.syscalls, env.oracle, entry.world, entry.mem, BitVec.ofNat 64 number :: args⟩)
        (by
          rw [hsvc.syscalls]
          exact pv.perform)
    let s : MacosStubSite :=
      ⟨env, imports, imp, number, arity, entry, sp, retAddr, args, need, linMem, hidden, outcome,
        out', pd.result⟩
    obtain ⟨hstep, hspKept⟩ :=
      callServiceStub_step (s := s) ⟨hsvc, har, hlen, hentry, pv.perform, pu.callShape.resultsEq⟩
    have hst : macosStep env imports entry = some s.next := hstep
    refine
      ⟨1, s.next, by simp [SelTarget.stepN, macosTarget, hst], ?_,
        macos_spWithin_one s hst hentry.spAt hspKept, fun _ hb => by
        cases hb
        exact Nat.le_refl 1⟩
    cases hex : linuxSyscallExits number
    · exact Or.inl (callServiceStub_exitOk pv pu.callShape.resultsEq hspKept hex)
    · have hnum : (BitVec.ofNat 64 number).toNat = number :=
        Nat.mod_eq_of_lt (Nat.lt_trans (linuxSyscallArity_bounds har).1 (by decide))
      have hnameEq := pu.callShape.nameEq
      rw [← (List.cons.inj pu.callShape.argsEq).1] at hnameEq
      have hpref : s.next.world <+: outcome.world := by
        dsimp [s, MacosStubSite.next, serviceStubNext]
        rw [← pv.world]
        exact List.prefix_refl _
      exact
        Or.inr
          ⟨by simp [s, MacosStubSite.next, serviceStubNext, macosTarget, hex], hpref,
            ⟨(BitVec.ofNat 64 number).toNat, by
              simp [s, MacosStubSite.next, serviceStubNext, macosTarget, pu.callShape.worldEq,
                hnameEq],
              by
              rw [hnum]
              exact hex⟩⟩

/-- Every step of `macosStep` under `SyscallSpec.linux` appends valid `StepEvents` to `world`. -/
private theorem macosStep_events {env : MachEnv} (hs : env.syscalls = SyscallSpec.linux)
    {imports : List Loader.LoadedImport} {state next : MachState}
    (stepped : macosStep env imports state = some next) :
    state.exitStatus = none ∧
      ∃ events,
        next.world = state.world ++ events ∧ Link.StepEvents events next.exitStatus.isSome := by
  unfold macosStep at stepped
  cases hrun : state.exitStatus with
  | some _ => simp [hrun] at stepped
  | none =>
    simp only [hrun, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at stepped
    split at stepped
    · have h := step_events stepped
      rwa [hrun] at h
    · simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at stepped
      obtain ⟨_, _, h⟩ := stepped
      obtain ⟨_, hperf, h⟩ := h
      obtain ⟨_, _, rfl⟩ := h
      have _ := hs
      obtain ⟨event, hworld, hstepEv⟩ := A64.performService_events hperf
      exact ⟨rfl, [event], hworld, hstepEv⟩

/-! ## Mach-O link layout, `macosLink`, and `LinkFormat` -/

/-- The link target for `arm64-macos`, backing `A64.macos`. -/
@[reducible, expose]
public def macosLink : Link.LinkTarget :=
  { toSelTarget := macosTarget
    inhabited := (inferInstance : Inhabited Reg)
    name := "arm64-macos"
    textLayout := textLayout
    reactorInstrs := reactorInstrs
    rootFits := fun _ => true
    stubStack := reactorStack
    stubSteps := reactorSteps
    codeLength := codeLength
    entryCode := "A64.reactorInstrs, run on the macOS model by Millipede.A64.macosReactorRun"
    loadEnv := fun oracle loaded => (machEnv oracle loaded, loaded.imports)
    withC := fun env entries => (MachEnv.withC env.1 entries, env.2)
    start := startState
    cMade := fun env addr sym sig =>
      ∃ entry, MachEnv.cEntryAt env.1 addr = some entry ∧ CEntry.ofSig addr sym sig = .ok entry
    objectFormat := .macho
    os := Os.macos
    execAt := fun loaded addr count =>
      Link.defaultExecAt loaded addr count && macosImportFree loaded.imports addr count
    serviceCalls := macosServiceCalls }

/-- `macosLink.toolchain` equals `A64.macosToolchain`. -/
private theorem macosLink_toolchain_eq : macosLink.toolchain = A64.macosToolchain := by
  dsimp only [macosLink, Link.LinkTarget.toolchain, Link.LinkTarget.width, A64.macosToolchain,
    A64.link, macosTarget, A64.target, A64.kit]
  rfl

/-- `macosLink.target` equals `A64.macos`. -/
private theorem macosLink_target_eq : macosLink.target = A64.macos := by
  change
    Target.mk macosLink.toolchain macosLink.machineModel =
      Target.mk A64.macosToolchain A64.macosMachine
  rw [macosLink_toolchain_eq]
  rfl

/-- View Mach-O link inputs as a `Link.ImportLinkInput` using `MachO.linkOptions`. -/
private abbrev macosImportInput (objects : List Obj.Object) (opts : Linker.LinkOptions)
    (image : Obj.Image) (config : Loader.LoadConfig) (loaded : Loader.Loaded) :
    Link.ImportLinkInput :=
  ⟨objects, opts, MachO.linkOptions opts, image, config, loaded⟩

/-- Constructing a `Link.ImportLoadedLink` from `ObjectFormat.macho.link` and `MachO.load`. -/
private theorem macosImportLink_of {inp : Link.ImportLinkInput}
    (hfmt : inp.formatOpts = MachO.linkOptions inp.opts)
    (hlink : ObjectFormat.macho.link inp.objects inp.opts = .ok inp.image)
    (hload :
      ObjectFormat.macho.load inp.config (ObjectFormat.macho.writeExecutable inp.image) =
        .ok inp.loaded) :
    Nonempty (Link.ImportLoadedLink inp) := by
  simp only [ObjectFormat.macho, bind, Except.bind, Pure.pure, Except.pure] at hlink hload
  split at hlink
  · cases hlink
  rename_i imgRes hlinkImp
  split at hlink
  · cases hlink
  cases hlink
  rename_i hfitsNeg
  have hfits : MachO.imageFits inp.image = true := by simpa using hfitsNeg
  obtain ⟨hdisj, hsized⟩ := MachO.load_mappings hfits hload
  have hbias := MachO.load_bias_aligned hload
  exact
    Link.ImportLoadedLink.ofLinkImports
      { linked := by rwa [hfmt]
        importsNonEmpty := by
          rw [hfmt]
          rfl
        entryEq := by
          rw [hfmt]
          rfl
        width64 := by
          rw [hfmt]
          rfl
        loadedIs := MachO.load_executableBytes hfits inp.loaded hload
        disjoint := hdisj
        sized := hsized
        biasAligned := fun _ => by
          change inp.config.loadBias % 4096 = 0
          dsimp only [MachO.pageSize] at hbias
          omega }

/-- Every macOS service symbol maps to a Linux syscall number via `macosService`. -/
private theorem macosService_of_mem {sym : String}
    (hMem : sym ∈ Link.serviceSymbols macosLink.toolchain) :
    ∃ number, macosService sym = some number := by
  simp only [Link.serviceSymbols, Os.macos, Option.getD_some, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hMem
  rcases hMem with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- Any symbol not in `Link.serviceSymbols macosLink.toolchain` has `macosService sym = none`. -/
private theorem macosService_none_of_not_mem {sym : String}
    (hNot : sym ∉ Link.serviceSymbols macosLink.toolchain) : macosService sym = none := by
  unfold macosService
  cases hFind : (Os.macos.serviceCalls.getD []).find? (·.2 == sym) with
  | none => rfl
  | some p =>
    exfalso
    apply hNot
    exact
      List.mem_map.mpr ⟨p, List.mem_of_find?_eq_some hFind, by simpa using List.find?_some hFind⟩

/-- Every macOS service symbol appears as a loaded import in `m`. -/
private theorem macos_service_import_exists {objects : List Obj.Object} {opts : Linker.LinkOptions}
    {image : Obj.Image} {config : Loader.LoadConfig} {loaded : Loader.Loaded}
    (m : Link.ImportLoadedLink (macosImportInput objects opts image config loaded)) :
    ∀ {sym : String},
      sym ∈ Link.serviceSymbols macosLink.toolchain → ∃ imp ∈ loaded.imports, imp.symbol = sym := by
  intro sym hSvc
  have hb := m.imports_bounds
  have hLen := hb.len
  have hBounds := hb.entry
  dsimp only [macosImportInput, MachO.linkOptions] at hLen hBounds
  have hLen4 : loaded.imports.length = 4 := hLen
  simp only [Link.serviceSymbols, Os.macos, Option.getD_some, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hSvc
  rcases hSvc with rfl | rfl | rfl | rfl
  · exact
      ⟨loaded.imports[0]'(by omega), List.getElem_mem _, (hBounds 0 (by omega) (by decide)).symbol⟩
  · exact
      ⟨loaded.imports[1]'(by omega), List.getElem_mem _, (hBounds 1 (by omega) (by decide)).symbol⟩
  · exact
      ⟨loaded.imports[2]'(by omega), List.getElem_mem _, (hBounds 2 (by omega) (by decide)).symbol⟩
  · exact
      ⟨loaded.imports[3]'(by omega), List.getElem_mem _, (hBounds 3 (by omega) (by decide)).symbol⟩

/-- Service-call specification for `macosLink`. -/
private theorem macosServiceSpec : Link.ServiceCallsSpec macosLink (fun _ _ => True) where
  nonService oracle calls sym hNot := by
    funext world args mem
    simp [macosLink, macosServiceCalls, macosService_none_of_not_mem hNot]
  appends_regions oracle calls sym world args mem out hSvc hCall := by
    obtain ⟨num, hNum⟩ := macosService_of_mem hSvc
    simp only [macosLink, macosServiceCalls, hNum] at hCall
    split at hCall
    · exact Link.perform_appends_regions (c := ⟨oracle, world, mem, _, out⟩) hCall
    · cases hCall
  guardSub _ _ _ := trivial
  implements oracle calls num sym hMem world args mem out hArity hPerf _ := by
    have hSvc : macosService sym = some num := by
      simp only [Os.macos, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    simp only [macosLink, macosServiceCalls, hSvc, hArity, ↓reduceIte]
    exact hPerf

/-- Composition facts for `macosLink`. -/
private theorem macosLink_facts : macosLink.Facts where
  withC_nil _ _ := rfl
  selectWithin := macosOverlay.selectCorrectWithin A64.laws A64.patterns
  codeLength_ge := A64.link_facts.codeLength_ge
  retBytes_le := by decide
  wordBits_eq := Or.inr rfl
  ended _ _ halted := by
    dsimp [macosLink, macosTarget, A64.target] at halted ⊢
    simp [macosStep, halted]
  stepEvents _oracle _loaded _state _next stepped := macosStep_events rfl stepped
  codeKept _env steps _state _next _code ran codeIn :=
    codeIn.of_kept (SelTarget.MemKept.of_stepN macos_laws steps ran)
  loadEnv_oracle _ _ := rfl
  loadEnv_syscalls _ _ := rfl
  loadEnv_executable _oracle _loaded _addr _count := rfl
  loadEnv_noC _ _ _ := rfl
  offset_zero := macos_laws.offset_zero
  relocs := A64.link_facts.relocs
  patch_eq := A64.link_facts.patch_eq
  fnAlign_pos := by decide
  cCall_appends env addr meaning isC := A64.link_facts.cCall_appends env.1 addr meaning isC
  cHidden_made env addr sym sig made := A64.link_facts.cHidden_made env.1 addr sym sig made
  cCall_keepsRegions env addr meaning isC :=
    A64.link_facts.cCall_keepsRegions env.1 addr meaning isC
  fnAlign_dvd_page := by decide
  codeAlign_dvd := by decide
  machineWidth := rfl

/-- C-call composition facts for `macosLink`. -/
private theorem macosLink_cfacts : macosLink.CFacts where
  oracle _ _ := rfl
  syscalls _ _ := rfl
  executable _env _entries _addr _count := rfl
  stepEvents _oracle _loaded _entries _state _next stepped := macosStep_events rfl stepped
  noC oracle loaded entries addr below absent := by
    show (MachEnv.cEntryAt _ _).map _ = none
    rw [MachEnv.cEntryAt_withC_none _ (wordBits := 64) below absent]
    rfl
  made oracle loaded entries entry member alone below sym sig ofSig := by
    have found :=
      (machEnv oracle loaded).cEntryAt_withC_alone (wordBits := 64) ⟨member, alone, below⟩
    refine ⟨⟨entry, found, ofSig⟩, cCallMeaning oracle entry, ?_⟩
    show (MachEnv.cEntryAt _ _).map _ = _
    rw [found]
    rfl
  ccall :=
    Link.Pending.CCall.of_table (L := macosLink) (fun env addr => MachEnv.cEntryAt env.1 addr)
      (fun env addr sym sig made => made) (fun _ _ => rfl)

/-- `macosToolchain.objectFormat.resolveInputs` matches the objects and options of `m`. -/
private theorem macos_resolveInputs_eq {inp : Link.ImportLinkInput} {built : Link.Build}
    (m : Link.ImportLoadedLink inp) (hfmt : inp.formatOpts = MachO.linkOptions inp.opts)
    (hobj : built.objects = inp.objects)
    (hopts : inp.opts = { entry := macosLink.toolchain.entrySymbol, cSymbols := built.cSymbols }) :
    macosToolchain.objectFormat.resolveInputs built.objects
        { entry := macosToolchain.entrySymbol, cSymbols := built.cSymbols } =
      (m.link.objects, m.link.opts) := by
  have hopts' : { entry := macosToolchain.entrySymbol, cSymbols := built.cSymbols } = inp.opts :=
    hopts.symm
  rw [hobj, hopts']
  simp only [macosToolchain, ObjectFormat.macho, Linker.linkImportInputs]
  have hth := m.linkedImports.thunkIs
  rw [hfmt] at hth
  rw [show (MachO.linkOptions inp.opts).imports.isEmpty = false from rfl, hth]
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
  rw [m.objectsEq, m.optsEq, hfmt]

/-- Builds a `Link.LoadedImage` for a linked and loaded arm64 macOS Mach-O executable. -/
private theorem macosLoadedImage_mk {oracle : Oracle} {entries : List CEntry}
    {objects : List Obj.Object} {opts : Linker.LinkOptions} {image : Obj.Image}
    (hLink : macosLink.objectFormat.link objects opts = .ok image) :
    ∀ {config : Loader.LoadConfig} {loaded : Loader.Loaded},
      macosLink.objectFormat.load config (macosLink.objectFormat.writeExecutable image) =
          .ok loaded →
        Nonempty
          (Link.LoadedImage macosLink {} oracle entries objects opts image config loaded) := by
  intro config loaded hLoad
  obtain ⟨m⟩ :=
    macosImportLink_of (inp := macosImportInput objects opts image config loaded) rfl hLink hLoad
  refine
    ⟨{  code := m.userCode
        symbolAddr := m.link.symbolAddr
        symbolAddr_eq := fun built hObj hOpts hImg sym => by
          rw [macosLink_toolchain_eq]
          exact (m.symbolAddr_eq_cAddress (macos_resolveInputs_eq m rfl hObj hOpts) hImg sym).symm
        entry_symbolAddr := m.entry_symbolAddr
        codeIn := fun _ hExec => m.userCode_in rfl hExec
        fn_placed := fun _position _obj _fn hFound hPlaced hRelocs => by
          obtain ⟨addr, bytes, hUser⟩ := m.fn_placed_user macosLink_facts ⟨hFound, hPlaced, hRelocs⟩
          refine
            ⟨addr, bytes, hUser.symbolAddr, hUser.aligned, fun hSvc => ?_, hUser.patched,
              hUser.piece⟩
          obtain ⟨imp, hMem, hSym⟩ := macos_service_import_exists m hSvc
          have hAddr := m.import_symbolAddr hMem
          rw [hSym] at hAddr
          have hEq : addr = imp.entry := Option.some.inj (hUser.symbolAddr.symm.trans hAddr)
          have hLt := hUser.aboveImports imp hMem
          omega
        serviceAddr_lt := fun sym hSvc addr hPlaced => by
          obtain ⟨imp, hMem, hSym⟩ := macos_service_import_exists m hSvc
          have hAddr := m.import_symbolAddr hMem
          rw [hSym] at hAddr
          obtain rfl : addr = imp.entry := Option.some.inj (hPlaced.symm.trans hAddr)
          exact m.import_entry_lt_64 hMem
        serviceRealises :=
          fun _env _hOra _hSys _hExec _hNoC sym hSvc addr need cost calls hPlaced _hRoom hCost => by
          obtain ⟨imp, hMem, hSym⟩ := macos_service_import_exists m hSvc
          have hAddr := m.import_symbolAddr hMem
          rw [hSym] at hAddr
          obtain rfl : addr = imp.entry := Option.some.inj (hPlaced.symm.trans hAddr)
          obtain ⟨number, hNum⟩ := macosService_of_mem hSvc
          have hReal :=
            callServiceStub_realises (env := (machEnv oracle loaded).withC entries) (imports :=
              loaded.imports) (imp := imp) (number := number) (need := need) (code := m.userCode)
              ⟨rfl, m.find_import hMem, by rwa [hSym]⟩ calls
          intro entry sp retAddr args linMem hidden outcome hCodeIn hEntry hView hNeed hCall
          obtain ⟨steps, final, hRan⟩ :=
            hReal entry sp retAddr args linMem hidden outcome hCodeIn hEntry hView hNeed
              (by
                change macosServiceCalls oracle calls imp.symbol _ _ _ = some outcome
                rwa [hSym])
          obtain ⟨hStep, hOut, hSpB⟩ := hRan
          exact
            ⟨steps, final, hStep, hOut, hSpB.1, fun c hc =>
              Nat.le_trans (hSpB.2 1 rfl) (hCost c hc)⟩ }⟩

/-- `Link.LinkFormat` instantiation for `arm64-macos` with Mach-O images and libSystem service
stubs. -/
private theorem macosLinkFormat (run : Link.HeadlineRun) : Link.LinkFormat macosLink run where
  serviceGuard := ⟨fun _ _ => True, macosServiceSpec, fun _s _v _w _r _h => trivial⟩
  loadStack _ _ _ hLoad := MachO.load_stackPlaced hLoad
  policyAndImage :=
    ⟨{},
      { headroom := fun h => by simpa using h
        boundedZero := fun _ => rfl
        enabledStack := fun _ => Nat.zero_le _
        noDisabledService := fun h => by cases h
        shadowOk := fun _d _hd _hs _hs2 h1 => ⟨Nat.zero_le _, fun _ => Nat.zero_le _, h1⟩ },
      fun _objects _opts _image _hPre hLink hLoad => macosLoadedImage_mk hLink hLoad⟩

/-! ## Reactor execution and the headline theorems on macOS -/

/-- A stack pointer equal to `BitVec.ofNat 64 n` within `[low, high]` satisfies `macosLink.SpIn`. -/
private theorem macos_spIn_ofNat {low high n : Nat} {state : MachState}
    (hsp : state.regs .sp = some (BitVec.ofNat 64 n)) (hlt : n < 2 ^ 64) (hlo : low ≤ n)
    (hhi : n ≤ high) : macosLink.SpIn low high state := by
  have hnat : (BitVec.ofNat macosLink.wordBits n).toNat = n :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hlt)
  refine ⟨BitVec.ofNat macosLink.wordBits n, hsp, ?_, ?_⟩
  · rw [hnat]
    exact hlo
  · rw [hnat]
    exact hhi

/-- A `ReactorCode` with `CodeIn` at `mem` satisfies `macosTarget.Placed` for `reactorInstrs`. -/
private theorem macos_placed {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run)
    {mem : Memory} (hIn : macosLink.CodeIn (run.env macosLink) mem code.placement.code) :
    macosTarget.Placed (run.env macosLink) code.placement (A64.reactorInstrs run.stub) code.asm
      mem :=
  ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, hIn⟩

/-- `HeadlineRun.Assumptions A64.macos run` and `ReactorCode macosLink run` imply
`Link.StackFits macosLink run`. -/
private theorem macos_stackFits {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run)
    (assumptions : run.Assumptions macosLink.target) : Link.StackFits macosLink run :=
  code.stackFits_of
    ⟨macosLink_facts, fun _ _ _ hLoad => MachO.load_stackPlaced hLoad, fun _ => by
      simp only [A64.reactorStack, Backend.roundUp16]
      omega⟩
    assumptions

/-- Appending one `macosTarget.step` to a `macosTarget.stepN` run advances the step count by 1. -/
private theorem macos_stepN_succ {env : macosLink.Env} {n : Nat} {s mid entry : MachState}
    (h1 : macosTarget.stepN env n s = some mid) (h2 : macosTarget.step env mid = some entry) :
    macosLink.stepN env (n + 1) s = some (entry : macosLink.State) :=
  (SelTarget.stepN_add macosTarget env n 1 s).trans
    (by
      change Option.bind (macosTarget.stepN env n s) _ = _
      rw [h1]
      change Option.bind (macosTarget.step env mid) some = _
      rw [h2]
      rfl)

/-- The machine loop address at `label 0`, right after `init` returns. -/
private def macosLoopAddr {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run) :
    BitVec macosLink.wordBits :=
  SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 1)
    macosLink.wordBits

/-- The return address at `b 0`, right after `step` returns. -/
private def macosStepRet {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run) :
    BitVec macosLink.wordBits :=
  SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 4)
    macosLink.wordBits

/-- Instructions after the prologue in `A64.reactorInstrs stub` match the 5-instruction loop body. -/
private theorem reactorInstrs_after_prologue (stub : ReactorStub) (k : Nat) (x : Instr)
    (h : [Instr.bl stub.init, .label 0, .addImm .x0 .sp 0, Instr.bl stub.step, .b 0][k]? = some x) :
    (A64.reactorInstrs stub)[(A64.prologue stub.rootBytes).length + k]? = some x := by
  rw [A64.reactorInstrs_eq, List.getElem?_append_right (Nat.le_add_right _ _)]
  simpa [Nat.add_sub_cancel_left] using h

/-- Start-state obligations for `A64.macos` programs under `macosLink`. -/
private theorem macos_start {run : Link.HeadlineRun}
    (assumptions : run.Assumptions macosLink.target) : Link.StartOk macosLink run :=
  ⟨rfl, rfl, by
    have hPtr := (A64.StackInfo.ofPlaced (MachO.load_stackPlaced assumptions.loads)).pointer
    change
      (if Reg.sp = Reg.sp then some (BitVec.ofNat macosLink.wordBits run.loaded.stackPointer)
        else none) =
        _
    simp [hPtr]⟩

/-- Running the reactor prologue on `macosTarget` zeroes registers and the root on the stack and
puts the root address in `x0`. -/
private theorem macos_prologue_runs {s : A64.PrologueSite macosTarget.Env}
    (req : A64.ProloguePlaced macosTarget.Placed s) :
    ∃ steps final, A64.PrologueRunOut macosTarget.stepN macosTarget.SpWithin s final steps := by
  obtain ⟨final, out⟩ := A64.prologue_runsIn req.ready
  obtain ⟨steps, hRun⟩ :=
    SelTarget.RunsIn.machine_le macos_laws macos_oneStep (site :=
      ⟨s.env, s.placement, A64.reactorInstrs s.stub, s.asm,
        s.top - A64.reactorStack s.stub.rootBytes, s.top⟩)
      (slice := ⟨A64.prologue s.stub.rootBytes, 0, s.start, final⟩)
      { run := macosOverlay.runsIn_lift out.run
        at_ := fun i hi => by
          rw [Nat.zero_add]
          exact
            (congrArg (·[i]?) (A64.reactorInstrs_eq s.stub)).trans
              ((List.getElem?_append_left hi).trans (List.getElem?_eq_getElem hi))
        placed := req.placed
        running := req.running }
  have hStepN := hRun.2.1
  have hWithin := hRun.2.2
  have hWithPc :
    macosTarget.withPc s.start (SelTarget.codeAddr s.placement s.asm 0 macosTarget.wordBits) =
      s.start := by
    erw [← req.pc]
    exact macos_laws.withPc_pc s.start
  rw [hWithPc] at hStepN hWithin
  rw [Nat.zero_add] at hStepN
  exact
    ⟨steps, _,
      ⟨hRun.1, hStepN, rfl, out.exitStatus.trans req.running, out.sp, out.x0, out.kept, out.world,
        out.regions, out.rootZero, hWithin⟩⟩

/-- The macOS reactor root address is 16-byte aligned. -/
private theorem macos_rootAligned {run : Link.HeadlineRun}
    (assumptions : run.Assumptions macosLink.target) : run.rootAddr macosLink % 16 = 0 := by
  have hTop := (A64.StackInfo.ofPlaced (MachO.load_stackPlaced assumptions.loads)).topAligned
  change (run.config.stackTop - (16 + Backend.roundUp16 run.rootBytes)) % 16 = 0
  unfold Backend.roundUp16
  omega

/-- Running the reactor prologue and first call to `init` on `macosLink` satisfies
`Link.InitEnters`. -/
private theorem macos_initEnters {run : Link.HeadlineRun}
    (assumptions : run.Assumptions macosLink.target) (code : Link.ReactorCode macosLink run)
    (hReaches : code.CallReaches code.init) : Link.InitEnters code (macosLoopAddr code) := by
  have hSp := A64.StackInfo.ofPlaced (MachO.load_stackPlaced assumptions.loads)
  have hStart := macos_start assumptions
  have hFits := macos_stackFits code assumptions
  have hWrit :
    (macosLink.start run.loaded).mem.writable run.stackLow (run.config.stackTop - run.stackLow) =
      true := by
    have hSized := hSp.sized
    simpa [macosLink, A64.startState, Link.HeadlineRun.stackLow,
      show run.config.stackTop - (run.config.stackTop - run.config.stackSize) = run.config.stackSize
          by omega] using
      hSp.writable
  have hRoom : run.stackLow + A64.reactorStack run.rootBytes ≤ run.config.stackTop := by
    have hCode : A64.reactorStack run.rootBytes + code.init.need ≤ run.config.stackSize :=
      code.initCode.fits
    have hSized := hFits.sized
    simp only [Link.HeadlineRun.stackLow]
    omega
  obtain ⟨steps1, mid, pro⟩ :=
    macos_prologue_runs (s :=
      ⟨run.env macosLink, code.placement, code.asm, run.stub, run.config.stackTop, run.stackLow,
        macosLink.start run.loaded⟩)
      ⟨macos_placed code code.codeIn, code.start.symm, hStart.running,
        ⟨hStart.sp, hSp.topAligned, Nat.lt_of_le_of_lt hSp.below (by decide), hRoom, hWrit⟩⟩
  have hMidFrame : code.InFrame mid :=
    ⟨pro.running, pro.sp, pro.kept, by
      change mid.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true
      rw [(SelTarget.access_of_regions pro.regions _ _).2]
      exact hWrit, fun _ => rfl,
      SelTarget.CodeIn.of_kept code.codeIn (SelTarget.MemKept.of_stepN macos_laws steps1 pro.ran)⟩
  obtain ⟨entry, callOut⟩ :=
    Link.ReactorCode.call_enters
      ⟨macos_laws, macos_patterns, hFits, macos_rootAligned assumptions, by decide⟩ code
      ⟨hReaches, hMidFrame, pro.pc, by
        change
          (A64.reactorInstrs run.stub)[(A64.prologue run.rootBytes).length]? =
            some (.bl code.init.sym)
        rw [code.initSym]
        exact reactorInstrs_after_prologue run.stub 0 (.bl run.stub.init) rfl, ⟨.x0, rfl, pro.x0⟩⟩
  have hRootTop : run.rootAddr macosLink ≤ run.config.stackTop :=
    Nat.le_trans (Nat.le_add_right _ _) hFits.root
  refine
    ⟨steps1 + 1, entry, Nat.succ_pos _, ?_, macos_stepN_succ pro.ran callOut.stepped,
      callOut.entered, callOut.world.trans pro.world,
      (Link.Memory.readBytes_congr fun i _ => callOut.memKept _ (Nat.le_add_right _ _)).trans
        pro.rootZero,
      SelTarget.SpWithin.append
        (pro.within.widen
          (by
            simp only [Link.HeadlineRun.rootAddr, macosLink]
            exact Nat.sub_le _ _)
          (Nat.le_refl _))
        ⟨_, pro.ran, callOut.spWithin.widen (Nat.le_refl _) hRootTop⟩⟩
  have hLe1 := pro.fewer
  change steps1 + 1 ≤ (A64.reactorSteps run.rootBytes).1
  simp only [A64.prologue, A64.pushRecord, A64.zeroRoot_length, A64.reactorSteps,
    List.length_append, List.length_map, List.length_cons, List.length_nil] at hLe1 ⊢
  omega

/-- Machine state after running `add x0, sp, #0` at the top of the macOS reactor step loop. -/
private abbrev macosStepAddMid (run : Link.HeadlineRun) (code : Link.ReactorCode macosLink run)
    (state : MachState) : MachState :=
  { state.setReg .x0 (BitVec.ofNat 64 (run.rootAddr macosLink)) with
    pc := SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 3) }

/-- Outcome of running the `add x0, sp, #0` preamble at `macosLoopAddr`. This is proof-only
evidence. -/
private structure MacosStepAddOut {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run)
    (state : MachState) (steps : Nat) : Prop where
  /-- step count is at most one -/
  fewer : steps ≤ 1
  /-- execution reaches `macosStepAddMid run code state` -/
  ran : macosTarget.stepN (run.env macosLink) steps state = some (macosStepAddMid run code state)
  /-- resulting state stays in the reactor frame -/
  inFrame : code.InFrame (macosStepAddMid run code state)
  /-- stack pointer remains within the reactor frame throughout -/
  within :
    macosTarget.SpWithin (run.env macosLink) state steps
      (run.rootAddr macosLink - macosLink.retBytes) (run.rootAddr macosLink)

/-- Running the `add x0, sp, #0` preamble at `macosLoopAddr` steps to `bl step` in `≤ 1` step. -/
private theorem macos_stepAdd_runs {run : Link.HeadlineRun} {state : MachState}
    (assumptions : run.Assumptions macosLink.target) (code : Link.ReactorCode macosLink run)
    (inFrame : code.InFrame state) (atLoop : macosLink.pc state = macosLoopAddr code) :
    ∃ steps1, MacosStepAddOut code state steps1 := by
  have hFits := macos_stackFits code assumptions
  have hSpState : (state : MachState).regs .sp = some (BitVec.ofNat 64 (run.rootAddr macosLink)) :=
    inFrame.sp
  let midRaw : MachState := state.setReg .x0 (BitVec.ofNat 64 (run.rootAddr macosLink))
  have hAddrLbl :
    SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 2) =
      macosLoopAddr code := by
    have h :=
      FixedAsm.codeAddr_succ ⟨_, _, code.assembled⟩
        ⟨_, _, reactorInstrs_after_prologue run.stub 1 (.label 0) rfl⟩ code.placement
    change
      SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 2) =
        SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 1)
    simpa [show BitVec.ofNat 64 (A64.fixedAsm.size (.label 0)) = 0 from rfl, Nat.add_assoc] using h
  have hExecAdd : macosTarget.exec state (.addImm .x0 .sp 0) = some midRaw := by
    change A64.execBasic state state.pc (.addImm .x0 .sp 0) = _
    simp only [A64.execBasic, hSpState, Bind.bind, Option.bind]
    change
      some
          { state.setReg .x0 (BitVec.ofNat 64 (run.rootAddr macosLink) + 0#64) with
            pc := state.pc } =
        _
    rw [BitVec.add_zero]
    rfl
  have hLtRoot : run.rootAddr macosLink < 2 ^ 64 := by
    have := hFits.below
    simp only [Link.HeadlineRun.rootAddr]
    omega
  have hMidSp :
    (macosStepAddMid run code state).regs .sp =
      some (BitVec.ofNat 64 (run.rootAddr macosLink)) := by
    simpa [macosStepAddMid, MachState.setReg] using hSpState
  obtain ⟨steps1, hRun⟩ :=
    (macos_oneStep (run.env macosLink) code.placement _ code.asm state
          ((A64.prologue run.rootBytes).length + 2) (.addImm .x0 .sp 0) midRaw
          (macos_placed code inFrame.code) inFrame.running (atLoop.trans hAddrLbl.symm)
          (reactorInstrs_after_prologue run.stub 2 _ rfl) rfl hExecAdd).within
      (macos_spIn_ofNat hSpState hLtRoot (Nat.sub_le _ _) (Nat.le_refl _))
      (macos_spIn_ofNat hMidSp hLtRoot (Nat.sub_le _ _) (Nat.le_refl _))
  refine ⟨steps1, hRun.1, hRun.2.1, ?_, hRun.2.2⟩
  exact
    ⟨inFrame.running, hMidSp, fun r hr => by
      let r' : Reg := r
      have hne : r' ≠ Reg.x0 := (by decide : ∀ x ∈ A64.target.keptRegs, x ≠ Reg.x0) r' hr
      have hk : ((state : MachState).regs r').isSome = true := inFrame.kept r hr
      change (if r' = Reg.x0 then _ else (state : MachState).regs r').isSome = true
      rw [ite_eq_right hne]
      exact hk, inFrame.stack, fun _ => rfl, inFrame.code⟩

/-- Running the reactor loop preamble and call to `step` on `macosLink` satisfies
`Link.StepEnters`. -/
private theorem macos_stepEnters {run : Link.HeadlineRun}
    (assumptions : run.Assumptions macosLink.target) (code : Link.ReactorCode macosLink run)
    (hReaches : code.CallReaches code.step) :
    Link.StepEnters code (macosLoopAddr code) (macosStepRet code) 1 := by
  intro state inFrame atLoop
  have hFits := macos_stackFits code assumptions
  obtain ⟨steps1, hAdd⟩ := macos_stepAdd_runs assumptions code inFrame atLoop
  obtain ⟨entry, callOut⟩ :=
    Link.ReactorCode.call_enters
      ⟨macos_laws, macos_patterns, hFits, macos_rootAligned assumptions, by decide⟩ code
      ⟨hReaches, hAdd.inFrame, rfl, by
        change
          (A64.reactorInstrs run.stub)[(A64.prologue run.rootBytes).length + 3]? =
            some (.bl code.step.sym)
        rw [code.stepSym]
        exact reactorInstrs_after_prologue run.stub 3 (.bl run.stub.step) rfl,
        ⟨.x0, rfl, by
          change
            (MachState.setReg state Reg.x0 (BitVec.ofNat 64 (run.rootAddr macosLink))).regs .x0 =
              some (BitVec.ofNat 64 (run.rootAddr macosLink))
          simp [MachState.setReg]⟩⟩
  have hLe1 := hAdd.fewer
  exact
    ⟨steps1 + 1, entry, Nat.succ_pos _, by
      change steps1 + 1 + 1 ≤ (A64.reactorSteps run.rootBytes).2
      simp [A64.reactorSteps]
      omega, macos_stepN_succ hAdd.ran callOut.stepped, by
      simpa [macosStepRet, Nat.add_assoc] using callOut.entered, callOut.world, fun a ha =>
      callOut.memKept a ha, SelTarget.SpWithin.append hAdd.within ⟨_, hAdd.ran, callOut.spWithin⟩⟩

/-- The return branch `b 0` jumps back to `macosLoopAddr code` in at most 1 step. -/
private theorem macos_stepReturns {run : Link.HeadlineRun}
    (assumptions : run.Assumptions macosLink.target) (code : Link.ReactorCode macosLink run) :
    Link.StepReturns code (macosStepRet code) (macosLoopAddr code) 1 := by
  intro state inFrame atRet
  have hFits := macos_stackFits code assumptions
  have hStepCode :
    macosTarget.stepCode (A64.reactorInstrs run.stub) ((A64.prologue run.rootBytes).length + 4)
        state =
      some { pc := (A64.prologue run.rootBytes).length + 1, state := state } := by
    have hget := reactorInstrs_after_prologue run.stub 4 (.b 0) rfl
    unfold SelTarget.stepCode
    erw [hget]
    change (macosTarget.labelIndex (A64.reactorInstrs run.stub) 0).map _ = _
    have hlab :
      macosTarget.labelIndex (A64.reactorInstrs run.stub) 0 =
        A64.target.labelIndex (A64.reactorInstrs run.stub) 0 :=
      congrFun (congrFun macosOverlay.labelIndex_eq (A64.reactorInstrs run.stub)) 0
    rw [hlab, A64.labelIndex_loop]
    rfl
  have hLt : run.rootAddr macosLink < 2 ^ 64 := by
    have := hFits.below
    simp only [Link.HeadlineRun.rootAddr]
    omega
  have hSpIn := macos_spIn_ofNat inFrame.sp hLt (Nat.le_refl _) (Nat.le_refl _)
  obtain ⟨steps, hRun⟩ :=
    (macosOverlay.codeStep A64.laws (site :=
          ⟨run.env macosLink, code.placement, A64.reactorInstrs run.stub, code.asm, state,
            (A64.prologue run.rootBytes).length + 4,
            { pc := (A64.prologue run.rootBytes).length + 1, state := state }⟩)
          ⟨macos_placed code inFrame.code, inFrame.running, atRet, hStepCode⟩).within
      hSpIn (hSpIn.of_sp rfl)
  exact
    ⟨steps, { (state : MachState) with pc := macosLoopAddr code }, hRun.1, hRun.2.1,
      ⟨inFrame.running, inFrame.sp, inFrame.kept, inFrame.stack, fun _ => rfl, inFrame.code⟩, rfl,
      rfl, rfl, hRun.2.2⟩

/-- Arm64 macOS runs its reactor from the loader's start state through `init` and the `step` loop
via `macosStep`. -/
private def macosReactorRun : Link.ReactorRun macosLink where
  loopAddr := macosLoopAddr
  stepRet := macosStepRet
  tailSteps _ := 1
  frameHoldsRoot rootBytes := by
    show rootBytes ≤ 16 + roundUp16 rootBytes
    simp only [roundUp16]
    omega
  start := macos_start
  initEnters := macos_initEnters
  stepEnters := macos_stepEnters
  stepReturns := macos_stepReturns

/-- The macOS machine semantics with C function entries run `macosStep` with `SyscallSpec.linux`
and `cCallMeaning`, matching `macosLink.semanticsC`. -/
@[expose]
public def macosSemanticsC (oracle : Oracle) (loaded : Loader.Loaded) (entries : List CEntry) :
    Sim.Semantics :=
  macosLink.semanticsC oracle loaded entries

/-- The headline theorem statement for `arm64-macos` programs that call C mirrors
`Headline.CStatement` for `A64.macos`, `A64.macosToolchain`, and `A64.macosSemanticsC`. -/
@[expose]
public def macosCStatement : Prop :=
  ∀ (meaning : Oracle → Core.Env) (cUnits units : List CompiledUnit)
    (cSymbols : List (String × Nat)) (entry : Link.ProgramEntry) (built : Link.Build)
    (oracle : Oracle) (config : Loader.LoadConfig) (loaded : Loader.Loaded)
    (sourceStart : Link.Reactor.State) (calls : List (String × Core.Sig)) (entries : List CEntry),
    Link.Headline.CAssumptions A64.macos meaning cUnits units cSymbols entry built oracle config
        loaded sourceStart →
      (∀ steps,
        Link.Steps A64.macosToolchain units steps → Link.CallSites A64.macosToolchain steps calls) →
      Link.cEntries (built.cAddress A64.macosToolchain config) calls = .ok entries →
      Link.Headline.Holds (Link.sourceReactor A64.macos meaning entry oracle)
        (macosSemanticsC oracle loaded entries) sourceStart (A64.macos.machine.start oracle loaded)
        (A64.macos.machine.stackPointer oracle loaded) config.stackTop built.stackBound
        built.stepBound

end Millipede.A64

namespace Millipede.Link.Compose

/-- Every `arm64-macos` program compiled one module at a time, linked into a Mach-O executable, and
loaded by `ObjectFormat.macho.load` safely simulates the source reactor with matching trace
prefixes, stack bound, and step bound on `A64.macosStep`. -/
public theorem a64_macos_headline : Headline.Statement A64.macos := by
  rw [← A64.macosLink_target_eq]
  exact
    Compose.link_headline_of A64.macosLink_facts A64.macosLinkFormat
      (fun h =>
        reactorSim_of A64.macosLink_facts (fun _ _ _ hLoad => MachO.load_stackPlaced hLoad)
          A64.macosReactorRun h)

/-- Every `arm64-macos` program compiled one module at a time and linked with C units or C symbols
into a Mach-O executable safely simulates the source reactor on `A64.macosSemanticsC`. -/
public theorem a64_macos_cheadline : A64.macosCStatement := by
  have h :=
    Compose.link_cheadline_of A64.macosLink_facts A64.macosLinkFormat A64.macosLink_cfacts
      (fun h =>
        reactorSim_of A64.macosLink_facts (fun _ _ _ hLoad => MachO.load_stackPlaced hLoad)
          A64.macosReactorRun h)
  unfold A64.macosCStatement
  unfold Headline.CStatement at h
  rw [A64.macosLink_target_eq, A64.macosLink_toolchain_eq] at h
  exact h

end Millipede.Link.Compose
