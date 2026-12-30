module

public import Millipede.Target.A64.Macos
public import Millipede.Target.A64.ReactorRun
public import Millipede.Target.A64.LinkFacts
public import Millipede.Link.CHeadline
public import Millipede.Object.LinkProofs
public import Millipede.Object.MachOLoadProofs
import Millipede.Backend.SelOverlay
import Millipede.Link.ReactorCall

/-!
# Correctness proofs for `arm64-macos`

Lifts `A64.target` laws and instruction-selection patterns to `A64.macosTarget`, proves that the
four Mach-O libSystem stubs realise Linux syscalls `0`, `1`, `60`, and `231` in one step on
`A64.macosStep`, connects `ObjectFormat.macho.link` and `MachO.load` layout invariants to
`Link.LinkFormat macosLink`, runs the reactor via `macosReactorRun`, and instantiates the shared
`Link.Compose.link_headline_of` and `Link.Compose.link_cheadline_of` theorems to prove
`a64_macos_headline` and `a64_macos_cheadline`.
-/

namespace Millipede.A64

open Millipede.Backend
open Millipede.Core

/-! ## Target lifting and libSystem stubs -/

/-- No loaded Mach-O import entry lies inside `[addr, addr + count)`. -/
@[expose]
public def macosImportFree (imports : List Loader.LoadedImport) (addr count : Nat) : Bool :=
  imports.all fun imp => !Backend.inRange addr count (BitVec.ofNat 64 imp.entry).toNat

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

/-- On any import-free code range `[addr, addr + count)`, `macosStep` equals `A64.step`. -/
private theorem macosStep_eq_step {env : macosTarget.Env} {state : MachState} {addr count : Nat}
    (hfree : macosImportFree env.2 addr count = true) (hlo : addr ≤ state.pc.toNat)
    (hhi : state.pc.toNat < addr + count) : macosStep env.1 env.2 state = step env.1 state := by
  unfold macosStep step
  cases state.exitStatus.isSome with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hnone : env.2.find? (fun imp => BitVec.ofNat 64 imp.entry == state.pc) = none :=
      List.find?_eq_none.mpr fun imp himp heq => by
        have hfree' := List.all_eq_true.mp hfree imp himp
        have hin : Backend.inRange addr count (BitVec.ofNat 64 imp.entry).toNat = true := by
          rw [beq_iff_eq.mp heq]
          simp [Backend.inRange, hlo, hhi]
        simp_all
    simp [hnone]

/-- Taking a prefix of a list of natural numbers does not increase its sum. -/
private theorem list_sum_take_le : ∀ (l : List Nat) (n : Nat), (l.take n).sum ≤ l.sum
  | [], _ => by simp
  | _ :: _, 0 => by simp
  | _ :: xs, n + 1 => by
    simp [List.take_succ_cons]
    exact list_sum_take_le xs n

/-- Any Linux syscall effect produced by `performService` on `A64.syscallArgRegs` preserves
`SelTarget.MemKept`. -/
private theorem memKept_of_performService {spec : SyscallSpec} {oracle : Oracle}
    {machine : Backend.SyscallMachine Reg} {number : Nat} {effect : Backend.SyscallEffect 64}
    (h : Backend.performService spec oracle machine A64.syscallArgRegs number = some effect) :
    SelTarget.MemKept machine.mem effect.mem := by
  unfold Backend.performService at h
  cases hArity : linuxSyscallArity number with
  | none => simp [hArity] at h
  | some arity =>
    cases hArgs : (A64.syscallArgRegs.take arity).mapM machine.regs with
    | none => simp [hArity, hArgs] at h
    | some args =>
      cases hOut :
        spec.perform oracle machine.world machine.mem (BitVec.ofNat 64 number :: args) with
      | none => simp [hArity, hArgs, hOut] at h
      | some outcome =>
        cases hRes : outcome.results.head? with
        | none => simp [hArity, hArgs, hOut, hRes] at h
        | some
          res =>
          simp only [hArity, hArgs, hOut, hRes, bind, pure, Option.bind_some,
            Option.some.injEq] at h
          subst h
          simp only [SyscallSpec.perform] at hOut
          split at hOut
          · rename_i hacc
            simp only [Option.some.injEq] at hOut
            subst hOut
            split
            · exact ⟨rfl, fun _ _ => rfl⟩
            · rename_i hout
              simp only [SyscallBuffers.accessible, SyscallBuffers.writes, hout, Option.toList_some,
                List.cons_append, List.all_cons, Bool.and_eq_true] at hacc
              exact SelTarget.MemKept.of_writeBytes _ hacc.2.1 (List.length_take_le _ _)
          · cases hOut

/-- Every `macosStep` preserves memory regions and read-only bytes. -/
private theorem macos_step_kept (env : MachEnv) (imports : List Loader.LoadedImport)
    (state next : MachState) (stepped : macosStep env imports state = some next) :
    SelTarget.MemKept state.mem next.mem := by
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

/-- Overlay constructing `macosTarget` from `A64.target` and `macosStep`. -/
private def macosOverlay : SelTarget.Overlay A64.target where
  Extra := List Loader.LoadedImport
  guard := macosImportFree
  step := macosStep
  step_eq_on_guard env imports state addr count hfree hlo hhi :=
    macosStep_eq_step (env := (env, imports)) hfree hlo hhi
  step_kept := macos_step_kept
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

/-- `macosTarget.labelIndex` agrees with `A64.target.labelIndex`. -/
private theorem labelIndex_pt (instrs : List Instr) (l : Nat) :
    macosTarget.labelIndex instrs l = A64.target.labelIndex instrs l :=
  congrFun (congrFun macosOverlay.labelIndex_eq instrs) l

/-- Machine laws for `macosTarget`, lifted from `A64.laws`. -/
private theorem macos_laws : macosTarget.Laws :=
  macosOverlay.laws A64.laws

/-- Bounded-stack straight-line runs lift from `A64.target` to `macosTarget`. -/
private theorem lift_runsIn {low high : Nat} {code : List Instr} {state next : MachState}
    (run : A64.target.RunsIn low high code state next) :
    macosTarget.RunsIn low high code state next :=
  macosOverlay.runsIn_lift run

/-- Pattern soundness for `macosTarget`, lifted from `A64.patterns`. -/
private theorem macos_patterns : macosTarget.Patterns :=
  macosOverlay.patterns A64.laws A64.patterns

/-- Instruction selection correctness within a step bound on `macosTarget`. -/
private theorem macos_select_within : macosTarget.SelectCorrectWithin :=
  macosOverlay.selectCorrectWithin A64.laws A64.patterns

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

/-- Data for a single `macosStep` at a libSystem service stub. This is data. -/
private structure ServiceStubStepData where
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
  /-- Linux syscall outcome on machine memory -/
  out : CallOutcome 64
  /-- single result word in `out.results` -/
  res : BitVec 64

/-- Preconditions for stepping a libSystem service stub in one `macosStep`. This is proof-only
evidence. -/
private structure ServiceStubStepReady (d : ServiceStubStepData) : Prop where
  /-- the environment uses the Linux syscall table -/
  syscalls : d.env.syscalls = SyscallSpec.linux
  /-- `d.imports.find?` at `d.imp.entry` returns `d.imp` -/
  found :
    d.imports.find? (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 d.imp.entry) = some d.imp
  /-- `d.imp.symbol` maps to Linux syscall `d.number` -/
  service : macosService d.imp.symbol = some d.number
  /-- `d.number` has arity `d.arity` -/
  arityEq : linuxSyscallArity d.number = some d.arity
  /-- `d.args` has length `d.arity` -/
  argsLen : d.args.length = d.arity
  /-- `d.entry` satisfies `EntryOk` at `d.imp.entry` -/
  entryOk : macosTarget.EntryOk d.imp.entry false d.args d.retAddr d.need d.entry d.sp
  /-- Linux syscall execution on `d.entry` produces `d.out` -/
  performed :
    SyscallSpec.linux.perform d.env.oracle d.entry.world d.entry.mem
        (BitVec.ofNat 64 d.number :: d.args) =
      some d.out
  /-- `d.out` returns the single result word `d.res` -/
  resList : d.out.results = [d.res]

/-- The first `d.arity` AArch64 syscall argument registers hold `d.args` at service stub entry. -/
private theorem callServiceStub_argRegs {d : ServiceStubStepData} (ready : ServiceStubStepReady d) :
    (A64.syscallArgRegs.take d.arity).mapM d.entry.regs = some d.args := by
  have har6 : d.arity ≤ 6 := (linuxSyscallArity_bounds ready.arityEq).2
  refine
    Backend.mapM_regs d.entry.regs (A64.syscallArgRegs.take d.arity) d.args
      (by
        simp [A64.syscallArgRegs, har6]
        exact ready.argsLen.symm)
      fun i hi1 hi2 => ?_
  have hi6 : i < 6 := by
    rw [List.length_take] at hi1
    have hlen6 : A64.syscallArgRegs.length = 6 := rfl
    omega
  have hreg :
    (A64.syscallArgRegs.take d.arity)[i] =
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
    ready.entryOk.args.regArgs i
      (by
        have hlen8 : (macosTarget.kit.conv.argRegs false).length = 8 := rfl
        omega)
      hi2

/-- Executing a libSystem service stub advances `macosStep` to `serviceStubNext` and preserves
`sp`. -/
private theorem callServiceStub_step {d : ServiceStubStepData} (ready : ServiceStubStepReady d) :
    macosStep d.env d.imports d.entry =
        some (serviceStubNext d.entry d.retAddr d.res d.out d.number d.args) ∧
      (serviceStubNext d.entry d.retAddr d.res d.out d.number d.args).regs Reg.sp = some d.sp := by
  have hargRegs := callServiceStub_argRegs ready
  have hperfSvc :
    Backend.performService d.env.syscalls d.env.oracle
        { regs := d.entry.regs, mem := d.entry.mem, world := d.entry.world } A64.syscallArgRegs
        d.number =
      some
        { result := d.res, mem := d.out.mem, world := d.out.world,
          exitStatus :=
            if linuxSyscallExits d.number then some ((d.args.headD 0).toNat % 256) else none } := by
    have hperf'' :
      d.env.syscalls.perform d.env.oracle d.entry.world d.entry.mem
          (BitVec.ofNat 64 d.number :: d.args) =
        some d.out := by
      rw [ready.syscalls]
      exact ready.performed
    have hres0' : d.out.results.head? = some d.res := by
      rw [ready.resList]
      rfl
    simp only [Backend.performService, bind, pure, ready.arityEq, Option.bind_some]
    erw [hargRegs]
    dsimp only [Option.bind]
    erw [hperf'']
    dsimp only [Option.bind]
    erw [hres0']
  refine ⟨?_, ?_⟩
  · unfold macosStep serviceStubNext
    have hrun : d.entry.exitStatus.isSome = false := by
      have hex : d.entry.exitStatus = none := ready.entryOk.running
      simp [hex]
    have hfind' :
      d.imports.find? (fun i => BitVec.ofNat 64 i.entry == d.entry.pc) = some d.imp := by
      have hpc64 : d.entry.pc = BitVec.ofNat 64 d.imp.entry := ready.entryOk.pc
      rw [hpc64]
      exact ready.found
    have hretAt : d.entry.regs Reg.x30 = some d.retAddr := ready.entryOk.retAt
    simp only [hrun, Bool.false_eq_true, ↓reduceIte, hfind', bind, pure, ready.service, hperfSvc,
      hretAt, Option.bind_some]
  · simp only [serviceStubNext, show ¬(Reg.sp = Reg.x0) by decide, ↓reduceIte,
      show A64.callClobbered.contains Reg.sp = false by decide, Bool.false_eq_true]
    exact ready.entryOk.spAt

/-- Context for proving that a loaded Mach-O libSystem stub realises its Linux syscall. This is
data. -/
private structure ServiceStubCtx where
  /-- machine environment -/
  env : MachEnv
  /-- loaded Mach-O import table -/
  imports : List Loader.LoadedImport
  /-- loaded import stub -/
  imp : Loader.LoadedImport
  /-- Linux syscall number corresponding to `imp.symbol` -/
  number : Nat
  /-- executable user code pieces -/
  code : List CodePiece
  /-- fallback call environment for non-service symbols -/
  calls : CallEnv macosTarget.wordBits
  /-- stack room required by the caller -/
  need : Nat

/-- Preconditions for `callServiceStub_realises`. This is proof-only evidence. -/
private structure ServiceStubReady (c : ServiceStubCtx) : Prop where
  /-- the environment uses the Linux syscall table -/
  syscalls : c.env.syscalls = SyscallSpec.linux
  /-- `c.imports.find?` at `c.imp.entry` returns `c.imp` -/
  found :
    c.imports.find? (fun i => BitVec.ofNat 64 i.entry == BitVec.ofNat 64 c.imp.entry) = some c.imp
  /-- `c.imp.symbol` maps to Linux syscall `c.number` -/
  service : macosService c.imp.symbol = some c.number

/-- Call-site data for establishing `macosTarget.ExitOk` on a non-exiting libSystem stub step. This
is data. -/
private structure ServiceStubExitSite (c : ServiceStubCtx) where
  /-- machine state on entry to the stub -/
  entry : MachState
  /-- stack pointer on entry -/
  sp : BitVec 64
  /-- return address in `x30` -/
  retAddr : BitVec 64
  /-- return value placed in `x0` -/
  res' : BitVec 64
  /-- syscall arguments after the syscall number -/
  args : List (BitVec 64)
  /-- source Lin memory -/
  linMem : Memory
  /-- predicate identifying hidden stack bytes -/
  hidden : Nat → Bool
  /-- syscall outcome on `linMem` -/
  outcome : CallOutcome 64
  /-- syscall outcome on `entry.mem` -/
  out' : CallOutcome 64

/-- A non-exiting libSystem stub step satisfies `macosTarget.ExitOk`. -/
private theorem callServiceStub_exitOk {c : ServiceStubCtx} {s : ServiceStubExitSite c}
    (pv :
      SelTarget.PerformView SyscallSpec.linux c.env.oracle s.entry.world s.linMem s.entry.mem
        (fun a => s.hidden a || inRange (s.sp.toNat + macosTarget.retBytes - c.need) c.need a)
        (BitVec.ofNat 64 c.number :: s.args) s.outcome s.out')
    (hresList : s.out'.results = [s.res'])
    (hspKept :
      (serviceStubNext s.entry s.retAddr s.res' s.out' c.number s.args).regs Reg.sp = some s.sp)
    (hex : linuxSyscallExits c.number = false) :
    macosTarget.ExitOk s.entry s.sp s.retAddr c.need s.hidden s.outcome
      (serviceStubNext s.entry s.retAddr s.res' s.out' c.number s.args) := by
  let nextState := serviceStubNext s.entry s.retAddr s.res' s.out' c.number s.args
  have hkeptNC : ∀ r ∈ A64.target.keptRegs, r ≠ Reg.x0 ∧ A64.callClobbered.contains r = false := by
    decide
  have hres0 : s.outcome.results = [s.res'] := pv.results.symm.trans hresList
  exact
    { pc := rfl
      running := by simp [serviceStubNext, macosTarget, hex]
      spKept := by
        change nextState.regs Reg.sp = some (s.sp + BitVec.ofNat 64 0)
        simp only [BitVec.add_zero]
        exact hspKept
      kept := fun r hr => by
        obtain ⟨h1, h2⟩ := hkeptNC r hr
        change nextState.regs r = s.entry.regs r
        dsimp only [nextState, serviceStubNext]
        have hnotClob : A64.callClobbered.contains r ≠ true := by
          rw [h2]
          exact Bool.false_ne_true
        rw [ite_eq_right h1, ite_eq_right hnotClob]
      results := fun i hi1 _ => by
        obtain rfl : i = 0 := by
          rw [hres0] at hi1
          exact Nat.lt_one_iff.mp hi1
        have h0? : s.outcome.results[0]? = some s.res' := by
          rw [hres0]
          rfl
        have h0 : s.outcome.results[0] = s.res' :=
          Option.some.inj ((List.getElem?_eq_getElem hi1).symm.trans h0?)
        change nextState.regs Reg.x0 = some s.outcome.results[0]
        rw [h0]
        rfl
      world := pv.world
      mem := fun a ha => by
        have hv := pv.view
        dsimp only [nextState, serviceStubNext, macosTarget, A64.target] at ha hv ⊢
        cases hhid : s.hidden a
        · rw [ite_eq_right Bool.false_ne_true]
          exact hv.agree a (by simpa [hhid] using ha)
        · rw [ite_eq_left rfl]
          exact pv.hiddenEq a (by simp [hhid])
      regions := pv.regions
      defined := fun _ => rfl
      readable := fun a hra => by
        have hr1 := pv.view.readable a hra
        refine ⟨hr1.1, ?_⟩
        cases hh : s.hidden a <;> simp_all
      writable := pv.view.writable }

/-- Inputs for establishing `macosTarget.ExitedEarly` on an exiting libSystem stub call. This is a
mix of data and proof-only evidence. -/
private structure ServiceStubEarlyReady (c : ServiceStubCtx) (s : ServiceStubExitSite c) where
  /-- expected arity of Linux syscall `c.number` -/
  arity : Nat
  /-- unpacked syscall result and event -/
  pd : SelTarget.PerformData 64
  /-- `linuxSyscallArity c.number` equals `some arity` -/
  har : linuxSyscallArity c.number = some arity
  /-- `PerformView` connecting `s.linMem` and `s.entry.mem` -/
  pv :
    SelTarget.PerformView SyscallSpec.linux c.env.oracle s.entry.world s.linMem s.entry.mem
      (fun a => s.hidden a || inRange (s.sp.toNat + macosTarget.retBytes - c.need) c.need a)
      (BitVec.ofNat 64 c.number :: s.args) s.outcome s.out'
  /-- `PerformUnpacked` relating `s.out'` and `pd` -/
  pu :
    SelTarget.PerformUnpacked
      ⟨c.env.syscalls, c.env.oracle, s.entry.world, s.entry.mem, BitVec.ofNat 64 c.number :: s.args⟩
      s.out' pd
  /-- syscall `c.number` exits the process -/
  hex : linuxSyscallExits c.number = true

/-- An exiting libSystem stub step satisfies `macosTarget.ExitedEarly`. -/
private theorem callServiceStub_exitedEarly {c : ServiceStubCtx} {s : ServiceStubExitSite c}
    (r : ServiceStubEarlyReady c s) :
    macosTarget.ExitedEarly s.outcome
      (serviceStubNext s.entry s.retAddr r.pd.result s.out' c.number s.args) := by
  have hnum : (BitVec.ofNat 64 c.number).toNat = c.number :=
    Nat.mod_eq_of_lt
      (by
        have hlt := (linuxSyscallArity_bounds r.har).1
        omega)
  have hlist := r.pu.callShape.argsEq
  simp only [List.cons.injEq] at hlist
  obtain ⟨hnumEq, _⟩ := hlist
  refine
    ⟨by simp [serviceStubNext, macosTarget, r.hex], by
      dsimp [macosTarget]
      rw [← r.pv.world]
      exact List.prefix_refl _,
      ⟨(BitVec.ofNat 64 c.number).toNat, ?_, by
        rw [hnum]
        exact r.hex⟩⟩
  have hworldEq := r.pu.callShape.worldEq
  have hnameEq := r.pu.callShape.nameEq
  rw [← hnumEq] at hnameEq
  simp [serviceStubNext, macosTarget, hworldEq, hnameEq]

/-- A 1-step libSystem stub call keeps the stack pointer within `[sp - c.need, sp]`. -/
private theorem callServiceStub_spWithin {c : ServiceStubCtx} {s : ServiceStubExitSite c}
    (hstep :
      macosStep c.env c.imports s.entry =
        some (serviceStubNext s.entry s.retAddr s.res' s.out' c.number s.args))
    (hspAt : s.entry.regs Reg.sp = some s.sp)
    (hspKept :
      (serviceStubNext s.entry s.retAddr s.res' s.out' c.number s.args).regs Reg.sp = some s.sp)
    (hroom : c.need ≤ s.sp.toNat) :
    macosTarget.SpWithin (c.env, c.imports) s.entry 1 (s.sp.toNat + macosTarget.retBytes - c.need)
      (s.sp.toNat + macosTarget.retBytes) := by
  intro k next hk hstepN
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · cases hstepN
    exact
      ⟨s.sp, hspAt, by
        change s.sp.toNat + 0 - c.need ≤ s.sp.toNat
        omega, by
        change s.sp.toNat ≤ s.sp.toNat + 0
        omega⟩
  · simp only [SelTarget.stepN, Option.bind_eq_some_iff] at hstepN
    obtain ⟨_, hsub, hsubEq⟩ := hstepN
    cases hsubEq
    change macosStep c.env c.imports s.entry = some _ at hsub
    rw [hstep] at hsub
    cases hsub
    exact
      ⟨s.sp, hspKept, by
        change s.sp.toNat + 0 - c.need ≤ s.sp.toNat
        omega, by
        change s.sp.toNat ≤ s.sp.toNat + 0
        omega⟩

/-- Calling a loaded Mach-O libSystem stub realises the corresponding Linux syscall in at most 1
step. -/
private theorem callServiceStub_realises {c : ServiceStubCtx} (ready : ServiceStubReady c) :
    macosTarget.RealisesWithin (c.env, c.imports) c.code c.imp.entry c.need false (some 1)
      (fun _ _ world args mem outcome =>
        macosServiceCalls c.env.oracle c.calls c.imp.symbol world args mem = some outcome) := by
  intro entry sp retAddr args linMem hidden outcome _ hentry hview _ hcall
  simp only [macosServiceCalls, ready.service] at hcall
  split at hcall
  case isFalse => cases hcall
  case isTrue harity =>
    obtain ⟨arity, har, hlen⟩ := harity
    obtain ⟨out', pv⟩ :=
      SelTarget.perform_view (c :=
        ⟨SyscallSpec.linux, c.env.oracle, entry.world, linMem, BitVec.ofNat 64 c.number :: args⟩)
        (target := ⟨entry.mem, fun a => hidden a || inRange (sp.toNat + 0 - c.need) c.need a⟩) hview
        hcall
    have hperfEnv :
      c.env.syscalls.perform c.env.oracle entry.world entry.mem (BitVec.ofNat 64 c.number :: args) =
        some out' := by
      rw [ready.syscalls]
      exact pv.perform
    obtain ⟨pd, pu⟩ :=
      SelTarget.perform_unpacked (c :=
        ⟨c.env.syscalls, c.env.oracle, entry.world, entry.mem, BitVec.ofNat 64 c.number :: args⟩)
        hperfEnv
    obtain ⟨hstep, hspKept⟩ :=
      callServiceStub_step (d :=
        ⟨c.env, c.imports, c.imp, c.number, arity, entry, sp, retAddr, args, c.need, out',
          pd.result⟩)
        ⟨ready.syscalls, ready.found, ready.service, har, hlen, hentry, pv.perform,
          pu.callShape.resultsEq⟩
    let s : ServiceStubExitSite c :=
      ⟨entry, sp, retAddr, pd.result, args, linMem, hidden, outcome, out'⟩
    let nextState := serviceStubNext entry retAddr pd.result out' c.number args
    refine
      ⟨1, nextState, by simp [SelTarget.stepN, macosTarget, hstep, nextState], ?_,
        callServiceStub_spWithin (s := s) hstep hentry.spAt hspKept hentry.stackRoom.1, fun _ hb =>
        by
        cases hb
        exact Nat.le_refl 1⟩
    cases hex : linuxSyscallExits c.number
    · exact Or.inl (callServiceStub_exitOk (s := s) pv pu.callShape.resultsEq hspKept hex)
    · exact Or.inr (callServiceStub_exitedEarly (s := s) ⟨arity, pd, har, pv, pu, hex⟩)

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
      rw [hrun] at h
      exact h
    · rename_i imp _
      cases hsvc : macosService imp.symbol with
      | none => simp [hsvc] at stepped
      | some number =>
        cases hperf :
          Backend.performService env.syscalls env.oracle ⟨state.regs, state.mem, state.world⟩
            A64.syscallArgRegs number with
        | none => simp [hsvc, hperf] at stepped
        | some effect =>
          cases hret : state.regs Reg.x30 with
          | none => simp [hsvc, hret] at stepped
          | some
            retAddr =>
            simp only [hsvc, hperf, hret, bind, pure, Option.bind_some,
              Option.some.injEq] at stepped
            subst stepped
            have _ := hs
            obtain ⟨event, hworld, hstepEv⟩ := A64.performService_events hperf
            exact ⟨rfl, [event], hworld, hstepEv⟩

/-- An ended macOS process takes no step. -/
private theorem macosStep_ended {env : MachEnv} {imports : List Loader.LoadedImport}
    {state : MachState} (halted : state.exitStatus.isSome = true) :
    macosStep env imports state = none := by simp [macosStep, halted]

/-! ## Mach-O link and load layout -/

/-- Inputs identifying a linked and loaded Mach-O executable. This is data. -/
private structure MacosLoadInputs where
  /-- object files passed to the Mach-O linker -/
  objects : List Obj.Object
  /-- linker options passed to `ObjectFormat.macho.link` -/
  opts : Linker.LinkOptions
  /-- linked Mach-O image -/
  image : Obj.Image
  /-- loader configuration -/
  config : Loader.LoadConfig
  /-- loaded process image -/
  loaded : Loader.Loaded

/-- The link and loader state for a Mach-O executable linked from `inp.objects`: the underlying base
`LoadedLink` on `baseImage`, the Mach-O `LinkedImports` evidence, the code and slot bases of the
four libSystem stubs, and the `ImageFits` / `ImportsFit` facts from `MachO.load`. This is a mix of
data and proof-only evidence. -/
private structure MacosLoadedLink (inp : MacosLoadInputs) where
  /-- AArch64 import thunk template used by `Linker.linkImports` -/
  thunk : Linker.Thunk
  /-- base linked image before attaching Mach-O import descriptors -/
  baseImage : Obj.Image
  /-- symbol resolution produced by the base linker -/
  resolution : Linker.Resolution
  /-- kind runs computed by the base linker -/
  runs : List Linker.KindRun
  /-- virtual base address of the four libSystem stub thunks -/
  code : Nat
  /-- virtual base address of the four libSystem import slots -/
  slots : Nat
  /-- underlying `LoadedLink` for `baseImage` -/
  link : Link.LoadedLink
  /-- `link.resolution` equals `resolution` -/
  resolutionEq : link.resolution = resolution
  /-- `link.opts` equals `MachO.linkOptions inp.opts` -/
  optsEq : link.opts = MachO.linkOptions inp.opts
  /-- primary `__TEXT` segment of `inp.image` -/
  codeSeg : Obj.Segment
  /-- remaining segments of `inp.image` after `codeSeg` -/
  restSegs : List Obj.Segment
  /-- `__DATA` segment holding the import slots -/
  dataSeg : Obj.Segment
  /-- `link.objects` prepends the synthetic libSystem import object to `inp.objects` -/
  objectsEq :
    link.objects = Linker.importObject .aarch64 thunk MachO.libSystemImports :: inp.objects
  /-- `inp.opts.prelude` is empty -/
  preludeEq : inp.opts.prelude = []
  /-- `link.image` equals `baseImage` -/
  imageEq : link.image = baseImage
  /-- `link.config` equals `inp.config` -/
  configEq : link.config = inp.config
  /-- `Linker.LinkedImports` evidence connecting `baseImage` and `inp.image` -/
  linkedImports :
    Linker.LinkedImports inp.objects (MachO.linkOptions inp.opts) inp.image thunk baseImage
      resolution runs code slots
  /-- `inp.loaded` is `Loader.Loaded.ofImage inp.config inp.image` -/
  loadedIs : inp.loaded = Loader.Loaded.ofImage inp.config inp.image
  /-- the loaded stack satisfies `Loader.StackPlaced 0` -/
  stackPlaced : Loader.StackPlaced 0 inp.config inp.loaded
  /-- `inp.image` fits the Mach-O writer layout -/
  imageFits : MachO.ImageFits inp.image codeSeg restSegs
  /-- the four libSystem imports fit in `codeSeg` and `dataSeg` -/
  importsFit : MachO.ImportsFit inp.image codeSeg dataSeg
  /-- `inp.loaded.mappings` equals `link.loaded.mappings` -/
  mappingsEq : inp.loaded.mappings = link.loaded.mappings
  /-- `inp.loaded.executableRegions` equals `link.loaded.executableRegions` -/
  execRegionsEq : inp.loaded.executableRegions = link.loaded.executableRegions
  /-- `inp.loaded.memory.regions` equals `link.loaded.memory.regions` -/
  memRegionsEq : inp.loaded.memory.regions = link.loaded.memory.regions
  /-- `inp.loaded.entry` equals `link.bias + baseImage.entry` -/
  entryEq : inp.loaded.entry = link.bias + baseImage.entry
  /-- `inp.loaded.stackPointer` equals `inp.config.stackTop` -/
  spEq : inp.loaded.stackPointer = inp.config.stackTop
  /-- each AArch64 libSystem stub thunk is 24 bytes long -/
  thunkLen : thunk.bytes.length = 24
  /-- the stub code starts at `codeSeg.vaddr` -/
  codeEqVaddr : code = codeSeg.vaddr

/-- Intermediate Mach-O base-link outputs produced by `Linker.linkImports`. This is data. -/
private structure MacosImportData where
  /-- AArch64 import thunk template -/
  thunk : Linker.Thunk
  /-- base linked image before attaching Mach-O import descriptors -/
  baseImage : Obj.Image
  /-- symbol resolution produced by the base linker -/
  resolution : Linker.Resolution
  /-- kind runs computed by the base linker -/
  runs : List Linker.KindRun
  /-- virtual base address of the four libSystem stub thunks -/
  code : Nat
  /-- virtual base address of the four libSystem import slots -/
  slots : Nat

/-- The loaded Mach-O image shares mappings, executable regions, and memory regions with the base
loaded image. -/
private theorem macos_loaded_regions_eq {inp : MacosLoadInputs} {d : MacosImportData}
    (hli :
      Linker.LinkedImports inp.objects (MachO.linkOptions inp.opts) inp.image d.thunk d.baseImage
        d.resolution d.runs d.code d.slots)
    (hloaded : inp.loaded = Loader.Loaded.ofImage inp.config inp.image)
    (himpFalse : inp.image.imports.isEmpty = false)
    (hbaseEmpty : d.baseImage.imports.isEmpty = true) :
    let baseLoaded := Loader.Loaded.ofImage inp.config d.baseImage
    inp.loaded.mappings = baseLoaded.mappings ∧
      inp.loaded.executableRegions = baseLoaded.executableRegions ∧
      inp.loaded.memory.regions = baseLoaded.memory.regions := by
  dsimp only
  rw [hloaded]
  dsimp only [Loader.Loaded.ofImage]
  rw [hli.segments, hli.entry, hli.positionIndependent, hbaseEmpty, himpFalse]
  simp only [ite_eq_right Bool.false_ne_true, Loader.Loaded.ofSegments]
  exact ⟨rfl, rfl, rfl⟩

/-- The AArch64 libSystem thunk template is 24 bytes long. -/
private theorem macos_thunk_len {opts : Linker.LinkOptions} {thunk : Linker.Thunk}
    (hthunk : Linker.thunkOf (MachO.linkOptions opts).machine = some thunk) :
    thunk.bytes.length = 24 := by
  simp only [MachO.linkOptions, Linker.thunkOf, Option.some.injEq] at hthunk
  rw [← hthunk]
  decide

/-- Proof-only obligations for constructing the base `Link.LoadedLink` underneath a Mach-O image. -/
private structure MacosBaseLinkReady (inp : MacosLoadInputs) (d : MacosImportData) : Prop where
  /-- `inp.opts.prelude` is empty -/
  preludeEq : inp.opts.prelude = []
  /-- `Linker.LinkedImports` evidence for `d` -/
  linkedImports :
    Linker.LinkedImports inp.objects (MachO.linkOptions inp.opts) inp.image d.thunk d.baseImage
      d.resolution d.runs d.code d.slots
  /-- `inp.loaded` is `Loader.Loaded.ofImage inp.config inp.image` -/
  loadedIs : inp.loaded = Loader.Loaded.ofImage inp.config inp.image
  /-- `inp.image` has non-empty imports -/
  impFalse : inp.image.imports.isEmpty = false
  /-- `d.baseImage` has empty imports -/
  baseEmpty : d.baseImage.imports.isEmpty = true
  /-- loaded mappings of `inp.loaded` are disjoint -/
  disjoint : Loader.disjointRegions (inp.loaded.mappings.map Loader.Mapping.region) = true
  /-- loaded mappings of `inp.loaded` satisfy Mach-O size bounds -/
  sized :
    ∀ mp ∈ inp.loaded.mappings,
      mp.bytes.length ≤ mp.region.size ∧ mp.region.base + mp.region.size ≤ 2 ^ 47
  /-- load bias is 16 KiB aligned -/
  bias16 : inp.config.loadBias % 16384 = 0

/-- The base `Link.LoadedLink` for `d.baseImage` underlying a linked and loaded Mach-O image. -/
private def macosBaseLoadedLink {inp : MacosLoadInputs} {d : MacosImportData}
    (ready : MacosBaseLinkReady inp d) : Link.LoadedLink :=
  let baseObjs := Linker.importObject .aarch64 d.thunk MachO.libSystemImports :: inp.objects
  have hobjs :
    Linker.importObject (MachO.linkOptions inp.opts).machine d.thunk
            (MachO.linkOptions inp.opts).imports ::
          (MachO.linkOptions inp.opts).prelude ++
        inp.objects =
      baseObjs := by
    simp [baseObjs, MachO.linkOptions, ready.preludeEq]
  have hloadedEq :=
    macos_loaded_regions_eq ready.linkedImports ready.loadedIs ready.impFalse ready.baseEmpty
  { objects := baseObjs
    opts := MachO.linkOptions inp.opts
    image := d.baseImage
    resolution := d.resolution
    config := inp.config
    loaded := Loader.Loaded.ofImage inp.config d.baseImage
    linked := by
      rw [← hobjs]
      exact ready.linkedImports.baseOk
    resolved := by
      have h := ready.linkedImports.resolved
      rw [ready.linkedImports.runsIs] at h
      simpa [hobjs] using h
    state := by simp [Loader.Loaded.ofImage, ready.baseEmpty]
    disjoint := by
      rw [← hloadedEq.1]
      exact ready.disjoint
    sized := fun mp hmp => by
      apply ready.sized mp
      rw [hloadedEq.1]
      exact hmp
    biasAligned := fun _ => by
      change inp.config.loadBias % 4096 = 0
      have := ready.bias16
      omega }

/-- Constructing `MacosLoadedLink` from `ObjectFormat.macho.link` and `MachO.load`. -/
private theorem macosLoadedLink_of {inp : MacosLoadInputs} (hpre : inp.opts.prelude = [])
    (hlink : ObjectFormat.macho.link inp.objects inp.opts = .ok inp.image)
    (hload :
      ObjectFormat.macho.load inp.config (ObjectFormat.macho.writeExecutable inp.image) =
        .ok inp.loaded) :
    Nonempty (MacosLoadedLink inp) := by
  simp only [ObjectFormat.macho, bind, Except.bind, Pure.pure, Except.pure] at hlink hload
  split at hlink
  · cases hlink
  · rename_i imgRes hlinkImp
    split at hlink
    · cases hlink
    · cases hlink
      rename_i hfitsNeg
      have hfits : MachO.imageFits inp.image = true := by simpa using hfitsNeg
      rcases Linker.linkImports_ok hlinkImp with ⟨hnoImp, -⟩ |
        ⟨_, thunk, baseImage, resolution, runs, code, slots, hli⟩
      · simp [MachO.linkOptions, MachO.libSystemImports] at hnoImp
      · let d : MacosImportData := ⟨thunk, baseImage, resolution, runs, code, slots⟩
        obtain ⟨codeSeg, restSegs, himgFits⟩ := MachO.imageFits_fits hfits
        have himpLen : inp.image.imports.length = 4 := by
          rw [hli.importsLength]
          rfl
        rcases himgFits.imports with himpNil | ⟨dataSeg, himpFit⟩
        · simp [himpNil] at himpLen
        · have hloaded := MachO.load_executableBytes hfits inp.loaded hload
          obtain ⟨hdisj, hsized⟩ := MachO.load_mappings hfits hload
          have hcodeEq : code = codeSeg.vaddr := by
            have h1 :=
              (hli.importEach 0 (by omega)
                  (by
                    rw [← hli.importsLength]
                    omega)).2.2.1
            have h2 := (himpFit.each 0 (by omega)).1
            omega
          obtain ⟨_, baseSpec⟩ := Linker.link_spec ⟨_, _, _, hli.baseOk⟩
          have himpFalse : inp.image.imports.isEmpty = false := by
            cases h : inp.image.imports <;> simp_all
          have hbaseEmpty : baseImage.imports.isEmpty = true := by
            rw [baseSpec.noImports]
            rfl
          have hloadedEq := macos_loaded_regions_eq (d := d) hli hloaded himpFalse hbaseEmpty
          let hbaseLink :=
            macosBaseLoadedLink (d := d)
              ⟨hpre, hli, hloaded, himpFalse, hbaseEmpty, hdisj, hsized,
                MachO.load_bias_aligned hload⟩
          have hbiasEq :
            (if inp.image.positionIndependent then inp.config.loadBias else 0) =
              hbaseLink.bias := by
            unfold Link.LoadedLink.bias
            dsimp only [hbaseLink, macosBaseLoadedLink, d]
            rw [hli.positionIndependent]
            rfl
          refine
            ⟨⟨thunk, baseImage, resolution, runs, code, slots, hbaseLink, rfl, rfl, codeSeg,
                restSegs, dataSeg, rfl, hpre, rfl, rfl, hli, hloaded, MachO.load_stackPlaced hload,
                himgFits, himpFit, hloadedEq.1, hloadedEq.2.1, hloadedEq.2.2, ?_, ?_,
                macos_thunk_len hli.thunkIs, hcodeEq⟩⟩
          · rw [hloaded]
            simp [Loader.Loaded.ofImage, himpFalse, hli.entry, hbiasEq]
            rfl
          · rw [hloaded]
            simp [Loader.Loaded.ofImage, Loader.Loaded.ofSegments, himpFalse]

namespace MacosLoadedLink

/-- All user-code pieces of a Mach-O executable, lying strictly above the 4 libSystem stubs. -/
private def userCode {inp : MacosLoadInputs} (m : MacosLoadedLink inp) : List CodePiece :=
  m.link.textCode.filter fun p => decide (m.link.bias + m.code + 96 ≤ p.base)

/-- The linked Mach-O image carries exactly the four libSystem imports. -/
private theorem imports_four {inp : MacosLoadInputs} (m : MacosLoadedLink inp) :
    inp.image.imports.length = 4 ∧ inp.image.imports.isEmpty = false := by
  have hlen : inp.image.imports.length = 4 := by
    rw [m.linkedImports.importsLength]
    rfl
  exact ⟨hlen, by cases h : inp.image.imports <;> simp_all⟩

/-- The load bias of `inp.image` agrees with `m.link.bias`. -/
private theorem bias_eq {inp : MacosLoadInputs} (m : MacosLoadedLink inp) :
    (if inp.image.positionIndependent then inp.config.loadBias else 0) = m.link.bias := by
  unfold Link.LoadedLink.bias
  rw [m.imageEq, m.configEq, ← m.linkedImports.positionIndependent]

/-- The segments of `m.link.image` split into `m.codeSeg :: m.restSegs`. -/
private theorem segments_eq {inp : MacosLoadInputs} (m : MacosLoadedLink inp) :
    m.link.image.segments = m.codeSeg :: m.restSegs := by
  rw [m.imageEq, ← m.linkedImports.segments]
  exact m.imageFits.segments.1

/-- The unique `.text` segment of `m.link.image` is `m.codeSeg`. -/
private theorem codeSeg_eq {inp : MacosLoadInputs} (m : MacosLoadedLink inp) {seg : Obj.Segment}
    (hseg : seg ∈ m.link.image.segments) (hk : seg.kind = .text) : seg = m.codeSeg := by
  rw [m.segments_eq] at hseg
  exact (List.mem_cons.mp hseg).elim id fun hrest => absurd hk (m.imageFits.segments.2.2 seg hrest)

/-- The loaded import table maps each image import to its biased thunk address. -/
private theorem impList_eq {inp : MacosLoadInputs} (m : MacosLoadedLink inp) :
    inp.loaded.imports =
      inp.image.imports.map fun imp =>
        { symbol := imp.symbol, entry := m.link.bias + imp.thunk } := by
  simpa [Loader.Loaded.ofImage, m.imports_four.2, m.bias_eq] using
    congrArg Loader.Loaded.imports m.loadedIs

/-- Bounds and exact addresses of the four loaded Mach-O libSystem stubs. -/
private theorem imports_bounds {inp : MacosLoadInputs} (m : MacosLoadedLink inp) :
    inp.loaded.imports.length = 4 ∧
      (∀ (i : Nat) (hi4 : i < 4) (hi : i < inp.loaded.imports.length),
        inp.loaded.imports[i].symbol = MachO.libSystemImports[i].symbol ∧
          inp.loaded.imports[i].entry = m.link.bias + m.code + 24 * i ∧
          m.link.bias + m.code ≤ inp.loaded.imports[i].entry ∧
          inp.loaded.imports[i].entry + 24 ≤ m.link.bias + m.code + 96) ∧
      m.link.bias + m.code + 96 ≤ 2 ^ 47 := by
  have himpLen := m.imports_four.1
  refine ⟨by rw [m.impList_eq, List.length_map, himpLen], fun i hi4 hi => ?_, ?_⟩
  · have hie :=
      m.linkedImports.importEach i (by omega)
        (by
          rw [← m.linkedImports.importsLength]
          omega)
    simp only [m.impList_eq, List.getElem_map, hie.2.1, hie.2.2.1, m.thunkLen]
    exact ⟨rfl, by omega, by omega, by omega⟩
  · have hmap :=
      (m.link.segment_mapped
          (by
            rw [m.segments_eq]
            exact .head _)).2
    have hroom := m.importsFit.room.1
    have himpSz : MachO.stubSize * inp.image.imports.length = 96 := by
      rw [himpLen]
      rfl
    rw [m.codeEqVaddr]
    omega

/-- Finding a loaded Mach-O import by its 64-bit entry address uniquely returns `imp`. -/
private theorem find_import {inp : MacosLoadInputs} (m : MacosLoadedLink inp)
    {imp : Loader.LoadedImport} (hmem : imp ∈ inp.loaded.imports) :
    inp.loaded.imports.find? (fun x => BitVec.ofNat 64 x.entry == BitVec.ofNat 64 imp.entry) =
      some imp := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  obtain ⟨_, hbounds, _⟩ := m.imports_bounds
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, i, hi, rfl, fun j hj => ?_⟩
  have hbi := hbounds i (by omega) hi
  have hbj := hbounds j (by omega) (by omega)
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq]
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : inp.loaded.imports[i].entry < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : inp.loaded.imports[j].entry < 2 ^ 64)] at hnat
  omega

/-- The unique `__DATA` segment `m.dataSeg` lies in `m.restSegs`, separate from `m.codeSeg`. -/
private theorem dataSeg_in_restSegs {inp : MacosLoadInputs} (m : MacosLoadedLink inp) :
    m.dataSeg ∈ m.restSegs := by
  have hdataMemF :=
    List.mem_filter.mp
      (by
        rw [m.importsFit.unique]
        exact .head _ : m.dataSeg ∈ _)
  have hdataIn : m.dataSeg ∈ m.codeSeg :: m.restSegs := by
    rw [← m.imageFits.segments.1]
    exact hdataMemF.1
  exact
    (List.mem_cons.mp hdataIn).elim
      (fun heq => by
        exfalso
        have hkind := m.imageFits.segments.2.1
        rw [← heq, of_decide_eq_true hdataMemF.2] at hkind
        cases hkind)
      id

/-- Text bytes in `inp.loaded.memory` agree with `m.link.loaded.memory`, because import slots live
in `__DATA`. -/
private theorem text_bytes_eq {inp : MacosLoadInputs} (m : MacosLoadedLink inp) {addr : Nat}
    (hlo : m.link.bias + m.codeSeg.vaddr ≤ addr)
    (hhi : addr < m.link.bias + m.codeSeg.vaddr + m.codeSeg.bytes.length) :
    inp.loaded.memory.bytes addr = m.link.loaded.memory.bytes addr := by
  have hdataRest := m.dataSeg_in_restSegs
  have hdisj := m.link.disjoint
  rw [m.link.loaded_eq, m.segments_eq] at hdisj
  have hdisj1 :
    Loader.disjointRegions
        ((Loader.imageMapping m.link.bias m.codeSeg).region ::
          ((m.restSegs.map (Loader.imageMapping m.link.bias) ++
                [Loader.stackMapping m.link.config]).map
            (·.region))) =
      true := by
    simpa [Loader.Loaded.ofSegments] using hdisj
  simp only [Loader.disjointRegions, Bool.and_eq_true, List.all_eq_true] at hdisj1
  have hnoOv :=
    hdisj1.1 (Loader.imageMapping m.link.bias m.dataSeg).region
      (List.mem_map.mpr
        ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨m.dataSeg, hdataRest, rfl⟩), rfl⟩)
  have hcodeSz :=
    (m.link.segment_mapped
        (by
          rw [m.segments_eq]
          exact .head _)).2.1
  have hdataSz :=
    (m.link.segment_mapped
        (by
          rw [m.segments_eq]
          exact .tail _ hdataRest)).2.1
  have ⟨himpLen, himpFalse⟩ := m.imports_four
  have hdataRoom := m.importsFit.room.2
  have hnotSlot :
    (inp.image.imports.any fun imp => Loader.inSlot m.link.bias imp addr) = false := by
    rw [Bool.eq_false_iff]
    intro hany
    obtain ⟨_, himp, hin⟩ := List.any_eq_true.mp hany
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
    simp only [Loader.inSlot, Bool.and_eq_true, decide_eq_true_eq,
      (m.importsFit.each i hi).2.1] at hin
    have hov :
      Loader.regionsOverlap (Loader.imageMapping m.link.bias m.codeSeg).region
          (Loader.imageMapping m.link.bias m.dataSeg).region =
        true := by
      unfold Loader.regionsOverlap Loader.imageMapping
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
    simp [hov] at hnoOv
  rw [congrFun (congrArg (fun x => x.memory.bytes) m.loadedIs) addr, m.link.loaded_eq]
  simp only [Loader.Loaded.ofImage, himpFalse, Bool.false_eq_true, ↓reduceIte, m.bias_eq,
    Loader.slotBytes, hnotSlot, Loader.Loaded.ofSegments, m.imageEq, m.configEq,
    ← m.linkedImports.segments]

/-- Witness unpacking a code piece from `Link.LoadedLink.textCode`. This is data. -/
private structure TextCodeWitness where
  /-- source text segment -/
  seg : Obj.Segment
  /-- starting byte offset within `seg` -/
  low : Nat
  /-- byte length of the code slice -/
  count : Nat

/-- Proof-only evidence that `piece` arises from `w` inside `m.link.textCode`. -/
private structure TextCodePiece (m : Link.LoadedLink) (piece : CodePiece) (w : TextCodeWitness) :
    Prop where
  /-- `w.seg` is a segment of `m.image` -/
  inSegs : w.seg ∈ m.image.segments
  /-- `w.seg` is a `.text` segment -/
  isText : w.seg.kind = .text
  /-- `w.low` lies within `w.seg.bytes.length` -/
  lowLe : w.low ≤ w.seg.bytes.length
  /-- `w.low + w.count` lies within `w.seg.bytes.length` -/
  countLe : w.low + w.count ≤ w.seg.bytes.length
  /-- `piece` equals the slice at `m.bias + w.seg.vaddr + w.low` of length `w.count` -/
  pieceEq :
    piece =
      { base := m.bias + w.seg.vaddr + w.low
        bytes := (w.seg.bytes.drop w.low).take w.count }

/-- Every piece of `m.textCode` comes from a `.text` segment slice described by `TextCodePiece`. -/
private theorem textCode_witness {m : Link.LoadedLink} {piece : CodePiece}
    (hp : piece ∈ m.textCode) : ∃ w : TextCodeWitness, TextCodePiece m piece w := by
  simp only [Link.LoadedLink.textCode, List.mem_flatMap, List.mem_filter, beq_iff_eq] at hp
  obtain ⟨seg, hsegKind, hlowMem⟩ := hp
  obtain ⟨low, hlowRange, hcountMem⟩ := hlowMem
  simp only [List.mem_map, List.mem_range] at hlowRange hcountMem
  obtain ⟨count, hcountRange, hpieceEq⟩ := hcountMem
  exact
    ⟨⟨seg, low, count⟩,
      { inSegs := hsegKind.1
        isText := hsegKind.2
        lowLe := by
          dsimp only
          omega
        countLe := by
          dsimp only
          omega
        pieceEq := hpieceEq.symm }⟩

/-- Every piece of `m.userCode` is placed and executable under `macosTarget` in any environment
whose executable predicate matches `defaultExecAt && macosImportFree`. -/
private theorem userCode_in {inp : MacosLoadInputs} (m : MacosLoadedLink inp)
    {env : macosTarget.Env}
    (hexec :
      ∀ addr count,
        macosTarget.executable env addr count =
          (Link.defaultExecAt inp.loaded addr count &&
            macosImportFree inp.loaded.imports addr count)) :
    macosTarget.CodeIn env inp.loaded.memory m.userCode := by
  let baseEnv : MachEnv := A64.machEnv (fun _ _ => default) inp.loaded
  have hbaseIn : A64.link.CodeIn baseEnv m.link.loaded.memory m.link.textCode :=
    m.link.textCode_in
      (fun addr count => by simp [baseEnv, Backend.linuxEnv, MachEnv.executable, m.execRegionsEq])
      (by cases m.link.opts.machine <;> decide)
  intro piece hp
  simp only [userCode, List.mem_filter, decide_eq_true_eq] at hp
  obtain ⟨htc, habove⟩ := hp
  have hpBase := hbaseIn piece htc
  obtain ⟨w, hw⟩ := textCode_witness htc
  have hsegEq := m.codeSeg_eq hw.inSegs hw.isText
  have hpieceEq := hw.pieceEq
  have hlowLe := hw.lowLe
  have hcountLe := hw.countLe
  rw [hsegEq] at hpieceEq hlowLe hcountLe
  subst hpieceEq
  have hlen : (List.take w.count (List.drop w.low m.codeSeg.bytes)).length = w.count := by
    simp
    omega
  have hread :
    inp.loaded.memory.readBytes (m.link.bias + m.codeSeg.vaddr + w.low) w.count =
      m.link.loaded.memory.readBytes (m.link.bias + m.codeSeg.vaddr + w.low) w.count :=
    List.map_congr_left fun i hi =>
      m.text_bytes_eq (by omega)
        (by
          have hlt := List.mem_range.mp hi
          omega)
  have hfree :
    macosImportFree inp.loaded.imports (m.link.bias + m.codeSeg.vaddr + w.low) w.count = true := by
    rw [macosImportFree, List.all_eq_true]
    intro imp himp
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp himp
    obtain ⟨_, hbounds, hlt47⟩ := m.imports_bounds
    have hb := hbounds idx (by omega) hidx
    have himpLt : inp.loaded.imports[idx].entry < 2 ^ 64 := by omega
    rw [m.codeEqVaddr] at hb hlt47 habove
    dsimp only at habove
    simp [Backend.inRange, BitVec.toNat_ofNat, Nat.mod_eq_of_lt himpLt]
    omega
  have hdefExec :
    Link.defaultExecAt inp.loaded (m.link.bias + m.codeSeg.vaddr + w.low) w.count = true := by
    have hf := hpBase.fetchable
    simpa [A64.link, baseEnv, A64.machEnv, Backend.linuxEnv, MachEnv.executable, Link.defaultExecAt,
      hlen] using hf
  refine
    ⟨by
      rw [hlen, hread]
      simpa [hlen] using hpBase.bytesAt, by
      rw [hlen, hexec, hdefExec, hfree]
      rfl, fun i hi => by
      simp only [Memory.writable, m.memRegionsEq]
      exact hpBase.readOnly i hi, hpBase.noWrap⟩

/-- Proof-only evidence that a placed user function lives in `m.userCode` strictly above the four
libSystem stubs. -/
private structure UserFnPlaced {inp : MacosLoadInputs} (m : MacosLoadedLink inp) (fn : PlacedFn)
    (addr : Nat) (bytes : List UInt8) : Prop where
  /-- `fn.name` resolves to `addr` -/
  symbol : m.link.symbolAddr fn.name = some addr
  /-- `addr` is aligned to `A64.target.codeAlign` -/
  aligned : A64.target.codeAlign ∣ addr
  /-- `addr` lies strictly above the four 24-byte libSystem stubs -/
  aboveStubs : m.link.bias + m.code + 96 ≤ addr
  /-- every loaded import entry lies strictly below `addr` -/
  aboveImports : ∀ imp ∈ inp.loaded.imports, imp.entry < addr
  /-- patching `fn.asm` at `addr` yields `bytes` -/
  patched :
    ∀ placement : Placement,
      placement.codeBase = addr →
        placement.symbolAddr = m.link.symbolAddr → patchedBytes placement fn.asm = some bytes
  /-- the patched code piece belongs to `m.userCode` -/
  inUserCode : { base := addr, bytes } ∈ m.userCode

/-- Inputs for placing a single user function from `inp.objects` into `m.userCode`. This is a mix
of data and proof-only evidence. -/
private structure UserFnReq (inp : MacosLoadInputs) where
  /-- index of the source object in `inp.objects` -/
  position : Nat
  /-- source object file -/
  obj : Obj.Object
  /-- placed function within `obj` -/
  fn : PlacedFn
  /-- `obj` sits at `position` in `inp.objects` -/
  atPos : inp.objects[position]? = some obj
  /-- `fn` is placed in `obj` under `A64.link.textLayout` -/
  placed : FnPlaced A64.link.textLayout obj fn
  /-- every relocation of `fn.asm` is PC-relative and fits inside `fn.asm.bytes` -/
  relocs :
    ∀ r ∈ fn.asm.relocs,
      r.kind.isAbsolute = false ∧ r.offset + Linker.fieldWidth r.kind ≤ fn.asm.bytes.length

/-- Every valid function in `inp.objects` is placed in `m.userCode` strictly above all 4 libSystem
stubs. -/
private theorem fn_placed_user {inp : MacosLoadInputs} (m : MacosLoadedLink inp)
    (req : UserFnReq inp) : ∃ addr bytes, UserFnPlaced m req.fn addr bytes := by
  obtain ⟨addr, bytes, hfat⟩ :=
    m.link.fn_placed (layout := A64.link.textLayout)
      ⟨req.position + 1, req.obj, req.fn, by
        rw [m.objectsEq]
        exact req.atPos, req.placed, req.relocs, by decide, by decide⟩
  obtain ⟨secBytes, hsec⟩ := req.placed.text
  obtain ⟨symIdx, hsymIdx, hsymEq⟩ := List.mem_iff_getElem.mp req.placed.symbol
  have hsymAbove :=
    m.linkedImports.textSymbolAbove (by simpa [MachO.linkOptions, m.preludeEq] using req.atPos)
      (List.getElem?_eq_some_iff.mpr ⟨hsymIdx, hsymEq⟩) rfl
      (by
        rw [hsec.1]
        rfl : req.obj.sections[0]? = some ⟨".text", .text, A64.link.textLayout.fnAlign, secBytes⟩)
      rfl
  rw [← m.resolutionEq] at hsymAbove
  obtain ⟨ex, hexFind, hexAddr⟩ := hsymAbove.2 rfl
  have hexAddrSym : m.link.symbolAddr req.fn.name = some (m.link.bias + ex.addr) := by
    simp [Link.LoadedLink.symbolAddr, hexFind]
  have hfatSym := hfat.symbol
  rw [hexAddrSym] at hfatSym
  cases hfatSym
  have habove : m.link.bias + m.code + 96 ≤ m.link.bias + ex.addr := by
    rw [hexAddr]
    rw [m.thunkLen, show (MachO.linkOptions inp.opts).imports.length = 4 from rfl] at hsymAbove
    omega
  refine
    ⟨m.link.bias + ex.addr, bytes,
      { symbol := hexAddrSym
        aligned := Nat.dvd_trans (by decide : 4 ∣ 16) hfat.aligned
        aboveStubs := habove
        aboveImports := fun imp himp => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp himp
          have hlen4 := m.imports_bounds.1
          have hb := (m.imports_bounds.2.1 i (by omega) hi).2.2.2
          omega
        patched := hfat.patched
        inUserCode := by
          simp only [userCode, List.mem_filter, decide_eq_true_eq]
          exact ⟨hfat.piece, habove⟩ }⟩

/-- For each import index `i`, `m.linkedImports.importEach` yields the export entry at
`inp.image.imports[i].thunk` in `m.link.resolution.exports`. -/
private theorem linkedImports_export_at {inp : MacosLoadInputs} (m : MacosLoadedLink inp) {i : Nat}
    (hi : i < inp.image.imports.length) :
    ∃ ex,
      m.link.resolution.exports.find? (fun ex => decide (ex.name = inp.image.imports[i].symbol)) =
          some ex ∧
        ex.addr = inp.image.imports[i].thunk := by
  have hie :=
    m.linkedImports.importEach i hi
      (by
        rw [← m.linkedImports.importsLength]
        omega)
  dsimp only at hie
  have ⟨_, _, hThunkTail⟩ := hie
  have ⟨_, _, hSymAndEx⟩ := hThunkTail
  obtain ⟨ex, hexFind, hexRest⟩ := hSymAndEx.2
  rw [m.resolutionEq]
  exact ⟨ex, hexFind, hexRest.1⟩

/-- Each loaded Mach-O import symbol resolves to `imp.entry` in `m.link.symbolAddr`. -/
private theorem import_symbolAddr {inp : MacosLoadInputs} (m : MacosLoadedLink inp)
    {imp : Loader.LoadedImport} (hmem : imp ∈ inp.loaded.imports) :
    m.link.symbolAddr imp.symbol = some imp.entry := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
  have hmemEq := congrArg (·[i]?) m.impList_eq
  have hiImp : i < inp.image.imports.length := by
    have h4 := m.imports_four.1
    have hb := m.imports_bounds.1
    omega
  obtain ⟨ex, hexFind, hexAddr⟩ := m.linkedImports_export_at hiImp
  simp only [List.getElem?_eq_some_iff.mpr ⟨hi, rfl⟩, List.getElem?_map,
    List.getElem?_eq_some_iff.mpr ⟨hiImp, rfl⟩, Option.map_some, Option.some.injEq] at hmemEq
  rw [hmemEq]
  simp only [Link.LoadedLink.symbolAddr, hexFind, Option.map_some]
  exact congrArg (m.link.bias + ·) hexAddr |> congrArg some

/-- The entry symbol `inp.opts.entry` resolves to `inp.loaded.entry` in `m.link.symbolAddr`. -/
private theorem entry_symbolAddr {inp : MacosLoadInputs} (m : MacosLoadedLink inp) :
    m.link.symbolAddr inp.opts.entry = some inp.loaded.entry := by
  obtain ⟨linkData, linkSpec⟩ := Linker.link_spec ⟨_, _, _, m.linkedImports.baseOk⟩
  have hresOk := linkSpec.resolved
  have hexFind := linkSpec.entryFound
  have hexEntry := linkSpec.imageEntry
  have hres1 := m.link.resolved
  rw [m.objectsEq, m.optsEq] at hres1
  simp only [MachO.linkOptions, m.preludeEq] at hresOk hres1
  simp only [List.singleton_append] at hresOk
  rw [hresOk] at hres1
  have hResEq : linkData.resolution = m.link.resolution := Except.ok.inj hres1
  dsimp only at hexFind hexEntry
  rw [hResEq, show (MachO.linkOptions inp.opts).entry = inp.opts.entry from rfl] at hexFind
  rw [m.entryEq]
  simp [Link.LoadedLink.symbolAddr, hexFind, hexEntry]

/-- Proof-only evidence that `inp` matches the objects, options, and image of `built`. -/
private structure MacosBuildInputs (inp : MacosLoadInputs) (built : Link.Build) : Prop where
  /-- the build objects match `inp.objects` -/
  objectsEq : built.objects = inp.objects
  /-- `inp.opts` uses entry `"_start"` and `built.cSymbols` -/
  optsEq : inp.opts = { entry := "_start", cSymbols := built.cSymbols }
  /-- the built image matches `inp.image` -/
  imageEq : built.image = inp.image

/-- Under a Mach-O link, `Build.cAddress` equals `m.link.symbolAddr`. -/
private theorem symbolAddr_eq_cAddress {inp : MacosLoadInputs} (m : MacosLoadedLink inp)
    {built : Link.Build} (hb : MacosBuildInputs inp built) (sym : String) :
    Link.Build.cAddress macosToolchain built inp.config sym = m.link.symbolAddr sym := by
  unfold Link.Build.cAddress
  have hopts' : { entry := macosToolchain.entrySymbol, cSymbols := built.cSymbols } = inp.opts := by
    rw [hb.optsEq]
    rfl
  have hresIn :
    macosToolchain.objectFormat.resolveInputs built.objects
        { entry := macosToolchain.entrySymbol, cSymbols := built.cSymbols } =
      (m.link.objects, m.link.opts) := by
    rw [hb.objectsEq, hopts']
    simp only [macosToolchain, ObjectFormat.macho, Linker.linkImportInputs]
    have hth : Linker.thunkOf (MachO.linkOptions inp.opts).machine = some m.thunk := by
      simpa [MachO.linkOptions] using m.linkedImports.thunkIs
    rw [show (MachO.linkOptions inp.opts).imports.isEmpty = false from rfl, hth]
    simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
    rw [m.objectsEq, m.optsEq]
    simp only [MachO.linkOptions, m.preludeEq]
    rfl
  have hsym :
    Link.symbolAddress m.link.objects m.link.opts sym =
      Option.map (·.addr) (m.link.resolution.exports.find? fun ex => decide (ex.name = sym)) := by
    unfold Link.symbolAddress Link.symbolExports Link.exportAddress
    rw [m.link.resolved]
    simp only [Except.toOption, bind, Option.map_some, Option.bind_some,
      show (fun (ex : Linker.Export) => ex.name == sym) = (fun ex => decide (ex.name = sym)) from
          funext fun ex => by
            rw [Bool.eq_iff_iff]
            simp]
  rw [hresIn]
  dsimp only
  rw [hsym, hb.imageEq, m.bias_eq]
  unfold Link.LoadedLink.symbolAddr
  cases m.link.resolution.exports.find? fun ex => decide (ex.name = sym) <;> simp [Nat.add_comm]

end MacosLoadedLink

/-! ## `macosLink`, target facts, and Mach-O `LinkFormat` -/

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

/-- Every symbol listed in `Link.serviceSymbols macosLink.toolchain` maps to a Linux syscall
number via `macosService`. -/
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
    have hMem := List.mem_of_find?_eq_some hFind
    have hEq : p.2 = sym := by simpa using List.find?_some hFind
    exact List.mem_map.mpr ⟨p, hMem, hEq⟩

/-- Proof-only evidence that a macOS service symbol `sym` appears as a loaded import `imp` in `m`
below `2 ^ 64` and resolves to `imp.entry` in `m.link.symbolAddr`. -/
private structure MacosServiceImport (inp : MacosLoadInputs) (m : MacosLoadedLink inp)
    (sym : String) (imp : Loader.LoadedImport) : Prop where
  /-- `imp` belongs to `inp.loaded.imports` -/
  mem : imp ∈ inp.loaded.imports
  /-- `imp` carries symbol `sym` -/
  symbol : imp.symbol = sym
  /-- `sym` resolves to `imp.entry` in `m.link.symbolAddr` -/
  addr : m.link.symbolAddr sym = some imp.entry
  /-- `imp.entry` fits in 64 bits -/
  addrLt : imp.entry < 2 ^ 64

/-- Every macOS service symbol appears as a loaded import in `m` below `2 ^ 64` and resolves to its
import stub entry in `m.link.symbolAddr`. -/
private theorem MacosLoadedLink.service_import_exists {inp : MacosLoadInputs}
    (m : MacosLoadedLink inp) {sym : String}
    (hSvc : sym ∈ Link.serviceSymbols macosLink.toolchain) :
    ∃ imp, MacosServiceImport inp m sym imp := by
  obtain ⟨hLen, hBounds, hLt47⟩ := m.imports_bounds
  simp only [Link.serviceSymbols, Os.macos, Option.getD_some, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hSvc
  have mkAt :
    ∀ i (hi4 : i < 4),
      (inp.loaded.imports[i]'(by omega)).symbol = MachO.libSystemImports[i].symbol →
        ∃ imp, MacosServiceImport inp m MachO.libSystemImports[i].symbol imp := by
    intro i hi4 hSym
    have hMem : inp.loaded.imports[i]'(by omega) ∈ inp.loaded.imports := List.getElem_mem (by omega)
    have hAddr := m.import_symbolAddr hMem
    rw [hSym] at hAddr
    have hb := (hBounds i hi4 (by omega)).2.2.2
    exact ⟨inp.loaded.imports[i]'(by omega), ⟨hMem, hSym, hAddr, by omega⟩⟩
  rcases hSvc with rfl | rfl | rfl | rfl
  · exact mkAt 0 (by decide) (hBounds 0 (by decide) (by omega)).1
  · exact mkAt 1 (by decide) (hBounds 1 (by decide) (by omega)).1
  · exact mkAt 2 (by decide) (hBounds 2 (by decide) (by omega)).1
  · exact mkAt 3 (by decide) (hBounds 3 (by decide) (by omega)).1

/-- Any symbol placed strictly above all loaded imports is not a macOS service symbol. -/
private theorem MacosLoadedLink.not_service_of_aboveImports {inp : MacosLoadInputs}
    (m : MacosLoadedLink inp) {sym : String} {addr : Nat} (hSym : m.link.symbolAddr sym = some addr)
    (hAbove : ∀ imp ∈ inp.loaded.imports, imp.entry < addr) :
    sym ∉ Link.serviceSymbols macosLink.toolchain := by
  intro hSvc
  obtain ⟨imp, hImp⟩ := m.service_import_exists hSvc
  have hEq : addr = imp.entry := Option.some.inj (hSym.symm.trans hImp.addr)
  have hLt := hAbove imp hImp.mem
  omega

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

/-- Service-call specification for `macosLink`: `macosServiceCalls` implements every pair in
`Os.macos.serviceCalls`, appends events and keeps memory regions, and defers to `calls` on all
non-service symbols. -/
private theorem macosServiceSpec : Link.ServiceCallsSpec macosLink where
  nonService oracle calls sym hNot := by
    funext world args mem
    simp [macosLink, macosServiceCalls, macosService_none_of_not_mem hNot]
  appends_regions oracle calls sym world args mem out hSvc hCall := by
    obtain ⟨num, hNum⟩ := macosService_of_mem hSvc
    simp only [macosLink, macosServiceCalls, hNum] at hCall
    split at hCall
    · exact Link.perform_appends_regions (c := ⟨oracle, world, mem, _, out⟩) hCall
    · cases hCall
  implements oracle calls num sym hMem world args mem out hArity hPerf := by
    have hSvc : macosService sym = some num := by
      simp only [Os.macos, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false,
        Prod.mk.injEq] at hMem
      rcases hMem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    simp only [macosLink, macosServiceCalls, hSvc, hArity, ↓reduceIte]
    exact hPerf

/-- Composition facts for `macosLink`. -/
private theorem macosLink_facts : macosLink.Facts where
  withC_nil _ _ := rfl
  selectWithin := macos_select_within
  codeLength_ge := A64.link_facts.codeLength_ge
  retBytes_le := by decide
  wordBits_eq := Or.inr rfl
  ended _ _ halted := macosStep_ended halted
  stepEvents oracle loaded state next stepped := macosStep_events rfl stepped
  codeKept env steps state next code ran codeIn :=
    codeIn.of_kept (SelTarget.MemKept.of_stepN macos_laws steps ran)
  loadEnv_oracle _ _ := rfl
  loadEnv_syscalls _ _ := rfl
  loadEnv_executable oracle loaded addr count := rfl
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
  executable env entries addr count := rfl
  stepEvents oracle loaded entries state next stepped := macosStep_events rfl stepped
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

/-- Request parameters and proof obligations for realising a macOS libSystem service call at a
resolved stub address in `m`. This is a mix of data and proof-only evidence. -/
private structure MacosServiceRealiseReq {inp : MacosLoadInputs} (m : MacosLoadedLink inp) where
  /-- oracle supplying syscall results -/
  oracle : Oracle
  /-- loaded C function entries -/
  entries : List CEntry
  /-- macOS service symbol name -/
  sym : String
  /-- resolved stub address -/
  addr : Nat
  /-- stack room required by the caller -/
  need : Nat
  /-- optional step cost bound -/
  cost : Option Nat
  /-- fallback call environment for non-service symbols -/
  calls : CallEnv macosLink.wordBits
  /-- `sym` is a macOS service symbol -/
  isService : sym ∈ Link.serviceSymbols macosLink.toolchain
  /-- `sym` resolves to `addr` in `m.link.symbolAddr` -/
  placed : m.link.symbolAddr sym = some addr
  /-- any explicit cost bound is at least `1` -/
  costPos : ∀ c, cost = some c → 1 ≤ c

/-- Calling a macOS service symbol at its resolved stub address in `m` realises `macosServiceCalls`
within any cost bound that is either unbounded or at least `1`. -/
private theorem MacosLoadedLink.service_realises {inp : MacosLoadInputs} (m : MacosLoadedLink inp)
    (req : MacosServiceRealiseReq m) :
    macosLink.RealisesWithin (macosLink.withC (macosLink.loadEnv req.oracle inp.loaded) req.entries)
      m.userCode req.addr req.need false req.cost fun _ _ world args mem outcome =>
      macosLink.serviceCalls req.oracle req.calls req.sym world args mem = some outcome := by
  obtain ⟨imp, hImp⟩ := m.service_import_exists req.isService
  have hAddrEq : req.addr = imp.entry := Option.some.inj (req.placed.symm.trans hImp.addr)
  obtain ⟨number, hNum⟩ := macosService_of_mem req.isService
  have hImpSvc : macosService imp.symbol = some number := by
    rw [hImp.symbol]
    exact hNum
  have hReal :=
    callServiceStub_realises (c :=
      ⟨(machEnv req.oracle inp.loaded).withC req.entries, inp.loaded.imports, imp, number,
        m.userCode, req.calls, req.need⟩)
      ⟨rfl, m.find_import hImp.mem, hImpSvc⟩
  rw [hAddrEq]
  intro entry sp retAddr args linMem hidden outcome hCodeIn hEntry hView hNeed hCall
  obtain ⟨steps, final, hRan⟩ :=
    hReal entry sp retAddr args linMem hidden outcome hCodeIn hEntry hView hNeed
      (by
        change macosServiceCalls req.oracle req.calls imp.symbol _ _ _ = some outcome
        rw [hImp.symbol]
        exact hCall)
  exact
    ⟨steps, final, hRan.1, hRan.2.1, hRan.2.2.1, fun c hc =>
      Nat.le_trans (hRan.2.2.2 1 rfl) (req.costPos c hc)⟩

/-- Builds a `Link.LoadedImage` for a linked and loaded arm64 macOS Mach-O executable. -/
private theorem macosLoadedImage_of {inp : MacosLoadInputs} (hPre : inp.opts.prelude = [])
    (hLink : macosLink.objectFormat.link inp.objects inp.opts = .ok inp.image)
    (hLoad :
      macosLink.objectFormat.load inp.config (macosLink.objectFormat.writeExecutable inp.image) =
        .ok inp.loaded) :
    Nonempty (Link.LoadedImage macosLink inp.objects inp.opts inp.image inp.config inp.loaded) := by
  obtain ⟨m⟩ := macosLoadedLink_of hPre hLink hLoad
  refine
    ⟨{  code := m.userCode
        symbolAddr := m.link.symbolAddr
        symbolAddr_eq := fun built hObj hOpts hImg sym => by
          rw [macosLink_toolchain_eq]
          exact (m.symbolAddr_eq_cAddress ⟨hObj, hOpts, hImg⟩ sym).symm
        entry_symbolAddr := m.entry_symbolAddr
        codeIn := fun env hExec => m.userCode_in hExec
        fn_placed := fun position obj fn hFound hPlaced hRelocs => by
          obtain ⟨addr, bytes, hUser⟩ :=
            m.fn_placed_user ⟨position, obj, fn, hFound, hPlaced, hRelocs⟩
          exact
            ⟨addr, bytes,
              ⟨hUser.symbol, hUser.aligned,
                m.not_service_of_aboveImports hUser.symbol hUser.aboveImports, hUser.patched,
                hUser.inUserCode⟩⟩
        serviceAddr_lt := fun sym hSvc addr hPlaced => by
          obtain ⟨imp, hImp⟩ := m.service_import_exists hSvc
          obtain rfl : addr = imp.entry := Option.some.inj (hPlaced.symm.trans hImp.addr)
          exact hImp.addrLt
        serviceRealises :=
          fun oracle entries hOra hSys hExec hNoC sym hSvc addr need cost calls hPlaced hRoom
            hCost =>
          m.service_realises
            ⟨oracle, entries, sym, addr, need, cost, calls, hSvc, hPlaced, hCost⟩ }⟩

/-- `Link.LinkFormat` instantiation for `arm64-macos` with Mach-O images and libSystem service
stubs. -/
private theorem macosLinkFormat : Link.LinkFormat macosLink where
  serviceSpec := macosServiceSpec
  loadStack _ _ _ hLoad := MachO.load_stackPlaced hLoad
  loadedImage objects opts image config loaded hPre hLink hLoad :=
    macosLoadedImage_of (inp := ⟨objects, opts, image, config, loaded⟩) hPre hLink hLoad
  serviceShadowOk _ _ _ := Nat.zero_le _

/-! ## Reactor execution and the headline theorems on macOS -/

/-- Converting a natural number below `2 ^ 64` to a `macosLink` word and back is the identity. -/
private theorem macos_ofNat_toNat {n : Nat} (hlt : n < 2 ^ 64) :
    (BitVec.ofNat macosLink.wordBits n).toNat = n :=
  (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt hlt)

/-- A stack pointer equal to `BitVec.ofNat 64 n` within `[low, high]` satisfies `macosLink.SpIn`. -/
private theorem macos_spIn_ofNat {low high n : Nat} {state : MachState}
    (hsp : state.regs .sp = some (BitVec.ofNat 64 n)) (hlt : n < 2 ^ 64) (hlo : low ≤ n)
    (hhi : n ≤ high) : macosLink.SpIn low high state := by
  have hnat := macos_ofNat_toNat hlt
  refine ⟨BitVec.ofNat macosLink.wordBits n, hsp, ?_, ?_⟩
  · rw [hnat]
    exact hlo
  · rw [hnat]
    exact hhi

/-- Each plain instruction of `macosTarget` takes at most one machine step. -/
private theorem macos_oneStep : macosTarget.OneStep :=
  macosOverlay.oneStep A64.laws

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
    ⟨macosLink_facts, macosLinkFormat.loadStack, fun _ => by
      simp only [A64.reactorStack, Backend.roundUp16]
      omega⟩
    assumptions

/-- The root address `run.rootAddr macosLink` is 16-byte aligned when the loaded stack top is. -/
private theorem macos_rootAligned {run : Link.HeadlineRun}
    (loads : Loader.StackPlaced 0 run.config run.loaded) : run.rootAddr macosLink % 16 = 0 := by
  have hTop := (A64.StackInfo.ofPlaced loads).topAligned
  change (run.config.stackTop - (16 + Backend.roundUp16 run.rootBytes)) % 16 = 0
  unfold Backend.roundUp16
  omega

/-- Concatenating two `macosTarget.stepN` runs yields a combined `macosLink.stepN` run. -/
private theorem macos_stepN_add {env : macosLink.Env} {n m : Nat} {s mid last : MachState}
    (h1 : macosTarget.stepN env n s = some mid) (h2 : macosTarget.stepN env m mid = some last) :
    macosLink.stepN env (n + m) s = some (last : macosLink.State) :=
  (SelTarget.stepN_add macosTarget env n m s).trans
    (by
      change Option.bind (macosTarget.stepN env n s) _ = _
      rw [h1]
      exact h2)

/-- Appending one `macosTarget.step` to a `macosTarget.stepN` run advances the step count by 1. -/
private theorem macos_stepN_succ {env : macosLink.Env} {n : Nat} {s mid entry : MachState}
    (h1 : macosTarget.stepN env n s = some mid) (h2 : macosTarget.step env mid = some entry) :
    macosLink.stepN env (n + 1) s = some (entry : macosLink.State) :=
  macos_stepN_add h1
    (by
      change Option.bind (macosTarget.step env mid) some = _
      rw [h2]
      rfl)

/-- Running the reactor prologue on `macosTarget` from `s.start` zeroes registers and the root on
the stack and puts the root address in `x0`. -/
private theorem macos_prologue_runs {s : A64.PrologueSite macosTarget.Env}
    (req : A64.ProloguePlaced macosTarget.Placed s) :
    ∃ steps final, A64.PrologueRunOut macosTarget.stepN macosTarget.SpWithin s final steps := by
  obtain ⟨final, out⟩ := A64.prologue_runsIn req.ready
  obtain ⟨steps, hRun⟩ :=
    SelTarget.RunsIn.machine_le macos_laws macos_oneStep (site :=
      ⟨s.env, s.placement, A64.reactorInstrs s.stub, s.asm,
        s.top - A64.reactorStack s.stub.rootBytes, s.top⟩)
      (slice := ⟨A64.prologue s.stub.rootBytes, 0, s.start, final⟩)
      { run := lift_runsIn out.run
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
      { fewer := hRun.1
        ran := hStepN
        pc := rfl
        running := out.exitStatus.trans req.running
        sp := out.sp
        x0 := out.x0
        kept := out.kept
        world := out.world
        regions := out.regions
        rootZero := out.rootZero
        within := hWithin }⟩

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

/-- Initial stack writability and frame-room obligations for running the reactor prologue. -/
private theorem macos_init_stack_ready {run : Link.HeadlineRun}
    (assumptions : run.Assumptions macosLink.target) (code : Link.ReactorCode macosLink run) :
    (macosLink.start run.loaded).mem.writable run.stackLow (run.config.stackTop - run.stackLow) =
        true ∧
      run.stackLow + A64.reactorStack run.rootBytes ≤ run.config.stackTop := by
  have hSp := A64.StackInfo.ofPlaced (MachO.load_stackPlaced assumptions.loads)
  have hFits := macos_stackFits code assumptions
  refine ⟨?_, ?_⟩
  · change
      run.loaded.memory.writable (run.config.stackTop - run.config.stackSize)
          (run.config.stackTop - (run.config.stackTop - run.config.stackSize)) =
        true
    rw [show
        run.config.stackTop - (run.config.stackTop - run.config.stackSize) = run.config.stackSize
        by
        have := hSp.sized
        omega]
    exact hSp.writable
  · have hFrame := hFits.frame
    have hSized := hFits.sized
    have hStubLe : A64.reactorStack run.rootBytes ≤ run.config.stackSize := by
      have hCode := code.initCode.fits
      have hrb : run.rootBytes macosLink.width = run.rootBytes := rfl
      rw [hrb] at hCode
      change A64.reactorStack run.rootBytes + code.init.need ≤ run.config.stackSize at hCode
      omega
    simp only [Link.HeadlineRun.stackLow]
    omega

/-- Running the reactor prologue and first call to `init` on `macosLink` satisfies
`Link.InitEnters`. -/
private theorem macos_initEnters {run : Link.HeadlineRun}
    (assumptions : run.Assumptions macosLink.target) (code : Link.ReactorCode macosLink run)
    (hReaches : code.CallReaches code.init) : Link.InitEnters code (macosLoopAddr code) := by
  have hSpRaw := MachO.load_stackPlaced assumptions.loads
  have hSp := A64.StackInfo.ofPlaced hSpRaw
  have hStart := macos_start assumptions
  have hFits := macos_stackFits code assumptions
  obtain ⟨hWrit, hRoom⟩ := macos_init_stack_ready assumptions code
  have hBelow63 : run.config.stackTop < 2 ^ 63 := by
    have := hSp.below
    omega
  obtain ⟨steps1, mid, pro⟩ :=
    macos_prologue_runs (s :=
      ⟨run.env macosLink, code.placement, code.asm, run.stub, run.config.stackTop, run.stackLow,
        macosLink.start run.loaded⟩)
      ⟨macos_placed code code.codeIn, code.start.symm, hStart.running,
        ⟨hStart.sp, hSp.topAligned, hBelow63, hRoom, hWrit⟩⟩
  have hMidStack : mid.mem.writable run.stackLow (run.config.stackTop - run.stackLow) = true := by
    rw [(SelTarget.access_of_regions pro.regions _ _).2]
    exact hWrit
  have hMidFrame : code.InFrame mid :=
    ⟨pro.running, pro.sp, pro.kept, hMidStack, fun _ => rfl,
      SelTarget.CodeIn.of_kept code.codeIn (SelTarget.MemKept.of_stepN macos_laws steps1 pro.ran)⟩
  obtain ⟨entry, callOut⟩ :=
    Link.ReactorCode.call_enters
      ⟨macos_laws, macos_patterns, hFits, macos_rootAligned hSpRaw, by decide⟩ code
      ⟨hReaches, hMidFrame, pro.pc, by
        change
          (A64.reactorInstrs run.stub)[(A64.prologue run.rootBytes).length]? =
            some (.bl code.init.sym)
        rw [code.initSym]
        exact reactorInstrs_after_prologue run.stub 0 (.bl run.stub.init) rfl, ⟨.x0, rfl, pro.x0⟩⟩
  have hRootTop : run.rootAddr macosLink ≤ run.config.stackTop := by
    have := hFits.root
    omega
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

/-- Proof-only outcome of the `add x0, sp, #0` preamble instruction before calling `step`. -/
private structure MacosStepAddOut {run : Link.HeadlineRun} (code : Link.ReactorCode macosLink run)
    (state : MachState) (steps1 : Nat) (mid : MachState) : Prop where
  /-- the preamble instruction takes at most 1 step -/
  stepsLe : steps1 ≤ 1
  /-- `state` steps to `mid` in `steps1` steps -/
  stepN : macosTarget.stepN (run.env macosLink) steps1 state = some mid
  /-- `mid` remains in the reactor frame -/
  inFrame : code.InFrame mid
  /-- `mid.pc` sits at the `bl step` instruction -/
  pcAt :
    mid.pc = SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 3)
  /-- `mid.regs .x0` holds `run.rootAddr macosLink` -/
  x0At : mid.regs .x0 = some (BitVec.ofNat 64 (run.rootAddr macosLink))
  /-- `mid.world` equals `state.world` -/
  world : mid.world = state.world
  /-- `mid.mem` equals `state.mem` -/
  mem : mid.mem = state.mem
  /-- the stack pointer stays within `[rootAddr - retBytes, rootAddr]` -/
  spWithin :
    macosTarget.SpWithin (run.env macosLink) state steps1
      (run.rootAddr macosLink - macosLink.retBytes) (run.rootAddr macosLink)

/-- Running the `add x0, sp, #0` instruction at the top of the reactor loop satisfies
`MacosStepAddOut`. -/
private theorem macos_stepEnters_add {run : Link.HeadlineRun}
    (assumptions : run.Assumptions macosLink.target) (code : Link.ReactorCode macosLink run)
    {state : MachState} (inFrame : code.InFrame state)
    (atLoop : macosLink.pc state = macosLoopAddr code) :
    ∃ steps1 mid, MacosStepAddOut code state steps1 mid := by
  have hFits := macos_stackFits code assumptions
  have hSpState : (state : MachState).regs .sp = some (BitVec.ofNat 64 (run.rootAddr macosLink)) :=
    inFrame.sp
  let midRaw : MachState := state.setReg .x0 (BitVec.ofNat 64 (run.rootAddr macosLink))
  let mid : MachState :=
    { midRaw with
      pc := SelTarget.codeAddr code.placement code.asm ((A64.prologue run.rootBytes).length + 3) }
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
  have hMidSp : mid.regs .sp = some (BitVec.ofNat 64 (run.rootAddr macosLink)) := by
    simpa [mid, midRaw, MachState.setReg] using hSpState
  obtain ⟨steps1, hRun⟩ :=
    (macos_oneStep (run.env macosLink) code.placement _ code.asm state
          ((A64.prologue run.rootBytes).length + 2) (.addImm .x0 .sp 0) midRaw
          (macos_placed code inFrame.code) inFrame.running (atLoop.trans hAddrLbl.symm)
          (reactorInstrs_after_prologue run.stub 2 _ rfl) rfl hExecAdd).within
      (macos_spIn_ofNat hSpState hLtRoot (Nat.sub_le _ _) (Nat.le_refl _))
      (macos_spIn_ofNat hMidSp hLtRoot (Nat.sub_le _ _) (Nat.le_refl _))
  have hMidFrame : code.InFrame mid :=
    ⟨inFrame.running, hMidSp, fun r hr => by
      let r' : Reg := r
      have hne : r' ≠ Reg.x0 := (by decide : ∀ x ∈ A64.target.keptRegs, x ≠ Reg.x0) r' hr
      have hk : ((state : MachState).regs r').isSome = true := inFrame.kept r hr
      change (if r' = Reg.x0 then _ else (state : MachState).regs r').isSome = true
      rw [ite_eq_right hne]
      exact hk, inFrame.stack, fun _ => rfl, inFrame.code⟩
  exact
    ⟨steps1, mid, hRun.1, hRun.2.1, hMidFrame, rfl, by
      change mid.regs .x0 = some (BitVec.ofNat 64 (run.rootAddr macosLink))
      simp [mid, midRaw, MachState.setReg], rfl, rfl, hRun.2.2⟩

/-- Running the reactor loop preamble and call to `step` on `macosLink` satisfies
`Link.StepEnters`. -/
private theorem macos_stepEnters {run : Link.HeadlineRun}
    (assumptions : run.Assumptions macosLink.target) (code : Link.ReactorCode macosLink run)
    (hReaches : code.CallReaches code.step) :
    Link.StepEnters code (macosLoopAddr code) (macosStepRet code) 1 := by
  intro state inFrame atLoop
  have hSp := MachO.load_stackPlaced assumptions.loads
  have hFits := macos_stackFits code assumptions
  obtain ⟨steps1, mid, addOut⟩ := macos_stepEnters_add assumptions code inFrame atLoop
  obtain ⟨entry, callOut⟩ :=
    Link.ReactorCode.call_enters
      ⟨macos_laws, macos_patterns, hFits, macos_rootAligned hSp, by decide⟩ code
      ⟨hReaches, addOut.inFrame, addOut.pcAt, by
        change
          (A64.reactorInstrs run.stub)[(A64.prologue run.rootBytes).length + 3]? =
            some (.bl code.step.sym)
        rw [code.stepSym]
        exact reactorInstrs_after_prologue run.stub 3 (.bl run.stub.step) rfl,
        ⟨.x0, rfl, addOut.x0At⟩⟩
  have hLe1 := addOut.stepsLe
  exact
    ⟨steps1 + 1, entry, Nat.succ_pos _, by
      change steps1 + 1 + 1 ≤ (A64.reactorSteps run.rootBytes).2
      simp [A64.reactorSteps]
      omega, macos_stepN_succ addOut.stepN callOut.stepped, by
      simpa [macosStepRet, Nat.add_assoc] using callOut.entered, callOut.world.trans addOut.world,
      fun a ha =>
      (callOut.memKept a ha).trans
        (by
          change mid.mem.bytes a = state.mem.bytes a
          rw [addOut.mem]),
      SelTarget.SpWithin.append addOut.spWithin ⟨_, addOut.stepN, callOut.spWithin⟩⟩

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
    rw [labelIndex_pt, A64.labelIndex_loop]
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
        reactorSim_of A64.macosLink_facts A64.macosLinkFormat.loadStack A64.macosReactorRun h)

/-- Every `arm64-macos` program compiled one module at a time and linked with C units or C symbols
into a Mach-O executable safely simulates the source reactor on `A64.macosSemanticsC`. -/
public theorem a64_macos_cheadline : A64.macosCStatement := by
  have h :=
    Compose.link_cheadline_of A64.macosLink_facts A64.macosLinkFormat A64.macosLink_cfacts
      (fun h =>
        reactorSim_of A64.macosLink_facts A64.macosLinkFormat.loadStack A64.macosReactorRun h)
  unfold A64.macosCStatement
  unfold Headline.CStatement at h
  rw [A64.macosLink_target_eq, A64.macosLink_toolchain_eq] at h
  exact h

end Millipede.Link.Compose
