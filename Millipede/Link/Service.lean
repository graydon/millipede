module

public import Millipede.Link.Target
public import Millipede.Backend.OsProofs
import Millipede.Object.LinkProofs

/-!
# Shared OS service-call lowering and realisation

Targets without a stable system-call trap interface, such as arm64 macOS and x86-64 Windows, lower
each Lin `syscall` instruction into a `call` of an OS service symbol listed in `os.serviceCalls`
before register allocation. This module provides the shared lowering and simulation machinery used
across the parametric link stack.

`serviceLowerFn` lifts `Backend.callServiceFn` uniformly across Linux and service-call operating
systems, and `serviceLower_allocate_ok` unpacks `L.toolchain.allocate` per function.
`serviceLowerFn_runs` proves that service-lowered functions preserve `Lin.Fn.Runs` whenever
`setting.calls` implements every entry of the service table, and `ServiceCallsSpec` packages the
target-level contract for `L.serviceCalls`.
-/

namespace Millipede.Link

open Millipede.Backend

/-- Inputs and outcome of a `SyscallSpec.linux.perform` call. This is data. -/
public structure SyscallPerformCall (wordBits : Nat) where
  /-- oracle supplying syscall results -/
  oracle : Oracle
  /-- world before the syscall -/
  world : World
  /-- memory before the syscall -/
  mem : Memory
  /-- syscall number followed by argument words -/
  args : List (BitVec wordBits)
  /-- syscall outcome -/
  out : CallOutcome wordBits

/-- A Linux syscall performed via `SyscallSpec.linux.perform` appends one event to `world` and
preserves memory regions. -/
public theorem perform_appends_regions {wordBits : Nat} {c : SyscallPerformCall wordBits}
    (performed : SyscallSpec.linux.perform c.oracle c.world c.mem c.args = some c.out) :
    c.world <+: c.out.world ∧ c.out.mem.regions = c.mem.regions := by
  cases hArgs : c.args with
  | nil => simp [SyscallSpec.perform, hArgs] at performed
  | cons _ _ =>
    simp only [SyscallSpec.perform, hArgs] at performed
    split at performed
    · have hOut := Option.some.inj performed
      rw [← hOut]
      exact ⟨⟨[_], rfl⟩, by cases (SyscallSpec.linux.buffers _ _).output <;> rfl⟩
    · cases performed

/-! ## Per-function service lowering -/

/-- Lowers every system call in `fn` through `os.serviceCalls`, or leaves `fn` unchanged when the
OS traps system calls directly. -/
@[expose]
public def serviceLowerFn (os : Os) (fn : Lin.Fn Nat) : Except String (Lin.Fn Nat) :=
  match os.serviceCalls with
  | none => .ok fn
  | some table => Backend.callServiceFn table fn

/-- `serviceLowerFn` keeps the function's symbol name. -/
public theorem serviceLowerFn_name {os : Os} {fn fn' : Lin.Fn Nat}
    (ok : serviceLowerFn os fn = .ok fn') : fn'.name = fn.name := by
  unfold serviceLowerFn at ok
  cases h : os.serviceCalls with
  | none =>
    rw [h] at ok
    cases ok
    rfl
  | some table =>
    rw [h] at ok
    exact Backend.callServiceFn_name ok

/-- `serviceLowerFn` keeps the byte size of the function's data block. -/
public theorem serviceLowerFn_dataBytes {os : Os} {fn fn' : Lin.Fn Nat}
    (ok : serviceLowerFn os fn = .ok fn') : fn'.dataBytes = fn.dataBytes := by
  unfold serviceLowerFn at ok
  cases h : os.serviceCalls with
  | none =>
    rw [h] at ok
    cases ok
    rfl
  | some table =>
    rw [h] at ok
    exact Backend.callServiceFn_dataBytes ok

/-- `serviceLowerFn` keeps whether the function's result goes through a hidden pointer. -/
public theorem serviceLowerFn_hiddenResult {os : Os} {fn fn' : Lin.Fn Nat}
    (ok : serviceLowerFn os fn = .ok fn') : fn'.hiddenResult = fn.hiddenResult := by
  unfold serviceLowerFn at ok
  cases h : os.serviceCalls with
  | none =>
    rw [h] at ok
    cases ok
    rfl
  | some table =>
    rw [h] at ok
    exact Backend.callServiceFn_hiddenResult ok

/-- `serviceLowerFn` keeps the function's hidden-result callees. -/
public theorem serviceLowerFn_hiddenCalls {os : Os} {fn fn' : Lin.Fn Nat}
    (ok : serviceLowerFn os fn = .ok fn') : fn'.hiddenCalls = fn.hiddenCalls := by
  unfold serviceLowerFn at ok
  cases h : os.serviceCalls with
  | none =>
    rw [h] at ok
    cases ok
    rfl
  | some table =>
    rw [h] at ok
    exact Backend.callServiceFn_hiddenCalls ok

/-- Unpacking `L.toolchain.allocate` relates each function of `mod` by position through
`serviceLowerFn L.os` and `Backend.runFn`. -/
public theorem serviceLower_allocate_ok {L : LinkTarget} {mod : Lin.Module Nat}
    {allocated : Lin.Module (Lin.Loc L.Reg)} (ok : L.toolchain.allocate mod = .ok allocated) :
    allocated.fns.length = mod.fns.length ∧
      ∀ (index : Nat) (fn : Lin.Fn Nat),
        mod.fns[index]? = some fn →
          ∃ fnAlloc,
            allocated.fns[index]? = some fnAlloc ∧
              (serviceLowerFn L.os fn >>= Backend.runFn L.kit.conv L.wordBits) = .ok fnAlloc := by
  dsimp only [LinkTarget.toolchain] at ok
  cases hSvc : L.os.serviceCalls with
  | none =>
    rw [hSvc] at ok
    have hRun := Backend.run_ok ok
    refine ⟨hRun.2.2.1, fun index fn found => ?_⟩
    obtain ⟨fnAlloc, hAllocAt, hFn⟩ := hRun.2.2.2 index fn found
    exact ⟨fnAlloc, hAllocAt, by simp [serviceLowerFn, hSvc, bind, Except.bind, hFn]⟩
  | some table =>
    rw [hSvc] at ok
    obtain ⟨servicedMod, hServ, hRunMod⟩ := Bytes.bind_eq_ok.mp ok
    have hServOk := Backend.callServices_ok hSvc hServ
    have hRunOk := Backend.run_ok hRunMod
    refine ⟨hRunOk.2.2.1.trans hServOk.2.2.1, fun index fn found => ?_⟩
    obtain ⟨servicedFn, hServFound, hServFn⟩ := hServOk.2.2.2 index fn found
    obtain ⟨fnAlloc, hAllocAt, hRunFn⟩ := hRunOk.2.2.2 index servicedFn hServFound
    exact
      ⟨fnAlloc, hAllocAt, by simp only [serviceLowerFn, hSvc, bind, Except.bind, hServFn, hRunFn]⟩

/-! ## Simulation across `callServiceFn` -/

/-- A successful `List.lookup` entry belongs to the association list. -/
private theorem mem_of_lookup_eq_some {α β : Type} [BEq α] [LawfulBEq α] {k : α} {v : β} :
    ∀ {xs : List (α × β)}, xs.lookup k = some v → (k, v) ∈ xs
  | [], h => by cases h
  | (k', v') :: rest, h => by
    simp only [List.lookup] at h
    cases hk : (k == k') with
    | true =>
      rw [hk] at h
      cases h
      rw [eq_of_beq hk]
      exact List.mem_cons_self
    | false =>
      rw [hk] at h
      exact List.mem_cons_of_mem _ (mem_of_lookup_eq_some h)

/-- A service-call translation table and `Lin.Setting` under which service-lowered calls execute
identically to the original `syscall` instructions. This is a mix of data and proof-only evidence. -/
private structure ServiceCallSetting where
  /-- word width in bits -/
  wordBits : Nat
  /-- table mapping Linux syscall numbers to service symbol names -/
  table : List (Nat × String)
  /-- Lin execution setting -/
  setting : Lin.Setting Nat wordBits
  /-- calls do not clobber virtual locations -/
  noClobber : ∀ loc, setting.clobbered loc = false
  /-- every `(num, sym)` in `table` is implemented by `setting.calls sym` -/
  implements :
    ∀ {num sym},
      (num, sym) ∈ table →
        ∀ {world args mem out},
          (∃ arity, linuxSyscallArity num = some arity ∧ args.length = arity) →
            setting.syscalls.perform setting.oracle world mem (BitVec.ofNat wordBits num :: args) =
              some out →
            setting.calls sym world args mem = some out

/-- A single `Lin.step` in `fn` matches the corresponding step in `callServiceFn hs.table fn` when
`hs` satisfies `ServiceCallSetting`. -/
private theorem callServiceFn_step_same (hs : ServiceCallSetting) {fn fn' : Lin.Fn Nat}
    (ok : Backend.callServiceFn hs.table fn = .ok fn') {state : Lin.State Nat hs.wordBits}
    {cfg : Lin.Config Nat hs.wordBits} (hstep : Lin.step hs.setting fn.code state = some cfg) :
    Lin.step hs.setting fn'.code state = some cfg := by
  cases hfound : fn.code[state.pc]? with
  | none =>
    rw [Backend.step_none hs.setting hfound] at hstep
    cases hstep
  | some
    instr =>
    obtain ⟨instr', hfound', stepOk⟩ := Backend.callServiceFn_code_getElem? ok hfound
    cases instr with
    | syscall args dst =>
      cases args with
      | nil => simp [Backend.callService] at stepOk
      | cons head rest =>
        cases head with
        | loc _ => simp [Backend.callService] at stepOk
        | imm number =>
          simp only [Backend.callService] at stepOk
          cases hlook : hs.table.lookup number with
          | none => simp [hlook] at stepOk
          | some symbol =>
            simp only [hlook] at stepOk
            split at stepOk
            · rename_i harity
              simp only [pure, Except.pure, Except.ok.injEq] at stepOk
              subst stepOk
              rw [Backend.step_syscall hs.setting hfound] at hstep
              obtain ⟨outcome, hperf, hrest⟩ := Option.bind_eq_some_iff.mp hstep
              have hmem := mem_of_lookup_eq_some hlook
              rw [Backend.step_call hs.setting hfound',
                hs.implements hmem ⟨rest.length, harity, by simp [Lin.Operand.evalList]⟩
                  (by simpa [Lin.Operand.evalList, Lin.Operand.eval] using hperf)]
              simpa [show
                    (fun l =>
                        if hs.setting.clobbered l = true then hs.setting.junk (state.calls + 1) l
                        else state.vals l) =
                      state.vals
                    from funext fun l => by simp [hs.noClobber l]] using
                hrest
            · cases stepOk
    | call sym args dsts
      cCall =>
      simp only [Backend.callService, pure, Except.pure, Except.ok.injEq] at stepOk
      subst stepOk
      rw [Backend.step_call hs.setting hfound] at hstep
      rwa [Backend.step_call hs.setting hfound']
    | frameAddr dst
      off =>
      simp only [Backend.callService, pure, Except.pure, Except.ok.injEq] at stepOk
      subst stepOk
      rw [Backend.step_frameAddr hs.setting hfound] at hstep
      rwa [Backend.step_frameAddr hs.setting hfound']
    | _ =>
      simp only [Backend.callService, pure, Except.pure, Except.ok.injEq] at stepOk
      subst stepOk
      simpa [Lin.step, hfound, hfound', Lin.State.jump, Backend.callServiceFn_findLabel ok] using
        hstep

/-- Service-lowering preserves `Lin.Fn.Runs` whenever `hs` satisfies `ServiceCallSetting`. -/
private theorem callServiceFn_sameSetting_runs (hs : ServiceCallSetting) {fn fn' : Lin.Fn Nat}
    (ok : Backend.callServiceFn hs.table fn = .ok fn') {call : Lin.CallInputs hs.wordBits}
    {out : Lin.Returned hs.wordBits} (runs : fn.Runs hs.setting call.args call.mem call.world out) :
    fn'.Runs hs.setting call.args call.mem call.world out := by
  let rec recSteps :
    ∀ steps s c,
      Lin.runSteps hs.setting fn.code steps (.running s) = some c →
        Lin.runSteps hs.setting fn'.code steps (.running s) = some c
    | 0, _, _, h => by simpa [Lin.runSteps] using h
    | n + 1, s, c, h => by
      simp only [Lin.runSteps] at h ⊢
      cases hst : Lin.step hs.setting fn.code s with
      | none =>
        rw [hst] at h
        cases h
      | some nxt =>
        rw [hst] at h
        rw [callServiceFn_step_same hs ok hst]
        cases nxt with
        | returned _ => simpa using h
        | running ns => exact recSteps n ns c h
  obtain ⟨⟨steps, hran⟩, hres⟩ := runs
  unfold Lin.Fn.run at hran
  obtain ⟨es, he, hrun⟩ := Option.bind_eq_some_iff.mp hran
  obtain ⟨inner, hinner, hl⟩ := Option.map_eq_some_iff.mp hrun
  refine ⟨⟨steps, ?_⟩, ?_⟩
  · simp only [Lin.Fn.run, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    exact
      ⟨es, by
        simpa [Lin.Fn.entry, Backend.callServiceFn_dataBytes ok,
          Backend.callServiceFn_params ok] using he,
        inner, recSteps steps es inner hinner, by
        simpa [Backend.callServiceFn_dataBytes ok] using hl⟩
  · rw [Backend.callServiceFn_results ok]
    exact hres

/-! ## Target-level service-call contracts -/

/-- `calls` implements every `(num, sym)` pair listed in `L.os.serviceCalls` against `syscalls` and
`oracle`. Vacuously true on Linux, where `L.os.serviceCalls = none`. -/
@[expose]
public def ImplementsServices (L : LinkTarget) (syscalls : SyscallSpec) (oracle : Oracle)
    (calls : CallEnv L.wordBits) : Prop :=
  ∀ num sym,
    (num, sym) ∈ L.os.serviceCalls.getD [] →
      ∀ world args mem out,
        (∃ arity, linuxSyscallArity num = some arity ∧ args.length = arity) →
          syscalls.perform oracle world mem (BitVec.ofNat L.wordBits num :: args) = some out →
          calls sym world args mem = some out

/-- Lin execution setting for running a service-lowered function on `target`. This is a mix of
data and proof-only evidence. -/
public structure ServiceRunSetting where
  /-- target whose OS service calls are being lowered -/
  target : LinkTarget
  /-- Lin execution setting -/
  setting : Lin.Setting Nat target.wordBits
  /-- calls do not clobber virtual locations -/
  noClobber : ∀ loc, setting.clobbered loc = false
  /-- `setting.calls` implements every entry of `target.os.serviceCalls` -/
  impl : ImplementsServices target setting.syscalls setting.oracle setting.calls

/-- `serviceLowerFn` preserves `Lin.Fn.Runs` whenever `rs` satisfies `ServiceRunSetting`. -/
public theorem serviceLowerFn_runs (rs : ServiceRunSetting) {fn fn' : Lin.Fn Nat}
    (ok : serviceLowerFn rs.target.os fn = .ok fn') {call : Lin.CallInputs rs.target.wordBits}
    {out : Lin.Returned rs.target.wordBits}
    (runs : fn.Runs rs.setting call.args call.mem call.world out) :
    fn'.Runs rs.setting call.args call.mem call.world out := by
  unfold serviceLowerFn at ok
  cases hSvc : rs.target.os.serviceCalls with
  | none =>
    rw [hSvc] at ok
    cases ok
    exact runs
  | some table =>
    rw [hSvc] at ok
    exact
      callServiceFn_sameSetting_runs
        ⟨rs.target.wordBits, table, rs.setting, rs.noClobber,
          fun {num sym} hmem {world args mem out} har hperf =>
          rs.impl num sym (by simpa [hSvc] using hmem) world args mem out har hperf⟩
        ok runs

/-- Proof-only evidence that a target's `L.serviceCalls` overlay delegates on non-service symbols,
appends events and preserves memory regions on service symbols, and implements `L.os.serviceCalls`
against `SyscallSpec.linux`. -/
public structure ServiceCallsSpec (L : LinkTarget) : Prop where
  /-- on non-service symbols, `L.serviceCalls` delegates to the underlying call environment -/
  nonService :
    ∀ oracle calls sym,
      sym ∉ serviceSymbols L.toolchain → L.serviceCalls oracle calls sym = calls sym
  /-- a service call on a service symbol appends to `world` and preserves memory regions -/
  appends_regions :
    ∀ oracle calls sym world args mem out,
      sym ∈ serviceSymbols L.toolchain →
        L.serviceCalls oracle calls sym world args mem = some out →
        world <+: out.world ∧ out.mem.regions = mem.regions
  /-- `L.serviceCalls` implements every entry of `L.os.serviceCalls` against `SyscallSpec.linux` -/
  implements :
    ∀ oracle calls, ImplementsServices L SyscallSpec.linux oracle (L.serviceCalls oracle calls)

/-- Every Linux ELF target with direct system calls satisfies `ServiceCallsSpec`. -/
public theorem ServiceCallsSpec.linux {L : LinkTarget}
    (elf : IsElfLinux L := by exact ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩) :
    ServiceCallsSpec L
    where
  nonService oracle calls sym _ := congrFun (elf.serviceCalls_eq oracle calls) sym
  appends_regions oracle calls sym world args mem out hmem := by
    simp [serviceSymbols, elf.os_eq, Os.linux] at hmem
  implements oracle calls num sym hmem := by simp [elf.os_eq, Os.linux] at hmem

end Millipede.Link
