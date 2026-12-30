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

/-- Event log of a `Lin.Config`. -/
private def linCfgWorld {wordBits : Nat} : Lin.Config Nat wordBits → World
  | .running s => s.world
  | .returned r => r.outcome.world

/-- Inputs for stepping one instruction across `Backend.callServiceFn`. This is a mix of data and
proof-only evidence. -/
private structure ServiceStepCtx where
  /-- word width in bits -/
  wordBits : Nat
  /-- table mapping Linux syscall numbers to service symbol names -/
  table : List (Nat × String)
  /-- Lin execution setting -/
  setting : Lin.Setting Nat wordBits
  /-- original Lin function before service lowering -/
  fn : Lin.Fn Nat
  /-- service-lowered Lin function -/
  fn' : Lin.Fn Nat
  /-- `fn'` is the result of lowering `fn` through `table` -/
  ok : Backend.callServiceFn table fn = .ok fn'
  /-- calls do not clobber virtual locations -/
  noClobber : ∀ loc, setting.clobbered loc = false

/-- A single `Lin.step` in `ctx.fn` matches the corresponding step in `ctx.fn'` when `implAt`
implements any service syscall taken at `state`. -/
private theorem callServiceFn_step_with (ctx : ServiceStepCtx) {state : Lin.State Nat ctx.wordBits}
    {cfg : Lin.Config Nat ctx.wordBits} (hstep : Lin.step ctx.setting ctx.fn.code state = some cfg)
    (implAt :
      ∀ {num sym args out},
        (num, sym) ∈ ctx.table →
          (∃ arity, linuxSyscallArity num = some arity ∧ args.length = arity) →
          ctx.setting.syscalls.perform ctx.setting.oracle state.world state.mem
              (BitVec.ofNat ctx.wordBits num :: args) =
            some out →
          out.world = linCfgWorld cfg →
          ctx.setting.calls sym state.world args state.mem = some out) :
    Lin.step ctx.setting ctx.fn'.code state = some cfg := by
  cases hfound : ctx.fn.code[state.pc]? with
  | none =>
    rw [Backend.step_none ctx.setting hfound] at hstep
    cases hstep
  | some
    instr =>
    obtain ⟨instr', hfound', stepOk⟩ := Backend.callServiceFn_code_getElem? ctx.ok hfound
    cases instr with
    | syscall args dst =>
      cases args with
      | nil => simp [Backend.callService] at stepOk
      | cons head rest =>
        cases head with
        | loc _ => simp [Backend.callService] at stepOk
        | imm number =>
          simp only [Backend.callService] at stepOk
          cases hlook : ctx.table.lookup number with
          | none => simp [hlook] at stepOk
          | some symbol =>
            simp only [hlook] at stepOk
            split at stepOk
            · rename_i harity
              simp only [pure, Except.pure, Except.ok.injEq] at stepOk
              subst stepOk
              rw [Backend.step_syscall ctx.setting hfound] at hstep
              obtain ⟨outcome, hperf, hrest⟩ := Option.bind_eq_some_iff.mp hstep
              have hmem := mem_of_lookup_eq_some hlook
              have hworld : outcome.world = linCfgWorld cfg := by
                cases hsv : Lin.setVals state.vals [dst] outcome.results <;> simp [hsv] at hrest
                rw [← hrest]
                rfl
              rw [Backend.step_call ctx.setting hfound',
                implAt hmem ⟨rest.length, harity, by simp [Lin.Operand.evalList]⟩
                  (by simpa [Lin.Operand.evalList, Lin.Operand.eval] using hperf) hworld]
              simpa [show
                    (fun l =>
                        if ctx.setting.clobbered l = true then ctx.setting.junk (state.calls + 1) l
                        else state.vals l) =
                      state.vals
                    from funext fun l => by simp [ctx.noClobber l]] using
                hrest
            · cases stepOk
    | call sym args dsts
      cCall =>
      simp only [Backend.callService, pure, Except.pure, Except.ok.injEq] at stepOk
      subst stepOk
      rw [Backend.step_call ctx.setting hfound] at hstep
      rwa [Backend.step_call ctx.setting hfound']
    | frameAddr dst
      off =>
      simp only [Backend.callService, pure, Except.pure, Except.ok.injEq] at stepOk
      subst stepOk
      rw [Backend.step_frameAddr ctx.setting hfound] at hstep
      rwa [Backend.step_frameAddr ctx.setting hfound']
    | _ =>
      simp only [Backend.callService, pure, Except.pure, Except.ok.injEq] at stepOk
      subst stepOk
      simpa [Lin.step, hfound, hfound', Lin.State.jump,
        Backend.callServiceFn_findLabel ctx.ok] using hstep

/-- A single `Lin.step` in `fn` matches the corresponding step in `callServiceFn hs.table fn` when
`hs` satisfies `ServiceCallSetting`. -/
private theorem callServiceFn_step_same (hs : ServiceCallSetting) {fn fn' : Lin.Fn Nat}
    (ok : Backend.callServiceFn hs.table fn = .ok fn') {state : Lin.State Nat hs.wordBits}
    {cfg : Lin.Config Nat hs.wordBits} (hstep : Lin.step hs.setting fn.code state = some cfg) :
    Lin.step hs.setting fn'.code state = some cfg :=
  callServiceFn_step_with ⟨hs.wordBits, hs.table, hs.setting, fn, fn', ok, hs.noClobber⟩ hstep
    fun hmem har hperf _ => hs.implements hmem har hperf

/-- World-monotonicity assumptions on a `Lin.Setting`. This is proof-only evidence. -/
private structure LinAppends {wordBits : Nat} (setting : Lin.Setting Nat wordBits) : Prop where
  /-- every call in `setting.calls` appends to `world` -/
  callsAppend : ∀ sym w args mem out, setting.calls sym w args mem = some out → w <+: out.world
  /-- `setting.syscalls` is `SyscallSpec.linux` -/
  syscalls : setting.syscalls = SyscallSpec.linux

/-- Each `Lin.step` appends to `world` under `LinAppends`. -/
private theorem lin_step_appends {wordBits : Nat} {setting : Lin.Setting Nat wordBits}
    (hApp : LinAppends setting) {code : List (Lin.Instr Nat)} :
    ∀ {s : Lin.State Nat wordBits} {cfg : Lin.Config Nat wordBits},
      Lin.step setting code s = some cfg → s.world <+: linCfgWorld cfg := by
  intro s cfg h
  cases hf : code[s.pc]? with
  | none =>
    rw [Backend.step_none setting hf] at h
    cases h
  | some instr =>
    cases instr with
    | syscall _ _ =>
      rw [Backend.step_syscall setting hf] at h
      obtain ⟨_, hp, hr⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hr
      rw [hApp.syscalls] at hp
      exact (perform_appends_regions (c := ⟨setting.oracle, s.world, s.mem, _, _⟩) hp).1
    | call sym args _ _ =>
      rw [Backend.step_call setting hf] at h
      obtain ⟨out, hc, hr⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hr
      exact hApp.callsAppend sym s.world (Lin.Operand.evalList s.vals args) s.mem out hc
    | frameAddr _ _ =>
      rw [Backend.step_frameAddr setting hf] at h
      cases h
      exact List.prefix_refl _
    | jmp _
    | load dst _ _
    | loadIdx dst base idx _ _
    | store base _ _
    | storeIdx base idx _ _
      _ =>
      simp only [Lin.step, hf, Lin.State.jump, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h
      exact List.prefix_refl _
    | jnz _ _
    | jcmp op _ _ _ =>
      simp only [Lin.step, hf, Lin.State.jump] at h
      split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
        exact List.prefix_refl _
      · cases h
        exact List.prefix_refl _
    | ret _
    | label _
    | mov _ _
    | bin op _ _ _
    | tick _ =>
      simp only [Lin.step, hf] at h
      cases h
      exact List.prefix_refl _

/-- Multi-step `Lin.runSteps` appends to `world` under `LinAppends`. -/
private theorem lin_runSteps_appends {wordBits : Nat} {setting : Lin.Setting Nat wordBits}
    (hApp : LinAppends setting) {code : List (Lin.Instr Nat)} :
    ∀ steps s cfg,
      Lin.runSteps setting code steps (.running s) = some cfg → s.world <+: linCfgWorld cfg
  | 0, _, _, h => by
    simp only [Lin.runSteps, Option.some.injEq] at h
    subst h
    exact List.prefix_refl _
  | n + 1, s, cfg, h => by
    simp only [Lin.runSteps] at h
    cases hs : Lin.step setting code s with
    | none =>
      rw [hs] at h
      cases h
    | some nxt =>
      rw [hs] at h
      have hp := lin_step_appends hApp hs
      cases nxt with
      | returned r =>
        cases n <;> simp only [Lin.runSteps, Option.some.injEq] at h <;> cases h <;> exact hp
      | running s' => exact List.IsPrefix.trans hp (lin_runSteps_appends hApp n s' cfg h)

/-- Prefix-guarded service-call lowering setting: `setting.calls` implements every `(num, sym)` in
`table` on any syscall whose `(world, out.world)` interval satisfies `guard`. This is a mix of data
and proof-only evidence. -/
public structure GuardedServiceSetting where
  /-- word width in bits -/
  wordBits : Nat
  /-- table mapping Linux syscall numbers to service symbol names -/
  table : List (Nat × String)
  /-- Lin execution setting -/
  setting : Lin.Setting Nat wordBits
  /-- world-interval predicate satisfied by the whole function run and inherited by sub-intervals -/
  guard : World → World → Prop
  /-- calls do not clobber virtual locations -/
  noClobber : ∀ loc, setting.clobbered loc = false
  /-- every call in `setting.calls` appends to `world` -/
  callsAppend : ∀ sym w args mem out, setting.calls sym w args mem = some out → w <+: out.world
  /-- `setting.syscalls` is `SyscallSpec.linux` -/
  syscalls : setting.syscalls = SyscallSpec.linux
  /-- `guard` is inherited by sub-intervals -/
  guardSub : ∀ {a b c d}, a <+: b → c <+: d → guard a d → guard b c
  /-- every `(num, sym)` in `table` is implemented by `setting.calls sym` under `guard` -/
  implements :
    ∀ {num sym world args mem out},
      (num, sym) ∈ table →
        (∃ arity, linuxSyscallArity num = some arity ∧ args.length = arity) →
        setting.syscalls.perform setting.oracle world mem (BitVec.ofNat wordBits num :: args) =
          some out →
        guard world out.world → setting.calls sym world args mem = some out

/-- Multi-step simulation across `callServiceFn` under a prefix-guarded `GuardedServiceSetting`. -/
private theorem callServiceFn_guarded_steps (gs : GuardedServiceSetting) {fn fn' : Lin.Fn Nat}
    (ok : Backend.callServiceFn gs.table fn = .ok fn') {startWorld finalWorld : World}
    (hguard : gs.guard startWorld finalWorld) :
    ∀ steps s inner,
      startWorld <+: s.world →
        Lin.runSteps gs.setting fn.code steps (.running s) = some inner →
        linCfgWorld inner = finalWorld →
        Lin.runSteps gs.setting fn'.code steps (.running s) = some inner
  | 0, _, _, _, h, _ => by simpa [Lin.runSteps] using h
  | n + 1, s, inner, hpref, h, hretW => by
    have hApp : LinAppends gs.setting := ⟨gs.callsAppend, gs.syscalls⟩
    simp only [Lin.runSteps] at h ⊢
    cases hs : Lin.step gs.setting fn.code s with
    | none =>
      rw [hs] at h
      cases h
    | some nxt =>
      rw [hs] at h
      have hstep' : Lin.step gs.setting fn'.code s = some nxt :=
        callServiceFn_step_with ⟨gs.wordBits, gs.table, gs.setting, fn, fn', ok, gs.noClobber⟩ hs
          fun {num sym args out} hmem har hperf hworld => by
          have htail : out.world <+: finalWorld := by
            rw [hworld]
            cases nxt with
            | returned
              r =>
              have hEq : Lin.Config.returned r = inner := by
                cases n <;> simp only [Lin.runSteps, Option.some.injEq] at h <;> exact h
              rw [← hretW, ← hEq]
              exact List.prefix_refl _
            | running ns =>
              have hr := lin_runSteps_appends hApp n ns inner h
              rw [hretW] at hr
              exact hr
          exact gs.implements hmem har hperf (gs.guardSub hpref htail hguard)
      rw [hstep']
      have hp := lin_step_appends hApp hs
      cases nxt with
      | returned r => simpa using h
      | running ns =>
        exact
          callServiceFn_guarded_steps gs ok hguard n ns inner (List.IsPrefix.trans hpref hp) h hretW

/-- `callServiceFn` preserves `Lin.Fn.Runs` under a prefix-guarded `GuardedServiceSetting` when the
whole run satisfies `gs.guard`. -/
public theorem callServiceFn_runs_guarded (gs : GuardedServiceSetting) {fn fn' : Lin.Fn Nat}
    (ok : Backend.callServiceFn gs.table fn = .ok fn') {call : Lin.CallInputs gs.wordBits}
    {out : Lin.Returned gs.wordBits}
    (ready :
      gs.guard call.world out.outcome.world ∧
        fn.Runs gs.setting call.args call.mem call.world out) :
    fn'.Runs gs.setting call.args call.mem call.world out := by
  obtain ⟨hguard, hruns⟩ := ready
  obtain ⟨⟨steps, hran⟩, hres⟩ := hruns
  simp only [Lin.Fn.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hran
  obtain ⟨es, he, hinner⟩ := hran
  obtain ⟨inner, hs, hl⟩ := hinner
  have heW : es.world = call.world := by
    simp only [Lin.Fn.entry, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨_, _, h2⟩ := he
    obtain ⟨_, _, rfl⟩ := h2
    rfl
  have hlW : linCfgWorld inner = out.outcome.world := by
    cases inner with
    | running _ => simp [Lin.Config.leave] at hl
    | returned r =>
      simp only [Lin.Config.leave, Lin.Config.returned.injEq] at hl
      rw [← hl]
      rfl
  refine
    ⟨⟨steps, by
        simp only [Lin.Fn.run, Option.bind_eq_some_iff, Option.map_eq_some_iff]
        exact
          ⟨es, by
            simpa [Lin.Fn.entry, Backend.callServiceFn_dataBytes ok,
              Backend.callServiceFn_params ok] using he,
            inner,
            callServiceFn_guarded_steps gs ok hguard steps es inner
              (by
                rw [heW]
                exact List.prefix_refl _)
              hs hlW,
            by simpa [Backend.callServiceFn_dataBytes ok] using hl⟩⟩,
      ?_⟩
  rw [Backend.callServiceFn_results ok]
  exact hres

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
`oracle` whenever `guard world out.world` holds. Vacuously true on Linux, where
`L.os.serviceCalls = none`. -/
@[expose]
public def ImplementsServicesGuarded (L : LinkTarget) (guard : World → World → Prop)
    (syscalls : SyscallSpec) (oracle : Oracle) (calls : CallEnv L.wordBits) : Prop :=
  ∀ num sym,
    (num, sym) ∈ L.os.serviceCalls.getD [] →
      ∀ world args mem out,
        (∃ arity, linuxSyscallArity num = some arity ∧ args.length = arity) →
          syscalls.perform oracle world mem (BitVec.ofNat L.wordBits num :: args) = some out →
          guard world out.world → calls sym world args mem = some out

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

/-- Lin execution setting for running a service-lowered function on `target` under a world-interval
guard. This is a mix of data and proof-only evidence. -/
public structure ServiceRunGuardedSetting where
  /-- target whose OS service calls are being lowered -/
  target : LinkTarget
  /-- Lin execution setting -/
  setting : Lin.Setting Nat target.wordBits
  /-- world-interval predicate satisfied by the whole run and inherited by sub-intervals -/
  guard : World → World → Prop
  /-- calls do not clobber virtual locations -/
  noClobber : ∀ loc, setting.clobbered loc = false
  /-- every call in `setting.calls` appends to `world` -/
  callsAppend : ∀ sym w args mem out, setting.calls sym w args mem = some out → w <+: out.world
  /-- `setting.syscalls` is `SyscallSpec.linux` -/
  syscalls : setting.syscalls = SyscallSpec.linux
  /-- `guard` is inherited by sub-intervals -/
  guardSub : ∀ {a b c d}, a <+: b → c <+: d → guard a d → guard b c
  /-- `setting.calls` implements every entry of `target.os.serviceCalls` under `guard` -/
  impl : ImplementsServicesGuarded target guard setting.syscalls setting.oracle setting.calls

/-- `serviceLowerFn` preserves `Lin.Fn.Runs` whenever `rs` satisfies `ServiceRunGuardedSetting`
and the whole run satisfies `rs.guard`. -/
public theorem serviceLowerFn_runs_guarded (rs : ServiceRunGuardedSetting) {fn fn' : Lin.Fn Nat}
    (ok : serviceLowerFn rs.target.os fn = .ok fn') {call : Lin.CallInputs rs.target.wordBits}
    {out : Lin.Returned rs.target.wordBits}
    (ready :
      rs.guard call.world out.outcome.world ∧
        fn.Runs rs.setting call.args call.mem call.world out) :
    fn'.Runs rs.setting call.args call.mem call.world out := by
  unfold serviceLowerFn at ok
  cases hSvc : rs.target.os.serviceCalls with
  | none =>
    rw [hSvc] at ok
    cases ok
    exact ready.2
  | some table =>
    rw [hSvc] at ok
    exact
      callServiceFn_runs_guarded
        { wordBits := rs.target.wordBits
          table := table
          setting := rs.setting
          guard := rs.guard
          noClobber := rs.noClobber
          callsAppend := rs.callsAppend
          syscalls := rs.syscalls
          guardSub := rs.guardSub
          implements := fun {num sym world args mem out} hmem har hperf hg =>
            rs.impl num sym (by simpa [hSvc] using hmem) world args mem out har hperf hg }
        ok ready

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
against `SyscallSpec.linux` under the world-interval guard `guard`. -/
public structure ServiceCallsSpec (L : LinkTarget) (guard : World → World → Prop) : Prop where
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
  /-- `guard` is inherited by sub-intervals -/
  guardSub : ∀ {a b c d}, a <+: b → c <+: d → guard a d → guard b c
  /-- `L.serviceCalls` implements every entry of `L.os.serviceCalls` against `SyscallSpec.linux`
  under `guard` -/
  implements :
    ∀ oracle calls,
      ImplementsServicesGuarded L guard SyscallSpec.linux oracle (L.serviceCalls oracle calls)

/-- Every Linux ELF target with direct system calls satisfies `ServiceCallsSpec` under the trivial
guard `fun _ _ => True`. -/
public theorem ServiceCallsSpec.linux {L : LinkTarget} (elf : IsElfLinux L) :
    ServiceCallsSpec L (fun _ _ => True)
    where
  nonService oracle calls sym _ := congrFun (elf.serviceCalls_eq oracle calls) sym
  appends_regions oracle calls sym world args mem out hmem := by
    simp [serviceSymbols, elf.os_eq, Os.linux] at hmem
  guardSub _ _ _ := trivial
  implements oracle calls num sym hmem := by simp [elf.os_eq, Os.linux] at hmem

end Millipede.Link
