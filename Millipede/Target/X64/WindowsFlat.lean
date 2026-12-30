module

public import Millipede.Target.X64.WindowsPeLink
import Millipede.Link.CoreChain
import Millipede.Link.Realise
import Millipede.Compile.InlineCall
import Millipede.Compile.TypeSoundRefFree
import Millipede.Core.SemProofs

/-!
# Windows IO assumptions and flat/core realisation
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

/-! ## Windows IO assumptions, flat/core realisation, and `ReactorCode` -/

/-- Platform assumptions for `x86_64-windows`. This is proof-only evidence. -/
public structure WindowsIO (env : Core.Env) (oracle : Oracle) (units : List CompiledUnit)
    (built : Link.Build) (config : Loader.LoadConfig) : Prop where
  /-- Windows `ReadFile` and `WriteFile` return a 32-bit byte count (`DWORD`) -/
  oracleResult : ∀ w c, (c.name = .syscall 0 ∨ c.name = .syscall 1) → (oracle w c).result < 2 ^ 32
  /-- unbounded programs have 120 bytes of stack headroom for the Windows runtime stubs -/
  stackHeadroom : built.stackBound = none → built.codeStack + 120 ≤ config.stackSize
  /-- every `read` or `write` event emitted by `env` uses `fd < 3` and `len < 2 ^ 32` -/
  ioArgs :
    ∀ sym vals w r,
      env sym vals w = some r →
        ∀ ev ∈ r.world.drop w.length,
          ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
            ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32
  /-- user declarations do not shadow Windows runtime service stub names -/
  noServiceDecls :
    ∀ d ∈ CompiledUnit.exports units, d.name ∉ (Os.windows.serviceCalls.getD []).map Prod.snd
  /-- stack-bounded Windows programs do not call Windows runtime service stubs -/
  noBoundedService :
    built.stackBound.isSome →
      ∀ u ∈ units,
        ∀ r ∈ u.object.relocs,
          u.object.symbols[r.symbol]?.map (·.name) ∉
            ((Os.windows.serviceCalls.getD []).map Prod.snd).map some
  /-- the three standard Win32 handles fit in 64 bits -/
  handles64 : ∀ h ∈ config.stdHandles, h < 2 ^ 64

/-- `SyscallSpec.linux.perform` appends to `world` and preserves memory regions. -/
public theorem perform_appends_regions {oracle : Oracle} {world : World} {mem : Memory}
    {args : List (BitVec 64)} {out : CallOutcome 64}
    (h : SyscallSpec.linux.perform oracle world mem args = some out) :
    world <+: out.world ∧ out.mem.regions = mem.regions := by
  cases args with
  | nil => simp [SyscallSpec.perform] at h
  | cons _ _ =>
    simp only [SyscallSpec.perform] at h
    split at h <;> cases h
    exact ⟨⟨[_], rfl⟩, by cases (SyscallSpec.linux.buffers _ _).output <;> rfl⟩

/-- Arguments and outcome of a single 64-bit call through `windowsServiceCalls`. This is data. -/
private structure ServiceCallStep where
  /-- called symbol name -/
  sym : String
  /-- event log before the call -/
  world : World
  /-- argument words passed to the call -/
  args : List (BitVec 64)
  /-- memory before the call -/
  mem : Memory
  /-- call outcome -/
  out : CallOutcome 64

/-- `windowsServiceCalls` appends to `world` whenever the underlying `calls` environment does. -/
private theorem windowsServiceCalls_appends {oracle : Oracle} {calls : CallEnv 64}
    (hCalls : ∀ sym w args mem out, calls sym w args mem = some out → w <+: out.world)
    {c : ServiceCallStep}
    (h : windowsServiceCalls oracle calls c.sym c.world c.args c.mem = some c.out) :
    c.world <+: c.out.world := by
  unfold windowsServiceCalls at h
  cases hs : windowsService c.sym with
  | none =>
    rw [hs] at h
    exact hCalls c.sym c.world c.args c.mem c.out h
  | some num =>
    rw [hs] at h
    dsimp only at h
    split at h
    · split at h
      · exact (perform_appends_regions h).1
      · cases h
    · cases h

/-- Every `read` or `write` event appended after `w` has `fd < 3` and `len < 2 ^ 32`. -/
private abbrev IoArgsOk (w rWorld : World) : Prop :=
  ∀ ev ∈ rWorld.drop w.length,
    ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
      ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32

/-- Elements in `c.drop b.length` belong to `d.drop a.length` when `a <+: b` and `c <+: d`. -/
private theorem mem_drop_sub {α : Type} {a b c d : List α} {x : α} (hab : a <+: b) (hcd : c <+: d)
    (hx : x ∈ c.drop b.length) : x ∈ d.drop a.length := by
  obtain ⟨_, rfl⟩ := hcd
  have hle := List.IsPrefix.length_le hab
  obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.mp hx
  rw [List.mem_drop_iff_getElem]
  exact
    ⟨b.length + k - a.length, by
      simp only [List.length_append]
      omega, by
      rw [List.getElem_append_left (by omega)]
      congr 1
      omega⟩

/-- Preconditions ensuring `windowsServiceCalls` agrees with `SyscallSpec.linux.perform` on a
service symbol. This is proof-only evidence. -/
private structure ServiceImplReady (oracle : Oracle) (num : Nat) (c : ServiceCallStep) : Prop where
  /-- `(num, c.sym)` is listed in `Os.windows.serviceCalls` -/
  inTable : (num, c.sym) ∈ Os.windows.serviceCalls.getD []
  /-- `c.args` matches the Linux syscall arity of `num` -/
  arityOk : ∃ arity, linuxSyscallArity num = some arity ∧ c.args.length = arity
  /-- `SyscallSpec.linux.perform` succeeds with `c.out` -/
  performOk :
    SyscallSpec.linux.perform oracle c.world c.mem (BitVec.ofNat 64 num :: c.args) = some c.out
  /-- any appended `read`/`write` event obeys `IoArgsOk` -/
  ioOk : IoArgsOk c.world c.out.world

/-- Three-word argument tuple for a Windows `read` or `write` service call. This is data. -/
private structure TransferArgsData where
  /-- stream descriptor word -/
  fd : BitVec 64
  /-- buffer address word -/
  buf : BitVec 64
  /-- transfer length word -/
  len : BitVec 64

/-- Valid three-argument shape for a Windows `read` or `write` service call. This is proof-only
evidence. -/
private structure TransferArgsValid (args : List (BitVec 64)) (d : TransferArgsData) : Prop where
  /-- argument list is `[d.fd, d.buf, d.len]` -/
  argsEq : args = [d.fd, d.buf, d.len]
  /-- stream descriptor fits in `[0, 3)` -/
  fdLt : d.fd.toNat < 3
  /-- transfer length fits in 32 bits -/
  lenLt : d.len.toNat < 2 ^ 32

/-- For `read` (`num = 0`) and `write` (`num = 1`), `ServiceImplReady` implies the three arguments
obey `fd < 3` and `len < 2 ^ 32`. -/
private theorem serviceImpl_transfer_bounds {oracle : Oracle} {num : Nat} {c : ServiceCallStep}
    (ready : ServiceImplReady oracle num c) (hnum : num = 0 ∨ num = 1) :
    ∃ d, TransferArgsValid c.args d := by
  have hlen : c.args.length = 3 := by
    obtain ⟨arity, har, hl⟩ := ready.arityOk
    rcases hnum with rfl | rfl <;>
      simp only [linuxSyscallArity, linuxBufferSlots, Option.map_some, Option.some.injEq] at har <;>
      omega
  have hperf := ready.performOk
  rcases hargs : c.args with _ | ⟨fd, _ | ⟨buf, _ | ⟨len, _ | _⟩⟩⟩
  · simp [hargs] at hlen
  · simp [hargs] at hlen
  · simp [hargs] at hlen
  · rw [hargs] at hperf
    obtain ⟨d, hu⟩ :=
      SelTarget.perform_unpacked (c := ⟨SyscallSpec.linux, oracle, c.world, c.mem, _⟩) hperf
    have hcons := List.cons.inj hu.callShape.argsEq
    have hworld := hu.callShape.worldEq
    have hname := hu.callShape.nameEq
    rw [← hcons.1] at hname
    have hioEv :=
      ready.ioOk d.call
        (by
          rw [hworld]
          simp)
        (by rcases hnum with rfl | rfl <;> simp [hname])
    obtain ⟨fd', len', harg⟩ := hioEv
    have ⟨hargs', hfdLt, hlenLt⟩ := harg
    have hperf' := hperf
    simp only [SyscallSpec.perform, List.map_cons, List.map_nil] at hperf'
    split at hperf'
    · have hEq := Option.some.inj hperf'
      rw [← hEq] at hworld
      simp only [World.callExtern, List.append_cancel_left_eq, List.cons.injEq, and_true] at hworld
      rw [← hworld] at hargs'
      rcases hnum with rfl | rfl <;>
        simp [SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.addrArgs, SyscallBuffers.writes,
          keepWords, Buffer.ofSlot] at hargs' <;>
        exact
          ⟨⟨fd, buf, len⟩, rfl, by
            dsimp only
            rw [hargs'.1]
            exact hfdLt, by
            dsimp only
            rw [hargs'.2]
            exact hlenLt⟩
    · cases hperf'
  · simp [hargs] at hlen

/-- `windowsServiceCalls` implements every entry of `Os.windows.serviceCalls` when `IoArgsOk`
holds. -/
private theorem windowsServiceCalls_implements {oracle : Oracle} {calls : CallEnv 64} {num : Nat}
    {c : ServiceCallStep} (ready : ServiceImplReady oracle num c) :
    windowsServiceCalls oracle calls c.sym c.world c.args c.mem = some c.out := by
  have hmem := ready.inTable
  simp only [Os.windows, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hmem
  have hsvc : windowsService c.sym = some num := by
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> rfl
  have hguard :
    num = 60 ∨ ∃ fd buf len, c.args = [fd, buf, len] ∧ fd.toNat < 3 ∧ len.toNat < 2 ^ 32 := by
    rcases hmem with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h60, _⟩
    · obtain ⟨d, hv⟩ := serviceImpl_transfer_bounds ready (.inl h0)
      exact .inr ⟨d.fd, d.buf, d.len, hv.argsEq, hv.fdLt, hv.lenLt⟩
    · obtain ⟨d, hv⟩ := serviceImpl_transfer_bounds ready (.inr h1)
      exact .inr ⟨d.fd, d.buf, d.len, hv.argsEq, hv.fdLt, hv.lenLt⟩
    · exact .inl h60
  simp only [windowsServiceCalls, hsvc, ite_eq_left ready.arityOk, ite_eq_left hguard]
  exact ready.performOk

/-- `linConfigWorld` projects the event log from a `Lin.Config`. -/
private def cfgWorld : Lin.Config Nat 64 → World
  | .running s => s.world
  | .returned r => r.outcome.world

/-- World-monotonicity assumptions on a `Lin.Setting`. This is proof-only evidence. -/
private structure LinSettingAppends (setting : Lin.Setting Nat 64) : Prop where
  /-- every call in `setting.calls` appends to `world` -/
  callsAppend : ∀ sym w args mem out, setting.calls sym w args mem = some out → w <+: out.world
  /-- `setting.syscalls` is `SyscallSpec.linux` -/
  syscalls : setting.syscalls = SyscallSpec.linux

/-- Each `Lin.step` under `LinSettingAppends` appends to `world`. -/
private theorem lin_step_appends {setting : Lin.Setting Nat 64} (hSet : LinSettingAppends setting)
    {code : List (Lin.Instr Nat)} {s : Lin.State Nat 64} {cfg : Lin.Config Nat 64}
    (h : Lin.step setting code s = some cfg) : s.world <+: cfgWorld cfg := by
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
      rw [hSet.syscalls] at hp
      exact (perform_appends_regions hp).1
    | call sym args _ _ =>
      rw [Backend.step_call setting hf] at h
      obtain ⟨out, hc, hr⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hr
      exact hSet.callsAppend sym s.world (Lin.Operand.evalList s.vals args) s.mem out hc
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

/-- Multi-step `Lin.runSteps` under `LinSettingAppends` appends to `world`. -/
private theorem lin_runSteps_appends {setting : Lin.Setting Nat 64}
    (hSet : LinSettingAppends setting) {code : List (Lin.Instr Nat)} :
    ∀ steps s cfg,
      Lin.runSteps setting code steps (.running s) = some cfg → s.world <+: cfgWorld cfg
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
      have hp := lin_step_appends hSet hs
      cases nxt with
      | returned r =>
        cases n <;> simp only [Lin.runSteps, Option.some.injEq] at h <;> cases h <;> exact hp
      | running s' => exact List.IsPrefix.trans hp (lin_runSteps_appends hSet n s' cfg h)

/-- Context for simulating `Backend.callServiceFn` in the same `Lin.Setting`. This is data. -/
private structure CallServiceSimCtx where
  /-- service call lowering table -/
  table : List (Nat × String)
  /-- original Lin function before service lowering -/
  fn : Lin.Fn Nat
  /-- service-lowered Lin function -/
  fn' : Lin.Fn Nat
  /-- Lin execution setting -/
  setting : Lin.Setting Nat 64

/-- Preconditions for simulating `Backend.callServiceFn` in the same `Lin.Setting`. This is
proof-only evidence. -/
private structure CallServiceSimReady (ctx : CallServiceSimCtx) : Prop where
  /-- `ctx.fn'` is the result of lowering `ctx.fn` through `ctx.table` -/
  serviced : Backend.callServiceFn ctx.table ctx.fn = .ok ctx.fn'
  /-- `ctx.setting.clobbered` is everywhere false -/
  noClobber : ∀ loc, ctx.setting.clobbered loc = false
  /-- `ctx.setting` appends to `world` and runs `SyscallSpec.linux` -/
  appends : LinSettingAppends ctx.setting
  /-- `ctx.setting.calls` implements every `(num, sym)` in `ctx.table` under `IoArgsOk` -/
  implements :
    ∀ {num sym world args mem out},
      (num, sym) ∈ ctx.table →
        (∃ arity, linuxSyscallArity num = some arity ∧ args.length = arity) →
        ctx.setting.syscalls.perform ctx.setting.oracle world mem (BitVec.ofNat 64 num :: args) =
          some out →
        IoArgsOk world out.world → ctx.setting.calls sym world args mem = some out

/-- A single `Lin.step` of `ctx.fn` matches `ctx.fn'` under `CallServiceSimReady` when `ctx.fn`'s
remaining execution obeys `IoArgsOk`. -/
private theorem callServiceFn_step_eq {ctx : CallServiceSimCtx} (ready : CallServiceSimReady ctx)
    {s : Lin.State Nat 64} {nxt : Lin.Config Nat 64}
    (hs : Lin.step ctx.setting ctx.fn.code s = some nxt)
    (htailIo :
      ∀ {outcome : CallOutcome 64} {num sym args},
        outcome.world <+: cfgWorld nxt →
          (num, sym) ∈ ctx.table →
          (∃ arity, linuxSyscallArity num = some arity ∧ args.length = arity) →
          ctx.setting.syscalls.perform ctx.setting.oracle s.world s.mem
              (BitVec.ofNat 64 num :: args) =
            some outcome →
          ctx.setting.calls sym s.world args s.mem = some outcome) :
    Lin.step ctx.setting ctx.fn'.code s = some nxt := by
  cases hfound : ctx.fn.code[s.pc]? with
  | none =>
    rw [Backend.step_none ctx.setting hfound] at hs
    cases hs
  | some
    instr =>
    obtain ⟨instr', hfound', stepOk⟩ := Backend.callServiceFn_code_getElem? ready.serviced hfound
    rcases Backend.callService_ok stepOk with
      ⟨number, symbol, args, dstLoc, rfl, hlook, harity, rfl⟩ | ⟨notSys, rfl⟩
    · rw [Backend.step_syscall ctx.setting hfound] at hs
      obtain ⟨outcome, hperf, hrest⟩ := Option.bind_eq_some_iff.mp hs
      obtain ⟨_, _, htab⟩ := List.lookup_eq_some_iff.mp hlook
      cases hsv : Lin.setVals s.vals [dstLoc] outcome.results <;> simp [hsv] at hrest
      have htabMem : (number, symbol) ∈ ctx.table := by
        rw [htab.1]
        exact List.mem_append_right _ List.mem_cons_self
      have hnxtW : outcome.world <+: cfgWorld nxt := by
        rw [← hrest]
        exact List.prefix_refl _
      rw [Backend.step_call ctx.setting hfound',
        htailIo hnxtW htabMem ⟨args.length, harity, by simp [Lin.Operand.evalList]⟩
          (by simpa [Lin.Operand.evalList, Lin.Operand.eval] using hperf)]
      simpa [show
            (fun l =>
                if ctx.setting.clobbered l = true then ctx.setting.junk (s.calls + 1) l
                else s.vals l) =
              s.vals
            from funext fun l => by simp [ready.noClobber l],
        hsv] using hrest
    · cases instr' with
      | syscall _ _ => exact absurd rfl (notSys _ _)
      | call sym _ _ _ =>
        rw [Backend.step_call ctx.setting hfound] at hs
        rw [Backend.step_call ctx.setting hfound']
        exact hs
      | frameAddr _ _ =>
        rw [Backend.step_frameAddr ctx.setting hfound] at hs
        rw [Backend.step_frameAddr ctx.setting hfound']
        exact hs
      | _ =>
        simpa [Lin.step, hfound, hfound', Lin.State.jump,
          Backend.callServiceFn_findLabel ready.serviced] using hs

/-- Multi-step simulation of `ctx.fn` by `ctx.fn'` under `CallServiceSimReady`. -/
private theorem callServiceFn_runSteps_eq {ctx : CallServiceSimCtx}
    (ready : CallServiceSimReady ctx) {startWorld finalWorld : World}
    (hio : IoArgsOk startWorld finalWorld) :
    ∀ steps s inner,
      startWorld <+: s.world →
        Lin.runSteps ctx.setting ctx.fn.code steps (.running s) = some inner →
        cfgWorld inner = finalWorld →
        Lin.runSteps ctx.setting ctx.fn'.code steps (.running s) = some inner
  | 0, _, _, _, h, _ => by simpa [Lin.runSteps] using h
  | n + 1, s, inner, hpref, h, hretW => by
    simp only [Lin.runSteps] at h ⊢
    cases hs : Lin.step ctx.setting ctx.fn.code s with
    | none =>
      rw [hs] at h
      cases h
    | some nxt =>
      rw [hs] at h
      have hstep' : Lin.step ctx.setting ctx.fn'.code s = some nxt := by
        cases hfound : ctx.fn.code[s.pc]? with
        | none =>
          rw [Backend.step_none ctx.setting hfound] at hs
          cases hs
        | some
          instr =>
          refine
            callServiceFn_step_eq ready hs fun {outcome num sym args} hnxtPref htabMem har hperf =>
              ?_
          have htail : outcome.world <+: finalWorld := by
            cases nxt with
            | returned
              r =>
              have hEq : Lin.Config.returned r = inner := by
                cases n <;> simp only [Lin.runSteps, Option.some.injEq] at h <;> exact h
              rw [← hretW, ← hEq]
              exact hnxtPref
            | running ns =>
              have hr := lin_runSteps_appends ready.appends n ns inner h
              rw [hretW] at hr
              exact List.IsPrefix.trans hnxtPref hr
          exact
            ready.implements htabMem har hperf fun ev hev => hio ev (mem_drop_sub hpref htail hev)
      rw [hstep']
      have hp := lin_step_appends ready.appends hs
      cases nxt with
      | returned r => simpa using h
      | running ns =>
        exact callServiceFn_runSteps_eq ready hio n ns inner (List.IsPrefix.trans hpref hp) h hretW

/-- `Backend.callServiceFn` preserves `Lin.Fn.Runs` in the same setting when `IoArgsOk` holds. -/
private theorem callServiceFn_sameSetting_runs {ctx : CallServiceSimCtx}
    (ready : CallServiceSimReady ctx) {call : Lin.CallInputs 64} {out : Lin.Returned 64}
    (hio : IoArgsOk call.world out.outcome.world)
    (runs : ctx.fn.Runs ctx.setting call.args call.mem call.world out) :
    ctx.fn'.Runs ctx.setting call.args call.mem call.world out := by
  obtain ⟨⟨steps, hran⟩, hres⟩ := runs
  simp only [Lin.Fn.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hran
  obtain ⟨es, he, hinner⟩ := hran
  obtain ⟨inner, hs, hl⟩ := hinner
  have heW : es.world = call.world := by
    simp only [Lin.Fn.entry, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨_, _, h2⟩ := he
    obtain ⟨_, _, rfl⟩ := h2
    rfl
  have hlW : cfgWorld inner = out.outcome.world := by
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
            simpa [Lin.Fn.entry, Backend.callServiceFn_dataBytes ready.serviced,
              Backend.callServiceFn_params ready.serviced] using he,
            inner,
            callServiceFn_runSteps_eq ready hio steps es inner
              (by
                rw [heW]
                exact List.prefix_refl _)
              hs hlW,
            by simpa [Backend.callServiceFn_dataBytes ready.serviced] using hl⟩⟩,
      ?_⟩
  rw [Backend.callServiceFn_results ready.serviced]
  exact hres

/-- Emitted code artifacts for a Flat function compiled for `x86_64-windows`. This is data. -/
public structure WindowsFlatEmittedData where
  /-- selected x86-64 instructions -/
  instrs : List Instr
  /-- assembled output of `instrs` -/
  asm : AsmOut
  /-- patched machine bytes for the placement -/
  bytes : List UInt8

/-- Evidence that `d` is the selected, assembled, and patched emission of `allocated` at
`placement`. This is proof-only evidence. -/
public structure WindowsFlatEmitted (allocated : Lin.Fn (Lin.Loc Reg)) (placement : Placement)
    (d : WindowsFlatEmittedData) : Prop where
  /-- instruction selection produces `d.instrs` -/
  selected : windowsTarget.kit.select allocated = .ok d.instrs
  /-- assembling `d.instrs` produces `d.asm` -/
  assembled : windowsTarget.assemble d.instrs = .ok d.asm
  /-- `placement.codeBase` meets `windowsTarget.codeAlign` -/
  aligned : placement.codeBase % windowsTarget.codeAlign = 0
  /-- patching `d.asm` for `placement` produces `d.bytes` -/
  patched : windowsTarget.patch placement d.asm = some d.bytes
  /-- the patched code slice belongs to `placement.code` -/
  piece : ⟨placement.codeBase, d.bytes⟩ ∈ placement.code

/-- Evidence that a Flat function was compiled through `Os.windows` service lowering, `X64.regConv`
register allocation, and `X64.assemble`/`patchedBytes`. This is proof-only evidence. -/
public structure WindowsFlatCompiled (flatFn : Flat.Fn) (servicedFn : Lin.Fn Nat)
    (allocated : Lin.Fn (Lin.Loc Reg)) (placement : Placement) : Prop where
  /-- service lowering maps `Linearize.fn flatFn` to `servicedFn` -/
  serviced :
    Backend.callServiceFn (Os.windows.serviceCalls.getD []) (Linearize.fn flatFn) = .ok servicedFn
  /-- register allocation maps `servicedFn` to `allocated` -/
  backend : Backend.runFn X64.regConv 64 servicedFn = .ok allocated
  /-- instruction selection, assembly, and patching place `allocated` at `placement` -/
  emitted : ∃ d, WindowsFlatEmitted allocated placement d

/-- Per-call runtime inputs for lifting a `Flat.Fn.run` execution to `allocated.Runs`. This is
data. -/
private structure AllocRunSite where
  /-- external oracle -/
  oracle : Oracle
  /-- underlying call environment for non-service symbols -/
  calls : CallEnv 64
  /-- stack pointer at entry -/
  sp : BitVec 64
  /-- machine memory before the call -/
  machMem : Memory
  /-- Lin memory view before the call -/
  linMem : Memory
  /-- event log before the call -/
  world : World
  /-- argument words passed to the function -/
  args : List (BitVec 64)
  /-- Flat interpreter fuel -/
  fuel : Nat
  /-- Flat return outcome and tick count -/
  out : Flat.Returned 64

/-- Compilation artifacts for a Flat function compiled for `x86_64-windows`. This is data. -/
private structure AllocFnSite where
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- service-lowered Lin function -/
  servicedFn : Lin.Fn Nat
  /-- register-allocated Lin function -/
  allocated : Lin.Fn (Lin.Loc Reg)
  /-- placement of the compiled function -/
  placement : Placement

/-- Every `Flat.Fn.run` execution under `windowsServiceCalls` lifts to `a.allocated.Runs`. -/
private theorem windows_allocated_runs {a : AllocFnSite}
    (comp : WindowsFlatCompiled a.flatFn a.servicedFn a.allocated a.placement) {r : AllocRunSite}
    (hCalls : ∀ sym w args mem out, r.calls sym w args mem = some out → w <+: out.world)
    (hio : IoArgsOk r.world r.out.outcome.world)
    (hflat :
      a.flatFn.run (Flat.Ctx.mk (windowsServiceCalls r.oracle r.calls) r.oracle SyscallSpec.linux)
          r.fuel (windowsTarget.dataAddrAt (windowsTarget.frameOf a.allocated) r.sp) r.world r.args
          (withMachineBlock r.linMem r.machMem
            (windowsTarget.dataAddrAt (windowsTarget.frameOf a.allocated) r.sp)
            (windowsTarget.frameOf a.allocated).dataBytes) =
        .returned r.out) :
    a.allocated.Runs
      { oracle := r.oracle
        syscalls := SyscallSpec.linux
        calls := windowsServiceCalls r.oracle r.calls
        dataAddr := windowsTarget.dataAddrAt (windowsTarget.frameOf a.allocated) r.sp
        clobbered := windowsTarget.kit.conv.callClobbers
        junk := fun _ _ => 0 } r.args
      (withMachineBlock r.linMem r.machMem
        (windowsTarget.dataAddrAt (windowsTarget.frameOf a.allocated) r.sp)
        (windowsTarget.frameOf a.allocated).dataBytes)
      r.world r.out :=
  Backend.runFn_sound (R := Reg) (width := 64) (by decide) ⟨a.servicedFn, a.allocated, comp.backend⟩
    ⟨Linearize.setting
        (Flat.Ctx.mk (windowsServiceCalls r.oracle r.calls) r.oracle SyscallSpec.linux) _,
      _, ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => h⟩⟩
    ⟨r.args, _, r.world⟩ r.out
    (callServiceFn_sameSetting_runs (ctx :=
      ⟨Os.windows.serviceCalls.getD [], Linearize.fn a.flatFn, a.servicedFn,
        Linearize.setting
          (Flat.Ctx.mk (windowsServiceCalls r.oracle r.calls) r.oracle SyscallSpec.linux)
          (windowsTarget.dataAddrAt (windowsTarget.frameOf a.allocated) r.sp)⟩)
      ⟨comp.serviced, fun _ => rfl,
        ⟨fun sym w args mem out h =>
          windowsServiceCalls_appends (c := ⟨sym, w, args, mem, out⟩) hCalls h, rfl⟩,
        fun {num sym world args mem out} hmem har hperf hio' =>
        windowsServiceCalls_implements (c := ⟨sym, world, args, mem, out⟩)
          ⟨hmem, har, by simpa [Linearize.setting] using hperf, hio'⟩⟩
      hio (Linearize.correct 64 ⟨_, _, ⟨r.args, _, r.world⟩⟩ a.flatFn r.fuel r.out hflat))

/-- Compilation context identifying a Core function compiled to a placed Windows binary. This is
data. -/
public structure WindowsCoreSite where
  /-- Core context used for lowering -/
  core : Core.Ctx
  /-- source Core function -/
  fn : Core.Fn
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- service-lowered Lin function -/
  servicedFn : Lin.Fn Nat
  /-- register-allocated Lin function -/
  allocated : Lin.Fn (Lin.Loc Reg)
  /-- Windows selection environment -/
  env : windowsTarget.Env
  /-- placement of the compiled function -/
  placement : Placement
  /-- underlying call environment for non-service symbols -/
  calls : CallEnv 64

/-- Evidence that a Core function was compiled to a placed x86-64 Windows binary with valid
lowering premises. This is proof-only evidence. -/
public structure WindowsCoreCompiled (c : WindowsCoreSite) : Prop where
  /-- `Lower.lowerFn` lowers `c.fn` to `c.flatFn` -/
  lowered : Lower.lowerFn .w64 c.fn = .ok c.flatFn
  /-- `c.flatFn` compiles through service lowering, allocation, and emission -/
  compiled : WindowsFlatCompiled c.flatFn c.servicedFn c.allocated c.placement
  /-- lowering premises hold for every aligned stack pointer with enough room -/
  premises :
    ∀ sp : BitVec 64,
      (sp.toNat + windowsLink.retBytes) % 16 = 0 →
        windowsLink.stackNeed c.placement c.allocated ≤ sp.toNat →
        sp.toNat + windowsLink.retBytes < 2 ^ 64 →
        Lower.Premises .w64 c.core
          (Link.flatCtx windowsLink c.env
            (windowsServiceCalls (windowsTarget.oracle c.env) c.calls))
          c.fn c.flatFn (windowsLink.dataAddrAt (windowsLink.frameOf c.allocated) sp)
          (Link.callStack windowsLink sp (windowsLink.stackNeed c.placement c.allocated))

/-- The hidden-result flag of `c.allocated` agrees with `Lower.Convention.hiddenOf .w64 c.fn.sig`. -/
private theorem windows_hiddenResult_eq {c : WindowsCoreSite} (comp : WindowsCoreCompiled c) :
    c.allocated.hiddenResult = Lower.Convention.hiddenOf .w64 c.fn.sig := by
  let runInput : Link.RunFnInput Reg := ⟨windowsTarget.kit.conv, c.servicedFn, c.allocated, 64⟩
  rw [(Link.runFn_hidden runInput comp.compiled.backend).1,
    Backend.callServiceFn_hiddenResult comp.compiled.serviced]
  exact (Link.lowerFn_hidden comp.lowered).1

/-- Memory and stack-frame parameters for `flatMem_agree`. This is data. -/
private structure FlatMemSite where
  /-- register-allocated Lin function -/
  allocated : Lin.Fn (Lin.Loc Reg)
  /-- placement of the function -/
  placement : Placement
  /-- stack pointer at entry -/
  sp : BitVec 64
  /-- Lin memory view -/
  linMem : Memory
  /-- machine memory -/
  machMem : Memory
  /-- hidden memory mask -/
  hidden : Nat → Bool

/-- Agreement properties between `m.linMem` and the Flat machine-block memory `flatMem`. This is
proof-only evidence. -/
private structure FlatMemAgree (m : FlatMemSite) : Prop where
  /-- bytes outside `callStack` match `m.linMem` -/
  outside :
    ∀ addr,
      Link.callStack windowsLink m.sp (windowsLink.stackNeed m.placement m.allocated) addr = false →
        (withMachineBlock m.linMem m.machMem
                (windowsLink.dataAddrAt (windowsLink.frameOf m.allocated) m.sp)
                (windowsLink.frameOf m.allocated).dataBytes).bytes
            addr =
          m.linMem.bytes addr
  /-- accessible memory agrees between `m.linMem` and `flatMem` -/
  agree :
    Link.AgreeAccessible m.linMem
      (withMachineBlock m.linMem m.machMem
        (windowsLink.dataAddrAt (windowsLink.frameOf m.allocated) m.sp)
        (windowsLink.frameOf m.allocated).dataBytes)
  /-- no region of `flatMem` overlaps `callStack` -/
  noRegion :
    ∀ addr,
      Link.callStack windowsLink m.sp (windowsLink.stackNeed m.placement m.allocated) addr = true →
        ((withMachineBlock m.linMem m.machMem
                (windowsLink.dataAddrAt (windowsLink.frameOf m.allocated) m.sp)
                (windowsLink.frameOf m.allocated).dataBytes).regions.any
            (·.contains addr)) =
          false

/-- `withMachineBlock` preserves `m.linMem` outside the call stack and carries no region inside
the call stack. -/
private theorem flatMem_agree {m : FlatMemSite}
    (hroom : windowsLink.stackNeed m.placement m.allocated ≤ m.sp.toNat)
    (hview :
      MemView m.linMem m.machMem
        (fun a =>
          m.hidden a ||
            inRange
              (m.sp.toNat + windowsLink.retBytes - windowsLink.stackNeed m.placement m.allocated)
              (windowsLink.stackNeed m.placement m.allocated) a)) :
    FlatMemAgree m := by
  let need := windowsLink.stackNeed m.placement m.allocated
  let frame := windowsLink.frameOf m.allocated
  let flatMem :=
    withMachineBlock m.linMem m.machMem (windowsLink.dataAddrAt frame m.sp) frame.dataBytes
  have notStack :
    ∀ addr, m.linMem.readable addr 1 = true → Link.callStack windowsLink m.sp need addr = false :=
    fun addr r => (Bool.or_eq_false_iff.mp (hview.readable addr r).2).2
  have outside :
    ∀ addr,
      Link.callStack windowsLink m.sp need addr = false →
        flatMem.bytes addr = m.linMem.bytes addr :=
    fun addr notFree => by
    have notBlock :
      ¬(windowsLink.dataAddrAt frame m.sp ≤ addr ∧
          addr < windowsLink.dataAddrAt frame m.sp + frame.dataBytes) :=
      fun ⟨a, b⟩ => by
      have hT :=
        Link.dataBlock_in_callStack
          ⟨frame, m.sp, need, Link.stackBytes_le_stackNeed windowsLink _ m.allocated, hroom⟩ a b
      rw [hT] at notFree
      cases notFree
    simp [flatMem, withMachineBlock, notBlock]
  refine
    ⟨outside, { regions := rfl, bytes := fun a r => outside a (notStack a r) }, fun addr free => ?_⟩
  cases hcov : flatMem.regions.any (·.contains addr) with
  | false => rfl
  | true =>
    have hF :=
      notStack addr
        (by
          rw [Link.Memory.readable_one]
          exact hcov)
    rw [free] at hF
    cases hF

/-- Common environment and meaning preconditions for proving `Link.RealisesCoreAt` on Windows. This
is proof-only evidence. -/
public structure WindowsRealiseEnv (c : WindowsCoreSite) (smaller : Core.FnMeaning) : Prop where
  /-- the environment runs `SyscallSpec.linux` -/
  syscalls : windowsTarget.syscalls c.env = SyscallSpec.linux
  /-- every call in `c.calls` appends to `world` -/
  callsAppend : ∀ sym w args mem out, c.calls sym w args mem = some out → w <+: out.world
  /-- `c` is compiled with valid lowering premises -/
  compiled : WindowsCoreCompiled c
  /-- `smaller` is contained in `Core.Fn.meaning c.core c.fn` on reference-free inputs -/
  sub :
    ∀ vals w r,
      (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
        smaller vals w = some r → Core.Fn.meaning c.core c.fn vals w = some r
  /-- every `read`/`write` event emitted by `smaller` obeys `fd < 3` and `len < 2 ^ 32` -/
  io :
    ∀ vals w r,
      smaller vals w = some r →
        ∀ ev ∈ r.world.drop w.length,
          ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
            ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32

/-- Machine execution outcome lifting a Flat run into `Link.RealisesCoreAt` on `windowsLink`. This
is proof-only evidence. -/
private structure FlatMachineOut (c : WindowsCoreSite) (cost : List Core.Val → Option Nat)
    (vals : List Core.Val) (entry : MachState) (sp retAddr : BitVec 64) (hidden : Nat → Bool)
    (out : CallOutcome 64) (steps : Nat) (final : MachState) : Prop where
  /-- `windowsLink.stepN` reaches `final` in `steps` steps -/
  stepN : windowsLink.stepN c.env steps entry = some final
  /-- execution returns cleanly or exits early -/
  exitOrEarly :
    windowsLink.ExitOk entry sp retAddr (windowsLink.stackNeed c.placement c.allocated) hidden out
        final ∨
      windowsLink.ExitedEarly out final
  /-- the stack pointer stays within the call frame throughout -/
  spWithin :
    windowsLink.SpWithin c.env entry steps
      (sp.toNat + windowsLink.retBytes - windowsLink.stackNeed c.placement c.allocated)
      (sp.toNat + windowsLink.retBytes)
  /-- `steps` obeys `cost vals` when a bound is present -/
  costBound : ∀ bound, cost vals = some bound → steps ≤ bound

/-- Combining `Lower.statement` with a Flat-to-machine realisation step establishes
`Link.RealisesCoreAt` on `windowsLink`. -/
private theorem windows_core_realises_of_flat {c : WindowsCoreSite}
    {cost : List Core.Val → Option Nat} {smaller : Core.FnMeaning}
    (envOk : WindowsRealiseEnv c smaller)
    (machine :
      ∀ (vals : List Core.Val) (entry : MachState) (sp retAddr : BitVec 64)
        (args : List (BitVec 64)) (linMem : Memory) (hidden : Nat → Bool) (out : CallOutcome 64)
        (fuel flatCost : Nat),
        windowsLink.CodeIn c.env (windowsLink.mem entry) c.placement.code →
          windowsLink.EntryOk c.placement.codeBase c.allocated.hiddenResult args retAddr
            (windowsLink.stackNeed c.placement c.allocated) entry sp →
          MemView linMem (windowsLink.mem entry)
            (fun a =>
              hidden a ||
                inRange
                  (sp.toNat + windowsLink.retBytes - windowsLink.stackNeed c.placement c.allocated)
                  (windowsLink.stackNeed c.placement c.allocated) a) →
          (∀ addr, windowsLink.undef entry addr = false) →
          IoArgsOk (windowsLink.world entry) out.world →
          c.flatFn.run
              (Link.flatCtx windowsLink c.env
                (windowsServiceCalls (windowsTarget.oracle c.env) c.calls))
              fuel (windowsLink.dataAddrAt (windowsLink.frameOf c.allocated) sp)
              (windowsLink.world entry) args
              (withMachineBlock linMem (windowsLink.mem entry)
                (windowsLink.dataAddrAt (windowsLink.frameOf c.allocated) sp)
                (windowsLink.frameOf c.allocated).dataBytes) =
            .returned { outcome := out, cost := flatCost } →
          flatCost ≤ Lower.tickBoundAt .w64 c.fn c.flatFn vals →
          ∃ steps final, FlatMachineOut c cost vals entry sp retAddr hidden out steps final) :
    Link.RealisesCoreAt (L := windowsLink)
      { env := c.env, code := c.placement.code, addr := c.placement.codeBase,
        need := windowsLink.stackNeed c.placement c.allocated, sig := c.fn.sig, hbits := rfl }
      cost smaller := by
  intro entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents coreReturns
  let frame := windowsLink.frameOf c.allocated
  let flatMem :=
    withMachineBlock linMem (windowsLink.mem entry) (windowsLink.dataAddrAt frame sp)
      frame.dataBytes
  have ag :=
    flatMem_agree (m := ⟨c.allocated, c.placement, sp, linMem, windowsLink.mem entry, hidden⟩)
      entryOk.stackRoom.1 view
  have sameView :=
    ag.agree.callView ⟨windowsLink.width, c.fn.sig, conv, vals, args.map BitVec.toNat⟩
  dsimp only at sameView
  obtain ⟨out, hflatOut, outRepresents⟩ :=
    Lower.statement windowsLink.width c.core
      (Link.flatCtx windowsLink c.env (windowsServiceCalls (windowsTarget.oracle c.env) c.calls))
      c.fn c.flatFn (windowsLink.dataAddrAt frame sp)
      (Link.callStack windowsLink sp (windowsLink.stackNeed c.placement c.allocated))
      envOk.compiled.lowered
      (envOk.compiled.premises sp entryOk.aligned entryOk.stackRoom.1 entryOk.noWrap) conv convOk
      vals (windowsLink.world entry) result (args.map BitVec.toNat) flatMem (Link.map_toNat_lt args)
      (by
        rw [congrArg (·.represents) sameView]
        exact represents)
      ag.noRegion
      (envOk.sub vals (windowsLink.world entry) result
        (Lower.callView_refFree
          ⟨windowsLink.width, c.fn.sig, conv, vals, args.map BitVec.toNat, linMem⟩ represents)
        coreReturns)
  obtain ⟨fuel, flatCost, hflatRun⟩ := hflatOut
  have ran := hflatRun.1
  erw [Link.map_ofNat_toNat args] at ran
  have hioOut : IoArgsOk (windowsLink.world entry) out.world := by
    rw [outRepresents.world]
    exact envOk.io vals (windowsLink.world entry) result coreReturns
  have entryOk' :
    windowsLink.EntryOk c.placement.codeBase c.allocated.hiddenResult args retAddr
      (windowsLink.stackNeed c.placement c.allocated) entry sp := by
    rw [windows_hiddenResult_eq envOk.compiled]
    exact entryOk
  obtain ⟨steps, final, hmach⟩ :=
    machine vals entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk' view defined
      hioOut ran hflatRun.2
  let repCall : Link.RepresentsCall :=
    ⟨windowsLink.width, c.fn.sig, conv, args.map BitVec.toNat,
      (Lower.callView windowsLink.width c.fn.sig conv vals (args.map BitVec.toNat) linMem).spans,
      result, out⟩
  exact
    ⟨out, steps, final,
      Link.Represents.of_agree (mem := linMem) (mem' := flatMem) ⟨rfl, ag.outside⟩ repCall
        (by
          dsimp only [repCall]
          rw [← congrArg (·.spans) sameView]
          exact outRepresents),
      hmach.stepN, hmach.exitOrEarly, hmach.spWithin, hmach.costBound⟩

/-- `Link.RealisesCore` for a compiled Core function on `windowsLink` without a step bound. -/
public theorem windows_core_realises {c : WindowsCoreSite} {smaller : Core.FnMeaning}
    (envOk : WindowsRealiseEnv c smaller)
    (callees :
      windowsTarget.CalleesRealise c.env c.placement
        (windowsServiceCalls (windowsTarget.oracle c.env) c.calls)
        (Backend.callSyms c.allocated.code) c.allocated.hiddenCalls) :
    Link.RealisesCore (L := windowsLink)
      { env := c.env, code := c.placement.code, addr := c.placement.codeBase,
        need := windowsLink.stackNeed c.placement c.allocated, sig := c.fn.sig, hbits := rfl }
      none smaller :=
  windows_core_realises_of_flat envOk
    fun _ entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined hioOut
      ran _ =>
    by
    obtain ⟨em, hem⟩ := envOk.compiled.compiled.emitted
    have hruns :
      c.allocated.Runs
        { oracle := windowsTarget.oracle c.env
          syscalls := windowsTarget.syscalls c.env
          calls := windowsServiceCalls (windowsTarget.oracle c.env) c.calls
          dataAddr := windowsTarget.dataAddrAt (windowsTarget.frameOf c.allocated) sp
          clobbered := windowsTarget.kit.conv.callClobbers
          junk := fun _ _ => 0 } args
        (withMachineBlock linMem entry.mem
          (windowsTarget.dataAddrAt (windowsTarget.frameOf c.allocated) sp)
          (windowsTarget.frameOf c.allocated).dataBytes)
        entry.world ⟨out, flatCost⟩ := by
      rw [envOk.syscalls]
      exact
        windows_allocated_runs (a := ⟨c.flatFn, c.servicedFn, c.allocated, c.placement⟩)
          envOk.compiled.compiled (r :=
          ⟨windowsTarget.oracle c.env, c.calls, sp, entry.mem, linMem, entry.world, args, fuel,
            ⟨out, flatCost⟩⟩)
          envOk.callsAppend hioOut
          (by
            unfold Link.flatCtx at ran
            rw [envOk.syscalls] at ran
            exact ran)
    obtain ⟨steps, final, hsel⟩ :=
      SelTarget.SelectCorrectWithin.selectCorrect windowsTarget windows_select_within c.allocated
        em.instrs em.asm c.env c.placement em.bytes
        (windowsServiceCalls (windowsTarget.oracle c.env) c.calls) hem.selected hem.assembled
        hem.aligned hem.patched hem.piece callees entry sp retAddr args linMem hidden out codeIn
        entryOk view defined ⟨fun _ _ => 0, ⟨out, flatCost⟩, hruns, rfl⟩
    have ⟨hstep, hexit, hwithin⟩ := hsel
    exact ⟨steps, final, ⟨hstep, hexit, hwithin, fun _ h => by cases h⟩⟩

/-- Step-bound parameters for `windows_core_realises_within`. This is data. -/
public structure WindowsWithinBounds where
  /-- per-callee step bound map -/
  cost : String → Option Nat
  /-- maximum instructions per tick -/
  span : Nat
  /-- final step bound as a function of Core argument values -/
  bound : List Core.Val → Nat
  /-- upper bound on each callee's step cost -/
  callCost : String → Nat
  /-- checked call bound certificate -/
  callBound : Lin.CallBound

/-- Step-bound preconditions for `windows_core_realises_within`. This is proof-only evidence. -/
public structure WindowsWithinReady (c : WindowsCoreSite) (b : WindowsWithinBounds) : Prop where
  /-- every callee realises its semantics within `b.cost` -/
  callees :
    windowsTarget.CalleesWithin c.env c.placement
      (windowsServiceCalls (windowsTarget.oracle c.env) c.calls) b.cost
      (Backend.callSyms c.allocated.code) c.allocated.hiddenCalls
  /-- `Lin.tickSpan` succeeds with `b.span` -/
  checked : Lin.tickSpan c.allocated.code = some b.span
  /-- every callee cost in `b.cost` is bounded by `b.callCost` -/
  costsLe : ∀ sym ∈ Backend.callSyms c.allocated.code, ∃ k, b.cost sym = some k ∧ k ≤ b.callCost sym
  /-- `Lin.callBound` succeeds with `b.callBound` -/
  callsChecked : Lin.callBound c.allocated.code b.callCost = some b.callBound
  /-- `Link.machineBound` does not exceed `b.bound` -/
  boundHolds :
    ∀ vals (instrs : List Instr),
      windowsTarget.kit.select c.allocated = .ok instrs →
        Link.machineBound (Lower.tickBoundAt .w64 c.fn c.flatFn vals) b.span instrs.length
            (windowsTarget.kit.maxInstrLen c.allocated) b.callBound ≤
          b.bound vals

/-- Call-site data for translating a Flat execution into a bounded Windows machine run. This is
data. -/
private structure FlatWithinCallData where
  /-- Core argument values -/
  vals : List Core.Val
  /-- machine state at function entry -/
  entry : MachState
  /-- stack pointer at entry -/
  sp : BitVec 64
  /-- return address on the stack -/
  retAddr : BitVec 64
  /-- argument words passed at entry -/
  args : List (BitVec 64)
  /-- Lin memory view at entry -/
  linMem : Memory
  /-- hidden memory mask -/
  hidden : Nat → Bool
  /-- Flat call outcome -/
  out : CallOutcome 64
  /-- Flat interpreter fuel -/
  fuel : Nat
  /-- Flat tick cost -/
  flatCost : Nat

/-- Flat execution preconditions for `windows_flat_to_machine_within`. This is proof-only
evidence. -/
private structure FlatWithinCallReady (c : WindowsCoreSite) (d : FlatWithinCallData) : Prop where
  /-- linked code resides in `d.entry.mem` -/
  codeIn : windowsLink.CodeIn c.env (windowsLink.mem d.entry) c.placement.code
  /-- `d.entry` satisfies the entry contract -/
  entryOk :
    windowsLink.EntryOk c.placement.codeBase c.allocated.hiddenResult d.args d.retAddr
      (windowsLink.stackNeed c.placement c.allocated) d.entry d.sp
  /-- `d.linMem` views `d.entry.mem` outside the frame -/
  view :
    MemView d.linMem (windowsLink.mem d.entry)
      (fun a =>
        d.hidden a ||
          inRange
            (d.sp.toNat + windowsLink.retBytes - windowsLink.stackNeed c.placement c.allocated)
            (windowsLink.stackNeed c.placement c.allocated) a)
  /-- all bytes in `d.entry` are defined -/
  defined : ∀ a, windowsLink.undef d.entry a = false
  /-- I/O arguments satisfy `IoArgsOk` -/
  ioOut : IoArgsOk (windowsLink.world d.entry) d.out.world
  /-- Flat execution produces `(d.out, d.flatCost)` -/
  ran :
    c.flatFn.run
        (Link.flatCtx windowsLink c.env (windowsServiceCalls (windowsTarget.oracle c.env) c.calls))
        d.fuel (windowsLink.dataAddrAt (windowsLink.frameOf c.allocated) d.sp)
        (windowsLink.world d.entry) d.args
        (withMachineBlock d.linMem (windowsLink.mem d.entry)
          (windowsLink.dataAddrAt (windowsLink.frameOf c.allocated) d.sp)
          (windowsLink.frameOf c.allocated).dataBytes) =
      .returned { outcome := d.out, cost := d.flatCost }
  /-- `d.flatCost` obeys the lowered tick bound -/
  flatCostLe : d.flatCost ≤ Lower.tickBoundAt .w64 c.fn c.flatFn d.vals

/-- Unpacked result of `windows_select_within` for a single call. This is proof-only evidence. -/
private structure SelectWithinOut (stepOk exitOk spOk boundOk : Prop) : Prop where
  /-- machine execution reaches the final state -/
  stepN : stepOk
  /-- execution returns cleanly or exits early -/
  exitOrEarly : exitOk
  /-- stack pointer stays inside the call frame throughout -/
  spWithin : spOk
  /-- step count obeys every valid callee-bound certificate -/
  costBound : boundOk

/-- The four conjuncts of `windows_select_within` unpack into a `SelectWithinOut`. -/
private theorem selectWithinOut_of {stepOk exitOk spOk boundOk : Prop}
    (h : stepOk ∧ exitOk ∧ spOk ∧ boundOk) : SelectWithinOut stepOk exitOk spOk boundOk := by
  constructor <;> simp_all

/-- Combined function, bound, and call-site data for `windows_flat_to_machine_within`. This is
data. -/
private structure FlatWithinSite where
  /-- compiled Windows Core function site -/
  core : WindowsCoreSite
  /-- step-bound certificate parameters -/
  bounds : WindowsWithinBounds
  /-- per-call entry and Flat execution data -/
  call : FlatWithinCallData

/-- A bounded Flat execution lifts to a bounded Windows machine run within `s.bounds.bound
s.call.vals`. -/
private theorem windows_flat_to_machine_within {s : FlatWithinSite} {smaller : Core.FnMeaning}
    (envOk : WindowsRealiseEnv s.core smaller) (withinOk : WindowsWithinReady s.core s.bounds)
    (callOk : FlatWithinCallReady s.core s.call) :
    ∃ steps final,
      FlatMachineOut s.core (fun vals => some (s.bounds.bound vals)) s.call.vals s.call.entry
        s.call.sp s.call.retAddr s.call.hidden s.call.out steps final := by
  let c := s.core
  let b := s.bounds
  let d := s.call
  obtain ⟨em, hem⟩ := envOk.compiled.compiled.emitted
  obtain ⟨potential, hCallsBounded, hPot0⟩ := Lin.callBound_bounded withinOk.callsChecked
  have hruns :
    c.allocated.Runs
      { oracle := windowsTarget.oracle c.env
        syscalls := windowsTarget.syscalls c.env
        calls := windowsServiceCalls (windowsTarget.oracle c.env) c.calls
        dataAddr := windowsTarget.dataAddrAt (windowsTarget.frameOf c.allocated) d.sp
        clobbered := windowsTarget.kit.conv.callClobbers
        junk := fun _ _ => 0 } d.args
      (withMachineBlock d.linMem d.entry.mem
        (windowsTarget.dataAddrAt (windowsTarget.frameOf c.allocated) d.sp)
        (windowsTarget.frameOf c.allocated).dataBytes)
      d.entry.world ⟨d.out, d.flatCost⟩ := by
    rw [envOk.syscalls]
    exact
      windows_allocated_runs (a := ⟨c.flatFn, c.servicedFn, c.allocated, c.placement⟩)
        envOk.compiled.compiled (r :=
        ⟨windowsTarget.oracle c.env, c.calls, d.sp, d.entry.mem, d.linMem, d.entry.world, d.args,
          d.fuel, ⟨d.out, d.flatCost⟩⟩)
        envOk.callsAppend callOk.ioOut
        (by
          have hran := callOk.ran
          unfold Link.flatCtx at hran
          rw [envOk.syscalls] at hran
          exact hran)
  obtain ⟨linSteps, hLinStepsLe, hrun⟩ :=
    Link.tickBounded_of_span withinOk.checked _ d.args _ d.entry.world ⟨d.out, d.flatCost⟩ hruns
  obtain ⟨steps, final, hsel⟩ :=
    windows_select_within c.allocated em.instrs em.asm c.env c.placement em.bytes
      (windowsServiceCalls (windowsTarget.oracle c.env) c.calls) b.cost linSteps
      (Lower.tickBoundAt .w64 c.fn c.flatFn d.vals) hem.selected hem.assembled hem.aligned
      hem.patched hem.piece withinOk.callees d.entry d.sp d.retAddr d.args d.linMem d.hidden d.out
      callOk.codeIn callOk.entryOk callOk.view callOk.defined
      ⟨fun _ _ => 0, ⟨d.out, d.flatCost⟩, hrun, hruns.2, rfl, callOk.flatCostLe⟩
  have sw := selectWithinOut_of hsel
  refine ⟨steps, final, ⟨sw.stepN, sw.exitOrEarly, sw.spWithin, fun bound hb => ?_⟩⟩
  cases hb
  have hSel :=
    sw.costBound b.callCost potential b.callBound.perTick 0 withinOk.costsLe hCallsBounded
  rw [hPot0] at hSel
  exact
    Nat.le_trans
      (Link.steps_le_machineBound
        ⟨steps, linSteps, Lower.tickBoundAt .w64 c.fn c.flatFn d.vals,
          Lower.tickBoundAt .w64 c.fn c.flatFn d.vals, b.span, em.instrs.length,
          windowsTarget.kit.maxInstrLen c.allocated, b.callBound, hSel,
          Nat.le_trans hLinStepsLe
            (Nat.mul_le_mul_right _ (Nat.add_le_add_right callOk.flatCostLe 1)),
          Nat.le_refl _⟩)
      (withinOk.boundHolds d.vals em.instrs hem.selected)

/-- `Link.RealisesCoreAt` for a compiled Core function on `windowsLink` within `b.bound`. -/
public theorem windows_core_realises_within {c : WindowsCoreSite} {b : WindowsWithinBounds}
    {smaller : Core.FnMeaning} (envOk : WindowsRealiseEnv c smaller)
    (withinOk : WindowsWithinReady c b) :
    Link.RealisesCoreAt (L := windowsLink)
      { env := c.env, code := c.placement.code, addr := c.placement.codeBase,
        need := windowsLink.stackNeed c.placement c.allocated, sig := c.fn.sig, hbits := rfl }
      (fun vals => some (b.bound vals)) smaller :=
  windows_core_realises_of_flat envOk
    fun vals entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined
      hioOut ran flatCostLe =>
    windows_flat_to_machine_within (s :=
      ⟨c, b, ⟨vals, entry, sp, retAddr, args, linMem, hidden, out, fuel, flatCost⟩⟩) envOk withinOk
      ⟨codeIn, entryOk, view, defined, hioOut, ran, flatCostLe⟩

end Millipede.X64
