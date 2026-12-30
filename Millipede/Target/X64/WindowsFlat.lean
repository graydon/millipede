module

public import Millipede.Target.X64.WindowsPeLink
import Millipede.Link.CoreChain
import Millipede.Link.Realise
import Millipede.Link.Service
import Millipede.Compile.InlineCall
import Millipede.Compile.TypeSoundRefFree
import Millipede.Core.SemProofs

/-!
# Windows IO assumptions and flat/core realisation

Defines `WindowsIO`, connects `windowsServiceCalls` to `Link.callServiceFn_runs_guarded` under
`IoArgsOk`, and proves `windows_core_realises` and `windows_core_realises_within` on top of
`Link.FlatCompiled`, `Link.CoreCompiled`, `Link.emittedCode_of`, and `Link.steps_le_machineBound`.
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

/-! ## Windows IO assumptions and guarded service-call lowering -/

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

/-- Every `read` or `write` event appended after `w` has `fd < 3` and `len < 2 ^ 32`. -/
private abbrev IoArgsOk (w rWorld : World) : Prop :=
  ∀ ev ∈ rWorld.drop w.length,
    ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
      ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32

/-- `IoArgsOk` is inherited by any sub-interval `[b, c]` inside `[a, d]`. -/
private theorem ioArgsOk_sub {a b c d : World} (hab : a <+: b) (hcd : c <+: d)
    (hio : IoArgsOk a d) : IoArgsOk b c := by
  intro ev hev hname
  obtain ⟨_, rfl⟩ := hcd
  have hle := List.IsPrefix.length_le hab
  obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.mp hev
  refine hio _ (List.mem_drop_iff_getElem.mpr ⟨b.length + k - a.length, ?_, ?_⟩) hname
  · simp only [List.length_append]
    omega
  · rw [List.getElem_append_left (by omega)]
    congr 1
    omega

/-- `windowsServiceCalls` appends to `world` whenever the underlying `calls` environment does. -/
private theorem windowsServiceCalls_appends {oracle : Oracle} {calls : CallEnv 64}
    (hCalls : ∀ sym w args mem out, calls sym w args mem = some out → w <+: out.world) :
    ∀ sym w args mem out,
      windowsServiceCalls oracle calls sym w args mem = some out → w <+: out.world := by
  intro sym w args mem out h
  unfold windowsServiceCalls at h
  cases hs : windowsService sym with
  | none =>
    rw [hs] at h
    exact hCalls sym w args mem out h
  | some num =>
    rw [hs] at h
    dsimp only at h
    split at h
    · split at h
      · exact (Link.perform_appends_regions (c := ⟨oracle, w, mem, _, out⟩) h).1
      · cases h
    · cases h

/-- Parameters of a `read`/`write` syscall invocation checked for Windows argument bounds. This is
data. -/
private structure TransferCall where
  /-- oracle supplying external results -/
  oracle : Oracle
  /-- Linux syscall number (`0` or `1`) -/
  num : Nat
  /-- world before the syscall -/
  world : World
  /-- machine arguments passed to the syscall -/
  args : List (BitVec 64)
  /-- memory before the syscall -/
  mem : Memory
  /-- outcome produced by `SyscallSpec.linux.perform` -/
  out : CallOutcome 64

/-- Bounds required by Windows `kernel32` for `read`/`write` descriptor and length arguments. This
is proof-only evidence. -/
private structure TransferOk (fd len : BitVec 64) : Prop where
  /-- descriptor is `stdin`, `stdout`, or `stderr` -/
  fdLt : fd.toNat < 3
  /-- transfer length fits in a 32-bit Windows `DWORD` -/
  lenLt : len.toNat < 2 ^ 32

/-- For `read` (`0`) and `write` (`1`), `SyscallSpec.linux.perform` under `IoArgsOk` implies the
three arguments satisfy `TransferOk`. -/
private theorem transfer_bounds_of_ioArgs (c : TransferCall) (hnum : c.num = 0 ∨ c.num = 1)
    (ready :
      (∃ arity, linuxSyscallArity c.num = some arity ∧ c.args.length = arity) ∧
        SyscallSpec.linux.perform c.oracle c.world c.mem (BitVec.ofNat 64 c.num :: c.args) =
          some c.out ∧
        IoArgsOk c.world c.out.world) :
    ∃ fd buf len, c.args = [fd, buf, len] ∧ TransferOk fd len := by
  cases c with
  | mk oracle num world args mem out =>
    dsimp only at hnum ready ⊢
    obtain ⟨hAr, hperf, hio⟩ := ready
    obtain ⟨arity, har, hlen⟩ := hAr
    have hlen3 : args.length = 3 := by
      rcases hnum with rfl | rfl <;>
        simp only [linuxSyscallArity, linuxBufferSlots, Option.map_some,
          Option.some.injEq] at har <;>
        omega
    rcases hargs : args with _ | ⟨fd, _ | ⟨buf, _ | ⟨len, _ | _⟩⟩⟩
    · simp [hargs] at hlen3
    · simp [hargs] at hlen3
    · simp [hargs] at hlen3
    · rw [hargs] at hperf
      obtain ⟨d, hu⟩ :=
        SelTarget.perform_unpacked (c := ⟨SyscallSpec.linux, oracle, world, mem, _⟩) hperf
      have hcons := List.cons.inj hu.callShape.argsEq
      have hworld := hu.callShape.worldEq
      have hname := hu.callShape.nameEq
      rw [← hcons.1] at hname
      obtain ⟨fd', len', hEv⟩ :=
        hio d.call
          (by
            rw [hworld]
            simp)
          (by rcases hnum with rfl | rfl <;> simp [hname])
      obtain ⟨hargs', hfdLt, hlenLt⟩ := hEv
      have hperf' := hperf
      simp only [SyscallSpec.perform, List.map_cons, List.map_nil] at hperf'
      split at hperf'
      · have hEq := Option.some.inj hperf'
        rw [← hEq] at hworld
        simp only [World.callExtern, List.append_cancel_left_eq, List.cons.injEq,
          and_true] at hworld
        rw [← hworld] at hargs'
        rcases hnum with rfl | rfl <;>
          simp [SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.addrArgs, SyscallBuffers.writes,
            keepWords, Buffer.ofSlot] at hargs' <;>
          exact
            ⟨fd, buf, len, rfl,
              ⟨by
                rw [hargs'.1]
                exact hfdLt, by
                rw [hargs'.2]
                exact hlenLt⟩⟩
      · cases hperf'
    · simp [hargs] at hlen3

/-- `windowsServiceCalls` implements every entry of `Os.windows.serviceCalls` when `IoArgsOk`
holds on the step's world interval. -/
private theorem windowsServiceCalls_implements {oracle : Oracle} {calls : CallEnv 64} {num : Nat}
    {sym : String} (hmem : (num, sym) ∈ Os.windows.serviceCalls.getD []) :
    ∀ {world args mem out},
      (∃ arity, linuxSyscallArity num = some arity ∧ args.length = arity) →
        SyscallSpec.linux.perform oracle world mem (BitVec.ofNat 64 num :: args) = some out →
        IoArgsOk world out.world →
        windowsServiceCalls oracle calls sym world args mem = some out := by
  intro world args mem out har hperf hio
  simp only [Os.windows, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at hmem
  have hsvc : windowsService sym = some num := by
    rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> rfl
  have hguard :
    num = 60 ∨ ∃ fd buf len, args = [fd, buf, len] ∧ fd.toNat < 3 ∧ len.toNat < 2 ^ 32 := by
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
    · obtain ⟨fd, buf, hRest⟩ :=
        transfer_bounds_of_ioArgs ⟨oracle, 0, world, args, mem, out⟩ (.inl rfl) ⟨har, hperf, hio⟩
      obtain ⟨len, hEq, hOk⟩ := hRest
      exact .inr ⟨fd, buf, len, hEq, hOk.fdLt, hOk.lenLt⟩
    · obtain ⟨fd, buf, hRest⟩ :=
        transfer_bounds_of_ioArgs ⟨oracle, 1, world, args, mem, out⟩ (.inr rfl) ⟨har, hperf, hio⟩
      obtain ⟨len, hEq, hOk⟩ := hRest
      exact .inr ⟨fd, buf, len, hEq, hOk.fdLt, hOk.lenLt⟩
    · exact .inl rfl
  simp only [windowsServiceCalls, hsvc, ite_eq_left har, ite_eq_left hguard]
  exact hperf

/-! ## Lifting Flat runs to machine runs on Windows -/

/-- Every returning `Flat.Fn.run` under `windowsServiceCalls` lifts to `allocated.Runs` via
`Link.callServiceFn_runs_guarded` and `Backend.runFn_sound`. -/
private theorem windows_allocated_runs {flatFn : Flat.Fn} {allocated : Lin.Fn (Lin.Loc Reg)}
    {env : windowsLink.Env} {placement : Placement}
    (comp : Link.FlatCompiled flatFn allocated env placement)
    (hSys : windowsLink.syscalls env = SyscallSpec.linux) :
    ∀ {calls : CallEnv 64} {sp : BitVec 64} {machMem linMem : Memory} {world : World}
      {args : List (BitVec 64)} {fuel : Nat} {out : Flat.Returned 64},
      (∀ sym w a m o, calls sym w a m = some o → w <+: o.world) →
        IoArgsOk world out.outcome.world →
        flatFn.run
            (Flat.Ctx.mk (windowsServiceCalls (windowsLink.oracle env) calls)
              (windowsLink.oracle env) (windowsLink.syscalls env))
            fuel (windowsLink.dataAddrAt (windowsLink.frameOf allocated) sp) world args
            (withMachineBlock linMem machMem
              (windowsLink.dataAddrAt (windowsLink.frameOf allocated) sp)
              (windowsLink.frameOf allocated).dataBytes) =
          .returned out →
        allocated.Runs
          { oracle := windowsLink.oracle env
            syscalls := windowsLink.syscalls env
            calls := windowsServiceCalls (windowsLink.oracle env) calls
            dataAddr := windowsLink.dataAddrAt (windowsLink.frameOf allocated) sp
            clobbered := windowsLink.kit.conv.callClobbers
            junk := fun _ _ => 0 } args
          (withMachineBlock linMem machMem
            (windowsLink.dataAddrAt (windowsLink.frameOf allocated) sp)
            (windowsLink.frameOf allocated).dataBytes)
          world out := by
  intro calls sp machMem linMem world args fuel out hCalls hio hflat
  obtain ⟨servicedFn, hServ, hRun⟩ := comp.backend_split
  have hServ' :
    Backend.callServiceFn (Os.windows.serviceCalls.getD []) (Linearize.fn flatFn) =
      .ok servicedFn :=
    hServ
  refine
    Backend.runFn_sound (R := Reg) (width := 64) (by decide) ⟨servicedFn, allocated, hRun⟩
      ⟨Linearize.setting
          (Flat.Ctx.mk (windowsServiceCalls (windowsLink.oracle env) calls) (windowsLink.oracle env)
            (windowsLink.syscalls env))
          _,
        _, ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => h⟩⟩
      ⟨args, _, world⟩ out
      (Link.callServiceFn_runs_guarded
        { wordBits := 64
          table := Os.windows.serviceCalls.getD []
          setting :=
            Linearize.setting
              (Flat.Ctx.mk (windowsServiceCalls (windowsLink.oracle env) calls)
                (windowsLink.oracle env) (windowsLink.syscalls env))
              (windowsLink.dataAddrAt (windowsLink.frameOf allocated) sp)
          guard := IoArgsOk
          noClobber := fun _ => rfl
          callsAppend := windowsServiceCalls_appends hCalls
          syscalls := hSys
          guardSub := ioArgsOk_sub
          implements := fun {num sym w a m o} hmem har hperf hio' =>
            windowsServiceCalls_implements hmem har
              (by
                dsimp only [Linearize.setting] at hperf
                rwa [hSys] at hperf)
              hio' }
        hServ' ⟨hio, Linearize.correct 64 ⟨_, _, ⟨args, _, world⟩⟩ flatFn fuel out hflat⟩)

/-- Compilation context identifying a Core function compiled to a placed Windows binary. This is
data. -/
public structure WindowsCoreSite where
  /-- Core context used for lowering -/
  core : Core.Ctx
  /-- source Core function -/
  fn : Core.Fn
  /-- lowered Flat function -/
  flatFn : Flat.Fn
  /-- register-allocated Lin function -/
  allocated : Lin.Fn (Lin.Loc Reg)
  /-- Windows selection environment -/
  env : windowsLink.Env
  /-- placement of the compiled function -/
  placement : Placement
  /-- underlying call environment for non-service symbols -/
  calls : CallEnv 64

/-- Common environment and meaning preconditions for proving `Link.RealisesCoreAt` on Windows. This
is proof-only evidence. -/
public structure WindowsRealiseEnv (c : WindowsCoreSite) (smaller : Core.FnMeaning) : Prop where
  /-- the environment runs `SyscallSpec.linux` -/
  syscalls : windowsLink.syscalls c.env = SyscallSpec.linux
  /-- every call in `c.calls` appends to `world` -/
  callsAppend : ∀ sym w args mem out, c.calls sym w args mem = some out → w <+: out.world
  /-- `c` compiles with valid lowering premises -/
  compiled :
    Link.CoreCompiled (L := windowsLink) rfl c.core c.fn c.flatFn c.allocated c.env c.placement
      (windowsServiceCalls (windowsLink.oracle c.env) c.calls)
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

/-- `withMachineBlock` preserves `linMem` outside the call stack and carries no region inside it. -/
private theorem flatMem_agree {allocated : Lin.Fn (Lin.Loc Reg)} {placement : Placement}
    {sp : BitVec 64} {linMem machMem : Memory} {hidden : Nat → Bool}
    (ready :
      windowsLink.stackNeed placement allocated ≤ sp.toNat ∧
        MemView linMem machMem
          (fun a =>
            hidden a ||
              inRange (sp.toNat + windowsLink.retBytes - windowsLink.stackNeed placement allocated)
                (windowsLink.stackNeed placement allocated) a)) :
    let need := windowsLink.stackNeed placement allocated
    let frame := windowsLink.frameOf allocated
    let flatMem := withMachineBlock linMem machMem (windowsLink.dataAddrAt frame sp) frame.dataBytes
    (∀ addr,
        Link.callStack windowsLink sp need addr = false → flatMem.bytes addr = linMem.bytes addr) ∧
      Link.AgreeAccessible linMem flatMem ∧
      ∀ addr,
        Link.callStack windowsLink sp need addr = true →
          flatMem.regions.any (·.contains addr) = false := by
  obtain ⟨hroom, hview⟩ := ready
  let need := windowsLink.stackNeed placement allocated
  let frame := windowsLink.frameOf allocated
  let flatMem := withMachineBlock linMem machMem (windowsLink.dataAddrAt frame sp) frame.dataBytes
  have notStack :
    ∀ addr, linMem.readable addr 1 = true → Link.callStack windowsLink sp need addr = false :=
    fun addr r => (Bool.or_eq_false_iff.mp (hview.readable addr r).2).2
  have outside :
    ∀ addr,
      Link.callStack windowsLink sp need addr = false → flatMem.bytes addr = linMem.bytes addr :=
    fun addr notFree => by
    have notBlock :
      ¬(windowsLink.dataAddrAt frame sp ≤ addr ∧
          addr < windowsLink.dataAddrAt frame sp + frame.dataBytes) :=
      fun ⟨a, b⟩ => by
      have hT :=
        Link.dataBlock_in_callStack
          ⟨frame, sp, need, Link.stackBytes_le_stackNeed windowsLink _ allocated, hroom⟩ a b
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
                (windowsServiceCalls (windowsLink.oracle c.env) c.calls))
              fuel (windowsLink.dataAddrAt (windowsLink.frameOf c.allocated) sp)
              (windowsLink.world entry) args
              (withMachineBlock linMem (windowsLink.mem entry)
                (windowsLink.dataAddrAt (windowsLink.frameOf c.allocated) sp)
                (windowsLink.frameOf c.allocated).dataBytes) =
            .returned { outcome := out, cost := flatCost } →
          flatCost ≤ Lower.tickBoundAt .w64 c.fn c.flatFn vals →
          ∃ steps final,
            Link.FlatMachineRun windowsLink c.env entry sp retAddr
              (windowsLink.stackNeed c.placement c.allocated) hidden out (cost vals) steps final) :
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
  obtain ⟨hOut, hAgree, hNoReg⟩ := flatMem_agree ⟨entryOk.stackRoom.1, view⟩
  have sameView := hAgree.callView ⟨windowsLink.width, c.fn.sig, conv, vals, args.map BitVec.toNat⟩
  dsimp only at sameView
  obtain ⟨out, hflatOut, outRepresents⟩ :=
    Lower.statement windowsLink.width c.core
      (Link.flatCtx windowsLink c.env (windowsServiceCalls (windowsLink.oracle c.env) c.calls)) c.fn
      c.flatFn (windowsLink.dataAddrAt frame sp)
      (Link.callStack windowsLink sp (windowsLink.stackNeed c.placement c.allocated))
      envOk.compiled.lowered
      (envOk.compiled.premises sp entryOk.aligned entryOk.stackRoom.1 entryOk.noWrap) conv convOk
      vals (windowsLink.world entry) result (args.map BitVec.toNat) flatMem (Link.map_toNat_lt args)
      (by
        rw [congrArg (·.represents) sameView]
        exact represents)
      hNoReg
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
  have hHidEq : c.allocated.hiddenResult = Lower.Convention.hiddenOf .w64 c.fn.sig := by
    obtain ⟨servicedFn, hServ, hRun⟩ := envOk.compiled.compiled.backend_split
    rw [(Link.runFn_hidden (R := Reg) ⟨windowsLink.kit.conv, servicedFn, c.allocated, 64⟩ hRun).1,
      Link.serviceLowerFn_hiddenResult hServ]
    exact (Link.lowerFn_hidden envOk.compiled.lowered).1
  have entryOk' :
    windowsLink.EntryOk c.placement.codeBase c.allocated.hiddenResult args retAddr
      (windowsLink.stackNeed c.placement c.allocated) entry sp := by
    rw [hHidEq]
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
      Link.Represents.of_agree (mem := linMem) (mem' := flatMem) ⟨rfl, hOut⟩ repCall
        (by
          dsimp only [repCall]
          rw [← congrArg (·.spans) sameView]
          exact outRepresents),
      hmach.stepped, hmach.exit, hmach.within, hmach.stepsLe⟩

/-- `Link.RealisesCore` for a compiled Core function on `windowsLink` without a step bound. -/
public theorem windows_core_realises {c : WindowsCoreSite} {smaller : Core.FnMeaning}
    (envOk : WindowsRealiseEnv c smaller)
    (callees :
      windowsLink.CalleesRealise c.env c.placement
        (windowsServiceCalls (windowsLink.oracle c.env) c.calls) (Backend.callSyms c.allocated.code)
        c.allocated.hiddenCalls) :
    Link.RealisesCore (L := windowsLink)
      { env := c.env, code := c.placement.code, addr := c.placement.codeBase,
        need := windowsLink.stackNeed c.placement c.allocated, sig := c.fn.sig, hbits := rfl }
      none smaller :=
  windows_core_realises_of_flat envOk
    fun _ entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined hioOut
      ran _ =>
    by
    obtain ⟨em⟩ := Link.emittedCode_of envOk.compiled.compiled
    have hruns :=
      windows_allocated_runs envOk.compiled.compiled envOk.syscalls envOk.callsAppend hioOut ran
    obtain ⟨steps, final, hsel⟩ :=
      windowsLink_facts.select c.allocated em.instrs em.asm c.env c.placement em.bytes
        (windowsServiceCalls (windowsLink.oracle c.env) c.calls) em.selected em.assembled em.aligned
        em.patched em.placed callees entry sp retAddr args linMem hidden out codeIn entryOk view
        defined ⟨fun _ _ => 0, ⟨out, flatCost⟩, hruns, rfl⟩
    exact ⟨steps, final, ⟨hsel.1, hsel.2.1, hsel.2.2, fun _ h => by cases h⟩⟩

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
    windowsLink.CalleesWithin c.env c.placement
      (windowsServiceCalls (windowsLink.oracle c.env) c.calls) b.cost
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
      windowsLink.kit.select c.allocated = .ok instrs →
        Link.machineBound (Lower.tickBoundAt .w64 c.fn c.flatFn vals) b.span instrs.length
            (windowsLink.kit.maxInstrLen c.allocated) b.callBound ≤
          b.bound vals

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
    by
    obtain ⟨em⟩ := Link.emittedCode_of envOk.compiled.compiled
    obtain ⟨potential, hCallsBounded, hPot0⟩ := Lin.callBound_bounded withinOk.callsChecked
    have hruns :=
      windows_allocated_runs envOk.compiled.compiled envOk.syscalls envOk.callsAppend hioOut ran
    obtain ⟨linSteps, hLinStepsLe, hrun⟩ :=
      Link.tickBounded_of_span withinOk.checked _ args _ entry.world ⟨out, flatCost⟩ hruns
    obtain ⟨steps, final, hsel⟩ :=
      windows_select_within c.allocated em.instrs em.asm c.env c.placement em.bytes
        (windowsServiceCalls (windowsLink.oracle c.env) c.calls) b.cost linSteps
        (Lower.tickBoundAt .w64 c.fn c.flatFn vals) em.selected em.assembled em.aligned em.patched
        em.placed withinOk.callees entry sp retAddr args linMem hidden out codeIn entryOk view
        defined ⟨fun _ _ => 0, ⟨out, flatCost⟩, hrun, hruns.2, rfl, flatCostLe⟩
    refine ⟨steps, final, ⟨hsel.1, hsel.2.1, hsel.2.2.1, fun bound hb => ?_⟩⟩
    cases hb
    have hSel :=
      hsel.2.2.2 b.callCost potential b.callBound.perTick 0 withinOk.costsLe hCallsBounded
    rw [hPot0] at hSel
    exact
      Nat.le_trans
        (Link.steps_le_machineBound
          ⟨steps, linSteps, Lower.tickBoundAt .w64 c.fn c.flatFn vals,
            Lower.tickBoundAt .w64 c.fn c.flatFn vals, b.span, em.instrs.length,
            windowsLink.kit.maxInstrLen c.allocated, b.callBound, hSel,
            Nat.le_trans hLinStepsLe (Nat.mul_le_mul_right _ (Nat.add_le_add_right flatCostLe 1)),
            Nat.le_refl _⟩)
        (withinOk.boundHolds vals em.instrs em.selected)

end Millipede.X64
