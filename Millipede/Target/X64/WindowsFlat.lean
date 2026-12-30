module

public import Millipede.Target.X64.WindowsPeLink
import Millipede.Link.Service

/-!
# Windows IO assumptions and guarded service-call specification

Defines `WindowsIO` and `IoArgsOk`, and proves `windowsServiceSpec : Link.ServiceCallsSpec
windowsLink IoArgsOk`, showing that `windowsServiceCalls` delegates on non-service symbols,
appends events and preserves memory regions on service symbols, and implements
`Os.windows.serviceCalls` against `SyscallSpec.linux` whenever `read`/`write` arguments obey
`fd < 3` and `len < 2 ^ 32`.
-/

namespace Millipede.X64

open Millipede.Backend
open Millipede.Core

/-! ## Windows IO assumptions and guarded service-call specification -/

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
public abbrev IoArgsOk (w rWorld : World) : Prop :=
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

/-- Guarded service-call specification for `windowsLink` under `IoArgsOk`. -/
public theorem windowsServiceSpec : Link.ServiceCallsSpec windowsLink IoArgsOk where
  nonService oracle calls sym hNot :=
    windowsServiceCalls_eq_self (windowsService_none_of_not_mem hNot)
  appends_regions oracle calls sym world args mem out hSvc hCall := by
    obtain ⟨num, hNum⟩ := windowsService_mem_iff.mp hSvc
    simp only [windowsLink, windowsServiceCalls, hNum] at hCall
    split at hCall
    · split at hCall
      · exact Link.perform_appends_regions (c := ⟨oracle, world, mem, _, out⟩) hCall
      · cases hCall
    · cases hCall
  guardSub := ioArgsOk_sub
  implements oracle calls num sym hMem world args mem out har hPerf hIo :=
    windowsServiceCalls_implements hMem har hPerf hIo

end Millipede.X64
