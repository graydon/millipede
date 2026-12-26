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

/-! ## Section 4: Windows IO assumptions, flat/core realisation, and `ReactorCode` -/

/-- Honest platform assumptions for `x86_64-windows` (`X64.windows`). -/
public structure WindowsIO (env : Core.Env) (oracle : Oracle) (units : List CompiledUnit)
    (built : Link.Build) (config : Loader.LoadConfig) : Prop where
  /-- Windows `ReadFile` / `WriteFile` return a 32-bit byte count (`DWORD`). -/
  oracleResult : ∀ w c, (c.name = .syscall 0 ∨ c.name = .syscall 1) → (oracle w c).result < 2 ^ 32
  /-- Unbounded programs have 120 bytes of stack headroom for the Windows runtime stubs. -/
  stackHeadroom : built.stackBound = none → built.codeStack + 120 ≤ config.stackSize
  /-- Any `read`/`write` event emitted by `env` uses `fd < 3` and `len < 2 ^ 32`. -/
  ioArgs :
    ∀ sym vals w r,
      env sym vals w = some r →
        ∀ ev ∈ r.world.drop w.length,
          ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
            ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32
  /-- User declarations do not shadow Windows runtime service stub names. -/
  noServiceDecls :
    ∀ d ∈ CompiledUnit.exports units, d.name ∉ (Os.windows.serviceCalls.getD []).map Prod.snd
  /-- Stack-bounded Windows programs do not call Windows runtime service stubs. -/
  noBoundedService :
    built.stackBound.isSome →
      ∀ u ∈ units,
        ∀ r ∈ u.object.relocs,
          u.object.symbols[r.symbol]?.map (·.name) ∉
            ((Os.windows.serviceCalls.getD []).map Prod.snd).map some
  /-- The three standard Win32 handles fit in 64 bits. -/
  handles64 : ∀ h ∈ config.stdHandles, h < 2 ^ 64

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

private theorem windowsServiceCalls_appends {oracle : Oracle} {calls : CallEnv 64}
    (hCalls : ∀ sym w args mem out, calls sym w args mem = some out → w <+: out.world)
    {sym : String} {w : World} {args : List (BitVec 64)} {mem : Memory} {out : CallOutcome 64}
    (h : windowsServiceCalls oracle calls sym w args mem = some out) : w <+: out.world := by
  unfold windowsServiceCalls at h
  cases hs : windowsService sym with
  | none =>
    rw [hs] at h; exact hCalls sym w args mem out h
  | some num =>
    rw [hs] at h
    dsimp only at h
    split at h
    · split at h
      · exact (perform_appends_regions h).1
      · cases h
    · cases h

private theorem windowsServiceCalls_implements {oracle : Oracle} {calls : CallEnv 64} {num : Nat}
    {sym : String} (hmem : (num, sym) ∈ Os.windows.serviceCalls.getD []) {world : World}
    {args : List (BitVec 64)} {mem : Memory} {out : CallOutcome 64}
    (harity : ∃ arity, linuxSyscallArity num = some arity ∧ args.length = arity)
    (hperf : SyscallSpec.linux.perform oracle world mem (BitVec.ofNat 64 num :: args) = some out)
    (hio :
      ∀ ev ∈ out.world.drop world.length,
        ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
          ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32) :
    windowsServiceCalls oracle calls sym world args mem = some out := by
  have hsvc : windowsService sym = some num := by
    simp only [Os.windows, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hnum : num = 0 ∨ num = 1 ∨ num = 60 := by
    simp only [Os.windows, Option.getD_some, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hguard :
    num = 60 ∨ ∃ fd buf len, args = [fd, buf, len] ∧ fd.toNat < 3 ∧ len.toNat < 2 ^ 32 := by
    rcases hnum with rfl | rfl | rfl
    · right
      simp only [linuxSyscallArity, linuxBufferSlots, Option.map_some, Option.some.injEq] at harity
      obtain ⟨_, rfl, hlen⟩ := harity
      rcases args with _ | ⟨fd, _ | ⟨buf, _ | ⟨len, _ | _⟩⟩⟩ <;> simp at hlen
      obtain ⟨_, _, _, _, ev, hcons, -, hworld, hname⟩ := SelTarget.perform_shape hperf
      simp only [List.cons.injEq] at hcons
      obtain ⟨rfl, -⟩ := hcons
      obtain ⟨fd', len', hargs', hfd', hlen'⟩ :=
        hio ev
          (by
            rw [hworld]; simp)
          (Or.inl (by simpa using hname))
      have hperf'' := hperf
      simp only [SyscallSpec.perform, List.map_cons, List.map_nil,
        show (BitVec.ofNat 64 0).toNat = 0 from rfl] at hperf''
      split at hperf'' <;> cases hperf''
      simp only [World.callExtern, List.append_cancel_left_eq, List.cons.injEq, and_true] at hworld
      rw [← hworld] at hargs'
      dsimp only [SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.addrArgs,
        SyscallBuffers.writes, keepWords, Buffer.ofSlot] at hargs'
      simp at hargs'
      exact
        ⟨fd, buf, len, rfl, by
          rw [hargs'.1]; exact hfd', by
          rw [hargs'.2]; exact hlen'⟩
    · right
      simp only [linuxSyscallArity, linuxBufferSlots, Option.map_some, Option.some.injEq] at harity
      obtain ⟨_, rfl, hlen⟩ := harity
      rcases args with _ | ⟨fd, _ | ⟨buf, _ | ⟨len, _ | _⟩⟩⟩ <;> simp at hlen
      obtain ⟨_, _, _, _, ev, hcons, -, hworld, hname⟩ := SelTarget.perform_shape hperf
      simp only [List.cons.injEq] at hcons
      obtain ⟨rfl, -⟩ := hcons
      obtain ⟨fd', len', hargs', hfd', hlen'⟩ :=
        hio ev
          (by
            rw [hworld]; simp)
          (Or.inr (by simpa using hname))
      have hperf' := hperf
      simp only [SyscallSpec.perform, List.map_cons, List.map_nil,
        show (BitVec.ofNat 64 1).toNat = 1 from rfl] at hperf'
      split at hperf' <;> cases hperf'
      simp only [World.callExtern, List.append_cancel_left_eq, List.cons.injEq, and_true] at hworld
      rw [← hworld] at hargs'
      dsimp only [SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.addrArgs,
        SyscallBuffers.writes, keepWords, Buffer.ofSlot] at hargs'
      simp at hargs'
      exact
        ⟨fd, buf, len, rfl, by
          rw [hargs'.1]; exact hfd', by
          rw [hargs'.2]; exact hlen'⟩
    · exact Or.inl rfl
  simp only [windowsServiceCalls, hsvc, ite_eq_left harity, ite_eq_left hguard]
  exact hperf

private def cfgWorld : Lin.Config Nat 64 → World
  | .running s => s.world
  | .returned r => r.outcome.world

private theorem lin_step_appends {setting : Lin.Setting Nat 64}
    (hCalls : ∀ sym w args mem out, setting.calls sym w args mem = some out → w <+: out.world)
    (hSys : setting.syscalls = SyscallSpec.linux) {code : List (Lin.Instr Nat)}
    {s : Lin.State Nat 64} {cfg : Lin.Config Nat 64} (h : Lin.step setting code s = some cfg) :
    s.world <+: cfgWorld cfg := by
  cases hf : code[s.pc]? with
  | none =>
    rw [Backend.step_none setting hf] at h; cases h
  | some instr =>
    cases instr with
    | syscall _ _ =>
      rw [Backend.step_syscall setting hf] at h
      obtain ⟨out, hp, hr⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hr
      exact (perform_appends_regions (hSys ▸ hp)).1
    | call sym args _ _ =>
      rw [Backend.step_call setting hf] at h
      obtain ⟨out, hc, hr⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hr
      exact hCalls sym s.world (Lin.Operand.evalList s.vals args) s.mem out hc
    | frameAddr _ _ =>
      rw [Backend.step_frameAddr setting hf] at h; cases h; exact List.prefix_refl _
    | jmp _ =>
      simp only [Lin.step, hf, Lin.State.jump, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h; exact List.prefix_refl _
    | jnz _ _ =>
      simp only [Lin.step, hf, Lin.State.jump] at h
      split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact List.prefix_refl _
      · cases h; exact List.prefix_refl _
    | jcmp _ _ _ _ =>
      simp only [Lin.step, hf, Lin.State.jump] at h
      split at h
      · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; exact List.prefix_refl _
      · cases h; exact List.prefix_refl _
    | load _ _ _ _
    | loadIdx _ _ _ _ =>
      simp only [Lin.step, hf, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h; exact List.prefix_refl _
    | store _ _ _ _
    | storeIdx _ _ _ _ =>
      simp only [Lin.step, hf, Option.map_eq_some_iff] at h
      obtain ⟨_, _, rfl⟩ := h; exact List.prefix_refl _
    | ret _
    | label _
    | mov _ _
    | bin _ _ _ _
    | tick _ =>
      simp only [Lin.step, hf] at h; cases h; exact List.prefix_refl _

private theorem lin_runSteps_appends {setting : Lin.Setting Nat 64}
    (hCalls : ∀ sym w args mem out, setting.calls sym w args mem = some out → w <+: out.world)
    (hSys : setting.syscalls = SyscallSpec.linux) {code : List (Lin.Instr Nat)} :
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
      rw [hs] at h; cases h
    | some nxt =>
      rw [hs] at h
      have hp := lin_step_appends hCalls hSys hs
      cases nxt with
      | returned r =>
        cases n <;> simp only [Lin.runSteps, Option.some.injEq] at h <;> cases h <;> exact hp
      | running s' => exact List.IsPrefix.trans hp (lin_runSteps_appends hCalls hSys n s' cfg h)

private theorem callServiceFn_sameSetting_runs {table : List (Nat × String)} {fn fn' : Lin.Fn Nat}
    (ok : Backend.callServiceFn table fn = .ok fn') {setting : Lin.Setting Nat 64}
    (noClobber : ∀ loc, setting.clobbered loc = false) (hSys : setting.syscalls = SyscallSpec.linux)
    (hCalls : ∀ sym w args mem out, setting.calls sym w args mem = some out → w <+: out.world)
    (implements :
      ∀ {num sym},
        (num, sym) ∈ table →
          ∀ {world args mem out},
            (∃ arity, linuxSyscallArity num = some arity ∧ args.length = arity) →
              setting.syscalls.perform setting.oracle world mem (BitVec.ofNat 64 num :: args) =
                some out →
              (∀ ev ∈ out.world.drop world.length,
                ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
                  ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32) →
              setting.calls sym world args mem = some out)
    (call : Lin.CallInputs 64) {out : Lin.Returned 64}
    (hio :
      ∀ ev ∈ out.outcome.world.drop call.world.length,
        ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
          ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32)
    (runs : fn.Runs setting call.args call.mem call.world out) :
    fn'.Runs setting call.args call.mem call.world out := by
  let rec recSteps :
    ∀ steps s inner,
      call.world <+: s.world →
        Lin.runSteps setting fn.code steps (.running s) = some inner →
        cfgWorld inner = out.outcome.world →
        Lin.runSteps setting fn'.code steps (.running s) = some inner
    | 0, _, _, _, h, _ => by simpa [Lin.runSteps] using h
    | n + 1, s, inner, hpref, h, hretW => by
      simp only [Lin.runSteps] at h ⊢
      cases hs : Lin.step setting fn.code s with
      | none =>
        rw [hs] at h; cases h
      | some nxt =>
        rw [hs] at h
        have hstep' : Lin.step setting fn'.code s = some nxt := by
          cases hfound : fn.code[s.pc]? with
          | none =>
            rw [Backend.step_none setting hfound] at hs; cases hs
          | some
            instr =>
            obtain ⟨instr', hfound', stepOk⟩ := Backend.callServiceFn_code_getElem? ok hfound
            rcases Backend.callService_ok stepOk with
              ⟨number, symbol, args, dstLoc, rfl, hlook, harity, rfl⟩ | ⟨notSys, rfl⟩
            · rw [Backend.step_syscall setting hfound] at hs
              obtain ⟨outcome, hperf, hrest⟩ := Option.bind_eq_some_iff.mp hs
              obtain ⟨_, _, htab, -⟩ := List.lookup_eq_some_iff.mp hlook
              cases hsv : Lin.setVals s.vals [dstLoc] outcome.results <;> simp [hsv] at hrest
              have htail : outcome.world <+: out.outcome.world := by
                have hs' := lin_runSteps_appends hCalls hSys n _ inner (by simpa [← hrest] using h)
                rw [hretW] at hs'
                exact hs'
              have hio' :
                ∀ ev ∈ outcome.world.drop s.world.length,
                  ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
                    ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32 := by
                intro ev hev hname
                obtain ⟨tail, htailEq⟩ := htail
                have hlt : call.world.length ≤ s.world.length := List.IsPrefix.length_le hpref
                obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.mp hev
                have hevOut :
                  outcome.world[s.world.length + k] ∈ out.outcome.world.drop call.world.length := by
                  rw [← htailEq, List.mem_drop_iff_getElem]
                  refine
                    ⟨s.world.length + k - call.world.length, by
                      simp only [List.length_append]; omega, ?_⟩
                  rw [List.getElem_append_left (by omega)]
                  congr 1; omega
                exact hio _ hevOut hname
              rw [Backend.step_call setting hfound',
                implements (htab ▸ List.mem_append_right _ List.mem_cons_self)
                  ⟨args.length, harity, by simp [Lin.Operand.evalList]⟩
                  (by simpa [Lin.Operand.evalList, Lin.Operand.eval] using hperf) hio']
              simpa [show
                    (fun l =>
                        if setting.clobbered l = true then setting.junk (s.calls + 1) l
                        else s.vals l) =
                      s.vals
                    from funext fun l => by simp [noClobber l],
                hsv] using hrest
            · cases instr' with
              | syscall _ _ => exact absurd rfl (notSys _ _)
              | call _ _ _ _ =>
                rw [Backend.step_call setting hfound] at hs
                rwa [Backend.step_call setting hfound']
              | frameAddr _ _ =>
                rw [Backend.step_frameAddr setting hfound] at hs
                rwa [Backend.step_frameAddr setting hfound']
              | _ =>
                simpa [Lin.step, hfound, hfound', Lin.State.jump,
                  Backend.callServiceFn_findLabel ok] using hs
        rw [hstep']
        have hp := lin_step_appends hCalls hSys hs
        cases nxt with
        | returned r => simpa using h
        | running ns => exact recSteps n ns inner (List.IsPrefix.trans hpref hp) h hretW
  obtain ⟨⟨steps, hran⟩, hres⟩ := runs
  simp only [Lin.Fn.run, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hran
  obtain ⟨es, he, inner, hs, hl⟩ := hran
  have heW : es.world = call.world := by
    simp only [Lin.Fn.entry, Option.bind_eq_some_iff, Option.map_eq_some_iff] at he
    obtain ⟨_, -, _, -, rfl⟩ := he
    rfl
  have hlW : cfgWorld inner = out.outcome.world := by
    cases inner with
    | running _ => simp [Lin.Config.leave] at hl
    | returned r =>
      simp only [Lin.Config.leave, Lin.Config.returned.injEq] at hl
      rw [← hl]; rfl
  exact
    ⟨⟨steps, by
        simp only [Lin.Fn.run, Option.bind_eq_some_iff, Option.map_eq_some_iff]
        exact
          ⟨es, by
            simpa [Lin.Fn.entry, Backend.callServiceFn_dataBytes ok,
              Backend.callServiceFn_params ok] using he,
            inner, recSteps steps es inner (heW ▸ List.prefix_refl _) hs hlW, by
            simpa [Backend.callServiceFn_dataBytes ok] using hl⟩⟩,
      Backend.callServiceFn_results ok ▸ hres⟩

/-- A Flat function compiled through `Os.windows` service lowering, `X64.regConv` register
allocation, and `X64.assemble`/`patchedBytes`. -/
public structure WindowsFlatCompiled (flatFn : Flat.Fn) (servicedFn : Lin.Fn Nat)
    (allocated : Lin.Fn (Lin.Loc Reg)) (placement : Placement) : Prop where
  serviced :
    Backend.callServiceFn (Os.windows.serviceCalls.getD []) (Linearize.fn flatFn) = .ok servicedFn
  backend : Backend.runFn X64.regConv 64 servicedFn = .ok allocated
  emitted :
    ∃ instrs asm bytes,
      windowsTarget.kit.select allocated = .ok instrs ∧
        windowsTarget.assemble instrs = .ok asm ∧
        placement.codeBase % windowsTarget.codeAlign = 0 ∧
        windowsTarget.patch placement asm = some bytes ∧
        ⟨placement.codeBase, bytes⟩ ∈ placement.code

private theorem windows_allocated_runs {oracle : Oracle} {flatFn : Flat.Fn}
    {servicedFn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc Reg)} {placement : Placement}
    (comp : WindowsFlatCompiled flatFn servicedFn allocated placement) (calls : CallEnv 64)
    (hCalls : ∀ sym w args mem out, calls sym w args mem = some out → w <+: out.world)
    (sp : BitVec 64) (machMem linMem : Memory) (world : World) (args : List (BitVec 64))
    (fuel : Nat) (out : Flat.Returned 64)
    (hio :
      ∀ ev ∈ out.outcome.world.drop world.length,
        ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
          ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32)
    (hflat :
      flatFn.run (Flat.Ctx.mk (windowsServiceCalls oracle calls) oracle SyscallSpec.linux) fuel
          (windowsTarget.dataAddrAt (windowsTarget.frameOf allocated) sp) world args
          (withMachineBlock linMem machMem
            (windowsTarget.dataAddrAt (windowsTarget.frameOf allocated) sp)
            (windowsTarget.frameOf allocated).dataBytes) =
        .returned out) :
    allocated.Runs
      { oracle := oracle, syscalls := SyscallSpec.linux, calls := windowsServiceCalls oracle calls
        dataAddr := windowsTarget.dataAddrAt (windowsTarget.frameOf allocated) sp
        clobbered := windowsTarget.kit.conv.callClobbers, junk := fun _ _ => 0 } args
      (withMachineBlock linMem machMem
        (windowsTarget.dataAddrAt (windowsTarget.frameOf allocated) sp)
        (windowsTarget.frameOf allocated).dataBytes)
      world out :=
  Backend.runFn_sound (R := Reg) (width := 64) (by decide) ⟨servicedFn, allocated, comp.backend⟩
    ⟨Linearize.setting (Flat.Ctx.mk (windowsServiceCalls oracle calls) oracle SyscallSpec.linux) _,
      _, ⟨rfl, rfl, rfl, rfl, fun _ => rfl, fun _ h => h⟩⟩
    ⟨args, _, world⟩ out
    (callServiceFn_sameSetting_runs comp.serviced (fun _ => rfl) rfl
      (fun _ _ _ _ _ h => windowsServiceCalls_appends hCalls h)
      (fun {_ _} hmem {_ _ _ _} har hperf hio' =>
        windowsServiceCalls_implements hmem har hperf hio')
      ⟨args, _, world⟩ hio (Linearize.correct 64 ⟨_, _, ⟨args, _, world⟩⟩ flatFn fuel out hflat))

/-- A Core function compiled to a placed x86-64 Windows binary. -/
public structure WindowsCoreCompiled (core : Core.Ctx) (f : Core.Fn) (flatFn : Flat.Fn)
    (servicedFn : Lin.Fn Nat) (allocated : Lin.Fn (Lin.Loc Reg)) (env : windowsTarget.Env)
    (placement : Placement) (calls : CallEnv 64) : Prop where
  lowered : Lower.lowerFn .w64 f = .ok flatFn
  compiled : WindowsFlatCompiled flatFn servicedFn allocated placement
  premises :
    ∀ sp : BitVec 64,
      (sp.toNat + windowsLink.retBytes) % 16 = 0 →
        windowsLink.stackNeed placement allocated ≤ sp.toNat →
        sp.toNat + windowsLink.retBytes < 2 ^ 64 →
        Lower.Premises .w64 core
          (Link.flatCtx windowsLink env (windowsServiceCalls (windowsTarget.oracle env) calls)) f
          flatFn (windowsLink.dataAddrAt (windowsLink.frameOf allocated) sp)
          (Link.callStack windowsLink sp (windowsLink.stackNeed placement allocated))

private theorem windows_hiddenResult_eq {f : Core.Fn} {flatFn : Flat.Fn} {servicedFn : Lin.Fn Nat}
    {allocated : Lin.Fn (Lin.Loc Reg)} {placement : Placement}
    (lowered : Lower.lowerFn .w64 f = .ok flatFn)
    (comp : WindowsFlatCompiled flatFn servicedFn allocated placement) :
    allocated.hiddenResult = Lower.Convention.hiddenOf .w64 f.sig := by
  rw [(Link.runFn_hidden comp.backend).1, Backend.callServiceFn_hiddenResult comp.serviced]
  exact (Link.lowerFn_hidden lowered).1

private theorem windows_core_realises_of_flat {core : Core.Ctx} {f : Core.Fn} {flatFn : Flat.Fn}
    {servicedFn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc Reg)} {env : windowsTarget.Env}
    {placement : Placement} {calls : CallEnv 64} {cost : List Core.Val → Option Nat}
    (compiled : WindowsCoreCompiled core f flatFn servicedFn allocated env placement calls)
    (machine :
      ∀ (vals : List Core.Val) (entry : MachState) (sp retAddr : BitVec 64)
        (args : List (BitVec 64)) (linMem : Memory) (hidden : Nat → Bool) (out : CallOutcome 64)
        (fuel flatCost : Nat),
        windowsLink.CodeIn env (windowsLink.mem entry) placement.code →
          windowsLink.EntryOk placement.codeBase allocated.hiddenResult args retAddr
            (windowsLink.stackNeed placement allocated) entry sp →
          MemView linMem (windowsLink.mem entry)
            (fun a =>
              hidden a ||
                inRange
                  (sp.toNat + windowsLink.retBytes - windowsLink.stackNeed placement allocated)
                  (windowsLink.stackNeed placement allocated) a) →
          (∀ addr, windowsLink.undef entry addr = false) →
          (∀ ev ∈ out.world.drop (windowsLink.world entry).length,
            ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
              ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32) →
          flatFn.run
              (Link.flatCtx windowsLink env (windowsServiceCalls (windowsTarget.oracle env) calls))
              fuel (windowsLink.dataAddrAt (windowsLink.frameOf allocated) sp)
              (windowsLink.world entry) args
              (withMachineBlock linMem (windowsLink.mem entry)
                (windowsLink.dataAddrAt (windowsLink.frameOf allocated) sp)
                (windowsLink.frameOf allocated).dataBytes) =
            .returned { outcome := out, cost := flatCost } →
          flatCost ≤ Lower.tickBoundAt .w64 f flatFn vals →
          ∃ steps final,
            windowsLink.stepN env steps entry = some final ∧
              (windowsLink.ExitOk entry sp retAddr (windowsLink.stackNeed placement allocated)
                  hidden out final ∨
                windowsLink.ExitedEarly out final) ∧
              windowsLink.SpWithin env entry steps
                (sp.toNat + windowsLink.retBytes - windowsLink.stackNeed placement allocated)
                (sp.toNat + windowsLink.retBytes) ∧
              ∀ bound, cost vals = some bound → steps ≤ bound)
    {smaller : Core.FnMeaning}
    (hsub :
      ∀ vals w r,
        (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
          smaller vals w = some r → Core.Fn.meaning core f vals w = some r)
    (hio :
      ∀ vals w r,
        smaller vals w = some r →
          ∀ ev ∈ r.world.drop w.length,
            ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
              ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32) :
    Link.RealisesCoreAt windowsLink (hbits := rfl) env placement.code placement.codeBase
      (windowsLink.stackNeed placement allocated) cost f.sig smaller := by
  intro entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents coreReturns
  let need := windowsLink.stackNeed placement allocated
  let frame := windowsLink.frameOf allocated
  let dataAddr := windowsLink.dataAddrAt frame sp
  let flatMem := withMachineBlock linMem (windowsLink.mem entry) dataAddr frame.dataBytes
  have hdataBytesEq : flatFn.dataBytes = frame.dataBytes := by
    change flatFn.dataBytes = allocated.dataBytes
    rw [(Link.runFn_keeps compiled.compiled.backend).2,
      Backend.callServiceFn_dataBytes compiled.compiled.serviced]
    rfl
  have notStack :
    ∀ addr, linMem.readable addr 1 = true → Link.callStack windowsLink sp need addr = false :=
    fun addr r => (Bool.or_eq_false_iff.mp (view.readable addr r).2).2
  have outside :
    ∀ addr,
      Link.callStack windowsLink sp need addr = false → flatMem.bytes addr = linMem.bytes addr :=
    fun addr notFree => by
    have notBlock : ¬(dataAddr ≤ addr ∧ addr < dataAddr + frame.dataBytes) := fun ⟨a, b⟩ => by
      have hT :=
        Link.dataBlock_in_callStack (Link.stackBytes_le_stackNeed windowsLink _ allocated)
          entryOk.stackRoom.1 a (hdataBytesEq ▸ b)
      rw [hT] at notFree
      cases notFree
    simp [flatMem, withMachineBlock, notBlock]
  have agree : Link.AgreeAccessible linMem flatMem :=
    { regions := rfl, bytes := fun a r => outside a (notStack a r) }
  have sameView := agree.callView windowsLink.width f.sig conv vals (args.map BitVec.toNat)
  have noRegion :
    ∀ addr,
      Link.callStack windowsLink sp need addr = true →
        (flatMem.regions.any (·.contains addr)) = false :=
    fun addr free => by
    cases hcov : flatMem.regions.any (·.contains addr) with
    | false => rfl
    | true =>
      have hF :=
        notStack addr
          (by
            rw [Link.Memory.readable_one]; exact hcov)
      rw [free] at hF
      cases hF
  obtain ⟨out, ⟨fuel, flatCost, ran, flatCostLe⟩, outRepresents⟩ :=
    Lower.statement windowsLink.width core
      (Link.flatCtx windowsLink env (windowsServiceCalls (windowsTarget.oracle env) calls)) f flatFn
      dataAddr (Link.callStack windowsLink sp need) compiled.lowered
      (compiled.premises sp entryOk.aligned entryOk.stackRoom.1 entryOk.noWrap) conv convOk vals
      (windowsLink.world entry) result (args.map BitVec.toNat) flatMem (Link.map_toNat_lt args)
      (by
        rw [congrArg (·.represents) sameView]; exact represents)
      noRegion
      (hsub vals (windowsLink.world entry) result (Lower.callView_refFree represents) coreReturns)
  erw [Link.map_ofNat_toNat args] at ran
  have hioOut :
    ∀ ev ∈ out.world.drop (windowsLink.world entry).length,
      ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
        ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32 := by
    rw [outRepresents.world]
    exact hio vals (windowsLink.world entry) result coreReturns
  obtain ⟨steps, final, hstepN, hexit, hspWithin, hcost⟩ :=
    machine vals entry sp retAddr args linMem hidden out fuel flatCost codeIn
      (windows_hiddenResult_eq compiled.lowered compiled.compiled ▸ entryOk) view defined hioOut ran
      flatCostLe
  exact
    ⟨out, steps, final,
      Link.Represents.of_agree (mem := linMem) (mem' := flatMem) rfl outside
        (by
          rw [← congrArg (·.spans) sameView]; exact outRepresents),
      hstepN, hexit, hspWithin, hcost⟩

/-- Machine realisation of a compiled Flat function on `X64.windowsTarget` without a step bound. -/
private theorem windows_flat_realises {flatFn : Flat.Fn} {servicedFn : Lin.Fn Nat}
    {allocated : Lin.Fn (Lin.Loc Reg)} {env : windowsTarget.Env} {placement : Placement}
    {calls : CallEnv 64} (hsys : windowsTarget.syscalls env = SyscallSpec.linux)
    (hCalls : ∀ sym w args mem out, calls sym w args mem = some out → w <+: out.world)
    (comp : WindowsFlatCompiled flatFn servicedFn allocated placement)
    (callees :
      windowsTarget.CalleesRealise env placement
        (windowsServiceCalls (windowsTarget.oracle env) calls) (Backend.callSyms allocated.code)
        allocated.hiddenCalls)
    (entry : windowsTarget.State) (sp retAddr : BitVec 64) (args : List (BitVec 64))
    (linMem : Memory) (hidden : Nat → Bool) (outcome : CallOutcome 64)
    (hcodeIn : windowsTarget.CodeIn env (windowsTarget.mem entry) placement.code)
    (hentryOk :
      windowsTarget.EntryOk placement.codeBase allocated.hiddenResult args retAddr
        (windowsTarget.stackNeed placement allocated) entry sp)
    (hview :
      MemView linMem (windowsTarget.mem entry)
        (fun a =>
          hidden a ||
            inRange
              (sp.toNat + windowsTarget.retBytes - windowsTarget.stackNeed placement allocated)
              (windowsTarget.stackNeed placement allocated) a))
    (hundef : ∀ addr, windowsTarget.undef entry addr = false)
    (hio :
      ∀ ev ∈ outcome.world.drop (windowsTarget.world entry).length,
        ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
          ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32)
    (hmean :
      Link.flatMeaning windowsLink
        (Flat.Ctx.mk (windowsServiceCalls (windowsTarget.oracle env) calls)
          (windowsTarget.oracle env) SyscallSpec.linux)
        flatFn allocated sp (windowsTarget.mem entry) (windowsTarget.world entry) args linMem
        outcome) :
    ∃ steps final,
      windowsTarget.stepN env steps entry = some final ∧
        (windowsTarget.ExitOk entry sp retAddr (windowsTarget.stackNeed placement allocated) hidden
            outcome final ∨
          windowsTarget.ExitedEarly outcome final) ∧
        windowsTarget.SpWithin env entry steps
          (sp.toNat + windowsTarget.retBytes - windowsTarget.stackNeed placement allocated)
          (sp.toNat + windowsTarget.retBytes) := by
  obtain ⟨instrs, asm, bytes, hsel, hasm, halign, hpatch, hpiece⟩ := comp.emitted
  obtain ⟨fuel, out, hflat, rfl⟩ := hmean
  exact
    SelTarget.SelectCorrectWithin.selectCorrect windowsTarget windows_select_within allocated instrs
      asm env placement bytes (windowsServiceCalls (windowsTarget.oracle env) calls) hsel hasm
      halign hpatch hpiece callees entry sp retAddr args linMem hidden out.outcome hcodeIn hentryOk
      hview hundef
      (hsys ▸
        ⟨fun _ _ => 0, out,
          windows_allocated_runs comp calls hCalls sp entry.mem linMem entry.world args fuel out hio
            hflat,
          rfl⟩)

/-- Machine realisation of a compiled Flat function on `X64.windowsTarget` within `bound` steps. -/
private theorem windows_flat_realises_within {flatFn : Flat.Fn} {servicedFn : Lin.Fn Nat}
    {allocated : Lin.Fn (Lin.Loc Reg)} {env : windowsTarget.Env} {placement : Placement}
    {calls : CallEnv 64} {cost : String → Option Nat} {span ticks : Nat} {callCost : String → Nat}
    {callBound : Lin.CallBound} (hsys : windowsTarget.syscalls env = SyscallSpec.linux)
    (hCalls : ∀ sym w args mem out, calls sym w args mem = some out → w <+: out.world)
    (comp : WindowsFlatCompiled flatFn servicedFn allocated placement)
    (callees :
      windowsTarget.CalleesWithin env placement
        (windowsServiceCalls (windowsTarget.oracle env) calls) cost
        (Backend.callSyms allocated.code) allocated.hiddenCalls)
    (checked : Lin.tickSpan allocated.code = some span)
    (costsLe : ∀ sym ∈ Backend.callSyms allocated.code, ∃ b, cost sym = some b ∧ b ≤ callCost sym)
    (callsChecked : Lin.callBound allocated.code callCost = some callBound) {bound : Nat}
    (boundHolds :
      ∀ instrs : List Instr,
        windowsTarget.kit.select allocated = .ok instrs →
          Link.machineBound ticks span instrs.length callBound ≤ bound)
    (entry : windowsTarget.State) (sp retAddr : BitVec 64) (args : List (BitVec 64))
    (linMem : Memory) (hidden : Nat → Bool) (outcome : CallOutcome 64)
    (hcodeIn : windowsTarget.CodeIn env (windowsTarget.mem entry) placement.code)
    (hentryOk :
      windowsTarget.EntryOk placement.codeBase allocated.hiddenResult args retAddr
        (windowsTarget.stackNeed placement allocated) entry sp)
    (hview :
      MemView linMem (windowsTarget.mem entry)
        (fun a =>
          hidden a ||
            inRange
              (sp.toNat + windowsTarget.retBytes - windowsTarget.stackNeed placement allocated)
              (windowsTarget.stackNeed placement allocated) a))
    (hundef : ∀ addr, windowsTarget.undef entry addr = false)
    (hio :
      ∀ ev ∈ outcome.world.drop (windowsTarget.world entry).length,
        ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
          ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32)
    (hmean :
      Link.flatMeaningWithin windowsLink
        (Flat.Ctx.mk (windowsServiceCalls (windowsTarget.oracle env) calls)
          (windowsTarget.oracle env) SyscallSpec.linux)
        flatFn allocated ticks sp (windowsTarget.mem entry) (windowsTarget.world entry) args linMem
        outcome) :
    ∃ steps final,
      windowsTarget.stepN env steps entry = some final ∧
        (windowsTarget.ExitOk entry sp retAddr (windowsTarget.stackNeed placement allocated) hidden
            outcome final ∨
          windowsTarget.ExitedEarly outcome final) ∧
        windowsTarget.SpWithin env entry steps
          (sp.toNat + windowsTarget.retBytes - windowsTarget.stackNeed placement allocated)
          (sp.toNat + windowsTarget.retBytes) ∧
        ∀ b, (some bound : Option Nat) = some b → steps ≤ b := by
  obtain ⟨instrs, asm, bytes, hsel, hasm, halign, hpatch, hpiece⟩ := comp.emitted
  obtain ⟨potential, hCallsBounded, hPot0⟩ := Lin.callBound_bounded callsChecked
  obtain ⟨fuel, out, hflat, hcostLe, rfl⟩ := hmean
  have hruns :=
    windows_allocated_runs comp calls hCalls sp entry.mem linMem entry.world args fuel out hio hflat
  obtain ⟨linSteps, hLinStepsLe, hrun⟩ :=
    Link.tickBounded_of_span checked _ args _ entry.world out hruns
  obtain ⟨steps, final, hstepN, hexit, hspWithin, hbound⟩ :=
    windows_select_within allocated instrs asm env placement bytes
      (windowsServiceCalls (windowsTarget.oracle env) calls) cost linSteps ticks hsel hasm halign
      hpatch hpiece callees entry sp retAddr args linMem hidden out.outcome hcodeIn hentryOk hview
      hundef (hsys ▸ ⟨fun _ _ => 0, out, hrun, hruns.2, rfl, hcostLe⟩)
  refine ⟨steps, final, hstepN, hexit, hspWithin, fun b hb => ?_⟩
  cases hb
  have hSelBound := hbound callCost potential callBound.perTick 0 costsLe hCallsBounded
  have hMach := boundHolds instrs hsel
  rw [Link.machineBound] at hMach
  rw [hPot0, Nat.zero_mul, Nat.add_zero] at hSelBound
  have hMul :
    (linSteps + 1) * (2 * instrs.length) ≤ ((ticks + 1) * span + 1) * (2 * instrs.length) :=
    Nat.mul_le_mul_right (2 * instrs.length)
      (Nat.add_le_add_right
        (Nat.le_trans hLinStepsLe (Nat.mul_le_mul_right span (Nat.add_le_add_right hcostLe 1))) 1)
  exact
    Nat.le_trans hSelBound
      (Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right hMul _) _) hMach)

/-- `Link.RealisesCore` for a compiled Core function on `windowsLink` without a step bound. -/
public theorem windows_core_realises {core : Core.Ctx} {f : Core.Fn} {flatFn : Flat.Fn}
    {servicedFn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc Reg)} {env : windowsTarget.Env}
    {placement : Placement} {calls : CallEnv 64}
    (hsys : windowsTarget.syscalls env = SyscallSpec.linux)
    (hCalls : ∀ sym w args mem out, calls sym w args mem = some out → w <+: out.world)
    (compiled : WindowsCoreCompiled core f flatFn servicedFn allocated env placement calls)
    (callees :
      windowsTarget.CalleesRealise env placement
        (windowsServiceCalls (windowsTarget.oracle env) calls) (Backend.callSyms allocated.code)
        allocated.hiddenCalls)
    {smaller : Core.FnMeaning}
    (hsub :
      ∀ vals w r,
        (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
          smaller vals w = some r → Core.Fn.meaning core f vals w = some r)
    (hio :
      ∀ vals w r,
        smaller vals w = some r →
          ∀ ev ∈ r.world.drop w.length,
            ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
              ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32) :
    Link.RealisesCore windowsLink (hbits := rfl) env placement.code placement.codeBase
      (windowsLink.stackNeed placement allocated) none f.sig smaller :=
  windows_core_realises_of_flat compiled
    (fun _ entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined hioOut
        ran _ =>
      let ⟨steps, final, hstepN, hexit, hspWithin⟩ :=
        windows_flat_realises hsys hCalls compiled.compiled callees entry sp retAddr args linMem
          hidden out codeIn entryOk view defined hioOut
          ⟨fuel, { outcome := out, cost := flatCost }, by simpa only [Link.flatCtx, hsys] using ran,
            rfl⟩
      ⟨steps, final, hstepN, hexit, hspWithin, fun _ h => by cases h⟩)
    hsub hio

/-- `Link.RealisesCoreAt` for a compiled Core function on `windowsLink` within `bound`. -/
public theorem windows_core_realises_within {core : Core.Ctx} {f : Core.Fn} {flatFn : Flat.Fn}
    {servicedFn : Lin.Fn Nat} {allocated : Lin.Fn (Lin.Loc Reg)} {env : windowsTarget.Env}
    {placement : Placement} {calls : CallEnv 64} {cost : String → Option Nat} {span : Nat}
    {bound : List Core.Val → Nat} {callCost : String → Nat} {callBound : Lin.CallBound}
    (hsys : windowsTarget.syscalls env = SyscallSpec.linux)
    (hCalls : ∀ sym w args mem out, calls sym w args mem = some out → w <+: out.world)
    (compiled : WindowsCoreCompiled core f flatFn servicedFn allocated env placement calls)
    (callees :
      windowsTarget.CalleesWithin env placement
        (windowsServiceCalls (windowsTarget.oracle env) calls) cost
        (Backend.callSyms allocated.code) allocated.hiddenCalls)
    (checked : Lin.tickSpan allocated.code = some span)
    (costsLe : ∀ sym ∈ Backend.callSyms allocated.code, ∃ b, cost sym = some b ∧ b ≤ callCost sym)
    (callsChecked : Lin.callBound allocated.code callCost = some callBound)
    (boundHolds :
      ∀ vals (instrs : List Instr),
        windowsTarget.kit.select allocated = .ok instrs →
          Link.machineBound (Lower.tickBoundAt .w64 f flatFn vals) span instrs.length callBound ≤
            bound vals)
    {smaller : Core.FnMeaning}
    (hsub :
      ∀ vals w r,
        (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
          smaller vals w = some r → Core.Fn.meaning core f vals w = some r)
    (hio :
      ∀ vals w r,
        smaller vals w = some r →
          ∀ ev ∈ r.world.drop w.length,
            ev.call.name = .syscall 0 ∨ ev.call.name = .syscall 1 →
              ∃ fd len, ev.call.args = [fd, len] ∧ fd < 3 ∧ len < 2 ^ 32) :
    Link.RealisesCoreAt windowsLink (hbits := rfl) env placement.code placement.codeBase
      (windowsLink.stackNeed placement allocated) (fun vals => some (bound vals)) f.sig smaller :=
  windows_core_realises_of_flat compiled
    (fun vals entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined
        hioOut ran flatCostLe =>
      windows_flat_realises_within hsys hCalls compiled.compiled callees checked costsLe
        callsChecked (boundHolds vals) entry sp retAddr args linMem hidden out codeIn entryOk view
        defined hioOut
        ⟨fuel, { outcome := out, cost := flatCost }, by simpa only [Link.flatCtx, hsys] using ran,
          flatCostLe, rfl⟩)
    hsub hio

end Millipede.X64
