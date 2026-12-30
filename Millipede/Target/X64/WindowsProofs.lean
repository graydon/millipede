module

public import Millipede.Target.X64.Windows
public import Millipede.Target.X64.AsmRuns
public import Millipede.Target.X64.MachLemmas
public import Millipede.Target.X64.LinkFacts
import Millipede.Target.X64.StubExec

/-!
# Soundness of the x86-64 Windows runtime

`runtimeCall_realises` proves that calling `__mp_read`, `__mp_write`, or `__mp_exit` under
`X64.RuntimeCall.Entered` stops within 30 steps with `rsp` in `[rsp₀ - 128, rsp₀ + 8]`,
performs the Linux system call via kernel32, and preserves memory outside `[rsp₀ - 128, rsp₀)`.
`runtimeCall_holds` derives `X64.RuntimeCall.Statement` from `runtimeCall_realises`.
-/

namespace Millipede.X64

open Millipede.Backend
open MachState (setReg markBytes)

/-! ## Public specification of a runtime call -/

/-- Output witness data of a runtime function execution. This is data. -/
public structure RuntimeCall.RealisedOut where
  /-- number of Windows steps executed -/
  steps : Nat
  /-- final machine state reached -/
  final : MachState
  /-- Linux system call outcome -/
  outcome : CallOutcome 64
  /-- external event recorded in the world -/
  event : Event

/-- What a run of a runtime function achieves from an entry satisfying `RuntimeCall.Entered`. It
finishes within 30 steps while keeping `rsp` in `[rsp₀ - 128, rsp₀ + 8]`, performs the Linux
system call given by `SyscallSpec.linux.perform`, leaves memory outside `[rsp₀ - 128, rsp₀)` as
the system call leaves it, and either exits or returns with the result and preserved registers.
This is proof-only evidence. -/
public structure RuntimeCall.Realised (call : RuntimeCall) (steps : Nat) (final : MachState)
    (outcome : CallOutcome 64) (event : Event) : Prop where
  /-- the run finishes within 30 steps -/
  stepsBound : steps ≤ 30
  /-- every intermediate stack pointer stays within `[rsp₀ - 128, rsp₀ + 8]` -/
  spWithin :
    ∀ k mid,
      k ≤ steps →
        windowsRun call.env call.loaded k call.state = some mid →
        ∃ spMid,
          mid.regs .rsp = some spMid ∧
            ((call.state.regs .rsp).getD 0).toNat - 128 ≤ spMid.toNat ∧
            spMid.toNat ≤ ((call.state.regs .rsp).getD 0).toNat + 8
  /-- the system call matches `SyscallSpec.linux.perform` on entry memory and arguments -/
  syscall :
    SyscallSpec.linux.perform call.env.oracle call.state.world call.state.mem
        (BitVec.ofNat 64 call.number ::
          if call.number = 60 then [(call.state.regs .rdi).getD 0]
          else
            [(call.state.regs .rdi).getD 0, (call.state.regs .rsi).getD 0,
              (call.state.regs .rdx).getD 0]) =
      some outcome
  /-- `outcome.world` appends `[event]` to `call.state.world` -/
  outcomeWorld : outcome.world = call.state.world ++ [event]
  /-- `final.world` equals `outcome.world` -/
  finalWorld : final.world = outcome.world
  /-- `event` is a syscall event for `call.number` -/
  eventName : event.call.name = .syscall call.number
  /-- accessible memory regions are preserved -/
  regions : final.mem.regions = call.state.mem.regions
  /-- memory bytes outside `[rsp₀ - 128, rsp₀)` match the system call's output memory -/
  memOutside :
    ∀ addr,
      addr < ((call.state.regs .rsp).getD 0).toNat - 128 ∨
          ((call.state.regs .rsp).getD 0).toNat ≤ addr →
        final.mem.bytes addr = outcome.mem.bytes addr
  /-- definedness outside `[rsp₀ - 128, rsp₀)` is preserved apart from a newly read buffer -/
  undefOutside :
    ∀ addr,
      addr < ((call.state.regs .rsp).getD 0).toNat - 128 ∨
          ((call.state.regs .rsp).getD 0).toNat ≤ addr →
        final.undef addr =
          if
              call.number = 0 ∧
                ((call.state.regs .rsi).getD 0).toNat ≤ addr ∧
                addr <
                  ((call.state.regs .rsi).getD 0).toNat + ((call.state.regs .rdx).getD 0).toNat then
            false
          else call.state.undef addr
  /-- for read and write, every byte is defined at return if every byte was defined at entry -/
  undefAll : call.number ≠ 60 → (∀ a, call.state.undef a = false) → ∀ a, final.undef a = false
  /-- exit terminates; read or write returns with result and callee-saved registers -/
  finish :
    if call.number = 60 then final.exitStatus.isSome = true
    else
      final.exitStatus = none ∧
        call.state.loadAt 8 (((call.state.regs .rsp).getD 0).toNat) = some (some final.rip) ∧
        final.regs .rsp = (call.state.regs .rsp).map (· + 8) ∧
        (event.answer.result < 2 ^ 32 →
          final.regs .rax = some (BitVec.ofNat 64 event.answer.result)) ∧
        ∀ reg ∈ Reg.rbp :: calleeSaved, final.regs reg = call.state.regs reg

/-! ## Win64 call return state and kernel32 helpers -/

/-- Machine state returned by a Win64 kernel32 call with return value `rx`, restored `rs`, return
address `rp`, and clobbered shadow space `[sh + 8, sh + 40)`. -/
private def callS (s : MachState) (rx rs rp : BitVec 64) (sh : Nat) : MachState :=
  { ((s.forgetRegs win64Volatile).setReg .rax rx).setReg .rsp rs with
    rip := rp, flags := Flags.undefined, undef := (s.markBytes (sh + 8) 32 true).undef }

/-- `callS` only modifies undefinedness inside its 32-byte shadow space `[sh + 8, sh + 40)`. -/
private theorem callS_memFrame (c : StubCtx) (s : MachState) (rx rs rp : BitVec 64) (sh : Nat) :
    MemFrame c.model s (callS s rx rs rp sh) (InSpan (sh + 8) (sh + 40)) :=
  ⟨rfl, fun _ _ => rfl, fun _ ha => by
    simp only [callS, markBytes]
    simp [InSpan] at ha
    split <;>
      first
      | omega
      | rfl⟩

/-- `markBytes` preserves definedness outside `[lo, lo + count)`. -/
private theorem markBytes_undef_out {s : MachState} {lo count a : Nat} {flag : Bool}
    (ha : ¬InSpan lo (lo + count) a) (hdef : s.undef a = false) :
    (s.markBytes lo count flag).undef a = false := by
  simp only [markBytes]
  simp only [InSpan] at ha
  split <;>
    first
    | omega
    | exact hdef

/-- `callS` preserves registers outside `win64Volatile ∪ {rax, rsp}`. -/
private theorem callS_regs {s : MachState} {rx rs : BitVec 64} {r : Reg}
    (h : ¬(r ∈ win64Volatile ∨ r = .rax ∨ r = .rsp)) :
    (((s.forgetRegs win64Volatile).setReg .rax rx).setReg .rsp rs).regs r = s.regs r := by
  simp only [not_or] at h
  simp [setReg, MachState.forgetRegs, h.1, h.2.1, h.2.2]

/-- `stdStream` maps `(-10) - fd` back to `fd` for `fd < 3`. -/
private theorem stdStream_sub_ten {fd : BitVec 64} (hlt : fd.toNat < 3) :
    stdStream (BitVec.ofNat 64 (2 ^ 64 - 10) - fd) = some fd.toNat := by
  have hv : (BitVec.ofNat 64 (2 ^ 64 - 10) - fd).toNat = 2 ^ 64 - 10 - fd.toNat := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have hltFd := fd.isLt
    omega
  simp [stdStream, hv, show (2 ^ 64 - 10 - fd.toNat) % 2 ^ 32 = 2 ^ 32 - 10 - fd.toNat by omega,
    show 2 ^ 32 - 12 ≤ 2 ^ 32 - 10 - fd.toNat by omega]
  omega

/-- Looking up `xs[i]` in a duplicate-free list returns `some i`. -/
private theorem list_idxOf?_getElem :
    ∀ (xs : List Nat) (i : Nat), xs.Nodup → (hi : i < xs.length) → xs.idxOf? xs[i] = some i
  | [], _, _, hi => by cases hi
  | _ :: _, 0, _, _ => by simp [List.idxOf?, List.findIdx?_cons]
  | x :: xs, i + 1, hnd, hi => by
    obtain ⟨hne, hnd'⟩ := List.nodup_cons.mp hnd
    have hi' : i < xs.length := by simpa using hi
    have hne' : x ≠ xs[i] := fun h => by
      rw [h] at hne
      exact hne (List.getElem_mem hi')
    have ih : List.findIdx? (· == xs[i]) xs = some i := list_idxOf?_getElem xs i hnd' hi'
    simp [List.idxOf?, List.findIdx?_cons, beq_false_of_ne hne', ih]

/-- Classifies a Windows service-call lookup into `read`, `write`, or `exit`. -/
private theorem runtimeFns_spec {n : Nat} {sym : String} {instrs : List Instr}
    (hsvc : (Os.windows.serviceCalls.getD []).lookup n = some sym)
    (hfn : runtimeFns.lookup sym = some instrs) :
    (n = 0 ∧ sym = "__mp_read" ∧ instrs = transferInstrs "ReadFile") ∨
      (n = 1 ∧ sym = "__mp_write" ∧ instrs = transferInstrs "WriteFile") ∨
      (n = 60 ∧ sym = "__mp_exit" ∧ instrs = exitInstrs) := by
  simp only [Os.windows, Option.getD_some, List.lookup] at hsvc
  repeat'
    ( split at hsvc
      · cases hsvc
        simp [runtimeFns] at hfn
        cases hfn
        simp_all)
  cases hsvc

/-! ## Shared entry construction and `__mp_exit` soundness -/

/-- Entry `StubCtx` and initial `AtPc` built from `RuntimeCall.Entered`. This is a mix: `ctx` and
`retAddr` are data, and the remaining fields are proofs. -/
private structure EntryBundle where
  /-- constructed stub execution context -/
  ctx : StubCtx
  /-- return address on top of the stack at entry -/
  retAddr : BitVec 64
  /-- live invariants at instruction 0 -/
  at0 : AtPc ctx 0 ctx.call.state
  /-- `rsp` holds `ctx.rsp0` at entry -/
  rspEq : ctx.call.state.regs .rsp = some ctx.rsp0
  /-- `ctx.rsp0 + 8` fits in 64 bits -/
  maxAddr : ctx.rsp0.toNat + 8 < 2 ^ 64
  /-- `[ctx.rsp0]` holds `retAddr` at entry -/
  retLoaded : ctx.call.state.loadAt 8 ctx.rsp0.toNat = some (some retAddr)
  /-- `ctx.instrs` matches `runtimeFns` for `ctx.call.number` -/
  instrsSpec :
    (ctx.call.number = 0 ∧ ctx.instrs = transferInstrs "ReadFile") ∨
      (ctx.call.number = 1 ∧ ctx.instrs = transferInstrs "WriteFile") ∨
      (ctx.call.number = 60 ∧ ctx.instrs = exitInstrs)

/-- Constructs an `EntryBundle` from `call.Entered` and C-entry disjointness. -/
private theorem EntryBundle.ofReq {call : RuntimeCall} {cEntries : List CEntry}
    (entered : call.Entered)
    (noC :
      ∀ sym addr,
        call.placement.symbolAddr sym = some addr →
          cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none) :
    Nonempty { eb : EntryBundle // eb.ctx.call = call ∧ eb.ctx.cEntries = cEntries } := by
  obtain ⟨cw, code⟩ := entered.code
  obtain ⟨rsp, ra, stk⟩ := entered.stack
  let ctx : StubCtx :=
    { call, cEntries, instrs := cw.instrs, asm := cw.asm, bytes := cw.bytes, rsp0 := rsp
      assembled := code.assembled
      layout := cw.asm.layout_of_holds cw.instrs (assemble_holds _ cw.asm code.assembled)
      patched := (patchedBytes_eq call.placement code.assembled).trans code.patched
      noWrap := code.noWrap, noImport := code.noImport, noC
      syscalls := entered.machine.syscalls, minAddr := stk.minAddr, aligned := stk.aligned
      stackWritable := stk.writable, thunks := entered.thunks }
  have at0 : AtPc ctx 0 ctx.call.state :=
    ⟨entered.machine.running, ⟨code.bytesAt, code.executable, code.readOnly, code.noWrap⟩, by
      dsimp [StubCtx.pcAddr]
      rw [Sel.offset_zero cw.instrs cw.asm code.assembled]
      exact code.rip, ⟨rsp, stk.rspEq, Nat.sub_le _ _, Nat.le_add_right _ _⟩, rfl⟩
  have hspec :
    (call.number = 0 ∧ ctx.instrs = transferInstrs "ReadFile") ∨
      (call.number = 1 ∧ ctx.instrs = transferInstrs "WriteFile") ∨
      (call.number = 60 ∧ ctx.instrs = exitInstrs) := by
    rcases runtimeFns_spec code.service code.runtimeFn with ⟨h0, _, hi⟩ | ⟨h1, _, hi⟩ | ⟨h60, _, hi⟩
    · exact Or.inl ⟨h0, hi⟩
    · exact Or.inr (Or.inl ⟨h1, hi⟩)
    · exact Or.inr (Or.inr ⟨h60, hi⟩)
  exact ⟨⟨⟨ctx, ra, at0, stk.rspEq, stk.maxAddr, stk.retLoaded, hspec⟩, rfl, rfl⟩⟩

/-- External event recorded by `__mp_exit` for exit code `rdi`. -/
private abbrev exitEvent (c : StubCtx) (rdi : BitVec 64) : Event :=
  ⟨⟨.syscall 60, [rdi.toNat], []⟩, c.env.oracle c.call.state.world ⟨.syscall 60, [rdi.toNat], []⟩⟩

/-- Entry registers needed to run `__mp_exit`. This is proof-only evidence. -/
private structure ExitEntryRegs (c : StubCtx) (rdi rbp0 : BitVec 64) : Prop where
  /-- `rsp` equals `c.rsp0` -/
  rspEq : c.call.state.regs .rsp = some c.rsp0
  /-- `rdi` holds the exit code word -/
  rdiEq : c.call.state.regs .rdi = some rdi
  /-- `rbp` holds the saved frame pointer -/
  rbpEq : c.call.state.regs .rbp = some rbp0

/-- Outcome of running `__mp_exit` through `ExitProcess`. This is proof-only evidence. -/
private structure ExitDone (c : StubCtx) (rdi : BitVec 64) (final : MachState) : Prop where
  /-- 6-step bounded run keeping `rsp` in window -/
  run : BoundedRun c.model 6 c.call.state final
  /-- `final.world` appends `[exitEvent c rdi]` -/
  world : final.world = c.call.state.world ++ [exitEvent c rdi]
  /-- memory and undefinedness outside `c.frameSpan` match entry -/
  mem : MemFrame c.model c.call.state final c.frameSpan
  /-- the process has exited -/
  exited : final.exitStatus.isSome = true

/-- Post-`ExitProcess` machine state produced from thunk entry `s5`. -/
private abbrev exitFinalState (c : StubCtx) (rdi : BitVec 64) (s5 : MachState) : MachState :=
  { s5.setReg .rax
      (BitVec.ofNat 64 (exitEvent c
            rdi).answer.result) with
    mem := s5.mem, world := c.call.state.world ++ [exitEvent c rdi]
    exitStatus := some (rdi.toNat % 256) }

/-- Preconditions for stepping `kernel32Call` on `"ExitProcess"` from thunk entry `s5`. This is
proof-only evidence. -/
private structure ExitK32Ready (c : StubCtx) (rdi : BitVec 64) (s4 s5 : MachState) : Prop where
  /-- thunk-entry witness from `call ExitProcess` -/
  thunk : CallThunkOut c 4 "ExitProcess" 40 s4 s5
  /-- memory frame from entry to `s5` -/
  mem : MemFrame c.model c.call.state s5 c.frameSpan
  /-- `rcx` holds the exit code `rdi` -/
  rcx : s5.regs .rcx = some rdi
  /-- `world` matches entry -/
  world : s5.world = c.call.state.world

/-- Evaluates `kernel32Call` on `"ExitProcess"` from thunk entry `s5`. -/
private theorem exit_k32_step {c : StubCtx} {rdi : BitVec 64} {s4 s5 : MachState}
    (r : ExitK32Ready c rdi s4 s5) : c.step s5 = some (exitFinalState c rdi s5) := by
  have hmin := c.minAddr
  have halign := c.aligned
  have h48 : (c.rsp0 - 48).toNat = c.rsp0.toNat - 48 := sub_toNat c.rsp0 48 (by omega)
  have hrsp5 : s5.regs .rsp = some (c.rsp0 - 48) := by simpa using r.thunk.rspEq
  rw [r.thunk.stepKernel]
  have hp5 :
    SyscallSpec.linux.perform c.env.oracle c.call.state.world s5.mem [60#64, rdi] =
      some
        ⟨[BitVec.ofNat 64 (exitEvent c rdi).answer.result], s5.mem,
          c.call.state.world ++ [exitEvent c rdi]⟩ := by
    simp [SyscallSpec.perform, SyscallSpec.linux, linuxBufferSlots, keepWords, World.callExtern,
      SyscallBuffers.accessible, SyscallBuffers.addrArgs, SyscallBuffers.writes, exitEvent]
  have hw5 : s5.mem.writable ((c.rsp0 - 48).toNat + 8) 32 = true := by
    rw [h48]
    exact c.writable_of r.mem.regions (by omega) (by omega)
  have hmod : (c.rsp0 - 48).toNat % 16 = 8 := by
    rw [h48]
    omega
  have hm :
    (syscallArgRegs.take 1).mapM
        (fun reg => if reg = .rax then some 60#64 else (syscallArgRegs.zip [rdi]).lookup reg) =
      some [rdi] := by
    simp [syscallArgRegs]
  simp only [kernel32Call, bind, pure, hrsp5, hmod, hw5, r.thunk.popEq, r.rcx, systemCall,
    linuxSyscall, c.syscalls, r.world, linuxSyscallArity, linuxBufferSlots, Option.map_some,
    linuxSyscallExits, show (60#64).toNat = 60 from rfl, hm, hp5, List.head?, Option.bind_some,
    ne_eq, not_true_eq_false, decide_false, Bool.not_true, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte]
  simp [SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.definedIn, setReg, exitFinalState]

/-- Runs `__mp_exit` from instruction 0 through the `ExitProcess` kernel32 thunk. -/
private theorem exit_run {c : StubCtx} {rdi rbp0 : BitVec 64} (at0 : AtPc c 0 c.call.state)
    (hinstrs : c.instrs = exitInstrs) (hregs : ExitEntryRegs c rdi rbp0) :
    ∃ final, ExitDone c rdi final := by
  have hmin := c.minAddr
  let fp : Footprint Reg := ⟨fun r => r = .rsp ∨ r = .rbp ∨ r = .rcx, c.frameSpan, fun _ => False⟩
  let seg : List Instr := exitInstrs.take 4
  have hslice : ∀ k < seg.length, c.instrs[0 + k]? = seg[k]? := fun k hk => by
    rw [hinstrs]
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
      simp [seg, exitInstrs] at hk
      omega
    rcases this with rfl | rfl | rfl | rfl <;> rfl
  have hfits : stubBlockFits c.rsp0 fp 0 seg := by
    simp only [seg, exitInstrs, List.take, stubBlockFits, stubInstrFits, fp, StubCtx.frameSpan,
      InSpan]
    refine ⟨⟨by simp, fun _ _ => by omega⟩, by simp, by simp, by simp, trivial⟩
  have hexec :
    simExec c.rsp0 0 seg c.call.state =
      some
        (((((c.call.state.setReg .rsp (c.rsp0 - 8)).stored 8 (c.rsp0.toNat - 8) rbp0).setReg .rbp
                  (c.rsp0 - 8)).setReg
              .rsp (c.rsp0 - 40)).setReg
          .rcx rdi) := by
    simp [seg, exitInstrs, simExec, simStep, stubNextSpOff, setReg_regs, hregs.rdiEq, hregs.rbpEq]
  obtain ⟨s4, out4⟩ :=
    simExec_sound ⟨c, fp, 0, 0, seg, c.call.state, c.call.state⟩
      ⟨at0, Nat.zero_le _, by simpa [BitVec.sub_zero] using hregs.rspEq, ⟨rfl, rfl, rfl⟩, hslice,
        hfits⟩
      hexec
  dsimp only [fp] at out4
  obtain ⟨s5, c5⟩ :=
    step_callThunk (off := 40) out4.atPc
      ⟨by
        rw [hinstrs]
        rfl, out4.rsp, by decide⟩
  have hmem05 : MemFrame c.model c.call.state s5 c.frameSpan :=
    (out4.pure.mem.weaken fun _ h => h).trans (c5.pure.mem.weakenSpan (by omega) (by omega))
  have hrsp5 : s5.regs .rsp = some (c.rsp0 - 48) := by simpa using c5.rspEq
  have hrcx5 : s5.regs .rcx = some rdi :=
    (c5.pure.regs .rcx (by simp)).trans (by simp [out4.equiv.1, setReg_regs])
  have hwin6 := exit_k32_step ⟨c5, hmem05, hrcx5, c5.pure.world.trans out4.pure.world⟩
  exact
    ⟨exitFinalState c rdi s5,
      (out4.pure.run.trans c5.pure.run).trans
        (BoundedRun.single (c.spIn_sub (k := 48) (by decide) hrsp5) hwin6
          (c.spIn_sub (k := 48) (by decide) (by simp [setReg, hrsp5]))),
      rfl, ⟨hmem05.regions, hmem05.bytes, hmem05.undef⟩, by simp⟩

/-- `__mp_exit` satisfies `RuntimeCall.Realised` when `call.number = 60`. -/
private theorem exit_realises {call : RuntimeCall} {cEntries : List CEntry} (entered : call.Entered)
    (hnoC :
      ∀ sym addr,
        call.placement.symbolAddr sym = some addr →
          cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none)
    (hnum : call.number = 60) :
    ∃ out : RuntimeCall.RealisedOut,
      windowsRun (withC call.env cEntries) call.loaded out.steps call.state = some out.final ∧
        RuntimeCall.Realised
          ⟨call.number, withC call.env cEntries, call.loaded, call.placement, call.state⟩ out.steps
          out.final out.outcome out.event := by
  obtain ⟨⟨eb, rfl, rfl⟩⟩ := EntryBundle.ofReq entered hnoC
  have hinstrs : eb.ctx.instrs = exitInstrs := by
    rcases eb.instrsSpec with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hi⟩ <;>
      first
      | omega
      | exact hi
  obtain ⟨rdi, hrdi⟩ := Option.isSome_iff_exists.mp entered.args.rdiSome
  obtain ⟨rbp0, hrbp0⟩ := Option.isSome_iff_exists.mp (entered.saved .rbp (by simp))
  obtain ⟨final, hdone⟩ := exit_run eb.at0 hinstrs ⟨eb.rspEq, hrdi, hrbp0⟩
  let ev : Event := exitEvent eb.ctx rdi
  have hrG : ((eb.ctx.call.state.regs .rsp).getD 0).toNat = eb.ctx.rsp0.toNat := by simp [eb.rspEq]
  let res : RuntimeCall.RealisedOut :=
    ⟨6, final,
      ⟨[BitVec.ofNat 64 ev.answer.result], eb.ctx.call.state.mem, eb.ctx.call.state.world ++ [ev]⟩,
      ev⟩
  refine
    ⟨res, by
      rw [windowsRun_eq_runSteps]
      exact hdone.run.ran, show 6 ≤ 30 by decide, fun k mid hk hr' => by
      rw [hrG]
      rw [windowsRun_eq_runSteps] at hr'
      exact hdone.run.safeAt k mid hk hr', by
      rw [hnum, show (eb.ctx.call.state.regs .rdi).getD 0 = rdi by simp [hrdi]]
      simp [res, ev, exitEvent, StubCtx.env, withC, SyscallSpec.perform, SyscallSpec.linux,
        linuxBufferSlots, keepWords, World.callExtern, SyscallBuffers.accessible,
        SyscallBuffers.addrArgs, SyscallBuffers.writes],
      rfl, hdone.world, by simp [res, ev, hnum], hdone.mem.regions, fun a ha => by
      rw [hrG] at ha
      exact
        hdone.mem.bytes a
          (by
            simp only [StubCtx.frameSpan, InSpan]
            omega),
      fun a ha => by
      rw [hrG] at ha
      simpa [res, hnum] using
        hdone.mem.undef a
          (by
            simp only [StubCtx.frameSpan, InSpan]
            omega),
      fun hne => absurd hnum hne, by simp [res, hnum, hdone.exited]⟩

/-! ## Symbolic `transferInstrs` proof -/

/-- Bundled setup for a `__mp_read` or `__mp_write` runtime stub call. This is a mix: the stub
context, call parameters, and saved register values are data, and the remaining fields are
proofs. -/
private structure TransferCtx where
  /-- fixed stub execution context -/
  ctx : StubCtx
  /-- kernel32 function name, `"ReadFile"` or `"WriteFile"` -/
  fnName : String
  /-- stream descriptor index from `rdi` -/
  fd : BitVec 64
  /-- buffer address from `rsi` -/
  buf : BitVec 64
  /-- transfer length from `rdx` -/
  len : BitVec 64
  /-- entry `rbp` value -/
  rbp0 : BitVec 64
  /-- entry `rbx` value -/
  rbx0 : BitVec 64
  /-- entry `r12` value -/
  r120 : BitVec 64
  /-- return address at `[rsp0]` -/
  retAddr : BitVec 64
  /-- Win32 standard handle word for stream `fd` -/
  handleWord : BitVec 64
  /-- `ctx.call.number` and `fnName` match `0/"ReadFile"` or `1/"WriteFile"` -/
  fnMatches :
    (ctx.call.number = 0 ∧ fnName = "ReadFile") ∨ (ctx.call.number = 1 ∧ fnName = "WriteFile")
  /-- `ctx.instrs` equals `transferInstrs fnName` -/
  instrsEq : ctx.instrs = transferInstrs fnName
  /-- live invariants at instruction 0 -/
  at0 : AtPc ctx 0 ctx.call.state
  /-- entry `rsp` equals `ctx.rsp0` -/
  rspEq : ctx.call.state.regs .rsp = some ctx.rsp0
  /-- `ctx.rsp0 + 8` does not wrap 64-bit addresses -/
  maxAddr : ctx.rsp0.toNat + 8 < 2 ^ 64
  /-- entry `[rsp0]` holds `retAddr` -/
  retLoaded : ctx.call.state.loadAt 8 ctx.rsp0.toNat = some (some retAddr)
  /-- entry `rdi` holds `fd` -/
  fdEq : ctx.call.state.regs .rdi = some fd
  /-- `fd` is one of the three standard streams -/
  fdLt : fd.toNat < 3
  /-- entry `rsi` holds `buf` -/
  bufEq : ctx.call.state.regs .rsi = some buf
  /-- entry `rdx` holds `len` -/
  lenEq : ctx.call.state.regs .rdx = some len
  /-- `len` fits in a 32-bit Win32 byte count -/
  lenLt : len.toNat < 2 ^ 32
  /-- buffer is writable when `ctx.call.number = 0` -/
  readWritable : ctx.call.number = 0 → ctx.call.state.mem.writable buf.toNat len.toNat = true
  /-- buffer is readable and defined when `ctx.call.number = 1` -/
  writeReadable :
    ctx.call.number = 1 →
      ctx.call.state.mem.readable buf.toNat len.toNat = true ∧
        !ctx.call.state.anyUndef buf.toNat len.toNat
  /-- buffer is empty or disjoint from `[rsp0 - 128, rsp0 + 8)` -/
  bufDisjoint :
    len.toNat = 0 ∨ buf.toNat + len.toNat ≤ ctx.rsp0.toNat - 128 ∨ ctx.rsp0.toNat + 8 ≤ buf.toNat
  /-- entry `rbp` holds `rbp0` -/
  rbpEq : ctx.call.state.regs .rbp = some rbp0
  /-- entry `rbx` holds `rbx0` -/
  rbxEq : ctx.call.state.regs .rbx = some rbx0
  /-- entry `r12` holds `r120` -/
  r12Eq : ctx.call.state.regs .r12 = some r120
  /-- `stdHandles[fd]` equals `handleWord` -/
  handleAt : ctx.call.loaded.stdHandles[fd.toNat]? = some handleWord.toNat
  /-- reverse lookup of `handleWord` in `stdHandles` yields `fd` -/
  handleIdx : ctx.call.loaded.stdHandles.idxOf? handleWord.toNat = some fd.toNat

/-- Instruction `k` of `t.ctx.instrs` matches `transferInstrs t.fnName`. -/
private theorem TransferCtx.instrAt (t : TransferCtx) (k : Nat) {i : Instr}
    (h : (transferInstrs t.fnName)[k]? = some i) : t.ctx.instrs[k]? = some i := by
  rw [t.instrsEq]
  exact h

/-- A slice `(transferInstrs t.fnName).drop pc |>.take n` sits verbatim in `t.ctx.instrs` at `pc`. -/
private theorem TransferCtx.sliceAt (t : TransferCtx) (pc n : Nat) :
    ∀ k < (((transferInstrs t.fnName).drop pc).take n).length,
      t.ctx.instrs[pc + k]? = (((transferInstrs t.fnName).drop pc).take n)[k]? := by
  intro k hk
  have hlt : k < n := by
    simp only [List.length_take] at hk
    omega
  rw [t.instrsEq, List.getElem?_take_of_lt hlt, List.getElem?_drop]

/-- Post-transfer state outside the runtime stack frame updates memory to `m` and clears
undefinedness on `[buf, buf + len)` when `n = 0`. -/
private def tTgt (b : MachState) (m : Memory) (n : Nat) (buf len : BitVec 64) : MachState :=
  { b with
    mem := m
    undef := fun a =>
      if n = 0 ∧ buf.toNat ≤ a ∧ a < buf.toNat + len.toNat then false else b.undef a }

/-- Witness data returned by a transfer syscall or I/O kernel32 call. This is data. -/
private structure TransferCallRes where
  /-- Linux system call outcome -/
  outcome : CallOutcome 64
  /-- external event appended to the world -/
  event : Event
  /-- post-call machine state -/
  state : MachState

/-- Outcome of executing `systemCall` for `read` or `write` at `s17` and matching it to
`SyscallSpec.linux.perform` at `t.ctx.call.state`. This is proof-only evidence. -/
private structure TransferSysOut (t : TransferCtx) (s17 : MachState) (res : TransferCallRes) :
    Prop where
  /-- `SyscallSpec.linux.perform` at entry yields `res.outcome` -/
  perform :
    SyscallSpec.linux.perform t.ctx.env.oracle t.ctx.call.state.world t.ctx.call.state.mem
        [BitVec.ofNat 64 t.ctx.call.number, t.fd, t.buf, t.len] =
      some res.outcome
  /-- `systemCall` at `s17` yields `res.state` -/
  sysEq : systemCall t.ctx.env s17 t.ctx.call.number [t.fd, t.buf, t.len] = some res.state
  /-- `res.outcome.world` appends `[res.event]` to entry world -/
  worldOut : res.outcome.world = t.ctx.call.state.world ++ [res.event]
  /-- `res.state.world` equals `res.outcome.world` -/
  worldCalled : res.state.world = res.outcome.world
  /-- `res.event` is a syscall event for `t.ctx.call.number` -/
  evName : res.event.call.name = .syscall t.ctx.call.number
  /-- `rax` holds the syscall result word -/
  raxEq : res.state.regs .rax = some (BitVec.ofNat 64 res.event.answer.result)
  /-- every register other than `rax` is preserved -/
  otherRegs : ∀ r, r ≠ .rax → res.state.regs r = s17.regs r
  /-- the machine remains running -/
  exitNone : res.state.exitStatus = none
  /-- outside `[rsp0 - 128, rsp0)`, `res.state` matches `tTgt` -/
  keptTgt :
    MemFrame t.ctx.model (tTgt t.ctx.call.state res.outcome.mem t.ctx.call.number t.buf t.len)
      res.state t.ctx.frameSpan
  /-- memory and undefinedness outside `[buf, buf + len)` match `s17` -/
  bufFrame : MemFrame t.ctx.model s17 res.state (InSpan t.buf.toNat (t.buf.toNat + t.len.toNat))

/-- Evaluates `linuxSyscall` for `read` or `write` under `systemCall`'s register map. -/
private theorem sysCall_rw (t : TransferCtx) {s17 : MachState} {res : BitVec 64} {mem : Memory}
    {world : World}
    (hperf :
      SyscallSpec.linux.perform t.ctx.env.oracle s17.world s17.mem
          [BitVec.ofNat 64 t.ctx.call.number, t.fd, t.buf, t.len] =
        some ⟨[res], mem, world⟩) :
    linuxSyscall t.ctx.env.syscalls t.ctx.env.oracle s17.world s17.mem
        (fun r =>
          if r = .rax then some (BitVec.ofNat 64 t.ctx.call.number)
          else (syscallArgRegs.zip [t.fd, t.buf, t.len]).lookup r) =
      some
        ⟨res, mem, world, none, [t.fd.toNat, t.buf.toNat, t.len.toNat],
          SyscallSpec.linux.buffers t.ctx.call.number [t.fd.toNat, t.buf.toNat, t.len.toNat]⟩ := by
  have hm :
    (syscallArgRegs.take 3).mapM
        (fun r =>
          if r = .rax then some (BitVec.ofNat 64 t.ctx.call.number)
          else (syscallArgRegs.zip [t.fd, t.buf, t.len]).lookup r) =
      some [t.fd, t.buf, t.len] := by
    simp [syscallArgRegs, List.lookup, (by decide : (Reg.rsi == Reg.rdi) = false),
      (by decide : (Reg.rdx == Reg.rdi) = false), (by decide : (Reg.rdx == Reg.rsi) = false)]
  rw [t.ctx.syscalls]
  rcases t.fnMatches with ⟨h0, _⟩ | ⟨h1, _⟩
  · rw [h0] at hm hperf ⊢
    simp [linuxSyscall, show (BitVec.ofNat 64 0).toNat = 0 from rfl, linuxSyscallArity,
      linuxBufferSlots, linuxSyscallExits, hm, hperf]
  · rw [h1] at hm hperf ⊢
    simp [linuxSyscall, show (BitVec.ofNat 64 1).toNat = 1 from rfl, linuxSyscallArity,
      linuxBufferSlots, linuxSyscallExits, hm, hperf]

/-- When `write` runs at `s17`, `[buf, buf + len)` matches entry bytes and is all-defined. -/
private theorem write_bufAgree (t : TransferCtx) {s17 : MachState}
    (hf : MemFrame t.ctx.model t.ctx.call.state s17 t.ctx.frameSpan)
    (huB : (!t.ctx.call.state.anyUndef t.buf.toNat t.len.toNat) = true) :
    s17.mem.readBytes t.buf.toNat t.len.toNat =
        t.ctx.call.state.mem.readBytes t.buf.toNat t.len.toNat ∧
      s17.anyUndef t.buf.toNat t.len.toNat = false := by
  rcases t.bufDisjoint with hz | ha
  · simp [Memory.readBytes, MachState.anyUndef, hz]
  · have hap : ∀ i, i < t.len.toNat → ¬t.ctx.frameSpan (t.buf.toNat + i) := fun _ _ hf' => by
      simp only [StubCtx.frameSpan, InSpan] at hf'
      omega
    refine ⟨hf.readBytes_apart hap, ?_⟩
    have heq :
      s17.anyUndef t.buf.toNat t.len.toNat = t.ctx.call.state.anyUndef t.buf.toNat t.len.toNat :=
      Bool.eq_iff_iff.mpr <| by
        simp only [MachState.anyUndef, List.any_eq_true, List.mem_range]
        exact
          exists_congr fun i =>
            and_congr_right fun hi => by
              have hu := hf.undef (t.buf.toNat + i) (hap i hi)
              dsimp only at hu
              rw [hu]
    rw [heq]
    simpa using huB

/-- `systemCall` for `read` at `s17` matches `SyscallSpec.linux.perform` on `t.ctx.call.state`. -/
private theorem transfer_systemCall_read (t : TransferCtx) {s17 : MachState}
    (hwld : s17.world = t.ctx.call.state.world)
    (hmem : MemFrame t.ctx.model t.ctx.call.state s17 t.ctx.frameSpan)
    (h0 : t.ctx.call.number = 0) : ∃ res : TransferCallRes, TransferSysOut t s17 res := by
  have hwB := t.readWritable h0
  let e0 : Event :=
    ⟨⟨.syscall 0, [t.fd.toNat, t.len.toNat], []⟩,
      t.ctx.env.oracle t.ctx.call.state.world ⟨.syscall 0, [t.fd.toNat, t.len.toNat], []⟩⟩
  let s0 : MachState :=
    { s17.setReg .rax
        (BitVec.ofNat 64
          e0.answer.result) with
      mem := s17.mem.writeBytes t.buf.toNat (e0.answer.bytesOut.take t.len.toNat)
      world := t.ctx.call.state.world ++ [e0], exitStatus := none
      undef := (s17.markBytes t.buf.toNat t.len.toNat false).undef }
  have hperf (m : Memory) (hm : m.writable t.buf.toNat t.len.toNat = true) :
    SyscallSpec.linux.perform t.ctx.env.oracle t.ctx.call.state.world m [0#64, t.fd, t.buf, t.len] =
      some
        ⟨[BitVec.ofNat 64 e0.answer.result],
          m.writeBytes t.buf.toNat (e0.answer.bytesOut.take t.len.toNat),
          t.ctx.call.state.world ++ [e0]⟩ := by
    simp [SyscallSpec.perform, SyscallSpec.linux, linuxBufferSlots, Buffer.ofSlot, keepWords,
      SyscallBuffers.accessible, SyscallBuffers.addrArgs, SyscallBuffers.writes, Buffer.addr, hm,
      World.callExtern, e0]
  have hl :=
    sysCall_rw t (s17 := s17)
      (by
        rw [h0, hwld]
        exact hperf s17.mem (hmem.writable hwB))
  refine
    ⟨⟨⟨[BitVec.ofNat 64 e0.answer.result],
          t.ctx.call.state.mem.writeBytes t.buf.toNat (e0.answer.bytesOut.take t.len.toNat),
          t.ctx.call.state.world ++ [e0]⟩,
        e0, s0⟩,
      by
      rw [h0]
      exact hperf t.ctx.call.state.mem hwB, by
      rw [h0] at hl ⊢
      simp [systemCall, hl, SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.definedIn,
        Buffer.ofSlot, Buffer.addr, setReg, markBytes, s0],
      rfl, rfl, by rw [h0], by simp [s0, setReg], fun _ h => by simp [s0, setReg, h], rfl, by
      rw [h0]
      exact
        ⟨hmem.regions, fun a ha => by
          simp only [s0, tTgt, Memory.writeBytes, List.length_take, List.getD_eq_getElem?_getD]
          split <;>
            first
            | rfl
            | exact hmem.bytes a ha,
          fun a ha => by
          have hu := hmem.undef a ha
          dsimp only at hu
          simp only [s0, markBytes, tTgt, true_and]
          by_cases h : t.buf.toNat ≤ a ∧ a < t.buf.toNat + t.len.toNat <;> simp [h, hu]⟩,
      ⟨rfl, fun a hap => by
        simp only [s0, Memory.writeBytes]
        split
        · rename_i h
          have := Nat.min_le_left e0.answer.bytesOut.length t.len.toNat
          simp only [List.length_take] at h
          exact absurd ⟨h.1, by omega⟩ hap
        · rfl, fun a hap => by
        simp only [s0, markBytes]
        rw [ite_eq_right hap]⟩⟩

/-- `systemCall` for `write` at `s17` matches `SyscallSpec.linux.perform` on `t.ctx.call.state`. -/
private theorem transfer_systemCall_write (t : TransferCtx) {s17 : MachState}
    (hwld : s17.world = t.ctx.call.state.world)
    (hmem : MemFrame t.ctx.model t.ctx.call.state s17 t.ctx.frameSpan)
    (h1 : t.ctx.call.number = 1) : ∃ res : TransferCallRes, TransferSysOut t s17 res := by
  obtain ⟨hrB, huB⟩ := t.writeReadable h1
  have hbufAgree := write_bufAgree t hmem huB
  let c1 : ExternCall :=
    ⟨.syscall 1, [t.fd.toNat, t.len.toNat], t.ctx.call.state.mem.readBytes t.buf.toNat t.len.toNat⟩
  let e1 : Event := ⟨c1, t.ctx.env.oracle t.ctx.call.state.world c1⟩
  let s1 : MachState :=
    { s17.setReg .rax (BitVec.ofNat 64 e1.answer.result) with
      world := t.ctx.call.state.world ++ [e1], exitStatus := none }
  have hperf (m : Memory) (hrm : m.readable t.buf.toNat t.len.toNat = true)
    (hrbm :
      m.readBytes t.buf.toNat t.len.toNat =
        t.ctx.call.state.mem.readBytes t.buf.toNat t.len.toNat) :
    SyscallSpec.linux.perform t.ctx.env.oracle t.ctx.call.state.world m [1#64, t.fd, t.buf, t.len] =
      some ⟨[BitVec.ofNat 64 e1.answer.result], m, t.ctx.call.state.world ++ [e1]⟩ := by
    simp [SyscallSpec.perform, SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.accessible,
      SyscallBuffers.addrArgs, SyscallBuffers.writes, Buffer.ofSlot, Buffer.addr, keepWords, hrm,
      hrbm, World.callExtern, c1, e1]
  have hl :=
    sysCall_rw t (s17 := s17)
      (by
        rw [h1, hwld]
        exact hperf s17.mem (hmem.readable hrB) hbufAgree.1)
  exact
    ⟨⟨⟨[BitVec.ofNat 64 e1.answer.result], t.ctx.call.state.mem, t.ctx.call.state.world ++ [e1]⟩,
        e1, s1⟩,
      by
      rw [h1]
      exact hperf t.ctx.call.state.mem hrB rfl, by
      rw [h1] at hl ⊢
      simp [systemCall, hl, SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.definedIn,
        Buffer.ofSlot, Buffer.addr, hbufAgree.2, setReg, s1],
      rfl, rfl, by rw [h1], by simp [s1, setReg], fun _ h => by simp [s1, setReg, h], rfl,
      ⟨hmem.regions, hmem.bytes, fun a ha => by simpa [s1, setReg, tTgt, h1] using hmem.undef a ha⟩,
      ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-- Footprint of the 9-instruction prologue of `transferInstrs`. -/
private abbrev prologueFp (c : StubCtx) : Footprint Reg :=
  ⟨fun r => r = .rsp ∨ r = .rbp ∨ r = .rbx ∨ r = .r12 ∨ r = .rcx,
    InSpan (c.rsp0.toNat - 24) c.rsp0.toNat, fun _ => False⟩

/-- Postcondition of the 9-instruction prologue of `transferInstrs`. This is proof-only
evidence. -/
private structure ProloguePost (t : TransferCtx) (s9 : MachState) : Prop where
  /-- live invariants at instruction 9 -/
  at9 : AtPc t.ctx 9 s9
  /-- `rsp` holds `rsp0 - 72` -/
  rspEq : s9.regs .rsp = some (t.ctx.rsp0 - 72)
  /-- `rbx` holds `buf` -/
  rbxEq : s9.regs .rbx = some t.buf
  /-- `r12` holds `len` -/
  r12Eq : s9.regs .r12 = some t.len
  /-- `rcx` holds `(-10) - fd` -/
  rcxEq : s9.regs .rcx = some (BitVec.ofNat 64 (2 ^ 64 - 10) - t.fd)
  /-- saved `rbp` reads back from `rsp0 - 8` -/
  savedRbp : s9.loadAt 8 (t.ctx.rsp0.toNat - 8) = some (some t.rbp0)
  /-- saved `rbx` reads back from `rsp0 - 16` -/
  savedRbx : s9.loadAt 8 (t.ctx.rsp0.toNat - 16) = some (some t.rbx0)
  /-- saved `r12` reads back from `rsp0 - 24` -/
  savedR12 : s9.loadAt 8 (t.ctx.rsp0.toNat - 24) = some (some t.r120)

/-- Symbolic state after the three callee-saved pushes in the prologue of `transferInstrs`. -/
private abbrev prologuePushed (t : TransferCtx) : MachState :=
  ((((((t.ctx.call.state.setReg .rsp (t.ctx.rsp0 - 8)).stored 8 (t.ctx.rsp0.toNat - 8)
                        t.rbp0).setReg
                    .rbp (t.ctx.rsp0 - 8)).setReg
                .rsp (t.ctx.rsp0 - 16)).stored
            8 (t.ctx.rsp0.toNat - 16) t.rbx0).setReg
        .rsp (t.ctx.rsp0 - 24)).stored
    8 (t.ctx.rsp0.toNat - 24) t.r120

/-- Runs instructions 0..8 of `transferInstrs` symbolically via `simExec_sound`. -/
private theorem transfer_prologue (t : TransferCtx) :
    ∃ s9, PureRun t.ctx.model (prologueFp t.ctx) 9 t.ctx.call.state s9 ∧ ProloguePost t s9 := by
  have hmin := t.ctx.minAddr
  let seg := ((transferInstrs t.fnName).drop 0).take 9
  have hfits : stubBlockFits t.ctx.rsp0 (prologueFp t.ctx) 0 seg := by
    simp only [seg, transferInstrs, List.drop, List.take, stubBlockFits, stubInstrFits,
      stubNextSpOff, prologueFp, InSpan]
    refine
      ⟨⟨by simp, fun a ha => by omega⟩, by simp, ⟨by simp, fun a ha => by omega⟩,
        ⟨by simp, fun a ha => by omega⟩, by simp, by simp, by simp, by simp, by simp, trivial⟩
  let sSym :=
    (((((prologuePushed t).setReg .rsp (t.ctx.rsp0 - 72)).setReg .rbx t.buf).setReg .r12
              t.len).setReg
          .rcx (BitVec.ofNat 64 (2 ^ 64 - 10))).setReg
      .rcx (BitVec.ofNat 64 (2 ^ 64 - 10) - t.fd)
  have hexec : simExec t.ctx.rsp0 0 seg t.ctx.call.state = some sSym := by
    simp [seg, transferInstrs, simExec, simStep, stubNextSpOff, prologuePushed, sSym, setReg_regs,
      t.rbpEq, t.rbxEq, t.r12Eq, t.fdEq, t.bufEq, t.lenEq]
  obtain ⟨s9, out⟩ :=
    simExec_sound ⟨t.ctx, prologueFp t.ctx, 0, 0, seg, t.ctx.call.state, t.ctx.call.state⟩
      ⟨t.at0, Nat.zero_le _, by simpa [BitVec.sub_zero] using t.rspEq, ⟨rfl, rfl, rfl⟩,
        t.sliceAt 0 9, hfits⟩
      hexec
  have hw (k : Nat) (hk : k ≤ 128) (h8 : 8 ≤ k) :
    t.ctx.call.state.mem.writable (t.ctx.rsp0.toNat - k) 8 = true :=
    t.ctx.writable_of rfl (by omega) (by omega)
  have hld (a : Nat) : s9.loadAt 8 a = (prologuePushed t).loadAt 8 a := by
    rw [out.equiv.loadAt]
    simp only [sSym, loadAt_setReg]
  refine
    ⟨s9, out.pure, out.atPc, by simp [out.equiv.1, sSym, setReg_regs], by
      simp [out.equiv.1, sSym, setReg_regs], by simp [out.equiv.1, sSym, setReg_regs], by
      simp [out.equiv.1, sSym, setReg_regs], ?_, ?_, ?_⟩
  · rw [hld]
    dsimp only [prologuePushed]
    rw [loadAt_stored_apart _ (.inr (by omega)), loadAt_setReg,
      loadAt_stored_apart _ (.inr (by omega)), loadAt_setReg, loadAt_setReg]
    exact
      MachState.loadAt_stored_same8 _ t.rbp0
        (by
          simp only [writable_setReg]
          exact hw 8 (by decide) (by decide))
  · rw [hld]
    dsimp only [prologuePushed]
    rw [loadAt_stored_apart _ (.inr (by omega)), loadAt_setReg]
    exact
      MachState.loadAt_stored_same8 _ t.rbx0
        (by
          simp only [writable_stored, writable_setReg]
          exact hw 16 (by decide) (by decide))
  · rw [hld]
    exact
      MachState.loadAt_stored_same8 _ t.r120
        (by
          simp only [writable_stored, writable_setReg]
          exact hw 24 (by decide) (by decide))

/-- Footprint of instructions 9..15, calling `GetStdHandle` and preparing all 5 transfer arguments. -/
private abbrev argsFp (c : StubCtx) : Footprint Reg :=
  ⟨fun r => r ∈ win64Volatile ∨ r = .rax ∨ r = .rsp, InSpan (c.rsp0.toNat - 80) (c.rsp0.toNat - 32),
    c.shadowSpan⟩

/-- Postcondition of instructions 9..15 after calling `GetStdHandle` and setting up arguments. This
is proof-only evidence. -/
private structure ArgsPost (t : TransferCtx) (s16 : MachState) : Prop where
  /-- live invariants at instruction 16 -/
  at16 : AtPc t.ctx 16 s16
  /-- `rsp` holds `rsp0 - 72` -/
  rspEq : s16.regs .rsp = some (t.ctx.rsp0 - 72)
  /-- `rcx` holds `handleWord` -/
  rcxEq : s16.regs .rcx = some t.handleWord
  /-- `rdx` holds `buf` -/
  rdxEq : s16.regs .rdx = some t.buf
  /-- `r8` holds `len` -/
  r8Eq : s16.regs .r8 = some t.len
  /-- `r9` holds the byte-count slot address `rsp0 - 32` -/
  r9Eq : s16.regs .r9 = some (BitVec.ofNat 64 (t.ctx.rsp0.toNat - 32))
  /-- fifth stack argument `lpOverlapped` at `rsp0 - 40` is zero -/
  savedZero : s16.loadAt 8 (t.ctx.rsp0.toNat - 40) = some (some 0)

/-- Outcome of executing instruction 9, `call GetStdHandle`, in 2 Windows steps. This is proof-only
evidence. -/
private structure GetStdOut (t : TransferCtx) (s9 s11 : MachState) : Prop where
  /-- 2-step pure run under `argsFp` -/
  pure : PureRun t.ctx.model (argsFp t.ctx) 2 s9 s11
  /-- live invariants at instruction 10 -/
  at10 : AtPc t.ctx 10 s11
  /-- `rax` holds the resolved Win32 standard handle -/
  raxEq : s11.regs .rax = some t.handleWord
  /-- `rsp` returns to `rsp0 - 72` -/
  rspEq : s11.regs .rsp = some (t.ctx.rsp0 - 72)

/-- Executes instruction 9, `call GetStdHandle`, in 2 Windows steps under `argsFp`. -/
private theorem transfer_call_getStd (t : TransferCtx) {s9 : MachState} (p9 : ProloguePost t s9) :
    ∃ s11, GetStdOut t s9 s11 := by
  have hmin := t.ctx.minAddr
  have halign := t.ctx.aligned
  have h80 : (t.ctx.rsp0 - 80).toNat = t.ctx.rsp0.toNat - 80 := sub_toNat t.ctx.rsp0 80 (by omega)
  obtain ⟨s10, c10⟩ := step_callThunk (off := 72) p9.at9 ⟨t.instrAt 9 rfl, p9.rspEq, by decide⟩
  let s11 := callS s10 t.handleWord (t.ctx.rsp0 - 72) (t.ctx.pcAddr 10) (t.ctx.rsp0 - 80).toNat
  have hrsp10 : s10.regs .rsp = some (t.ctx.rsp0 - 80) := by simpa using c10.rspEq
  have hwSh : s10.mem.writable ((t.ctx.rsp0 - 80).toNat + 8) 32 = true := by
    rw [h80]
    exact t.ctx.writable_of (c10.pure.mem.regions.trans p9.at9.regions) (by omega) (by omega)
  have hguard :
    (decide ((t.ctx.rsp0 - 80).toNat % 16 ≠ 8) ||
        !s10.mem.writable ((t.ctx.rsp0 - 80).toNat + 8) 32) =
      false := by
    rw [hwSh, h80]
    simp [show (t.ctx.rsp0.toNat - 80) % 16 = 8 by omega]
  have hwin11 : t.ctx.step s10 = some s11 := by
    rw [c10.stepKernel]
    have hrcx10 : s10.regs .rcx = some (BitVec.ofNat 64 (2 ^ 64 - 10) - t.fd) :=
      (c10.pure.regs .rcx (by simp)).trans p9.rcxEq
    have hnextRsp : t.ctx.rsp0 - 80 + 8 = t.ctx.rsp0 - 72 := by
      simpa using bv_sub_add t.ctx.rsp0 80 8 (by omega) (by omega)
    have hhw : BitVec.ofNat 64 t.handleWord.toNat = t.handleWord := by simp
    unfold kernel32Call
    simp only [bind, pure, hrsp10, Option.bind_some]
    rw [hguard]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [c10.popEq, Option.bind_some, Option.bind_some, hrcx10, Option.bind_some,
      stdStream_sub_ten t.fdLt, Option.bind_some, t.handleAt, Option.bind_some, hhw, hnextRsp]
    rfl
  have hrsp11 : s11.regs .rsp = some (t.ctx.rsp0 - 72) := by simp [s11, callS, setReg]
  have hsp11 : t.ctx.spWin s11 := t.ctx.spIn_sub (k := 72) (by decide) hrsp11
  have hmem911 : MemFrame t.ctx.model s9 s11 (argsFp t.ctx).modMem :=
    (c10.pure.mem.weakenSpan (by omega) (by omega)).trans
      ((callS_memFrame t.ctx s10 t.handleWord (t.ctx.rsp0 - 72) (t.ctx.pcAddr 10)
            (t.ctx.rsp0 - 80).toNat).weakenSpan
        (by omega) (by omega))
  refine
    ⟨s11,
      ⟨c10.pure.run.trans
          (BoundedRun.single (t.ctx.spIn_sub (k := 80) (by decide) hrsp10) hwin11 hsp11),
        fun r hr =>
        (callS_regs hr).trans
          (c10.pure.regs r
            (by
              simp at hr
              exact hr.2.2)),
        hmem911, fun a ha hdef =>
        markBytes_undef_out
          (by
            simp only [StubCtx.shadowSpan, InSpan] at ha ⊢
            omega)
          (c10.pure.undefPres a (by simp) hdef),
        c10.pure.world, c10.pure.exitStatus⟩,
      ⟨c10.pure.exitStatus.trans p9.at9.running, c10.placed, rfl, hsp11,
        hmem911.regions.trans p9.at9.regions⟩,
      by simp [s11, callS, setReg], hrsp11⟩

/-- Runs instructions 9..15: `call GetStdHandle` followed by symbolic execution of instructions
10..15 via `simExec_sound`. -/
private theorem transfer_getStd_and_args (t : TransferCtx) {s9 : MachState}
    (p9 : ProloguePost t s9) :
    ∃ s16, PureRun t.ctx.model (argsFp t.ctx) 8 s9 s16 ∧ ArgsPost t s16 := by
  have hmin := t.ctx.minAddr
  obtain ⟨s11, g11⟩ := transfer_call_getStd t p9
  let seg := ((transferInstrs t.fnName).drop 10).take 6
  have hrbx11 : s11.regs .rbx = some t.buf :=
    (g11.pure.regs .rbx (by simp [win64Volatile])).trans p9.rbxEq
  have hr1211 : s11.regs .r12 = some t.len :=
    (g11.pure.regs .r12 (by simp [win64Volatile])).trans p9.r12Eq
  have hfits : stubBlockFits t.ctx.rsp0 (argsFp t.ctx) 72 seg := by
    simp only [seg, transferInstrs, List.drop, List.take, stubBlockFits, stubInstrFits,
      stubNextSpOff, argsFp, win64Volatile, InSpan]
    refine ⟨by simp, by simp, by simp, by simp, by simp, fun a ha => by omega, trivial⟩
  let sSym :=
    (((((s11.setReg .rcx t.handleWord).setReg .rdx t.buf).setReg .r8 t.len).setReg .r9
              (BitVec.ofNat 64 (t.ctx.rsp0.toNat - 32))).setReg
          .rax 0).stored
      8 (t.ctx.rsp0.toNat - 40) 0
  have hexec : simExec t.ctx.rsp0 72 seg s11 = some sSym := by
    simp [seg, transferInstrs, simExec, simStep, stubNextSpOff, sSym, setReg_regs, g11.raxEq,
      hrbx11, hr1211]
  obtain ⟨s16, out⟩ :=
    simExec_sound ⟨t.ctx, argsFp t.ctx, 10, 72, seg, s11, s11⟩
      ⟨g11.at10, show 72 ≤ 128 by decide, g11.rspEq, ⟨rfl, rfl, rfl⟩, t.sliceAt 10 6, hfits⟩ hexec
  have hw40 : s11.mem.writable (t.ctx.rsp0.toNat - 40) 8 = true :=
    t.ctx.writable_of g11.at10.regions (by omega) (by omega)
  refine
    ⟨s16, g11.pure.seqSame out.pure, out.atPc, by simp [out.equiv.1, sSym, setReg_regs, g11.rspEq],
      by simp [out.equiv.1, sSym, setReg_regs], by simp [out.equiv.1, sSym, setReg_regs], by
      simp [out.equiv.1, sSym, setReg_regs], by simp [out.equiv.1, sSym, setReg_regs], ?_⟩
  rw [out.equiv.loadAt]
  exact
    MachState.loadAt_stored_same8 _ 0
      (by
        simp only [writable_setReg]
        exact hw40)

/-- Combined prologue and argument-setup runs across instructions 0..15 of `transferInstrs`. This
is proof-only evidence. -/
private structure TransferPrefix (t : TransferCtx) (s9 s16 : MachState) : Prop where
  /-- 9-step pure prologue run -/
  prologue : PureRun t.ctx.model (prologueFp t.ctx) 9 t.ctx.call.state s9
  /-- prologue postcondition at instruction 9 -/
  p9 : ProloguePost t s9
  /-- 8-step pure run for `GetStdHandle` and argument setup -/
  args : PureRun t.ctx.model (argsFp t.ctx) 8 s9 s16

/-- Outcome of executing instruction 16, `call ReadFile` or `call WriteFile`, in 2 Windows steps.
This is proof-only evidence. -/
private structure IoOut (t : TransferCtx) (s16 : MachState) (res : TransferCallRes) : Prop where
  /-- 2-step bounded run keeping `rsp` in window -/
  run : BoundedRun t.ctx.model 2 s16 res.state
  /-- live state at instruction 17 -/
  at17 : AtPc t.ctx 17 res.state
  /-- `SyscallSpec.linux.perform` at entry yields `res.outcome` -/
  perform :
    SyscallSpec.linux.perform t.ctx.env.oracle t.ctx.call.state.world t.ctx.call.state.mem
        [BitVec.ofNat 64 t.ctx.call.number, t.fd, t.buf, t.len] =
      some res.outcome
  /-- `res.outcome.world` appends `[res.event]` to entry world -/
  worldOut : res.outcome.world = t.ctx.call.state.world ++ [res.event]
  /-- `res.state.world` equals `res.outcome.world` -/
  worldFinal : res.state.world = res.outcome.world
  /-- `res.event` is a syscall event for `t.ctx.call.number` -/
  evName : res.event.call.name = .syscall t.ctx.call.number
  /-- outside `[rsp0 - 128, rsp0)`, `res.state` matches `tTgt` -/
  keptTgt :
    MemFrame t.ctx.model (tTgt t.ctx.call.state res.outcome.mem t.ctx.call.number t.buf t.len)
      res.state t.ctx.frameSpan
  /-- outside `[rsp0 - 80, rsp0 - 28) ∪ [buf, buf + len)`, `res.state` agrees with `s16` -/
  ioFrame :
    MemFrame t.ctx.model s16 res.state
      (fun a =>
        InSpan (t.ctx.rsp0.toNat - 80) (t.ctx.rsp0.toNat - 28) a ∨
          InSpan t.buf.toNat (t.buf.toNat + t.len.toNat) a)
  /-- 32-bit byte count reads back from `rsp0 - 32` -/
  loadCount :
    res.state.loadAt 4 (t.ctx.rsp0.toNat - 32) =
      some (some (BitVec.ofNat 64 (res.event.answer.result % 2 ^ 32)))
  /-- `rsp` holds `rsp0 - 72` -/
  rspEq : res.state.regs .rsp = some (t.ctx.rsp0 - 72)
  /-- registers outside `win64Volatile ∪ {rax, rsp}` match `s16` -/
  otherRegs : ∀ r, ¬(r ∈ win64Volatile ∨ r = .rax ∨ r = .rsp) → res.state.regs r = s16.regs r
  /-- defined bytes outside `[rsp0 - 72, rsp0 - 40)` stay defined when entry is all-defined -/
  undefOutside :
    ∀ x, ¬t.ctx.shadowSpan x → (∀ a, t.ctx.call.state.undef a = false) → res.state.undef x = false

/-- Post-syscall state after writing the 32-bit byte count to `[rsp0 - 32]`. -/
private abbrev ioCounted (t : TransferCtx) (sysRes : TransferCallRes) : MachState :=
  sysRes.state.stored 4 (t.ctx.rsp0 - 32).toNat (BitVec.ofNat 64 sysRes.event.answer.result)

/-- Post-call state returned from `ReadFile` or `WriteFile` to instruction 17. -/
private abbrev ioRetState (t : TransferCtx) (sysRes : TransferCallRes) : MachState :=
  callS (ioCounted t sysRes) 1 (t.ctx.rsp0 - 72) (t.ctx.pcAddr 17) (t.ctx.rsp0 - 80).toNat

/-- Stores the byte count returned by `ReadFile` or `WriteFile` at `[rsp0 - 32]`. -/
private theorem transfer_io_store_count (t : TransferCtx) {s16 s17 : MachState}
    (p16 : ArgsPost t s16) (c17 : CallThunkOut t.ctx 16 t.fnName 72 s16 s17)
    {sysRes : TransferCallRes} (sys : TransferSysOut t s17 sysRes) :
    sysRes.state.storeAt 4 (t.ctx.rsp0 - 32).toNat (sysRes.state.regs .rax) =
      some (ioCounted t sysRes) := by
  have hmin := t.ctx.minAddr
  have h32 : (t.ctx.rsp0 - 32).toNat = t.ctx.rsp0.toNat - 32 := sub_toNat t.ctx.rsp0 32 (by omega)
  rw [sys.raxEq]
  exact
    MachState.storeAt_some _
      (by
        rw [h32]
        exact
          t.ctx.writable_of
            (sys.bufFrame.regions.trans (c17.pure.mem.regions.trans p16.at16.regions)) (by omega)
            (by omega))

/-- Evaluates `kernel32Call` on `"ReadFile"` or `"WriteFile"` from thunk entry `s17`. -/
private theorem transfer_io_k32 (t : TransferCtx) {s16 s17 : MachState} (p16 : ArgsPost t s16)
    (c17 : CallThunkOut t.ctx 16 t.fnName 72 s16 s17) {sysRes : TransferCallRes}
    (sys : TransferSysOut t s17 sysRes) :
    sysRes.state.storeAt 4 (t.ctx.rsp0 - 32).toNat (sysRes.state.regs .rax) =
        some (ioCounted t sysRes) ∧
      t.ctx.step s17 = some (ioRetState t sysRes) := by
  have hmin := t.ctx.minAddr
  have halign := t.ctx.aligned
  have h80 : (t.ctx.rsp0 - 80).toNat = t.ctx.rsp0.toNat - 80 := sub_toNat t.ctx.rsp0 80 (by omega)
  have hst := transfer_io_store_count t p16 c17 sys
  have hbv32 : BitVec.ofNat 64 (t.ctx.rsp0.toNat - 32) = t.ctx.rsp0 - 32 :=
    BitVec.eq_of_toNat_eq
      (by
        have := t.ctx.rsp0.isLt
        simp [BitVec.toNat_sub]
        omega)
  have hguard :
    (decide ((t.ctx.rsp0 - 80).toNat % 16 ≠ 8) ||
        !s17.mem.writable ((t.ctx.rsp0 - 80).toNat + 8) 32) =
      false := by
    have hwSh : s17.mem.writable ((t.ctx.rsp0 - 80).toNat + 8) 32 = true := by
      rw [h80]
      exact t.ctx.writable_of (c17.pure.mem.regions.trans p16.at16.regions) (by omega) (by omega)
    rw [hwSh, h80]
    simp [show (t.ctx.rsp0.toNat - 80) % 16 = 8 by omega]
  have hz17 : s17.loadAt 8 ((t.ctx.rsp0 - 80).toNat + 40) = some (some 0) := by
    rw [h80, show t.ctx.rsp0.toNat - 80 + 40 = t.ctx.rsp0.toNat - 40 by omega]
    exact
      (memFrame_loadAt c17.pure.mem fun i hi h => by
            simp only [InSpan] at h
            omega).trans
        p16.savedZero
  have hr917 : s17.regs .r9 = some (t.ctx.rsp0 - 32) :=
    (c17.pure.regs .r9 (by simp)).trans (p16.r9Eq.trans (congrArg some hbv32))
  have hlen : BitVec.ofNat 64 (t.len.toNat % 2 ^ 32) = t.len :=
    BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt t.lenLt])
  have hrsp17 : s17.regs .rsp = some (t.ctx.rsp0 - 80) := by simpa using c17.rspEq
  have hrcx17 : s17.regs .rcx = some t.handleWord := (c17.pure.regs .rcx (by simp)).trans p16.rcxEq
  have hrdx17 : s17.regs .rdx = some t.buf := (c17.pure.regs .rdx (by simp)).trans p16.rdxEq
  have hr817 : s17.regs .r8 = some t.len := (c17.pure.regs .r8 (by simp)).trans p16.r8Eq
  have hnextRsp : t.ctx.rsp0 - 80 + 8 = t.ctx.rsp0 - 72 := by
    simpa using bv_sub_add t.ctx.rsp0 80 8 (by omega) (by omega)
  refine ⟨hst, c17.stepKernel.trans ?_⟩
  have hgo :
    ∀ (n : Nat) (fn : String),
      (fn = "ReadFile" ∧ n = 0 ∨ fn = "WriteFile" ∧ n = 1) →
        systemCall t.ctx.env s17 n [t.fd, t.buf, t.len] = some sysRes.state →
        kernel32Call t.ctx.env t.ctx.call.loaded.stdHandles fn s17 =
          some (ioRetState t sysRes) := by
    rintro n fn (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) hsys <;>
      simp only [kernel32Call, bind, pure, hrsp17, hguard, Bool.false_eq_true, ↓reduceIte,
        c17.popEq, Option.bind_some, hrcx17, t.handleIdx, hr817, hz17, ne_eq, not_true_eq_false,
        hrdx17, hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq,
        show (if "WriteFile" = "ReadFile" then 0 else 1) = 1 from rfl, hsys, hr917, hst, hnextRsp,
        ioRetState, callS]
  rcases t.fnMatches with ⟨h0, hfn⟩ | ⟨h1, hfn⟩
  · exact hgo 0 t.fnName (.inl ⟨hfn, rfl⟩) (by simpa [h0] using sys.sysEq)
  · exact hgo 1 t.fnName (.inr ⟨hfn, rfl⟩) (by simpa [h1] using sys.sysEq)

/-- Definedness outside `[rsp0 - 72, rsp0 - 40)` holds after the I/O kernel32 call when every
entry byte is defined. -/
private theorem transfer_io_undef {t : TransferCtx} {s9 s16 s17 : MachState}
    {sysRes : TransferCallRes} (pref : TransferPrefix t s9 s16)
    (c17 : CallThunkOut t.ctx 16 t.fnName 72 s16 s17) (sys : TransferSysOut t s17 sysRes) :
    ∀ x,
      ¬t.ctx.shadowSpan x →
        (∀ a, t.ctx.call.state.undef a = false) → (ioRetState t sysRes).undef x = false := by
  intro x hx hdef
  have hmin := t.ctx.minAddr
  have h80 : (t.ctx.rsp0 - 80).toNat = t.ctx.rsp0.toNat - 80 := sub_toNat t.ctx.rsp0 80 (by omega)
  have hcalledDef : sysRes.state.undef x = false := by
    by_cases hb : InSpan t.buf.toNat (t.buf.toNat + t.len.toNat) x
    · have hnot : ¬t.ctx.frameSpan x := by
        simp only [StubCtx.frameSpan, InSpan] at hb ⊢
        rcases t.bufDisjoint with hz | hlo | hhi <;> omega
      have hu := sys.keptTgt.undef x hnot
      dsimp only at hu
      rw [hu]
      simp only [tTgt]
      split <;>
        first
        | rfl
        | exact hdef x
    · have hu := sys.bufFrame.undef x hb
      dsimp only at hu
      rw [hu]
      exact
        c17.pure.undefPres x (by simp)
          (pref.args.undefPres x hx (pref.prologue.undefPres x (by simp) (hdef x)))
  refine
    markBytes_undef_out
      (by
        simp only [StubCtx.shadowSpan, InSpan] at hx ⊢
        omega)
      ?_
  simp only [ioCounted, MachState.stored_undef]
  split <;>
    first
    | rfl
    | exact hcalledDef

/-- Post-syscall frame and byte-count readback properties for `ioRetState t sysRes`. This is
proof-only evidence. -/
private structure IoRetFrame (t : TransferCtx) (s16 : MachState) (sysRes : TransferCallRes) :
    Prop where
  /-- outside `t.ctx.frameSpan`, `ioRetState` matches `tTgt` -/
  keptTgt :
    MemFrame t.ctx.model (tTgt t.ctx.call.state sysRes.outcome.mem t.ctx.call.number t.buf t.len)
      (ioRetState t sysRes) t.ctx.frameSpan
  /-- outside `[rsp0 - 80, rsp0 - 28) ∪ [buf, buf + len)`, `ioRetState` matches `s16` -/
  ioFrame :
    MemFrame t.ctx.model s16 (ioRetState t sysRes)
      (fun a =>
        InSpan (t.ctx.rsp0.toNat - 80) (t.ctx.rsp0.toNat - 28) a ∨
          InSpan t.buf.toNat (t.buf.toNat + t.len.toNat) a)
  /-- 32-bit byte count reads back from `rsp0 - 32` -/
  loadCount :
    (ioRetState t sysRes).loadAt 4 (t.ctx.rsp0.toNat - 32) =
      some (some (BitVec.ofNat 64 (sysRes.event.answer.result % 2 ^ 32)))

/-- Post-syscall frame and byte-count readback properties for the return state `ioRetState t sysRes`
of `ReadFile` or `WriteFile`. -/
private theorem transfer_io_retFrame (t : TransferCtx) {s16 s17 : MachState} (p16 : ArgsPost t s16)
    (c17 : CallThunkOut t.ctx 16 t.fnName 72 s16 s17) {sysRes : TransferCallRes}
    (sys : TransferSysOut t s17 sysRes) : IoRetFrame t s16 sysRes := by
  have hmin := t.ctx.minAddr
  have h80 : (t.ctx.rsp0 - 80).toNat = t.ctx.rsp0.toNat - 80 := sub_toNat t.ctx.rsp0 80 (by omega)
  have h32 : (t.ctx.rsp0 - 32).toNat = t.ctx.rsp0.toNat - 32 := sub_toNat t.ctx.rsp0 32 (by omega)
  have hfCount :
    MemFrame t.ctx.model sysRes.state (ioCounted t sysRes)
      (InSpan (t.ctx.rsp0.toNat - 32) (t.ctx.rsp0.toNat - 28)) :=
    (MemFrame.of_writeNat (m := t.ctx.model) (src := sysRes.state) (dst := ioCounted t sysRes)
          (addr := (t.ctx.rsp0 - 32).toNat) (count := 4) (val :=
          (BitVec.ofNat 64 sysRes.event.answer.result).toNat) rfl
          (MachState.stored_undef sysRes.state 4 (t.ctx.rsp0 - 32).toNat
            (BitVec.ofNat 64 sysRes.event.answer.result))).weakenSpan
      (by omega) (by omega)
  have hfRet : MemFrame t.ctx.model (ioCounted t sysRes) (ioRetState t sysRes) t.ctx.shadowSpan :=
    (callS_memFrame t.ctx (ioCounted t sysRes) 1 (t.ctx.rsp0 - 72) (t.ctx.pcAddr 17)
          (t.ctx.rsp0 - 80).toNat).weakenSpan
      (by omega) (by omega)
  have hloadCount :
    (ioRetState t sysRes).loadAt 4 (t.ctx.rsp0.toNat - 32) =
      some (some (BitVec.ofNat 64 (sysRes.event.answer.result % 2 ^ 32))) := by
    rw [memFrame_loadAt hfRet fun _ _ h => by
        simp only [StubCtx.shadowSpan, InSpan] at h
        omega,
      ← h32]
    have hwc : sysRes.state.mem.writable (t.ctx.rsp0 - 32).toNat 4 = true := by
      rw [h32]
      exact
        t.ctx.writable_of (sys.bufFrame.regions.trans (c17.pure.mem.regions.trans p16.at16.regions))
          (by omega) (by omega)
    simpa [ioCounted, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)] using
      loadAt_stored_same4 sysRes.state (BitVec.ofNat 64 sysRes.event.answer.result) hwc
  have hlift {a b : MachState} {lo hi : Nat} (hf : MemFrame t.ctx.model a b (InSpan lo hi))
    (hlo : t.ctx.rsp0.toNat - 80 ≤ lo) (hhi : hi ≤ t.ctx.rsp0.toNat - 28) :
    MemFrame t.ctx.model a b
      (fun x =>
        InSpan (t.ctx.rsp0.toNat - 80) (t.ctx.rsp0.toNat - 28) x ∨
          InSpan t.buf.toNat (t.buf.toNat + t.len.toNat) x) :=
    (hf.weakenSpan hlo hhi).weaken fun _ => Or.inl
  exact
    ⟨sys.keptTgt.trans
        ((hfCount.weakenSpan (by omega) (by omega)).trans (hfRet.weakenSpan (by omega) (by omega))),
      (hlift c17.pure.mem (by omega) (by omega)).trans <|
        (sys.bufFrame.weaken fun _ => Or.inr).trans <|
        (hlift hfCount (by omega) (by omega)).trans (hlift hfRet (by omega) (by omega)),
      hloadCount⟩

/-- Executes `call ReadFile` or `call WriteFile` from `s16` to `s18`. -/
private theorem transfer_ioCall (t : TransferCtx) {s9 s16 : MachState}
    (pref : TransferPrefix t s9 s16) (p16 : ArgsPost t s16) :
    ∃ res : TransferCallRes, IoOut t s16 res := by
  have hmin := t.ctx.minAddr
  obtain ⟨s17, c17⟩ := step_callThunk (off := 72) p16.at16 ⟨t.instrAt 16 rfl, p16.rspEq, by decide⟩
  have hwld17 : s17.world = t.ctx.call.state.world :=
    c17.pure.world.trans (pref.args.world.trans pref.prologue.world)
  have hmem17 : MemFrame t.ctx.model t.ctx.call.state s17 t.ctx.frameSpan :=
    (pref.prologue.mem.weakenSpan (by omega) (by omega)).trans <|
      (pref.args.mem.weakenSpan (by omega) (by omega)).trans
        (c17.pure.mem.weakenSpan (by omega) (by omega))
  obtain ⟨sysRes, sys⟩ :=
    t.fnMatches.elim (fun h => transfer_systemCall_read t hwld17 hmem17 h.1)
      (fun h => transfer_systemCall_write t hwld17 hmem17 h.1)
  obtain ⟨hst, hwin18⟩ := transfer_io_k32 t p16 c17 sys
  have hrf := transfer_io_retFrame t p16 c17 sys
  have hrsp18 : (ioRetState t sysRes).regs .rsp = some (t.ctx.rsp0 - 72) := by
    simp [ioRetState, callS, setReg]
  have hsp18 : t.ctx.spWin (ioRetState t sysRes) := t.ctx.spIn_sub (k := 72) (by decide) hrsp18
  refine
    ⟨⟨sysRes.outcome, sysRes.event, ioRetState t sysRes⟩,
      c17.pure.run.trans
        (BoundedRun.single (t.ctx.spIn_sub (k := 80) (by decide) (by simpa using c17.rspEq)) hwin18
          hsp18),
      ⟨sys.exitNone,
        codePlaced_of_kept c17.placed
          ((memKept_of_systemCall sys.sysEq).trans (MemKept.of_storeAt hst).1),
        rfl, hsp18, hrf.ioFrame.regions.trans p16.at16.regions⟩,
      sys.perform, sys.worldOut, sys.worldCalled, sys.evName, hrf.keptTgt, hrf.ioFrame,
      hrf.loadCount, hrsp18, fun r hr =>
      (callS_regs hr).trans
        ((sys.otherRegs r
              (by
                simp at hr
                exact hr.2.1)).trans
          (c17.pure.regs r
            (by
              simp at hr
              exact hr.2.2))),
      transfer_io_undef pref c17 sys⟩

/-- Outcome of the 11-step epilogue of `transferInstrs` across instructions 17..27. This is
proof-only evidence. -/
private structure EpilogueOut (t : TransferCtx) (s18 final : MachState) (ev : Event) : Prop where
  /-- 11-step bounded run reaching `final` -/
  run : BoundedRun t.ctx.model 11 s18 final
  /-- memory and undefinedness outside `[rsp0 - 72, rsp0 - 40)` match `s18` -/
  memFrame : MemFrame t.ctx.model s18 final t.ctx.shadowSpan
  /-- world state matches `s18` -/
  world : final.world = s18.world
  /-- exit status matches `s18` -/
  exitStatus : final.exitStatus = s18.exitStatus
  /-- `rip` jumps to `t.retAddr` -/
  rip : final.rip = t.retAddr
  /-- `rsp` advances to `rsp0 + 8` -/
  rspEq : final.regs .rsp = some (t.ctx.rsp0 + 8)
  /-- `rax` holds the low 32 bits of `ev.answer.result` -/
  raxEq : final.regs .rax = some (BitVec.ofNat 64 (ev.answer.result % 2 ^ 32))
  /-- `rbp` regains `t.rbp0` -/
  rbpEq : final.regs .rbp = some t.rbp0
  /-- `rbx` regains `t.rbx0` -/
  rbxEq : final.regs .rbx = some t.rbx0
  /-- `r12` regains `t.r120` -/
  r12Eq : final.regs .r12 = some t.r120
  /-- `r13`, `r14`, and `r15` match `s18` -/
  highCallee : ∀ r, r = .r13 ∨ r = .r14 ∨ r = .r15 → final.regs r = s18.regs r
  /-- bytes in the scrubbed shadow space `[rsp0 - 72, rsp0 - 40)` are defined -/
  scrubbed : ∀ x, t.ctx.shadowSpan x → final.undef x = false
  /-- bytes defined in `s18` stay defined in `final` -/
  undefPres : ∀ x, s18.undef x = false → final.undef x = false

/-- Symbolic state after scrubbing the 32-byte shadow space in instructions 17..22. -/
private abbrev epScrub (t : TransferCtx) (s18 : MachState) (cnt : BitVec 64) : MachState :=
  ((((((s18.setReg .rax cnt).setReg .rcx 0).stored 8 (t.ctx.rsp0.toNat - 72) 0).stored 8
            (t.ctx.rsp0.toNat - 64) 0).stored
        8 (t.ctx.rsp0.toNat - 56) 0).stored
    8 (t.ctx.rsp0.toNat - 48) 0)

/-- Symbolic state at instruction 27 after restoring `rsp`, `r12`, `rbx`, and `rbp`. -/
private abbrev epSym27 (t : TransferCtx) (s18 : MachState) (cnt : BitVec 64) : MachState :=
  (((((((epScrub t s18 cnt).setReg .rsp (t.ctx.rsp0 - 24)).setReg .rsp (t.ctx.rsp0 - 16)).setReg
                    .r12 t.r120).setReg
                .rsp (t.ctx.rsp0 - 8)).setReg
            .rbx t.rbx0).setReg
        .rsp (t.ctx.rsp0 - 0)).setReg
    .rbp t.rbp0

/-- Saved callee-saved register slots readable at instruction 17. This is proof-only evidence. -/
private structure SavedAt18 (t : TransferCtx) (s18 : MachState) : Prop where
  /-- saved `rbp` at `rsp0 - 8` -/
  rbpAt : s18.loadAt 8 (t.ctx.rsp0.toNat - 8) = some (some t.rbp0)
  /-- saved `rbx` at `rsp0 - 16` -/
  rbxAt : s18.loadAt 8 (t.ctx.rsp0.toNat - 16) = some (some t.rbx0)
  /-- saved `r12` at `rsp0 - 24` -/
  r12At : s18.loadAt 8 (t.ctx.rsp0.toNat - 24) = some (some t.r120)

/-- Evaluates `simExec` across instructions 17..26 without unfolding `epScrub` during `pop`s. -/
private theorem transfer_epilogue_exec (t : TransferCtx) {s18 : MachState} {cnt : BitVec 64}
    (hcnt : s18.loadAt 4 (t.ctx.rsp0.toNat - 32) = some (some cnt)) (hsaved : SavedAt18 t s18) :
    simExec t.ctx.rsp0 72 (((transferInstrs t.fnName).drop 17).take 10) s18 =
      some (epSym27 t s18 cnt) := by
  have hmin := t.ctx.minAddr
  have hscrubLd (a : Nat) (ha : t.ctx.rsp0.toNat - 24 ≤ a) :
    (epScrub t s18 cnt).loadAt 8 a = s18.loadAt 8 a := by
    simp only [epScrub]
    rw [loadAt_stored_apart _ (.inr (by omega)), loadAt_stored_apart _ (.inr (by omega)),
      loadAt_stored_apart _ (.inr (by omega)), loadAt_stored_apart _ (.inr (by omega)),
      loadAt_setReg, loadAt_setReg]
  have hstep17 :
    simStep t.ctx.rsp0 72 s18 (.load32 .rax { base := .rsp, disp := 40 }) =
      some (s18.setReg .rax cnt) := by
    simp [simStep, hcnt]
  have hstep18 :
    simExec t.ctx.rsp0 72 (((transferInstrs t.fnName).drop 18).take 5) (s18.setReg .rax cnt) =
      some (epScrub t s18 cnt) := by
    simp [transferInstrs, simExec, simStep, stubNextSpOff, epScrub, setReg_regs]
  let st24 := (epScrub t s18 cnt).setReg .rsp (t.ctx.rsp0 - 24)
  let st25 := (st24.setReg .rsp (t.ctx.rsp0 - 16)).setReg .r12 t.r120
  let st26 := (st25.setReg .rsp (t.ctx.rsp0 - 8)).setReg .rbx t.rbx0
  have s23 : simStep t.ctx.rsp0 72 (epScrub t s18 cnt) (.aluRI .add .rsp 48) = some st24 := by
    simp [simStep, st24]
  have s24 : simStep t.ctx.rsp0 24 st24 (.pop .r12) = some st25 :=
    simStep_pop_of ⟨by decide, by decide⟩
      (by
        simp only [st24, loadAt_setReg]
        exact (hscrubLd (t.ctx.rsp0.toNat - 24) (by omega)).trans hsaved.r12At)
  have s25 : simStep t.ctx.rsp0 16 st25 (.pop .rbx) = some st26 :=
    simStep_pop_of ⟨by decide, by decide⟩
      (by
        simp only [st25, st24, loadAt_setReg]
        exact (hscrubLd (t.ctx.rsp0.toNat - 16) (by omega)).trans hsaved.rbxAt)
  have s26 : simStep t.ctx.rsp0 8 st26 (.pop .rbp) = some (epSym27 t s18 cnt) :=
    simStep_pop_of ⟨by decide, by decide⟩
      (by
        simp only [st26, st25, st24, loadAt_setReg]
        exact (hscrubLd (t.ctx.rsp0.toNat - 8) (by omega)).trans hsaved.rbpAt)
  have hstep23 :
    simExec t.ctx.rsp0 72 (((transferInstrs t.fnName).drop 23).take 4) (epScrub t s18 cnt) =
      some (epSym27 t s18 cnt) := by
    dsimp only [transferInstrs, List.drop, List.take, simExec, stubNextSpOff]
    rw [s23, Option.bind_some]
    change
      (simStep t.ctx.rsp0 24 st24 (.pop .r12)).bind
          (fun x =>
            (simStep t.ctx.rsp0 16 x (.pop .rbx)).bind
              (fun y => (simStep t.ctx.rsp0 8 y (.pop .rbp)).bind some)) =
        some (epSym27 t s18 cnt)
    rw [s24, Option.bind_some, s25, Option.bind_some, s26]
    rfl
  have hsplit :
    ((transferInstrs t.fnName).drop 17).take 10 =
      [.load32 .rax { base := .rsp, disp := 40 }] ++
        (((transferInstrs t.fnName).drop 18).take 5 ++
          ((transferInstrs t.fnName).drop 23).take 4) :=
    rfl
  rw [hsplit, simExec_append]
  simp only [simExec, stubNextSpOff, List.foldl, hstep17, Option.bind_some]
  rw [simExec_append, hstep18, Option.bind_some]
  simpa [List.foldl, stubNextSpOff, transferInstrs] using hstep23

/-- Every byte inside the 32-byte shadow space is marked defined by `epScrub`. -/
private theorem epScrub_undef (t : TransferCtx) (s18 : MachState) (cnt : BitVec 64) {x : Nat}
    (hx : t.ctx.shadowSpan x) : (epScrub t s18 cnt).undef x = false := by
  simp only [epScrub, MachState.stored_undef]
  simp only [StubCtx.shadowSpan, InSpan] at hx
  by_cases h1 : t.ctx.rsp0.toNat - 48 ≤ x ∧ x < t.ctx.rsp0.toNat - 48 + 8
  · simp [h1]
  by_cases h2 : t.ctx.rsp0.toNat - 56 ≤ x ∧ x < t.ctx.rsp0.toNat - 56 + 8
  · simp [h2]
  by_cases h3 : t.ctx.rsp0.toNat - 64 ≤ x ∧ x < t.ctx.rsp0.toNat - 64 + 8
  · simp [h3]
  have h4 : t.ctx.rsp0.toNat - 72 ≤ x ∧ x < t.ctx.rsp0.toNat - 72 + 8 := by omega
  simp [h4]

/-- Runs instructions 17..26 symbolically via `simExec_sound`, followed by `step_ret` at 27. -/
private theorem transfer_epilogue (t : TransferCtx) {s9 s16 : MachState} {ioRes : TransferCallRes}
    (pref : TransferPrefix t s9 s16) (hio : IoOut t s16 ioRes) :
    ∃ final, EpilogueOut t ioRes.state final ioRes.event := by
  have hmin := t.ctx.minAddr
  let fp : Footprint Reg :=
    ⟨fun r => r = .rax ∨ r = .rcx ∨ r = .rsp ∨ r = .r12 ∨ r = .rbx ∨ r = .rbp, t.ctx.shadowSpan,
      fun _ => False⟩
  let seg := ((transferInstrs t.fnName).drop 17).take 10
  have hload9 (a : Nat) (hlo : t.ctx.rsp0.toNat - 24 ≤ a) (hhi : a + 8 ≤ t.ctx.rsp0.toNat + 8) :
    ioRes.state.loadAt 8 a = s9.loadAt 8 a :=
    (memFrame_loadAt hio.ioFrame fun _ _ h => by
          rcases h with h | h <;> simp only [InSpan] at h
          · omega
          · rcases t.bufDisjoint with hz | h1 | h2 <;> omega).trans
      (memFrame_loadAt pref.args.mem fun _ _ h => by
        simp only [InSpan] at h
        omega)
  have hexec :=
    transfer_epilogue_exec t hio.loadCount
      ⟨(hload9 (t.ctx.rsp0.toNat - 8) (by omega) (by omega)).trans pref.p9.savedRbp,
        (hload9 (t.ctx.rsp0.toNat - 16) (by omega) (by omega)).trans pref.p9.savedRbx,
        (hload9 (t.ctx.rsp0.toNat - 24) (by omega) (by omega)).trans pref.p9.savedR12⟩
  have hfits : stubBlockFits t.ctx.rsp0 fp 72 seg := by
    simp only [seg, transferInstrs, List.drop, List.take, stubBlockFits, stubInstrFits,
      stubNextSpOff, fp, StubCtx.shadowSpan, InSpan]
    refine
      ⟨by simp, by simp, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega, fun _ h =>
        by omega, by simp, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩, trivial⟩
  obtain ⟨s27, out⟩ :=
    simExec_sound ⟨t.ctx, fp, 17, 72, seg, ioRes.state, ioRes.state⟩
      ⟨hio.at17, show 72 ≤ 128 by decide, hio.rspEq, ⟨rfl, rfl, rfl⟩, t.sliceAt 17 10, hfits⟩ hexec
  have hret27 : s27.loadAt 8 t.ctx.rsp0.toNat = some (some t.retAddr) :=
    (memFrame_loadAt out.pure.mem fun _ _ h => by
          change t.ctx.rsp0.toNat - 72 ≤ _ ∧ _ < t.ctx.rsp0.toNat - 40 at h
          omega).trans <|
      (hload9 t.ctx.rsp0.toNat (by omega) (by omega)).trans <|
      (memFrame_loadAt pref.prologue.mem fun _ _ h => by
            simp only [InSpan] at h
            omega).trans
        t.retLoaded
  have hrsp27 : s27.regs .rsp = some t.ctx.rsp0 := by
    simpa [seg, transferInstrs, List.drop, List.take, List.foldl, stubNextSpOff,
      BitVec.sub_zero] using out.rsp
  let final : MachState := { s27.setReg .rsp (t.ctx.rsp0 + 8) with rip := t.retAddr }
  refine
    ⟨final, out.pure.run.trans (step_ret out.atPc ⟨t.instrAt 27 rfl, hrsp27, hret27, t.maxAddr⟩),
      ⟨out.pure.mem.regions, out.pure.mem.bytes, out.pure.mem.undef⟩, out.pure.world,
      out.pure.exitStatus, rfl, by simp [final, setReg_regs], by
      simp [final, setReg_regs, out.equiv.1, epSym27, epScrub], by
      simp [final, setReg_regs, out.equiv.1, epSym27], by
      simp [final, setReg_regs, out.equiv.1, epSym27], by
      simp [final, setReg_regs, out.equiv.1, epSym27], fun r hr => by
      rcases hr with rfl | rfl | rfl <;>
        exact
          (by simp [final, setReg_regs] : final.regs _ = s27.regs _).trans
            (out.pure.regs _ (by simp [fp])),
      fun x hx => by
      simp only [final, setReg_undef, out.equiv.2.2, epSym27]
      exact epScrub_undef t ioRes.state _ hx, fun x hx => out.pure.undefPres x (by simp [fp]) hx⟩

/-- Builds a `TransferCtx` from `call.Entered`, C-entry disjointness, and transfer function choice. -/
private theorem TransferCtx.ofReq {call : RuntimeCall} {cEntries : List CEntry} {tf : String}
    (entered : call.Entered)
    (hnoC :
      ∀ sym addr,
        call.placement.symbolAddr sym = some addr →
          cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none)
    (htf : (call.number = 0 ∧ tf = "ReadFile") ∨ (call.number = 1 ∧ tf = "WriteFile")) :
    Nonempty { t : TransferCtx // t.ctx.call = call ∧ t.ctx.cEntries = cEntries } := by
  have hne60 : call.number ≠ 60 := by rcases htf with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  obtain ⟨⟨eb, rfl, rfl⟩⟩ := EntryBundle.ofReq entered hnoC
  have hinstrs : eb.ctx.instrs = transferInstrs tf := by
    rcases eb.instrsSpec with ⟨h0, hi⟩ | ⟨h1, hi⟩ | ⟨h60, _⟩ <;>
      rcases htf with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      first
      | exact hi
      | omega
  obtain ⟨tw, targs⟩ := entered.args.transfer hne60
  have hap :
    tw.length.toNat = 0 ∨
      tw.buf.toNat + tw.length.toNat ≤ eb.ctx.rsp0.toNat - 128 ∨
      eb.ctx.rsp0.toNat + 8 ≤ tw.buf.toNat :=
    if hz : tw.length.toNat = 0 then Or.inl hz
    else Or.inr (targs.disjoint eb.ctx.rsp0 eb.rspEq (Nat.pos_of_ne_zero hz))
  obtain ⟨rbp0, hrbp0⟩ := Option.isSome_iff_exists.mp (entered.saved .rbp (by simp))
  obtain ⟨rbx0, hrbx0⟩ := Option.isSome_iff_exists.mp (entered.saved .rbx (by simp [calleeSaved]))
  obtain ⟨r120, hr120⟩ := Option.isSome_iff_exists.mp (entered.saved .r12 (by simp [calleeSaved]))
  have hlen3 : eb.ctx.call.loaded.stdHandles.length = 3 := entered.handles.lengthEq
  have hfdLt := targs.fdLt
  let h := BitVec.ofNat 64 eb.ctx.call.loaded.stdHandles[tw.fd.toNat]
  have hhN : h.toNat = eb.ctx.call.loaded.stdHandles[tw.fd.toNat] := by
    have hlt : eb.ctx.call.loaded.stdHandles[tw.fd.toNat] < 2 ^ 64 :=
      entered.handles.lt64 _
        (List.getElem_mem (l := eb.ctx.call.loaded.stdHandles) (n := tw.fd.toNat) (by omega))
    simp [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact ⟨⟨{
          ctx := eb.ctx, fnName := tf, fd := tw.fd, buf := tw.buf, len := tw.length
          rbp0, rbx0, r120, retAddr := eb.retAddr, handleWord := h, fnMatches := htf
          instrsEq := hinstrs, at0 := eb.at0, rspEq := eb.rspEq, maxAddr := eb.maxAddr
          retLoaded := eb.retLoaded, fdEq := targs.fdEq, fdLt := hfdLt, bufEq := targs.bufEq
          lenEq := targs.lenEq, lenLt := targs.lenLt, readWritable := targs.readWritable
          writeReadable := targs.writeReadable, bufDisjoint := hap, rbpEq := hrbp0
          rbxEq := hrbx0, r12Eq := hr120
          handleAt := by
            rw [hhN]
            exact List.getElem?_eq_getElem (by omega)
          handleIdx := by
            rw [hhN]
            exact
              list_idxOf?_getElem eb.ctx.call.loaded.stdHandles tw.fd.toNat entered.handles.nodup
                (by omega) },
        rfl, rfl⟩⟩

/-- Return-state and callee-saved register postconditions for `__mp_read` and `__mp_write`. -/
private theorem transfer_finish (t : TransferCtx) {s9 s16 final : MachState}
    {ioRes : TransferCallRes} (pref : TransferPrefix t s9 s16) (hio : IoOut t s16 ioRes)
    (hep : EpilogueOut t ioRes.state final ioRes.event) :
    final.exitStatus = none ∧
      t.ctx.call.state.loadAt 8 ((t.ctx.call.state.regs .rsp).getD 0).toNat =
        some (some final.rip) ∧
      final.regs .rsp = (t.ctx.call.state.regs .rsp).map (· + 8) ∧
      (ioRes.event.answer.result < 2 ^ 32 →
        final.regs .rax = some (BitVec.ofNat 64 ioRes.event.answer.result)) ∧
      ∀ reg ∈ Reg.rbp :: calleeSaved, final.regs reg = t.ctx.call.state.regs reg := by
  have hrG : ((t.ctx.call.state.regs .rsp).getD 0).toNat = t.ctx.rsp0.toNat := by simp [t.rspEq]
  refine
    ⟨hep.exitStatus.trans hio.at17.running, by
      rw [hrG, hep.rip]
      exact t.retLoaded, by simp [t.rspEq, hep.rspEq], fun hsmall => by
      rw [hep.raxEq]
      simp [Nat.mod_eq_of_lt hsmall], fun reg hreg => ?_⟩
  rcases
    (by
      revert reg hreg
      decide : reg = .rbp ∨ reg = .rbx ∨ reg = .r12 ∨ (reg = .r13 ∨ reg = .r14 ∨ reg = .r15)) with
    rfl | rfl | rfl | hr
  · rw [hep.rbpEq, t.rbpEq]
  · rw [hep.rbxEq, t.rbxEq]
  · rw [hep.r12Eq, t.r12Eq]
  · rw [hep.highCallee reg hr]
    rcases hr with rfl | rfl | rfl <;>
      exact
        (hio.otherRegs _ (by decide)).trans
          ((pref.args.regs _ (by simp [win64Volatile])).trans (pref.prologue.regs _ (by simp)))

/-- `__mp_read` and `__mp_write` satisfy `RuntimeCall.Realised`. -/
private theorem transfer_realises {call : RuntimeCall} {cEntries : List CEntry} {tf : String}
    (entered : call.Entered)
    (hnoC :
      ∀ sym addr,
        call.placement.symbolAddr sym = some addr →
          cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none)
    (htf : (call.number = 0 ∧ tf = "ReadFile") ∨ (call.number = 1 ∧ tf = "WriteFile")) :
    ∃ res : RuntimeCall.RealisedOut,
      windowsRun (withC call.env cEntries) call.loaded res.steps call.state = some res.final ∧
        RuntimeCall.Realised
          ⟨call.number, withC call.env cEntries, call.loaded, call.placement, call.state⟩ res.steps
          res.final res.outcome res.event := by
  obtain ⟨⟨t, rfl, rfl⟩⟩ := TransferCtx.ofReq entered hnoC htf
  obtain ⟨s9, r09, p9⟩ := transfer_prologue t
  obtain ⟨s16, r916, p16⟩ := transfer_getStd_and_args t p9
  have pref : TransferPrefix t s9 s16 := ⟨r09, p9, r916⟩
  obtain ⟨ioRes, hio⟩ := transfer_ioCall t pref p16
  obtain ⟨final, hep⟩ := transfer_epilogue t pref hio
  have hmin := t.ctx.minAddr
  have hne60 : t.ctx.call.number ≠ 60 := by rcases t.fnMatches with ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega
  have hrun30 : BoundedRun t.ctx.model 30 t.ctx.call.state final :=
    ((r09.run.trans r916.run).trans hio.run).trans hep.run
  have hrG : ((t.ctx.call.state.regs .rsp).getD 0).toNat = t.ctx.rsp0.toNat := by simp [t.rspEq]
  have hfinalFrame :
    MemFrame t.ctx.model (tTgt t.ctx.call.state ioRes.outcome.mem t.ctx.call.number t.buf t.len)
      final t.ctx.frameSpan :=
    hio.keptTgt.trans (hep.memFrame.weakenSpan (by omega) (by omega))
  refine
    ⟨⟨30, final, ioRes.outcome, ioRes.event⟩, by
      rw [windowsRun_eq_runSteps]
      exact hrun30.ran, Nat.le_refl _, fun k mid hk hr' => by
      rw [hrG]
      rw [windowsRun_eq_runSteps] at hr'
      exact hrun30.safeAt k mid hk hr', by
      simpa [hne60, t.fdEq, t.bufEq, t.lenEq] using hio.perform, hio.worldOut,
      hep.world.trans hio.worldFinal, hio.evName, hep.memFrame.regions.trans hio.at17.regions,
      fun a ha' => by
      rw [hrG] at ha'
      simpa [tTgt] using
        hfinalFrame.bytes a
          (by
            simp only [StubCtx.frameSpan, InSpan]
            omega),
      fun a ha' => by
      rw [hrG] at ha'
      simpa [tTgt, t.bufEq, t.lenEq] using
        hfinalFrame.undef a
          (by
            simp only [StubCtx.frameSpan, InSpan]
            omega),
      fun _ hdef a => by
      by_cases hsh : t.ctx.shadowSpan a
      · exact hep.scrubbed a hsh
      · exact hep.undefPres a (hio.undefOutside a hsh hdef), by
      simp only [hne60, ↓reduceIte]
      exact transfer_finish t pref hio hep⟩

/-! ## Public runtime soundness theorems -/

/-- Every runtime call realises its system call within 30 steps even when `env.cEntries` is
non-empty, provided no C entry sits at any kernel32 thunk address the runtime stub calls. -/
public theorem runtimeCall_realises_c (call : RuntimeCall)
    (entered : RuntimeCall.Entered { call with env := { call.env with cEntries := [] } })
    (hnoC :
      ∀ sym addr,
        call.placement.symbolAddr sym = some addr →
          call.env.cEntries.find? (·.addr == (BitVec.ofNat 64 addr).toNat) = none) :
    ∃ res : RuntimeCall.RealisedOut,
      windowsRun call.env call.loaded res.steps call.state = some res.final ∧
        RuntimeCall.Realised call res.steps res.final res.outcome res.event := by
  let call0 : RuntimeCall := { call with env := { call.env with cEntries := [] } }
  have hwithC : withC call0.env call.env.cEntries = call.env := rfl
  have hcallEq :
    RuntimeCall.mk call0.number (withC call0.env call.env.cEntries) call0.loaded call0.placement
        call0.state =
      call :=
    rfl
  obtain ⟨_, hcode⟩ := entered.code
  rcases runtimeFns_spec hcode.service hcode.runtimeFn with ⟨h0, _, _⟩ | ⟨h1, _, _⟩ | ⟨h60, _, _⟩
  · simpa [hwithC, hcallEq, call0] using
      transfer_realises (call := call0) (cEntries := call.env.cEntries) (tf := "ReadFile") entered
        hnoC (Or.inl ⟨h0, rfl⟩)
  · simpa [hwithC, hcallEq, call0] using
      transfer_realises (call := call0) (cEntries := call.env.cEntries) (tf := "WriteFile") entered
        hnoC (Or.inr ⟨h1, rfl⟩)
  · simpa [hwithC, hcallEq, call0] using
      exit_realises (call := call0) (cEntries := call.env.cEntries) entered hnoC h60

/-- Every runtime call realises its system call within 30 steps, keeping `rsp` within the frame
and preserving memory outside `[rsp₀ - 128, rsp₀)`. -/
public theorem runtimeCall_realises (call : RuntimeCall) (entered : call.Entered) :
    ∃ res : RuntimeCall.RealisedOut,
      windowsRun call.env call.loaded res.steps call.state = some res.final ∧
        RuntimeCall.Realised call res.steps res.final res.outcome res.event := by
  have hno : call.env.cEntries = [] := entered.machine.noC
  have henvEq : { call.env with cEntries := [] } = call.env := by rw [← hno]
  have hcallEq : { call with env := { call.env with cEntries := [] } } = call := by rw [henvEq]
  exact runtimeCall_realises_c call (by rwa [hcallEq]) (fun _ _ _ => by simp [hno])

/-- Every entry into `__mp_read`, `__mp_write`, or `__mp_exit` satisfies
`RuntimeCall.Statement`. -/
public theorem runtimeCall_holds : RuntimeCall.Statement := by
  intro call entered
  obtain ⟨res, hrun, hr⟩ := runtimeCall_realises call entered
  refine
    ⟨res.steps, res.final, hrun, res.event, hr.finalWorld.trans hr.outcomeWorld, hr.eventName, ?_⟩
  by_cases h60 : call.number = 60
  · exact Or.inl (by simpa [h60] using hr.finish)
  · exact Or.inr (by simpa [h60] using hr.finish)

end Millipede.X64
