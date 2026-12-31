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

/-! ## Service-call classification and entry construction -/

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

/-- Entry `StubCtx`, initial `AtPc`, and stack readiness built from `RuntimeCall.Entered`. This is a
mix: `ctx` and `retAddr` are data, and the remaining fields are proofs. -/
private structure EntryBundle where
  /-- constructed stub execution context -/
  ctx : StubCtx
  /-- return address on top of the stack at entry -/
  retAddr : BitVec 64
  /-- live invariants at instruction 0 -/
  at0 : AtPc ctx 0 ctx.call.state
  /-- entry stack preconditions -/
  stk : RuntimeCall.StackReady ctx.call ctx.rsp0 retAddr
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
  have hspec := runtimeFns_spec code.service code.runtimeFn
  exact
    ⟨⟨⟨ctx, ra, at0, stk, by
          rcases hspec with ⟨h0, _, hi⟩ | ⟨h1, _, hi⟩ | ⟨h60, _, hi⟩
          · exact .inl ⟨h0, hi⟩
          · exact .inr (.inl ⟨h1, hi⟩)
          · exact .inr (.inr ⟨h60, hi⟩)⟩,
        rfl, rfl⟩⟩

/-! ## `__mp_exit` soundness -/

/-- External event recorded by `__mp_exit` for exit code `rdi`. -/
private abbrev exitEvent (c : StubCtx) (rdi : BitVec 64) : Event :=
  ⟨⟨.syscall 60, [rdi.toNat], []⟩, c.env.oracle c.call.state.world ⟨.syscall 60, [rdi.toNat], []⟩⟩

/-- Post-`ExitProcess` machine state produced from thunk entry `s5`. -/
private abbrev exitFinalState (c : StubCtx) (rdi : BitVec 64) (s5 : MachState) : MachState :=
  { s5.setReg .rax
      (BitVec.ofNat 64 (exitEvent c
            rdi).answer.result) with
    mem := s5.mem, world := c.call.state.world ++ [exitEvent c rdi]
    exitStatus := some (rdi.toNat % 256) }

/-- Entry register values required by `exit_run` for `__mp_exit`. This is proof-only evidence. -/
private structure ExitEntryRegs (c : StubCtx) (rdi rbp0 : BitVec 64) : Prop where
  /-- `rsp` holds `c.rsp0` -/
  rsp : c.call.state.regs .rsp = some c.rsp0
  /-- `rdi` holds the exit code `rdi` -/
  rdi : c.call.state.regs .rdi = some rdi
  /-- `rbp` holds `rbp0` -/
  rbp : c.call.state.regs .rbp = some rbp0

/-- Runs `__mp_exit` from instruction 0 through the `ExitProcess` kernel32 thunk. -/
private theorem exit_run {c : StubCtx} {rdi rbp0 : BitVec 64} (at0 : AtPc c 0 c.call.state)
    (hinstrs : c.instrs = exitInstrs) (hregs : ExitEntryRegs c rdi rbp0) :
    ∃ s5,
      BoundedRun c.model 6 c.call.state (exitFinalState c rdi s5) ∧
        MemFrame c.model c.call.state s5 c.frameSpan := by
  have hmin := c.minAddr
  let fp : Footprint Reg := ⟨fun r => r = .rsp ∨ r = .rbp ∨ r = .rcx, c.frameSpan, fun _ => False⟩
  let s4Sym :=
    (((((c.call.state.setReg .rsp (c.rsp0 - 8)).stored 8 (c.rsp0.toNat - 8) rbp0).setReg .rbp
              (c.rsp0 - 8)).setReg
          .rsp (c.rsp0 - 40)).setReg
      .rcx rdi)
  obtain ⟨s4, out4⟩ :=
    simExec_sound (sym' := s4Sym) ⟨c, fp, 0, 0, (exitInstrs.drop 0).take 4, c.call.state⟩
      ⟨at0, Nat.zero_le _, by simpa [BitVec.sub_zero] using hregs.rsp, c.slice_of_eq hinstrs 0 4, by
        simp only [exitInstrs, List.drop, List.take, stubBlockFits, stubInstrFits, fp,
          StubCtx.frameSpan, InSpan]
        exact ⟨⟨by simp, fun _ _ => by omega⟩, by simp, by simp, by simp, trivial⟩⟩
      (by
        simp [exitInstrs, simExec, simStep, stubNextSpOff, s4Sym, setReg_regs, hregs.rdi,
          hregs.rbp])
  dsimp only [fp, exitInstrs, List.drop, List.take, List.foldl, List.length, stubNextSpOff] at out4
  obtain ⟨s5, c5⟩ :=
    step_callThunk (off := 40) out4.atPc
      ⟨by
        rw [hinstrs]
        rfl, out4.rsp, by decide⟩
  have hmem05 : MemFrame c.model c.call.state s5 c.frameSpan :=
    (out4.pure.mem.weaken fun _ h => h).trans (c5.pure.mem.weakenSpan (by omega) (by omega))
  have hrsp5 : s5.regs .rsp = some (c.rsp0 - 48) := by simpa using c5.rspEq
  have hrcx5 : s5.regs .rcx = some rdi :=
    (c5.pure.regs .rcx (by simp)).trans (by simp [out4.equiv.1, s4Sym, setReg_regs])
  have hw5 : s5.world = c.call.state.world := c5.pure.world.trans out4.pure.world
  have hwin6 : c.step s5 = some (exitFinalState c rdi s5) := by
    rw [evalK32Exit c5 ⟨hmem05.regions, hrcx5⟩]
    simp [systemCall, linuxSyscall, c.syscalls, hw5, linuxSyscallArity, linuxBufferSlots,
      linuxSyscallExits, syscallArgRegs, SyscallSpec.perform, SyscallSpec.linux, keepWords,
      World.callExtern, SyscallBuffers.accessible, SyscallBuffers.addrArgs, SyscallBuffers.writes,
      SyscallBuffers.definedIn, setReg, exitEvent, exitFinalState]
  exact
    ⟨s5,
      (out4.pure.run.trans c5.pure.run).trans
        (BoundedRun.single (c.spIn_sub (k := 48) (by decide) hrsp5) hwin6
          (c.spIn_sub (k := 48) (by decide) (by simp [setReg, hrsp5]))),
      hmem05⟩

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
    rcases eb.instrsSpec with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hi⟩
    · omega
    · omega
    · exact hi
  obtain ⟨rdi, hrdi⟩ := Option.isSome_iff_exists.mp entered.args.rdiSome
  obtain ⟨rbp0, hrbp0⟩ := Option.isSome_iff_exists.mp (entered.saved .rbp (by simp))
  obtain ⟨s5, hrun, hmem⟩ := exit_run eb.at0 hinstrs ⟨eb.stk.rspEq, hrdi, hrbp0⟩
  let ev : Event := exitEvent eb.ctx rdi
  have hnot (a : Nat)
    (ha :
      a < ((eb.ctx.call.state.regs .rsp).getD 0).toNat - 128 ∨
        ((eb.ctx.call.state.regs .rsp).getD 0).toNat ≤ a) :
    ¬eb.ctx.frameSpan a := by
    simp only [eb.stk.rspEq, Option.getD_some, StubCtx.frameSpan, InSpan] at ha ⊢
    omega
  refine
    ⟨⟨6, exitFinalState eb.ctx rdi s5,
        ⟨[BitVec.ofNat 64 ev.answer.result], eb.ctx.call.state.mem,
          eb.ctx.call.state.world ++ [ev]⟩,
        ev⟩,
      (windowsRun_eq_runSteps ..).trans hrun.ran, show 6 ≤ 30 by decide, fun k mid hk hr' => by
      rw [show ((eb.ctx.call.state.regs .rsp).getD 0).toNat = eb.ctx.rsp0.toNat by
          simp [eb.stk.rspEq]]
      exact hrun.safeAt k mid hk ((windowsRun_eq_runSteps ..).symm.trans hr'), by
      rw [hnum, show (eb.ctx.call.state.regs .rdi).getD 0 = rdi by simp [hrdi]]
      simp [ev, exitEvent, StubCtx.env, withC, SyscallSpec.perform, SyscallSpec.linux,
        linuxBufferSlots, keepWords, World.callExtern, SyscallBuffers.accessible,
        SyscallBuffers.addrArgs, SyscallBuffers.writes],
      rfl, rfl, by simp [ev, hnum], hmem.regions, fun a ha => hmem.bytes a (hnot a ha), fun a ha =>
      by simpa [hnum, setReg_undef] using hmem.undef a (hnot a ha), fun hne => absurd hnum hne, by
      simp [hnum]⟩

/-! ## Symbolic `transferInstrs` proof -/

/-- Bundled setup for a `__mp_read` or `__mp_write` runtime stub call. This is a mix: the entry
bundle, call parameters, and saved register values are data, and the remaining fields are
proofs. -/
private structure TransferCtx where
  /-- entry stub execution bundle -/
  eb : EntryBundle
  /-- kernel32 function name, `"ReadFile"` or `"WriteFile"` -/
  fnName : String
  /-- transfer syscall argument words `fd`, `buf`, and `length` -/
  args : RuntimeCall.TransferWitness
  /-- entry `rbp` value -/
  rbp0 : BitVec 64
  /-- entry `rbx` value -/
  rbx0 : BitVec 64
  /-- entry `r12` value -/
  r120 : BitVec 64
  /-- Win32 standard handle word for stream `args.fd` -/
  handleWord : BitVec 64
  /-- `eb.ctx.call.number` and `fnName` match `0/"ReadFile"` or `1/"WriteFile"` -/
  fnMatches :
    (eb.ctx.call.number = 0 ∧ fnName = "ReadFile") ∨ (eb.ctx.call.number = 1 ∧ fnName = "WriteFile")
  /-- `eb.ctx.instrs` equals `transferInstrs fnName` -/
  instrsEq : eb.ctx.instrs = transferInstrs fnName
  /-- transfer argument preconditions -/
  argsOk : RuntimeCall.TransferArgs eb.ctx.call args
  /-- entry `rbp` holds `rbp0` -/
  rbpEq : eb.ctx.call.state.regs .rbp = some rbp0
  /-- entry `rbx` holds `rbx0` -/
  rbxEq : eb.ctx.call.state.regs .rbx = some rbx0
  /-- entry `r12` holds `r120` -/
  r12Eq : eb.ctx.call.state.regs .r12 = some r120
  /-- `stdHandles[fd]` equals `handleWord` -/
  handleAt : eb.ctx.call.loaded.stdHandles[args.fd.toNat]? = some handleWord.toNat
  /-- reverse lookup of `handleWord` in `stdHandles` yields `fd` -/
  handleIdx : eb.ctx.call.loaded.stdHandles.idxOf? handleWord.toNat = some args.fd.toNat

/-- Shorthand for `t.eb.ctx`. -/
private abbrev TransferCtx.ctx (t : TransferCtx) : StubCtx :=
  t.eb.ctx

/-- Instruction `k` of `t.ctx.instrs` matches `transferInstrs t.fnName`. -/
private theorem TransferCtx.instrAt (t : TransferCtx) (k : Nat) {i : Instr}
    (h : (transferInstrs t.fnName)[k]? = some i) : t.ctx.instrs[k]? = some i := by
  rw [t.instrsEq]
  exact h

/-- The transfer buffer is either empty or disjoint from `[rsp0 - 128, rsp0 + 8)`. -/
private theorem TransferCtx.bufDisjoint (t : TransferCtx) :
    t.args.length.toNat = 0 ∨
      t.args.buf.toNat + t.args.length.toNat ≤ t.eb.ctx.rsp0.toNat - 128 ∨
      t.eb.ctx.rsp0.toNat + 8 ≤ t.args.buf.toNat :=
  if hz : t.args.length.toNat = 0 then .inl hz
  else .inr (t.argsOk.disjoint t.eb.ctx.rsp0 t.eb.stk.rspEq (Nat.pos_of_ne_zero hz))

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
        [BitVec.ofNat 64 t.ctx.call.number, t.args.fd, t.args.buf, t.args.length] =
      some res.outcome
  /-- `systemCall` at `s17` yields `res.state` -/
  sysEq :
    systemCall t.ctx.env s17 t.ctx.call.number [t.args.fd, t.args.buf, t.args.length] =
      some res.state
  /-- world transition appends `[res.event]` and matches `res.state.world` -/
  worlds :
    res.outcome.world = t.ctx.call.state.world ++ [res.event] ∧ res.state.world = res.outcome.world
  /-- `res.event` is a syscall event for `t.ctx.call.number` -/
  evName : res.event.call.name = .syscall t.ctx.call.number
  /-- `rax` holds the syscall result word and other registers are preserved -/
  regs :
    res.state.regs .rax = some (BitVec.ofNat 64 res.event.answer.result) ∧
      ∀ r, r ≠ .rax → res.state.regs r = s17.regs r
  /-- the machine remains running -/
  exitNone : res.state.exitStatus = none
  /-- outside `[rsp0 - 128, rsp0)`, `res.state` matches `tTgt` -/
  keptTgt :
    MemFrame t.ctx.model
      (tTgt t.ctx.call.state res.outcome.mem t.ctx.call.number t.args.buf t.args.length) res.state
      t.ctx.frameSpan
  /-- memory and undefinedness outside `[buf, buf + len)` match `s17` -/
  bufFrame :
    MemFrame t.ctx.model s17 res.state
      (InSpan t.args.buf.toNat (t.args.buf.toNat + t.args.length.toNat))

/-- Evaluates `linuxSyscall` for `read` or `write` under `systemCall`'s register map. -/
private theorem sysCall_rw (t : TransferCtx) {s17 : MachState} {res : BitVec 64} {mem : Memory}
    {world : World}
    (hperf :
      SyscallSpec.linux.perform t.ctx.env.oracle s17.world s17.mem
          [BitVec.ofNat 64 t.ctx.call.number, t.args.fd, t.args.buf, t.args.length] =
        some ⟨[res], mem, world⟩) :
    linuxSyscall t.ctx.env.syscalls t.ctx.env.oracle s17.world s17.mem
        (fun r =>
          if r = .rax then some (BitVec.ofNat 64 t.ctx.call.number)
          else (syscallArgRegs.zip [t.args.fd, t.args.buf, t.args.length]).lookup r) =
      some
        ⟨res, mem, world, none, [t.args.fd.toNat, t.args.buf.toNat, t.args.length.toNat],
          SyscallSpec.linux.buffers t.ctx.call.number
            [t.args.fd.toNat, t.args.buf.toNat, t.args.length.toNat]⟩ := by
  have hm :
    (syscallArgRegs.take 3).mapM
        (fun r =>
          if r = .rax then some (BitVec.ofNat 64 t.ctx.call.number)
          else (syscallArgRegs.zip [t.args.fd, t.args.buf, t.args.length]).lookup r) =
      some [t.args.fd, t.args.buf, t.args.length] := by
    simp [syscallArgRegs, List.lookup, (by decide : (Reg.rsi == Reg.rdi) = false),
      (by decide : (Reg.rdx == Reg.rdi) = false), (by decide : (Reg.rdx == Reg.rsi) = false)]
  rw [t.ctx.syscalls]
  rcases t.fnMatches with ⟨h0, _⟩ | ⟨h1, _⟩ <;> rw [‹t.ctx.call.number = _›] at hm hperf ⊢ <;>
    simp [linuxSyscall, show (BitVec.ofNat 64 0).toNat = 0 from rfl,
      show (BitVec.ofNat 64 1).toNat = 1 from rfl, linuxSyscallArity, linuxBufferSlots,
      linuxSyscallExits, hm, hperf]

/-- `systemCall` for `read` at `s17` matches `SyscallSpec.linux.perform` on `t.ctx.call.state`. -/
private theorem transfer_systemCall_read (t : TransferCtx) {s17 : MachState}
    (hwld : s17.world = t.ctx.call.state.world)
    (hmem : MemFrame t.ctx.model t.ctx.call.state s17 t.ctx.frameSpan)
    (h0 : t.ctx.call.number = 0) : ∃ res : TransferCallRes, TransferSysOut t s17 res := by
  have hwB := t.argsOk.readWritable h0
  let e0 : Event :=
    ⟨⟨.syscall 0, [t.args.fd.toNat, t.args.length.toNat], []⟩,
      t.ctx.env.oracle t.ctx.call.state.world
        ⟨.syscall 0, [t.args.fd.toNat, t.args.length.toNat], []⟩⟩
  let s0 : MachState :=
    { s17.setReg .rax
        (BitVec.ofNat 64
          e0.answer.result) with
      mem := s17.mem.writeBytes t.args.buf.toNat (e0.answer.bytesOut.take t.args.length.toNat)
      world := t.ctx.call.state.world ++ [e0], exitStatus := none
      undef := (s17.markBytes t.args.buf.toNat t.args.length.toNat false).undef }
  have hperf (m : Memory) (hm : m.writable t.args.buf.toNat t.args.length.toNat = true) :
    SyscallSpec.linux.perform t.ctx.env.oracle t.ctx.call.state.world m
        [0#64, t.args.fd, t.args.buf, t.args.length] =
      some
        ⟨[BitVec.ofNat 64 e0.answer.result],
          m.writeBytes t.args.buf.toNat (e0.answer.bytesOut.take t.args.length.toNat),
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
    ⟨⟨⟨_, _, _⟩, e0, s0⟩, by
      rw [h0]
      exact hperf t.ctx.call.state.mem hwB, by
      rw [h0] at hl ⊢
      simp [systemCall, hl, SyscallSpec.linux, linuxBufferSlots, SyscallBuffers.definedIn,
        Buffer.ofSlot, Buffer.addr, setReg, markBytes, s0],
      ⟨rfl, rfl⟩, by rw [h0], ⟨by simp [s0, setReg], fun _ h => by simp [s0, setReg, h]⟩, rfl, ?_,
      ?_⟩
  · rw [h0]
    exact
      ⟨hmem.regions, fun a ha => by
        simp only [s0, tTgt, Memory.writeBytes, List.length_take, List.getD_eq_getElem?_getD]
        split
        · rfl
        · exact hmem.bytes a ha, fun a ha => by
        have hu : s17.undef a = t.ctx.call.state.undef a := hmem.undef a ha
        simp only [s0, markBytes, tTgt, true_and, hu]⟩
  · exact
      ⟨rfl, fun a hap => by
        simp only [s0, Memory.writeBytes]
        split
        · rename_i h
          have := Nat.min_le_left e0.answer.bytesOut.length t.args.length.toNat
          simp only [List.length_take] at h
          exact absurd ⟨h.1, by omega⟩ hap
        · rfl, fun a hap => by simp only [s0, markBytes, ite_eq_right hap]⟩

/-- `systemCall` for `write` at `s17` matches `SyscallSpec.linux.perform` on `t.ctx.call.state`. -/
private theorem transfer_systemCall_write (t : TransferCtx) {s17 : MachState}
    (hwld : s17.world = t.ctx.call.state.world)
    (hmem : MemFrame t.ctx.model t.ctx.call.state s17 t.ctx.frameSpan)
    (h1 : t.ctx.call.number = 1) : ∃ res : TransferCallRes, TransferSysOut t s17 res := by
  obtain ⟨hrB, huB⟩ := t.argsOk.writeReadable h1
  have hbufAgree :
    s17.mem.readBytes t.args.buf.toNat t.args.length.toNat =
        t.ctx.call.state.mem.readBytes t.args.buf.toNat t.args.length.toNat ∧
      s17.anyUndef t.args.buf.toNat t.args.length.toNat = false := by
    rcases t.bufDisjoint with hz | ha
    · simp [Memory.readBytes, MachState.anyUndef, hz]
    · have hap : ∀ i, i < t.args.length.toNat → ¬t.ctx.frameSpan (t.args.buf.toNat + i) :=
        fun _ _ hf' => by
        simp only [TransferCtx.ctx, StubCtx.frameSpan, InSpan] at hf'
        omega
      refine ⟨hmem.readBytes_apart hap, ?_⟩
      simpa [MachState.anyUndef, List.any_eq_true, List.mem_range] using fun i hi => by
        have hu :
          s17.undef (t.args.buf.toNat + i) = t.ctx.call.state.undef (t.args.buf.toNat + i) :=
          hmem.undef _ (hap i hi)
        rw [hu]
        have :=
          (List.any_eq_false.mp (by simpa [MachState.anyUndef] using huB)) i (List.mem_range.mpr hi)
        simpa using this
  let c1 : ExternCall :=
    ⟨.syscall 1, [t.args.fd.toNat, t.args.length.toNat],
      t.ctx.call.state.mem.readBytes t.args.buf.toNat t.args.length.toNat⟩
  let e1 : Event := ⟨c1, t.ctx.env.oracle t.ctx.call.state.world c1⟩
  let s1 : MachState :=
    { s17.setReg .rax (BitVec.ofNat 64 e1.answer.result) with
      world := t.ctx.call.state.world ++ [e1], exitStatus := none }
  have hperf (m : Memory) (hrm : m.readable t.args.buf.toNat t.args.length.toNat = true)
    (hrbm :
      m.readBytes t.args.buf.toNat t.args.length.toNat =
        t.ctx.call.state.mem.readBytes t.args.buf.toNat t.args.length.toNat) :
    SyscallSpec.linux.perform t.ctx.env.oracle t.ctx.call.state.world m
        [1#64, t.args.fd, t.args.buf, t.args.length] =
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
      ⟨rfl, rfl⟩, by rw [h1], ⟨by simp [s1, setReg], fun _ h => by simp [s1, setReg, h]⟩, rfl,
      ⟨hmem.regions, hmem.bytes, fun a ha => by simpa [s1, setReg, tTgt, h1] using hmem.undef a ha⟩,
      ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩⟩

/-! ## Prefix execution for prologue, `GetStdHandle`, and transfer arguments -/

/-- Combined footprint of instructions 0..15 covering the prologue, `GetStdHandle`, and argument
setup. -/
private abbrev prefixFp (c : StubCtx) : Footprint Reg :=
  ⟨fun r => r ∈ win64Volatile ∨ r = .rax ∨ r = .rsp ∨ r = .rbp ∨ r = .rbx ∨ r = .r12,
    InSpan (c.rsp0.toNat - 80) c.rsp0.toNat, c.shadowSpan⟩

/-- Footprint of instructions 9..15 for `GetStdHandle` and argument setup, disjoint from saved
callee-saved slots `[rsp0 - 24, rsp0)`. -/
private abbrev argsFp (c : StubCtx) : Footprint Reg :=
  ⟨fun r => r ∈ win64Volatile ∨ r = .rax ∨ r = .rsp, InSpan (c.rsp0.toNat - 80) (c.rsp0.toNat - 32),
    c.shadowSpan⟩

/-- Symbolic state at instruction 9 after the 9-instruction prologue of `transferInstrs`. -/
private abbrev prologueSym (t : TransferCtx) : MachState :=
  (((((push3State t.ctx.rsp0 t.ctx.call.state t.rbp0 t.rbx0 t.r120).setReg .rsp
                    (t.ctx.rsp0 - 72)).setReg
                .rbx t.args.buf).setReg
            .r12 t.args.length).setReg
        .rcx (BitVec.ofNat 64 (2 ^ 64 - 10))).setReg
    .rcx (BitVec.ofNat 64 (2 ^ 64 - 10) - t.args.fd)

/-- Outcome of running instructions 0..15 for prologue, `GetStdHandle`, and argument setup in 17
Windows steps. This is proof-only evidence. -/
private structure PrefixOut (t : TransferCtx) (s16 : MachState) : Prop where
  /-- 17-step pure run under `prefixFp` -/
  pure : PureRun t.ctx.model (prefixFp t.ctx) 17 t.ctx.call.state s16
  /-- live invariants at instruction 16 -/
  at16 : AtPc t.ctx 16 s16
  /-- `rsp` holds `rsp0 - 72` -/
  rspEq : s16.regs .rsp = some (t.ctx.rsp0 - 72)
  /-- `rcx` holds `handleWord` -/
  rcxEq : s16.regs .rcx = some t.handleWord
  /-- `rdx` holds `buf` -/
  rdxEq : s16.regs .rdx = some t.args.buf
  /-- `r8` holds `len` -/
  r8Eq : s16.regs .r8 = some t.args.length
  /-- `r9` holds the byte-count slot address `rsp0 - 32` -/
  r9Eq : s16.regs .r9 = some (BitVec.ofNat 64 (t.ctx.rsp0.toNat - 32))
  /-- fifth stack argument `lpOverlapped` at `rsp0 - 40` is zero -/
  savedZero : s16.loadAt 8 (t.ctx.rsp0.toNat - 40) = some (some 0)
  /-- saved `rbp`, `rbx`, and `r12` read back from `rsp0 - 8`, `rsp0 - 16`, and `rsp0 - 24` -/
  savedCallee : SavedCalleeLoads t.ctx s16 t.rbp0 t.rbx0 t.r120

/-- Runs instructions 0..8 symbolically via `simExec_sound`. -/
private theorem transfer_prologue (t : TransferCtx) :
    ∃ s9, StubBlockOut t.ctx (prefixFp t.ctx) 0 72 9 t.ctx.call.state s9 (prologueSym t) := by
  have hmin := t.ctx.minAddr
  exact
    simExec_sound
      ⟨t.ctx, prefixFp t.ctx, 0, 0, ((transferInstrs t.fnName).drop 0).take 9, t.ctx.call.state⟩
      ⟨t.eb.at0, Nat.zero_le _, by simpa [BitVec.sub_zero] using t.eb.stk.rspEq,
        t.ctx.slice_of_eq t.instrsEq 0 9, by
        simp only [transferInstrs, List.drop, List.take, stubBlockFits, stubInstrFits,
          stubNextSpOff, prefixFp, win64Volatile, InSpan]
        exact
          ⟨⟨by simp, fun a ha => by omega⟩, by simp, ⟨by simp, fun a ha => by omega⟩,
            ⟨by simp, fun a ha => by omega⟩, by simp, by simp, by simp, by simp, by simp, trivial⟩⟩
      (by
        simp [transferInstrs, simExec, simStep, stubNextSpOff, prologueSym, push3State, setReg_regs,
          t.rbpEq, t.rbxEq, t.r12Eq, t.argsOk.fdEq, t.argsOk.bufEq, t.argsOk.lenEq])

/-- Runs instructions 0..15 of `transferInstrs` in 17 Windows steps, yielding `PrefixOut`. -/
private theorem transfer_prefix (t : TransferCtx) : ∃ s16, PrefixOut t s16 := by
  have hmin := t.ctx.minAddr
  obtain ⟨s9, out9⟩ := transfer_prologue t
  obtain ⟨s10, c10⟩ := step_callThunk (off := 72) out9.atPc ⟨t.instrAt 9 rfl, out9.rsp, by decide⟩
  obtain ⟨r911, at10⟩ :=
    evalK32GetStd c10
      ⟨(c10.pure.regs .rcx (by simp)).trans (by simp [out9.equiv.1, prologueSym, setReg_regs]),
        t.argsOk.fdLt, t.handleAt, c10.pure.exitStatus.trans out9.atPc.running,
        c10.pure.mem.regions.trans out9.atPc.regions⟩
  let s11 :=
    win64Return s10 t.handleWord (t.ctx.rsp0 - 72) (t.ctx.pcAddr 10) (t.ctx.rsp0 - 80).toNat
  have hrsp11 : s11.regs .rsp = some (t.ctx.rsp0 - 72) := by simp [s11, win64Return, setReg]
  have hrbx11 : s11.regs .rbx = some t.args.buf :=
    (r911.regs .rbx (by simp [win64Volatile])).trans
      (by simp [out9.equiv.1, prologueSym, setReg_regs])
  have hr1211 : s11.regs .r12 = some t.args.length :=
    (r911.regs .r12 (by simp [win64Volatile])).trans
      (by simp [out9.equiv.1, prologueSym, setReg_regs])
  let sSym :=
    (((((s11.setReg .rcx t.handleWord).setReg .rdx t.args.buf).setReg .r8 t.args.length).setReg .r9
              (BitVec.ofNat 64 (t.ctx.rsp0.toNat - 32))).setReg
          .rax 0).stored
      8 (t.ctx.rsp0.toNat - 40) 0
  obtain ⟨s16, out16⟩ :=
    simExec_sound (sym' := sSym)
      ⟨t.ctx, argsFp t.ctx, 10, 72, ((transferInstrs t.fnName).drop 10).take 6, s11⟩
      ⟨at10, show 72 ≤ 128 by decide, hrsp11, t.ctx.slice_of_eq t.instrsEq 10 6, by
        simp only [transferInstrs, List.drop, List.take, stubBlockFits, stubInstrFits,
          stubNextSpOff, argsFp, win64Volatile, InSpan]
        exact ⟨by simp, by simp, by simp, by simp, by simp, fun _ _ => by omega, trivial⟩⟩
      (by
        simp [transferInstrs, simExec, simStep, stubNextSpOff, sSym, setReg_regs,
          show s11.regs .rax = some t.handleWord by simp [s11, win64Return, setReg], hrbx11,
          hr1211])
  have r916 := r911.seqSame out16.pure
  have hload9 (a : Nat) (hlo : t.ctx.rsp0.toNat - 24 ≤ a) :
    s16.loadAt 8 a = (push3State t.ctx.rsp0 t.ctx.call.state t.rbp0 t.rbx0 t.r120).loadAt 8 a := by
    rw [memFrame_loadAt r916.mem fun _ _ h => by
        simp only [InSpan] at h
        omega,
      out9.equiv.loadAt]
    simp only [prologueSym, loadAt_setReg]
  have hsaved := push3_loads (c := t.ctx) t.rbp0 t.rbx0 t.r120
  refine
    ⟨s16,
      out9.pure.seqSame
        (r916.weaken
          ⟨fun _ hr => by rcases hr with h | h | h <;> simp [h], fun _ ha => by
            simp only [InSpan] at ha ⊢
            omega, fun _ h => h⟩),
      out16.atPc, by simp [out16.equiv.1, sSym, setReg_regs, hrsp11], by
      simp [out16.equiv.1, sSym, setReg_regs], by simp [out16.equiv.1, sSym, setReg_regs], by
      simp [out16.equiv.1, sSym, setReg_regs], by simp [out16.equiv.1, sSym, setReg_regs], by
      rw [out16.equiv.loadAt]
      exact
        MachState.loadAt_stored_same8 _ 0
          (by
            simp only [writable_setReg]
            exact t.ctx.writable_of at10.regions (by omega) (by omega)),
      ⟨(hload9 _ (by omega)).trans hsaved.at8, (hload9 _ (by omega)).trans hsaved.at16,
        (hload9 _ (by omega)).trans hsaved.at24⟩⟩

/-! ## Kernel32 I/O call and epilogue -/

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
        [BitVec.ofNat 64 t.ctx.call.number, t.args.fd, t.args.buf, t.args.length] =
      some res.outcome
  /-- world transition appends `[res.event]` and matches `res.state.world` -/
  worlds :
    res.outcome.world = t.ctx.call.state.world ++ [res.event] ∧ res.state.world = res.outcome.world
  /-- `res.event` is a syscall event for `t.ctx.call.number` -/
  evName : res.event.call.name = .syscall t.ctx.call.number
  /-- outside `[rsp0 - 128, rsp0)`, `res.state` matches `tTgt` -/
  keptTgt :
    MemFrame t.ctx.model
      (tTgt t.ctx.call.state res.outcome.mem t.ctx.call.number t.args.buf t.args.length) res.state
      t.ctx.frameSpan
  /-- outside `[rsp0 - 80, rsp0 - 28) ∪ [buf, buf + len)`, `res.state` agrees with `s16` -/
  ioFrame :
    MemFrame t.ctx.model s16 res.state
      (fun a =>
        InSpan (t.ctx.rsp0.toNat - 80) (t.ctx.rsp0.toNat - 28) a ∨
          InSpan t.args.buf.toNat (t.args.buf.toNat + t.args.length.toNat) a)
  /-- 32-bit byte count reads back from `rsp0 - 32` -/
  loadCount :
    res.state.loadAt 4 (t.ctx.rsp0.toNat - 32) =
      some (some (BitVec.ofNat 64 (res.event.answer.result % 2 ^ 32)))
  /-- `rsp` holds `rsp0 - 72` and non-volatile registers match `s16` -/
  regs :
    res.state.regs .rsp = some (t.ctx.rsp0 - 72) ∧
      ∀ r, ¬(r ∈ win64Volatile ∨ r = .rax ∨ r = .rsp) → res.state.regs r = s16.regs r
  /-- defined bytes outside `[rsp0 - 72, rsp0 - 40)` stay defined when entry is all-defined -/
  undefOutside :
    ∀ x, ¬t.ctx.shadowSpan x → (∀ a, t.ctx.call.state.undef a = false) → res.state.undef x = false

/-- Post-syscall state after writing the 32-bit byte count to `[rsp0 - 32]`. -/
private abbrev ioCounted (t : TransferCtx) (sysRes : TransferCallRes) : MachState :=
  sysRes.state.stored 4 (t.ctx.rsp0 - 32).toNat (BitVec.ofNat 64 sysRes.event.answer.result)

/-- Preconditions for `transfer_io_undef` showing byte `x` stays defined across the prefix, thunk
call, and I/O system call. This is proof-only evidence. -/
private structure IoUndefReady (t : TransferCtx) (s16 s17 : MachState) (sysRes : TransferCallRes)
    (x : Nat) : Prop where
  /-- prefix execution outcome at `s16` -/
  pref : PrefixOut t s16
  /-- thunk entry outcome at `s17` -/
  thunk : CallThunkOut t.ctx 16 t.fnName 72 s16 s17
  /-- I/O system call outcome at `sysRes` -/
  sys : TransferSysOut t s17 sysRes
  /-- `x` lies outside the 32-byte Win64 shadow space -/
  outShadow : ¬t.ctx.shadowSpan x
  /-- every byte in entry memory is defined -/
  allDef : ∀ a, t.ctx.call.state.undef a = false

/-- Definedness outside `[rsp0 - 72, rsp0 - 40)` holds after the I/O kernel32 call when every
entry byte is defined. -/
private theorem transfer_io_undef {t : TransferCtx} {s16 s17 : MachState} {sysRes : TransferCallRes}
    {x : Nat} (h : IoUndefReady t s16 s17 sysRes x) : (ioCounted t sysRes).undef x = false := by
  have hcalledDef : sysRes.state.undef x = false := by
    by_cases hb : InSpan t.args.buf.toNat (t.args.buf.toNat + t.args.length.toNat) x
    · have hnot : ¬t.ctx.frameSpan x := by
        simp only [TransferCtx.ctx, StubCtx.frameSpan, InSpan] at hb ⊢
        rcases t.bufDisjoint with hz | hlo | hhi <;> omega
      have hu := h.sys.keptTgt.undef x hnot
      dsimp only at hu
      rw [hu]
      simp only [tTgt]
      split
      · rfl
      · exact h.allDef x
    · have hu := h.sys.bufFrame.undef x hb
      dsimp only at hu
      rw [hu]
      exact h.thunk.pure.undefPres x (by simp) (h.pref.pure.undefPres x h.outShadow (h.allDef x))
  simp only [ioCounted, MachState.stored_undef]
  split
  · rfl
  · exact hcalledDef

/-- Evaluates `kernel32Call` on `"ReadFile"` or `"WriteFile"` from thunk entry `s17`. -/
private theorem transfer_io_k32 (t : TransferCtx) {s16 s17 : MachState} (pref : PrefixOut t s16)
    (c17 : CallThunkOut t.ctx 16 t.fnName 72 s16 s17) {sysRes : TransferCallRes}
    (sys : TransferSysOut t s17 sysRes) :
    sysRes.state.storeAt 4 (t.ctx.rsp0 - 32).toNat (sysRes.state.regs .rax) =
        some (ioCounted t sysRes) ∧
      t.ctx.step s17 =
        some
          (win64Return (ioCounted t sysRes) 1 (t.ctx.rsp0 - 72) (t.ctx.pcAddr 17)
            (t.ctx.rsp0 - 80).toNat) := by
  have hmin := t.ctx.minAddr
  have h80 : (t.ctx.rsp0 - 80).toNat = t.ctx.rsp0.toNat - 80 := sub_toNat t.ctx.rsp0 80 (by omega)
  have h32 : (t.ctx.rsp0 - 32).toNat = t.ctx.rsp0.toNat - 32 := sub_toNat t.ctx.rsp0 32 (by omega)
  have hst :
    sysRes.state.storeAt 4 (t.ctx.rsp0 - 32).toNat (sysRes.state.regs .rax) =
      some (ioCounted t sysRes) := by
    rw [sys.regs.1]
    exact
      MachState.storeAt_some _
        (by
          rw [h32]
          exact
            t.ctx.writable_of
              (sys.bufFrame.regions.trans (c17.pure.mem.regions.trans pref.at16.regions)) (by omega)
              (by omega))
  have hz17 : s17.loadAt 8 ((t.ctx.rsp0 - 80).toNat + 40) = some (some 0) := by
    rw [h80, show t.ctx.rsp0.toNat - 80 + 40 = t.ctx.rsp0.toNat - 40 by omega]
    exact
      (memFrame_loadAt c17.pure.mem fun _ _ h => by
            simp only [InSpan] at h
            omega).trans
        pref.savedZero
  have hr917 : s17.regs .r9 = some (t.ctx.rsp0 - 32) :=
    (c17.pure.regs .r9 (by simp)).trans
      (pref.r9Eq.trans
        (congrArg some
          (BitVec.eq_of_toNat_eq
            (by
              have := t.ctx.rsp0.isLt
              simp [BitVec.toNat_sub]
              omega))))
  have hrcx17 : s17.regs .rcx = some t.handleWord := (c17.pure.regs .rcx (by simp)).trans pref.rcxEq
  have hrdx17 : s17.regs .rdx = some t.args.buf := (c17.pure.regs .rdx (by simp)).trans pref.rdxEq
  have hr817 : s17.regs .r8 = some t.args.length := (c17.pure.regs .r8 (by simp)).trans pref.r8Eq
  refine ⟨hst, c17.stepKernel.trans ?_⟩
  rcases t.fnMatches with ⟨h0, hfn⟩ | ⟨h1, hfn⟩ <;>
    · have hsys := sys.sysEq
      rw [‹t.ctx.call.number = _›] at hsys
      rw [hfn]
      simp only [kernel32Call, bind, pure,
        show s17.regs .rsp = some (t.ctx.rsp0 - 80) by simpa using c17.rspEq,
        show
            (decide ((t.ctx.rsp0 - 80).toNat % 16 ≠ 8) ||
                !s17.mem.writable ((t.ctx.rsp0 - 80).toNat + 8) 32) =
              false
            from
            t.ctx.k32Guard_false (off := 72) (c17.pure.mem.regions.trans pref.at16.regions)
              (.inr rfl),
        Bool.false_eq_true, ↓reduceIte, c17.popEq, Option.bind_some, hrcx17, t.handleIdx, hr817,
        hz17, ne_eq, not_true_eq_false, hrdx17,
        show BitVec.ofNat 64 (t.args.length.toNat % 2 ^ 32) = t.args.length from
            BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt t.argsOk.lenLt]),
        BitVec.ofNat_toNat, BitVec.setWidth_eq,
        show (if "WriteFile" = "ReadFile" then 0 else 1) = 1 from rfl, hsys, hr917, hst,
        show t.ctx.rsp0 - 80 + 8 = t.ctx.rsp0 - 72 by
            simpa using bv_sub_add t.ctx.rsp0 80 8 (by omega) (by omega),
        win64Return]

/-- Executes `call ReadFile` or `call WriteFile` from `s16` to `s18` via `evalKernel32Call`. -/
private theorem transfer_ioCall (t : TransferCtx) {s16 : MachState} (pref : PrefixOut t s16) :
    ∃ res : TransferCallRes, IoOut t s16 res := by
  have hmin := t.ctx.minAddr
  have h32 : (t.ctx.rsp0 - 32).toNat = t.ctx.rsp0.toNat - 32 := sub_toNat t.ctx.rsp0 32 (by omega)
  obtain ⟨s17, c17⟩ :=
    step_callThunk (off := 72) pref.at16 ⟨t.instrAt 16 rfl, pref.rspEq, by decide⟩
  have hmem17 : MemFrame t.ctx.model t.ctx.call.state s17 t.ctx.frameSpan :=
    (pref.pure.mem.weakenSpan (by omega) (by omega)).trans
      (c17.pure.mem.weakenSpan (by omega) (by omega))
  obtain ⟨sysRes, sys⟩ :=
    t.fnMatches.elim
      (fun h => transfer_systemCall_read t (c17.pure.world.trans pref.pure.world) hmem17 h.1)
      (fun h => transfer_systemCall_write t (c17.pure.world.trans pref.pure.world) hmem17 h.1)
  obtain ⟨hst, hwin18⟩ := transfer_io_k32 t pref c17 sys
  let k : K32ReturnSite := ⟨t.ctx, 16, t.fnName, 1, s16, s17, ioCounted t sysRes⟩
  have hfCount :
    MemFrame t.ctx.model sysRes.state (ioCounted t sysRes)
      (InSpan (t.ctx.rsp0.toNat - 32) (t.ctx.rsp0.toNat - 28)) :=
    (MemFrame.of_writeNat (m := t.ctx.model) (src := sysRes.state) (dst := ioCounted t sysRes)
          (addr := (t.ctx.rsp0 - 32).toNat) (count := 4) (val :=
          (BitVec.ofNat 64 sysRes.event.answer.result).toNat) rfl
          (MachState.stored_undef sysRes.state 4 (t.ctx.rsp0 - 32).toNat
            (BitVec.ofNat 64 sysRes.event.answer.result))).weakenSpan
      (by omega) (by omega)
  have hregSys : sysRes.state.mem.regions = t.ctx.call.state.mem.regions :=
    sys.bufFrame.regions.trans (c17.pure.mem.regions.trans pref.at16.regions)
  have hk :=
    evalKernel32Call k c17 hwin18
      ⟨sys.exitNone,
        codePlaced_of_kept c17.placed
          ((memKept_of_systemCall sys.sysEq).trans (MemKept.of_storeAt hst).1),
        hfCount.regions.trans hregSys⟩
  have hsh : MemFrame t.ctx.model (ioCounted t sysRes) k.final t.ctx.shadowSpan := hk.shadowFrame
  refine
    ⟨⟨sysRes.outcome, sysRes.event, k.final⟩, hk.run, hk.atNext, sys.perform, sys.worlds,
      sys.evName,
      sys.keptTgt.trans
        ((hfCount.weakenSpan (by omega) (by omega)).trans (hsh.weakenSpan (by omega) (by omega))),
      ((c17.pure.mem.weakenSpan (by omega) (by omega)).weaken fun _ => .inl).trans <|
        (sys.bufFrame.weaken fun _ => .inr).trans <|
        ((hfCount.weakenSpan (by omega) (by omega)).weaken fun _ => .inl).trans
          ((hsh.weakenSpan (by omega) (by omega)).weaken fun _ => .inl),
      ?_,
      ⟨hk.rspEq, fun r hr =>
        (hk.otherRegs r hr).trans
          ((sys.regs.2 r (fun h => hr (.inr (.inl h)))).trans
            (c17.pure.regs r (fun h => hr (.inr (.inr h)))))⟩,
      fun x hx hdef => hk.undefOut x hx (transfer_io_undef ⟨pref, c17, sys, hx, hdef⟩)⟩
  rw [memFrame_loadAt hsh fun _ _ h => by
      simp only [StubCtx.shadowSpan, InSpan] at h
      omega,
    ← h32]
  have hw32 : sysRes.state.mem.writable (t.ctx.rsp0 - 32).toNat 4 = true := by
    rw [h32]
    exact t.ctx.writable_of hregSys (by omega) (by omega)
  simpa [ioCounted, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)] using
    loadAt_stored_same4 sysRes.state (BitVec.ofNat 64 sysRes.event.answer.result) hw32

/-- Runs instructions 17..26 symbolically via `simExec_sound` using `evalEpilogue10`. -/
private theorem transfer_epilogue_step (t : TransferCtx) {s16 : MachState} {ioRes : TransferCallRes}
    (pref : PrefixOut t s16) (hio : IoOut t s16 ioRes) :
    ∃ s27,
      StubBlockOut t.ctx
          ⟨fun r => r = .rax ∨ r = .rcx ∨ r = .rsp ∨ r = .r12 ∨ r = .rbx ∨ r = .rbp,
            t.ctx.shadowSpan, fun _ => False⟩
          17 0 10 ioRes.state s27
          (pop3State t.ctx.rsp0
            ((scrub4 t.ctx.rsp0
                  (ioRes.state.setReg .rax
                    (BitVec.ofNat 64 (ioRes.event.answer.result % 2 ^ 32)))).setReg
              .rsp (t.ctx.rsp0 - 24))
            t.r120 t.rbx0 t.rbp0) ∧
        s27.loadAt 8 t.ctx.rsp0.toNat = some (some t.eb.retAddr) := by
  have hmin := t.ctx.minAddr
  let fp : Footprint Reg :=
    ⟨fun r => r = .rax ∨ r = .rcx ∨ r = .rsp ∨ r = .r12 ∨ r = .rbx ∨ r = .rbp, t.ctx.shadowSpan,
      fun _ => False⟩
  have hload16 (a : Nat) (hlo : t.ctx.rsp0.toNat - 24 ≤ a) (hhi : a + 8 ≤ t.ctx.rsp0.toNat + 8) :
    ioRes.state.loadAt 8 a = s16.loadAt 8 a :=
    memFrame_loadAt hio.ioFrame fun _ _ h => by
      dsimp only [TransferCtx.ctx] at hlo hhi
      rcases h with h | h <;> simp only [TransferCtx.ctx, InSpan] at h
      · omega
      · rcases t.bufDisjoint with hz | h1 | h2 <;> omega
  obtain ⟨s27, out⟩ :=
    simExec_sound ⟨t.ctx, fp, 17, 72, ((transferInstrs t.fnName).drop 17).take 10, ioRes.state⟩
      ⟨hio.at17, show 72 ≤ 128 by decide, hio.regs.1, t.ctx.slice_of_eq t.instrsEq 17 10, by
        simp only [transferInstrs, List.drop, List.take, stubBlockFits, stubInstrFits,
          stubNextSpOff, fp, StubCtx.shadowSpan, InSpan]
        exact
          ⟨by simp, by simp, fun _ h => by omega, fun _ h => by omega, fun _ h => by omega,
            fun _ h => by omega, by simp, ⟨by simp, by simp⟩, ⟨by simp, by simp⟩,
            ⟨by simp, by simp⟩, trivial⟩⟩
      (evalEpilogue10 (c := t.ctx) (fnName := t.fnName) hio.loadCount
        ⟨(hload16 _ (by omega) (by omega)).trans pref.savedCallee.at8,
          (hload16 _ (by omega) (by omega)).trans pref.savedCallee.at16,
          (hload16 _ (by omega) (by omega)).trans pref.savedCallee.at24⟩)
  exact
    ⟨s27, out,
      (memFrame_loadAt out.pure.mem fun _ _ h => by
            change t.ctx.rsp0.toNat - 72 ≤ _ ∧ _ < t.ctx.rsp0.toNat - 40 at h
            omega).trans <|
        (hload16 t.ctx.rsp0.toNat (by omega) (by omega)).trans <|
        (memFrame_loadAt pref.pure.mem fun _ _ h => by
              simp only [InSpan] at h
              omega).trans
          t.eb.stk.retLoaded⟩

/-- Completes instructions 17..27 with `step_ret`, producing a 30-step `RuntimeCall.Realised`
witness directly. -/
private theorem transfer_epilogue_realises (t : TransferCtx) {s16 : MachState}
    {ioRes : TransferCallRes} (pref : PrefixOut t s16) (hio : IoOut t s16 ioRes) :
    ∃ final,
      windowsRun t.ctx.env t.ctx.call.loaded 30 t.ctx.call.state = some final ∧
        RuntimeCall.Realised
          ⟨t.ctx.call.number, t.ctx.env, t.ctx.call.loaded, t.ctx.call.placement, t.ctx.call.state⟩
          30 final ioRes.outcome ioRes.event := by
  have hmin := t.ctx.minAddr
  have hne60 : t.ctx.call.number ≠ 60 := by
    dsimp only [TransferCtx.ctx]
    rcases t.fnMatches with ⟨h0, _⟩ | ⟨h1, _⟩ <;> omega
  obtain ⟨s27, out, hret27⟩ := transfer_epilogue_step t pref hio
  let final : MachState := { s27.setReg .rsp (t.ctx.rsp0 + 8) with rip := t.eb.retAddr }
  have hrun30 : BoundedRun t.ctx.model 30 t.ctx.call.state final :=
    (pref.pure.run.trans hio.run).trans
      (out.pure.run.trans
        (step_ret out.atPc
          ⟨t.instrAt 27 rfl, by simpa [BitVec.sub_zero] using out.rsp, hret27, t.eb.stk.maxAddr⟩))
  have hnot (a : Nat)
    (ha :
      a < ((t.ctx.call.state.regs .rsp).getD 0).toNat - 128 ∨
        ((t.ctx.call.state.regs .rsp).getD 0).toNat ≤ a) :
    ¬t.ctx.frameSpan a := by
    simp only [TransferCtx.ctx, t.eb.stk.rspEq, Option.getD_some, StubCtx.frameSpan, InSpan] at ha ⊢
    omega
  have hfinalFrame :
    MemFrame t.ctx.model
      (tTgt t.ctx.call.state ioRes.outcome.mem t.ctx.call.number t.args.buf t.args.length) final
      t.ctx.frameSpan :=
    hio.keptTgt.trans
      ((⟨out.pure.mem.regions, out.pure.mem.bytes, out.pure.mem.undef⟩ :
            MemFrame t.ctx.model ioRes.state final t.ctx.shadowSpan).weakenSpan
        (by omega) (by omega))
  refine
    ⟨final, (windowsRun_eq_runSteps ..).trans hrun30.ran, Nat.le_refl _, fun k mid hk hr' => by
      rw [show ((t.ctx.call.state.regs .rsp).getD 0).toNat = t.ctx.rsp0.toNat by
          simp [t.eb.stk.rspEq]]
      exact hrun30.safeAt k mid hk ((windowsRun_eq_runSteps ..).symm.trans hr'), by
      simpa [hne60, t.argsOk.fdEq, t.argsOk.bufEq, t.argsOk.lenEq] using hio.perform, hio.worlds.1,
      out.pure.world.trans hio.worlds.2, hio.evName, out.pure.mem.regions.trans hio.at17.regions,
      fun a ha' => by simpa [tTgt] using hfinalFrame.bytes a (hnot a ha'), fun a ha' => by
      simpa [tTgt, t.argsOk.bufEq, t.argsOk.lenEq] using hfinalFrame.undef a (hnot a ha'),
      fun _ hdef a => by
      by_cases hsh : t.ctx.shadowSpan a
      · simp only [final, setReg_undef, out.equiv.2.2, pop3State]
        exact scrub4_undef_shadow _ hsh
      · exact out.pure.undefPres a (by simp) (hio.undefOutside a hsh hdef), by
      simp only [hne60, ↓reduceIte]
      refine
        ⟨out.pure.exitStatus.trans hio.at17.running, by
          simpa [t.eb.stk.rspEq] using t.eb.stk.retLoaded, by
          simp [t.eb.stk.rspEq, final, setReg_regs], fun hsmall => by
          simp [final, setReg_regs, out.equiv.1, pop3State, scrub4, Nat.mod_eq_of_lt hsmall],
          fun reg hreg => ?_⟩
      cases reg with
      | rbp
      | rbx
      | r12 => simp [final, setReg_regs, out.equiv.1, pop3State, t.rbpEq, t.rbxEq, t.r12Eq]
      | r13
      | r14
      | r15 =>
        exact
          (by simp [final, setReg_regs] : final.regs _ = s27.regs _).trans
            ((out.pure.regs _ (by simp)).trans
              ((hio.regs.2 _ (by decide)).trans (pref.pure.regs _ (by simp [win64Volatile]))))
      | _ => simp [calleeSaved] at hreg⟩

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
    rcases eb.instrsSpec with ⟨h0, hi⟩ | ⟨h1, hi⟩ | ⟨h60, _⟩ <;> rcases htf with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hi
    · omega
    · omega
    · exact hi
    · omega
    · omega
  obtain ⟨tw, targs⟩ := entered.args.transfer hne60
  obtain ⟨rbp0, hrbp0⟩ := Option.isSome_iff_exists.mp (entered.saved .rbp (by simp))
  obtain ⟨rbx0, hrbx0⟩ := Option.isSome_iff_exists.mp (entered.saved .rbx (by simp [calleeSaved]))
  obtain ⟨r120, hr120⟩ := Option.isSome_iff_exists.mp (entered.saved .r12 (by simp [calleeSaved]))
  have hlen3 : eb.ctx.call.loaded.stdHandles.length = 3 := entered.handles.lengthEq
  have hfdLt := targs.fdLt
  let h := BitVec.ofNat 64 eb.ctx.call.loaded.stdHandles[tw.fd.toNat]
  have hhN : h.toNat = eb.ctx.call.loaded.stdHandles[tw.fd.toNat] := by
    have hlt :=
      entered.handles.lt64 _
        (List.getElem_mem (l := eb.ctx.call.loaded.stdHandles) (n := tw.fd.toNat) (by omega))
    simp [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  exact ⟨⟨{
          eb, fnName := tf, args := tw, rbp0, rbx0, r120, handleWord := h, fnMatches := htf
          instrsEq := hinstrs, argsOk := targs, rbpEq := hrbp0, rbxEq := hrbx0, r12Eq := hr120
          handleAt := by
            rw [hhN]
            exact List.getElem?_eq_getElem (by omega)
          handleIdx := by
            rw [hhN]
            exact
              list_idxOf?_getElem eb.ctx.call.loaded.stdHandles tw.fd.toNat entered.handles.nodup
                (by omega) },
        rfl, rfl⟩⟩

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
  obtain ⟨s16, pref⟩ := transfer_prefix t
  obtain ⟨ioRes, hio⟩ := transfer_ioCall t pref
  obtain ⟨final, hrun, hr⟩ := transfer_epilogue_realises t pref hio
  exact ⟨⟨30, final, ioRes.outcome, ioRes.event⟩, hrun, hr⟩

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
  obtain ⟨_, hcode⟩ := entered.code
  rcases runtimeFns_spec hcode.service hcode.runtimeFn with ⟨h0, _, _⟩ | ⟨h1, _, _⟩ | ⟨h60, _, _⟩
  · simpa [withC, call0] using
      transfer_realises (call := call0) (cEntries := call.env.cEntries) (tf := "ReadFile") entered
        hnoC (.inl ⟨h0, rfl⟩)
  · simpa [withC, call0] using
      transfer_realises (call := call0) (cEntries := call.env.cEntries) (tf := "WriteFile") entered
        hnoC (.inr ⟨h1, rfl⟩)
  · simpa [withC, call0] using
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
  · exact .inl (by simpa [h60] using hr.finish)
  · exact .inr (by simpa [h60] using hr.finish)

end Millipede.X64
