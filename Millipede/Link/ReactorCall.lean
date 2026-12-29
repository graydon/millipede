module

public import Millipede.Link.Reactor

/-!
# The reactor's call of a callee

`ReactorCode.call_enters` runs the reactor's call of `init` or `step` on any target whose calls
leave the return address in `retBytes` of stack or in a register: from a state in the reactor's
frame, at a `call` instruction of the reactor's code whose first argument register holds the root's
address, one machine step enters the callee under the C convention, as `Entered` says. It is the
target's `Patterns.call_step` read at the reactor's code, so a target that has proved its patterns
proves the call of its reactor by it. What a target adds is the instructions before the call, which
put the root's address in the argument register.
-/

namespace Millipede.Link

open Millipede.Backend (inRange)
open Millipede.Backend.SelTarget (SpWithin SpIn codeAddr MemKept)

namespace ReactorCode

variable {L : LinkTarget} {run : HeadlineRun}

/-- Proof-only outcome of one reactor `call` step entering `callee`. -/
public structure CallEntersOutcome (code : ReactorCode L run) (callee : Callee) (state : L.State)
    (pc : Nat) (entry : L.State) : Prop where
  /-- the call instruction steps to `entry` -/
  stepped : L.step (run.env L) state = some entry
  /-- `entry` satisfies `Entered` -/
  entered : code.Entered callee (codeAddr code.placement code.asm (pc + 1) L.wordBits) entry
  /-- the step preserves the world -/
  world : L.world entry = L.world state
  /-- the step preserves memory from `rootAddr` upward -/
  memKept : ∀ a, run.rootAddr L ≤ a → (L.mem entry).bytes a = (L.mem state).bytes a
  /-- the stack pointer stays between `rootAddr - retBytes` and `rootAddr` -/
  spWithin : L.SpWithin (run.env L) state 1 (run.rootAddr L - L.retBytes) (run.rootAddr L)

/-- A single reactor `call` step keeps the stack pointer between `rootAddr - retBytes` and
`rootAddr`. -/
private theorem call_enters_spWithin {state entry : L.State}
    (stepped : L.step (run.env L) state = some entry)
    (frameSp : L.regs state L.sp = some (BitVec.ofNat L.wordBits (run.rootAddr L)))
    (spEntry : L.regs entry L.sp = some (run.entrySp L))
    (hNat :
      (BitVec.ofNat L.wordBits (run.rootAddr L)).toNat = run.rootAddr L ∧
        (run.entrySp L).toNat = run.rootAddr L - L.retBytes) :
    L.SpWithin (run.env L) state 1 (run.rootAddr L - L.retBytes) (run.rootAddr L) := by
  intro k reached hk ran
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simp only [Backend.SelTarget.stepN, Option.some.injEq] at ran
    subst ran
    refine ⟨_, frameSp, ?_, ?_⟩
    · rw [hNat.1]
      omega
    · rw [hNat.1]
      exact Nat.le_refl _
  · simp only [Backend.SelTarget.stepN, stepped, Option.bind_some, Option.some.injEq] at ran
    subst ran
    refine ⟨_, spEntry, ?_, ?_⟩
    · rw [hNat.2]
      omega
    · rw [hNat.2]
      omega

/-- The single root-address argument of a reactor call satisfies `ArgsAt`. -/
private theorem call_enters_argsIn {state entry : L.State} {argReg : L.Reg}
    (argAt : L.kit.conv.args[0]? = some argReg)
    (argHeld : L.regs state argReg = some (BitVec.ofNat L.wordBits (run.rootAddr L)))
    (keptRegs :
      ∀ r, r ∈ L.kit.conv.argRegs false ∨ r ∈ L.keptRegs → L.regs entry r = L.regs state r) :
    L.ArgsAt false entry (run.entrySp L + BitVec.ofNat L.wordBits L.retBytes)
      [BitVec.ofNat L.wordBits (run.rootAddr L)] := by
  refine ⟨fun i h h' => ?_, fun i h ge => ?_⟩
  · obtain rfl : i = 0 := by
      simp at h'
      omega
    obtain ⟨hLt, hr⟩ := List.getElem?_eq_some_iff.mp argAt
    simp only [Backend.RegConv.argRegs, hr]
    have memArg : argReg ∈ L.kit.conv.argRegs false := by
      simp only [Backend.RegConv.argRegs]
      rw [← hr]
      exact List.getElem_mem hLt
    rw [keptRegs argReg (.inl memArg)]
    simpa using argHeld
  · exfalso
    simp at h
    change L.kit.conv.args.length ≤ i at ge
    have : L.kit.conv.args.length ≤ 0 := by omega
    simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp this)] at argAt

/-- Named record of the post-step facts returned by `Patterns.call_step`. This is data and
proof-only evidence bundled together. -/
private structure CallStepOut (code : ReactorCode L run) (callee : Callee) (state : L.State)
    (pc : Nat) where
  /-- the post-call machine state -/
  entry : L.State
  /-- one machine step reaches `entry` -/
  stepped : L.step (run.env L) state = some entry
  /-- `entry` starts at the callee's address -/
  pcEntry : L.pc entry = BitVec.ofNat L.wordBits callee.addr
  /-- `entry` has the callee's entry stack pointer -/
  spEntry : L.regs entry L.sp = some (run.entrySp L)
  /-- `entry` holds the return address after the call -/
  retAt : L.retAt entry (codeAddr code.placement code.asm (pc + 1) L.wordBits)
  /-- `entry` preserves argument and callee-saved registers -/
  keptRegs : ∀ r, r ∈ L.kit.conv.argRegs false ∨ r ∈ L.keptRegs → L.regs entry r = L.regs state r
  /-- `entry` preserves bytes outside the return-address slot -/
  bytes :
    ∀ a,
      inRange ((BitVec.ofNat L.wordBits (run.rootAddr L)).toNat - L.retBytes) L.retBytes a = false →
        (L.mem entry).bytes a = (L.mem state).bytes a
  /-- `entry` preserves memory regions -/
  regions : (L.mem entry).regions = (L.mem state).regions
  /-- `entry` has no undefined bytes -/
  defined : ∀ a, L.undef entry a = false
  /-- `entry` preserves the world -/
  world : L.world entry = L.world state
  /-- `entry` is still running -/
  exit : L.exitStatus entry = none

/-- Context for establishing `ReactorCode.Entered` after a reactor `call` step. This is data and
proof-only evidence bundled together. -/
private structure CallEnteredCtx (code : ReactorCode L run) (callee : Callee) (state : L.State)
    (pc : Nat) where
  /-- the target laws -/
  laws : L.Laws
  /-- the stack fits the target bounds -/
  fits : StackFits L run
  /-- the call reaches `callee` -/
  reaches : code.CallReaches callee
  /-- `retBytes` fits in one 64-bit word -/
  retBytes_le : L.retBytes ≤ 8
  /-- `state` is in the reactor's frame -/
  frame : code.InFrame state
  /-- the first argument register -/
  argReg : L.Reg
  /-- `argReg` is argument register 0 -/
  argAt : L.kit.conv.args[0]? = some argReg
  /-- `argReg` holds `rootAddr` -/
  argHeld : L.regs state argReg = some (BitVec.ofNat L.wordBits (run.rootAddr L))
  /-- the entry stack pointer equals `rootAddr - retBytes` -/
  entrySpNat : (run.entrySp L).toNat = run.rootAddr L - L.retBytes
  /-- `rootAddr` is 16-byte aligned -/
  aligned : run.rootAddr L % 16 = 0

/-- A reactor `call` step matching `CallStepOut` establishes `ReactorCode.Entered`. -/
private theorem call_enters_entered {code : ReactorCode L run} {callee : Callee} {state : L.State}
    {pc : Nat} (ctx : CallEnteredCtx code callee state pc)
    (out : CallStepOut code callee state pc) :
    code.Entered callee (codeAddr code.placement code.asm (pc + 1) L.wordBits) out.entry := by
  have belowBits := ctx.fits.belowBits
  have rootFits := ctx.fits.root
  have room := ctx.reaches.room
  have calleeFits := ctx.reaches.fits
  have stackAbove := ctx.reaches.above
  have retBytes_le := ctx.retBytes_le
  have aligned := ctx.aligned
  have stackWritable :
    (L.mem out.entry).writable run.stackLow (run.config.stackTop - run.stackLow) = true := by
    simpa [Memory.writable, out.regions] using ctx.frame.stack
  refine
    ⟨⟨out.pcEntry, out.exit, out.spEntry, ?_, out.retAt,
        call_enters_argsIn ctx.argAt ctx.argHeld out.keptRegs, fun r member => ?_, ⟨?_, ?_⟩, ?_⟩,
      out.defined, stackWritable, ctx.frame.code.of_kept (ctx.laws.step_kept _ _ _ out.stepped)⟩
  · rw [ctx.entrySpNat]
    omega
  · rw [out.keptRegs r (.inr member)]
    exact ctx.frame.kept r member
  · rw [ctx.entrySpNat]
    omega
  · rw [ctx.entrySpNat, show run.rootAddr L - L.retBytes + L.retBytes = run.rootAddr L by omega]
    exact
      Backend.SelTarget.writable_sub stackWritable
        (by
          simp only [HeadlineRun.stackLow] at *
          omega)
        (by
          simp only [HeadlineRun.stackLow] at *
          omega)
  · rw [ctx.entrySpNat]
    omega

/-- Target and stack preconditions for executing one reactor `call` instruction. This is
proof-only evidence. -/
public structure CallEntersEnv (L : LinkTarget) (run : HeadlineRun) : Prop where
  /-- the target's machine laws -/
  laws : L.Laws
  /-- the target's instruction patterns -/
  patterns : L.Patterns
  /-- the stack layout fits the root and address space -/
  fits : StackFits L run
  /-- `rootAddr` is 16-byte aligned -/
  aligned : run.rootAddr L % 16 = 0
  /-- `retBytes` fits in one 64-bit word -/
  retBytes_le : L.retBytes ≤ 8

/-- Call-site preconditions at instruction index `pc` for entering `callee` from `state`. This is
proof-only evidence. -/
public structure CallEntersSite (code : ReactorCode L run) (callee : Callee) (state : L.State)
    (pc : Nat) : Prop where
  /-- the reactor's code reaches `callee` -/
  reaches : code.CallReaches callee
  /-- `state` is in the reactor's frame -/
  frame : code.InFrame state
  /-- the program counter is at instruction `pc` -/
  atCall : L.pc state = codeAddr code.placement code.asm pc L.wordBits
  /-- instruction `pc` is a `call` to `callee.sym` -/
  getAt : (L.reactorInstrs (run.stub L.width))[pc]? = some (L.kit.call callee.sym)
  /-- the first argument register holds the root's address -/
  argument :
    ∃ r,
      L.kit.conv.args[0]? = some r ∧
        L.regs state r = some (BitVec.ofNat L.wordBits (run.rootAddr L))

/-- The reactor's call enters its callee. From a state in the reactor's frame at a `call` of the
callee's symbol, whose first argument register holds the root's address, one step reaches the
callee's entry under the C convention, with the root's address as the one argument word and the
instruction after the call as the return address. The step keeps the events and every byte from
the root up, and the stack pointer stays between the callee's entry and the root. -/
public theorem call_enters (env : CallEntersEnv L run) (code : ReactorCode L run) {callee : Callee}
    {state : L.State} {pc : Nat} (site : CallEntersSite code callee state pc) :
    ∃ entry, CallEntersOutcome code callee state pc entry := by
  have belowBits := env.fits.belowBits
  have rootFits := env.fits.root
  have room := site.reaches.room
  have calleeFits := site.reaches.fits
  have stackAbove := site.reaches.above
  have retBytes_le := env.retBytes_le
  have rootNat : (BitVec.ofNat L.wordBits (run.rootAddr L)).toNat = run.rootAddr L := by
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have placed :
    L.Placed (run.env L) code.placement (L.reactorInstrs (run.stub L.width)) code.asm
      (L.mem state) :=
    ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, site.frame.code⟩
  have writable :
    (L.mem state).writable ((BitVec.ofNat L.wordBits (run.rootAddr L)).toNat - L.retBytes)
        L.retBytes =
      true := by
    rw [rootNat]
    exact
      Backend.SelTarget.writable_sub site.frame.stack
        (by
          simp only [HeadlineRun.stackLow] at *
          omega)
        (by
          simp only [HeadlineRun.stackLow] at *
          omega)
  obtain ⟨entry, hStep⟩ :=
    env.patterns.call_step (run.env L) code.placement _ code.asm state pc callee.sym callee.addr
      (BitVec.ofNat L.wordBits (run.rootAddr L)) placed site.getAt site.atCall site.frame.running
      site.reaches.placed site.reaches.noC site.frame.sp
      (by
        rw [rootNat]
        exact env.aligned)
      (by
        rw [rootNat]
        omega)
      writable site.frame.defined
  let out : CallStepOut code callee state pc :=
    { entry := entry, stepped := hStep.1, pcEntry := hStep.2.1, spEntry := hStep.2.2.1,
      retAt := hStep.2.2.2.1, keptRegs := hStep.2.2.2.2.1 false, bytes := hStep.2.2.2.2.2.1,
      regions := hStep.2.2.2.2.2.2.1, defined := hStep.2.2.2.2.2.2.2.1,
      world := hStep.2.2.2.2.2.2.2.2.1, exit := hStep.2.2.2.2.2.2.2.2.2 }
  obtain ⟨argReg, argAt, argHeld⟩ := site.argument
  have entrySpNat : (run.entrySp L).toNat = run.rootAddr L - L.retBytes := by
    simp only [HeadlineRun.entrySp]
    rw [ofNat_sub_ofNat (by omega) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine
    ⟨entry, out.stepped,
      call_enters_entered
        ⟨env.laws, env.fits, site.reaches, env.retBytes_le, site.frame, argReg, argAt, argHeld,
          entrySpNat, env.aligned⟩
        out,
      out.world, ?_,
      call_enters_spWithin out.stepped site.frame.sp out.spEntry ⟨rootNat, entrySpNat⟩⟩
  intro a aboveRoot
  rw [out.bytes a
      (by
        simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        rw [rootNat]
        omega)]

end ReactorCode

end Millipede.Link
