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
  /-- `entry` satisfies `Entered`, preserves events and memory from `rootAddr` up, and keeps `sp`
  within bounds -/
  details :
    code.Entered callee (codeAddr code.placement code.asm (pc + 1) L.wordBits) entry ∧
      L.world entry = L.world state ∧
      (∀ a, run.rootAddr L ≤ a → (L.mem entry).bytes a = (L.mem state).bytes a) ∧
      L.SpWithin (run.env L) state 1 (run.rootAddr L - L.retBytes) (run.rootAddr L)

/-- Prove the single-step `SpWithin` bound for a reactor `call` instruction. -/
private theorem call_enters_spWithin {state entry : L.State}
    (stepped : L.step (run.env L) state = some entry)
    (frameSp : L.regs state L.sp = some (BitVec.ofNat L.wordBits (run.rootAddr L)))
    (spEntry : L.regs entry L.sp = some (run.entrySp L)) :
    (BitVec.ofNat L.wordBits (run.rootAddr L)).toNat = run.rootAddr L →
      (run.entrySp L).toNat = run.rootAddr L - L.retBytes →
      L.SpWithin (run.env L) state 1 (run.rootAddr L - L.retBytes) (run.rootAddr L) := by
  intro rootNat entrySpNat k reached hk ran
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
  · simp only [Backend.SelTarget.stepN, Option.some.injEq] at ran
    subst ran
    refine ⟨_, frameSp, ?_, ?_⟩
    · rw [rootNat]
      omega
    · rw [rootNat]
      exact Nat.le_refl _
  · simp only [Backend.SelTarget.stepN, stepped, Option.bind_some, Option.some.injEq] at ran
    subst ran
    refine ⟨_, spEntry, ?_, ?_⟩
    · rw [entrySpNat]
      omega
    · rw [entrySpNat]
      omega

/-- Build the `ArgsAt` register agreement for the single root-address argument of a reactor call. -/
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

/-- Stack bounds and `EntryOk` witness for `call_enters`. -/
private theorem call_enters_entered (laws : L.Laws) (code : ReactorCode L run)
    (fits : StackFits L run) :
    ∀ {callee : Callee} {state entry : L.State} {pc : Nat} {argReg : L.Reg},
      code.CallReaches callee →
        L.retBytes ≤ 8 →
        code.InFrame state →
        L.step (run.env L) state = some entry →
        L.pc entry = BitVec.ofNat L.wordBits callee.addr →
        L.exitStatus entry = none →
        L.regs entry L.sp = some (run.entrySp L) →
        L.retAt entry (codeAddr code.placement code.asm (pc + 1) L.wordBits) →
        (∀ r, r ∈ L.kit.conv.argRegs false ∨ r ∈ L.keptRegs → L.regs entry r = L.regs state r) →
        (L.mem entry).regions = (L.mem state).regions →
        (∀ a, L.undef entry a = false) →
        L.kit.conv.args[0]? = some argReg →
        L.regs state argReg = some (BitVec.ofNat L.wordBits (run.rootAddr L)) →
        (run.entrySp L).toNat = run.rootAddr L - L.retBytes →
        run.rootAddr L % 16 = 0 →
        code.Entered callee (codeAddr code.placement code.asm (pc + 1) L.wordBits) entry := by
  intro callee state entry pc argReg reaches retBytes_le frame stepped pcEntry exit spEntry retAt
    keptRegs regions defined argAt argHeld entrySpNat aligned
  have belowBits := fits.belowBits
  have rootFits := fits.root
  have room := reaches.room
  have calleeFits := reaches.fits
  have stackAbove := reaches.above
  have stackWritable :
    (L.mem entry).writable run.stackLow (run.config.stackTop - run.stackLow) = true := by
    simpa [Memory.writable, regions] using frame.stack
  refine
    ⟨⟨pcEntry, exit, spEntry, ?_, retAt, call_enters_argsIn argAt argHeld keptRegs, fun r member =>
        ?_, ⟨?_, ?_⟩, ?_⟩,
      defined, stackWritable, frame.code.of_kept (laws.step_kept _ _ _ stepped)⟩
  · rw [entrySpNat]
    omega
  · rw [keptRegs r (.inr member)]
    exact frame.kept r member
  · rw [entrySpNat]
    omega
  · rw [entrySpNat, show run.rootAddr L - L.retBytes + L.retBytes = run.rootAddr L by omega]
    exact
      Backend.SelTarget.writable_sub stackWritable
        (by
          simp only [HeadlineRun.stackLow] at *
          omega)
        (by
          simp only [HeadlineRun.stackLow] at *
          omega)
  · rw [entrySpNat]
    omega

/-- **The reactor's call enters its callee.** From a state in the reactor's frame at a `call` of
the callee's symbol, whose first argument register holds the root's address, one step reaches the
callee's entry under the C convention, with the root's address as the one argument word and the
instruction after the call as the return address. The step keeps the events and every byte from
the root up, and the stack pointer stays between the callee's entry and the root. -/
public theorem call_enters (laws : L.Laws) (patterns : L.Patterns) (code : ReactorCode L run) :
    StackFits L run →
      ∀ {callee : Callee},
        code.CallReaches callee →
          run.rootAddr L % 16 = 0 →
          L.retBytes ≤ 8 →
          ∀ {state : L.State} {pc : Nat},
            code.InFrame state →
              L.pc state = codeAddr code.placement code.asm pc L.wordBits →
              (L.reactorInstrs (run.stub L.width))[pc]? = some (L.kit.call callee.sym) →
              (∃ r,
                L.kit.conv.args[0]? = some r ∧
                  L.regs state r = some (BitVec.ofNat L.wordBits (run.rootAddr L))) →
              ∃ entry, CallEntersOutcome code callee state pc entry := by
  intro fits callee reaches aligned retBytes_le state pc frame atCall getAt argument
  have belowBits := fits.belowBits
  have rootFits := fits.root
  have room := reaches.room
  have calleeFits := reaches.fits
  have stackAbove := reaches.above
  have rootNat : (BitVec.ofNat L.wordBits (run.rootAddr L)).toNat = run.rootAddr L := by
    simp only [BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
  have placed :
    L.Placed (run.env L) code.placement (L.reactorInstrs (run.stub L.width)) code.asm
      (L.mem state) :=
    ⟨code.assembled, code.aligned, ⟨code.bytes, code.patched, code.piece⟩, frame.code⟩
  have writable :
    (L.mem state).writable ((BitVec.ofNat L.wordBits (run.rootAddr L)).toNat - L.retBytes)
        L.retBytes =
      true := by
    rw [rootNat]
    exact
      Backend.SelTarget.writable_sub frame.stack
        (by
          simp only [HeadlineRun.stackLow] at *
          omega)
        (by
          simp only [HeadlineRun.stackLow] at *
          omega)
  have stepRes :=
    patterns.call_step (run.env L) code.placement _ code.asm state pc callee.sym callee.addr
      (BitVec.ofNat L.wordBits (run.rootAddr L)) placed getAt atCall frame.running reaches.placed
      reaches.noC frame.sp
      (by
        rw [rootNat]
        exact aligned)
      (by
        rw [rootNat]
        omega)
      writable frame.defined
  obtain ⟨entry, stepped, stepRest⟩ := stepRes
  obtain ⟨pcEntry, spEntry, stepRest⟩ := stepRest
  obtain ⟨retAt, keptRegs, stepRest⟩ := stepRest
  obtain ⟨bytes, regions, stepRest⟩ := stepRest
  obtain ⟨defined, world, exit⟩ := stepRest
  obtain ⟨argReg, argAt, argHeld⟩ := argument
  have entrySpNat : (run.entrySp L).toNat = run.rootAddr L - L.retBytes := by
    simp only [HeadlineRun.entrySp]
    rw [ofNat_sub_ofNat (by omega) (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine
    ⟨entry, stepped,
      call_enters_entered laws code fits reaches retBytes_le frame stepped pcEntry exit spEntry
        retAt (keptRegs false) regions defined argAt argHeld entrySpNat aligned,
      world, ?_, call_enters_spWithin stepped frame.sp spEntry rootNat entrySpNat⟩
  intro a aboveRoot
  rw [bytes a
      (by
        simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]
        rw [rootNat]
        omega)]

end ReactorCode

end Millipede.Link
