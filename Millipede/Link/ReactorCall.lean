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

@[expose] public section

namespace Millipede.Link

open Millipede.Backend (inRange)
open Millipede.Backend.SelTarget (SpWithin SpIn codeAddr MemKept)

namespace ReactorCode

variable {L : LinkTarget} {run : HeadlineRun}

/-- **The reactor's call enters its callee.** From a state in the reactor's frame at a `call` of
the callee's symbol, whose first argument register holds the root's address, one step reaches the
callee's entry under the C convention, with the root's address as the one argument word and the
instruction after the call as the return address. The step keeps the events and every byte from
the root up, and the stack pointer stays between the callee's entry and the root. -/
theorem call_enters (laws : L.Laws) (patterns : L.Patterns) (code : ReactorCode L run)
    (fits : StackFits L run) {callee : Callee} (reaches : code.CallReaches callee)
    (aligned : run.rootAddr L % 16 = 0) (retBytes_le : L.retBytes ≤ 8) (h64 : L.wordBits = 64)
    {state : L.State} {pc : Nat} (frame : code.InFrame state)
    (atCall : L.pc state = codeAddr code.placement code.asm pc L.wordBits)
    (getAt : (L.reactorInstrs (run.stub L.width))[pc]? = some (L.kit.call callee.sym))
    (argument :
      ∃ r,
        L.kit.conv.args[0]? = some r ∧
          L.regs state r = some (BitVec.ofNat L.wordBits (run.rootAddr L))) :
    ∃ entry,
      L.step (run.env L) state = some entry ∧
        code.Entered callee (codeAddr code.placement code.asm (pc + 1) L.wordBits) entry ∧
        L.world entry = L.world state ∧
        (∀ a, run.rootAddr L ≤ a → (L.mem entry).bytes a = (L.mem state).bytes a) ∧
        L.SpWithin (run.env L) state 1 (run.rootAddr L - L.retBytes) (run.rootAddr L) := by
  obtain ⟨sized, above, below, frameFits, rootFits⟩ := fits
  have room := reaches.room
  have calleeFits := reaches.fits
  have stackAbove := reaches.above
  have rootNat : (BitVec.ofNat L.wordBits (run.rootAddr L)).toNat = run.rootAddr L := by
    simp only [BitVec.toNat_ofNat];
    rw [Nat.mod_eq_of_lt
        (by
          rw [h64]; omega)]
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
          simp only [HeadlineRun.stackLow] at *; omega)
        (by
          simp only [HeadlineRun.stackLow] at *; omega)
  obtain
    ⟨entry, stepped, pcEntry, spEntry, retAt, keptRegs, bytes, regions, defined, world, exit⟩ :=
    patterns.call_step (run.env L) code.placement _ code.asm state pc callee.sym callee.addr
      (BitVec.ofNat L.wordBits (run.rootAddr L)) placed getAt atCall frame.running reaches.placed
      reaches.noC frame.sp
      (by
        rw [rootNat]; exact aligned)
      (by
        rw [rootNat]; omega)
      writable frame.defined
  obtain ⟨argReg, argAt, argHeld⟩ := argument
  have entrySpNat : (run.entrySp L).toNat = run.rootAddr L - L.retBytes := by
    simp only [HeadlineRun.entrySp]
    rw [ofNat_sub_ofNat (by omega)
        (by
          rw [h64]; omega),
      BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt
        (by
          rw [h64]; omega)]
  have entrySpNat' :
    (BitVec.ofNat L.wordBits (run.rootAddr L) - BitVec.ofNat L.wordBits L.retBytes).toNat =
      run.rootAddr L - L.retBytes :=
    entrySpNat
  have stateRegions : (L.mem entry).regions = (L.mem state).regions := regions
  have stackWritable :
    (L.mem entry).writable run.stackLow (run.config.stackTop - run.stackLow) = true := by
    simpa [Memory.writable, stateRegions] using frame.stack
  refine
    ⟨entry, stepped,
      ⟨⟨pcEntry, exit, spEntry, ?_, retAt, ⟨fun i h h' => ?_, fun i h ge => ?_⟩, fun r member => ?_,
          ⟨?_, ?_⟩, ?_⟩,
        defined, stackWritable, ?_⟩,
      world, ?_, ?_⟩
  · rw [entrySpNat]; omega
  · obtain rfl : i = 0 := by
      simp at h'; omega
    obtain ⟨_, hr⟩ := List.getElem?_eq_some_iff.mp argAt
    simp only [Backend.RegConv.argRegs, hr]
    rw [keptRegs false argReg (.inl (hr ▸ List.getElem_mem _))]
    simpa using argHeld
  · exfalso
    simp at h
    change L.kit.conv.args.length ≤ i at ge
    have : L.kit.conv.args.length ≤ 0 := by omega
    simp [List.length_eq_zero_iff.mp (Nat.le_zero.mp this)] at argAt
  · rw [keptRegs false r (.inr member)]
    exact frame.kept r member
  · rw [entrySpNat]; omega
  · rw [entrySpNat]
    have : run.rootAddr L - L.retBytes + L.retBytes = run.rootAddr L := by omega
    rw [this]
    exact
      Backend.SelTarget.writable_sub stackWritable
        (by
          simp only [HeadlineRun.stackLow] at *; omega)
        (by
          simp only [HeadlineRun.stackLow] at *; omega)
  · rw [entrySpNat]; omega
  · exact frame.code.of_kept (laws.step_kept _ _ _ stepped)
  · intro a above
    rw [bytes a
        (by
          simp only [inRange, Bool.and_eq_false_iff, decide_eq_false_iff_not]; rw [rootNat]; omega)]
  · intro k reached hk ran
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
    · simp only [Backend.SelTarget.stepN, Option.some.injEq] at ran
      subst ran
      exact
        ⟨_, frame.sp, by
          rw [rootNat]; omega, by
          rw [rootNat]; exact Nat.le_refl _⟩
    · simp only [Backend.SelTarget.stepN, stepped, Option.bind_some, Option.some.injEq] at ran
      subst ran
      exact
        ⟨_, spEntry, by
          rw [entrySpNat']; omega, by
          rw [entrySpNat']; omega⟩

end ReactorCode

end Millipede.Link
