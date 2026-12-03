module

public import Millipede.Compile.LowerProg
public import Millipede.Compile.LowerStatement

@[expose] public section

/-!
# The lowering's headline theorems

This module proves the three statements of `LowerStatement` with the memory refinement's hypotheses
`MemHyp`. `lowerAccIn` says that every state that a lowered program reaches while its live blocks
stay apart makes only the accesses that Lin allows; it follows from `lowerProg_accIn`, whose
accesses lie in live blocks, by `memIn_of_accIn`. `lowerBoundary` gives the reactor simulation
`lowerSim` together with where a related state stands after each reactor step, which
`MReactorRel` records, and `lower_sound` is its first part.
-/

namespace Millipede.Flat

/-- A range of addresses that a live block covers is an access that the block state holds. -/
theorem holds_of_covers {bl : Blocks} {a : UInt64} {n : Nat} (h : bl.Covers a.toNat (a.toNat + n)) :
    bl.holds a n = true := by
  obtain ⟨blk, hm, h1, h2⟩ := h
  exact List.any_eq_true.mpr ⟨blk, hm, by simp only [Lin.inDataN, decide_eq_true_eq]; omega⟩

/-- The buffers of an extern call that lie in live blocks are buffers that Lin allows. -/
theorem extMemOk_of_extAccIn {bl : Blocks} {f : Frame} :
    ∀ (as : List ExtArg), ExtAccIn bl f as → Lin.extMemOk bl f as = true
  | [], _ => rfl
  | .mem _ _ :: as, h | .outMem _ _ :: as, h | .wordOut _ :: as, h => by
    simp only [Lin.extMemOk, Bool.and_eq_true]
    exact ⟨holds_of_covers h.1, extMemOk_of_extAccIn as h.2⟩
  | .word _ :: as, h | .bytes _ :: as, h | .out _ :: as, h => extMemOk_of_extAccIn (f := f) as h

/-- An access that lies in a live block is an access that Lin allows. -/
theorem memIn_of_accIn {s : State} (h : AccIn s) : Lin.MemIn s := by
  obtain ⟨cur, kont, frame, mem, world, clock, blocks⟩ := s
  cases cur with
  | load w x a off => exact holds_of_covers h
  | store w a off b => exact holds_of_covers h
  | ext _ _ _ args _ => exact extMemOk_of_extAccIn args h
  | _ => simp [Lin.MemIn]

/-- Every state that a lowered program reaches from a start whose root block has `p.mainData`
bytes, along a run whose every state keeps its live blocks apart, makes only accesses that Lin
allows, under the hypotheses of the memory refinement. -/
theorem lowerAccIn : lowerAccIn.Statement MemHyp := by
  intro p fp hl hH costModel oracle start hroot s ⟨n, hn, hsep⟩
  obtain rfl := lower_eq hl
  rw [run_eq] at hn; cases hn
  exact memIn_of_accIn (lowerProg_accIn p oracle costModel hH start hroot n fun m hm =>
    hsep m _ hm (run_eq ..))

/-- The lowered program forward-simulates the source with factor `1` when every reachable state
keeps its live blocks apart, and a related state after a reactor step that has not halted is at
the reactor loop with no pending continuation. The simulation is `lowerSim`, whose relation
`MReactorRel` records the loop. -/
theorem lowerBoundary : lowerBoundary.Statement MemHyp := by
  intro p fp hl hH oracle costModel start hroot hsep
  obtain rfl := lower_eq hl
  refine ⟨lowerSim p oracle costModel hH start hsep, rfl,
    ⟨(), lowerSim_init p oracle costModel hH start hroot hsep⟩, fun _ k t hR hw => ?_⟩
  rcases hR.2.2 with hh | ⟨hcur, hk, -⟩
  · rw [hw] at hh; cases hh
  · exact ⟨stepCode p, hcur, hk⟩

/-- The lowered program forward-simulates the source with factor `1` when every reachable state
keeps its live blocks apart, under the hypotheses of the memory refinement. -/
theorem lower_sound : lower_sound.Statement MemHyp := lowerBoundary.Statement.sound lowerBoundary

end Millipede.Flat
