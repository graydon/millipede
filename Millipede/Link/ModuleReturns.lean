module

public import Millipede.Link.OpenDet
public import Millipede.Link.ModuleOf

@[expose] public section

/-!
# When the open calls of a module's exports return

`Part.Returns` asks that the open call of every export of a compiled module return from every entry
that a caller makes, which is every list of argument words whose last word is a region base with
room for the export's memory need. The open run of a call ends when its world halts or it reaches
`ret` with nothing suspended, and it can fail to end in two ways. It gets stuck at a load, store or
extern buffer outside the data region, which happens when an export dereferences an argument word
that points outside its region. It also runs forever when a loop of the module's source never
exits, which the module's source in table form does not exclude. Tests/ModuleReturns.lean compiles
a module with a function that reads through its reference parameter and shows that its open call
from a pointer outside the region gets stuck, so `Part.Returns` does not hold of every compiled
module.

The theorem map is short. `not_oreturns_of_stuck` proves that an open run that gets stuck before it
ends has no outcome, and `Part.not_returns_of_stuck` lifts it to `Part.Returns`. In the other
direction `Part.returns_of_ends` proves `Part.Returns` from the open run's reaching its end at each
entry, which is the termination and in-region memory access that a precondition on the export's
arguments would have to give.
-/

namespace Millipede.Comp.X64

open Lin (State)
open Flat (Frame Heap)

/-- An open run that reaches a state where it neither ends nor steps has no outcome: the open
semantics is deterministic, so every later run is stuck, and every earlier state from which the run
ends would have to be that stuck state. -/
theorem not_oreturns_of_stuck {κ : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap}
    {ω : Oracle} {g : Nat} {f : Frame} {h : Heap} {w : World} {k : Nat} {t : State}
    (hk : (osem κ D P I).run ω (linEntry g f h w) k = some t) (hfin : ¬ OFinal P t)
    (hstuck : ostep κ D P I ω t = none) (o : Outcome) (clk : Nat) :
    ¬ OReturns κ D P I ω g f h w o clk := by
  rintro ⟨n, s, hn, -, -, -, hend⟩
  have hs : OFinal P s := hend.imp id (by rintro ⟨fn, a, b, c, -⟩; exact ⟨fn, a, b, c⟩)
  rcases Nat.lt_or_ge k n with hlt | hle
  · -- the run would step on from the stuck state
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [show k + d + 1 = k + (d + 1) by omega, Sem.run_add_of hk, Sem.run_succ] at hn
    change (ostep κ D P I ω t).bind _ = _ at hn
    rw [hstuck] at hn
    cases hn
  · -- the run passes through its end `s` and stays there, so the stuck state is that end
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Sem.run_add_of hn] at hk
    exact hfin (orun_from_final hs hk ▸ hs)

namespace Part

/-- A module's exports do not all return when one export has an entry that a caller makes, from
which the open run gets stuck before it ends for every frame holding the argument words in their
pinned locations. Such an entry has no outcome, so `answers` holds of no outcome there. -/
theorem not_returns_of_stuck {P : Part} {imps : List Export} {j : Nat} {fn : Lin.Fn}
    (hj : P.ps.p[j]? = some fn) (hex : P.exported j fn = true) {ω : Oracle} {b : UInt64}
    {vs : List UInt64} {h : Heap} {w : World} (hlen : vs.length = P.ar j)
    (hw : w.halted = false) (hfit : P.Fits j b vs)
    (hstuck : ∀ f, ArgsAt P.k vs f → ∃ k t,
      (osem Millipede.X64.κ b (P.viewAt j) (imps.map (Export.imp P.k))).run ω
        (linEntry (P.base + j) f h w) k = some t ∧ ¬ OFinal (P.viewAt j) t ∧
      ostep Millipede.X64.κ b (P.viewAt j) (imps.map (Export.imp P.k)) ω t = none) :
    ¬ P.Returns imps := by
  intro hret
  obtain ⟨o, clk, hans⟩ := hret j fn hj hex ω b vs h w hlen hw
  rcases hans with ⟨-, f, o', hf, hr, -⟩ | ⟨hno, -⟩
  · obtain ⟨k, t, hk, hfin, hst⟩ := hstuck f hf
    exact not_oreturns_of_stuck hk hfin hst o' clk hr
  · exact hno hfit

/-- Every open call of an export of a module returns when, from every entry that a caller makes,
the open run from some frame holding the argument words in their pinned locations reaches its end.
The outcome is the end state's, with the returned words replaced by zeros when the world has halted
and the memory outside the export's region restored, as `answers` asks. -/
theorem returns_of_ends {P : Part} {imps : List Export}
    (hend : ∀ j fn, P.ps.p[j]? = some fn → P.exported j fn = true →
      ∀ ω b vs (h : Heap) w, vs.length = P.ar j → w.halted = false → P.Fits j b vs →
        ∃ f n s, ArgsAt P.k vs f ∧
          (osem Millipede.X64.κ b (P.viewAt j) (imps.map (Export.imp P.k))).run ω
            (linEntry (P.base + j) f h w) n = some s ∧ OFinal (P.viewAt j) s) :
    P.Returns imps := by
  intro j fn hj hex ω b vs h w hlen hw
  by_cases hfit : P.Fits j b vs
  · obtain ⟨f, n, s, hf, hn, hs⟩ := hend j fn hj hex ω b vs h w hlen hw hfit
    -- the returned words: zeros when the world has halted, the `ret` operands otherwise
    let zeros : List UInt64 := List.replicate ((P.ps.p[j]?.map (·.ret.length)).getD 0) 0
    have hfin : ∃ rets : List UInt64, (s.world.halted = true → rets = zeros) ∧
        (s.world.halted = true ∨ ∃ fn, s.stack = [] ∧ (P.viewAt j).funs[s.fn]? = some fn ∧
          fn.code[s.pc]? = some .ret ∧ rets = fn.ret.map (·.eval s.frame)) := by
      by_cases hh : s.world.halted = true
      · exact ⟨zeros, fun _ => rfl, Or.inl hh⟩
      · obtain ⟨fn', hst, hf', hi⟩ := hs.resolve_left hh
        exact ⟨fn'.ret.map (·.eval s.frame), fun h' => absurd h' hh, Or.inr ⟨fn', hst, hf', hi, rfl⟩⟩
    obtain ⟨rets, hz, hr⟩ := hfin
    refine ⟨(⟨rets, s.mem, s.world⟩ : Outcome).keep b (P.memAt j) h, s.clock,
      Or.inl ⟨hfit, f, ⟨rets, s.mem, s.world⟩, hf, ⟨n, s, hn, rfl, rfl, rfl, hr⟩, hz, rfl⟩⟩
  · exact ⟨_, 0, Or.inr ⟨hfit, rfl, rfl⟩⟩

end Part

end Millipede.Comp.X64
