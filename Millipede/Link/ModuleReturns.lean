module

public import Millipede.Link.OpenDet
public import Millipede.Link.ModuleOf

@[expose] public section

/-!
# The domain of a module's export

An export's precondition is its domain `Part.Dom`, the entries from which its open call, with the
program's data region, ends while every call of an import that it makes meets that import's
precondition. The open run of a call ends when its world halts or it reaches `ret` with nothing
suspended, and it can fail to end in two ways. It gets stuck at a load, store or extern buffer
outside the data region, which happens when an export dereferences an argument word that points
outside the region. It also runs forever when a loop of the module's source never exits, which the
module's source in table form does not exclude. Tests/ModuleReturns.lean compiles a module with a
function that reads through its reference parameter and shows that its open call from a pointer
outside the region gets stuck, so that entry lies outside the export's domain.

The theorem map is short. `not_oreturns_of_stuck` proves that an open run that gets stuck before it
ends has no outcome, and `Part.not_dom_of_stuck` lifts it to the domain. In the other direction
`Part.dom_of_ends` puts an entry in the domain when the open run from it reaches its end and its
calls of imports meet their preconditions, which is what a caller must establish at each call.
-/

namespace Millipede.Comp.X64

open Lin (State)
open Flat (Frame Heap)

/-- An open run that reaches a state where it neither ends nor steps has no outcome: the open
semantics is deterministic, so every later run is stuck, and every earlier state from which the run
ends would have to be that stuck state. -/
theorem not_oreturns_of_stuck {costModel : CostModel} {D : UInt64} {P : Lin.Prog} {I : ImpMap}
    {oracle : Oracle} {g : Nat} {f : Frame} {h : Heap} {w : World} {k : Nat} {t : State}
    (hk : (osem costModel D P I).run oracle (linEntry g f h w) k = some t) (hfin : ¬ OFinal P t)
    (hstuck : ostep costModel D P I oracle t = none) (o : Outcome) (clk : Nat) :
    ¬ OReturns costModel D P I oracle g f h w o clk := by
  rintro ⟨n, s, hn, -, -, -, hend⟩
  have hs : OFinal P s := hend.imp id (by rintro ⟨fn, a, b, c, -⟩; exact ⟨fn, a, b, c⟩)
  rcases Nat.lt_or_ge k n with hlt | hle
  · -- the run would step on from the stuck state
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [show k + d + 1 = k + (d + 1) by omega, Sem.run_add_of hk, Sem.run_succ] at hn
    change (ostep costModel D P I oracle t).bind _ = _ at hn
    rw [hstuck] at hn
    cases hn
  · -- the run passes through its end `s` and stays there, so the stuck state is that end
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Sem.run_add_of hn] at hk
    exact hfin (orun_from_final hs hk ▸ hs)

namespace Part

/-- An entry of export `j` lies outside its domain, with the imports `I` in a program whose data
region is the `M` bytes at `D`, when from every frame holding the argument words in their pinned
locations the open run gets stuck before it ends. Such an entry has no outcome, so `answers` holds
of no outcome there. -/
theorem not_dom_of_stuck {P : Part} {D : UInt64} {M : Nat} {I : List Imp} {j : Nat}
    {oracle : Oracle} {b : UInt64} {vs : List UInt64} {h : Heap} {w : World}
    (hstuck : ∀ f, ArgsAt P.k vs f → ∃ k t,
      (osem Millipede.X64.costModel D (P.viewM M) I).run oracle (linEntry (P.base + j) f h w) k = some t ∧
      ¬ OFinal (P.viewM M) t ∧ ostep Millipede.X64.costModel D (P.viewM M) I oracle t = none) :
    ¬ P.Dom D M I j oracle b vs h w := by
  rintro ⟨o, clk, f, o', hf, hr, -⟩
  obtain ⟨k, t, hk, hfin, hst⟩ := hstuck f hf
  exact not_oreturns_of_stuck hk hfin hst o' clk hr

/-- An entry of export `j` lies in its domain, with the imports `I` in a program whose data region
is the `M` bytes at `D`, when the open run from some frame holding the argument words in their
pinned locations reaches its end and every call of an import that it makes meets the import's
precondition. The outcome is the end state's, with the returned words replaced by zeros when the
world has halted and the memory outside the data region restored, as `answers` asks. -/
theorem dom_of_ends {P : Part} {D : UInt64} {M : Nat} {I : List Imp} {j : Nat}
    {oracle : Oracle} {b : UInt64} {vs : List UInt64} {h : Heap} {w : World} {f : Frame} {n : Nat}
    {s : State} (hf : ArgsAt P.k vs f)
    (hn : (osem Millipede.X64.costModel D (P.viewM M) I).run oracle (linEntry (P.base + j) f h w) n = some s)
    (hs : OFinal (P.viewM M) s)
    (hC : CallsMeet Millipede.X64.costModel D (P.viewM M) I oracle (linEntry (P.base + j) f h w)) :
    P.Dom D M I j oracle b vs h w := by
  -- the returned words: zeros when the world has halted, the `ret` operands otherwise
  let zeros : List UInt64 := List.replicate ((P.passes.p[j]?.map (·.ret.length)).getD 0) 0
  have hfin : ∃ rets : List UInt64, (s.world.halted = true → rets = zeros) ∧
      (s.world.halted = true ∨ ∃ fn, s.stack = [] ∧ (P.viewM M).funs[s.fn]? = some fn ∧
        fn.code[s.pc]? = some .ret ∧ rets = fn.ret.map (·.eval s.frame)) := by
    by_cases hh : s.world.halted = true
    · exact ⟨zeros, fun _ => rfl, Or.inl hh⟩
    · obtain ⟨fn', hst, hf', hi⟩ := hs.resolve_left hh
      exact ⟨fn'.ret.map (·.eval s.frame), fun h' => absurd h' hh, Or.inr ⟨fn', hst, hf', hi, rfl⟩⟩
  obtain ⟨rets, hz, hr⟩ := hfin
  exact ⟨(⟨rets, s.mem, s.world⟩ : Outcome).keep D M h, s.clock,
    f, ⟨rets, s.mem, s.world⟩, hf, ⟨n, s, hn, rfl, rfl, rfl, hr⟩, hC, hz, rfl⟩

end Part

end Millipede.Comp.X64
