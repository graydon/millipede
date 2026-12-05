module

public import Millipede.Link.OpenDet
public import Millipede.Link.ModuleOf

@[expose] public section

/-!
# The domain of a module's export

An export's precondition is its domain `Part.Dom`, the entries from which its open call ends and
every call of an import that it makes meets that import's precondition, from every placement of its
blocks that meets the guard `OSepAt` for as long as those calls do: the live blocks stay apart, and so
would the blocks after the push of an import's block at each of those calls. The open run of a call ends when its world halts or it reaches
`ret` with nothing suspended, and it can fail to end in two ways. It gets stuck at a load, store or
extern buffer outside its reachable blocks, which happens when an export dereferences an argument
word that points into its caller's memory. It also runs forever when a loop of the module's source never exits, which the
module's source in table form does not exclude. Tests/ModuleReturns.lean compiles a module with a
function that reads through its reference parameter and shows that its open call from a pointer
outside the region gets stuck, so that entry lies outside the export's domain.

The theorem map is short. `not_oreturns_of_stuck` proves that an open run that gets stuck before it
ends has no outcome, and `Part.not_dom_of_stuck` lifts it to the domain. In the other direction
`Part.dom_of_ends` puts an entry in the domain when the open run from every placement reaches its
end within one clock, its calls of imports meet their preconditions and every end leaves the same
bytes in the writable lent ranges, which is what a caller must
establish at each call.
-/

namespace Millipede.Comp.X64

open Lin (State)
open Flat (Frame Heap)
open Millipede.Mod (viewP)

/-- An open run that reaches a state where it neither ends nor steps has no outcome: the open
semantics is deterministic, so every later run is stuck, and every earlier state from which the run
ends would have to be that stuck state. -/
theorem not_oreturns_of_stuck {costModel : CostModel} {P : Lin.Prog} {I : ImpMap}
    {oracle : Oracle} {g : Nat} {f : Frame} {h : Heap} {w : World} {b : Blocks} {k : Nat} {t : State}
    (hk : (osem costModel P I).run oracle (linEntry g f h w b) k = some t) (hfin : ¬ OFinal P t)
    (hstuck : ostep costModel P I oracle t = none) (o : Outcome) (clk : Nat) :
    ¬ OReturns costModel P I oracle g f h w b o clk := by
  rintro ⟨n, s, hn, -, -, -, hend⟩
  have hs : OFinal P s := hend.imp id (by rintro ⟨fn, a, b, c, -⟩; exact ⟨fn, a, b, c⟩)
  rcases Nat.lt_or_ge k n with hlt | hle
  · -- the run would step on from the stuck state
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    rw [show k + d + 1 = k + (d + 1) by omega, Sem.run_add_of hk, Sem.run_succ] at hn
    change (ostep costModel P I oracle t).bind _ = _ at hn
    rw [hstuck] at hn
    cases hn
  · -- the run passes through its end `s` and stays there, so the stuck state is that end
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    rw [Sem.run_add_of hn] at hk
    exact hfin (orun_from_final hs hk ▸ hs)

namespace Part

/-- An entry of export `j` lies outside its domain with the imports `I` when, from every frame
holding the argument words in their pinned locations, some placement of the export's blocks that
meets the guard `OSepAt` while its calls of imports meet their preconditions has an open run that gets stuck before it ends. That placement has no outcome, so
`answers` holds of no outcome there. -/
theorem not_dom_of_stuck {P : Part} {I : List Imp} {j : Nat}
    {oracle : Oracle} {vs : List UInt64} {h : Heap} {w : World}
    (hstuck : ∀ f, ArgsAt P.k vs f → ∃ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
      root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data ∧
      OApartWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle
        (linEntry (P.base + j) f (rootFill h root bytes) w (P.blocksAt j vs h so root)) ∧
      ∃ k t, (osem Millipede.X64.costModel (viewP P.out P.passes) I).run oracle
          (linEntry (P.base + j) f (rootFill h root bytes) w (P.blocksAt j vs h so root)) k = some t ∧
        ¬ OFinal (viewP P.out P.passes) t ∧
        ostep Millipede.X64.costModel (viewP P.out P.passes) I oracle t = none) :
    ¬ P.Dom I j oracle vs h w := by
  rintro ⟨o, clk, f, hf, -, H⟩
  obtain ⟨so, root, bytes, hsz, hap, k, t, hk, hfin, hst⟩ := hstuck f hf
  obtain ⟨o', clk', -, hr, -⟩ := H so root bytes hsz (hap.safe _)
  exact not_oreturns_of_stuck hk hfin hst o' clk' hr

/-- An entry of export `j` lies in its domain with the imports `I` when, from some frame holding
the argument words in their pinned locations, some placement of the export's blocks meets the
guard `OSepAt` while its calls of imports meet their preconditions, and the open run from every such
placement reaches its end within the clock `clk`, with the world `w'` and, unless the world has
halted, the returned words `rets`, and every call of an import that it makes meets the import's
precondition, and a running end's memory holds the bytes `lent` in the export's writable lent
ranges, when the export has no shared lent range and its imports are lent no byte. The outcome is `endOf` such an end, as `answers` asks: a
returning end gives those words, the bytes `lent` in the writable lent ranges and the bytes at entry
elsewhere, and a halted one zeros and the entry's bytes. A function lent no range meets the
condition on the bytes with any `lent`.

The answer's clock is the largest clock with which a placement's run ends. The clocks are bounded by
`clk`, so a least bound exists, and it is reached: otherwise one less would bound them too. -/
theorem dom_of_ends {P : Part} {I : List Imp} {j : Nat} {oracle : Oracle} {vs : List UInt64}
    {h : Heap} {w : World} {f : Frame} {clk : Nat} {w' : World} {rets : List UInt64}
    (lent : UInt64 → UInt8) (hs : P.shared j vs = []) (hI0 : ∀ g im, Imp.ofList I g = some im → im.LendsNone)
    (hf : ArgsAt P.k vs f)
    (hplace : ∃ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
      root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data ∧
      OApartWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle
        (linEntry (P.base + j) f (rootFill h root bytes) w (P.blocksAt j vs h so root)))
    (hend : ∀ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
      root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data →
      let b := P.blocksAt j vs h so root
      let h₀ := rootFill h root bytes
      OApartWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle (linEntry (P.base + j) f h₀ w b) →
      ∃ n s, (osem Millipede.X64.costModel (viewP P.out P.passes) I).run oracle
          (linEntry (P.base + j) f h₀ w b) n = some s ∧ OFinal (viewP P.out P.passes) s ∧
        s.clock ≤ clk ∧ s.world = w' ∧
        (s.world.halted = false → ∃ fn, (viewP P.out P.passes).funs[s.fn]? = some fn ∧
          fn.ret.map (·.eval s.frame) = rets) ∧
        CallsMeet Millipede.X64.costModel (viewP P.out P.passes) I oracle (linEntry (P.base + j) f h₀ w b) ∧
        (s.world.halted = false → ∀ y, (P.lent j vs).any (fun r => (y - r.1).toNat < r.2) = true →
          s.mem y = lent y)) :
    P.Dom I j oracle vs h w := by
  classical
  -- the returned words: zeros when the world has halted, `rets` otherwise
  let zeros : List UInt64 := List.replicate ((P.passes.p[j]?.map (·.ret.length)).getD 0) 0
  let r : List UInt64 := if w'.halted then zeros else rets
  -- each placement's run ends with the words `r` and the world `w'` within `clk`
  have hret : ∀ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
      root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data →
      OApartWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle
        (linEntry (P.base + j) f (rootFill h root bytes) w (P.blocksAt j vs h so root)) →
      ∃ (m : Heap) (c : Nat), c ≤ clk ∧
        OReturns Millipede.X64.costModel (viewP P.out P.passes) I oracle (P.base + j) f
          (rootFill h root bytes) w (P.blocksAt j vs h so root) ⟨r, m, w'⟩ c ∧
        CallsMeet Millipede.X64.costModel (viewP P.out P.passes) I oracle
          (linEntry (P.base + j) f (rootFill h root bytes) w (P.blocksAt j vs h so root)) ∧
        (w'.halted = false → ∀ y, (P.lent j vs).any (fun r => (y - r.1).toNat < r.2) = true →
          m y = lent y) := by
    intro so root bytes hsz hap
    obtain ⟨n, s, hn, hs, hclk, hw, hrets, hC, hlb⟩ := hend so root bytes hsz hap
    refine ⟨s.mem, s.clock, hclk, ⟨n, s, hn, rfl, rfl, hw, ?_⟩, hC, fun hh => hlb (hw ▸ hh)⟩
    -- a running end is at `ret` of the function whose returned words are `rets`
    by_cases hh : s.world.halted = true
    · exact Or.inl hh
    · obtain ⟨fn, hst, hfn, hi⟩ := hs.resolve_left hh
      obtain ⟨fn', hfn', hr⟩ := hrets (Bool.eq_false_iff.2 hh)
      rw [hfn] at hfn'; cases hfn'
      refine Or.inr ⟨fn, hst, hfn, hi, ?_⟩
      simp only [r, ← hw, hh, Bool.false_eq_true, ↓reduceIte, hr]
  -- the clocks with which the placements' runs end, which `clk` bounds
  let Ends : Nat → Prop := fun c => ∃ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
    root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data ∧
    OApartWhile Millipede.X64.costModel (viewP P.out P.passes) I oracle
      (linEntry (P.base + j) f (rootFill h root bytes) w (P.blocksAt j vs h so root)) ∧
    ∃ o', OReturns Millipede.X64.costModel (viewP P.out P.passes) I oracle (P.base + j) f
      (rootFill h root bytes) w (P.blocksAt j vs h so root) o' c
  have hub : ∀ c, Ends c → c ≤ clk := by
    rintro c ⟨so, root, bytes, hsz, hap, o', hr⟩
    obtain ⟨m, c', hle, hr', -, -⟩ := hret so root bytes hsz hap
    rw [(oreturns_unique hr' hr).2.2.1]; exact hle
  -- the least bound of those clocks, which a placement reaches
  have hleast : ∀ k, (∀ c, Ends c → c ≤ k) →
      ∃ top, (∀ c, Ends c → c ≤ top) ∧ ∀ k', (∀ c, Ends c → c ≤ k') → top ≤ k' := by
    intro k
    induction k with
    | zero => exact fun hk => ⟨0, hk, fun _ _ => Nat.zero_le _⟩
    | succ k ih =>
      intro hk
      by_cases hk' : ∀ c, Ends c → c ≤ k
      · exact ih hk'
      · refine ⟨k + 1, hk, fun k' hb => Classical.byContradiction fun hlt => hk' fun c hc => ?_⟩
        have := hb c hc; omega
  obtain ⟨top, htop, hmin⟩ := hleast clk hub
  have hreach : Ends top := by
    obtain ⟨so, root, bytes, hsz, hap⟩ := hplace
    obtain ⟨m, c, -, hr, -, -⟩ := hret so root bytes hsz hap
    have hc : Ends c := ⟨so, root, bytes, hsz, hap, _, hr⟩
    refine Classical.byContradiction fun hno => ?_
    have hne : ∀ c, Ends c → c ≠ top := fun c hc e => hno (e ▸ hc)
    have := hmin (top - 1) fun c' hc' => by have := htop c' hc'; have := hne c' hc'; omega
    have := htop c hc; have := hne c hc
    omega
  obtain ⟨so₀, root₀, bytes₀, hsz₀, hap₀, o₀, hr₀⟩ := hreach
  refine ⟨endOf (P.lent j vs) h ((P.passes.p[j]?.map (·.ret.length)).getD 0) ⟨r, lent, w'⟩, top, f, hf, ⟨so₀, root₀, bytes₀, hsz₀, hap₀.safe _, o₀, hr₀⟩,
    fun so root bytes hsz hap => ?_⟩
  -- no range is shared and no import is lent a byte, so the guard is `OApartWhile`
  rw [hs, oApartSafeWhile_nil hI0] at hap
  obtain ⟨m, c, -, hr, hC, hlb⟩ := hret so root bytes hsz hap
  refine ⟨⟨r, m, w'⟩, c, htop c ⟨so, root, bytes, hsz, hap, _, hr⟩, hr, hC, callsLend_none hI0,
    by rw [hs]; exact SharedApart.nil, ?_⟩
  -- a halted end gives zero words and the entry's bytes, a returning one the words `rets` and the
  -- bytes `lent` in the writable lent ranges, which the end's memory holds there
  by_cases hh : w'.halted = true
  · simp [endOf, hh]
  · simp only [endOf, hh, Bool.false_eq_true, ↓reduceIte, Outcome.keep, Outcome.mk.injEq, true_and,
      and_true]
    funext y
    split
    · next hy => exact (hlb (Bool.eq_false_iff.2 hh) y hy).symm
    · rfl

end Part

end Millipede.Comp.X64
