module

public import Millipede.Compile.LowerSimControl

/-!
# Proofs of the simulation of control

`brk_sim` and `cont_sim` prove that `break` and `continue` simulate: they change nothing but the step count and the cost, which `Inv` does not mention, so
`Inv.tick` carries the relation across them.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- Counting a Core step and charging Flat cost keep `Inv`, which mentions neither. -/
theorem Inv.tick {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) (n : Nat) :
    Inv run scope alloc st.tick { fst with cost := fst.cost + n } where
  cells := inv.cells
  slots := inv.slots
  data := inv.data
  apart := inv.apart
  dataAddr := inv.dataAddr
  regions := inv.regions
  untouched := inv.untouched
  world := inv.world
  hidden := inv.hidden

/-- The code of `break` or `continue` that `lower` accepts: one unit of cost and a branch. -/
theorem lowered_jump {scope : Scope} {before after : Alloc} {code : Flat.Stmt}
    {depth : Nat} {msg : String}
    (h : (if scope.inLoop = true then
            (pure ((Flat.Stmt.tick 1).seq (Flat.Stmt.br depth)) : M Flat.Stmt)
          else refuse msg) before = .ok (code, after)) :
    code = (Flat.Stmt.tick 1).seq (Flat.Stmt.br depth) ∧ scope.inLoop = true := by
  split at h
  · simp only [pure, StateT.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.1.symm, by assumption⟩
  · simp [refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map] at h

/-- `break` simulates: its code charges one unit and branches by `br 2`. -/
theorem brk_sim (width : Width) : ExpSim width .brk := by
  intro run low chk target st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp] at lowered
  obtain ⟨code, -⟩ := lowered_jump lowered
  simp only [Exp.eval, Option.some.injEq] at eval
  subst eval
  refine ⟨2, ?_⟩
  rw [code]
  exact ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, .inl ⟨rfl, rfl⟩, before.inv.tick 1⟩

/-- `continue` simulates: its code charges one unit and branches by `br 0`. -/
theorem cont_sim (width : Width) : ExpSim width .cont := by
  intro run low chk target st fst out before eval
  have lowered := before.lowered
  simp only [lowerExp] at lowered
  obtain ⟨code, -⟩ := lowered_jump lowered
  simp only [Exp.eval, Option.some.injEq] at eval
  subst eval
  refine ⟨2, ?_⟩
  rw [code]
  exact ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩, .inr ⟨rfl, rfl⟩, before.inv.tick 1⟩

end Millipede.Lower.Sim
