module

public import Millipede.Compile.LowerSimPath
public import Millipede.Compile.LowerSimChecked
public import Millipede.Compile.LowerSimLet
public import Millipede.Compile.LowerSimSwitch
public import Millipede.Compile.LowerSimPlace
public import Millipede.Compile.LowerSimCall
public import Millipede.Compile.LowerSimFn
public import Millipede.Compile.LowerSimMatch
public import Millipede.Compile.LowerSimAssign

/-!
# lower's correctness from its parts

`Lower.statement` proves `Lower.Statement`: every term simulates, `expSim`, by structural
induction on the term, each case being the theorem of its construct, such as `ret_sim`,
`call_sim`, `loop_sim` or `letIn_sim`, and `fn_sim` makes a function whose body simulates realise
its Core meaning. `ret_sim` proves that `return` simulates: `atomSrc_found` finds the returned
atom, and `emitReturn` returns it in words, read from its bytes, or through the hidden result
buffer, which lies apart from every cell.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- `return` simulates: its code finds the atom and returns words that represent its value, with
`Inv` kept, so it finishes as Core's `return` does. -/
theorem ret_sim (width : Width) (a : Atom) : ExpSim width (.ret a) := by
  intro run low chk st fst out before eval
  obtain ⟨⟨code, src, ty⟩, mid, srcOk, ret, after, retOk, lowCode, rfl⟩ := by
    simpa only [lowerExp, M.bind_ok, M.pure_ok, seqs] using before.lowered
  obtain ⟨v, value, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using eval
  have inv := before.inv.tick
  -- the atom's code, then `emitReturn`
  obtain ⟨fst₁, found⟩ := atomSrc_found inv srcOk (before.inv.runOk.coreWidth ▸ value)
  obtain rfl := atomSrc_typed (t := low.scope.resultTy) before.agrees
    (by rw [← before.agrees.result]; exact typed_ret before.typed) srcOk
  obtain ⟨vals, fst₂, charged, le, cost, ends, returns, inv₂⟩ := emitReturn_ends
    (found.returnReady inv before.agrees.resultClass (grows_atomSrc _ _ _ _ _ srcOk).slots) retOk
  obtain ⟨-, fuel, ran⟩ := Ends.seq_normal (Reaches.tick fst 1) (Ends.seq_normal found.reach ends)
  -- the word loops of the copy into the hidden buffer are paid for by the step of `return`
  have paid := inv₂.withCost (cost := fst₂.cost + charged) (by
    simpa [cost, found.fresh.cost, State.tick] using
      charge_le before.inv.cost (Nat.le_trans le before.workFits))
  exact ⟨fuel, by rw [← lowCode, ran]; exact ⟨v, rfl, returns, paid⟩⟩

/-! ## The composition -/

mutual
/-- Every term simulates. The proof is by structural induction on the term, applying the theorem
of each construct to its parts. -/
theorem expSim (width : Width) : (e : Exp) → ExpSim width e
  | .atom a => atom_sim width a
  | .bin op ty lhs rhs => bin_sim width op ty lhs rhs
  | .checked op ty lhs rhs => checked_sim width op ty lhs rhs
  | .un op ty arg => un_sim width op ty arg
  | .read p => read_sim width p
  | .borrow exclusive p => borrow_sim width exclusive p
  | .borrow2 p q => borrow2_sim width p q
  | .slice exclusive p lo hi => slice_sim width exclusive p lo hi
  | .len p => len_sim width p
  | .mk ty args => mk_sim width ty args
  | .ctor ty tag payload => ctor_sim width ty tag payload
  | .call callee sig args => call_sim width callee sig args
  | .letIn _ bound body =>
    letIn_sim width (expSim width bound) (expSim width body)
  | .assign p rhs => assign_sim width p rhs (expSim width rhs)
  | .seq first second =>
    seq_sim width (expSim width first) (expSim width second)
  | .ite _ thenBranch elseBranch =>
    ite_sim width (expSim width thenBranch) (expSim width elseBranch)
  | .matchEnum _ arms => matchEnum_sim width (armsSim width arms)
  | .switch _ _ arms dflt =>
    switch_sim width (armsSim width arms) (expSim width dflt)
  | .loop _ _ _ _ body => loop_sim width (expSim width body)
  | .brk => brk_sim width
  | .cont => cont_sim width
  | .ret a => ret_sim width a
/-- Every arm of a list simulates. -/
theorem armsSim (width : Width) : (arms : ExpList) → ArmsSim width arms
  | .nil => trivial
  | .cons arm rest => ⟨expSim width arm, armsSim width rest⟩
end

/-- **`lower` keeps meanings.** The body of every function simulates by `expSim`, and `fn_sim`
makes the function realise its Core meaning. -/
theorem _root_.Millipede.Lower.statement : Lower.Statement :=
  fun width core flat f flatFn dataAddr free lowered premises =>
    fn_sim width core flat f flatFn dataAddr free (expSim width f.body) lowered premises

end Millipede.Lower.Sim
