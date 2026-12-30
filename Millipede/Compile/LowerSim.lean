module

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

namespace Millipede.Lower.Sim

open Millipede.Core

/-- A `return` expression simulates by locating the atom and returning words that represent its
value while preserving `Inv`. -/
private theorem ret_sim (width : Width) (a : Atom) : ExpSim width (.ret a) := by
  intro run low chk st fst out before eval
  have lowered := before.lowered
  rw [lowerExp_ret] at lowered
  obtain ⟨srcRes, mid, hSrc⟩ := M.bind_ok.1 lowered
  obtain ⟨code, src, ty⟩ := srcRes
  obtain ⟨ret, after, hRet⟩ := M.bind_ok.1 hSrc.2
  obtain ⟨lowCode, rfl⟩ := M.pure_ok.1 hRet.2
  simp only [seqs] at lowCode
  have srcOk := hSrc.1
  have retOk := hRet.1
  obtain ⟨v, value, rfl⟩ := by simpa only [Exp.eval, Option.map_eq_some_iff] using eval
  have inv := before.inv.tick
  have valueW : a.eval width st.cells = some v := by
    rw [← before.inv.runOk.coreWidth]
    exact value
  obtain ⟨fst₁, found⟩ := atomSrc_found inv srcOk valueW
  obtain rfl : ty = low.scope.resultTy :=
    atomSrc_typed before.agrees ⟨a, low.scope.resultTy, low.before, mid, code, src, ty⟩
      (by
        rw [← before.agrees.result]
        exact typed_ret before.typed)
      srcOk
  have hRetReady :=
    AtomFound.returnReady (a :=
      ⟨run, low.scope, low.before, mid, code, st.tick, { fst with cost := fst.cost + 1 }, fst₁, src,
        v⟩)
      ⟨found, inv, before.agrees.resultClass,
        (grows_atomSrc low.scope a low.before (code, src, low.scope.resultTy) mid srcOk).slots⟩
  obtain ⟨retData, retOut⟩ := emitReturn_ends hRetReady retOk
  obtain ⟨-, fuel, ran⟩ :=
    Ends.seq_normal (Reaches.tick fst 1) (Ends.seq_normal found.reach retOut.ends)
  have paid :=
    retOut.inv.withCost (cost := retData.fstOut.cost + retData.charged)
      (by
        simpa [retOut.costEq, found.fresh.cost, State.tick] using
          charge_le before.inv.cost (Nat.le_trans retOut.workLe before.workFits))
  refine ⟨fuel, ?_⟩
  rw [← lowCode, ran]
  exact ⟨v, rfl, retOut.returns, paid⟩

/-! ## The composition -/

mutual
/-- Every term simulates. The proof is by structural induction on the term, applying the theorem
of each construct to its parts. -/
public theorem expSim (width : Width) : (e : Exp) → ExpSim width e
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
  | .letIn _ bound body => letIn_sim width (expSim width bound) (expSim width body)
  | .assign p rhs => assign_sim width p rhs (expSim width rhs)
  | .seq first second => seq_sim width (expSim width first) (expSim width second)
  | .ite _ thenBranch elseBranch =>
    ite_sim width (expSim width thenBranch) (expSim width elseBranch)
  | .matchEnum _ arms => matchEnum_sim width (armsSim width arms)
  | .switch scrut cases arms dflt =>
    switch_sim width ⟨scrut, cases, arms, dflt⟩ (armsSim width arms) (expSim width dflt)
  | .loop _ty _lo _hi _lim body => loop_sim width (expSim width body)
  | .brk => brk_sim width
  | .cont => cont_sim width
  | .ret a => ret_sim width a
/-- Every arm of a list simulates. -/
public theorem armsSim (width : Width) : (arms : ExpList) → ArmsSim width arms
  | .nil => trivial
  | .cons arm rest => ⟨expSim width arm, armsSim width rest⟩
end

/-- Lowering preserves function meanings because every body simulates by `expSim` and `fn_sim`
lifts body simulation to full function realisation. -/
public theorem _root_.Millipede.Lower.statement : Lower.Statement :=
  fun width core flat f flatFn dataAddr free lowered premises =>
  fn_sim ⟨core, flat, f, flatFn, dataAddr, free⟩ (expSim width f.body) lowered premises

end Millipede.Lower.Sim
