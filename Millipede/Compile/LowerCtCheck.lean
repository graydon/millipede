module

public import Millipede.Backend.FlatLeakage
public import Millipede.Compile.CtSound
public import Millipede.Compile.LowerCorrect

/-!
# Public constant-time lowering checks and callee assumptions

This module defines the public predicates and callee leakage assumptions required by
`Millipede.LowerCt.lowerFn_ct_sound`, keeping internal proof lemmas in `LowerCtBase`,
`LowerCtAtoms`, and `LowerCtExpr` out of the public interface of `Millipede.Compile.LowerCt`.
-/

namespace Millipede.LowerCt

open Millipede Millipede.Core Millipede.Core.Noninterference Millipede.LabelCheck
open Millipede.LabelSound Millipede.CtSound Millipede.Lower Millipede.Flat

/-- The label tree that `LabelCheck.retryBody` settles on when checking a `let` body. -/
@[expose]
public def retryLetTree (f : LabelTree → Result Out) : Nat → LabelTree → LabelTree
  | 0, t => t
  | n + 1, t =>
    match f t with
    | .error (.raise 0 sel need) =>
      let t' := t.raiseAt sel need
      if t' = t then t else retryLetTree f n t'
    | _ => t

mutual
/-- Extra constant-time checks required for `lower` to preserve leakage traces. -/
@[expose]
public def ctLowerOk (scope : LabelCheck.Scope) (cells : List LabelCheck.Cell) (pc : Bool) :
    Exp → Bool
  | .atom _ | .bin .. | .un .. | .read _ | .len _ | .mk .. | .ctor .. | .call .. | .brk | .cont |
    .ret _ => true
  | .borrow .. | .borrow2 .. | .slice .. => false
  | .checked _ _ lhs rhs =>
    match atomLabel cells lhs, atomLabel cells rhs with
    | .ok ll, .ok lr => !ll.isSecret && !lr.isSecret
    | _, _ => false
  | .letIn ty bound body =>
    match refBound cells bound with
    | some label =>
      match bound with
      | .borrow _ p | .slice _ p _ _ =>
        match placeLabel cells p, label with
        | .ok pl, .ok (cell, _) => !pl.index && ctLowerOk scope (cell :: cells) pc body
        | _, _ => false
      | _ =>
        match label with
        | .ok (cell, _) => ctLowerOk scope (cell :: cells) pc body
        | .error _ => false
    | none =>
      match ctCheck scope cells pc bound with
      | .ok b =>
        let after := pc || b.exit
        let t :=
          retryLetTree (fun t => ctCheck scope (⟨t, false⟩ :: cells) after body)
            (tyLeafCount ty + 1) b.tree
        ctLowerOk scope cells pc bound && ctLowerOk scope (⟨t, false⟩ :: cells) after body
      | .error _ => false
  | .assign _ rhs => ctLowerOk scope cells pc rhs
  | .seq first second | .ite _ first second =>
    ctLowerOk scope cells pc first && ctLowerOk scope cells pc second
  | .matchEnum _ arms => ctLowerOkArms scope (⟨.leaf pc, false⟩ :: cells) pc arms
  | .switch _ _ arms dflt => ctLowerOkArms scope cells pc arms && ctLowerOk scope cells pc dflt
  | .loop _ _ _ _ body =>
    match ctCheck scope (⟨.leaf pc, false⟩ :: cells) pc body with
    | .ok o =>
      ctLowerOk scope (⟨.leaf pc, false⟩ :: cells) pc body &&
        (!(o.exit && !pc) || ctLowerOk scope (⟨.leaf true, false⟩ :: cells) true body)
    | .error _ => false
/-- Extra constant-time checks on a list of match or switch arms. -/
@[expose]
public def ctLowerOkArms (scope : LabelCheck.Scope) (cells : List LabelCheck.Cell) (pc : Bool) :
    ExpList → Bool
  | .nil => true
  | .cons arm rest => ctLowerOk scope cells pc arm && ctLowerOkArms scope cells pc rest
end

/-- Extra constant-time lowering check for a function across all label instantiations. -/
@[expose]
public def ctLowerFnOk (labels : Callee → Option FnLabels) (f : Core.Fn) (own : FnLabels) : Bool :=
  (LabelCheck.instantiations own.vars).all fun inst =>
    let iv := fun v => inst.getD v false
    ctLowerOk ⟨labels, own.resTree.at iv⟩
      (LabelCheck.entryCells f.sig.params (own.paramTreesList.map (·.at iv))) false f.body

/-- Assumptions on the `fnLeak` traces of callees for `lowerFn_ct_sound`. This is proof-only
evidence that every Millipede callee invoked in `e` produces equal, defined leakage traces when
called on public-agreeing, shape-agreeing arguments. -/
public structure FlatCalleesLeak (lctx₁ lctx₂ : Flat.LeakCtx 64) (e : Exp) : Prop where
  /-- every callee in `Lower.callSites e` has equal, defined `fnLeak` on related inputs -/
  fns :
    ∀ sym sig,
      (sym, sig) ∈ Lower.callSites e →
        ∀ (w₁ w₂ : World) (vals₁ vals₂ : List Val) (words₁ words₂ : List (Word 64))
          (mem₁ mem₂ : Memory) (conv : Convention) (paramTrees : List LabelTree)
          (slices : List Bool),
          Convention.ofSig .w64 sig = .ok conv →
            paramTrees.length = sig.params.length →
            slices.length ≤ sig.params.length →
            (∀ own,
              lctx₁.labels (.fn sym) = some own →
                ∃ inst, paramTrees = own.paramTreesList.map (·.at inst) ∧ slices = own.slices) →
            (lctx₁.labels (.fn sym) = none →
              paramTrees = sig.params.map (fun _ => .leaf false) ∧
                slices = sig.params.map (fun _ => false)) →
            PublicAgree paramTrees vals₁ vals₂ →
            ShapeAgree slices vals₁ vals₂ →
            publicTrace lctx₁.labels w₁ = publicTrace lctx₁.labels w₂ →
            (argsView .w64 mem₁ conv.params sig.params vals₁
                  (Lower.paramWords conv (words₁.map (·.toNat)))).represents =
              true →
            (argsView .w64 mem₂ conv.params sig.params vals₂
                  (Lower.paramWords conv (words₂.map (·.toNat)))).represents =
              true →
            lctx₁.fnLeak sym w₁ words₁ mem₁ = lctx₂.fnLeak sym w₂ words₂ mem₂ ∧
              lctx₁.fnLeak sym w₁ words₁ mem₁ ≠ none

end Millipede.LowerCt
