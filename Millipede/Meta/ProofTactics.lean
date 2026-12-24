module

/-!
# Tactics of the library's proofs

The tactic macros that proofs outside the elaborator use. Syntax, macros and notation are
refused in every file outside `Millipede/Meta/` (doc/decisions.md, Modularity), since a macro can
run elaborator code or rewrite the declarations `mp` generates, so the few tactics the proofs
share are defined here. Each only names lemmas and definitions, which are resolved where the
tactic is used, so this module imports nothing of the library and nothing of `Lean`. The
quotations are unhygienic, so that a name in them means what it means where the tactic is used.
-/

public section

namespace Millipede.Meta.ProofTactics

/-- One step of `grows`, for the proofs of `Millipede/Compile/LowerSimAlloc.lean` that lowering
only allocates: the helpers of `lower` already shown to grow the allocation first, from the last
shown, then the combinators of the monad and the steps that take a term apart. A lemma not yet
declared where the tactic is used fails, and the next alternative is tried. -/
syntax "grows_step" : tactic

set_option hygiene false in
macro_rules
  | `(tactic| grows_step) =>
    `(tactic|
      first
      | with_reducible exact grows_argsWords ..
      | with_reducible exact grows_resolvePlace ..
      | with_reducible exact grows_toDest ..
      | with_reducible exact grows_atomOperand ..
      | with_reducible exact grows_homeDest ..
      | with_reducible exact grows_homeFor ..
      | with_reducible exact grows_atomSrc ..
      | with_reducible exact grows_copy ..
      |
        dsimp only [wordLoop, copyBytes, zeroBytes, bytesToWord, wordToBytes, accessOf, wordBytes,
          varSrc, indexAddr, memDest, tempFor, testEq, argWords, emitReturn, hiddenOf, callStmtOf,
          resultCodeOf, lowerCall]
      | with_reducible intro _
      | with_reducible exact grows_pure _
      | with_reducible exact grows_refuse _
      | with_reducible exact grows_freshSlot
      | with_reducible exact grows_addWork _
      | with_reducible exact grows_allocData _ _
      | with_reducible apply grows_bind
      | with_reducible apply grows_withinScope
      | with_reducible apply grows_mapM
      | split
      | dsimp only
      | with_reducible apply_assumption)

/-- Close a goal `Grows m` by taking `m` apart into the steps that grow the allocation and the
helpers of `lower` already shown to grow it. -/
macro "grows" : tactic => `(tactic| repeat' grows_step)

set_option hygiene false in
/-- The parts of a term make only the term's calls, which `simp` sees from the term's sites. -/
macro "sites_within" : tactic =>
  `(tactic|
    exact
      ⟨fun _ h => by simp [callSites, h], fun _ h => by simp [externSites, h], fun _ h => by
        simp [syscallSites, h]⟩)

/-- Unfold Core's evaluation of a call of a function, with the facts and definitions `extra`, for
the tests of `Millipede/Tests/NonVacuous.lean`. -/
syntax "core_eval" " [" Lean.Parser.Tactic.simpLemma,* "]" : tactic

set_option hygiene false in
macro_rules | `(tactic| core_eval [$extra,*]) => `(tactic| simp [$extra,*,
      Fn.meaning, entryCells, Exp.eval, Atom.eval, Atom.evalScalar, Place.resolve, State.get,
      State.set, State.tick, State.push, State.pop, State.cellAt, Outcome.pop, Outcome.value, BinOp.apply,
      BinOp.applyNat, BinOp.isSigned, Scalar.signed,
      finalValues, Val.get, Val.set, Signal.result, Scalar.result, Scalar.size, Ty.isByRef,
      Ty.isExclusive, Ctx.call, State.passArgs, State.passArg, State.writeBack, State.writeArg,
      Scalar.hasArith, Ctx.callExtern, Sig.syscallForm, externFinals, World.callExtern])

end Millipede.Meta.ProofTactics
