module

public import Millipede.Meta.ProofLemmas
public import Millipede.Meta.VcNames

/-!
# Tactics of the library's proofs

The tactic macros and curated simp sets that proofs outside the elaborator use. Syntax, macros
and notation are refused in every file outside `Millipede/Meta/` (doc/decisions.md, Modularity),
since a macro can run elaborator code or rewrite the declarations `mp` generates, so the tactics
and custom simp attributes that proofs share are defined here.
-/

public section

namespace Millipede.Meta.ProofTactics

/-! ## Curated simp sets -/

attribute [mp_slice]
  Millipede.Slice.len
  Millipede.Slice.toVector
  Millipede.Slice.toList_ofVector
  Millipede.Slice.toList_toVector
  Vector.length_toList
  Vector.getElem_mk
  Vector.getElem_set_self
  Vector.getElem_set_ne
  Vector.toList_set
  List.getElem_toArray
  List.length_take
  List.length_drop
  List.length_append
  List.length_cons
  List.length_nil
  List.append_assoc
  List.nil_append
  List.append_nil
  Millipede.length_range_usize
  Millipede.list_drop_take_drop
  Millipede.list_take_take_sub
  Millipede.written_zero
  Millipede.written_set
  Millipede.written_map
  Millipede.written_put_bytes
  Millipede.written_append_bytes
  Millipede.length_written

attribute [mp_scalar]
  Millipede.Scalar.toNat
  Millipede.Scalar.toNat_usize
  Millipede.Scalar.toNat_u64
  Millipede.Scalar.toNat_u32
  Millipede.Scalar.toNat_u8
  Millipede.Scalar.bound
  Millipede.Scalar.bound_usize
  Millipede.Scalar.bound_u64
  Millipede.Scalar.bound_u32
  Millipede.Scalar.bound_u8
  Millipede.sizeMax_eq
  UInt64.toNat_ofNat'
  UInt8.toNat_ofNat'
  UInt8.lt_iff_toNat_lt
  UInt32.lt_iff_toNat_lt
  UInt64.lt_iff_toNat_lt
  UInt8.le_iff_toNat_le
  UInt32.le_iff_toNat_le
  UInt64.le_iff_toNat_le
  UInt64.toNat_sub_of_le
  UInt64.toNat_mod
  Nat.zero_add
  Nat.add_zero
  Nat.sub_zero
  id_eq

attribute [mp_state]
  Millipede.Window.pos
  Millipede.Window.end
  Millipede.Window.len
  Millipede.Window.start_lo
  Millipede.Window.start_hi
  Millipede.Window.rest_start
  Millipede.Window.rest_empty
  Millipede.Window.rest_whole
  Millipede.Window.rest_length
  Millipede.Window.rest_length_of_slice
  and_self
  true_and
  and_true
  decide_eq_true_eq
  decide_eq_false_iff_not
  Bool.not_eq_true'
  Bool.not_eq_false
  beq_iff_eq
  bne_iff_ne
  Nat.not_lt
  Nat.not_le

/-! ## Internal compiler tactics -/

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

/-! ## User proof tactics -/

/-- `mp_step [lemmas]` deterministically normalizes a verification condition goal: it injects
`Window.inside` / `Slice.bounded` / `Range.split_usize` facts, simplifies with `@[mp_slice]`,
`@[mp_scalar]`, `@[mp_state]` and any extra `lemmas`, and splits conjunctions and existentials
in the hypotheses without invoking `grind`. -/
syntax "mp_step" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| mp_step) =>
    `(tactic|
      (mp_norm
       try simp only [mp_slice, mp_scalar, mp_state, UInt8.reduceToNat, UInt32.reduceToNat, UInt64.reduceToNat] at *
       all_goals try mp_split_hyps))
  | `(tactic| mp_step [$extra,*]) =>
    `(tactic|
      (mp_norm
       try simp only [mp_slice, mp_scalar, mp_state, UInt8.reduceToNat, UInt32.reduceToNat, UInt64.reduceToNat, $extra,*] at *
       all_goals try mp_split_hyps))

/-- `mp_vc [lemmas]` runs `mp_vcgen` and normalizes all resulting goals with `mp_step`. -/
syntax "mp_vc" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| mp_vc) => `(tactic| (mp_vcgen; all_goals try mp_step))
  | `(tactic| mp_vc [$extra,*]) => `(tactic| (mp_vcgen; all_goals try mp_step [$extra,*]))

/-- `mp_arith [lemmas]` normalizes bounded `UInt64`/`UInt32`/`UInt8`/`USize` arithmetic and
slice/window bounds, then closes the goal with `omega` (or `exfalso; omega` for contradictory
obligations). -/
syntax "mp_arith" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| mp_arith) =>
    `(tactic|
      (mp_step
       first | omega | (exfalso; omega)))
  | `(tactic| mp_arith [$extra,*]) =>
    `(tactic|
      (mp_step [$extra,*]
       first | omega | (exfalso; omega)))

/-- `mp_bytes [lemmas]` simplifies canonical byte-order encodings (`decodeBE`/`encodeBE`,
`decodeLE`/`encodeLE`, `u32BE`/`u64BE`, `be2`/`be4`/`be8`, `le2`/`le4`/`le8`) and slice/scalar
normal forms. Requires `Millipede.Lib.Proof` (or `Millipede.Lib.Parser` / `Millipede.Lib.Bytes`)
to be in scope. -/
syntax "mp_bytes" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| mp_bytes) =>
    `(tactic|
      (try simp only [mp_slice, mp_scalar,
        Millipede.Lib.decodeBE_encodeBE, Millipede.Lib.decodeLE_encodeLE,
        Millipede.Lib.decodeBE_append,
        Millipede.Lib.encodeBE_two, Millipede.Lib.encodeBE_four, Millipede.Lib.encodeBE_eight,
        Millipede.Lib.Parser.u32BE_encode, Millipede.Lib.Parser.u64BE_encode,
        Millipede.Lib.Parser.be2_encode, Millipede.Lib.Parser.be4_encode,
        Millipede.Lib.Parser.be8_encode, Millipede.Lib.Parser.le2_encode,
        Millipede.Lib.Parser.le4_encode, Millipede.Lib.Parser.le8_encode] at *))
  | `(tactic| mp_bytes [$extra,*]) =>
    `(tactic|
      (try simp only [mp_slice, mp_scalar,
        Millipede.Lib.decodeBE_encodeBE, Millipede.Lib.decodeLE_encodeLE,
        Millipede.Lib.decodeBE_append,
        Millipede.Lib.encodeBE_two, Millipede.Lib.encodeBE_four, Millipede.Lib.encodeBE_eight,
        Millipede.Lib.Parser.u32BE_encode, Millipede.Lib.Parser.u64BE_encode,
        Millipede.Lib.Parser.be2_encode, Millipede.Lib.Parser.be4_encode,
        Millipede.Lib.Parser.be8_encode, Millipede.Lib.Parser.le2_encode,
        Millipede.Lib.Parser.le4_encode, Millipede.Lib.Parser.le8_encode, $extra,*] at *))

/-- `mp_frame [lemmas]` discharges preserved-field and footprint-independence conjunctions by
splitting hypotheses, normalizing state/slice projections, and closing `rfl` / `assumption` /
`omega` subgoals. -/
syntax "mp_frame" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

set_option hygiene false in
macro_rules
  | `(tactic| mp_frame) =>
    `(tactic|
      (all_goals try mp_split_hyps
       repeat' apply And.intro
       all_goals try simp only [mp_state, mp_slice, mp_scalar] at *
       all_goals try first | exact rfl | assumption | omega))
  | `(tactic| mp_frame [$extra,*]) =>
    `(tactic|
      (all_goals try mp_split_hyps
       repeat' apply And.intro
       all_goals try simp only [mp_state, mp_slice, mp_scalar, $extra,*] at *
       all_goals try first | exact rfl | assumption | omega))

end Millipede.Meta.ProofTactics
