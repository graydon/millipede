module

public import Millipede.Translate.SoundScalar

/-!
# Soundness of the typed denotation

`Exp.sound` proves that whenever the denotation of a typed term produces a result, the Core
meaning of the term's erasure produces its encoding. The proof proceeds by induction on typed terms
in any setting where each callee agrees with its normal form. `Exp.den_fits` proves orthogonally
that when the store, callees, and context fit a target width, every value produced by the
denotation fits that width.

## Theorem map

- `Setting` and `Erases` package the evaluation context, callee agreement, and kernel-checked
  erasure obligations of a function body.
- `binK_some`, `checkedK_some`, and `unK_some` relate scalar operations to Core, delegating signed
  and conversion cases to `Millipede.Translate.SoundScalar`.
- `Place.getK_sound` and `Place.setK_sound` relate place reads and writes to Core path resolution
  and state updates.
- `Args.eval_erase` relates call argument evaluation, borrows, and exclusive write-back to Core.
- `Exp.sound` proves denotation soundness against `Core.Exp.eval`, and `Exp.den_fits` proves
  width-fitting preservation under `ValFits` and `StoreFits`.
- `Exp.agrees`, `Exp.agreesFx`, `Exp.agrees_fits`, `Exp.agreesFx_fits`, and `Fun.via_agree` are
  the public theorems invoked by `mp def` and the test suite.
-/

namespace Millipede.Typed

open Millipede.Core (Val State Outcome Signal Ctx Width BinOp CheckedOp UnOp)

/-! ## Values and stores -/

/-- A scalar Lean value encodes as `Val.scalar` of its natural value. -/
private theorem scalar_val (s : Core.Scalar) (x : s.code.lean) :
    s.code.val x = .scalar s (s.nat x) := by cases s <;> rfl

/-- The encoded cell list of a store has the same length as its scope. -/
private theorem Store.length_cells :
    {codes : List Code} → (s : Store codes) → s.cells.length = codes.length
  | [], _ => rfl
  | _ :: _, s => by simp [Store.cells, Store.length_cells s.2]

/-- Every variable's de Bruijn index is strictly below its scope's length. -/
private theorem Var.idx_lt {scope : List Code} {c : Code} (v : Var scope c) :
    v.idx < scope.length := by induction v <;> simp [Var.idx, *]

/-- Indexing a store's encoded cells at a variable's index returns its encoded value. -/
private theorem Var.getElem_cells {scope : List Code} {c : Code} (v : Var scope c)
    (s : Store scope) : s.cells[v.idx]? = some (c.val (v.get s)) := by
  induction v <;> simp [Var.idx, Var.get, Store.cells, *]

/-- Writing a variable's own current value back to a store leaves the store unchanged. -/
private theorem Var.set_get {scope : List Code} {c : Code} (v : Var scope c) (s : Store scope) :
    v.set s (v.get s) = s := by
  induction v with
  | zero => rfl
  | succ _ ih => exact congrArg (Prod.mk _) (ih _)

/-- Updating a variable updates only its entry in the encoded cell list. -/
private theorem Var.set_cells {scope : List Code} {c : Code} (v : Var scope c) (s : Store scope)
    (x : c.lean) : (v.set s x).cells = s.cells.set v.idx (c.val x) := by
  induction v <;> simp [Var.idx, Var.set, Store.cells, *]

/-- Target store and replacement value for updating one variable. This is data. -/
private structure VarWrite (scope : List Code) (c : Code) where
  /-- the store before the update -/
  store : Store scope
  /-- the new value written to the variable -/
  val : c.lean

/-- Updating a variable preserves every cell at any other de Bruijn index. -/
private theorem Var.set_frame {scope : List Code} {c : Code} (v : Var scope c)
    (w : VarWrite scope c) {i : Nat} (hi : i ≠ v.idx) :
    (v.set w.store w.val).cells[i]? = w.store.cells[i]? := by
  rw [Var.set_cells, List.getElem?_set_ne (Ne.symm hi)]

/-- A numeral below the size of its type on a 32-bit target is below it on every target. -/
private theorem size_w32_le (s : Core.Scalar) (width : Width) : s.size .w32 ≤ s.size width := by
  cases s <;> simp only [Core.Scalar.size, Width.w32, Nat.le_refl]
  rcases width.valid with h | h <;> simp [h]

/-- A Lean value fits a code at `width` when its Core encoding is admitted at the code's Core
type, or as a slice's elements when the code is a slice. -/
@[expose]
public def ValFits (width : Width) (c : Code) (x : c.lean) : Prop :=
  match c.ty, c.val x with
  | .slice _ elem, .agg elems => elems.all (elem.admits width) = true
  | .slice _ _, .slice _ _ len => len < 2 ^ width.bits
  | ty, v => ty.admits width v = true

/-- Every value in a store fits its code at `width`. -/
@[expose]
public def StoreFits (width : Width) : {codes : List Code} → Store codes → Prop
  | [], _ => True
  | c :: _, s => ValFits width c s.1 ∧ StoreFits width s.2

/-- A true boolean conjunction yields both conjuncts. -/
private theorem and_true_pair {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Bool.and_eq_true _ _ |>.mp h

/-- A false boolean disjunction yields both disjuncts false. -/
private theorem or_false_pair {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false :=
  Bool.or_eq_false_iff.mp h

/-- A scalar numeral that fits in 32 bits encodes directly as `Val.scalar s n`. -/
private theorem ofNat_val (s : Core.Scalar) {n : Nat} (fits : n < s.size .w32) :
    s.code.val (ofNat s n) = .scalar s n := by
  cases s with
  | bool =>
    match n, fits with
    | 0, _ => rfl
    | 1, _ => rfl
  | _ =>
    simp_all [ofNat, Code.val, Data.toVal, Core.Scalar.size, Width.w32, UInt64.toNat_ofNat,
      UInt8.toNat_ofNat, UInt32.toNat_ofNat, Nat.mod_eq_of_lt]
    try rfl

/-- Evaluating an erased atom on a store's cells produces the encoded value of its denotation. -/
private theorem Atom.eval_erase (width : Width) {scope : List Code} {c : Code} (a : Atom scope c)
    (s : Store scope) : a.erase.eval width s.cells = some (c.val (a.den s)) := by
  cases a with
  | var v => exact v.getElem_cells s
  | lit ty n fits =>
    simp [Atom.erase, Core.Atom.eval, Atom.den, ofNat_val ty fits,
      Nat.lt_of_lt_of_le fits (size_w32_le ty width)]
  | unit => rfl

/-- Evaluating an erased scalar atom yields the natural encoding of its denotation. -/
private theorem Atom.evalScalar_erase (width : Width) {scope : List Code} {s : Core.Scalar}
    (a : Atom scope s.code) (st : Store scope) :
    a.erase.evalScalar width st.cells s = some (s.nat (a.den st)) := by
  simp [Core.Atom.evalScalar, a.eval_erase, scalar_val]

/-! ## Operations -/

/-- A continuation and expected answer for an `Option.bind` step. This is data. -/
private structure OptKont (α : Type) where
  /-- the continuation's result type -/
  answerTy : Type
  /-- the continuation receiving the bound value -/
  kont : α → Option answerTy
  /-- the expected answer -/
  answer : answerTy

/-- A guarded `pure` that returns `some a` guarantees its guard holds and `v = a`. -/
private theorem ite_throw_eq_some {α : Type} {P : Prop} [Decidable P] {v a : α}
    (h : (if P then (pure v : Option α) else throw ()) = some a) : P ∧ v = a := by
  split at h <;> simp_all [pure, throw, throwThe, MonadExceptOf.throw]

/-- A dependent guarded `pure` that returns `some a` guarantees its guard holds and `v hp = a`. -/
private theorem dite_throw_eq_some {α : Type} {P : Prop} [Decidable P] {v : P → α} {a : α}
    (h : (if h : P then (pure (v h) : Option α) else throw ()) = some a) : ∃ hp : P, v hp = a := by
  split at h <;> simp_all [pure, throw, throwThe, MonadExceptOf.throw]

/-- Array, slice span, and relative element index for a span access. This is data. -/
private structure SpanAccess (α : Type) (n : Nat) where
  /-- the backing array -/
  arr : Arr α n
  /-- the slice span inside the array -/
  span : Span
  /-- the element index relative to the span -/
  index : usize

/-- A successful `Op.spanIdx` guarantees both the span bound and the backing-array bound, and
returns the element at `span.start + index`. -/
private theorem spanIdx_eq_some {α : Type} {n : Nat} (acc : SpanAccess α n) {v : α}
    (h : Op.spanIdx acc.arr acc.span acc.index = some v) :
    ∃ (_ : acc.index < acc.span.len) (hin : acc.span.start + acc.index < n),
      v = acc.arr[acc.span.start + acc.index] := by
  simp only [Op.spanIdx, Op.idx] at h
  split at h
  · rename_i hi
    split at h
    · rename_i hin
      exact ⟨hi, hin, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- A successful `Op.spanSet` guarantees both bounds and yields the updated array. -/
private theorem spanSet_eq_some {α : Type} {n : Nat} (acc : SpanAccess α n) {y : α} {a' : Arr α n}
    (h : Op.spanSet acc.arr acc.span acc.index y = some a') :
    ∃ (_ : acc.index < acc.span.len) (hin : acc.span.start + acc.index < n),
      a' = acc.arr.set (acc.span.start + acc.index) y hin := by
  simp only [Op.spanSet, Op.set] at h
  split at h
  · rename_i hi
    split at h
    · rename_i hin
      exact ⟨hi, hin, (Option.some.inj h).symm⟩
    · cases h
  · cases h

/-- Operation and operand scalar type of one checked scalar operation. This is data. -/
private structure CheckedSpec where
  /-- the checked operation -/
  op : CheckedOp
  /-- the operand scalar type -/
  scalar : Core.Scalar

/-- Inputs and continuation of one checked scalar operation in `checkedK`. This is data. -/
private structure CheckedKCall where
  /-- the operation and operand scalar type -/
  spec : CheckedSpec
  /-- the left and right operand values -/
  args : BinArgs spec.scalar
  /-- the continuation receiving the `Result` -/
  cont : ScalarKont (checkedResult spec.scalar).lean

/-- `checkedK` evaluated `call` to `call.cont.answer`. -/
private def CheckedKCall.Ran (call : CheckedKCall) : Prop :=
  checkedK call.spec.op call.spec.scalar call.args.lhs call.args.rhs call.cont.kont =
    some call.cont.answer

/-- Core's checked operation produces a `Result` that `call.cont.kont` carries to
`call.cont.answer`. -/
private def CheckedKCall.Matches (call : CheckedKCall) (width : Width) : Prop :=
  ∃ x,
    call.spec.op.apply width call.spec.scalar (call.spec.scalar.nat call.args.lhs)
          (call.spec.scalar.nat call.args.rhs) =
        some ((checkedResult call.spec.scalar).val x) ∧
      call.cont.kont x = some call.cont.answer

/-- Every binary operation in `binK` agrees with Core's `BinOp.apply` on the operands' numbers. -/
private theorem binK_some (width : Width) (call : BinKCall) (ran : call.Ran) :
    call.Matches width := by
  cases hs : call.spec.scalar
  case i64 => exact binK_some_signed width call (.inl hs) ran
  case i32 => exact binK_some_signed width call (.inr hs) ran
  all_goals
    cases call with
    | mk spec args cont =>
      cases spec with
      | mk op scalar =>
        cases args with
        | mk lhs rhs =>
          dsimp only at hs
          subst hs
          unfold BinKCall.Ran at ran
          unfold BinKCall.Matches
          dsimp only at ran ⊢
          cases op <;> simp only [binK, reduceCtorEq] at ran
          all_goals
            first
            | contradiction
            | ( refine ⟨_, ?_, ran⟩
                clear ran cont)
            | ( obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp ran
                refine ⟨x, ?_, hk⟩
                clear ran hk cont
                simp only [Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.shl, Op.shr] at hx
                obtain ⟨_, rfl⟩ := ite_throw_eq_some hx)
          all_goals
            simp_all [BinOp.apply, BinOp.applyNat, BinOp.isSigned, Core.Scalar.signed,
              Core.Scalar.result, Core.Scalar.hasWrap, Core.Scalar.hasBits, Core.Scalar.hasArith,
              Core.Scalar.size, Core.Scalar.nat, Code.val, Data.toVal, Core.Scalar.shiftBits,
              Scalar.toNat, Scalar.bound, sizeMax, UInt64.toNat_inj, UInt8.toNat_inj,
              UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,
              UInt8.le_iff_toNat_le, UInt64.toNat_sub, UInt8.toNat_sub, Nat.mod_eq_of_lt,
              decide_eq_true_eq, UInt32.toNat_inj, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le,
              UInt32.toNat_sub]
          all_goals
            first
            | omega
            | ( have : UInt64.toNat rhs < 18446744073709551616 := UInt64.toNat_lt_size rhs
                omega)
            | ( have : UInt8.toNat rhs < 256 := UInt8.toNat_lt_size rhs
                omega)
            | ( have : UInt32.toNat rhs < 4294967296 := UInt32.toNat_lt_size rhs
                omega)
            | (split <;> split <;> simp_all)
            | exact decide_eq_true (Nat.lt_of_lt_of_le ‹_› (pow32_le width))
            | (cases lhs <;> cases rhs <;> rfl)

/-- Every checked operation in `checkedK` agrees with Core's `CheckedOp.apply`. -/
private theorem checkedK_some (width : Width) (call : CheckedKCall) (ran : call.Ran) :
    call.Matches width := by
  cases call with
  | mk spec args cont =>
    cases spec with
    | mk op scalar =>
      cases args with
      | mk lhs rhs =>
        unfold CheckedKCall.Ran at ran
        unfold CheckedKCall.Matches
        dsimp only at ran ⊢
        cases op <;> cases scalar <;> simp only [checkedK, reduceCtorEq] at ran
        all_goals try contradiction
        case add.usize |
          mul.usize =>
          obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp ran
          simp only [Op.add, Op.mul, Scalar.toNat, Scalar.bound, sizeMax] at hx
          obtain ⟨hlt, rfl⟩ := ite_throw_eq_some hx
          have h32 : _ < 2 ^ width.bits :=
            Nat.lt_of_lt_of_le (show _ < 2 ^ 32 by omega) (pow32_le width)
          refine ⟨.ok _, ?_, hk⟩
          simp only [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size, Core.Scalar.nat,
            Code.val, Data.toVal, id] at h32 ⊢
          simp [h32]
        all_goals
          split at ran <;> rename_i hcond <;> refine ⟨_, ?_, ran⟩
          all_goals
            simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size, Core.Scalar.nat,
              Code.val, Data.toVal, UInt64.toNat_add, UInt8.toNat_add, UInt64.toNat_mul,
              UInt8.toNat_mul, UInt64.toNat_sub, UInt8.toNat_sub]
          all_goals
            first
            | ( simp [hcond]
                first
                | omega
                | ( have : lhs.toNat < 18446744073709551616 := lhs.toNat_lt_size
                    have : rhs.toNat < 18446744073709551616 := rhs.toNat_lt_size
                    omega)
                | ( have : lhs.toNat < 256 := lhs.toNat_lt_size
                    have : rhs.toNat < 256 := rhs.toNat_lt_size
                    omega))
            | simp [hcond]
            | simp [show _ < 256 by omega, Nat.mod_eq_of_lt (by omega : _ < 256)]
            | simp [show ¬_ < 256 by omega]

/-- Every unary operation in `unK` agrees with Core's `UnOp.apply`. -/
private theorem unK_some (width : Width) (call : UnKCall) (ran : call.Ran) :
    call.Matches width := by
  cases hop : call.spec.op
  case conv target => exact unK_conv width call hop ran
  case convW target => exact unK_convW width call hop ran
  all_goals
    rcases call with ⟨spec, arg, cont⟩
    rcases spec with ⟨op, scalar⟩
    dsimp only at hop
    subst hop
    unfold UnKCall.Ran at ran
    unfold UnKCall.Matches
    dsimp only at ran ⊢
    cases scalar <;> simp only [unK, reduceCtorEq] at ran
    all_goals
      first
      | contradiction
      | ( refine ⟨_, ?_, ran⟩
          clear ran cont)
      | ( obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp ran
          refine ⟨x, ?_, hk⟩
          clear ran hk cont
          simp only [Op.wordToU8, Op.usizeToU8, Op.wordToUsize, Op.usizeToWord] at hx
          split at hx <;>
            simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw,
              Option.some.injEq] at hx
          subst hx)
    all_goals
      simp_all [UnOp.apply, Core.Scalar.size, Core.Scalar.nat, Code.val, Data.toVal, Width.max,
        sizeMax, UInt64.toNat_not, UInt8.toNat_not, UInt64.toNat_toUInt8, UInt8.toNat_toUInt64,
        Nat.mod_eq_of_lt, UInt32.toNat_not]
  case not.bool => cases arg <;> rfl
  case toU64.usize.isTrue h => exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))).symm
  case toUsize.u64.isTrue h =>
    have := pow32_le width
    simp [show UInt64.toNat arg ≤ 2 ^ width.bits - 1 by omega]
  case toUsize.u8 =>
    have := pow32_le width
    have : UInt8.toNat arg < 256 := UInt8.toNat_lt_size arg
    simp [show UInt8.toNat arg ≤ 2 ^ width.bits - 1 by omega]

/-! ## Places -/

/-- A Core evaluation state whose cell stack holds the encoded values of a typed store. This is a
mix: `store` and `state` are data and `cellsEq` is evidence. -/
private structure StoreState (scope : List Code) where
  /-- the typed store -/
  store : Store scope
  /-- the Core evaluation state -/
  state : State
  /-- the Core state holds the store's encoded cells -/
  cellsEq : state.cells = store.cells

/-- A Core state holding a prefix of cells above a typed store's encoded cells. This is a mix:
`prefixCells`, `store`, and `state` are data and `cellsEq` is evidence. -/
private structure PrefixedState (scope : List Code) where
  /-- the extra cells pushed above the store -/
  prefixCells : List Val
  /-- the typed store below the prefix -/
  store : Store scope
  /-- the Core evaluation state -/
  state : State
  /-- the Core state holds `prefixCells ++ store.cells` -/
  cellsEq : state.cells = prefixCells ++ store.cells

/-- Reference parameter and target cell with the location check from `Place.deref`. This is a mix:
`exclusive`, `level`, `ref`, and `target` are data and `located` is evidence. -/
private structure DerefSpec (scope : List Code) (c : Code) where
  /-- whether the reference is exclusive -/
  exclusive : Bool
  /-- the Core cell level of the target -/
  level : Nat
  /-- the reference parameter variable -/
  ref : Var scope (Code.ref exclusive level c)
  /-- the target cell variable in the store -/
  target : Var scope c
  /-- the target variable's de Bruijn index matches `level` -/
  located : (target.idx + level + 1 == scope.length) = true

/-- A cell variable and field chain known to lie at `path` in `scope`. This is a mix: `root`,
`base`, `fields`, and `path` are data and `located` is evidence. -/
private structure LocatedFields (scope : List Code) (d : Code) where
  /-- the code of the root cell variable -/
  root : Code
  /-- the cell variable holding the root structure -/
  base : Var scope root
  /-- the field chain from the root cell to the target part -/
  fields : Fields root d
  /-- the Core path corresponding to `base` followed by `fields` -/
  path : Core.Path
  /-- `base` and `fields` match `path` in `scope` -/
  located : ((base.idx + path.root + 1 == scope.length) && (fields.sel == path.sel)) = true

/-- Mutability, target path, and element code of a `Code.span`. This is data. -/
private structure SpanSpec where
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- the Core path of the backing array -/
  path : Core.Path
  /-- the element code -/
  elem : Code

/-- The `Code` described by a `SpanSpec`. -/
private abbrev SpanSpec.code (spec : SpanSpec) : Code :=
  Code.span spec.exclusive spec.path spec.elem

/-- Resolving a variable place within bounds yields its bottom-up cell level. -/
private theorem resolve_var (width : Width) (st : State) {i : Nat} (h : i < st.cells.length) :
    (Core.Place.var i).resolve width st = some ⟨st.cells.length - 1 - i, []⟩ := by
  simp [Core.Place.resolve, h]

/-- Reading a variable's root path from `st` returns its entry in `st.cells`. -/
private theorem get_var (st : State) {i : Nat} (h : i < st.cells.length) :
    st.get ⟨st.cells.length - 1 - i, []⟩ = st.cells[i]? := by
  simp only [State.get, State.cellAt]
  rw [ite_eq_left (by omega), show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega]
  cases st.cells[i]? <;> rfl

/-- Writing a variable's root path in `st` updates entry `i` in `st.cells`. -/
private theorem set_var (st : State) {i : Nat} (h : i < st.cells.length) (v : Val) :
    st.set ⟨st.cells.length - 1 - i, []⟩ v = some { st with cells := st.cells.set i v } := by
  simp only [State.set, State.cellAt]
  rw [ite_eq_left (by omega), show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega]
  obtain ⟨cell, hcell⟩ := Option.isSome_iff_exists.mp (by simp [h] : st.cells[i]?.isSome)
  simp [hcell, Core.Val.set]

/-- Replacing a part one step below a path replaces, at the path, the value there by that value
with the part replaced. -/
private theorem Val.set_snoc :
    ∀ (v : Val) (sel : List Nat) (k : Nat) (new : Val),
      v.set (sel ++ [k]) new = (v.get sel).bind fun w => (w.set [k] new).bind (v.set sel)
  | v, [], k, new => by cases v.set [k] new <;> simp [Core.Val.get, Core.Val.set]
  | .agg elems, j :: sel, k, new => by
    simp only [List.cons_append, Core.Val.set, Core.Val.get]
    cases elems[j]? with
    | none => rfl
    | some e =>
      simp only [Val.set_snoc e sel k new]
      cases e.get sel with
      | none => rfl
      | some w =>
        simp only [Option.bind_some]
        cases w.set [k] new <;> rfl
  | .unit, _ :: _, _, _ | .scalar .., _ :: _, _, _ | .enum .., _ :: _, _, _ | .ref _, _ :: _, _, _ |
    .slice .., _ :: _, _, _ => rfl

/-- Reading a path extended by one selector reads the prefix path and then selects `k`. -/
private theorem State.get_snoc (st : State) (path : Core.Path) (k : Nat) :
    st.get { path with sel := path.sel ++ [k] } = (st.get path).bind (·.get [k]) := by
  simp only [State.get]
  split <;> simp [Core.Val.get_append]

/-- Writing a path extended by one selector updates the subvalue at `path` and writes it back. -/
private theorem State.set_snoc (st : State) (path : Core.Path) (k : Nat) (v : Val) :
    st.set { path with sel := path.sel ++ [k] } v =
      (st.get path).bind fun w => (w.set [k] v).bind (st.set path) := by
  simp only [State.set, State.get]
  split
  · rename_i cell hcell
    simp only [Val.set_snoc]
    cases cell.get path.sel with
    | none => rfl
    | some w =>
      simp only [Option.bind_some]
      cases w.set [k] v <;> simp [State.set, hcell]
  · rfl

/-- A variable's index is within `ss.state.cells` and its root path holds its encoded value. -/
private theorem var_at_cells {scope : List Code} {c : Code} (v : Var scope c)
    (ss : StoreState scope) :
    v.idx < ss.state.cells.length ∧
      ss.state.get ⟨ss.state.cells.length - 1 - v.idx, []⟩ = some (c.val (v.get ss.store)) := by
  have hlt : v.idx < ss.state.cells.length := by
    rw [ss.cellsEq, Store.length_cells]
    exact v.idx_lt
  refine ⟨hlt, ?_⟩
  rw [get_var ss.state hlt, ss.cellsEq, Var.getElem_cells]

/-- The place a reference parameter names resolves to the path of its target cell. -/
private theorem resolve_deref (width : Width) {scope : List Code} {c : Code}
    (spec : DerefSpec scope c) (ss : StoreState scope) :
    (Core.Place.deref (.var spec.ref.idx)).resolve width ss.state =
      some ⟨scope.length - 1 - spec.target.idx, []⟩ := by
  obtain ⟨hlt, hget⟩ := var_at_cells spec.ref ss
  have hvar := resolve_var width ss.state hlt
  have hloc := beq_iff_eq.mp spec.located
  simp only [Core.Place.resolve] at hvar ⊢
  simp only [hvar]
  rw [hget]
  show some (⟨spec.level, []⟩ : Core.Path) = _
  congr 2
  omega

/-- Shifting a Core place by zero binders leaves it unchanged. -/
private theorem shiftPlace_zero : ∀ p : Core.Place, shiftPlace 0 p = p
  | .var _ => rfl
  | .field base _ => by rw [shiftPlace, shiftPlace_zero base]
  | .index base a => by cases a <;> simp [shiftPlace, shiftAtom, shiftPlace_zero base]
  | .deref base => by rw [shiftPlace, shiftPlace_zero base]

/-- Place resolution depends only on a Core state's cell list. -/
private theorem resolve_cells (width : Width) {st st' : State} (h : st.cells = st'.cells) :
    ∀ p : Core.Place, p.resolve width st = p.resolve width st'
  | .var _ => by simp [Core.Place.resolve, h]
  | .field base _ => by simp [Core.Place.resolve, resolve_cells width h base]
  | .index base _ | .deref base => by
    simp [Core.Place.resolve, resolve_cells width h base, State.get, State.cellAt, h]

/-- A place without an element resolves to its static path in a state that holds a store of its
scope under more cells innermost, read under as many more binders. -/
private theorem Place.resolve_static (width : Width) {scope : List Code} {c : Code}
    (p : Place scope c) (hp : p.static = true) (ps : PrefixedState scope) :
    (shiftPlace ps.prefixCells.length p.erase).resolve width ps.state = some p.staticPath := by
  have hlen : ps.state.cells.length = ps.prefixCells.length + scope.length := by
    simp [ps.cellsEq, Store.length_cells]
  induction p with
  | var _ v =>
    have := v.idx_lt
    simp only [Place.erase, shiftPlace, Core.Place.resolve, hlen, Place.staticPath]
    split <;> simp_all <;> omega
  | field _ _ ih =>
    simp_all [Place.erase, shiftPlace, Core.Place.resolve, Place.static, Place.staticPath]
  | elem
  | span => simp [Place.static] at hp
  | @deref _ _ level _ ref target located =>
    have := ref.idx_lt
    have hi : ref.idx + ps.prefixCells.length < ps.state.cells.length := by omega
    have hg :
      ps.state.get ⟨ps.state.cells.length - 1 - (ref.idx + ps.prefixCells.length), []⟩ =
        some (.ref ⟨level, []⟩) := by
      rw [get_var ps.state hi, ps.cellsEq, List.getElem?_append_right (by omega),
        Nat.add_sub_cancel, Var.getElem_cells]
      rfl
    simp only [beq_iff_eq] at located
    simp only [Place.erase, shiftPlace, Core.Place.resolve, hi, ite_true, hg, Place.staticPath]
    congr 2
    omega

/-- A `Code.span` value encodes directly as `Val.slice`. -/
private theorem span_val {e : Bool} {path : Core.Path} {c : Code} (sp : (Code.span e path c).lean) :
    (Code.span e path c).val sp = .slice path sp.start sp.len :=
  (rfl)

/-- A `Code.slice` value encodes as `Val.agg` of its encoded elements. -/
private theorem slice_val {c : Code} (x : (Code.slice c).lean) :
    (Code.slice c).val x = .agg (x.toList.map c.val) :=
  (rfl)

/-- A `Code.arr` value encodes as `Val.agg` of its encoded elements. -/
private theorem arr_val {c : Code} {n : Nat} (a : (Code.arr c n).lean) :
    (Code.arr c n).val a = .agg (a.toList.map c.val) :=
  (rfl)

/-- Indexing `a.toList` within bounds yields `some a[i]`. -/
private theorem arr_getElem? {α : Type} {n : Nat} (a : Arr α n) (i : usize) (h : i < n) :
    a.toList[i]? = some a[i] := by simp [h]

/-- Reading index `i` from an encoded array returns the encoded element `a[i]`. -/
private theorem arr_val_get {c : Code} {n : Nat} (a : Vector c.lean n) (i : usize) (h : i < n) :
    ((Code.arr c n).val a).get [i] = some (c.val a[i]) := by
  change (Val.agg (a.toList.map c.val)).get [i] = _
  simp [Core.Val.get, arr_getElem? a i h]

/-- Updating index `i` of an encoded array matches encoding `a.set i y h`. -/
private theorem arr_val_set {c : Code} {n : Nat} (a : Vector c.lean n) (i : usize) (y : c.lean)
    (h : i < n) :
    ((Code.arr c n).val a).set [i] (c.val y) = some ((Code.arr c n).val (a.set i y h)) := by
  change
    (Val.agg (a.toList.map c.val)).set [i] (c.val y) = some (.agg ((a.set i y h).toList.map c.val))
  simp [Core.Val.set, arr_getElem? a i h, Vector.toList_set, ← List.map_set]

/-- Reading a field chain in Core from a path holding `c.val x` yields `d.val (fs.get x)`. -/
private theorem Fields.get_val {c d : Code} (fs : Fields c d) (x : c.lean) {st : State}
    {path : Core.Path} (hg : st.get path = some (c.val x)) :
    st.get { path with sel := path.sel ++ fs.sel } = some (d.val (fs.get x)) := by
  induction fs generalizing path with
  | nil => simpa [sel, get] using hg
  | cons base f ih =>
    rw [sel, get, ← List.append_assoc,
      State.get_snoc st { path with sel := path.sel ++ base.sel } f.idx, ih hg, Option.bind_some,
      f.get_val]

/-- Inputs and continuation for updating a field chain in Core from a known root value. This is a
mix: `state`, `path`, `rootVal`, `newVal`, and `ok` are data and `got` is evidence. -/
private structure FieldSetCall (c d : Code) where
  /-- the Core state -/
  state : State
  /-- the Core path of the root value -/
  path : Core.Path
  /-- the Lean root value before the update -/
  rootVal : c.lean
  /-- the new value written to the target field -/
  newVal : d.lean
  /-- the continuation receiving the updated root value -/
  ok : OptKont c.lean
  /-- the Core state holds `c.val rootVal` at `path` -/
  got : state.get path = some (c.val rootVal)

/-- Updating a field chain via `Fields.setK` produces a root value `z` whose Core write at `path`
matches writing `d.val call.newVal` at `path.sel ++ fs.sel`. -/
private theorem Fields.setK_val {c d : Code} (fs : Fields c d) (call : FieldSetCall c d)
    (h : fs.setK call.rootVal call.newVal call.ok.kont = some call.ok.answer) :
    ∃ z,
      call.state.set { call.path with sel := call.path.sel ++ fs.sel } (d.val call.newVal) =
          call.state.set call.path (c.val z) ∧
        call.ok.kont z = some call.ok.answer := by
  induction fs with
  | nil => exact ⟨call.newVal, by simp [sel], h⟩
  | cons base f
    ih =>
    obtain ⟨w, hw, hk⟩ := f.setK_val (base.get call.rootVal) call.newVal _ h
    obtain ⟨z, hz, hk'⟩ := ih ⟨call.state, call.path, call.rootVal, w, call.ok, call.got⟩ hk
    refine ⟨z, ?_, hk'⟩
    rw [sel, ← List.append_assoc,
      State.set_snoc call.state { call.path with sel := call.path.sel ++ base.sel } f.idx,
      base.get_val call.rootVal call.got]
    simp only [Option.bind_some, hw, hz]

/-- A chain of fields below a cell variable reads that cell's part at `loc.path`. -/
private theorem Fields.span_at {scope : List Code} {d : Code} (loc : LocatedFields scope d)
    (ss : StoreState scope) :
    ss.state.get loc.path = some (d.val (loc.fields.get (loc.base.get ss.store))) := by
  have hlen : ss.state.cells.length = scope.length := by rw [ss.cellsEq, Store.length_cells]
  have hlt : loc.base.idx < ss.state.cells.length := by
    rw [hlen]
    exact loc.base.idx_lt
  have hloc := loc.located
  simp only [Bool.and_eq_true, beq_iff_eq] at hloc
  have hbase : ss.state.get ⟨loc.path.root, []⟩ = some (loc.root.val (loc.base.get ss.store)) := by
    rw [show loc.path.root = ss.state.cells.length - 1 - loc.base.idx by omega,
      get_var ss.state hlt, ss.cellsEq, Var.getElem_cells]
  have hfs := loc.fields.get_val (loc.base.get ss.store) hbase
  have hpath : loc.path = ⟨loc.path.root, loc.fields.sel⟩ := by
    cases hp : loc.path
    simp only [hp] at hloc
    exact congrArg (Core.Path.mk _) hloc.2.symm
  rw [hpath]
  simpa using hfs

/-- Writing a variable's encoded value at its root path updates `ss.state.cells` to
`(v.set ss.store y).cells`. -/
private theorem set_var_at {scope : List Code} {c : Code} (v : Var scope c) (ss : StoreState scope)
    (y : c.lean) :
    ss.state.set ⟨scope.length - 1 - v.idx, []⟩ (c.val y) =
      some { ss.state with cells := (v.set ss.store y).cells } := by
  have hlen : ss.state.cells.length = scope.length := by rw [ss.cellsEq, Store.length_cells]
  have hlt : v.idx < ss.state.cells.length := by
    rw [hlen]
    exact v.idx_lt
  rw [← hlen, set_var _ hlt, ss.cellsEq, Var.set_cells]

/-- Inputs for updating a located field chain in `ss`. This is data. -/
private structure SpanSetCall (scope : List Code) (d : Code) where
  /-- the located root variable and field chain -/
  loc : LocatedFields scope d
  /-- the store and matching Core state -/
  ss : StoreState scope
  /-- the new value written at `loc.path` -/
  newVal : d.lean
  /-- the continuation receiving the updated root value -/
  ok : OptKont loc.root.lean

/-- Updating a located field chain via `Fields.setK` updates the root variable in `call.ss.state`. -/
private theorem Fields.setK_span_at {scope : List Code} {d : Code} (call : SpanSetCall scope d)
    (h :
      call.loc.fields.setK (call.loc.base.get call.ss.store) call.newVal call.ok.kont =
        some call.ok.answer) :
    ∃ z,
      call.ss.state.set call.loc.path (d.val call.newVal) =
          some { call.ss.state with cells := (call.loc.base.set call.ss.store z).cells } ∧
        call.ok.kont z = some call.ok.answer := by
  have hlen : call.ss.state.cells.length = scope.length := by
    rw [call.ss.cellsEq, Store.length_cells]
  have hlt : call.loc.base.idx < call.ss.state.cells.length := by
    rw [hlen]
    exact call.loc.base.idx_lt
  have hloc := call.loc.located
  simp only [Bool.and_eq_true, beq_iff_eq] at hloc
  have hroot : call.loc.path.root = scope.length - 1 - call.loc.base.idx := by omega
  have hbase :
    call.ss.state.get ⟨call.loc.path.root, []⟩ =
      some (call.loc.root.val (call.loc.base.get call.ss.store)) := by
    rw [hroot, ← hlen, get_var call.ss.state hlt, call.ss.cellsEq, Var.getElem_cells]
  obtain ⟨z, hz, hk⟩ :=
    call.loc.fields.setK_val
      ⟨call.ss.state, ⟨call.loc.path.root, []⟩, call.loc.base.get call.ss.store, call.newVal,
        call.ok, hbase⟩
      h
  refine ⟨z, ?_, hk⟩
  have hset := set_var_at call.loc.base call.ss z
  rw [← hroot] at hset
  have hpath : call.loc.path = ⟨call.loc.path.root, call.loc.fields.sel⟩ := by
    cases hp : call.loc.path
    simp only [hp] at hloc
    exact congrArg (Core.Path.mk _) hloc.2.symm
  rw [hpath]
  simpa [hset] using hz

/-- Resolving and reading a variable place in `ss` returns its root path and encoded value. -/
private theorem resolve_var_at (width : Width) {scope : List Code} {c : Code} (v : Var scope c)
    (ss : StoreState scope) :
    (Core.Place.var v.idx).resolve width ss.state = some ⟨scope.length - 1 - v.idx, []⟩ ∧
      ss.state.get ⟨scope.length - 1 - v.idx, []⟩ = some (c.val (v.get ss.store)) := by
  obtain ⟨hlt, hg⟩ := var_at_cells v ss
  have hlen : ss.state.cells.length = scope.length := by rw [ss.cellsEq, Store.length_cells]
  refine ⟨?_, ?_⟩
  · simpa [hlen] using resolve_var width ss.state hlt
  · simpa [hlen] using hg

/-- Inputs for resolving an array-element place in Core. This is data. -/
private structure ElemResolveData (scope : List Code) (c : Code) where
  /-- the array length -/
  len : Nat
  /-- the erased base array place -/
  base : Core.Place
  /-- the index atom -/
  indexAtom : Atom scope (Core.Scalar.code .usize)
  /-- the resolved path of the base array -/
  path : Core.Path
  /-- the Lean array stored at `path` -/
  arr : Arr c.lean len
  /-- the natural index value -/
  idx : Nat

/-- Evidence that `data` resolves cleanly in `ss` with `data.idx` in bounds. This is proof-only
evidence. -/
private structure ElemResolvePre (width : Width) {scope : List Code} {c : Code}
    (ss : StoreState scope) (data : ElemResolveData scope c) : Prop where
  /-- the base place resolves to `data.path` -/
  baseResolved : data.base.resolve width ss.state = some data.path
  /-- `ss.state` holds the encoded array at `data.path` -/
  baseGot : ss.state.get data.path = some ((Code.arr c data.len).val data.arr)
  /-- the index atom denotes `data.idx` -/
  idxEq : data.indexAtom.den ss.store = data.idx
  /-- `data.idx` is within `data.len` -/
  inBounds : data.idx < data.len

/-- Resolving and reading an in-bounds array element extends `data.path` by `data.idx` and returns
the encoded element. -/
private theorem resolve_elem_at (width : Width) {scope : List Code} {c : Code}
    (ss : StoreState scope) (data : ElemResolveData scope c) (pre : ElemResolvePre width ss data) :
    (Core.Place.index data.base data.indexAtom.erase).resolve width ss.state =
        some { data.path with sel := data.path.sel ++ [data.idx] } ∧
      ss.state.get { data.path with sel := data.path.sel ++ [data.idx] } =
        some (c.val (data.arr[data.idx]'pre.inBounds)) := by
  have hie : data.indexAtom.erase.evalScalar width ss.state.cells .usize = some data.idx := by
    rw [ss.cellsEq]
    simpa [pre.idxEq, Core.Scalar.nat] using data.indexAtom.evalScalar_erase width ss.store
  have hlen : data.arr.toList.length = data.len := Vector.length_toList
  have hg' : ss.state.get data.path = some (.agg (data.arr.toList.map c.val)) :=
    pre.baseGot.trans (congrArg some (arr_val data.arr))
  refine ⟨?_, ?_⟩
  · simp [Core.Place.resolve, pre.baseResolved, hie, hg', hlen, pre.inBounds]
  · simp [State.get_snoc, hg', Core.Val.get, arr_getElem? data.arr data.idx pre.inBounds]

/-- Inputs and bounds evidence for resolving an index into a slice variable. This is a mix:
`spanVar`, `indexAtom`, `span`, and `idx` are data and the remaining fields are evidence. -/
private structure SpanIdxData (scope : List Code) (spec : SpanSpec) (ss : StoreState scope) where
  /-- the slice variable -/
  spanVar : Var scope spec.code
  /-- the relative index atom -/
  indexAtom : Atom scope (Core.Scalar.code .usize)
  /-- the span stored in `spanVar` -/
  span : Span
  /-- the natural index denoted by `indexAtom` -/
  idx : Nat
  /-- `spanVar` holds `span` in `ss.store` -/
  spanEq : spanVar.get ss.store = span
  /-- `indexAtom` denotes `idx` in `ss.store` -/
  idxEq : indexAtom.den ss.store = idx
  /-- `idx` is within `span.len` -/
  inSpan : idx < span.len

/-- Resolving an in-bounds slice index extends the backing array path by `span.start + idx`. -/
private theorem resolve_span_idx (width : Width) {scope : List Code} {spec : SpanSpec}
    (ss : StoreState scope) (data : SpanIdxData scope spec ss) :
    (Core.Place.index (.var data.spanVar.idx) data.indexAtom.erase).resolve width ss.state =
      some { spec.path with sel := spec.path.sel ++ [data.span.start + data.idx] } := by
  obtain ⟨hr, hg⟩ := resolve_var_at width data.spanVar ss
  rw [data.spanEq] at hg
  have hg' := hg.trans (congrArg some (span_val data.span))
  have hie : data.indexAtom.erase.evalScalar width ss.state.cells .usize = some data.idx := by
    rw [ss.cellsEq]
    simpa [data.idxEq, Core.Scalar.nat] using data.indexAtom.evalScalar_erase width ss.store
  rw [Core.Place.resolve, hr, hie]
  simp [hg', data.inSpan]

/-- Reading index `k` from a located array field chain returns the encoded `k`-th element. -/
private theorem get_span_at {scope : List Code} {c : Code} {n : Nat}
    (loc : LocatedFields scope (Code.arr c n)) (ss : StoreState scope) (k : Fin n) :
    ss.state.get { loc.path with sel := loc.path.sel ++ [k.val] } =
      some (c.val (Vector.get (loc.fields.get (loc.base.get ss.store)) k)) := by
  rw [State.get_snoc, Fields.span_at loc ss, Option.bind_some]
  exact arr_val_get _ k.val k.isLt

/-- Every dynamic index of a place is in bounds of its array or slice in `s`. -/
private def Place.InBounds {scope : List Code} (s : Store scope) : {c : Code} → Place scope c → Prop
  | _, .var _ _ | _, .deref .. => True
  | _, .field base _ => base.InBounds s
  | _, .elem (n := n) base i => base.InBounds s ∧ i.den s < n
  | _, .span (n := n) _ sv _ _ _ i => i.den s < (sv.get s).len ∧ (sv.get s).start + i.den s < n

/-- Store-state and continuation inputs for `Place.getK_sound`. This is data. -/
private structure PlaceGetCall (scope : List Code) (c : Code) where
  /-- the store and matching Core state -/
  ss : StoreState scope
  /-- the continuation receiving the read value -/
  ok : OptKont c.lean

/-- Outcome of resolving and reading a place in Core after `Place.getK` succeeds. This is
proof-only evidence. -/
private structure PlaceGetOut (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    (call : PlaceGetCall scope c) (val : c.lean) : Prop where
  /-- Core resolves the erased place to `p.path call.ss.store` -/
  resolved : p.erase.resolve width call.ss.state = some (p.path call.ss.store)
  /-- the Core state holds `c.val val` at `p.path call.ss.store` -/
  got : call.ss.state.get (p.path call.ss.store) = some (c.val val)
  /-- every dynamic array or slice index in `p` is in bounds in `call.ss.store` -/
  inBounds : p.InBounds call.ss.store
  /-- the continuation yields `call.ok.answer` on `val` -/
  kontEq : call.ok.kont val = some call.ok.answer

/-- Where a place's value, passed to `call.ok.kont`, gives an answer, Core resolves the place to
`p.path call.ss.store`, which holds the value's encoding, and all dynamic indices are in bounds. -/
private theorem Place.getK_sound (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    (call : PlaceGetCall scope c) (h : p.getK call.ss.store call.ok.kont = some call.ok.answer) :
    ∃ val, PlaceGetOut width p call val := by
  rcases call with ⟨ss, ok⟩
  dsimp only at h ⊢
  induction p with
  | var _ v =>
    obtain ⟨hr, hg⟩ := resolve_var_at width v ss
    exact ⟨v.get ss.store, hr, hg, trivial, h⟩
  | field _ f
    ih =>
    obtain ⟨x, out⟩ := ih ⟨ok.answerTy, fun x => ok.kont (f.get x), ok.answer⟩ h
    refine ⟨f.get x, ?_, ?_, out.inBounds, out.kontEq⟩
    · simp [Place.erase, Place.path, Core.Place.resolve, out.resolved]
    · simp [Place.path, State.get_snoc, out.got, f.get_val]
  | elem _ i
    ih =>
    obtain ⟨arr, out⟩ :=
      ih ⟨ok.answerTy, fun a => bind (Op.idx a (i.den ss.store)) ok.kont, ok.answer⟩ h
    obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp out.kontEq
    obtain ⟨hlt, rfl⟩ := dite_throw_eq_some (by simpa only [Op.idx] using hx)
    obtain ⟨hr', hg'⟩ :=
      resolve_elem_at width ss ⟨_, _, i, _, arr, i.den ss.store⟩ ⟨out.resolved, out.got, rfl, hlt⟩
    exact ⟨_, hr', hg', ⟨out.inBounds, hlt⟩, hk⟩
  | deref _ ref target located =>
    exact
      ⟨target.get ss.store, resolve_deref width ⟨_, _, ref, target, located⟩ ss,
        (resolve_var_at width target ss).2, trivial, h⟩
  | span _ sv base fs located
    i =>
    obtain ⟨v, hv, hk⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hi, hin, rfl⟩ :=
      spanIdx_eq_some ⟨fs.get (base.get ss.store), sv.get ss.store, i.den ss.store⟩ hv
    exact
      ⟨_,
        resolve_span_idx width (spec := ⟨_, _, _⟩) ss
          ⟨sv, i, sv.get ss.store, i.den ss.store, rfl, rfl, hi⟩,
        get_span_at ⟨_, base, fs, _, located⟩ ss ⟨_, hin⟩, ⟨hi, hin⟩, hk⟩

/-- A store update that modifies at most one cell at de Bruijn index `root`. This is a mix:
`root`, `before`, and `after` are data and `frame` is evidence. -/
private structure SingleCellUpdate (scope : List Code) where
  /-- the de Bruijn index of the modified cell -/
  root : Nat
  /-- the store before the update -/
  before : Store scope
  /-- the store after the update -/
  after : Store scope
  /-- every cell at another index is unchanged -/
  frame : ∀ j ≠ root, after.cells[j]? = before.cells[j]?

/-- A variable at an index distinct from `upd.root` keeps its encoded value across `upd`. -/
private theorem var_val_eq_of_frame {scope : List Code} {c : Code} (v : Var scope c)
    (upd : SingleCellUpdate scope) (hne : v.idx ≠ upd.root) :
    c.val (v.get upd.after) = c.val (v.get upd.before) := by
  have h1 := Var.getElem_cells v upd.after
  rw [upd.frame v.idx hne] at h1
  exact Option.some.inj (h1.symm.trans (Var.getElem_cells v upd.before))

/-- A `usize` atom whose variable is distinct from `upd.root` denotes the same value across `upd`. -/
private theorem atom_usize_eq_of_frame {scope : List Code}
    (i : Atom scope (Core.Scalar.code .usize)) (upd : SingleCellUpdate scope)
    (hidx : ∀ v, Place.atomVarIdx? i = some v → v ≠ upd.root) :
    i.den upd.after = i.den upd.before :=
  have go :
    ∀ {c : Code} (a : Atom scope c),
      (∀ x y : c.lean, c.val x = c.val y → x = y) →
        (∀ v, Place.atomVarIdx? a = some v → v ≠ upd.root) → a.den upd.after = a.den upd.before
    | _, .var v, hval, hi => hval _ _ (var_val_eq_of_frame v upd (hi v.idx rfl))
    | _, .lit _ _ _, _, _ | _, .unit, _, _ => rfl
  go i (fun _ _ h => (Core.Val.scalar.inj h).2) hidx

/-- A slice variable distinct from `upd.root` keeps its span value across `upd`. -/
private theorem span_var_eq_of_frame {scope : List Code} {spec : SpanSpec}
    (sv : Var scope spec.code) (upd : SingleCellUpdate scope) (hne : sv.idx ≠ upd.root) :
    sv.get upd.after = sv.get upd.before := by
  have heq := var_val_eq_of_frame sv upd hne
  simp only [span_val] at heq
  cases h1 : sv.get upd.after
  cases h0 : sv.get upd.before
  rw [h1, h0] at heq
  simp only [Core.Val.slice.injEq] at heq
  cases heq.2.1
  cases heq.2.2
  rfl

/-- Target state and index-preservation evidence for resolving a place after a single-cell update.
This is a mix: `stateAfter` is data and the remaining fields are evidence. -/
private structure ResolveFramePre {scope : List Code} {c : Code} (p : Place scope c)
    (upd : SingleCellUpdate scope) where
  /-- the Core state holding `upd.after.cells` -/
  stateAfter : State
  /-- `stateAfter` holds `upd.after.cells` -/
  cellsEq : stateAfter.cells = upd.after.cells
  /-- all dynamic indices in `p` are in bounds in `upd.before` -/
  inBounds : p.InBounds upd.before
  /-- none of `p`'s index variables is `upd.root` -/
  idxDisjoint : ∀ j ∈ p.indexVars, j ≠ upd.root

/-- A place whose dynamic indices are in bounds in `upd.before` and whose index variables are
untouched by `upd` still resolves to `p.path upd.before` in `pre.stateAfter`. -/
private theorem Place.resolve_of_frame {width : Width} {scope : List Code} {c : Code}
    (p : Place scope c) (upd : SingleCellUpdate scope) (pre : ResolveFramePre p upd) :
    ∃ x1 : c.lean,
      p.erase.resolve width pre.stateAfter = some (p.path upd.before) ∧
        pre.stateAfter.get (p.path upd.before) = some (c.val x1) := by
  induction p with
  | var _ v =>
    exact ⟨v.get upd.after, resolve_var_at width v ⟨upd.after, pre.stateAfter, pre.cellsEq⟩⟩
  | deref _ ref target located =>
    exact
      ⟨target.get upd.after,
        resolve_deref width ⟨_, _, ref, target, located⟩ ⟨upd.after, pre.stateAfter, pre.cellsEq⟩,
        (resolve_var_at width target ⟨upd.after, pre.stateAfter, pre.cellsEq⟩).2⟩
  | field _ f
    ih =>
    obtain ⟨x1, hr1, hg1⟩ := ih ⟨pre.stateAfter, pre.cellsEq, pre.inBounds, pre.idxDisjoint⟩
    refine ⟨f.get x1, ?_, ?_⟩
    · simp [Place.erase, Place.path, Core.Place.resolve, hr1]
    · simp [Place.path, State.get_snoc, hg1, f.get_val]
  | elem _ i ih =>
    have hdisj := pre.idxDisjoint
    simp only [Place.indexVars, List.mem_append, Option.mem_toList] at hdisj
    obtain ⟨_, hr1, hg1⟩ :=
      ih ⟨pre.stateAfter, pre.cellsEq, pre.inBounds.1, fun j hj => hdisj j (.inr hj)⟩
    exact
      ⟨_,
        resolve_elem_at width ⟨upd.after, pre.stateAfter, pre.cellsEq⟩
          ⟨_, _, i, _, _, i.den upd.before⟩
          ⟨hr1, hg1, atom_usize_eq_of_frame i upd (fun v hv => hdisj v (.inl hv)), pre.inBounds.2⟩⟩
  | span _ sv base fs located i =>
    have hdisj := pre.idxDisjoint
    simp only [Place.indexVars, List.mem_cons, Option.mem_toList] at hdisj
    exact
      ⟨_,
        resolve_span_idx width (spec := ⟨_, _, _⟩) ⟨upd.after, pre.stateAfter, pre.cellsEq⟩
          ⟨sv, i, sv.get upd.before, i.den upd.before,
            span_var_eq_of_frame (spec := ⟨_, _, _⟩) sv upd (hdisj sv.idx (.inl rfl)),
            atom_usize_eq_of_frame i upd (fun v hv => hdisj v (.inr hv)), pre.inBounds.1⟩,
        get_span_at ⟨_, base, fs, _, located⟩ ⟨upd.after, pre.stateAfter, pre.cellsEq⟩
          ⟨_, pre.inBounds.2⟩⟩

/-- Store-state pair, replacement value, and continuation for `Place.setK_sound`. This is data. -/
private structure PlaceSetCall (scope : List Code) (c : Code) where
  /-- the store and matching Core state -/
  ss : StoreState scope
  /-- the new value written to the place -/
  newVal : c.lean
  /-- the continuation receiving the updated store -/
  ok : OptKont (Store scope)

/-- Outcome of resolving and updating a place in Core after `Place.setK` succeeds. This is
proof-only evidence. -/
private structure PlaceSetOut (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    (call : PlaceSetCall scope c) (store' : Store scope) : Prop where
  /-- Core resolves the erased place to `p.path call.ss.store` -/
  resolved : p.erase.resolve width call.ss.state = some (p.path call.ss.store)
  /-- Core's update at `p.path call.ss.store` yields `store'.cells` -/
  updated :
    call.ss.state.set (p.path call.ss.store) (c.val call.newVal) =
      some { call.ss.state with cells := store'.cells }
  /-- every cell other than `p.root` is unchanged -/
  frame : ∀ i, i ≠ p.root → store'.cells[i]? = call.ss.store.cells[i]?
  /-- the continuation yields `call.ok.answer` on `store'` -/
  kontEq : call.ok.kont store' = some call.ok.answer

/-- Parameters of a `Place.span` update packaged for `Place.setK_span_sound`. This is a mix:
`name`, `root`, `innerExcl`, `path`, `len`, `spanVar`, `base`, `fields`, and `index` are data and
`located` is evidence. -/
private structure SpanPlaceSpec (scope : List Code) (elem : Code) where
  /-- the source name of the slice variable -/
  name : String
  /-- the code of the root cell holding the backing array -/
  root : Code
  /-- whether the slice variable is exclusive -/
  innerExcl : Bool
  /-- the Core path of the backing array -/
  path : Core.Path
  /-- the length of the backing array -/
  len : Nat
  /-- the slice variable -/
  spanVar : Var scope (Code.span innerExcl path elem)
  /-- the root variable holding the structure containing the backing array -/
  base : Var scope root
  /-- the field chain from `base` to the backing array -/
  fields : Fields root (Code.arr elem len)
  /-- evidence that `base` and `fields` locate `path` in `scope` -/
  located : ((base.idx + path.root + 1 == scope.length) && (fields.sel == path.sel)) = true
  /-- the element index within the slice -/
  index : Atom scope (Core.Scalar.code .usize)

/-- Soundness of `Place.setK` on a `Place.span` place. -/
private theorem Place.setK_span_sound (width : Width) {scope : List Code} {c : Code}
    (spec : SpanPlaceSpec scope c) (call : PlaceSetCall scope c)
    (h :
      (Place.span spec.name spec.spanVar spec.base spec.fields spec.located spec.index).setK
          call.ss.store call.newVal call.ok.kont =
        some call.ok.answer) :
    ∃ s',
      PlaceSetOut width
        (Place.span spec.name spec.spanVar spec.base spec.fields spec.located spec.index) call
        s' := by
  let loc : LocatedFields scope (Code.arr c spec.len) :=
    ⟨spec.root, spec.base, spec.fields, spec.path, spec.located⟩
  obtain ⟨a', ha', hk1⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hi, hin, rfl⟩ :=
    spanSet_eq_some
      ⟨spec.fields.get (spec.base.get call.ss.store), spec.spanVar.get call.ss.store,
        spec.index.den call.ss.store⟩
      ha'
  obtain ⟨z, hz', hk'⟩ :=
    Fields.setK_span_at
      ⟨loc, call.ss,
        (spec.fields.get (spec.base.get call.ss.store)).set
          ((spec.spanVar.get call.ss.store).start + spec.index.den call.ss.store) call.newVal hin,
        ⟨call.ok.answerTy, fun r => call.ok.kont (spec.base.set call.ss.store r), call.ok.answer⟩⟩
      hk1
  dsimp only [loc] at hz'
  have hsetarr :=
    arr_val_set (spec.fields.get (spec.base.get call.ss.store))
      ((spec.spanVar.get call.ss.store : Span).start + spec.index.den call.ss.store) call.newVal hin
  refine
    ⟨spec.base.set call.ss.store z,
      resolve_span_idx width (spec := ⟨spec.innerExcl, spec.path, c⟩) call.ss
        ⟨spec.spanVar, spec.index, spec.spanVar.get call.ss.store, spec.index.den call.ss.store,
          rfl, rfl, hi⟩,
      ?_, fun _ hi' => Var.set_frame spec.base ⟨call.ss.store, z⟩ hi', hk'⟩
  rw [Place.path, State.set_snoc, Fields.span_at loc call.ss, Option.bind_some, hsetarr,
    Option.bind_some, hz']

/-- Where replacing a place's value by `call.newVal` in a store and passing the store to
`call.ok.kont` gives an answer, Core resolves the place to `p.path call.ss.store` and updates the
state to the resulting store's cells, leaving all other cells unchanged. -/
private theorem Place.setK_sound (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    (call : PlaceSetCall scope c)
    (h : p.setK call.ss.store call.newVal call.ok.kont = some call.ok.answer) :
    ∃ s', PlaceSetOut width p call s' := by
  rcases call with ⟨ss, y, ok⟩
  dsimp only at h ⊢
  induction p generalizing ok with
  | var _ v =>
    exact
      ⟨v.set ss.store y, (resolve_var_at width v ss).1, set_var_at v ss y, fun _ hi =>
        Var.set_frame v ⟨ss.store, y⟩ hi, h⟩
  | field base f
    ih =>
    obtain ⟨x, gOut⟩ :=
      base.getK_sound width
        ⟨ss, ⟨ok.answerTy, fun x => f.setK x y fun x' => base.setK ss.store x' ok.kont, ok.answer⟩⟩
        h
    obtain ⟨z, hz, hk⟩ := f.setK_val x y _ gOut.kontEq
    obtain ⟨s', sOut⟩ := ih z ok hk
    refine ⟨s', ?_, ?_, sOut.frame, sOut.kontEq⟩
    · simp [Place.erase, Place.path, Core.Place.resolve, gOut.resolved]
    · simp [Place.path, State.set_snoc, gOut.got, hz, sOut.updated]
  | elem base i
    ih =>
    obtain ⟨arr, gOut⟩ :=
      base.getK_sound width
        ⟨ss,
          ⟨ok.answerTy, fun a =>
            bind (Op.set a (i.den ss.store) y) fun a' => base.setK ss.store a' ok.kont, ok.answer⟩⟩
        h
    obtain ⟨a', ha', hk⟩ := Option.bind_eq_some_iff.mp gOut.kontEq
    obtain ⟨hlt, rfl⟩ := dite_throw_eq_some (by simpa only [Op.set] using ha')
    obtain ⟨s', sOut⟩ := ih _ ok hk
    refine
      ⟨s',
        (resolve_elem_at width ss ⟨_, _, i, _, arr, i.den ss.store⟩
            ⟨gOut.resolved, gOut.got, rfl, hlt⟩).1,
        ?_, sOut.frame, sOut.kontEq⟩
    rw [Place.path, State.set_snoc, gOut.got, Option.bind_some, arr_val_set arr _ y hlt,
      Option.bind_some]
    exact sOut.updated
  | deref _ ref target located =>
    exact
      ⟨target.set ss.store y, resolve_deref width ⟨_, _, ref, target, located⟩ ss,
        set_var_at target ss y, fun _ hi => Var.set_frame target ⟨ss.store, y⟩ hi, h⟩
  | span name sv base fs located i =>
    exact Place.setK_span_sound width ⟨name, _, _, _, _, sv, base, fs, located, i⟩ ⟨ss, y, ok⟩ h

/-- Evaluating a list of erased atoms produces the encoded cells of their store. -/
private theorem Atoms.mapM_eval (width : Width) {scope cs : List Code} (args : Atoms scope cs)
    (s : Store scope) :
    args.erase.mapM (Core.Atom.eval width s.cells) = some (args.store s).cells := by
  induction args <;> simp_all [Atoms.erase, Atoms.store, Store.cells, Atom.eval_erase]

/-- Shifting a Core atom by `pre.length` evaluates identically under prepended `pre`. -/
private theorem shiftAtom_eval (width : Width) (pre cells : List Val) (a : Core.Atom) :
    (shiftAtom pre.length a).eval width (pre ++ cells) = a.eval width cells := by
  cases a <;> simp [shiftAtom, Core.Atom.eval, List.getElem?_append_right]

/-- Prepending cells above `st` preserves `cellAt` for all levels below `st.cells.length`. -/
private theorem State.cellAt_pre {st st' : State} {pre : List Val}
    (hcells : st'.cells = pre ++ st.cells) {r : Nat} (h : r < st.cells.length) :
    st'.cellAt r = st.cellAt r := by
  simp only [State.cellAt, hcells, List.length_append, h, ite_true,
    Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)]
  rw [List.getElem?_append_right (by omega),
    show pre.length + st.cells.length - 1 - r - pre.length = st.cells.length - 1 - r by omega]

/-- Prepending cells above `st` preserves `State.get` for all paths rooted inside `st`. -/
private theorem State.get_pre {st st' : State} {pre : List Val}
    (hcells : st'.cells = pre ++ st.cells) {path : Core.Path} (h : path.root < st.cells.length) :
    st'.get path = st.get path := by simp only [State.get, State.cellAt_pre hcells h]

/-- Prepending cells above `st` commutes with `State.set` for all paths rooted inside `st`. -/
private theorem State.set_pre {st st' : State} {pre : List Val}
    (hcells : st'.cells = pre ++ st.cells) {path : Core.Path} (h : path.root < st.cells.length)
    (v : Val) :
    st'.set path v = (st.set path v).map fun st'' => { st' with cells := pre ++ st''.cells } := by
  simp only [State.set, State.cellAt_pre hcells h]
  cases hcell : st.cellAt path.root with
  | none => rfl
  | some
    cell =>
    have hidx : pre.length ≤ pre.length + st.cells.length - 1 - path.root := by omega
    cases hset : cell.set path.sel v <;>
      simp [hset, hcells, List.length_append, List.set_append_right _ _ hidx,
        show
            pre.length + st.cells.length - 1 - path.root - pre.length =
              st.cells.length - 1 - path.root
            by omega]

/-- A successful `State.get` implies the path's root lies within `st.cells.length`. -/
private theorem State.root_lt_of_get {st : State} {path : Core.Path} {v : Val}
    (h : st.get path = some v) : path.root < st.cells.length := by
  simp only [State.get, State.cellAt] at h
  split at h <;> (try split at h) <;> simp_all

/-- A successful `State.set` implies the path's root lies within `st.cells.length`. -/
private theorem State.root_lt_of_set {st st' : State} {path : Core.Path} {v : Val}
    (h : st.set path v = some st') : path.root < st.cells.length := by
  simp only [State.set, State.cellAt] at h
  split at h <;> (try split at h) <;> simp_all

/-- The cell list of a non-empty parameter-value store unfolds to head cons tail. -/
private theorem Param.cells_codes {p : Param} {ps : List Param}
    (xs : Store (Param.codes (p :: ps))) :
    xs.cells = p.code.val xs.1 :: Store.cells (codes := Param.codes ps) xs.2 :=
  rfl

/-! ## Calls -/

namespace Args

/-- The paths of the arguments passed by reference in `s`, in order. -/
private def refPaths {scope : List Code} :
    {ps : List Param} → Args scope ps → Store scope → List Core.Path
  | _, .nil, _ => []
  | _, .val _ rest, s | _, .span _ _ _ _ _ rest, s => rest.refPaths s
  | _, .ref _ p rest, s => p.path s :: rest.refPaths s

/-- The number of reference paths equals `args.refs`. -/
private theorem refPaths_length {scope : List Code} {ps : List Param} (args : Args scope ps)
    (s : Store scope) : (args.refPaths s).length = args.refs := by
  induction args <;> simp_all [refPaths, refs]

/-- The Core values the atoms of a call give in `s`, where each reference argument holds a
reference to its path in `s`. -/
private def coreVals {scope : List Code} :
    {ps : List Param} → Args scope ps → Store scope → List Val
  | _, .nil, _ => []
  | _, .val (c := c) a rest, s => c.val (a.den s) :: rest.coreVals s
  | _, .ref _ p rest, s => .ref (p.path s) :: rest.coreVals s
  | _, .span (c := c) (e := e) (path := path) _ sv _ _ _ rest, s =>
    (Code.span e path c).val (sv.get s) :: rest.coreVals s

/-- Each place passed by reference resolves in `st` to its path in `s0` with in-bounds indices. -/
private def Resolves {scope : List Code} (width : Width) (st : State) (s0 : Store scope) :
    {ps : List Param} → Args scope ps → Prop
  | _, .nil => True
  | _, .val _ rest | _, .span _ _ _ _ _ rest => rest.Resolves width st s0
  | _, .ref _ p rest =>
    (p.erase.resolve width st = some (p.path s0) ∧ p.InBounds s0) ∧ rest.Resolves width st s0

/-- The values `xs` that the arguments pass in `s` from Core state `st`. -/
private def Pass {scope : List Code} (st : State) (s : Store scope) :
    {ps : List Param} → Args scope ps → Store (Param.codes ps) → Prop
  | _, .nil, _ => True
  | _, .val a rest, xs => xs.1 = a.den s ∧ rest.Pass st s xs.2
  | _, .ref (c := c) _ p rest, xs => st.get (p.path s) = some (c.val xs.1) ∧ rest.Pass st s xs.2
  | _, .span (c := c) (path := path) _ sv _ _ _ rest, xs =>
    (∃ elems,
        st.get path = some (.agg elems) ∧
          (Code.slice c).val xs.1 = .agg ((elems.drop (sv.get s).start).take (sv.get s).len)) ∧
      rest.Pass st s xs.2

/-- Every borrow entry in `bs` is exclusive and resolves in `st` to its path in `paths`. -/
private inductive ExclBorrowsResolve (width : Width) (st : State) :
    List (Bool × Core.Ty × Core.Place) → List Core.Path → Prop
  | nil : ExclBorrowsResolve width st [] []
  |
  cons {ty p path bs paths} :
    p.resolve width st = some path →
      ExclBorrowsResolve width st bs paths →
      ExclBorrowsResolve width st ((true, ty, p) :: bs) (path :: paths)

/-- `Args.static` on a reference argument conjoins `p.static` and `rest.static`. -/
@[simp]
private theorem static_ref {scope : List Code} {ps : List Param} {exclusive : Bool} {c : Code}
    {p : Place scope c} {rest : Args scope ps} :
    (Args.ref exclusive p rest).static = (p.static && rest.static) := by
  simp only [static]
  cases p.static <;> rfl

/-- `Args.isBorrow2` is equivalent to `!args.static && args.countExcl2 false false`. -/
private theorem isBorrow2_eq {scope : List Code} {ps : List Param} (args : Args scope ps) :
    args.isBorrow2 = (!args.static && args.countExcl2 false false) := by
  simp only [isBorrow2]
  cases args.static <;> rfl

/-- Properties implied by `args.countExcl2 c1 c2 = true`. This is proof-only evidence. -/
private structure CountExcl2Out {scope : List Code} {ps : List Param} (width : Width)
    (s : Store scope) (st : State) (args : Args scope ps) (c1 c2 : Bool) : Prop where
  /-- the count of lent arguments is determined by `c1` and `c2` -/
  lentEq : args.lent = (if c2 then 0 else if c1 then 1 else 2)
  /-- the count of reference arguments equals the remaining exclusive slots -/
  refsEq : args.refs = (if c2 then 0 else if c1 then 1 else 2)
  /-- `borrow2Paths` coincides with `refPaths` -/
  pathsEq : args.borrow2Paths s = args.refPaths s
  /-- every borrow entry in `args.borrows` is exclusive and resolves to its path -/
  borrowsResolve :
    args.Resolves width st s → ExclBorrowsResolve width st args.borrows (args.refPaths s)

/-- Counting exclusive references determines `lent`, `refs`, `borrow2Paths`, and the resolution
of every borrow entry in `args.borrows`. -/
private theorem countExcl2_props {scope : List Code} {width : Width} {s : Store scope}
    {st : State} :
    ∀ {ps : List Param} (args : Args scope ps) {c1 c2 : Bool},
      args.countExcl2 c1 c2 = true → CountExcl2Out width s st args c1 c2
  | _, .nil, _, c2, h => by
    cases c2
    · cases h
    · exact ⟨rfl, rfl, rfl, fun _ => .nil⟩
  | _, .val _ rest, _, _, h => by
    have out := countExcl2_props (width := width) (s := s) (st := st) rest h
    exact ⟨out.lentEq, out.refsEq, out.pathsEq, out.borrowsResolve⟩
  | _, .span b sv base fs loc rest, _, _, h => by
    cases b
    · have out := countExcl2_props (width := width) (s := s) (st := st) rest h
      exact ⟨out.lentEq, out.refsEq, out.pathsEq, out.borrowsResolve⟩
    · cases h
  | _, .ref b p rest, c1, c2, h => by
    cases b <;> cases c2 <;> simp only [countExcl2] at h
    all_goals try cases h
    cases c1
    all_goals
      have out := countExcl2_props (width := width) (s := s) (st := st) rest h
      have hl := out.lentEq
      have hr := out.refsEq
      simp only [Bool.false_eq_true, ↓reduceIte] at hl hr
      refine
        ⟨by simp [lent, hl], by simp [refs, hr], by simp [borrow2Paths, refPaths, out.pathsEq],
          fun hres => .cons hres.1.1 (out.borrowsResolve hres.2)⟩

/-- An argument list with zero lent arguments is static. -/
private theorem static_of_lent {scope : List Code} {ps : List Param} {args : Args scope ps}
    (h : args.lent = 0) : args.static = true := by
  induction args with
  | span excl sv base fs loc rest ih => cases excl <;> simp_all [lent, static]
  | _ => simp_all [lent, static]

/-- Whether `args` satisfies the non-`borrow2` branch of `Args.ok`. -/
private def argsBasicOk {scope : List Code} {ps : List Param} (args : Args scope ps) : Bool :=
  args.lent ≤ 1 || args.static

/-- An `ok` argument list that is not a `borrow2` call satisfies `argsBasicOk`. -/
private theorem basicOk_of_ok_not_borrow2 {scope : List Code} {ps : List Param}
    (args : Args scope ps) (hok : args.ok = true) (hnb : args.isBorrow2 = false) :
    argsBasicOk args = true := by simpa [Args.ok, argsBasicOk, hnb] using hok

/-- Any `argsBasicOk` argument list satisfies `Args.ok`. -/
private theorem ok_of_basic {scope : List Code} {ps : List Param} {args : Args scope ps}
    (h : argsBasicOk args = true) : args.ok = true := by
  simp only [Args.ok, argsBasicOk, Bool.or_eq_true] at h ⊢
  exact .inl h

/-- If adding one lent argument still satisfies `argsBasicOk`, the tail is both `argsBasicOk` and
static. -/
private theorem ok_tail_of_succ {scope : List Code} {ps : List Param} {rest : Args scope ps}
    (h : (rest.lent + 1 ≤ 1 || rest.static) = true) :
    argsBasicOk rest = true ∧ rest.static = true := by
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · have h0 : rest.lent = 0 := by
      have := of_decide_eq_true h
      omega
    exact ⟨by simp [argsBasicOk, h0], static_of_lent h0⟩
  · exact ⟨by simp [argsBasicOk, h], h⟩

/-- A reference argument's parameters packaged for `Args.ref` lemmas. This is data. -/
private structure RefArg (scope : List Code) where
  /-- whether the reference is exclusive -/
  exclusive : Bool
  /-- the target value's code -/
  code : Code
  /-- the borrowed place -/
  place : Place scope code

/-- A `basicOk` argument list starting with a reference argument has a `basicOk` and static tail. -/
private theorem ok_ref {scope : List Code} {ps : List Param} (arg : RefArg scope)
    (rest : Args scope ps) (h : argsBasicOk (Args.ref arg.exclusive arg.place rest) = true) :
    argsBasicOk rest = true ∧ rest.static = true :=
  ok_tail_of_succ
    (by
      simp only [argsBasicOk, lent, static_ref, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
      exact h.imp id And.right)

/-- A span argument's parameters packaged for `Args.span` lemmas. This is a mix: `elem`, `root`,
`innerExcl`, `path`, `len`, `spanVar`, `base`, and `fields` are data and `located` is evidence. -/
private structure SpanArg (scope : List Code) (exclusive : Bool) where
  /-- the slice element code -/
  elem : Code
  /-- the code of the root cell holding the backing array -/
  root : Code
  /-- whether the local slice variable is exclusive -/
  innerExcl : Bool
  /-- the Core path of the backing array -/
  path : Core.Path
  /-- the length of the backing array -/
  len : Nat
  /-- the slice variable -/
  spanVar : Var scope (Code.span innerExcl path elem)
  /-- the root cell variable -/
  base : Var scope root
  /-- the field chain from `base` to the backing array -/
  fields : Fields root (Code.arr elem len)
  /-- `base` and `fields` locate `path` in `scope` -/
  located : ((base.idx + path.root + 1 == scope.length) && (fields.sel == path.sel)) = true

/-- Prepends a `SpanArg` onto an argument list. -/
private abbrev SpanArg.cons {scope : List Code} {ps : List Param} {exclusive : Bool}
    (arg : SpanArg scope exclusive) (rest : Args scope ps) :
    Args scope (Param.bySlice exclusive arg.elem :: ps) :=
  .span exclusive arg.spanVar arg.base arg.fields arg.located rest

/-- A `basicOk` argument list starting with a span argument has a `basicOk` tail, which is static
when the span is exclusive. -/
private theorem ok_span {scope : List Code} {ps : List Param} {exclusive : Bool}
    (arg : SpanArg scope exclusive) (rest : Args scope ps)
    (h : argsBasicOk (arg.cons rest) = true) :
    argsBasicOk rest = true ∧ (exclusive = true → rest.static = true) := by
  cases exclusive
  · exact ⟨h, nofun⟩
  · have ⟨h1, h2⟩ := ok_tail_of_succ h
    exact ⟨h1, fun _ => h2⟩

/-- Static reference arguments resolve identically in any other state holding a store of `scope`. -/
private theorem Resolves.move {scope : List Code} {width : Width} {s0 : Store scope}
    (ss ss' : StoreState scope) :
    ∀ {ps : List Param} {args : Args scope ps},
      args.static = true → args.Resolves width ss.state s0 → args.Resolves width ss'.state s0
  | _, .nil, _, _ => trivial
  | _, .val _ rest, hok, h | _, .span _excl _sv _base _fs _loc rest, hok, h =>
    Resolves.move ss ss' (args := rest) hok h
  | _, .ref _ p rest, hok, hres => by
    simp only [static_ref, Bool.and_eq_true] at hok
    have e := p.resolve_static width hok.1 ⟨[], ss.store, ss.state, by simpa using ss.cellsEq⟩
    have e' := p.resolve_static width hok.1 ⟨[], ss'.store, ss'.state, by simpa using ss'.cellsEq⟩
    simp only [List.length_nil, shiftPlace_zero] at e e'
    exact ⟨⟨e'.trans (e.symm.trans hres.1.1), hres.1.2⟩, Resolves.move ss ss' hok.2 hres.2⟩

/-- After writing the first exclusive reference argument of a `borrow2` call, the second argument
still resolves to its original path when `borrow2Check` holds. -/
private theorem Resolves.move_after_setK {scope : List Code} {width : Width}
    (upd : SingleCellUpdate scope) {st st1 : State} (hst : st.cells = upd.before.cells)
    (hst1 : st1.cells = upd.after.cells) :
    ∀ {ps : List Param} {args : Args scope ps},
      args.countExcl2 true false = true →
        args.borrow2Check (some upd.root) = true →
        args.Resolves width st upd.before → args.Resolves width st1 upd.before
  | _, .nil, hc2, _, _ => by cases hc2
  | _, .val _ rest, hc2, hc, hres | _, .span false _sv _base _fs _loc rest, hc2, hc, hres =>
    Resolves.move_after_setK upd hst hst1 (args := rest) hc2 hc hres
  | _, .span true .., hc2, _, _ | _, .ref false .., hc2, _, _ => by cases hc2
  | _, .ref true q rest, hc2, hc, hres => by
    have hl0 : rest.lent = 0 :=
      (countExcl2_props (width := width) (s := upd.before) (st := st) rest hc2).lentEq
    simp only [borrow2Check, Bool.and_eq_true, Bool.not_eq_eq_eq_not] at hc
    have hidx : ∀ j ∈ q.indexVars, j ≠ upd.root := fun j hj heq => by
      subst heq
      simp_all
    obtain ⟨_, hrq, _⟩ := q.resolve_of_frame upd ⟨st1, hst1, hres.1.2, hidx⟩
    exact
      ⟨⟨hrq, hres.1.2⟩,
        Resolves.move ⟨upd.before, st, hst⟩ ⟨upd.after, st1, hst1⟩ (static_of_lent hl0) hres.2⟩

/-- Store-state and continuation inputs for `Args.storeK_sound` and `Args.eval_erase`. This is
data. -/
private structure StoreKCall (scope : List Code) (ps : List Param) where
  /-- the caller's store and matching Core state -/
  ss : StoreState scope
  /-- the continuation receiving the passed argument store -/
  ok : OptKont (Store (Param.codes ps))

/-- Outcome of reading call arguments in Core after `Args.storeK` succeeds. This is proof-only
evidence. -/
private structure StoreKOut (width : Width) {scope : List Code} {ps : List Param}
    (args : Args scope ps) (call : StoreKCall scope ps) (vals : Store (Param.codes ps)) : Prop where
  /-- the continuation yields `call.ok.answer` on `vals` -/
  kontEq : call.ok.kont vals = some call.ok.answer
  /-- `call.ss.state` holds the argument values `vals` -/
  pass : args.Pass call.ss.state call.ss.store vals
  /-- every reference argument resolves in `call.ss.state` with in-bounds indices -/
  resolves : args.Resolves width call.ss.state call.ss.store

/-- Reading call arguments via `Args.storeK` produces values present in `call.ss.state` and
guarantees all reference places resolve with in-bounds indices. -/
private theorem storeK_sound (width : Width) {scope : List Code} {ps : List Param}
    (args : Args scope ps) (call : StoreKCall scope ps)
    (h : args.storeK call.ss.store call.ok.kont = some call.ok.answer) :
    ∃ xs, StoreKOut width args call xs := by
  rcases call with ⟨ss, ok⟩
  dsimp only at h ⊢
  induction args with
  | nil =>
    simp only [storeK] at h
    exact ⟨(), h, trivial, trivial⟩
  | val a _
    ih =>
    obtain ⟨xs, out⟩ := ih ⟨ok.answerTy, fun xs => ok.kont (a.den ss.store, xs), ok.answer⟩ h
    exact ⟨(a.den ss.store, xs), out.kontEq, ⟨rfl, out.pass⟩, out.resolves⟩
  | ref _ p rest
    ih =>
    obtain ⟨x, gOut⟩ :=
      p.getK_sound width
        ⟨ss, ⟨ok.answerTy, fun x => rest.storeK ss.store fun xs => ok.kont (x, xs), ok.answer⟩⟩ h
    obtain ⟨xs, sOut⟩ := ih ⟨ok.answerTy, fun xs => ok.kont (x, xs), ok.answer⟩ gOut.kontEq
    exact
      ⟨(x, xs), sOut.kontEq, ⟨gOut.got, sOut.pass⟩, ⟨⟨gOut.resolved, gOut.inBounds⟩, sOut.resolves⟩⟩
  | span _ sv base fs located _
    ih =>
    have harr := Fields.span_at ⟨_, base, fs, _, located⟩ ss
    obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs, sOut⟩ := ih ⟨ok.answerTy, fun xs => ok.kont (x, xs), ok.answer⟩ hk
    refine ⟨(x, xs), sOut.kontEq, ⟨⟨_, by rwa [arr_val] at harr, ?_⟩, sOut.pass⟩, sOut.resolves⟩
    obtain ⟨-, rfl⟩ := Op.sliceArr_eq_some.mp hx
    exact congrArg Val.agg (by simp [List.map_take, List.map_drop])

/-- Evaluating shifted call argument atoms under borrowed reference cells yields `args.coreVals`. -/
private theorem atoms_eval {scope : List Code} (width : Width) (s : Store scope) (pre : List Val) :
    ∀ {ps : List Param} (args : Args scope ps),
      (∀ i (h : i < (args.refPaths s).length),
          pre[(args.refPaths s).length - 1 - i]? = some (.ref (args.refPaths s)[i])) →
        (args.atoms pre.length).mapM (Core.Atom.eval width (pre ++ s.cells)) =
          some (args.coreVals s)
  | _, .nil, _ => by simp [atoms, coreVals]
  | _, .val _ rest, hpre => by
    simp [atoms, coreVals, shiftAtom_eval, Atom.eval_erase, atoms_eval width s pre rest hpre]
  | _, .span _ sv base fs loc rest, hpre => by
    simp only [atoms, coreVals, List.mapM_cons, shiftAtom_eval]
    simp [Core.Atom.eval, Var.getElem_cells, atoms_eval width s pre rest hpre]
  | _, .ref excl p rest, hpre => by
    have h0 := hpre 0 (by simp [refPaths])
    simp only [refPaths, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero,
      refPaths_length] at h0
    have ih :=
      atoms_eval width s pre rest fun i h => by
        have hlt : i + 1 < (Args.ref excl p rest |>.refPaths s).length := by
          simp [refPaths]
          omega
        have := hpre (i + 1) hlt
        simp only [refPaths, List.length_cons, List.getElem_cons_succ] at this
        rwa [show (rest.refPaths s).length + 1 - 1 - (i + 1) = (rest.refPaths s).length - 1 - i by
            omega] at
          this
    simp [atoms, coreVals, Core.Atom.eval,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h0).1, h0, ih]

/-- States, store, passed values, and read-preservation evidence for `Args.passArgs`. This is a
mix: `st`, `st'`, `store`, and `vals` are data and `pass`, `readsPreserved` are evidence. -/
private structure PassArgsPre {scope : List Code} {ps : List Param} (args : Args scope ps) where
  /-- the Core state in which `args.Pass` holds -/
  st : State
  /-- the extended Core state in which `passArgs` runs -/
  st' : State
  /-- the caller's typed store -/
  store : Store scope
  /-- the passed argument values -/
  vals : Store (Param.codes ps)
  /-- `args` pass `vals` from `st` and `store` -/
  pass : args.Pass st store vals
  /-- every readable path in `st` reads the same value in `st'` -/
  readsPreserved : ∀ path v, st.get path = some v → st'.get path = some v

/-- Core's `passArgs` on `args.coreVals` yields `pre.vals.cells` whenever `pre.st'` agrees with
`pre.st` on reads. -/
private theorem passArgs {scope : List Code} {ps : List Param} (args : Args scope ps)
    (wf : Param.wf ps = true) (pre : PassArgsPre args) :
    pre.st'.passArgs (ps.map Param.ty) (args.coreVals pre.store) = some pre.vals.cells := by
  induction args with
  | nil => rfl
  | val _ _
    ih =>
    simp only [Param.wf, List.all_cons, Bool.and_eq_true, Param.byValueOk, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    have hrest := ih wf.2 ⟨pre.st, pre.st', pre.store, pre.vals.2, pre.pass.2, pre.readsPreserved⟩
    simp [State.passArgs, State.passArg, Param.ty, coreVals, wf.1, hrest, pre.pass.1,
      Param.cells_codes, Param.code]
  | ref _ _ _ ih =>
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    have hrest := ih wf.2 ⟨pre.st, pre.st', pre.store, pre.vals.2, pre.pass.2, pre.readsPreserved⟩
    simp only [List.map_cons, State.passArgs, State.passArg, Param.ty, Core.Ty.isByRef, coreVals,
      pre.readsPreserved _ _ pre.pass.1, hrest]
    rfl
  | span excl sv base fs loc rest
    ih =>
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    obtain ⟨hspan, hpass⟩ := pre.pass
    obtain ⟨_, hg, hval⟩ := hspan
    have hrest := ih wf.2 ⟨pre.st, pre.st', pre.store, pre.vals.2, hpass, pre.readsPreserved⟩
    simp only [List.map_cons, State.passArgs, State.passArg, Param.ty, Core.Ty.isByRef, coreVals,
      span_val, pre.readsPreserved _ _ hg, hrest, Param.cells_codes, Param.code, hval]

/-- Outcome of writing back exclusive call outputs in Core after `Args.writeK` succeeds. This is
proof-only evidence. -/
private structure WriteKOut {scope : List Code} {ps : List Param} (args : Args scope ps)
    (s0 s : Store scope) (st : State) (fs : Store (Param.finals ps)) (ok : OptKont (Store scope))
    (s' : Store scope) : Prop where
  /-- the continuation yields `ok.answer` on `s'` -/
  kontEq : ok.kont s' = some ok.answer
  /-- every variable kept by `args` retains its value -/
  frame : ∀ i, args.keeps i = true → s'.cells[i]? = s.cells[i]?
  /-- Core's `writeBack` under any prefix of cells writes `s'.cells` -/
  writeBack :
    ∀ (st' : State) (pre : List Val),
      st'.cells = pre ++ st.cells →
        st'.writeBack (ps.map Param.ty) (args.coreVals s0) fs.cells =
          some { st' with cells := pre ++ s'.cells }

/-- Postcondition of `writeK_sound` asserting an updated store `s'` satisfying `WriteKOut`. -/
private def WriteKPost {scope : List Code} {ps : List Param} (args : Args scope ps)
    (s0 s : Store scope) (st : State) (fs : Store (Param.finals ps)) (ok : OptKont (Store scope)) :
    Prop :=
  ∃ s', WriteKOut args s0 s st fs ok s'

/-- Inputs for skipping a non-exclusive head argument in `writeK_sound`. This is a mix: `args`,
`rest`, `coreVal`, `s0`, `s`, `st`, `fs`, `fs'`, and `ok` are data and the equations are
evidence. -/
private structure WriteKSkipSpec (scope : List Code) (p : Param) (ps : List Param) where
  /-- the full argument list with non-exclusive head `p` -/
  args : Args scope (p :: ps)
  /-- the tail argument list -/
  rest : Args scope ps
  /-- the Core value produced by the head argument -/
  coreVal : Val
  /-- the initial store at call entry -/
  s0 : Store scope
  /-- the current store during write-back -/
  s : Store scope
  /-- the Core state corresponding to `s` -/
  st : State
  /-- the final values for `rest` -/
  fs : Store (Param.finals ps)
  /-- the final values for `args` -/
  fs' : Store (Param.finals (p :: ps))
  /-- the write-back continuation -/
  ok : OptKont (Store scope)
  /-- `args.coreVals s0` prepends `coreVal` onto `rest.coreVals s0` -/
  coreValsEq : args.coreVals s0 = coreVal :: rest.coreVals s0
  /-- `args.keeps` equals `rest.keeps` -/
  keepsEq : args.keeps = rest.keeps
  /-- `fs'.cells` equals `fs.cells` -/
  finalsEq : fs'.cells = fs.cells
  /-- the head parameter type is not exclusive -/
  notExclusive : p.ty.isExclusive = false

/-- Skipping a non-exclusive head argument preserves `WriteKPost` from the tail. -/
private theorem writeK_skip {scope : List Code} {p : Param} {ps : List Param}
    (spec : WriteKSkipSpec scope p ps)
    (hrest : spec.rest.WriteKPost spec.s0 spec.s spec.st spec.fs spec.ok) :
    spec.args.WriteKPost spec.s0 spec.s spec.st spec.fs' spec.ok := by
  obtain ⟨s', wb⟩ := hrest
  refine ⟨s', wb.kontEq, ?_, fun st' pre hst' => ?_⟩
  · intro i hi
    rw [spec.keepsEq] at hi
    exact wb.frame i hi
  · simp only [spec.coreValsEq, List.map_cons, State.writeBack, spec.notExclusive, spec.finalsEq]
    exact wb.writeBack st' pre hst'

/-- A by-value parameter accepted by `Param.byValueOk` is not exclusive. -/
private theorem isExclusive_false_of_byValueOk {c : Code} (h : Param.byValueOk (.val c) = true) :
    c.ty.isExclusive = false := by
  cases hty : c.ty <;> simp_all [Param.byValueOk, Core.Ty.isByRef, Core.Ty.isExclusive]

/-- State and arguments for writing back an exclusive slice argument in `writeK_sound`. This is
data. -/
private structure WriteKSpanData (scope : List Code) (ps : List Param) where
  /-- the exclusive span argument at the head -/
  arg : SpanArg scope true
  /-- the remaining arguments -/
  rest : Args scope ps
  /-- the initial store at call entry -/
  s0 : Store scope
  /-- the current store and matching Core state -/
  ss : StoreState scope
  /-- the final values for the exclusive slice and tail -/
  ys : Store (Param.finals (Param.bySlice true arg.elem :: ps))
  /-- the write-back continuation -/
  ok : OptKont (Store scope)

/-- Writing back an exclusive slice argument updates the backing array in `ss.state` and delegates
the tail to `hrest`. -/
private theorem writeK_span_mut {scope : List Code} {ps : List Param}
    (data : WriteKSpanData scope ps)
    (h :
      (Args.span true data.arg.spanVar data.arg.base data.arg.fields data.arg.located
              data.rest).writeK
          data.s0 data.ss.store data.ys data.ok.kont =
        some data.ok.answer)
    (hrest :
      ∀ z,
        data.rest.writeK data.s0 (data.arg.base.set data.ss.store z) data.ys.2 data.ok.kont =
            some data.ok.answer →
          data.rest.WriteKPost data.s0 (data.arg.base.set data.ss.store z)
            { data.ss.state with cells := (data.arg.base.set data.ss.store z).cells } data.ys.2
            data.ok) :
    (Args.span true data.arg.spanVar data.arg.base data.arg.fields data.arg.located
          data.rest).WriteKPost
      data.s0 data.ss.store data.ss.state data.ys data.ok := by
  let loc : LocatedFields scope (Code.arr data.arg.elem data.arg.len) :=
    ⟨data.arg.root, data.arg.base, data.arg.fields, data.arg.path, data.arg.located⟩
  have harr :
    data.ss.state.get data.arg.path =
      some
        ((Code.arr data.arg.elem data.arg.len).val
          (data.arg.fields.get (data.arg.base.get data.ss.store))) :=
    Fields.span_at loc data.ss
  obtain ⟨a', ha', hk1⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hbounds, ha''⟩ := Op.splice_eq_some.mp ha'
  have h3 := hbounds.2.2
  obtain ⟨z, hz', hk2⟩ :=
    Fields.setK_span_at
      ⟨loc, data.ss, a',
        ⟨data.ok.answerTy, fun r =>
          data.rest.writeK data.s0 (data.arg.base.set data.ss.store r) data.ys.2 data.ok.kont,
          data.ok.answer⟩⟩
      hk1
  have hz'' :
    data.ss.state.set data.arg.path ((Code.arr data.arg.elem data.arg.len).val a') =
      some { data.ss.state with cells := (data.arg.base.set data.ss.store z).cells } :=
    hz'
  obtain ⟨s', wb⟩ := hrest z hk2
  refine ⟨s', wb.kontEq, fun i hi => ?_, fun st' pre hst' => ?_⟩
  · simp only [keeps, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    exact (wb.frame i hi.2).trans (Var.set_frame data.arg.base ⟨data.ss.store, z⟩ (Ne.symm hi.1))
  · rw [show
        data.ys.cells =
          (Code.slice data.arg.elem).val data.ys.1 ::
            Store.cells (codes := Param.finals ps) data.ys.2
        from rfl]
    have hlen :
      (data.ys.1.toList.map data.arg.elem.val).length = (data.arg.spanVar.get data.s0).len := by
      simp only [List.length_map]
      simp only [Slice.len] at h3
      omega
    have hroot_lt := State.root_lt_of_get harr
    rw [arr_val] at harr
    simp only [List.map_cons, Param.ty, coreVals, State.writeBack, Core.Ty.isExclusive, ite_true,
      State.writeArg, span_val, slice_val, State.get_pre hst' hroot_lt, harr, hlen,
      State.set_pre hst' hroot_lt]
    have hagg :
      Val.agg
          (List.take (data.arg.spanVar.get data.s0).start
              (List.map data.arg.elem.val
                (data.arg.fields.get (data.arg.base.get data.ss.store)).toList) ++
            List.map data.arg.elem.val data.ys.1.toList ++
            List.drop ((data.arg.spanVar.get data.s0).start + (data.arg.spanVar.get data.s0).len)
              (List.map data.arg.elem.val
                (data.arg.fields.get (data.arg.base.get data.ss.store)).toList)) =
        (Code.arr data.arg.elem data.arg.len).val a' := by
      refine Eq.trans ?_ (congrArg (Code.arr data.arg.elem data.arg.len).val ha'')
      change Val.agg _ = Val.agg (List.map data.arg.elem.val _)
      simp [List.map_take, List.map_drop]
      rfl
    rw [hagg, hz'']
    simp only [Option.map_some]
    exact
      wb.writeBack { st' with cells := pre ++ (data.arg.base.set data.ss.store z).cells } pre rfl

/-- Inputs for advancing write-back past an exclusive reference argument. This is data. -/
private structure WriteKRefNextIn (scope : List Code) where
  /-- the code of the written place -/
  code : Code
  /-- the remaining parameter specifications -/
  params : List Param
  /-- the exclusive reference place just written -/
  place : Place scope code
  /-- the remaining arguments -/
  rest : Args scope params
  /-- the initial store at call entry -/
  s0 : Store scope
  /-- the store and Core state before writing `place` -/
  ss : StoreState scope
  /-- the store after writing `place` -/
  s1 : Store scope

/-- Preconditions for advancing write-back past an exclusive reference argument. This is proof-only
evidence. -/
private structure WriteKRefNextPre (width : Width) {scope : List Code}
    (inp : WriteKRefNextIn scope) : Prop where
  /-- the full argument list satisfies `Args.ok` -/
  ok : (Args.ref true inp.place inp.rest).ok = true
  /-- the tail arguments resolve in `inp.ss.state` -/
  restResolves : inp.rest.Resolves width inp.ss.state inp.s0
  /-- in a `borrow2` call, the current store is still `inp.s0` -/
  initEq : (Args.ref true inp.place inp.rest).isBorrow2 = true → inp.ss.store = inp.s0
  /-- writing `inp.place` preserved every cell other than `inp.place.root` -/
  frame : ∀ i, i ≠ inp.place.root → inp.s1.cells[i]? = inp.ss.store.cells[i]?

/-- Advancing write-back past an exclusive reference argument leaves the tail `ok`, non-`borrow2`,
and resolving in the updated state. -/
private theorem writeK_ref_next (width : Width) {scope : List Code} (inp : WriteKRefNextIn scope)
    (pre : WriteKRefNextPre width inp) :
    inp.rest.ok = true ∧
      inp.rest.isBorrow2 = false ∧
      inp.rest.Resolves width { inp.ss.state with cells := inp.s1.cells } inp.s0 := by
  by_cases hb : (Args.ref true inp.place inp.rest).isBorrow2 = true
  · have hb' := hb
    rw [isBorrow2_eq] at hb'
    have hc1 : inp.rest.countExcl2 true false = true := (and_true_pair hb').2
    have hl1 : inp.rest.lent = 1 :=
      (countExcl2_props (width := width) (s := inp.s0) (st := inp.ss.state) inp.rest hc1).lentEq
    have hchk : inp.rest.borrow2Check (some inp.place.root) = true := by
      have hnb : argsBasicOk (Args.ref true inp.place inp.rest) = false := by
        rw [isBorrow2_eq, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
        simp [argsBasicOk, hb.1, lent, hl1]
      have hok := pre.ok
      simp only [Args.ok] at hok
      change
        (argsBasicOk _ ||
            ((Args.ref true inp.place inp.rest).isBorrow2 &&
              inp.rest.borrow2Check (some inp.place.root))) =
          true at hok
      simp_all
    have hnb2 : inp.rest.isBorrow2 = false :=
      Bool.eq_false_iff.mpr fun hb2 => by
        have hb2' := hb2
        rw [isBorrow2_eq] at hb2'
        have hl2 : inp.rest.lent = 2 :=
          (countExcl2_props (width := width) (s := inp.s0) (st := inp.ss.state) (c1 := false) (c2 :=
              false) inp.rest (and_true_pair hb2').2).lentEq
        omega
    have hEq := pre.initEq hb
    let upd : SingleCellUpdate scope :=
      ⟨inp.place.root, inp.s0, inp.s1, fun j hj => by
        rw [← hEq]
        exact pre.frame j hj⟩
    have hst : inp.ss.state.cells = upd.before.cells := by
      dsimp only [upd]
      rw [← hEq]
      exact inp.ss.cellsEq
    exact
      ⟨by simp [Args.ok, hl1], hnb2, Resolves.move_after_setK upd hst rfl hc1 hchk pre.restResolves⟩
  · have ⟨hr, hs⟩ :=
      ok_ref ⟨true, inp.code, inp.place⟩ inp.rest
        (basicOk_of_ok_not_borrow2 _ pre.ok (Bool.eq_false_iff.mpr hb))
    exact
      ⟨ok_of_basic hr, by simp [isBorrow2_eq, hs],
        Resolves.move inp.ss ⟨inp.s1, { inp.ss.state with cells := inp.s1.cells }, rfl⟩ hs
          pre.restResolves⟩

/-- Inputs for combining one exclusive reference write-back with the tail write-back in
`writeK_ref_mut`. This is data. -/
private structure WriteKRefMutData (scope : List Code) where
  /-- the target value's code -/
  code : Code
  /-- the remaining parameter specifications -/
  restParams : List Param
  /-- the exclusive reference place -/
  place : Place scope code
  /-- the remaining arguments -/
  rest : Args scope restParams
  /-- the caller store before any write-back -/
  s0 : Store scope
  /-- the current caller store and matching Core state -/
  ss : StoreState scope
  /-- the final values for the reference argument and tail -/
  finals : Store (Param.finals (Param.byRef true code :: restParams))
  /-- the continuation receiving the final caller store -/
  ok : OptKont (Store scope)

/-- Combines the `Place.setK_sound` step for an exclusive reference argument with the recursive
write-back of the remaining arguments. -/
private theorem writeK_ref_mut {width : Width} {scope : List Code} (data : WriteKRefMutData scope)
    (hres : data.place.erase.resolve width data.ss.state = some (data.place.path data.s0))
    (h :
      (Args.ref true data.place data.rest).writeK data.s0 data.ss.store data.finals data.ok.kont =
        some data.ok.answer)
    (tail :
      ∀ s1,
        PlaceSetOut width data.place
            ⟨data.ss, data.finals.1,
              ⟨data.ok.answerTy, fun s' => data.rest.writeK data.s0 s' data.finals.2 data.ok.kont,
                data.ok.answer⟩⟩
            s1 →
          data.rest.WriteKPost data.s0 s1 { data.ss.state with cells := s1.cells } data.finals.2
            data.ok) :
    (Args.ref true data.place data.rest).WriteKPost data.s0 data.ss.store data.ss.state data.finals
      data.ok := by
  obtain ⟨s1, sOut⟩ :=
    data.place.setK_sound width
      ⟨data.ss, data.finals.1,
        ⟨data.ok.answerTy, fun s' => data.rest.writeK data.s0 s' data.finals.2 data.ok.kont,
          data.ok.answer⟩⟩
      h
  have hset := sOut.updated
  rw [Option.some.inj (sOut.resolved.symm.trans hres)] at hset
  obtain ⟨s', wb⟩ := tail s1 sOut
  refine ⟨s', wb.kontEq, fun i hi => ?_, fun st' pre hst' => ?_⟩
  · simp only [keeps, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    rw [wb.frame i hi.2, sOut.frame i (Ne.symm hi.1)]
  · rw [show
        data.finals.cells =
          data.code.val data.finals.1 ::
            Store.cells (codes := Param.finals data.restParams) data.finals.2
        from rfl]
    simp only [List.map_cons, Param.ty, coreVals, State.writeBack, Core.Ty.isExclusive, ite_true,
      State.writeArg, State.set_pre hst' (State.root_lt_of_set hset), hset, Option.map_some]
    exact wb.writeBack { st' with cells := pre ++ s1.cells } pre rfl

/-- Where writing back the final values `fs` gives an answer, Core's write-back of them, in any
state with more cells innermost than one that holds the store, writes the cells of the store that
`ok.kont` takes to the answer. Handles single-borrow, static-place, and `borrow2` calls uniformly. -/
private theorem writeK_sound {scope : List Code} (width : Width) {s0 : Store scope} :
    ∀ {ps : List Param} (args : Args scope ps),
      Param.wf ps = true →
        args.ok = true →
        ∀ (ss : StoreState scope),
          args.Resolves width ss.state s0 →
            (args.isBorrow2 = true → ss.store = s0) →
            ∀ {fs : Store (Param.finals ps)} (ok : OptKont (Store scope)),
              args.writeK s0 ss.store fs ok.kont = some ok.answer →
                args.WriteKPost s0 ss.store ss.state fs ok
  | _, .nil, _, _, ss, _, _, _, ok, h =>
    ⟨ss.store, h, fun _ _ => rfl, fun st' pre hst' => by
      show some st' = some { st' with cells := pre ++ ss.store.cells }
      rw [← ss.cellsEq, ← hst']⟩
  | _, .val (c := c) a rest, wf, hok, ss, hres, hinit, fs, ok, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    exact
      writeK_skip
        ⟨.val a rest, rest, c.val (a.den s0), s0, ss.store, ss.state, fs, fs, ok, rfl, rfl, rfl,
          isExclusive_false_of_byValueOk wf.1⟩
        (writeK_sound width rest wf.2 hok ss hres hinit ok h)
  | _, .span (c := c) (e := e) (path := path) false sv base fs located rest, wf, hok, ss, hres,
    hinit, ys, ok, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    exact
      writeK_skip
        ⟨.span false sv base fs located rest, rest, (Code.span e path c).val (sv.get s0), s0,
          ss.store, ss.state, ys, ys, ok, rfl, rfl, rfl, rfl⟩
        (writeK_sound width rest wf.2 hok ss hres hinit ok h)
  | _, .span true sv base fs located rest, wf, hok, ss, hres, _, ys, ok, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    let arg : SpanArg scope true := ⟨_, _, _, _, _, sv, base, fs, located⟩
    have hnb : (arg.cons rest).isBorrow2 = false := by
      simp [arg, SpanArg.cons, isBorrow2_eq, countExcl2]
    have ⟨hr, hs⟩ := ok_span arg rest (basicOk_of_ok_not_borrow2 (arg.cons rest) hok hnb)
    refine writeK_span_mut ⟨arg, rest, s0, ss, ys, ok⟩ h fun z hk2 => ?_
    exact
      writeK_sound width rest wf.2 (ok_of_basic hr)
        ⟨base.set ss.store z, { ss.state with cells := (base.set ss.store z).cells }, rfl⟩
        (Resolves.move ss
          ⟨base.set ss.store z, { ss.state with cells := (base.set ss.store z).cells }, rfl⟩
          (hs rfl) hres)
        (fun hb => by simp [isBorrow2_eq, hs rfl] at hb) ok hk2
  | _, .ref false p rest, wf, hok, ss, hres, _, ys, ok, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    have ⟨hr, hs⟩ :=
      ok_ref ⟨false, _, p⟩ rest
        (basicOk_of_ok_not_borrow2 _ hok (by simp [isBorrow2_eq, countExcl2]))
    exact
      writeK_skip
        ⟨.ref false p rest, rest, .ref (p.path s0), s0, ss.store, ss.state, ys, ys, ok, rfl, rfl,
          rfl, rfl⟩
        (writeK_sound width rest wf.2 (ok_of_basic hr) ss hres.2
          (fun hb => by simp [isBorrow2_eq, hs] at hb) ok h)
  | _, .ref (c := c) (ps := ps) true p rest, wf, hok, ss, hres, hinit, fs, ok, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    refine writeK_ref_mut ⟨c, ps, p, rest, s0, ss, fs, ok⟩ hres.1.1 h fun s1 sOut => ?_
    obtain ⟨hok', hnb2, hres''⟩ :=
      writeK_ref_next width ⟨c, ps, p, rest, s0, ss, s1⟩ ⟨hok, hres.2, hinit, sOut.frame⟩
    exact
      writeK_sound width rest wf.2 hok' ⟨s1, { ss.state with cells := s1.cells }, rfl⟩ hres''
        (fun hb => by
          rw [hnb2] at hb
          cases hb)
        ok sOut.kontEq

/-- Each borrow of `bs`, under `n` binders and the borrows before it, resolves to its path of
`paths` in every state that holds `cells` under as many more cells. -/
private inductive BorrowsResolve (width : Width) (cells : List Val) :
    Nat → List (Bool × Core.Ty × Core.Place) → List Core.Path → Prop
  | nil {n : Nat} : BorrowsResolve width cells n [] []
  |
  cons {n : Nat} {exclusive : Bool} {ty : Core.Ty} {p : Core.Place}
    {bs : List (Bool × Core.Ty × Core.Place)} {path : Core.Path} {paths : List Core.Path} :
    (∀ (st : State) (more : List Val),
        more.length = n →
          st.cells = more ++ cells → (shiftPlace n p).resolve width st = some path) →
      BorrowsResolve width cells (n + 1) bs paths →
      BorrowsResolve width cells n ((exclusive, ty, p) :: bs) (path :: paths)

/-- A non-`borrow2` resolving argument list yields `BorrowsResolve` for its generated borrow lets. -/
private theorem Resolves.borrows {scope : List Code} {width : Width} (ss : StoreState scope) :
    ∀ {ps : List Param} {args : Args scope ps} (n : Nat),
      (n = 0 ∧ argsBasicOk args = true) ∨ args.static = true →
        args.Resolves width ss.state ss.store →
        BorrowsResolve width ss.store.cells n args.borrows (args.refPaths ss.store)
  | _, .nil, _, _, _ => .nil
  | _, .val _ rest, n, hok, h => Resolves.borrows ss (args := rest) n hok h
  | _, .span excl sv base fs loc rest, n, hok, h =>
    Resolves.borrows ss (args := rest) n
      (hok.elim
        (fun h =>
          .inl ⟨h.1, (ok_span (exclusive := excl) ⟨_, _, _, _, _, sv, base, fs, loc⟩ rest h.2).1⟩)
        fun h => .inr (by simpa [static] using h))
      h
  | _, .ref excl p rest, n, hok, hres => by
    refine
      .cons (fun st' more hn hc => ?_)
        (Resolves.borrows ss (n + 1)
          (hok.elim (fun h => .inr (ok_ref ⟨excl, _, p⟩ rest h.2).2) fun h =>
            .inr (by simp_all [static_ref]))
          hres.2)
    by_cases hp : p.static = true
    · have e := p.resolve_static width hp ⟨[], ss.store, ss.state, by simpa using ss.cellsEq⟩
      rw [List.length_nil, shiftPlace_zero] at e
      rw [← hn, p.resolve_static width hp ⟨more, ss.store, st', hc⟩, ← e, hres.1.1]
    · have hn0 : n = 0 := by rcases hok with h | h <;> simp_all [static_ref]
      subst hn0
      rw [List.length_eq_zero_iff.mp hn, List.nil_append] at hc
      rw [shiftPlace_zero, resolve_cells width (hc.trans ss.cellsEq.symm), hres.1.1]

/-- Evaluating `borrowLets` pushes each resolved reference onto the cell stack, runs `body`, and
pops the temporary reference cells. -/
private theorem eval_borrowLets (ctx : Ctx) {body : Core.Exp} {cells cells' : List Val} {v : Val}
    {w : World} :
    ∀ (bs : List (Bool × Core.Ty × Core.Place)) (paths : List Core.Path) (pre : List Val)
      (st : State),
      BorrowsResolve ctx.width cells pre.length bs paths →
        st.cells = pre ++ cells →
        (∀ st' : State,
          st'.cells = (paths.map Val.ref).reverse ++ pre ++ cells →
            st'.world = st.world →
            body.eval ctx st' =
              some ⟨.normal v, ⟨(paths.map Val.ref).reverse ++ pre ++ cells', w, st'.steps + 1⟩⟩) →
        ∃ steps,
          (borrowLets pre.length bs body).eval ctx st = some ⟨.normal v, ⟨pre ++ cells', w, steps⟩⟩
  | [], _, pre, st, .nil, hst, hbody => ⟨_, hbody st (by simp [hst]) rfl⟩
  | (_, _, _) :: bs, path :: paths, pre, st, .cons hr hb, hst, hbody => by
    obtain ⟨steps, he⟩ :=
      eval_borrowLets ctx bs paths (.ref path :: pre) (st.tick.tick.push (.ref path)) hb
        (by simp [State.push, State.tick, hst]) fun st' hc hw => by
        have e :
          ∀ l,
            (List.map Val.ref (path :: paths)).reverse ++ pre ++ l =
              (List.map Val.ref paths).reverse ++ (Val.ref path :: pre) ++ l := by
          simp
        rw [← e]
        exact hbody st' (by rw [hc, e]) hw
    refine ⟨steps, ?_⟩
    simp only [borrowLets, Core.Exp.eval, hr st.tick pre rfl hst, Option.map_some]
    rw [show pre.length + 1 = (Val.ref path :: pre).length from rfl]
    simp only [Outcome.value, he, Option.map_some]
    rfl

/-- Two exclusive borrow arguments and their resolved paths for `borrow2Lets`. This is data. -/
private structure Borrow2Spec where
  /-- the Core type of the first reference -/
  ty1 : Core.Ty
  /-- the Core type of the second reference -/
  ty2 : Core.Ty
  /-- the first erased Core place -/
  p1 : Core.Place
  /-- the second erased Core place -/
  p2 : Core.Place
  /-- the resolved path of `p1` -/
  path1 : Core.Path
  /-- the resolved path of `p2` -/
  path2 : Core.Path

/-- Preconditions for evaluating `borrow2Lets` from `st` holding `cells`. This is proof-only
evidence. -/
private structure Borrow2Pre (width : Width) (spec : Borrow2Spec) (st : State) (cells : List Val) :
    Prop where
  /-- `st` holds `cells` -/
  cellsEq : st.cells = cells
  /-- `spec.p1` resolves to `spec.path1` in `st` -/
  res1 : spec.p1.resolve width st = some spec.path1
  /-- `spec.p2` resolves to `spec.path2` in `st` -/
  res2 : spec.p2.resolve width st = some spec.path2
  /-- `spec.path1` and `spec.path2` are disjoint -/
  disjoint : spec.path1.disjoint spec.path2 = true

/-- Body evaluation specification under the three temporary cells pushed by `borrow2Lets`. This is
a mix: `body`, `cells'`, `val`, and `world` are data and `evalEq` is evidence. -/
private structure Borrow2Body (ctx : Ctx) (spec : Borrow2Spec) (st : State) (cells : List Val) where
  /-- the inner call expression -/
  body : Core.Exp
  /-- the updated caller cells after `body` runs -/
  cells' : List Val
  /-- the return value of `body` -/
  val : Val
  /-- the output world of `body` -/
  world : World
  /-- evaluating `body` under the three temporary cells yields `val`, `cells'`, and `world` -/
  evalEq :
    ∀ st' : State,
      st'.cells =
          [.ref spec.path2, .ref spec.path1, .agg [.ref spec.path1, .ref spec.path2]] ++ cells →
        st'.world = st.world →
        body.eval ctx st' =
          some
            ⟨.normal val,
              ⟨[.ref spec.path2, .ref spec.path1, .agg [.ref spec.path1, .ref spec.path2]] ++
                  cells',
                world, st'.steps + 1⟩⟩

/-- Evaluating `borrow2Lets` borrows both disjoint places as a pair, unpacks both references, runs
`b.body`, and pops all three temporary cells. -/
private theorem eval_borrow2Lets (ctx : Ctx) (spec : Borrow2Spec) {st : State} {cells : List Val}
    (pre : Borrow2Pre ctx.width spec st cells) (b : Borrow2Body ctx spec st cells) :
    ∃ steps,
      (borrow2Lets [(true, spec.ty1, spec.p1), (true, spec.ty2, spec.p2)] b.body).eval ctx st =
        some ⟨.normal b.val, ⟨b.cells', b.world, steps⟩⟩ := by
  let st1 := st.tick.tick.push (.agg [.ref spec.path1, .ref spec.path2])
  let st2 := st1.tick.tick.push (.ref spec.path1)
  let st3 := st2.tick.tick.push (.ref spec.path2)
  have hb := b.evalEq st3 (by simp [st3, st2, st1, State.push, State.tick, pre.cellsEq]) rfl
  have hr1' :=
    (resolve_cells ctx.width (show st.tick.cells = st.cells from rfl) spec.p1).trans pre.res1
  have hr2' :=
    (resolve_cells ctx.width (show st.tick.cells = st.cells from rfl) spec.p2).trans pre.res2
  have h1 :
    Core.Place.resolve ctx.width st1.tick (.field (.var 0) 0) = some ⟨cells.length, [0]⟩ ∧
      st1.tick.get ⟨cells.length, [0]⟩ = some (.ref spec.path1) := by
    simp [Core.Place.resolve, State.get, State.cellAt, st1, State.push, State.tick, pre.cellsEq,
      Core.Val.get]
  have h2 :
    Core.Place.resolve ctx.width st2.tick (.field (.var 1) 1) = some ⟨cells.length, [1]⟩ ∧
      st2.tick.get ⟨cells.length, [1]⟩ = some (.ref spec.path2) := by
    simp [Core.Place.resolve, State.get, State.cellAt, st2, st1, State.push, State.tick,
      pre.cellsEq, show cells.length < cells.length + 1 + 1 by omega, Core.Val.get]
  refine ⟨st3.steps + 1, ?_⟩
  simp only [borrow2Lets, Core.Exp.eval, hr1', hr2', pre.disjoint, ite_true, Outcome.value]
  rw [show st.tick.tick.push (.agg [.ref spec.path1, .ref spec.path2]) = st1 from rfl]
  simp only [h1.1, h1.2, Option.map_some]
  rw [show st1.tick.tick.push (.ref spec.path1) = st2 from rfl]
  simp only [h2.1, h2.2, Option.map_some]
  rw [show st2.tick.tick.push (.ref spec.path2) = st3 from rfl, hb]
  rfl

/-- Callee context and signature checks for erasing a call. This is a mix: `ctx`, `callee`, and
`sig` are data and `sigParams`, `paramsWf` are evidence. -/
private structure CallTarget (ps : List Param) where
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- the Core callee identifier -/
  callee : Core.Callee
  /-- the Core call signature -/
  sig : Core.Sig
  /-- the signature's parameter types match `ps` -/
  sigParams : sig.params = ps.map Param.ty
  /-- by-value parameters have non-by-ref Core types -/
  paramsWf : Param.wf ps = true

/-- Preconditions on a call's typed arguments in `call.ss`. This is proof-only evidence. -/
private structure CallArgsPre {scope : List Code} {ps : List Param} (args : Args scope ps)
    (call : StoreKCall scope ps) : Prop where
  /-- the argument list satisfies `Args.ok` -/
  argsOk : args.ok = true
  /-- in a `borrow2` call, the two exclusive places are disjoint in `call.ss.store` -/
  disjoint : args.isBorrow2 = true → args.disjointOk call.ss.store = true
  /-- reading the arguments via `storeK` produces `call.ok.answer` -/
  storeRan : args.storeK call.ss.store call.ok.kont = some call.ok.answer

/-- Outcome of writing back call outputs and evaluating the erased call expression. This is
proof-only evidence. -/
private structure CallWriteOut {scope : List Code} {ps : List Param} (target : CallTarget ps)
    (args : Args scope ps) (ss : StoreState scope) (r : Core.CallResult)
    (ok' : OptKont (Store scope)) (s' : Store scope) : Prop where
  /-- the post-call continuation yields `ok'.answer` on `s'` -/
  kontEq : ok'.kont s' = some ok'.answer
  /-- every variable kept by `args` retains its value -/
  frame : ∀ i, args.keeps i = true → s'.cells[i]? = ss.store.cells[i]?
  /-- evaluating the erased call produces `r.result`, `s'.cells`, and `r.world` -/
  evalEq :
    ∃ steps,
      (args.erase (.call target.callee target.sig)).eval target.ctx ss.state =
        some ⟨.normal r.result, ⟨s'.cells, r.world, steps⟩⟩

/-- Evidence from `Args.eval_erase` that `call.ok.kont` succeeds on `xs` and any matching Core
call result with successful `writeK` yields `CallWriteOut`. This is proof-only evidence. -/
private structure CallEraseOut {scope : List Code} {ps : List Param} (target : CallTarget ps)
    (args : Args scope ps) (call : StoreKCall scope ps) (xs : Store (Param.codes ps)) : Prop where
  /-- `call.ok.kont` yields `call.ok.answer` on the passed argument values `xs` -/
  kontEq : call.ok.kont xs = some call.ok.answer
  /-- given a Core call result `r` whose finals match `fs` and a successful `writeK`, the erased
  call evaluates to `r.result`, the updated store, and `r.world` -/
  after :
    ∀ (r : Core.CallResult) (fs : Store (Param.finals ps)),
      target.ctx.call target.callee target.sig xs.cells call.ss.state.world = some r →
        r.finals = fs.cells →
        ∀ (ok' : OptKont (Store scope)),
          args.writeK call.ss.store call.ss.store fs ok'.kont = some ok'.answer →
            ∃ s', CallWriteOut target args call.ss r ok' s'

/-- Core call evaluation under any prefix of temporary borrow cells whose atoms evaluate to
`args.coreVals`. This is a mix: `ss`, `result`, and `store'` are data and `stepEq` is evidence. -/
private structure InnerCallEval {scope : List Code} {ps : List Param} (target : CallTarget ps)
    (args : Args scope ps) where
  /-- the caller store and matching Core state before the call -/
  ss : StoreState scope
  /-- the Core call result -/
  result : Core.CallResult
  /-- the updated caller store after write-back -/
  store' : Store scope
  /-- evaluating `Core.Exp.call` under a prefix updates the caller cells to `store'.cells` -/
  stepEq :
    ∀ (preCells : List Val) (shift : Nat) (st' : State),
      (args.atoms shift).mapM (Core.Atom.eval target.ctx.width (preCells ++ ss.store.cells)) =
          some (args.coreVals ss.store) →
        st'.cells = preCells ++ ss.store.cells →
        st'.world = ss.state.world →
        (Core.Exp.call target.callee target.sig (args.atoms shift)).eval target.ctx st' =
          some ⟨.normal result.result, ⟨preCells ++ store'.cells, result.world, st'.steps + 1⟩⟩

/-- Preconditions for `eval_erase_borrow2`. This is proof-only evidence. -/
private structure EvalBorrow2Pre {scope : List Code} {ps : List Param} (target : CallTarget ps)
    (args : Args scope ps) (ss : StoreState scope) : Prop where
  /-- the call uses the two-exclusive-borrow layout -/
  isBorrow2 : args.isBorrow2 = true
  /-- the two exclusive borrow paths are disjoint -/
  disjoint : args.disjointOk ss.store = true
  /-- every borrow argument resolves in `ss` -/
  resolves : args.Resolves target.ctx.width ss.state ss.store

/-- Erased call evaluation for the `borrow2` case. -/
private theorem eval_erase_borrow2 {scope : List Code} {ps : List Param} (target : CallTarget ps)
    (args : Args scope ps) (inner : InnerCallEval target args)
    (pre : EvalBorrow2Pre target args inner.ss) :
    ∃ steps,
      (args.erase (.call target.callee target.sig)).eval target.ctx inner.ss.state =
        some ⟨.normal inner.result.result, ⟨inner.store'.cells, inner.result.world, steps⟩⟩ := by
  have hb' := pre.isBorrow2
  rw [isBorrow2_eq] at hb'
  have hc2 : args.countExcl2 false false = true := (and_true_pair hb').2
  have cOut :=
    countExcl2_props (width := target.ctx.width) (s := inner.ss.store) (st := inner.ss.state) args
      hc2
  have hlen2 : (args.refPaths inner.ss.store).length = 2 :=
    (refPaths_length args inner.ss.store).trans cOut.refsEq
  have hfor' := cOut.borrowsResolve pre.resolves
  generalize hbor : args.borrows = bs at hfor'
  generalize hpaths : args.refPaths inner.ss.store = rps at hfor' hlen2
  have hbp := cOut.pathsEq
  rw [hpaths] at hbp
  rcases hfor' with _ | ⟨hr1, _ | ⟨hr2, _ | _⟩⟩
  all_goals try simp_all
  rename_i ty1 p1 path1 ty2 p2 path2
  have hat :=
    atoms_eval target.ctx.width inner.ss.store
      [.ref path2, .ref path1, .agg [.ref path1, .ref path2]] args fun i hi => by
      simp only [hpaths] at hi ⊢
      rcases i with _ | _ | _
      · rfl
      · rfl
      · simp at hi
        omega
  rw [show
      ([Val.ref path2, Val.ref path1, Val.agg [Val.ref path1, Val.ref path2]]).length =
        args.refs + 1
      from by simp [cOut.refsEq]] at hat
  obtain ⟨steps, he⟩ :=
    eval_borrow2Lets target.ctx ⟨ty1, ty2, p1, p2, path1, path2⟩
      ⟨inner.ss.cellsEq, hr1, hr2, by simpa [disjointOk, hbp] using pre.disjoint⟩
      ⟨_, inner.store'.cells, inner.result.result, inner.result.world, fun st' hc hw' =>
        inner.stepEq _ _ st' hat hc hw'⟩
  refine ⟨steps, ?_⟩
  simp only [erase, pre.isBorrow2, ite_true, hbor]
  exact he

/-- Preconditions for `eval_erase_borrows`. This is proof-only evidence. -/
private structure BorrowsPre {scope : List Code} {ps : List Param} (target : CallTarget ps)
    (args : Args scope ps) (ss : StoreState scope) : Prop where
  /-- the argument list passes the static borrow check -/
  argsOk : args.ok = true
  /-- the call does not use the two-exclusive-borrow layout -/
  notBorrow2 : args.isBorrow2 = false
  /-- every borrow argument resolves in `ss` -/
  resolves : args.Resolves target.ctx.width ss.state ss.store

/-- Erased call evaluation for the non-`borrow2` case. -/
private theorem eval_erase_borrows {scope : List Code} {ps : List Param} (target : CallTarget ps)
    (args : Args scope ps) (inner : InnerCallEval target args)
    (pre : BorrowsPre target args inner.ss) :
    ∃ steps,
      (args.erase (.call target.callee target.sig)).eval target.ctx inner.ss.state =
        some ⟨.normal inner.result.result, ⟨inner.store'.cells, inner.result.world, steps⟩⟩ := by
  have hbasic := basicOk_of_ok_not_borrow2 args pre.argsOk pre.notBorrow2
  have hat :=
    atoms_eval target.ctx.width inner.ss.store
      (((args.refPaths inner.ss.store).map Val.ref).reverse) args fun i h => by
      have hlt :
        (args.refPaths inner.ss.store).length - 1 - i <
          ((args.refPaths inner.ss.store).map Val.ref).length := by
        simp
        omega
      rw [List.getElem?_reverse hlt]
      simp only [List.length_map, List.getElem?_map]
      rw [show
          (args.refPaths inner.ss.store).length - 1 -
              ((args.refPaths inner.ss.store).length - 1 - i) =
            i
          by omega,
        List.getElem?_eq_getElem h]
      rfl
  simp only [List.length_reverse, List.length_map, refPaths_length] at hat
  obtain ⟨steps, he⟩ :=
    eval_borrowLets target.ctx args.borrows (args.refPaths inner.ss.store) [] inner.ss.state
      (Resolves.borrows inner.ss 0 (.inl ⟨rfl, hbasic⟩) pre.resolves) (by simp [inner.ss.cellsEq])
      fun st' hc hw' => by
      simp only [List.append_nil] at hc ⊢
      exact
        inner.stepEq ((args.refPaths inner.ss.store).map Val.ref).reverse args.refs st' hat hc hw'
  exact ⟨steps, by simpa [erase, pre.notBorrow2] using he⟩

/-- Where the arguments pass their values to `call.ok.kont`, the Core term of a call gives back
what a Core call of those values gives back, with its final values written back as `writeK` writes
them. -/
private theorem eval_erase {scope : List Code} {ps : List Param} (target : CallTarget ps)
    (args : Args scope ps) (call : StoreKCall scope ps) (pre : CallArgsPre args call) :
    ∃ xs, CallEraseOut target args call xs := by
  obtain ⟨xs, sOut⟩ := storeK_sound target.ctx.width args call pre.storeRan
  refine ⟨xs, sOut.kontEq, fun r fs hr hfs ok' hw => ?_⟩
  obtain ⟨s', wb⟩ :=
    writeK_sound target.ctx.width args target.paramsWf pre.argsOk call.ss sOut.resolves
      (fun _ => rfl) ok' hw
  refine ⟨s', wb.kontEq, wb.frame, ?_⟩
  let inner : InnerCallEval target args :=
    ⟨call.ss, r, s', fun preCells _ st' hat hc hw' => by
      have hc' : st'.cells = preCells ++ call.ss.state.cells := by rw [hc, call.ss.cellsEq]
      have hpass :=
        passArgs args target.paramsWf
          ⟨call.ss.state, st', call.ss.store, xs, sOut.pass, fun _ _ hv =>
            (State.get_pre hc' (State.root_lt_of_get hv)).trans hv⟩
      simp only [Core.Exp.eval, hc, hat, target.sigParams, hpass, hw', hr, hfs,
        wb.writeBack st' _ hc', Option.map_some, Core.Outcome.value]⟩
  by_cases hb : args.isBorrow2 = true
  · exact eval_erase_borrow2 target args inner ⟨hb, pre.disjoint hb, sOut.resolves⟩
  · exact eval_erase_borrows target args inner ⟨pre.argsOk, Bool.eq_false_iff.mpr hb, sOut.resolves⟩

end Args

/-! ## Agreement, joins, loops, and match arms -/

/-- A Core meaning agrees with a function of the normal form over the world before a call: for
all arguments and worlds on which the function gives a result `x`, the meaning gives `read x` of
the world. The arguments are taken one by one, after the encoded values `vals` of those taken
before, so that `f.Agrees` of a function `f` that `mp def` made is this statement at `f`'s
parameters. -/
@[expose]
public def Agree (m : Core.FnMeaning) {T : Type} (read : T → World → Core.CallResult) :
    (params : List Code) → (World → Fun params (Option T)) → List Val → Prop
  | [], f, vals =>
    ∀ world : World,
      (f world : Option T).isSome = true →
        m vals world = (f world : Option T).map fun x => read x world
  | p :: ps, f, vals => ∀ x : p.lean, Agree m read ps (fun w => f w x) (vals ++ [p.val x])

/-- What a function without effects gives back: its result's encoding and those of the final
values of its exclusive reference parameters, with the world as it was. -/
@[expose]
public def outRead (result : Code) (ps : List Param) (o : Out result ps) (world : World) :
    Core.CallResult :=
  ⟨result.val o.result, o.finals.cells, world⟩

/-- The values of what an effectful call gives back, before the world. -/
@[expose]
public def OutFx.store : {cs : List Code} → OutFx cs → Store cs
  | [], _ => ()
  | _ :: _, o => (o.1, OutFx.store o.2)

/-- The world after an effectful call. -/
@[expose]
public def OutFx.world : {cs : List Code} → OutFx cs → World
  | [], w => w
  | _ :: _, o => OutFx.world o.2

/-- What an effectful function gives back: what `outRead` reads, with the world after the call. -/
@[expose]
public def fxRead (result : Code) (ps : List Param) (o : OutFx (result :: Param.finals ps))
    (_ : World) : Core.CallResult :=
  ⟨result.val (OutFx.store o).1, (OutFx.store o).2.cells, OutFx.world o⟩

/-- `OutFx.store` recovers the store from `OutFx.mk`. -/
private theorem OutFx.store_mk :
    {cs : List Code} → (s : Store cs) → (w : World) → (OutFx.mk s w).store = s
  | [], (), _ => rfl
  | _ :: _, (_, s), w => congrArg (Prod.mk _) (OutFx.store_mk s w)

/-- `OutFx.world` recovers the world from `OutFx.mk`. -/
private theorem OutFx.world_mk :
    {cs : List Code} → (s : Store cs) → (w : World) → (OutFx.mk s w).world = w
  | [], (), _ => rfl
  | _ :: _, (_, s), w => OutFx.world_mk s w

/-- Applying a curried function that satisfies `Agree` to a store `xs` yields a matching Core call
result. -/
private theorem Fun.apply_agree {m : Core.FnMeaning} {T : Type}
    {read : T → World → Core.CallResult} :
    ∀ {cs : List Code} {f : Fun cs (Option T)} {vals : List Val} (xs : Store cs),
      Agree m read cs (fun _ => f) vals →
        ∀ {x : T},
          Fun.apply f xs = some x → ∀ world, m (vals ++ xs.cells) world = some (read x world)
  | [], _, _, _, agree, _, h, world => by
    simp only [Store.cells, List.append_nil]
    simp only [Fun.apply] at h
    exact (agree world (by simp [h])).trans (by simp [h])
  | _ :: _, _, _, xs, agree, _, h, world => by
    simpa [Store.cells] using Fun.apply_agree xs.2 (agree xs.1) h world

/-- Every callee of a list agrees in an environment with its normal form. -/
@[expose]
public def CalleesAgree (env : Core.Env) : List Callee → Prop
  | [] => True
  | g :: gs =>
    Agree (env g.sym) (outRead g.result g.params) (Param.codes g.params) (fun _ => g.fn) [] ∧
      CalleesAgree env gs

/-- Any member of a list satisfying `CalleesAgree` agrees with its normal form. -/
private theorem CalleesAgree.of_mem {env : Core.Env} {callees : List Callee} {g : Callee}
    (agree : CalleesAgree env callees) :
    g ∈ callees →
      Agree (env g.sym) (outRead g.result g.params) (Param.codes g.params) (fun _ => g.fn) []
  | .head _ => agree.1
  | .tail _ h => of_mem agree.2 h

/-- A Core meaning agrees with a function of the normal form over arguments that fit their types,
and every result and final value it produces fits its type. -/
@[expose]
public def AgreeFits (width : Width) (m : Core.FnMeaning) {T : Type} (fits : T → Prop)
    (read : T → World → Core.CallResult) :
    (params : List Code) → (World → Fun params (Option T)) → List Val → Prop
  | [], f, vals =>
    ∀ world : World,
      (f world : Option T).isSome = true →
        m vals world = (f world : Option T).map (fun x => read x world) ∧
          ∀ x, f world = some x → fits x
  | p :: ps, f, vals =>
    ∀ x : p.lean,
      ValFits width p x → AgreeFits width m fits read ps (fun w => f w x) (vals ++ [p.val x])

/-- Applying a curried function that satisfies `AgreeFits` to a fitting store `xs` yields a
matching Core call result and a fitting output. -/
private theorem Fun.apply_agreeFits {width : Width} {m : Core.FnMeaning} {T : Type}
    {fits : T → Prop} {read : T → World → Core.CallResult} :
    ∀ {cs : List Code} {f : Fun cs (Option T)} {vals : List Val} (xs : Store cs),
      StoreFits width xs →
        AgreeFits width m fits read cs (fun _ => f) vals →
        ∀ {x : T},
          Fun.apply f xs = some x →
            ∀ world, m (vals ++ xs.cells) world = some (read x world) ∧ fits x
  | [], _, _, _, _, agree, _, h, world => by
    simp only [Store.cells, List.append_nil]
    simp only [Fun.apply] at h
    obtain ⟨hm, hf⟩ := agree world (by simp [h])
    exact ⟨hm.trans (by simp [h]), hf _ h⟩
  | _ :: _, _, _, xs, hxs, agree, _, h, world => by
    simpa [Store.cells] using Fun.apply_agreeFits xs.2 hxs.2 (agree xs.1 hxs.1) h world

/-- Every callee of a list agrees in an environment with its normal form and preserves
`ValFits` and `StoreFits`. -/
@[expose]
public def CalleesAgreeFits (width : Width) (env : Core.Env) : List Callee → Prop
  | [] => True
  | g :: gs =>
    AgreeFits width (env g.sym)
        (fun o => ValFits width g.result o.result ∧ StoreFits width o.finals)
        (outRead g.result g.params) (Param.codes g.params) (fun _ => g.fn) [] ∧
      CalleesAgreeFits width env gs

/-- Any member of a list satisfying `CalleesAgreeFits` agrees with its normal form and preserves
width-fitting. -/
private theorem CalleesAgreeFits.of_mem {width : Width} {env : Core.Env} {callees : List Callee}
    {g : Callee} (agree : CalleesAgreeFits width env callees) :
    g ∈ callees →
      AgreeFits width (env g.sym)
        (fun o => ValFits width g.result o.result ∧ StoreFits width o.finals)
        (outRead g.result g.params) (Param.codes g.params) (fun _ => g.fn) []
  | .head _ => agree.1
  | .tail _ h => of_mem agree.2 h

/-- A context whose calls return values admitted by the callee's signature when given admitted
arguments. -/
@[expose]
public def CtxFits (ctx : Ctx) : Prop :=
  ∀ callee sig args world r,
    sig.admitsArgs ctx.width args = true →
      ctx.call callee sig args world = some r → sig.admitsResult ctx.width args r = true

/-- Four post-join continuations packaged for `afterJoin` lemmas. This is data. -/
private structure JoinExit (result c : Code) (A : Type) where
  /-- continuation for `return` -/
  ret : result.lean → Option A
  /-- continuation for `break` -/
  brk : Option A
  /-- continuation for `continue` -/
  cont : Option A
  /-- continuation for normal completion -/
  next : c.lean → Option A

/-- `afterJoin` on a normal `joinNext` value invokes `exit.next`. -/
private theorem afterJoin_next {result c : Code} {A : Type} (returns leaves : Bool) (x : c.lean)
    (exit : JoinExit result c A) :
    afterJoin returns leaves (joinNext returns leaves x) exit.ret exit.brk exit.cont exit.next =
      exit.next x := by
  cases leaves <;> cases returns <;> rfl

/-- The store with the variables' values replaced by those of a tuple. -/
private def Vars.restore {scope cs : List Code} :
    Vars scope cs → Store cs → Store scope → Store scope
  | .nil, _, s => s
  | .cons _ v rest, p, s => rest.restore p.2 (v.set s p.1)

/-- `Vars.unpick` evaluates to `k` applied to `vars.restore p s`. -/
private theorem Vars.unpick_eq {scope cs : List Code} {A : Type} (vars : Vars scope cs)
    (p : Store cs) (s : Store scope) (k : Store scope → Option A) :
    vars.unpick p s k = k (vars.restore p s) := by
  induction vars generalizing s <;> simp [Vars.unpick, Vars.restore, *]

/-- Converting a store to a tuple and back returns the original store. -/
private theorem Tuple.toStore_ofStore : {cs : List Code} → (s : Store cs) → toStore (ofStore s) = s
  | [], () => rfl
  | [_], (_, ()) => rfl
  | _ :: _ :: _, (_, s) => congrArg (Prod.mk _) (Tuple.toStore_ofStore s)

namespace Carried

/-- Reading the value component of `Carried.mk w x` returns `x`. -/
@[simp]
private theorem val_mk {T : Type} {world : Bool} (w : World) (x : T) :
    (mk w x : Carried world T).val = x := by cases world <;> rfl

/-- Reading the world component of `Carried.mk w' x` returns `w'` when the world is carried or
unchanged. -/
private theorem world_mk {T : Type} {world : Bool} {w w' : World} (x : T)
    (h : world = true ∨ w' = w) : (mk w' x : Carried world T).world w = w' := by
  cases world
  · exact (h.resolve_left Bool.false_ne_true).symm
  · rfl

/-- When `world` is `false`, `Carried.world` always returns the fallback world `w`. -/
private theorem world_of_false {T : Type} {world : Bool} (h : world = false) (p : Carried world T)
    (w : World) : p.world w = w := by
  subst h
  rfl

end Carried

/-- `joinThen` unfolds to `Option.bind` extracting the carried world and value. -/
private theorem joinThen_eq {T B : Type} (world : Bool) (w : World) (x : Option (Carried world T))
    (k : World → T → Option B) : joinThen world w x k = bind x fun p => k (p.world w) p.val := by
  cases world <;> rfl

/-- `Vars.restore` leaves every cell outside `vars.idxs` unchanged. -/
private theorem Vars.restore_other {scope cs : List Code} (vars : Vars scope cs) {i : Nat}
    (hi : i ∉ vars.idxs) :
    ∀ (p : Store cs) (s : Store scope), (vars.restore p s).cells[i]? = s.cells[i]? := by
  induction vars with
  | nil =>
    intro _ _
    rfl
  | cons _ _ _ ih =>
    intro p s
    simp only [Vars.idxs, List.mem_cons, not_or] at hi
    rw [Vars.restore, ih hi.2, Var.set_cells, List.getElem?_set_ne (Ne.symm hi.1)]

/-- Restoring `vars.pick s'` into `s` matches `s'.cells` when `s'` agrees with `s` outside
`vars.idxs`. -/
private theorem Vars.restore_pick {scope cs : List Code} (vars : Vars scope cs) {s' : Store scope} :
    ∀ (s : Store scope),
      (∀ i, i ∉ vars.idxs → s'.cells[i]? = s.cells[i]?) →
        (vars.restore (vars.pick s') s).cells = s'.cells := by
  induction vars with
  | nil =>
    intro _ same
    exact List.ext_getElem? fun i => (same i (by simp [Vars.idxs])).symm
  | cons _ v _ ih =>
    intro s same
    apply ih
    intro i hi
    rw [Var.set_cells, List.getElem?_set]
    by_cases hv : v.idx = i
    · subst hv
      rw [Var.getElem_cells v s']
      simp [Store.length_cells, Var.idx_lt, Vars.pick]
    · simp only [hv, ite_false]
      exact same i (by simp [Vars.idxs, hi, Ne.symm hv])

/-- Restoring a picked tuple into `s` recovers `s'.cells` when `vars` covers `keeps` and `s'`
preserves all kept variables. -/
private theorem Vars.restore_tuple {scope cs : List Code} (vars : Vars scope cs)
    {keeps : Nat → Bool} (covers : vars.covers keeps = true) {s s' : Store scope}
    (frame : ∀ i, i ∉ vars.idxs → keeps i = true → s'.cells[i]? = s.cells[i]?) :
    (vars.restore (Tuple.toStore (Tuple.ofStore (vars.pick s'))) s).cells = s'.cells := by
  rw [Tuple.toStore_ofStore]
  refine vars.restore_pick s fun i hi => ?_
  by_cases hlt : i < scope.length
  · exact frame i hi (by simpa [hi] using List.all_eq_true.mp covers i (List.mem_range.mpr hlt))
  · simp [Store.length_cells, Nat.le_of_not_lt hlt]

/-- How a Core state holds the carried state of a loop that carries `vars` from the store `s` and
the world, or keeps the world `w` when it does not carry it. -/
private def Vars.frame {scope cs : List Code} (vars : Vars scope cs) (world : Bool)
    (s : Store scope) (w : World) : Loop.Frame (Carried world (Tuple cs)) :=
  ⟨fun p => (vars.restore (Tuple.toStore p.val) s).cells, fun p => p.world w⟩

/-- Two post-loop continuations packaged for `afterLoop` lemmas. This is data. -/
private structure LoopExit (result : Code) (A : Type) where
  /-- continuation for an early return from the loop -/
  ret : result.lean → Option A
  /-- continuation for normal loop termination -/
  next : Option A

/-- `afterLoop` on `none` invokes `exit.next`. -/
private theorem afterLoop_none {result : Code} {A : Type} (returns : Bool)
    (exit : LoopExit result A) : afterLoop returns none exit.ret exit.next = exit.next := by
  cases returns <;> rfl

/-- `afterLoop` on `some v` with `returns = true` invokes `exit.ret` on the cast return value. -/
private theorem afterLoop_true {result : Code} {A : Type} {returns : Bool} (hret : returns = true)
    (v : (retCode returns result).lean) (exit : LoopExit result A) :
    afterLoop returns (some v) exit.ret exit.next =
      exit.ret (cast (by simp [retCode, hret]) v) := by
  subst hret
  rfl

/-- Casting a `retCode true result` value to `result.lean` preserves its Core encoding. -/
private theorem retCode_val_cast {result : Code} {b : Bool} (hb : b = true)
    (v : (retCode b result).lean) :
    (retCode b result).val v = result.val (cast (by simp [retCode, hb]) v) := by
  subst hb
  rfl

/-- Evidence from `retStep returns x carried = some step` that `returns` is `true` and `step` is
`.ret retVal carried` for a value `retVal` encoding `x`. This is proof-only evidence. -/
private structure RetStepOut {result : Code} {β : Type} {returns : Bool} (x : result.lean)
    (carried : β) (step : Loop.Step (retCode returns result).lean β) (isRet : returns = true)
    (retVal : (retCode returns result).lean) : Prop where
  /-- `step` equals `.ret retVal carried` -/
  stepEq : step = .ret retVal carried
  /-- `retVal` has the same Core encoding as `x` -/
  valEq : (retCode returns result).val retVal = result.val x
  /-- casting `retVal` to `result.lean` recovers `x` -/
  castEq : cast (by simp [retCode, isRet]) retVal = x

/-- A successful `retStep` implies `returns = true` and yields the returned value matching `x`. -/
private theorem retStep_some_eq {result : Code} {β : Type} :
    ∀ {returns : Bool} {x : result.lean} {b : β} {step : Loop.Step (retCode returns result).lean β},
      retStep returns x b = some step →
        ∃ (hret : returns = true) (y : (retCode returns result).lean), RetStepOut x b step hret y
  | false, _, _, _, h => by cases h
  | true, x, _, _, h => ⟨rfl, x, (Option.some.inj h).symm, rfl, rfl⟩

/-- A scalar counter's `toNat` agrees with `Core.Scalar.nat`. -/
private theorem counter_toNat (s : Core.Scalar) (x : s.code.lean) :
    @Scalar.toNat _ s.counter.toScalar x = s.nat x := by cases s <;> rfl

/-- Evaluating arm `n` of `padArms n (.cons a rest)` evaluates `a`. -/
private theorem evalArm_pad (ctx : Ctx) (a : Core.Exp) (rest : Core.ExpList) (st : State) :
    ∀ n, (padArms n (.cons a rest)).evalArm ctx n st = a.eval ctx st
  | 0 => by simp [padArms, Core.ExpList.evalArm]
  | n + 1 => by simp [padArms, Core.ExpList.evalArm, evalArm_pad ctx a rest st n]

/-- Evaluating arm `t ≠ n` of `padArms n (.cons a rest)` skips `a` and evaluates
`padArms (n + 1) rest`. -/
private theorem evalArm_pad_ne (ctx : Ctx) (a : Core.Exp) (rest : Core.ExpList) (st : State) :
    ∀ {t : Nat} (n : Nat),
      t ≠ n → (padArms n (.cons a rest)).evalArm ctx t st = (padArms (n + 1) rest).evalArm ctx t st
  | 0, 0, h => absurd rfl h
  | _ + 1, 0, _ | 0, _ + 1, _ => by simp [padArms, Core.ExpList.evalArm]
  | _ + 1, n + 1, h => by
    simp only [padArms, Core.ExpList.evalArm]
    exact evalArm_pad_ne ctx a rest st n (by omega)

/-- Dropping `n` leading arms cancels `padArms n`. -/
private theorem dropArms_pad (arms : Core.ExpList) : ∀ n, dropArms n (padArms n arms) = arms
  | 0 => rfl
  | n + 1 => dropArms_pad arms n

/-- `bindName` reduces directly to applying the continuation `k` to `x`. -/
private theorem bindName_eq {α β : Type} (name : Option String) (x : α) (k : α → β) :
    bindName name x k = k x := by cases name <;> rfl

/-- A boolean-guarded continuation that succeeds guarantees the guard holds whenever `cond` is
`true`, and the inner continuation succeeds with the same answer. -/
private theorem bool_guard_some {A : Type} {cond guard : Bool} {k : Option A} {a : A}
    (h : Bool.casesOn cond k (if guard then k else throw ()) = some a) :
    (cond = true → guard = true) ∧ k = some a := by
  cases cond
  · exact ⟨nofun, h⟩
  · dsimp only at h
    split at h
    · exact ⟨fun _ => ‹_›, h⟩
    · cases h

/-! ## Soundness of `Exp.den` against `Core.Exp.eval` -/

/-- The setting of a run of a body: the context Core terms are evaluated in, and the evidence
that each callee agrees there with its normal form. This is a mix: `ctx` is data and `agree` is
evidence. -/
public structure Setting (callees : List Callee) where
  /-- the width, the environment of meanings and the oracle -/
  ctx : Ctx
  /-- each callee's meaning agrees with its normal form -/
  agree : CalleesAgree ctx.env callees

/-- Callees, return code, variable scope, and evaluation setting for expression soundness. This is
a mix: `callees`, `result`, `scope`, and `setting.ctx` are data and `setting.agree` is evidence. -/
private structure SoundEnv where
  /-- the functions the body may call -/
  callees : List Callee
  /-- the function's return code -/
  result : Code
  /-- the current variable scope -/
  scope : List Code
  /-- the evaluation context and callee agreement evidence -/
  setting : Setting callees

/-- Result code, scope, value code, answer type, input store, continuations, and answer of a
completed term denotation. This is data. -/
private structure Ran where
  /-- the enclosing function's return code -/
  result : Code
  /-- the current variable scope -/
  scope : List Code
  /-- the expression's value code -/
  valCode : Code
  /-- the continuation's answer type -/
  answerTy : Type
  /-- the input store for the run -/
  store : Store scope
  /-- the continuations receiving the run's outcome -/
  kont : Kont result scope valCode answerTy
  /-- the answer produced by the denotation -/
  answer : answerTy

/-- Replacement `next` branch for `Ran.withNext`. This is data. -/
private structure NextKont (run : Ran) where
  /-- the value code accepted by the replacement continuation -/
  valCode : Code
  /-- the replacement `next` continuation -/
  next : Store run.scope → World → valCode.lean → Option run.answerTy

/-- Replaces the store of a `Ran` while keeping its continuations and answer. -/
private abbrev Ran.withStore (run : Ran) (s : Store run.scope) : Ran :=
  { run with store := s }

/-- Replaces the `next` continuation of a `Ran` while preserving its abrupt branches. -/
private abbrev Ran.withNext (run : Ran) (nk : NextKont run) : Ran :=
  ⟨run.result, run.scope, nk.valCode, run.answerTy, run.store, run.kont.withNext nk.next,
    run.answer⟩

/-- Lifts a `Ran` under one newly bound variable `x`. -/
private abbrev Ran.under (run : Ran) {d : Code} (x : d.lean) : Ran :=
  ⟨run.result, d :: run.scope, run.valCode, run.answerTy, (x, run.store), run.kont.under,
    run.answer⟩

/-- A continuation `k` accepts Core signal `sig` at store `s` and world `w` and produces `a`. -/
private def Kont.Takes {result c : Code} {scope : List Code} {A : Type} (k : Kont result scope c A)
    (s : Store scope) (w : World) : Signal → A → Prop
  | .normal v, a => ∃ x, v = c.val x ∧ k.next s w x = some a
  | .ret v, a => ∃ x, v = result.val x ∧ k.ret s w x = some a
  | .brk, a => k.brk s w = some a
  | .cont, a => k.cont s w = some a

/-- Evidence that a Core outcome `out` matches a typed store `store'` preserving `keeps` and
feeding `run.kont` to `run.answer`. This is proof-only evidence. -/
private structure ReachesOut (run : Ran) (keeps : Nat → Bool) (out : Outcome)
    (store' : Store run.scope) : Prop where
  /-- the Core outcome state holds `store'.cells` -/
  cellsEq : out.state.cells = store'.cells
  /-- every variable preserved by `keeps` retains its value from `run.store` -/
  frame : ∀ i, keeps i = true → store'.cells[i]? = run.store.cells[i]?
  /-- the continuation accepts `store'`, the output world, and the signal -/
  takes : run.kont.Takes store' out.state.world out.signal run.answer

/-- Core outcome `out` reaches `run.answer` while preserving all variables in `keeps`. -/
private def Ran.Reaches (run : Ran) (keeps : Nat → Bool) (out : Outcome) : Prop :=
  ∃ s : Store run.scope, ReachesOut run keeps out s

/-- Reaching `run.answer` from an intermediate store `s1` extends to `run` over variables kept by
both stages. -/
private theorem Ran.Reaches.from {run : Ran} {s1 : Store run.scope} {keeps1 keeps2 : Nat → Bool}
    {out : Outcome} (reach : (run.withStore s1).Reaches keeps2 out)
    (frame : ∀ i, keeps1 i = true → s1.cells[i]? = run.store.cells[i]?) :
    run.Reaches (fun i => keeps1 i && keeps2 i) out := by
  obtain ⟨s, rOut⟩ := reach
  refine ⟨s, rOut.cellsEq, fun i hi => ?_, rOut.takes⟩
  obtain ⟨h1, h2⟩ := and_true_pair hi
  exact (rOut.frame i h2).trans (frame i h1)

/-- `Ran.Reaches` is contravariant in the set of preserved variables. -/
private theorem Ran.Reaches.mono {run : Ran} {keeps fewer : Nat → Bool} {out : Outcome}
    (reach : run.Reaches keeps out) (sub : ∀ i, fewer i = true → keeps i = true) :
    run.Reaches fewer out := by
  obtain ⟨s, rOut⟩ := reach
  exact ⟨s, rOut.cellsEq, fun i hi => rOut.frame i (sub i hi), rOut.takes⟩

/-- An abrupt outcome reaching `run.withNext nk` reaches `run` directly because `ret`, `brk`, and
`cont` are unchanged by `withNext`. -/
private theorem Ran.Reaches.abrupt {run : Ran} {nk : NextKont run} {keeps : Nat → Bool}
    {out : Outcome} (reach : (run.withNext nk).Reaches keeps out)
    (abrupt : ∀ v, out.signal ≠ .normal v) : run.Reaches keeps out := by
  obtain ⟨s, rOut⟩ := reach
  refine ⟨s, rOut.cellsEq, rOut.frame, ?_⟩
  rcases out with ⟨sig, st⟩
  cases sig
  · exact absurd rfl (abrupt _)
  all_goals exact rOut.takes

/-- Popping an inner binding turns `Reaches` under `run.under x` into `Reaches` for the outer
scope. -/
private theorem Ran.Reaches.pop {run : Ran} {d : Code} {x : d.lean} {keeps : Nat → Bool}
    {out : Outcome} (reach : (run.under x).Reaches keeps out) :
    run.Reaches (fun i => keeps (i + 1)) out.pop := by
  obtain ⟨s, rOut⟩ := reach
  refine
    ⟨s.2, by simp [Outcome.pop, State.pop, rOut.cellsEq, Store.cells], fun _ hi => by
      simpa [Store.cells] using rOut.frame _ hi, ?_⟩
  obtain ⟨sig, _⟩ := out
  cases sig <;> exact rOut.takes

/-- Outcome of evaluating an erased Core expression soundly against `run`. This is proof-only
evidence. -/
private structure EvalSoundOut (ctx : Ctx) (ce : Core.Exp) (hasFx : Bool) (keeps : Nat → Bool)
    (run : Ran) (st : State) (out : Outcome) : Prop where
  /-- evaluating the erased Core expression produces `out` -/
  evalEq : ce.eval ctx st = some out
  /-- when `hasFx` is `false`, the output world equals `st.world` -/
  worldEq : hasFx = false → out.state.world = st.world
  /-- `out` reaches `run.answer` and preserves `keeps` -/
  reaches : run.Reaches keeps out

/-- Evidence for a pure value-producing Core step matching `run.kont.next`. This is a mix: `val`
is data and the remaining fields are evidence. -/
private structure ValStep (ctx : Ctx) (ce : Core.Exp) (run : Ran) (st : State) where
  /-- the Lean value produced by the step -/
  val : run.valCode.lean
  /-- `st` holds `run.store.cells` -/
  cellsEq : st.cells = run.store.cells
  /-- evaluating `ce` ticks `st` and yields `run.valCode.val val` -/
  evalEq : ce.eval ctx st = some (.value (run.valCode.val val) st.tick)
  /-- `run.kont.next` succeeds on `val` -/
  kontEq : run.kont.next run.store st.world val = some run.answer

/-- A single pure value step satisfies `EvalSoundOut` with `hasFx = false` and all variables
kept. -/
private theorem sound_val {ctx : Ctx} {ce : Core.Exp} {run : Ran} {st : State}
    (step : ValStep ctx ce run st) : ∃ out, EvalSoundOut ctx ce false (fun _ => true) run st out :=
  ⟨.value (run.valCode.val step.val) st.tick, step.evalEq, fun _ => rfl, run.store, step.cellsEq,
    fun _ _ => rfl, step.val, rfl, step.kontEq⟩

/-- Input store, continuations, answer, and matching Core state for a soundness run of an
expression of code `c` in `env`. This is a mix: `answerTy`, `store`, `kont`, `answer`, and `state`
are data and `cellsEq` is evidence. -/
private structure SoundRun (env : SoundEnv) (c : Code) where
  /-- the continuation's answer type -/
  answerTy : Type
  /-- the input store -/
  store : Store env.scope
  /-- the continuations receiving the run's outcome -/
  kont : Kont env.result env.scope c answerTy
  /-- the answer produced by `Exp.den` -/
  answer : answerTy
  /-- the Core state matching `store` -/
  state : State
  /-- `state` holds `store.cells` -/
  cellsEq : state.cells = store.cells

/-- Projects a `SoundRun` to its underlying `Ran`. -/
private abbrev SoundRun.toRan {env : SoundEnv} {c : Code} (sr : SoundRun env c) : Ran :=
  ⟨env.result, env.scope, c, sr.answerTy, sr.store, sr.kont, sr.answer⟩

/-- Projects a `SoundRun` to its underlying `StoreState`. -/
private abbrev SoundRun.ss {env : SoundEnv} {c : Code} (sr : SoundRun env c) :
    StoreState env.scope :=
  ⟨sr.store, sr.state, sr.cellsEq⟩

/-- Soundness statement for a typed term `t` in `env`. -/
private def SoundAt (env : SoundEnv) {c : Code} (t : Exp env.callees env.result env.scope c) :
    Prop :=
  t.ok = true →
    ∀ (run : SoundRun env c),
      t.den env.setting.ctx run.store run.state.world run.kont = some run.answer →
        ∃ out, EvalSoundOut env.setting.ctx t.erase t.fx t.keeps run.toRan run.state out

/-- A typed expression paired with its `SoundAt` induction hypothesis in `env`. This is a mix:
`exp` is data and `sound` is evidence. -/
private structure SoundExp (env : SoundEnv) (c : Code) where
  /-- the typed expression -/
  exp : Exp env.callees env.result env.scope c
  /-- the soundness proof for `exp` -/
  sound : SoundAt env exp

/-- Inputs for `sound_sliceOf`. This is a mix: `elem`, `len`, `path`, `exclusive`, `base`, `lo`,
and `hi` are data and `located` is evidence. -/
private structure SliceOfSpec (scope : List Code) where
  /-- the element code of the source array -/
  elem : Code
  /-- the length of the source array -/
  len : Nat
  /-- the static Core path of `base` -/
  path : Core.Path
  /-- whether the slice is exclusive -/
  exclusive : Bool
  /-- the array place being sliced -/
  base : Place scope (Code.arr elem len)
  /-- evidence that `base` resolves statically to `path` -/
  located : (base.static && base.staticPath == path) = true
  /-- the inclusive lower slice index -/
  lo : Atom scope (Core.Scalar.code .usize)
  /-- the exclusive upper slice index -/
  hi : Atom scope (Core.Scalar.code .usize)

/-- Soundness of `Exp.sliceOf`. -/
private theorem sound_sliceOf (env : SoundEnv) (spec : SliceOfSpec env.scope) :
    SoundAt env (.sliceOf spec.exclusive spec.base spec.located spec.lo spec.hi) := by
  intro _ run h
  obtain ⟨x, gOut⟩ :=
    spec.base.getK_sound env.setting.ctx.width
      ⟨run.ss,
        ⟨_, fun _ =>
          bind (Op.span (spec.lo.den run.store) (spec.hi.den run.store) spec.len)
            (run.kont.next run.store run.state.world),
          run.answer⟩⟩
      h
  have hspan := gOut.kontEq
  simp only [Op.span] at hspan
  obtain ⟨v, hv, hk⟩ := Option.bind_eq_some_iff.mp hspan
  obtain ⟨hle, rfl⟩ := ite_throw_eq_some hv
  obtain ⟨hs1, hs2⟩ := and_true_pair spec.located
  have hs :=
    spec.base.resolve_static env.setting.ctx.width hs1
      ⟨[], run.store, run.state, by simpa using run.cellsEq⟩
  simp only [List.length_nil, shiftPlace_zero, beq_iff_eq.mp hs2] at hs
  have hpath : spec.base.path run.store = spec.path := Option.some.inj (gOut.resolved.symm.trans hs)
  have hr := gOut.resolved
  have hg := gOut.got
  rw [hpath] at hr hg
  rw [arr_val] at hg
  have hlo :
    spec.lo.erase.evalScalar env.setting.ctx.width run.state.cells .usize =
      some (Core.Scalar.nat .usize (spec.lo.den run.store)) := by
    rw [run.cellsEq]
    exact spec.lo.evalScalar_erase env.setting.ctx.width run.store
  have hhi :
    spec.hi.erase.evalScalar env.setting.ctx.width run.state.cells .usize =
      some (Core.Scalar.nat .usize (spec.hi.den run.store)) := by
    rw [run.cellsEq]
    exact spec.hi.evalScalar_erase env.setting.ctx.width run.store
  have hlen : (Vector.toList x).length = spec.len := Vector.length_toList
  exact
    sound_val
      ⟨Span.mk (spec.lo.den run.store) (spec.hi.den run.store - spec.lo.den run.store), run.cellsEq,
        by
        simp only [Exp.erase, Core.Exp.eval, hr, hlo, hhi, hg, Core.Scalar.nat, List.length_map,
          hlen, hle, and_self, ite_true]
        rfl, hk⟩

/-- Inclusive lower and exclusive upper `usize` atom bounds for slicing a span. This is data. -/
private structure SpanBounds (scope : List Code) where
  /-- the inclusive lower slice index -/
  lo : Atom scope (Core.Scalar.code .usize)
  /-- the exclusive upper slice index -/
  hi : Atom scope (Core.Scalar.code .usize)

/-- Soundness of `Exp.subspan`. -/
private theorem sound_subspan (env : SoundEnv) {spec : SpanSpec} (exclusive : Bool)
    (sv : Var env.scope spec.code) (bounds : SpanBounds env.scope) :
    SoundAt env (.subspan exclusive sv bounds.lo bounds.hi) := by
  intro _ run h
  simp only [Exp.den, Op.subspan] at h
  obtain ⟨v, hv, hk⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hle, rfl⟩ := ite_throw_eq_some hv
  obtain ⟨hlt, hg⟩ := var_at_cells sv run.ss
  rw [span_val] at hg
  have hlo :
    bounds.lo.erase.evalScalar env.setting.ctx.width run.state.cells .usize =
      some (Core.Scalar.nat .usize (bounds.lo.den run.store)) := by
    rw [run.cellsEq]
    exact bounds.lo.evalScalar_erase env.setting.ctx.width run.store
  have hhi :
    bounds.hi.erase.evalScalar env.setting.ctx.width run.state.cells .usize =
      some (Core.Scalar.nat .usize (bounds.hi.den run.store)) := by
    rw [run.cellsEq]
    exact bounds.hi.evalScalar_erase env.setting.ctx.width run.store
  exact
    sound_val
      ⟨Span.mk ((sv.get run.store).start + bounds.lo.den run.store)
          (bounds.hi.den run.store - bounds.lo.den run.store),
        run.cellsEq, by
        simp only [Exp.erase, Core.Exp.eval, resolve_var _ run.state hlt, hlo, hhi, hg,
          Core.Scalar.nat, hle]
        rfl, hk⟩

/-- Soundness of `Exp.call`. -/
private theorem sound_call (env : SoundEnv) (g : Callee) (mem : g ∈ env.callees)
    (args : Args env.scope g.params) : SoundAt env (.call g mem args) := by
  intro hok run h
  unfold Exp.den Args.withDisjoint at h
  obtain ⟨hdisj, h⟩ := bool_guard_some h
  let target : Args.CallTarget g.params := ⟨env.setting.ctx, .fn g.sym, g.sig, rfl, g.paramsWf⟩
  obtain ⟨xs, eOut⟩ :=
    args.eval_erase target
      ⟨run.ss,
        ⟨_, fun xs =>
          bind (Fun.apply g.fn xs) fun r =>
            args.writeK run.store run.store r.finals fun s' =>
              run.kont.next s' run.state.world r.result,
          run.answer⟩⟩
      ⟨hok, hdisj, h⟩
  obtain ⟨out, hout, hw⟩ := Option.bind_eq_some_iff.mp eOut.kontEq
  have hm :
    env.setting.ctx.env g.sym xs.cells run.state.world =
      some (outRead g.result g.params out run.state.world) := by
    have h0 := Fun.apply_agree xs (env.setting.agree.of_mem mem) hout run.state.world
    simpa [List.nil_append] using h0
  obtain ⟨s', wOut⟩ :=
    eOut.after _ out.finals hm rfl
      ⟨_, fun s' => run.kont.next s' run.state.world out.result, run.answer⟩ hw
  obtain ⟨steps, heval⟩ := wOut.evalEq
  exact ⟨_, heval, fun _ => rfl, s', rfl, wOut.frame, out.result, rfl, wOut.kontEq⟩

/-- Soundness of `Exp.callFx`. -/
private theorem sound_callFx (env : SoundEnv) (g : FxCallee) (args : Args env.scope g.params) :
    SoundAt env (.callFx g args) := by
  intro hok run h
  unfold Exp.den Args.withDisjoint at h
  obtain ⟨hdisj, h⟩ := bool_guard_some h
  let target : Args.CallTarget g.params :=
    ⟨env.setting.ctx, g.callee, g.sig, g.sigParams, g.paramsWf⟩
  obtain ⟨xs, eOut⟩ :=
    args.eval_erase target
      ⟨run.ss,
        ⟨_, fun xs =>
          bind
            (Effect.call env.setting.ctx g.callee g.sig xs.cells run.state.world
              fun (b : Out g.result g.params) => (g.result.val b.result, b.finals.cells))
            fun r =>
            args.writeK run.store run.store r.1.finals fun s' => run.kont.next s' r.2 r.1.result,
          run.answer⟩⟩
      ⟨hok, hdisj, h⟩
  obtain ⟨r, hr, hw⟩ := Option.bind_eq_some_iff.mp eOut.kontEq
  obtain ⟨s', wOut⟩ :=
    eOut.after _ r.1.finals (Effect.call_some hr) rfl
      ⟨_, fun s' => run.kont.next s' r.2 r.1.result, run.answer⟩ hw
  obtain ⟨steps, heval⟩ := wOut.evalEq
  exact ⟨_, heval, nofun, s', rfl, wOut.frame, r.1.result, rfl, wOut.kontEq⟩

/-- Soundness of `Exp.letIn`. -/
private theorem sound_letIn (env : SoundEnv) {c d : Code} (name : Option String)
    (bound : SoundExp env c) (body : SoundExp { env with scope := c :: env.scope } d) :
    SoundAt env (.letIn name bound.exp body.exp) := by
  intro hok run h
  obtain ⟨hok1, hok2⟩ := and_true_pair hok
  let nk : NextKont run.toRan :=
    ⟨c, fun s' w' x =>
      bindName name x fun v => body.exp.den env.setting.ctx (v, s') w' run.kont.under⟩
  obtain ⟨out1, ev1⟩ :=
    bound.sound hok1
      ⟨run.answerTy, run.store, run.kont.withNext nk.next, run.answer, run.state.tick, run.cellsEq⟩
      h
  rcases out1 with ⟨sig, st1⟩
  cases sig
  case normal =>
    obtain ⟨s1, r1⟩ := ev1.reaches
    obtain ⟨x, rfl, hk⟩ := r1.takes
    dsimp only [Kont.withNext, nk] at hk
    rw [bindName_eq] at hk
    have hst1 : st1.cells = s1.cells := r1.cellsEq
    obtain ⟨out2, ev2⟩ :=
      body.sound hok2
        ⟨run.answerTy, (x, s1), run.kont.under, run.answer, st1.push (c.val x), by
          simp only [State.push, hst1, Store.cells]⟩
        hk
    have hev1 :
      bound.exp.erase.eval env.setting.ctx run.state.tick = some ⟨.normal (c.val x), st1⟩ :=
      ev1.evalEq
    have hev2 : body.exp.erase.eval env.setting.ctx (st1.push (c.val x)) = some out2 := ev2.evalEq
    refine
      ⟨out2.pop, by simp only [Exp.erase, Core.Exp.eval, hev1, hev2, Option.map_some], fun hf => ?_,
        (ev2.reaches.pop (run := run.toRan.withStore s1) (x := x)).from r1.frame⟩
    obtain ⟨hb, hbo⟩ := or_false_pair hf
    exact (ev2.worldEq hbo).trans (ev1.worldEq hb)
  all_goals
    exact
      ⟨_, by simp only [Exp.erase, Core.Exp.eval, ev1.evalEq], fun hf =>
        ev1.worldEq (or_false_pair hf).1,
        (ev1.reaches.abrupt (nk := nk) (by simp)).mono fun _ hi => (and_true_pair hi).1⟩

/-- Soundness of `Exp.assign`. -/
private theorem sound_assign (env : SoundEnv) {c : Code} (p : Place env.scope c)
    (rhs : SoundExp env c) : SoundAt env (.assign p rhs.exp) := by
  intro hok run h
  let nk : NextKont run.toRan := ⟨c, fun s' w' x => p.setK s' x fun s'' => run.kont.next s'' w' ()⟩
  obtain ⟨out1, ev1⟩ :=
    rhs.sound hok
      ⟨run.answerTy, run.store, run.kont.withNext nk.next, run.answer, run.state.tick, run.cellsEq⟩
      h
  rcases out1 with ⟨sig, st1⟩
  cases sig
  case normal =>
    obtain ⟨s1, r1⟩ := ev1.reaches
    obtain ⟨x, rfl, hk⟩ := r1.takes
    obtain ⟨s2, sOut⟩ :=
      p.setK_sound env.setting.ctx.width
        ⟨⟨s1, st1, r1.cellsEq⟩, x, ⟨_, fun s'' => run.kont.next s'' st1.world (), run.answer⟩⟩ hk
    refine
      ⟨.value .unit { st1 with cells := s2.cells }, by
        simp only [Exp.erase, Core.Exp.eval, ev1.evalEq, sOut.resolved, sOut.updated,
          Option.map_some, Outcome.value],
        ev1.worldEq, s2, rfl, fun i hi => ?_, (), rfl, sOut.kontEq⟩
    obtain ⟨hpi, hri⟩ := and_true_pair hi
    rw [sOut.frame i (Ne.symm (bne_iff_ne.mp hpi)), r1.frame i hri]
  all_goals
    exact
      ⟨_, by simp only [Exp.erase, Core.Exp.eval, ev1.evalEq], ev1.worldEq,
        (ev1.reaches.abrupt (nk := nk) (by simp)).mono fun _ hi => (and_true_pair hi).2⟩

/-- Soundness of `Exp.seq`. -/
private theorem sound_seq (env : SoundEnv) {c d : Code} (first : SoundExp env c)
    (second : SoundExp env d) : SoundAt env (.seq first.exp second.exp) := by
  intro hok run h
  obtain ⟨hok1, hok2⟩ := and_true_pair hok
  let nk : NextKont run.toRan := ⟨c, fun s' w' _ => second.exp.den env.setting.ctx s' w' run.kont⟩
  obtain ⟨out1, ev1⟩ :=
    first.sound hok1
      ⟨run.answerTy, run.store, run.kont.withNext nk.next, run.answer, run.state.tick, run.cellsEq⟩
      h
  rcases out1 with ⟨sig, st1⟩
  cases sig
  case normal =>
    obtain ⟨s1, r1⟩ := ev1.reaches
    obtain ⟨_, rfl, hk⟩ := r1.takes
    obtain ⟨out2, ev2⟩ :=
      second.sound hok2 ⟨run.answerTy, s1, run.kont, run.answer, st1, r1.cellsEq⟩ hk
    refine
      ⟨out2, by simp only [Exp.erase, Core.Exp.eval, ev1.evalEq, ev2.evalEq], fun hf => ?_,
        ev2.reaches.from (run := run.toRan) r1.frame⟩
    obtain ⟨h1f, h2f⟩ := or_false_pair hf
    exact (ev2.worldEq h2f).trans (ev1.worldEq h1f)
  all_goals
    exact
      ⟨_, by simp only [Exp.erase, Core.Exp.eval, ev1.evalEq], fun hf =>
        ev1.worldEq (or_false_pair hf).1,
        (ev1.reaches.abrupt (nk := nk) (by simp)).mono fun _ hi => (and_true_pair hi).1⟩

/-- Control-flow and world flags of an `Exp.join` branch node. This is data. -/
private structure JoinMode where
  /-- whether a branch may `return` -/
  returns : Bool
  /-- whether a branch may `break` or `continue` -/
  leaves : Bool
  /-- whether the join carries the world -/
  world : Bool

/-- Soundness of `Exp.join`. -/
private theorem sound_join (env : SoundEnv) {cs : List Code} {c : Code} (vars : Vars env.scope cs)
    (mode : JoinMode) (body : SoundExp env c) :
    SoundAt env (.join vars mode.returns mode.leaves mode.world body.exp) := by
  cases mode with
  | mk returns leaves world =>
    intro hok run h
    obtain ⟨hkbc, hworld⟩ := and_true_pair hok
    obtain ⟨hokb, hcov⟩ := and_true_pair hkbc
    have hworld : world = body.exp.fx := beq_iff_eq.mp hworld
    rw [Exp.den, joinThen_eq] at h
    obtain ⟨p, hp, hrest⟩ := Option.bind_eq_some_iff.mp h
    rw [Vars.unpick_eq] at hrest
    obtain ⟨out, ev⟩ :=
      body.sound hokb ⟨_, run.store, Kont.join vars returns leaves world, p, run.state, run.cellsEq⟩
        hp
    rcases out with ⟨sig, stO⟩
    obtain ⟨s1, r1⟩ := ev.reaches
    have hwo : world = true ∨ stO.world = run.state.world :=
      match world, hworld with
      | true, _ => .inl rfl
      | false, hw' => .inr (ev.worldEq hw'.symm)
    have same := vars.restore_tuple hcov fun i _ hi => r1.frame i hi
    let sRest := vars.restore (Tuple.toStore (Tuple.ofStore (vars.pick s1))) run.store
    refine
      ⟨⟨sig, stO⟩, ev.evalEq, ev.worldEq, sRest, r1.cellsEq.trans same.symm, fun i hi => by
        rw [same]
        exact r1.frame i hi, ?_⟩
    have ht := r1.takes
    clear ev r1 hp
    cases sig <;> simp only [Kont.Takes] at ht ⊢
    case normal =>
      obtain ⟨x, hx, hk⟩ := ht
      rw [← Option.some.inj hk] at hrest
      let exit : JoinExit env.result c run.answerTy :=
        ⟨run.kont.ret sRest stO.world, run.kont.brk sRest stO.world, run.kont.cont sRest stO.world,
          run.kont.next sRest stO.world⟩
      simp only [Carried.val_mk, Carried.world_mk _ hwo] at hrest
      rw [afterJoin_next returns leaves x exit] at hrest
      exact ⟨x, hx, hrest⟩
    case ret =>
      obtain ⟨x, hx, hk⟩ := ht
      cases leaves <;> cases returns <;>
        simp only [Kont.join, joinRet, reduceCtorEq, pure, Option.some.injEq] at hk
      all_goals
        rw [← hk] at hrest
        refine ⟨x, hx, ?_⟩
        simp only [Carried.val_mk, Carried.world_mk _ hwo, afterJoin, Loop.afterLeave,
          Loop.afterIf] at hrest ⊢
        exact hrest
    all_goals
      cases leaves <;> simp only [Kont.join, joinLeave, reduceCtorEq, pure, Option.some.injEq] at ht
      rw [← ht] at hrest
      simp only [Carried.val_mk, Carried.world_mk _ hwo, afterJoin, Loop.afterLeave] at hrest ⊢
      exact hrest

/-- Fixed loop context shared between `sound_loop` and `sound_loop_step`. This is a mix: `head`,
`vars`, `body`, `store`, and `startWorld` are data and `bodyOk`, `covers`, `worldEq` are
evidence. -/
private structure LoopSoundCtx (env : SoundEnv) (cs : List Code) (d : Code) where
  /-- the loop header -/
  head : LoopHead env.scope
  /-- the variables carried across iterations -/
  vars : Vars env.scope cs
  /-- the loop body and its soundness proof -/
  body : SoundExp { env with scope := head.ty.code :: env.scope } d
  /-- the store before the loop -/
  store : Store env.scope
  /-- the world before the loop -/
  startWorld : World
  /-- the loop body satisfies `Exp.ok` -/
  bodyOk : body.exp.ok = true
  /-- `vars` covers all variables mutated by the loop body -/
  covers : vars.covers (fun i => body.exp.keeps (i + 1)) = true
  /-- `head.world` matches whether the body calls the world -/
  worldEq : head.world = body.exp.fx

/-- Per-iteration inputs and step hypothesis for `sound_loop_step`. This is a mix: `counter`,
`carried`, `state`, and `step` are data and `holds`, `stepEq` are evidence. -/
private structure LoopStepIn (env : SoundEnv) {cs : List Code} {d : Code}
    (lc : LoopSoundCtx env cs d) where
  /-- the current loop counter value -/
  counter : lc.head.ty.code.lean
  /-- the carried state entering the iteration -/
  carried : Carried lc.head.world (Tuple cs)
  /-- the Core state entering the iteration -/
  state : State
  /-- the Core state holds `carried` under `lc.vars.frame` -/
  holds : (lc.vars.frame lc.head.world lc.store lc.startWorld).Holds carried state
  /-- the step produced by the typed loop body -/
  step : Loop.Step (retCode lc.head.returns env.result).lean (Carried lc.head.world (Tuple cs))
  /-- evaluating the typed loop body produces `step` -/
  stepEq :
    (named lc.head.name fun i q =>
          lc.vars.unpick (Tuple.toStore q.val) lc.store fun s' =>
            lc.body.exp.den env.setting.ctx (i, s') (q.world lc.startWorld)
              (Kont.loop lc.vars lc.head.returns lc.head.world))
        counter carried =
      some step

/-- One iteration of a typed loop body agrees with its Core loop body under `vars.frame`. -/
private theorem sound_loop_step (env : SoundEnv) {cs : List Code} {d : Code}
    (lc : LoopSoundCtx env cs d) (inp : LoopStepIn env lc) :
    @Loop.StepAgrees _ _ (retCode lc.head.returns env.result).data
      (lc.vars.frame lc.head.world lc.store lc.startWorld) inp.step
      ((lc.body.exp.erase.eval env.setting.ctx
            (inp.state.push
              (.scalar lc.head.ty (@Scalar.toNat _ lc.head.ty.counter.toScalar inp.counter)))).map
        Outcome.pop) := by
  have hw' : inp.carried.world lc.startWorld = inp.state.world := inp.holds.2.symm
  have hstep := inp.stepEq
  simp only [named, Vars.unpick_eq, hw'] at hstep
  obtain ⟨out, ev⟩ :=
    lc.body.sound lc.bodyOk
      ⟨_, (inp.counter, _), Kont.loop lc.vars lc.head.returns lc.head.world, inp.step,
        inp.state.push
          (.scalar lc.head.ty (@Scalar.toNat _ lc.head.ty.counter.toScalar inp.counter)),
        by simp only [State.push, Store.cells, Vars.frame, inp.holds.1, scalar_val, counter_toNat]⟩
      hstep
  obtain ⟨s2, r2⟩ := ev.reaches
  have hcells :
    (lc.vars.restore (Tuple.toStore (Tuple.ofStore (lc.vars.pick s2.2))) lc.store).cells =
      s2.2.cells :=
    lc.vars.restore_tuple lc.covers fun j hj hk => by
      have h' := r2.frame (j + 1) hk
      simp only [Store.cells, List.getElem?_cons_succ] at h'
      rw [h', lc.vars.restore_other hj]
  have hpop :
    out.state.pop.cells =
      (lc.vars.restore (Tuple.toStore (Tuple.ofStore (lc.vars.pick s2.2))) lc.store).cells := by
    simp only [State.pop, r2.cellsEq, Store.cells, List.tail_cons, hcells]
  have hworld' :
    out.state.world =
      (lc.vars.frame lc.head.world lc.store lc.startWorld).worldOf
        (Carried.mk out.state.world (Tuple.ofStore (lc.vars.pick s2.2))) := by
    refine (Carried.world_mk _ ?_).symm
    rcases Bool.eq_false_or_eq_true lc.head.world with hwd | hwd
    · exact .inl hwd
    · have hfx : lc.body.exp.fx = false := by
        rw [← lc.worldEq]
        exact hwd
      exact
        .inr
          ((ev.worldEq hfx).trans
            (hw'.symm.trans (Carried.world_of_false hwd inp.carried lc.startWorld)))
  dsimp only
  rw [ev.evalEq, Option.map_some]
  have ht := r2.takes
  clear ev r2
  rcases out with ⟨sig, stO⟩
  cases sig <;> simp only [Kont.Takes, Kont.loop] at ht
  case normal =>
    obtain ⟨_, _, hk⟩ := ht
    rw [← Option.some.inj hk]
    exact ⟨by simpa [Vars.frame, Carried.val_mk] using hpop, hworld'⟩
  case brk | cont =>
    rw [← Option.some.inj ht]
    exact ⟨by simpa [Vars.frame, Carried.val_mk] using hpop, hworld'⟩
  case ret =>
    obtain ⟨v, hv, hk⟩ := ht
    obtain ⟨_, y, rOut⟩ := retStep_some_eq hk
    rw [rOut.stepEq]
    simp only [Loop.StepAgrees, Outcome.pop]
    exact
      ⟨(rOut.valEq.trans hv.symm).symm, by simpa [Vars.frame, Carried.val_mk] using hpop, hworld'⟩

/-- Assembles the `Loop.Agrees` witness connecting a typed `Exp.loop` to its erased Core loop. -/
private theorem sound_loop_agrees (env : SoundEnv) {cs : List Code} {d : Code}
    (lc : LoopSoundCtx env cs d) (st : State)
    (hmatch : st.cells = lc.store.cells ∧ st.world = lc.startWorld) :
    @Loop.Agrees _ _ _ lc.head.ty.counter (retCode lc.head.returns env.result).data
      ⟨env.setting.ctx, lc.head.ty, lc.head.lo.erase, lc.head.hi.erase, lc.body.exp.erase⟩ st
      (lc.vars.frame lc.head.world lc.store lc.startWorld)
      ⟨⟨lc.head.lo.den lc.store, lc.head.hi.den lc.store⟩, lc.head.limit,
        Carried.mk lc.startWorld (Tuple.ofStore (lc.vars.pick lc.store)),
        named lc.head.name fun i q =>
          lc.vars.unpick (Tuple.toStore q.val) lc.store fun s' =>
            lc.body.exp.den env.setting.ctx (i, s') (q.world lc.startWorld)
              (Kont.loop lc.vars lc.head.returns lc.head.world)⟩ :=
  @Loop.Agrees.mk _ _ _ lc.head.ty.counter (retCode lc.head.returns env.result).data
    ⟨env.setting.ctx, lc.head.ty, lc.head.lo.erase, lc.head.hi.erase, lc.body.exp.erase⟩ st
    (lc.vars.frame lc.head.world lc.store lc.startWorld)
    ⟨⟨lc.head.lo.den lc.store, lc.head.hi.den lc.store⟩, lc.head.limit,
      Carried.mk lc.startWorld (Tuple.ofStore (lc.vars.pick lc.store)),
      named lc.head.name fun i q =>
        lc.vars.unpick (Tuple.toStore q.val) lc.store fun s' =>
          lc.body.exp.den env.setting.ctx (i, s') (q.world lc.startWorld)
            (Kont.loop lc.vars lc.head.returns lc.head.world)⟩
    (by simp only [hmatch.1, Atom.evalScalar_erase, counter_toNat])
    (by simp only [hmatch.1, Atom.evalScalar_erase, counter_toNat])
    (fun x q st' _ _ hold step hstep => sound_loop_step env lc ⟨x, q, st', hold, step, hstep⟩)
    ⟨by
      simp only [Vars.frame, Carried.val_mk, Tuple.toStore_ofStore,
        lc.vars.restore_pick lc.store fun _ _ => rfl, hmatch.1],
      hmatch.2.trans (Carried.world_mk _ (.inr rfl)).symm⟩

/-- Soundness of `Exp.loop`. -/
private theorem sound_loop (env : SoundEnv) {cs : List Code} {d : Code} (head : LoopHead env.scope)
    (vars : Vars env.scope cs) (body : SoundExp { env with scope := head.ty.code :: env.scope } d) :
    SoundAt env (.loop head vars body.exp) := by
  intro hok run h
  obtain ⟨hkbv, hworld⟩ := and_true_pair hok
  obtain ⟨hokb, hcov⟩ := and_true_pair hkbv
  have hworld : head.world = body.exp.fx := beq_iff_eq.mp hworld
  obtain ⟨res, hrun, hafter⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ret?, p⟩ := res
  rw [Vars.unpick_eq] at hafter
  let lc : LoopSoundCtx env cs d :=
    ⟨head, vars, body, run.store, run.state.world, hokb, hcov, hworld⟩
  letI := head.ty.counter
  letI := (retCode head.returns env.result).data
  have exit := Loop.eval_agrees (sound_loop_agrees env lc run.state ⟨run.cellsEq, rfl⟩) hrun
  let sAfter := vars.restore (Tuple.toStore p.val) run.store
  have frameAfter :
    ∀ i,
      (body.exp.keeps (i + 1) && !vars.idxs.contains i) = true →
        sAfter.cells[i]? = run.store.cells[i]? :=
    fun _ hi => vars.restore_other (by simpa using (and_true_pair hi).2) _ _
  cases ret? with
  | none =>
    obtain ⟨stE, he, hold⟩ := exit
    have hwE : p.world run.state.world = stE.world := hold.2.symm
    let lexit : LoopExit env.result run.answerTy :=
      ⟨run.kont.ret sAfter stE.world, run.kont.next sAfter stE.world ()⟩
    rw [hwE] at hafter
    rw [afterLoop_none head.returns lexit] at hafter
    exact
      ⟨_, he, fun hfx =>
        hwE.symm.trans (Carried.world_of_false (hworld.trans hfx) p run.state.world), sAfter,
        hold.1, frameAfter, (), rfl, hafter⟩
  | some v =>
    obtain ⟨stE, he, hold⟩ := exit
    have hwE : p.world run.state.world = stE.world := hold.2.symm
    rw [hwE] at hafter
    by_cases hret : head.returns = true
    · let lexit : LoopExit env.result run.answerTy :=
        ⟨run.kont.ret sAfter stE.world, run.kont.next sAfter stE.world ()⟩
      rw [afterLoop_true hret v lexit] at hafter
      exact
        ⟨_, he, fun hfx =>
          hwE.symm.trans (Carried.world_of_false (hworld.trans hfx) p run.state.world), sAfter,
          hold.1, frameAfter, cast (by simp [retCode, hret]) v, by
          simpa [Code.val] using retCode_val_cast hret v, hafter⟩
    · exact
        (cast
              (by
                rw [Bool.eq_false_iff.mpr hret]
                rfl)
              v :
            Empty).elim

/-- Soundness of `Exp.ite`. -/
private theorem sound_ite (env : SoundEnv) {c : Code}
    (cond : Atom env.scope (Core.Scalar.code .bool)) (thenB elseB : SoundExp env c) :
    SoundAt env (.ite cond thenB.exp elseB.exp) := by
  intro hok run h
  obtain ⟨hok1, hok2⟩ := and_true_pair hok
  have hcond :
    cond.erase.evalScalar env.setting.ctx.width run.state.cells .bool =
      some (Core.Scalar.nat .bool (cond.den run.store)) := by
    rw [run.cellsEq]
    exact cond.evalScalar_erase env.setting.ctx.width run.store
  cases hb : cond.den run.store <;>
    simp only [Exp.den, hb, Bool.false_eq_true, ite_false, ite_true] at h
  · obtain ⟨out, ev⟩ := elseB.sound hok2 { run with state := run.state.tick } h
    exact
      ⟨out, by
        simp only [Exp.erase, Core.Exp.eval, hcond, hb, Core.Scalar.nat, Bool.false_eq_true,
          ite_false, ev.evalEq],
        fun hf => ev.worldEq (or_false_pair hf).2, ev.reaches.mono fun _ hi => (and_true_pair hi).2⟩
  · obtain ⟨out, ev⟩ := thenB.sound hok1 { run with state := run.state.tick } h
    exact
      ⟨out, by
        simp only [Exp.erase, Core.Exp.eval, hcond, hb, Core.Scalar.nat, ite_true, ev.evalEq],
        fun hf => ev.worldEq (or_false_pair hf).1, ev.reaches.mono fun _ hi => (and_true_pair hi).1⟩

/-- Evaluating a `matchEnum` on an in-bounds variable holding `.enum t val` dispatches directly to
`arms.evalArm` on `t` with `val` pushed. -/
private theorem eval_matchEnum_var (ctx : Ctx) {st : State} {i t : Nat} {val : Val}
    (arms : Core.ExpList)
    (hvar : i < st.cells.length ∧ st.get ⟨st.cells.length - 1 - i, []⟩ = some (.enum t val)) :
    (Core.Exp.matchEnum (.var i) arms).eval ctx st =
      (arms.evalArm ctx t (st.tick.push val)).map Core.Outcome.pop := by
  simp only [Core.Exp.eval, resolve_var _ _ hvar.1, hvar.2]

/-- Enum variable and constructor descriptor for one match arm. This is data. -/
private structure ArmHead (scope : List Code) (payload : Code) where
  /-- the enum's code -/
  enumCode : Code
  /-- the scrutinee variable holding the enum -/
  var : Var scope enumCode
  /-- the matched constructor descriptor -/
  ctor : Ctor enumCode payload

/-- Soundness of `Exp.armsCons`. -/
private theorem sound_armsCons (env : SoundEnv) {c d : Code} (head : ArmHead env.scope d)
    (first : SoundExp { env with scope := d :: env.scope } c) (rest : SoundExp env c) :
    SoundAt env (.armsCons head.var head.ctor first.exp rest.exp) := by
  rcases head with ⟨e, v, con⟩
  intro hok run h
  obtain ⟨hkfr, hat⟩ := and_true_pair hok
  obtain ⟨hokf, hokr⟩ := and_true_pair hkfr
  obtain ⟨hlt, hval⟩ := var_at_cells v run.ss
  rcases
    con.split (v.get run.store)
      (fun p => first.exp.den env.setting.ctx (p, run.store) run.state.world run.kont.under)
      (fun x => rest.exp.den env.setting.ctx (v.set run.store x) run.state.world run.kont) with
    ⟨p, hx, hcase⟩ | ⟨t, _, hne, hx, hcase⟩
  · simp only [Exp.den, hcase] at h
    obtain ⟨out, ev⟩ :=
      first.sound hokf
        ⟨run.answerTy, (p, run.store), run.kont.under, run.answer, run.state.tick.push (d.val p), by
          simp only [State.push, State.tick, run.cellsEq, Store.cells]⟩
        h
    exact
      ⟨out.pop, by
        rw [Exp.erase, eval_matchEnum_var env.setting.ctx _ ⟨hlt, hval.trans (congrArg some hx)⟩,
          evalArm_pad, ev.evalEq, Option.map_some],
        fun hf => ev.worldEq (or_false_pair hf).1,
        (ev.reaches.pop (run := run.toRan) (x := p)).mono fun _ hi => (and_true_pair hi).1⟩
  · simp only [Exp.den, hcase, Var.set_get] at h
    obtain ⟨out, ev⟩ := rest.sound hokr run h
    refine
      ⟨out, ?_, fun hf => ev.worldEq (or_false_pair hf).2,
        ev.reaches.mono fun _ hi => (and_true_pair hi).2⟩
    have he := ev.evalEq
    cases hrest : rest.exp with
    | armsCons v' con' first' rest' =>
      rw [hrest] at hat he
      obtain ⟨h1, h2⟩ := and_true_pair hat
      simp only [Exp.erase, armsAfter] at he ⊢
      rw [beq_iff_eq.mp h1] at he
      rw [beq_iff_eq.mp h2] at he ⊢
      rw [dropArms_pad]
      rw [eval_matchEnum_var env.setting.ctx _ ⟨hlt, hval.trans (congrArg some hx)⟩] at he ⊢
      rwa [evalArm_pad_ne env.setting.ctx first.exp.erase _ (run.state.tick.push _) con.tag hne]
    | armsNil _ =>
      rw [hrest] at h
      cases h
    | _ =>
      rw [hrest] at hat
      cases hat

/-- Soundness of `Exp.bin`. -/
private theorem sound_bin (env : SoundEnv) (op : Core.BinOp) (s : Core.Scalar)
    (a b : Atom env.scope s.code) : SoundAt env (.bin op s a b) := by
  intro _ run h
  obtain ⟨x, ha, hk⟩ :=
    binK_some env.setting.ctx.width
      ⟨⟨op, s⟩, ⟨a.den run.store, b.den run.store⟩,
        ⟨_, run.kont.next run.store run.state.world, run.answer⟩⟩
      h
  exact
    sound_val
      ⟨x, run.cellsEq, by
        simp only [Exp.erase, Core.Exp.eval, run.cellsEq, Atom.evalScalar_erase, ha,
          Option.map_some, Outcome.value],
        hk⟩

/-- Soundness of `Exp.checked`. -/
private theorem sound_checked (env : SoundEnv) (op : Core.CheckedOp) (s : Core.Scalar)
    (a b : Atom env.scope s.code) : SoundAt env (.checked op s a b) := by
  intro _ run h
  obtain ⟨x, ha, hk⟩ :=
    checkedK_some env.setting.ctx.width
      ⟨⟨op, s⟩, ⟨a.den run.store, b.den run.store⟩,
        ⟨_, run.kont.next run.store run.state.world, run.answer⟩⟩
      h
  exact
    sound_val
      ⟨x, run.cellsEq, by
        simp only [Exp.erase, Core.Exp.eval, run.cellsEq, Atom.evalScalar_erase, ha,
          Option.map_some, Outcome.value],
        hk⟩

/-- Soundness of `Exp.un`. -/
private theorem sound_un (env : SoundEnv) (op : Core.UnOp) (s : Core.Scalar)
    (a : Atom env.scope s.code) : SoundAt env (.un op s a) := by
  intro _ run h
  obtain ⟨x, ha, hk⟩ :=
    unK_some env.setting.ctx.width
      ⟨⟨op, s⟩, a.den run.store, ⟨_, run.kont.next run.store run.state.world, run.answer⟩⟩ h
  exact
    sound_val
      ⟨x, run.cellsEq, by
        simp only [Exp.erase, Core.Exp.eval, run.cellsEq, Atom.evalScalar_erase, ha,
          Option.map_some, Outcome.value],
        hk⟩

/-- Soundness of `Exp.read`. -/
private theorem sound_read (env : SoundEnv) {c : Code} (p : Place env.scope c) :
    SoundAt env (.read p) := by
  intro _ run h
  obtain ⟨x, gOut⟩ :=
    p.getK_sound env.setting.ctx.width
      ⟨run.ss, ⟨_, run.kont.next run.store run.state.world, run.answer⟩⟩ h
  exact
    sound_val
      ⟨x, run.cellsEq, by
        simp only [Exp.erase, Core.Exp.eval, gOut.resolved, gOut.got, Option.map_some,
          Outcome.value],
        gOut.kontEq⟩

/-- Soundness of `Exp.lenOf`. -/
private theorem sound_lenOf (env : SoundEnv) {spec : SpanSpec} (sv : Var env.scope spec.code) :
    SoundAt env (.lenOf sv) := by
  intro _ run h
  obtain ⟨hlt, hg⟩ := var_at_cells sv run.ss
  rw [span_val] at hg
  refine sound_val ⟨(sv.get run.store).len, run.cellsEq, ?_, h⟩
  simp only [Exp.erase, Core.Exp.eval, resolve_var _ run.state hlt, hg, Outcome.value]
  rfl

/-- Soundness of `Exp.mk`. -/
private theorem sound_mk (env : SoundEnv) {cs : List Code} {c : Code} (shape : Shape cs c)
    (args : Atoms env.scope cs) : SoundAt env (.mk shape args) := by
  intro _ run h
  obtain ⟨z, hz, hk⟩ := shape.buildK_val _ _ h
  exact
    sound_val
      ⟨z, run.cellsEq, by
        simp only [Exp.erase, Core.Exp.eval, run.cellsEq, Atoms.mapM_eval, hz, Option.map_some,
          Outcome.value],
        hk⟩

/-- Where the denotation of a typed term gives an answer, run on a store and the world of a Core
state that holds its cells, the Core meaning of its erasure gives an outcome that reaches the
answer, and that leaves the world as it was when the term does not call it. -/
private theorem Exp.sound {callees : List Callee} {result : Code} (setting : Setting callees)
    {scope : List Code} {c : Code} (t : Exp callees result scope c) :
    SoundAt ⟨callees, result, scope, setting⟩ t := by
  induction t with
  | atom a =>
    exact fun _ run h =>
      sound_val
        ⟨a.den run.store, run.cellsEq, by
          simp only [Exp.erase, Core.Exp.eval, run.cellsEq, Atom.eval_erase, Option.map_some,
            Outcome.value],
          h⟩
  | bin op s a b => exact sound_bin ⟨_, _, _, setting⟩ op s a b
  | checked op s a b => exact sound_checked ⟨_, _, _, setting⟩ op s a b
  | un op s a => exact sound_un ⟨_, _, _, setting⟩ op s a
  | read p => exact sound_read ⟨_, _, _, setting⟩ p
  | sliceOf excl base loc lo hi =>
    exact sound_sliceOf ⟨_, _, _, setting⟩ ⟨_, _, _, excl, base, loc, lo, hi⟩
  | subspan exclusive sv lo hi =>
    exact sound_subspan ⟨_, _, _, setting⟩ (spec := ⟨_, _, _⟩) exclusive sv ⟨lo, hi⟩
  | lenOf sv => exact sound_lenOf ⟨_, _, _, setting⟩ (spec := ⟨_, _, _⟩) sv
  | mk shape args => exact sound_mk ⟨_, _, _, setting⟩ shape args
  | call g mem args => exact sound_call ⟨_, _, _, setting⟩ g mem args
  | callFx g args => exact sound_callFx ⟨_, _, _, setting⟩ g args
  | letIn name bound body ihb ihbody =>
    exact sound_letIn ⟨_, _, _, setting⟩ name ⟨bound, ihb⟩ ⟨body, ihbody⟩
  | assign p rhs ih => exact sound_assign ⟨_, _, _, setting⟩ p ⟨rhs, ih⟩
  | seq first second ihf ihs => exact sound_seq ⟨_, _, _, setting⟩ ⟨first, ihf⟩ ⟨second, ihs⟩
  | ite cond thenB elseB iht ihe =>
    exact sound_ite ⟨_, _, _, setting⟩ cond ⟨thenB, iht⟩ ⟨elseB, ihe⟩
  | armsCons v con first rest ihf ihr =>
    exact sound_armsCons ⟨_, _, _, setting⟩ ⟨_, v, con⟩ ⟨first, ihf⟩ ⟨rest, ihr⟩
  | armsNil _ => exact fun _ _ h => by cases h
  | ctor con a =>
    exact fun _ run h =>
      sound_val
        ⟨con.build (a.den run.store), run.cellsEq, by
          simp only [Exp.erase, Core.Exp.eval, run.cellsEq, Atom.eval_erase, con.build_val,
            Option.map_some],
          h⟩
  | join vars returns leaves world body ih =>
    exact sound_join ⟨_, _, _, setting⟩ vars ⟨returns, leaves, world⟩ ⟨body, ih⟩
  | ret a =>
    exact fun _ run h =>
      ⟨⟨.ret (Code.val _ (a.den run.store)), run.state.tick⟩, by
        simp only [Exp.erase, Core.Exp.eval, run.cellsEq, Atom.eval_erase, Option.map_some],
        fun _ => rfl, run.store, run.cellsEq, fun _ _ => rfl, _, rfl, h⟩
  | brk
  | cont =>
    exact fun _ run h =>
      ⟨⟨_, run.state.tick⟩, rfl, fun _ => rfl, run.store, run.cellsEq, fun _ _ => rfl, h⟩
  | guard pre dec body ih =>
    intro hok run h
    change
      @_root_.ite _ (pre run.store) (dec run.store)
          (body.den setting.ctx run.store run.state.world run.kont) (throw ()) =
        _ at h
    split at h
    · exact ih hok run h
    · cases h
  | loop head vars body ih => exact sound_loop ⟨_, _, _, setting⟩ head vars ⟨body, ih⟩

/-! ## Width-fitting preservation -/

/-- A Lean value paired with evidence that it fits `c` at `width`. This is a mix: `val` is data
and `fits` is evidence. -/
private structure FitVal (width : Width) (c : Code) where
  /-- the Lean value -/
  val : c.lean
  /-- evidence that `val` fits `c` at `width` -/
  fits : ValFits width c val

/-- An array value paired with evidence that its element type is not by-reference and that the
array fits at `width`. This is a mix: `arr` is data and `elemNotByRef`, `fits` are evidence. -/
private structure ArrFit (width : Width) (c : Code) (n : Nat) where
  /-- the Lean array -/
  arr : Arr c.lean n
  /-- the element Core type is not passed by reference -/
  elemNotByRef : c.ty.isByRef = false
  /-- the array fits `Code.arr c n` at `width` -/
  fits : ValFits width (Code.arr c n) arr

/-- Inputs and result of splicing a slice into an array at `span`. This is a mix: `arr`, `slice`,
`span`, and `out` are data and `listEq` is evidence. -/
private structure SpliceSpec (c : Code) (n : Nat) where
  /-- the original array -/
  arr : Arr c.lean n
  /-- the replacement slice elements -/
  slice : Slice c.lean
  /-- the span replaced inside `arr` -/
  span : Span
  /-- the resulting array after splicing -/
  out : Arr c.lean n
  /-- the list of elements of `out` equals the splice of `slice` into `arr` -/
  listEq :
    out.toList =
      arr.toList.take span.start ++ slice.toList ++ arr.toList.drop (span.start + span.len)

/-- Inputs and evidence for one Core field update on a fitting structure value. This is a mix:
`idx`, `base`, `newVal`, and `updated` are data and the remaining fields are evidence. -/
private structure FieldUpdate (width : Width) (c d : Code) where
  /-- the updated field index -/
  idx : Nat
  /-- the structure value before the update -/
  base : c.lean
  /-- the new field value -/
  newVal : d.lean
  /-- the structure value after the update -/
  updated : c.lean
  /-- `base` fits `c` at `width` -/
  baseFits : ValFits width c base
  /-- `newVal` fits `d` at `width` -/
  newFits : ValFits width d newVal
  /-- Core's field update at `idx` yields `c.val updated` -/
  setEq : (c.val base).set [idx] (d.val newVal) = some (c.val updated)

/-- An enum value and constructor payload matching `con`. This is a mix: `enumVal` and `payload`
are data and `enumFits`, `encEq` are evidence. -/
private structure CtorPayload (width : Width) {c d : Code} (con : Ctor c d) where
  /-- the enum value -/
  enumVal : c.lean
  /-- the extracted constructor payload -/
  payload : d.lean
  /-- `enumVal` fits `c` at `width` -/
  enumFits : ValFits width c enumVal
  /-- `enumVal` encodes as constructor `con.tag` applied to `payload` -/
  encEq : c.val enumVal = .enum con.tag (d.val payload)

/-- A continuation paired with a postcondition preserved on every fitting input. This is a mix:
`answerTy`, `post`, `kont`, and `answer` are data and `preserves` is evidence. -/
private structure FitsKont (Input : Type) (InputFits : Input → Prop) where
  /-- the continuation's result type -/
  answerTy : Type
  /-- the postcondition proved about the answer -/
  post : answerTy → Prop
  /-- the continuation -/
  kont : Input → Option answerTy
  /-- the expected answer -/
  answer : answerTy
  /-- the continuation preserves `post` whenever its input satisfies `InputFits` -/
  preserves : ∀ x, InputFits x → kont x = some answer → post answer

/-- For any non-by-reference code, `ValFits` is equivalent to `Core.Ty.admits`. -/
private theorem valFits_of_not_byRef {width : Width} {c : Code} (h : c.ty.isByRef = false)
    {x : c.lean} : ValFits width c x ↔ c.ty.admits width (c.val x) = true := by
  unfold ValFits
  cases hty : c.ty <;> simp_all [Core.Ty.isByRef]

/-- A scalar value fits at `width` if and only if its natural encoding is below `s.size width`. -/
private theorem valFits_scalar {width : Width} {s : Core.Scalar} {x : s.code.lean} :
    ValFits width s.code x ↔ s.nat x < s.size width := by
  have hnot : s.code.ty.isByRef = false := by cases s <;> rfl
  have hty : s.code.ty = .scalar s := by cases s <;> rfl
  rw [valFits_of_not_byRef hnot, scalar_val, hty, Core.Ty.admits_scalar, decide_eq_true_eq]

/-- Every non-`usize` scalar value fits at every target width. -/
private theorem valFits_nonUsize {width : Width} {s : Core.Scalar} (hs : s ≠ .usize)
    (x : s.code.lean) : ValFits width s.code x := by
  rw [valFits_scalar]
  have hle := size_w32_le s width
  cases s with
  | usize => exact absurd rfl hs
  | bool => cases x <;> simp [Core.Scalar.nat, Core.Scalar.size]
  | u64 => exact Nat.lt_of_lt_of_le (UInt64.toNat_lt_size x) hle
  | u8 => exact Nat.lt_of_lt_of_le (UInt8.toNat_lt_size x) hle
  | u32 => exact Nat.lt_of_lt_of_le (UInt32.toNat_lt_size x) hle
  | i64
  | i32 => exact Nat.lt_of_lt_of_le x.toBitVec.isLt hle

/-- An array fits at `width` if and only if every element's encoding is admitted at `c.ty`. -/
private theorem valFits_arr_iff {width : Width} {c : Code} {n : Nat} {a : Arr c.lean n} :
    ValFits width (Code.arr c n) a ↔ ∀ e ∈ a.toList, c.ty.admits width (c.val e) = true := by
  change
    ((a.toList.map c.val).length == n && (a.toList.map c.val).all (c.ty.admits width)) = true ↔ _
  simp only [Bool.and_eq_true, List.length_map, Vector.length_toList, beq_self_eq_true, true_and,
    List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- A slice fits at `width` if and only if every element's encoding is admitted at `c.ty`. -/
private theorem valFits_slice_iff {width : Width} {c : Code} {x : (Code.slice c).lean} :
    ValFits width (Code.slice c) x ↔ ∀ e ∈ x.toList, c.ty.admits width (c.val e) = true := by
  change (x.toList.map c.val).all (c.ty.admits width) = true ↔ _
  simp [List.all_eq_true]

/-- Any natural number below `sizeMax + 1` is strictly below `2 ^ width.bits`. -/
private theorem usize_lt_pow_bits {width : Width} {n : Nat} (h : n < sizeMax + 1) :
    n < 2 ^ width.bits :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h (by simp [sizeMax])) (pow32_le width)

/-- Reading a variable from a fitting store yields a fitting value. -/
private theorem Var.get_fits {width : Width} {c : Code} :
    ∀ {scope : List Code} (v : Var scope c) {s : Store scope},
      StoreFits width s → ValFits width c (v.get s)
  | _, .zero, _, hs => hs.1
  | _, .succ v, _, hs => v.get_fits hs.2

/-- Writing a fitting value to a variable in a fitting store yields a fitting store. -/
private theorem Var.set_fits {width : Width} {c : Code} :
    ∀ {scope : List Code} (v : Var scope c) {s : Store scope},
      StoreFits width s → {x : c.lean} → ValFits width c x → StoreFits width (v.set s x)
  | _, .zero, _, hs, _, hx => ⟨hx, hs.2⟩
  | _, .succ v, _, hs, _, hx => ⟨hs.1, v.set_fits hs.2 hx⟩

/-- Every atom denotes a fitting value in a fitting store. -/
private theorem Atom.den_fits (width : Width) {scope : List Code} {c : Code} (a : Atom scope c)
    {s : Store scope} (hs : StoreFits width s) : ValFits width c (a.den s) := by
  cases a with
  | var v => exact v.get_fits hs
  | lit ty n
    fits =>
    have hval : ty.nat (ofNat ty n) = n := by
      have heq := ofNat_val ty fits
      rw [scalar_val] at heq
      exact (Core.Val.scalar.inj heq).2
    rw [valFits_scalar, Atom.den, hval]
    exact Nat.lt_of_lt_of_le fits (size_w32_le ty width)
  | unit => rfl

/-- Evaluating a list of atoms in a fitting store produces a fitting tuple store. -/
private theorem Atoms.store_fits (width : Width) {scope : List Code} :
    ∀ {cs : List Code} (args : Atoms scope cs) {s : Store scope},
      StoreFits width s → StoreFits width (args.store s)
  | [], .nil, _, _ => trivial
  | _ :: _, .cons a rest, _, hs => ⟨a.den_fits width hs, Atoms.store_fits width rest hs⟩

/-- Picking variables from a fitting store yields a fitting tuple store. -/
private theorem Vars.pick_fits {width : Width} {scope : List Code} :
    ∀ {cs : List Code} (vars : Vars scope cs) {s : Store scope},
      StoreFits width s → StoreFits width (vars.pick s)
  | _, .nil, _, _ => trivial
  | _, .cons _ v rest, _, hs => ⟨v.get_fits hs, rest.pick_fits hs⟩

/-- Restoring a fitting tuple store into a fitting store yields a fitting store. -/
private theorem Vars.restore_fits {width : Width} {scope : List Code} :
    ∀ {cs : List Code} (vars : Vars scope cs) {p : Store cs} {s : Store scope},
      StoreFits width p → StoreFits width s → StoreFits width (vars.restore p s)
  | _, .nil, _, _, _, hs => hs
  | _, .cons _ v rest, _, _, hp, hs => rest.restore_fits hp.2 (v.set_fits hs hp.1)

/-- Indexing into a list of values admitted by `fields` yields a value admitted by that field's
type. -/
private theorem tyList_admitsAll_get? {width : Width} :
    ∀ {fields : Core.TyList} {elems : List Val} {idx : Nat} {ty : Core.Ty} {v : Val},
      fields.admitsAll width elems = true →
        fields.get? idx = some ty → elems[idx]? = some v → ty.admits width v = true
  | .cons _ _, _ :: _, 0, _, _, hadm, hget, helem => by
    simp_all [Core.TyList.admitsAll, Core.TyList.get?]
  | .cons _ _, _ :: _, _ + 1, _, _, hadm, hget, helem =>
    tyList_admitsAll_get? (and_true_pair hadm).2 hget helem

/-- Replacing one element of an admitted list with a value admitted by its field type preserves
`admitsAll`. -/
private theorem tyList_admitsAll_set {width : Width} :
    ∀ {fields : Core.TyList} {elems : List Val} {idx : Nat} {ty : Core.Ty} {v : Val},
      fields.admitsAll width elems = true →
        fields.get? idx = some ty →
        ty.admits width v = true → fields.admitsAll width (elems.set idx v) = true
  | .cons _ _, _ :: _, 0, _, _, hadm, hget, hv => by
    simp_all [Core.TyList.admitsAll, Core.TyList.get?]
  | .cons _ _, _ :: _, _ + 1, _, _, hadm, hget, hv => by
    obtain ⟨h1, h2⟩ := and_true_pair (by simpa [Core.TyList.admitsAll] using hadm)
    simp [Core.TyList.admitsAll, h1, tyList_admitsAll_set h2 hget hv]

/-- A fitting store of non-by-reference codes encodes to a list admitted by the corresponding
`Core.TyList`. -/
private theorem tyList_admitsAll_ofList {width : Width} :
    ∀ {cs : List Code} (s : Store cs),
      cs.all (fun d => !d.ty.isByRef) = true →
        StoreFits width s → (Core.TyList.ofList (cs.map Code.ty)).admitsAll width s.cells = true
  | [], _, _, _ => rfl
  | _ :: _, (_, s), hby, hs => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hby
    simp only [List.map_cons, Core.TyList.ofList, Store.cells, Core.TyList.admitsAll,
      Bool.and_eq_true]
    exact ⟨(valFits_of_not_byRef hby.1).mp hs.1, tyList_admitsAll_ofList s hby.2 hs.2⟩

/-- An enum payload admitted at `tag` is admitted by the type at `payloads.get? tag`. -/
private theorem tyList_admitsAt_get? {width : Width} :
    ∀ {payloads : Core.TyList} {tag : Nat} {ty : Core.Ty} {v : Val},
      payloads.admitsAt width tag v = true → payloads.get? tag = some ty → ty.admits width v = true
  | .cons _ _, 0, _, _, hadm, hget => by
    cases hget
    exact hadm
  | .cons _ ts, k + 1, _, _, hadm, hget =>
    tyList_admitsAt_get? (payloads := ts) (tag := k) hadm hget

/-- A value admitted by the type at `payloads.get? tag` is admitted at `tag`. -/
private theorem tyList_admitsAt_of_get? {width : Width} :
    ∀ {payloads : Core.TyList} {tag : Nat} {ty : Core.Ty} {v : Val},
      payloads.get? tag = some ty → ty.admits width v = true → payloads.admitsAt width tag v = true
  | .cons _ _, 0, _, _, hget, hv => by
    cases hget
    exact hv
  | .cons _ ts, k + 1, _, _, hget, hv => tyList_admitsAt_of_get? (payloads := ts) (tag := k) hget hv

/-- Converting a `Core.TyList` to a `List` and back yields the original `Core.TyList`. -/
private theorem tyList_ofList_toList : ∀ l : Core.TyList, Core.TyList.ofList l.toList = l
  | .nil => rfl
  | .cons _ ts => congrArg _ (tyList_ofList_toList ts)

/-- Structure layout extracted from a successful `Core.Ty.fieldTy` lookup. This is a mix: `fields`
and `linear` are data and `tyEq`, `fieldEq` are evidence. -/
private structure StructFieldInfo (ty e : Core.Ty) (idx : Nat) where
  /-- the structure's field types -/
  fields : Core.TyList
  /-- whether the structure is linear -/
  linear : Bool
  /-- `ty` is this structure type -/
  tyEq : ty = .struct fields linear
  /-- `idx` maps to `e` in `fields` -/
  fieldEq : fields.get? idx = some e

/-- A `some` result from `Core.Ty.fieldTy` implies `ty` is a structure whose `idx`-th field is `e`. -/
private def fieldTy_info {ty e : Core.Ty} {idx : Nat} (h : ty.fieldTy idx = some e) :
    StructFieldInfo ty e idx :=
  match ty, h with
  | .struct fields linear, h => ⟨fields, linear, rfl, h⟩

/-- Reading a well-typed field from a fitting structure yields a fitting field value. -/
private theorem Field.get_fits {width : Width} {c d : Code} (f : Field c d)
    (hty : c.ty.fieldTy f.idx = some d.ty ∧ d.ty.isByRef = false) (x : FitVal width c) :
    ValFits width d (f.get x.val) := by
  let info := fieldTy_info hty.1
  have hx := x.fits
  rw [valFits_of_not_byRef (by simp [info.tyEq, Core.Ty.isByRef]), info.tyEq] at hx
  have hval := f.get_val x.val
  cases hcv : c.val x.val <;> rw [hcv] at hx hval
  all_goals try cases hval
  rename_i elems
  simp only [Core.Val.get] at hval
  cases hge : elems[f.idx]? <;> rw [hge] at hval
  · cases hval
  · cases hval
    exact (valFits_of_not_byRef hty.2).mpr (tyList_admitsAll_get? hx info.fieldEq hge)

/-- Updating a well-typed field of a fitting structure with a fitting value yields a fitting
structure. -/
private theorem valFits_of_set_field {width : Width} {c d : Code} (upd : FieldUpdate width c d)
    (hty : c.ty.fieldTy upd.idx = some d.ty ∧ d.ty.isByRef = false) :
    ValFits width c upd.updated := by
  let info := fieldTy_info hty.1
  have hx := upd.baseFits
  have hy := upd.newFits
  have hz := upd.setEq
  rw [valFits_of_not_byRef (by simp [info.tyEq, Core.Ty.isByRef]), info.tyEq] at hx ⊢
  rw [valFits_of_not_byRef hty.2] at hy
  cases hcv : c.val upd.base <;> rw [hcv] at hx hz
  all_goals try cases hz
  simp only [Core.Val.set] at hz
  split at hz <;> simp only [Option.some.injEq, reduceCtorEq] at hz
  rw [← hz]
  exact tyList_admitsAll_set hx info.fieldEq hy

/-- Reading a well-typed field chain from a fitting root value yields a fitting value. -/
private theorem Fields.get_fits {width : Width} {c d : Code} (fs : Fields c d)
    (hty : fs.tyOk = true) (x : FitVal width c) : ValFits width d (fs.get x.val) := by
  induction fs with
  | nil => exact x.fits
  | cons _ f
    ih =>
    simp only [Fields.tyOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hty
    exact f.get_fits ⟨hty.1.2, hty.2⟩ ⟨_, ih hty.1.1⟩

/-- A typed store paired with evidence that every cell fits `width`. This is a mix: `store` is
data and `fits` is evidence. -/
private structure FitStore (width : Width) (scope : List Code) where
  /-- the typed variable store -/
  store : Store scope
  /-- every value in `store` fits `width` -/
  fits : StoreFits width store

/-- Inputs and preconditions for width-fitting preservation across `Fields.setK`. This is a mix:
`root`, `newVal`, and `fk` are data and `tyOk`, `ran` are evidence. -/
private structure FieldsSetFitsIn (width : Width) {c d : Code} (fs : Fields c d) where
  /-- the field chain passes the static type check -/
  tyOk : fs.tyOk = true
  /-- the fitting root value before the update -/
  root : FitVal width c
  /-- the fitting replacement field value -/
  newVal : FitVal width d
  /-- the fitting-preserving continuation -/
  fk : FitsKont c.lean (ValFits width c)
  /-- `Fields.setK` succeeded with `fk.answer` -/
  ran : fs.setK root.val newVal.val fk.kont = some fk.answer

/-- Updating a well-typed field chain via `Fields.setK` preserves `inp.fk.post` on fitting
inputs. -/
private theorem Fields.setK_fits {width : Width} {c d : Code} (fs : Fields c d)
    (inp : FieldsSetFitsIn width fs) : inp.fk.post inp.fk.answer := by
  induction fs with
  | nil => exact inp.fk.preserves inp.newVal.val inp.newVal.fits inp.ran
  | cons base f ih =>
    have hty := inp.tyOk
    simp only [Fields.tyOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hty
    obtain ⟨w, hw, hkw⟩ := f.setK_val (base.get inp.root.val) inp.newVal.val _ inp.ran
    exact
      ih
        ⟨hty.1.1, inp.root,
          ⟨w,
            valFits_of_set_field
              ⟨f.idx, base.get inp.root.val, inp.newVal.val, w, base.get_fits hty.1.1 inp.root,
                inp.newVal.fits, hw⟩
              ⟨hty.1.2, hty.2⟩⟩,
          inp.fk, hkw⟩

/-- Reading an in-bounds element of a fitting array yields a fitting element. -/
private theorem arr_get_fits {width : Width} {c : Code} {n : Nat} (a : ArrFit width c n)
    (i : Fin n) : ValFits width c a.arr[i] :=
  (valFits_of_not_byRef a.elemNotByRef).mpr
    (valFits_arr_iff.mp a.fits _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt)))

/-- Updating an in-bounds element of a fitting array with a fitting value yields a fitting array. -/
private theorem arr_set_fits {width : Width} {c : Code} {n : Nat} (a : ArrFit width c n) (i : Fin n)
    (y : FitVal width c) : ValFits width (Code.arr c n) (a.arr.set i.val y.val i.isLt) := by
  refine valFits_arr_iff.mpr fun e he => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  rw [Vector.getElem_toList, Vector.getElem_set]
  split
  · exact (valFits_of_not_byRef a.elemNotByRef).mp y.fits
  · exact valFits_arr_iff.mp a.fits _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem _))

/-- Splicing a fitting slice into a fitting array yields a fitting array. -/
private theorem arr_splice_fits {width : Width} {c : Code} {n : Nat} (spec : SpliceSpec c n)
    (ha : ValFits width (Code.arr c n) spec.arr) (hy : ValFits width (Code.slice c) spec.slice) :
    ValFits width (Code.arr c n) spec.out := by
  refine valFits_arr_iff.mpr fun e he => ?_
  rw [spec.listEq] at he
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · exact valFits_arr_iff.mp ha _ (List.mem_of_mem_take he)
  · exact valFits_slice_iff.mp hy _ he
  · exact valFits_arr_iff.mp ha _ (List.mem_of_mem_drop he)

/-- A fitting tuple store whose codes all have Core type `elem` encodes to a list of `elem`-admitted
values. -/
private theorem all_admits_of_arr {width : Width} {elem : Core.Ty} :
    ∀ {cs : List Code} (s : Store cs),
      (cs.all fun d => !d.ty.isByRef) = true →
        (∀ d ∈ cs, d.ty = elem) → StoreFits width s → s.cells.all (elem.admits width) = true
  | [], _, _, _, _ => rfl
  | d :: _, (x, s2), hby, hty, hs => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hby
    simp only [Store.cells, List.all_cons, Bool.and_eq_true]
    have h1 : elem.admits width (d.val x) = true := by
      rw [← hty d (by simp)]
      exact (valFits_of_not_byRef hby.1).mp hs.1
    exact ⟨h1, all_admits_of_arr s2 hby.2 (fun d' hd' => hty d' (by simp [hd'])) hs.2⟩

/-- Inputs and preconditions for width-fitting preservation across `Shape.buildK`. This is a mix:
`parts` and `fk` are data and `tyOk`, `ran` are evidence. -/
private structure ShapeBuildFitsIn (width : Width) {cs : List Code} {c : Code}
    (shape : Shape cs c) where
  /-- the shape passes the static type check -/
  tyOk : Shape.tyOk cs c = true
  /-- the fitting store of part values -/
  parts : FitStore width cs
  /-- the fitting-preserving continuation -/
  fk : FitsKont c.lean (ValFits width c)
  /-- `Shape.buildK` succeeded with `fk.answer` -/
  ran : shape.buildK parts.store fk.kont = some fk.answer

/-- Building a value with a well-typed `Shape` from a fitting store preserves `inp.fk.post`. -/
private theorem Shape.buildK_fits {width : Width} {cs : List Code} {c : Code} (shape : Shape cs c)
    (inp : ShapeBuildFitsIn width shape) : inp.fk.post inp.fk.answer := by
  obtain ⟨z, hz, hkz⟩ := shape.buildK_val inp.parts.store inp.fk.kont inp.ran
  refine inp.fk.preserves z ?_ hkz
  obtain ⟨hshape, hby⟩ := and_true_pair inp.tyOk
  cases hcty : c.ty with
  | struct fields linear =>
    rw [hcty] at hshape
    simp only [beq_iff_eq] at hshape
    rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, hz, Core.Ty.admits,
      show fields = Core.TyList.ofList (cs.map Code.ty) from by rw [← hshape, tyList_ofList_toList]]
    exact tyList_admitsAll_ofList inp.parts.store hby inp.parts.fits
  | arr elem n =>
    rw [hcty] at hshape
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hshape
    rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, hz, Core.Ty.admits]
    simp [Store.length_cells, hshape.1,
      all_admits_of_arr inp.parts.store hby hshape.2 inp.parts.fits]
  | _ =>
    rw [hcty] at hshape
    cases hshape

/-- Constructing an enum value with a well-typed `Ctor` from a fitting payload yields a fitting
enum value. -/
private theorem Ctor.build_fits {width : Width} {c d : Code} (con : Ctor c d)
    (hty : Ctor.tyOk c d con.tag = true) (p : FitVal width d) :
    ValFits width c (con.build p.val) := by
  simp only [Ctor.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
  cases hcty : c.ty <;> rw [hcty] at hty
  all_goals try cases hty.1
  rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, con.build_val, Core.Ty.admits]
  exact tyList_admitsAt_of_get? (beq_iff_eq.mp hty.1) ((valFits_of_not_byRef hty.2).mp p.fits)

/-- Matching a fitting enum value with a well-typed `Ctor` yields a fitting payload. -/
private theorem Ctor.split_fits {width : Width} {c d : Code} (con : Ctor c d)
    (hty : Ctor.tyOk c d con.tag = true) (ev : CtorPayload width con) :
    ValFits width d ev.payload := by
  simp only [Ctor.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
  cases hcty : c.ty <;> rw [hcty] at hty
  all_goals try cases hty.1
  have hx := ev.enumFits
  rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, ev.encEq, Core.Ty.admits] at hx
  exact (valFits_of_not_byRef hty.2).mpr (tyList_admitsAt_get? hx (beq_iff_eq.mp hty.1))

/-- Preconditions for width-fitting preservation across `binK`. This is a mix: `post` is data and
the remaining fields are evidence. -/
private structure BinKFitsPre (width : Width) (call : BinKCall) where
  /-- the postcondition proved about `call.cont.answer` -/
  post : call.cont.answerTy → Prop
  /-- the left operand fits `width` -/
  lhsFits : ValFits width call.spec.scalar.code call.args.lhs
  /-- the right operand fits `width` -/
  rhsFits : ValFits width call.spec.scalar.code call.args.rhs
  /-- the continuation preserves `post` on fitting results -/
  kontFits :
    ∀ x,
      ValFits width (binResult call.spec.op call.spec.scalar).code x →
        call.cont.kont x = some call.cont.answer → post call.cont.answer

/-- A successful `binK` call on fitting operands preserves `pre.post`. -/
private theorem binK_den_fits (width : Width) (call : BinKCall) (pre : BinKFitsPre width call)
    (ran : call.Ran) : pre.post call.cont.answer := by
  cases call with
  | mk spec args cont =>
    cases spec with
    | mk op scalar =>
      by_cases hres : binResult op scalar = .usize
      · have hs : scalar = .usize := by cases op <;> simp_all [binResult]
        subst hs
        have ha := valFits_scalar.mp pre.lhsFits
        have hb := valFits_scalar.mp pre.rhsFits
        unfold BinKCall.Ran at ran
        dsimp only at ran
        cases op with
        | add
        | sub
        | mul
        | div
        | mod =>
          simp only [binK, Op.add, Op.sub, Op.mul, Op.div, Op.mod, Scalar.toNat,
            Scalar.bound] at ran
          obtain ⟨v, hv, hkr⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨hc, rfl⟩ := ite_throw_eq_some hv
          refine pre.kontFits _ (valFits_scalar.mpr ?_) hkr
          simp only [Core.Scalar.nat, Core.Scalar.size] at ha hb ⊢
          first
          | exact usize_lt_pow_bits hc
          | omega
          | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
          | exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hc)) hb
        | _ => simp [binK, binResult] at ran hres
      · obtain ⟨x, _, hkr⟩ := binK_some width ⟨⟨op, scalar⟩, args, cont⟩ ran
        exact pre.kontFits x (valFits_nonUsize hres x) hkr

/-- An `.ok n` checked `usize` result fits when `n < 2 ^ width.bits`. -/
private theorem valFits_checked_usize_ok {width : Width} {n : usize} (h : n < 2 ^ width.bits) :
    ValFits width (checkedResult .usize) (.ok n) := by
  simp [ValFits, Code.ty, Code.val, Data.ty, Data.toVal, Core.Ty.admits, Core.TyList.admitsAt,
    Core.Scalar.size, h]

/-- Preconditions for width-fitting preservation across `checkedK`. This is a mix: `post` is data
and the remaining fields are evidence. -/
private structure CheckedKFitsPre (width : Width) (call : CheckedKCall) where
  /-- the postcondition proved about `call.cont.answer` -/
  post : call.cont.answerTy → Prop
  /-- the left operand fits `width` -/
  lhsFits : ValFits width call.spec.scalar.code call.args.lhs
  /-- the continuation preserves `post` on fitting results -/
  kontFits :
    ∀ x,
      ValFits width (checkedResult call.spec.scalar) x →
        call.cont.kont x = some call.cont.answer → post call.cont.answer

/-- Every checked-operation result for a non-`usize` scalar fits at every target width. -/
private theorem valFits_checked_nonUsize {width : Width} {s : Core.Scalar} (hs : s ≠ .usize)
    (x : (checkedResult s).lean) : ValFits width (checkedResult s) x := by
  unfold ValFits
  cases s with
  | usize => exact absurd rfl hs
  | _ =>
    cases x with
    | err _ =>
      simp_all [Code.ty, Code.val, Data.ty, Data.toVal, Core.Ty.admits, Core.TyList.admitsAt]
    | ok v =>
      have hv := valFits_scalar.mp (valFits_nonUsize (width := width) hs v)
      simp_all [Code.ty, Code.val, Data.ty, Data.toVal, Core.Ty.admits, Core.TyList.admitsAt,
        Core.Scalar.nat, Core.Scalar.size]

/-- A successful `checkedK` call with fitting left operand preserves `pre.post`. -/
private theorem checkedK_den_fits (width : Width) (call : CheckedKCall)
    (pre : CheckedKFitsPre width call) (ran : call.Ran) : pre.post call.cont.answer := by
  cases call with
  | mk spec args cont =>
    cases spec with
    | mk op scalar =>
      by_cases hs : scalar = .usize
      · subst hs
        have ha := valFits_scalar.mp pre.lhsFits
        unfold CheckedKCall.Ran at ran
        dsimp only at ran
        cases op <;> simp only [checkedK] at ran
        case add | mul =>
          simp only [Op.add, Op.mul, Scalar.toNat, Scalar.bound, id] at ran
          obtain ⟨v, hv, hkr⟩ := Option.bind_eq_some_iff.mp ran
          obtain ⟨hc, rfl⟩ := ite_throw_eq_some hv
          exact pre.kontFits (.ok _) (valFits_checked_usize_ok (usize_lt_pow_bits hc)) hkr
        case sub =>
          split at ran
          · exact
              pre.kontFits (.ok _)
                (valFits_checked_usize_ok (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha)) ran
          · exact pre.kontFits (.err ()) rfl ran
      · obtain ⟨x, _, hkr⟩ := checkedK_some width ⟨⟨op, scalar⟩, args, cont⟩ ran
        exact pre.kontFits x (valFits_checked_nonUsize hs x) hkr

/-- Preconditions for width-fitting preservation across `unK`. This is a mix: `post` is data and
`kontFits` is evidence. -/
private structure UnKFitsPre (width : Width) (call : UnKCall) where
  /-- the postcondition proved about `call.cont.answer` -/
  post : call.cont.answerTy → Prop
  /-- the continuation preserves `post` on fitting results -/
  kontFits :
    ∀ x,
      ValFits width (unResult call.spec.op call.spec.scalar).code x →
        call.cont.kont x = some call.cont.answer → post call.cont.answer

/-- A successful `unK .toUsize` call preserves `pre.post`. -/
private theorem unK_den_fits_toUsize {width : Width} (call : UnKCall)
    (hop : call.spec.op = .toUsize) (pre : UnKFitsPre width call) (ran : call.Ran) :
    pre.post call.cont.answer := by
  have h32 := pow32_le width
  cases call with
  | mk spec arg cont =>
    cases spec with
    | mk op scalar =>
      dsimp only at hop
      subst hop
      unfold UnKCall.Ran at ran
      dsimp only at ran
      cases scalar <;> simp only [unK, reduceCtorEq] at ran
      all_goals try contradiction
      · simp only [Op.wordToUsize] at ran
        obtain ⟨v, hv, hkr⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨hc, rfl⟩ := ite_throw_eq_some hv
        refine pre.kontFits _ (valFits_scalar.mpr ?_) hkr
        simpa only [unResult, Core.Scalar.nat, Core.Scalar.size] using
          usize_lt_pow_bits (width := width)
            (by
              simp only [sizeMax] at hc ⊢
              omega)
      · have : arg.toNat < 256 := arg.toNat_lt_size
        exact
          pre.kontFits _
            (valFits_scalar.mpr
              (by
                simp only [Core.Scalar.nat, Core.Scalar.size]
                omega))
            ran

/-- A successful `unK (.conv .usize)` call preserves `pre.post`. -/
private theorem unK_den_fits_conv_usize {width : Width} (call : UnKCall)
    (hop : call.spec.op = .conv .usize) (pre : UnKFitsPre width call) (ran : call.Ran) :
    pre.post call.cont.answer := by
  have h32 := pow32_le width
  cases call with
  | mk spec arg cont =>
    cases spec with
    | mk op scalar =>
      dsimp only at hop
      subst hop
      unfold UnKCall.Ran at ran
      dsimp only at ran
      cases scalar <;> simp only [unK, reduceCtorEq] at ran
      all_goals try contradiction
      · simp only [Op.i64ToUsize] at ran
        obtain ⟨v, hv, hkr⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨hc, rfl⟩ := ite_throw_eq_some hv
        refine pre.kontFits _ (valFits_scalar.mpr ?_) hkr
        simpa only [unResult, Core.Scalar.nat, Core.Scalar.size] using
          usize_lt_pow_bits (width := width)
            (by
              simp only [sizeMax] at hc ⊢
              omega)
      · have : arg.toNat < 4294967296 := arg.toNat_lt_size
        exact
          pre.kontFits _
            (valFits_scalar.mpr
              (by
                simp only [Core.Scalar.nat, Core.Scalar.size]
                omega))
            ran
      · simp only [Op.i32ToUsize] at ran
        obtain ⟨v, hv, hkr⟩ := Option.bind_eq_some_iff.mp ran
        obtain ⟨hc, rfl⟩ := ite_throw_eq_some hv
        have := Int32.toInt_lt arg
        exact
          pre.kontFits _
            (valFits_scalar.mpr
              (by
                simp only [Core.Scalar.nat, Core.Scalar.size]
                omega))
            hkr

/-- A successful `unK` call preserves `pre.post`. -/
private theorem unK_den_fits (width : Width) (call : UnKCall) (pre : UnKFitsPre width call)
    (ran : call.Ran) : pre.post call.cont.answer := by
  cases call with
  | mk spec arg cont =>
    cases spec with
    | mk op scalar =>
      by_cases hres : unResult op scalar = .usize
      · cases op with
        | toUsize => exact unK_den_fits_toUsize ⟨⟨.toUsize, scalar⟩, arg, cont⟩ rfl pre ran
        | conv t =>
          have ht : t = .usize := by simpa [unResult] using hres
          subst ht
          exact unK_den_fits_conv_usize ⟨⟨.conv .usize, scalar⟩, arg, cont⟩ rfl pre ran
        | convW t =>
          have ht : t = .usize := by simpa [unResult] using hres
          subst ht
          unfold UnKCall.Ran at ran
          cases scalar <;> simp [unK] at ran
        | not =>
          unfold UnKCall.Ran at ran
          cases scalar <;> simp_all [unResult, unK]
        | toU64
        | toU8
        | toU8W => simp_all [unResult]
      · obtain ⟨x, _, hkr⟩ := unK_some width ⟨⟨op, scalar⟩, arg, cont⟩ ran
        exact pre.kontFits x (valFits_nonUsize hres x) hkr

/-- Inputs and preconditions for width-fitting preservation across `Place.getK`. This is a mix:
`fs` and `fk` are data and `tyOk`, `ran` are evidence. -/
private structure PlaceGetFitsIn (width : Width) {scope : List Code} {c : Code}
    (p : Place scope c) where
  /-- the place passes the static type check -/
  tyOk : p.tyOk = true
  /-- the fitting input store -/
  fs : FitStore width scope
  /-- the fitting-preserving continuation -/
  fk : FitsKont c.lean (ValFits width c)
  /-- `Place.getK` succeeded with `fk.answer` -/
  ran : p.getK fs.store fk.kont = some fk.answer

/-- Reading a well-typed place from a fitting store via `Place.getK` preserves `inp.fk.post`. -/
private theorem Place.getK_fits {width : Width} {scope : List Code} {c : Code} (p : Place scope c)
    (inp : PlaceGetFitsIn width p) : inp.fk.post inp.fk.answer := by
  induction p with
  | var _ v => exact inp.fk.preserves _ (v.get_fits inp.fs.fits) inp.ran
  | deref _ _ target _ => exact inp.fk.preserves _ (target.get_fits inp.fs.fits) inp.ran
  | field _ f ih =>
    have hty := inp.tyOk
    simp only [Place.tyOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hty
    exact
      ih
        ⟨hty.1.1, inp.fs,
          ⟨inp.fk.answerTy, inp.fk.post, fun x => inp.fk.kont (f.get x), inp.fk.answer, fun x hx =>
            inp.fk.preserves _ (f.get_fits ⟨hty.1.2, hty.2⟩ ⟨x, hx⟩)⟩,
          inp.ran⟩
  | elem _ i ih =>
    have hty := inp.tyOk
    simp only [Place.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    exact
      ih
        ⟨hty.1, inp.fs,
          ⟨inp.fk.answerTy, inp.fk.post, fun a => bind (Op.idx a (i.den inp.fs.store)) inp.fk.kont,
            inp.fk.answer, fun a harr hka => by
            simp only [Op.idx] at hka
            obtain ⟨v, hv, hkx⟩ := Option.bind_eq_some_iff.mp hka
            obtain ⟨hlt, rfl⟩ := dite_throw_eq_some hv
            exact inp.fk.preserves _ (arr_get_fits ⟨a, hty.2, harr⟩ ⟨_, hlt⟩) hkx⟩,
          inp.ran⟩
  | span _ sv base flds _ i =>
    have hty := inp.tyOk
    simp only [Place.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    obtain ⟨v, hv, hkx⟩ := Option.bind_eq_some_iff.mp inp.ran
    obtain ⟨_, hin, rfl⟩ :=
      spanIdx_eq_some ⟨flds.get (base.get inp.fs.store), sv.get inp.fs.store, i.den inp.fs.store⟩ hv
    exact
      inp.fk.preserves _
        (arr_get_fits
          ⟨flds.get (base.get inp.fs.store), hty.2,
            flds.get_fits hty.1 ⟨_, base.get_fits inp.fs.fits⟩⟩
          ⟨_, hin⟩)
        hkx

/-- Inputs and preconditions for width-fitting preservation across `Place.setK`. This is a mix:
`fs`, `newVal`, and `fk` are data and `tyOk`, `ran` are evidence. -/
private structure PlaceSetFitsIn (width : Width) {scope : List Code} {c : Code}
    (p : Place scope c) where
  /-- the place passes the static type check -/
  tyOk : p.tyOk = true
  /-- the fitting input store -/
  fs : FitStore width scope
  /-- the fitting replacement value -/
  newVal : FitVal width c
  /-- the fitting-preserving continuation -/
  fk : FitsKont (Store scope) (StoreFits width)
  /-- `Place.setK` succeeded with `fk.answer` -/
  ran : p.setK fs.store newVal.val fk.kont = some fk.answer

/-- Updating a well-typed place in a fitting store with a fitting value via `Place.setK` preserves
`inp.fk.post`. -/
private theorem Place.setK_fits {width : Width} {scope : List Code} {c : Code} (p : Place scope c)
    (inp : PlaceSetFitsIn width p) : inp.fk.post inp.fk.answer := by
  induction p with
  | var _ v => exact inp.fk.preserves _ (v.set_fits inp.fs.fits inp.newVal.fits) inp.ran
  | deref _ _ target _ =>
    exact inp.fk.preserves _ (target.set_fits inp.fs.fits inp.newVal.fits) inp.ran
  | field base f ih =>
    have hty := inp.tyOk
    simp only [Place.tyOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hty
    exact
      base.getK_fits
        ⟨hty.1.1, inp.fs,
          ⟨inp.fk.answerTy, inp.fk.post, fun x =>
            f.setK x inp.newVal.val fun x' => base.setK inp.fs.store x' inp.fk.kont, inp.fk.answer,
            fun x hx hkx =>
              let ⟨z, hz, hkz⟩ := f.setK_val x inp.newVal.val _ hkx
              ih
              ⟨hty.1.1, inp.fs,
                ⟨z,
                  valFits_of_set_field ⟨f.idx, x, inp.newVal.val, z, hx, inp.newVal.fits, hz⟩
                    ⟨hty.1.2, hty.2⟩⟩,
                inp.fk, hkz⟩⟩,
          inp.ran⟩
  | elem base i ih =>
    have hty := inp.tyOk
    simp only [Place.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    exact
      base.getK_fits
        ⟨hty.1, inp.fs,
          ⟨inp.fk.answerTy, inp.fk.post, fun a =>
            bind (Op.set a (i.den inp.fs.store) inp.newVal.val) fun a' =>
              base.setK inp.fs.store a' inp.fk.kont,
            inp.fk.answer, fun a harr hka => by
            simp only [Op.set] at hka
            obtain ⟨a', ha', hkz⟩ := Option.bind_eq_some_iff.mp hka
            obtain ⟨hlt, rfl⟩ := dite_throw_eq_some ha'
            exact
              ih
                ⟨hty.1, inp.fs, ⟨_, arr_set_fits ⟨a, hty.2, harr⟩ ⟨_, hlt⟩ inp.newVal⟩, inp.fk,
                  hkz⟩⟩,
          inp.ran⟩
  | span _ sv base flds _ i =>
    have hty := inp.tyOk
    simp only [Place.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    obtain ⟨a', ha', hk1⟩ := Option.bind_eq_some_iff.mp inp.ran
    obtain ⟨_, hin, rfl⟩ :=
      spanSet_eq_some ⟨flds.get (base.get inp.fs.store), sv.get inp.fs.store, i.den inp.fs.store⟩
        ha'
    exact
      flds.setK_fits
        ⟨hty.1, ⟨_, base.get_fits inp.fs.fits⟩,
          ⟨_,
            arr_set_fits
              ⟨flds.get (base.get inp.fs.store), hty.2,
                flds.get_fits hty.1 ⟨_, base.get_fits inp.fs.fits⟩⟩
              ⟨_, hin⟩ inp.newVal⟩,
          ⟨inp.fk.answerTy, inp.fk.post, fun r => inp.fk.kont (base.set inp.fs.store r),
            inp.fk.answer, fun r hz => inp.fk.preserves _ (base.set_fits inp.fs.fits hz)⟩,
          hk1⟩

/-- Reading well-typed call arguments from a fitting store via `Args.storeK` preserves `fk.post`. -/
private theorem Args.storeK_fits {width : Width} {scope : List Code} :
    ∀ {ps : List Param} (args : Args scope ps),
      args.tyOk = true →
        ∀ {s : Store scope},
          StoreFits width s →
            ∀ (fk : FitsKont (Store (Param.codes ps)) (StoreFits width)),
              args.storeK s fk.kont = some fk.answer → fk.post fk.answer
  | _, .nil, _, _, _, fk, h => fk.preserves () trivial h
  | _, .val a rest, hty, _, hs, fk, h =>
    rest.storeK_fits hty hs
      ⟨fk.answerTy, fk.post, fun xs => fk.kont (a.den _, xs), fk.answer, fun xs hxs =>
        fk.preserves (a.den _, xs) ⟨a.den_fits width hs, hxs⟩⟩
      h
  | _, .ref _ p rest, hty, _, hs, fk, h =>
    let ⟨hp, hr⟩ := and_true_pair hty
    p.getK_fits
      ⟨(and_true_pair hp).1, ⟨_, hs⟩,
        ⟨fk.answerTy, fk.post, fun x => rest.storeK _ fun xs => fk.kont (x, xs), fk.answer,
          fun x hx =>
          rest.storeK_fits hr hs
            ⟨fk.answerTy, fk.post, fun xs => fk.kont (x, xs), fk.answer, fun xs hxs =>
              fk.preserves (x, xs) ⟨hx, hxs⟩⟩⟩,
        h⟩
  | _, .span _ _ base fs _ rest, hty, _, hs, fk, h => by
    obtain ⟨hp, hr⟩ := and_true_pair hty
    obtain ⟨x, hx, hk1⟩ := Option.bind_eq_some_iff.mp h
    have hxf : ValFits width (Code.slice _) x := by
      obtain ⟨-, rfl⟩ := Op.sliceArr_eq_some.mp hx
      exact
        valFits_slice_iff.mpr fun e he =>
          valFits_arr_iff.mp (fs.get_fits (and_true_pair hp).1 ⟨_, base.get_fits hs⟩) e
            (List.mem_of_mem_drop (List.mem_of_mem_take he))
    exact
      rest.storeK_fits hr hs
        ⟨fk.answerTy, fk.post, fun xs => fk.kont (x, xs), fk.answer, fun xs hxs =>
          fk.preserves (x, xs) ⟨hxf, hxs⟩⟩
        hk1

/-- Writing back fitting final values for well-typed arguments via `Args.writeK` preserves
`fk.post`. -/
private theorem Args.writeK_fits {width : Width} {scope : List Code} {s0 : Store scope} :
    ∀ {ps : List Param} (args : Args scope ps),
      args.tyOk = true →
        ∀ {s : Store scope} {ys : Store (Param.finals ps)},
          StoreFits width s →
            StoreFits width ys →
            ∀ (fk : FitsKont (Store scope) (StoreFits width)),
              args.writeK s0 s ys fk.kont = some fk.answer → fk.post fk.answer
  | _, .nil, _, _, _, hs, _, fk, h => fk.preserves _ hs h
  | _, .val _ rest, hty, _, _, hs, hys, fk, h => rest.writeK_fits hty hs hys fk h
  | _, .ref false _ rest, hty, _, _, hs, hys, fk, h | _, .span false sv base flds loc rest, hty, _,
    _, hs, hys, fk, h => rest.writeK_fits (and_true_pair hty).2 hs hys fk h
  | _, .ref true p rest, hty, _, _, hs, hys, fk, h =>
    let ⟨hp, hr⟩ := and_true_pair hty
    p.setK_fits
      ⟨(and_true_pair hp).1, ⟨_, hs⟩, ⟨_, hys.1⟩,
        ⟨fk.answerTy, fk.post, fun s' => rest.writeK s0 s' _ fk.kont, fk.answer, fun _ hs1 =>
          rest.writeK_fits hr hs1 hys.2 fk⟩,
        h⟩
  | _, .span true sv base flds loc rest, hty, s, ys, hs, hys, fk, h => by
    obtain ⟨hp, hr⟩ := and_true_pair hty
    obtain ⟨a', ha', hk1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, ha''⟩ := Op.splice_eq_some.mp ha'
    let hspec : SpliceSpec _ _ :=
      ⟨flds.get (base.get s), ys.1, sv.get s0, a', by
        rw [← ha'']
        rfl⟩
    exact
      flds.setK_fits
        ⟨(and_true_pair hp).1, ⟨_, base.get_fits hs⟩,
          ⟨a',
            arr_splice_fits hspec (flds.get_fits (and_true_pair hp).1 ⟨_, base.get_fits hs⟩) hys.1⟩,
          ⟨fk.answerTy, fk.post, fun r => rest.writeK s0 (base.set s r) ys.2 fk.kont, fk.answer,
            fun r hz => rest.writeK_fits hr (base.set_fits hs hz) hys.2 fk⟩,
          hk1⟩

/-- For any non-by-reference type, `admitsPassed` coincides with `Core.Ty.admits`. -/
private theorem admitsPassed_of_not_byRef {width : Width} {ty : Core.Ty} (h : ty.isByRef = false)
    {v : Val} : Core.Ty.admitsPassed width ty v = ty.admits width v := by
  cases ty <;> simp_all [Core.Ty.isByRef, Core.Ty.admitsPassed]

/-- For a slice parameter, `admitsPassed` is equivalent to `ValFits`. -/
private theorem admitsPassed_slice_iff {width : Width} {e : Bool} {c : Code}
    {x : (Code.slice c).lean} :
    (Core.Ty.slice e c.ty).admitsPassed width ((Code.slice c).val x) = true ↔
      ValFits width (Code.slice c) x := by
  simp only [Core.Ty.admitsPassed, slice_val, valFits_slice_iff, List.all_eq_true, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- Parameter shape guaranteed by `Args.tyOk` and `Param.wf` at a call site. -/
private def Param.okForCall : Param → Prop
  | .val c => c.ty.isByRef = false
  | .ref _ c inner _ => c.ty.isByRef = false ∧ inner = c
  | .slice _ elem inner _ => inner = Code.slice elem

/-- For any parameter satisfying `Param.okForCall`, `admitsPassed` is equivalent to `ValFits`. -/
private theorem param_admitsPassed_iff {width : Width} {p : Param} {x : p.code.lean}
    (h : p.okForCall) : p.ty.admitsPassed width (p.code.val x) = true ↔ ValFits width p.code x := by
  cases p with
  | val _ =>
    simp only [Param.ty, Param.code, admitsPassed_of_not_byRef h]
    exact (valFits_of_not_byRef h).symm
  | ref excl c inner enter => exact (valFits_of_not_byRef h.1).symm
  | slice excl elem inner enter => exact admitsPassed_slice_iff

/-- Every parameter in a well-formed, `Args.tyOk` argument list satisfies `Param.okForCall`. -/
private theorem Args.params_okForCall {scope : List Code} :
    ∀ {ps : List Param} (args : Args scope ps),
      Param.wf ps = true → args.tyOk = true → ∀ p ∈ ps, p.okForCall
  | _, .nil, _, _, _, h => by cases h
  | _, .val _ rest, wf, hty, _, h => by
    simp only [Param.wf, List.all_cons, Param.byValueOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    rcases List.mem_cons.mp h with rfl | hmem
    · exact wf.1
    · exact rest.params_okForCall wf.2 hty _ hmem
  | _, .ref _ _ rest, wf, hty, _, h => by
    simp only [Param.wf, List.all_cons, Args.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf hty
    rcases List.mem_cons.mp h with rfl | hmem
    · exact ⟨hty.1.2, rfl⟩
    · exact rest.params_okForCall wf.2 hty.2 _ hmem
  | _, .span excl sv base fs loc rest, wf, hty, _, h => by
    simp only [Param.wf, List.all_cons, Args.tyOk, Bool.and_eq_true] at wf hty
    rcases List.mem_cons.mp h with rfl | hmem
    · rfl
    · exact rest.params_okForCall wf.2 hty.2 _ hmem

/-- A fitting argument store over `okForCall` parameters satisfies `Core.admitsArgList`. -/
private theorem admitsArgList_of_storeFits (width : Width) :
    ∀ {ps : List Param} (xs : Store (Param.codes ps)),
      (∀ p ∈ ps, p.okForCall) →
        StoreFits width xs → Core.admitsArgList width (ps.map Param.ty) xs.cells = true
  | [], _, _, _ => rfl
  | p :: _, xs, hnr, hxs => by
    simp only [List.map_cons, Param.cells_codes, Core.admitsArgList, Bool.and_eq_true]
    exact
      ⟨(param_admitsPassed_iff (hnr p (.head _))).mpr hxs.1,
        admitsArgList_of_storeFits width xs.2 (fun q hq => hnr q (.tail _ hq)) hxs.2⟩

/-- Final values accepted by `Core.admitsFinalList` over `okForCall` parameters satisfy
`StoreFits`. -/
private theorem finals_fits_of_admitsFinalList (width : Width) :
    ∀ {ps : List Param} (xs : Store (Param.codes ps)) (fs : Store (Param.finals ps)),
      (∀ p ∈ ps, p.okForCall) →
        Core.admitsFinalList width (ps.map Param.ty) xs.cells fs.cells = true → StoreFits width fs
  | [], _, _, _, _ => trivial
  | .val c :: _, xs, fs, hnr, hadm => by
    have hex : c.ty.isExclusive = false := by
      have := hnr (.val c) (.head _)
      cases h : c.ty <;> simp_all [Param.okForCall, Core.Ty.isByRef, Core.Ty.isExclusive]
    simp only [List.map_cons, Param.ty, Param.cells_codes, Core.admitsFinalList, hex,
      Bool.false_eq_true, ↓reduceIte] at hadm
    exact finals_fits_of_admitsFinalList width xs.2 fs (fun q hq => hnr q (.tail _ hq)) hadm
  | .ref false .. :: _, xs, fs, hnr, hadm | .slice false .. :: _, xs, fs, hnr, hadm => by
    simp only [List.map_cons, Param.ty, Param.cells_codes, Core.admitsFinalList,
      Core.Ty.isExclusive, Bool.false_eq_true, ↓reduceIte] at hadm
    exact finals_fits_of_admitsFinalList width xs.2 fs (fun q hq => hnr q (.tail _ hq)) hadm
  | .ref true c inner _ :: ps, xs, fs, hnr, hadm => by
    obtain ⟨hnb, heq⟩ := hnr _ (.head _)
    subst inner
    have hfs : fs.cells = c.val fs.1 :: Store.cells (codes := Param.finals ps) fs.2 := rfl
    simp only [List.map_cons, Param.ty, Param.cells_codes, Core.admitsFinalList,
      Core.Ty.isExclusive, ↓reduceIte, hfs, Core.Ty.admitsPassed, Bool.and_eq_true] at hadm
    exact
      ⟨(valFits_of_not_byRef hnb).mpr hadm.1.1,
        finals_fits_of_admitsFinalList width xs.2 fs.2 (fun q hq => hnr q (.tail _ hq)) hadm.2⟩
  | .slice true e inner _ :: ps, xs, fs, hnr, hadm => by
    have heq : inner = Code.slice e := hnr _ (.head _)
    subst inner
    have hfs : fs.cells = (Code.slice e).val fs.1 :: Store.cells (codes := Param.finals ps) fs.2 :=
      rfl
    simp only [List.map_cons, Param.ty, Param.cells_codes, Core.admitsFinalList,
      Core.Ty.isExclusive, ↓reduceIte, hfs, Bool.and_eq_true] at hadm
    exact
      ⟨admitsPassed_slice_iff.mp hadm.1.1,
        finals_fits_of_admitsFinalList width xs.2 fs.2 (fun q hq => hnr q (.tail _ hq)) hadm.2⟩

/-- Start offset and subtracted lower bound for constructing a fitting subspan. This is data. -/
private structure SpanSliceOffset where
  /-- the resulting span's start index -/
  start : Nat
  /-- the lower bound subtracted from `hi` to obtain the length -/
  lo : Nat

/-- A span whose length is `hi.den fs.store - offset.lo` fits at `width` whenever `fs` fits at
`width`. -/
private theorem valFits_span_sub {width : Width} {scope : List Code} {spec : SpanSpec}
    (fs : FitStore width scope) (offset : SpanSliceOffset)
    (hi : Atom scope (Core.Scalar.code .usize)) :
    ValFits width spec.code
      ({ start := offset.start, len := hi.den fs.store - offset.lo : Span }) :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (valFits_scalar.mp (hi.den_fits width fs.fits))

/-- Every loop counter index below a fitting upper bound `hi` fits `ty.code` at `width`. -/
private theorem counter_ofNat_fits (width : Width) :
    ∀ (ty : Core.Scalar) {hi : ty.code.lean},
      ValFits width ty.code hi →
        ∀ (i : Nat), i < ty.nat hi → ValFits width ty.code (@Counter.ofNat _ ty.counter i)
  | .usize, _, hhi, _, hlt => valFits_scalar.mpr (Nat.lt_trans hlt (valFits_scalar.mp hhi))
  | .u8, _, _, _, _ | .u32, _, _, _, _ | .u64, _, _, _, _ | .i32, _, _, _, _ | .i64, _, _, _, _ |
    .bool, _, _, _, _ => valFits_nonUsize (by decide) _

/-- `Loop.iterate` preserves a loop invariant `Inv` and establishes `RetFits` on any returned value
when each step preserves them. -/
private theorem iterate_fits {α ρ β : Type} [Counter α] {Inv : β → Prop} {RetFits : ρ → Prop}
    (body : α → β → Option (Loop.Step ρ β)) :
    ∀ (count lo : Nat) (s : β) {ret? : Option ρ} {p : β},
      (∀ i s',
          lo ≤ i →
            i < lo + count →
            Inv s' →
            ∀ step,
              body (Counter.ofNat i) s' = some step →
                match step with
                | .next s'' | .brk s'' => Inv s''
                | .ret v s'' => RetFits v ∧ Inv s'') →
        Inv s →
        Loop.iterate (fun i s => body (Counter.ofNat i) s) count lo s = some (ret?, p) →
        Inv p ∧ (∀ v, ret? = some v → RetFits v)
  | 0, _, s, _, _, _, hinv, h => by
    cases h
    exact ⟨hinv, nofun⟩
  | count + 1, lo, s, _, _, hstep, hinv, h => by
    simp only [Loop.iterate] at h
    cases hb : body (Counter.ofNat lo) s with
    | none =>
      rw [hb] at h
      cases h
    | some step =>
      rw [hb] at h
      have hs' := hstep lo s (Nat.le_refl _) (by omega) hinv step hb
      cases step with
      | next s'' =>
        exact
          iterate_fits body count (lo + 1) s'' (fun i s' _ _ => hstep i s' (by omega) (by omega))
            hs' h
      | brk _ =>
        cases h
        exact ⟨hs', nofun⟩
      | ret _ _ =>
        cases h
        exact
          ⟨hs'.2, fun _ hv => by
            cases hv
            exact hs'.1⟩

/-- A continuation preserves `P` when every branch fed a fitting store and value produces an answer
satisfying `P`. This is proof-only evidence. -/
private structure Kont.PreservesFits (width : Width) {result : Code} {scope : List Code} {c : Code}
    {A : Type} (k : Kont result scope c A) (P : A → Prop) : Prop where
  /-- the `return` continuation preserves `P` on fitting store and return value -/
  ret : ∀ {s w x a}, StoreFits width s → ValFits width result x → k.ret s w x = some a → P a
  /-- the `break` continuation preserves `P` on a fitting store -/
  brk : ∀ {s w a}, StoreFits width s → k.brk s w = some a → P a
  /-- the `continue` continuation preserves `P` on a fitting store -/
  cont : ∀ {s w a}, StoreFits width s → k.cont s w = some a → P a
  /-- the normal continuation preserves `P` on fitting store and expression value -/
  next : ∀ {s w x a}, StoreFits width s → ValFits width c x → k.next s w x = some a → P a

/-- Evaluation context, callee fits agreement, and context fits invariant for width-fitting
preservation. This is a mix: `ctx` is data and `agreeFits`, `ctxFits` are evidence. -/
private structure FitsSetting (callees : List Callee) where
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- every callee agrees with its normal form and preserves `ValFits` and `StoreFits` -/
  agreeFits : CalleesAgreeFits ctx.width ctx.env callees
  /-- every context call preserves type admission -/
  ctxFits : CtxFits ctx

/-- Callees, return code, scope, evaluation context, callee fits agreement, and context fits
invariant for width-fitting preservation. This is a mix: `callees`, `result`, `scope`, and `ctx`
are data and `agreeFits`, `ctxFits` are evidence. -/
private structure FitsEnv where
  /-- the functions the body may call -/
  callees : List Callee
  /-- the function's return code -/
  result : Code
  /-- the current variable scope -/
  scope : List Code
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- every callee agrees with its normal form and preserves `ValFits` and `StoreFits` -/
  agreeFits : CalleesAgreeFits ctx.width ctx.env callees
  /-- every context call preserves type admission -/
  ctxFits : CtxFits ctx

/-- Postcondition, input store, world, continuation, answer, and fitting invariants for one
width-fitting run of a typed term. This is a mix: `answerTy`, `post`, `store`, `world`, `kont`, and
`answer` are data and `storeFits`, `kontFits` are evidence. -/
private structure FitsRun (width : Width) (result : Code) (scope : List Code) (c : Code) where
  /-- the continuation's result type -/
  answerTy : Type
  /-- the postcondition proved about the final answer -/
  post : answerTy → Prop
  /-- the input store -/
  store : Store scope
  /-- the input world -/
  world : World
  /-- the continuation -/
  kont : Kont result scope c answerTy
  /-- the answer produced by `Exp.den` -/
  answer : answerTy
  /-- every value in `store` fits `width` -/
  storeFits : StoreFits width store
  /-- every continuation branch preserves `post` on fitting inputs -/
  kontFits : kont.PreservesFits width post

/-- Replaces the `next` branch of a `FitsRun` while keeping its `ret`, `brk`, and `cont` branches. -/
private def FitsRun.withNext {width : Width} {result c d : Code} {scope : List Code}
    (run : FitsRun width result scope c) (next : Store scope → World → d.lean → Option run.answerTy)
    (hn : ∀ {s w x a}, StoreFits width s → ValFits width d x → next s w x = some a → run.post a) :
    FitsRun width result scope d :=
  ⟨run.answerTy, run.post, run.store, run.world, run.kont.withNext next, run.answer, run.storeFits,
    ⟨run.kontFits.ret, run.kontFits.brk, run.kontFits.cont, hn⟩⟩

/-- Lifts a `FitsRun` under one newly bound fitting value `x`. -/
private abbrev FitsRun.under {width : Width} {result c d : Code} {scope : List Code}
    (run : FitsRun width result scope c) (x : FitVal width d) :
    FitsRun width result (d :: scope) c :=
  ⟨run.answerTy, run.post, (x.val, run.store), run.world, run.kont.under, run.answer,
    ⟨x.fits, run.storeFits⟩,
    ⟨fun hs hx => run.kontFits.ret hs.2 hx, fun hs => run.kontFits.brk hs.2, fun hs =>
      run.kontFits.cont hs.2, fun hs hx => run.kontFits.next hs.2 hx⟩⟩

/-- Whether a joined branch's carried value fits `width`. -/
private def JoinValFits (width : Width) {result c : Code} :
    (returns leaves : Bool) → joinVal returns leaves result c → Prop
  | _, true, .inl (.ret x) | true, false, .inl x => ValFits width result x
  | _, true, .inl .brk | _, true, .inl .cont => True
  | _, true, .inr x | true, false, .inr x | false, false, x => ValFits width c x

/-- Carried join outcome paired with its carried variables, evidence that its variables and value
fit `width`, and evidence that `afterJoin` succeeds. This is a mix: `vars` and `carried` are data
and the remaining fields are evidence. -/
private structure JoinFitsPost {width : Width} {result c : Code} {scope cs : List Code}
    (mode : JoinMode) (run : FitsRun width result scope c) where
  /-- the variables carried out of the join -/
  vars : Vars scope cs
  /-- the carried join value and variable tuple -/
  carried : Carried mode.world (joinVal mode.returns mode.leaves result c × Tuple cs)
  /-- the carried variable tuple fits `width` -/
  tupleFits : StoreFits width (Tuple.toStore carried.val.2)
  /-- the carried branch outcome value fits `width` -/
  valFits : JoinValFits width mode.returns mode.leaves carried.val.1
  /-- `afterJoin` succeeds on `carried` and yields `run.answer` -/
  afterEq :
    afterJoin mode.returns mode.leaves carried.val.1
        (run.kont.ret (vars.restore (Tuple.toStore carried.val.2) run.store)
          (carried.world run.world))
        (run.kont.brk (vars.restore (Tuple.toStore carried.val.2) run.store)
          (carried.world run.world))
        (run.kont.cont (vars.restore (Tuple.toStore carried.val.2) run.store)
          (carried.world run.world))
        (run.kont.next (vars.restore (Tuple.toStore carried.val.2) run.store)
          (carried.world run.world)) =
      some run.answer

/-- Dispatching a fitting carried join value through `afterJoin` preserves `run.post`. -/
private theorem join_fits_post {width : Width} {result c : Code} {scope cs : List Code}
    {mode : JoinMode} (run : FitsRun width result scope c) (jp : JoinFitsPost (cs := cs) mode run) :
    run.post run.answer := by
  cases mode with
  | mk returns leaves
    world =>
    have hs' := jp.vars.restore_fits jp.tupleFits run.storeFits
    have hp1 := jp.valFits
    have hrest := jp.afterEq
    cases leaves <;> cases returns
    · exact run.kontFits.next hs' hp1 hrest
    · rcases h : jp.carried.val.1 with _ | _ <;> rw [h] at hp1 hrest
      · exact run.kontFits.ret hs' hp1 hrest
      · exact run.kontFits.next hs' hp1 hrest
    all_goals
      rcases h : jp.carried.val.1 with (_ | _ | _) | _ <;> rw [h] at hp1 hrest
      · exact run.kontFits.ret hs' hp1 hrest
      · exact run.kontFits.brk hs' hrest
      · exact run.kontFits.cont hs' hrest
      · exact run.kontFits.next hs' hp1 hrest

/-- Width-fitting preservation statement for a typed expression `t` in `env`. -/
private def FitsAt (env : FitsEnv) {c : Code} (t : Exp env.callees env.result env.scope c) : Prop :=
  t.fitsOk = true →
    ∀ (run : FitsRun env.ctx.width env.result env.scope c),
      t.den env.ctx run.store run.world run.kont = some run.answer → run.post run.answer

/-- A typed expression paired with its `FitsAt` induction hypothesis in `env`. This is a mix: `exp`
is data and `fits` is evidence. -/
private structure FitsExp (env : FitsEnv) (c : Code) where
  /-- the typed expression -/
  exp : Exp env.callees env.result env.scope c
  /-- the width-fitting proof for `exp` -/
  fits : FitsAt env exp

/-- Width-fitting preservation for `Exp.join`. -/
private theorem den_fits_join (env : FitsEnv) {cs : List Code} {c : Code} (vars : Vars env.scope cs)
    (mode : JoinMode) (body : FitsExp env c) :
    FitsAt env (.join vars mode.returns mode.leaves mode.world body.exp) := by
  cases mode with
  | mk returns leaves world =>
    intro hf run h
    rw [Exp.den, joinThen_eq] at h
    obtain ⟨p, hp, hrest⟩ := Option.bind_eq_some_iff.mp h
    rw [Vars.unpick_eq] at hrest
    have hpick :
      ∀ {s' : Store env.scope},
        StoreFits env.ctx.width s' →
          StoreFits env.ctx.width (Tuple.toStore (Tuple.ofStore (vars.pick s'))) :=
      fun hs' => by simpa [Tuple.toStore_ofStore] using vars.pick_fits hs'
    let JoinP : Carried world (joinVal returns leaves env.result c × Tuple cs) → Prop := fun q =>
      StoreFits env.ctx.width (Tuple.toStore q.val.2) ∧
        JoinValFits env.ctx.width returns leaves q.val.1
    have hjk : (Kont.join vars returns leaves world).PreservesFits env.ctx.width JoinP := by
      refine ⟨fun hs' hx hret => ?_, fun hs' hbrk => ?_, fun hs' hcnt => ?_, fun hs' hx hnxt => ?_⟩
      · dsimp only [Kont.join] at hret
        cases leaves <;> cases returns <;>
          simp only [joinRet, reduceCtorEq, pure, Option.some.injEq] at hret
        all_goals
          subst hret
          simp only [JoinP, Carried.val_mk]
          exact ⟨hpick hs', hx⟩
      · dsimp only [Kont.join] at hbrk
        cases leaves <;> simp only [joinLeave, reduceCtorEq, pure, Option.some.injEq] at hbrk
        subst hbrk
        simp only [JoinP, Carried.val_mk]
        exact ⟨hpick hs', trivial⟩
      · dsimp only [Kont.join] at hcnt
        cases leaves <;> simp only [joinLeave, reduceCtorEq, pure, Option.some.injEq] at hcnt
        subst hcnt
        simp only [JoinP, Carried.val_mk]
        exact ⟨hpick hs', trivial⟩
      · cases hnxt
        simp only [JoinP, Carried.val_mk]
        refine ⟨hpick hs', ?_⟩
        cases leaves <;> cases returns <;> exact hx
    have hpfit : JoinP p :=
      body.fits hf
        ⟨_, JoinP, run.store, run.world, Kont.join vars returns leaves world, p, run.storeFits, hjk⟩
        hp
    exact join_fits_post (mode := ⟨returns, leaves, world⟩) run ⟨vars, p, hpfit.1, hpfit.2, hrest⟩

/-- Whether a loop step's carried tuple and optional return value fit at `width`. -/
private def LoopStepFits (width : Width) (result : Code) (returns world : Bool) (cs : List Code) :
    Loop.Step (retCode returns result).lean (Carried world (Tuple cs)) → Prop
  | .next s'' | .brk s'' => StoreFits width (Tuple.toStore s''.val)
  | .ret v s'' =>
    (∀ hret : returns = true, ValFits width result (cast (by simp [retCode, hret]) v)) ∧
      StoreFits width (Tuple.toStore s''.val)

/-- `Kont.loop` preserves `LoopStepFits` whenever fed a fitting store and return value. -/
private theorem kont_loop_preservesFits {width : Width} {result d e : Code} {scope cs : List Code}
    (vars : Vars scope cs) (returns world : Bool) :
    (Kont.loop (result := result) (d := d) (e := e) vars returns world).PreservesFits width
      (LoopStepFits width result returns world cs) := by
  have hpick :
    ∀ {s' : Store (d :: scope)},
      StoreFits width s' → StoreFits width (Tuple.toStore (Tuple.ofStore (vars.pick s'.2))) :=
    fun hs' => by simpa [Tuple.toStore_ofStore] using vars.pick_fits hs'.2
  refine ⟨fun hs' hx hret => ?_, fun hs' hbrk => ?_, fun hs' hcnt => ?_, fun hs' _ hnxt => ?_⟩
  · obtain ⟨_, _, rOut⟩ := retStep_some_eq hret
    rw [rOut.stepEq]
    exact ⟨fun _ => by rwa [rOut.castEq], by simpa [Carried.val_mk] using hpick hs'⟩
  · cases hbrk
    simpa [LoopStepFits, Carried.val_mk] using hpick hs'
  · cases hcnt
    simpa [LoopStepFits, Carried.val_mk] using hpick hs'
  · cases hnxt
    simpa [LoopStepFits, Carried.val_mk] using hpick hs'

/-- Width-fitting preservation for `Exp.loop`. -/
private theorem den_fits_loop (env : FitsEnv) {cs : List Code} {d : Code}
    (head : LoopHead env.scope) (vars : Vars env.scope cs)
    (body : FitsExp { env with scope := head.ty.code :: env.scope } d) :
    FitsAt env (.loop head vars body.exp) := by
  intro hf run h
  obtain ⟨res, hrun, hafter⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ret?, p⟩ := res
  rw [Vars.unpick_eq] at hafter
  simp only [Loop.run] at hrun
  split at hrun
  case isFalse => cases hrun
  case isTrue =>
    letI := head.ty.counter
    let Inv := fun q : Carried head.world (Tuple cs) =>
      StoreFits env.ctx.width (Tuple.toStore q.val)
    let RetFits := fun v : (retCode head.returns env.result).lean =>
      ∀ hret : head.returns = true,
        ValFits env.ctx.width env.result (cast (by simp [retCode, hret]) v)
    have hkp :=
      kont_loop_preservesFits (width := env.ctx.width) (result := env.result) (d := head.ty.code)
        (e := d) vars head.returns head.world
    have ⟨hpfit, hretfit⟩ :=
      iterate_fits (Inv := Inv) (RetFits := RetFits)
        (named head.name fun i q =>
          vars.unpick (Tuple.toStore q.val) run.store fun s' =>
            body.exp.den env.ctx (i, s') (q.world run.world)
              (Kont.loop vars head.returns head.world))
        _ _ _
        (fun i q _ hhi_lt hq step hstep => by
          simp only [named, Vars.unpick_eq] at hstep
          have hcnt :=
            counter_ofNat_fits env.ctx.width head.ty (head.hi.den_fits _ run.storeFits) i
              (lt_of_lt_of_eq (Nat.lt_of_lt_of_le hhi_lt (by omega)) (counter_toNat _ _))
          have hres :=
            body.fits hf
              ⟨_, LoopStepFits env.ctx.width env.result head.returns head.world cs,
                (Counter.ofNat i, vars.restore (Tuple.toStore q.val) run.store), q.world run.world,
                Kont.loop vars head.returns head.world, step,
                ⟨hcnt, vars.restore_fits hq run.storeFits⟩, hkp⟩
              hstep
          cases step <;> exact hres)
        (by simpa [Inv, Carried.val_mk, Tuple.toStore_ofStore] using vars.pick_fits run.storeFits)
        hrun
    let sAfter := vars.restore (Tuple.toStore p.val) run.store
    have hs' := vars.restore_fits hpfit run.storeFits
    let lexit : LoopExit env.result run.answerTy :=
      ⟨run.kont.ret sAfter (p.world run.world), run.kont.next sAfter (p.world run.world) ()⟩
    cases ret? with
    | none =>
      rw [afterLoop_none head.returns lexit] at hafter
      exact run.kontFits.next hs' rfl hafter
    | some v =>
      by_cases hret : head.returns = true
      · rw [afterLoop_true hret v lexit] at hafter
        exact run.kontFits.ret hs' (hretfit v rfl hret) hafter
      · exact
          (cast
                (by
                  rw [Bool.eq_false_iff.mpr hret]
                  rfl)
                v :
              Empty).elim

/-- Width-fitting preservation for `Exp.call`. -/
private theorem den_fits_call (env : FitsEnv) (g : Callee) (mem : g ∈ env.callees)
    (args : Args env.scope g.params) : FitsAt env (.call g mem args) := by
  intro hf run h
  unfold Exp.den Args.withDisjoint at h
  obtain ⟨_, h⟩ := bool_guard_some h
  refine
    args.storeK_fits hf run.storeFits ⟨run.answerTy, run.post, _, run.answer, fun xs hxs hkx => ?_⟩
      h
  obtain ⟨out, hout, hw⟩ := Option.bind_eq_some_iff.mp hkx
  obtain ⟨hres, hfin⟩ := (Fun.apply_agreeFits xs hxs (env.agreeFits.of_mem mem) hout run.world).2
  exact
    args.writeK_fits hf run.storeFits hfin
      ⟨run.answerTy, run.post, fun s' => run.kont.next s' run.world out.result, run.answer,
        fun _ hs' => run.kontFits.next hs' hres⟩
      hw

/-- Width-fitting preservation for `Exp.callFx`. -/
private theorem den_fits_callFx (env : FitsEnv) (g : FxCallee) (args : Args env.scope g.params) :
    FitsAt env (.callFx g args) := by
  intro hf run h
  unfold Exp.den Args.withDisjoint at h
  obtain ⟨_, h⟩ := bool_guard_some h
  simp only [Exp.fitsOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hf
  refine
    args.storeK_fits hf.2 run.storeFits
      ⟨run.answerTy, run.post, _, run.answer, fun xs hxs hkx => ?_⟩ h
  obtain ⟨r, hr, hw⟩ := Option.bind_eq_some_iff.mp hkx
  have hnr := args.params_okForCall g.paramsWf hf.2
  have hadm :=
    env.ctxFits g.callee g.sig xs.cells _ _
      (by
        simpa [Core.Sig.admitsArgs, g.sigParams] using
          admitsArgList_of_storeFits env.ctx.width xs hnr hxs)
      (Effect.call_some hr)
  simp only [Core.Sig.admitsResult, Bool.and_eq_true, g.sigParams, hf.1.1] at hadm
  exact
    args.writeK_fits hf.2 run.storeFits
      (finals_fits_of_admitsFinalList env.ctx.width xs r.1.finals hnr hadm.2)
      ⟨run.answerTy, run.post, fun s' => run.kont.next s' r.2 r.1.result, run.answer, fun _ hs' =>
        run.kontFits.next hs' ((valFits_of_not_byRef hf.1.2).mpr hadm.1)⟩
      hw

/-- Builds a `FitsEnv` from a `FitsSetting`, return code, and variable scope. -/
private abbrev FitsSetting.env {callees : List Callee} (setting : FitsSetting callees)
    (result : Code) (scope : List Code) : FitsEnv :=
  ⟨callees, result, scope, setting.ctx, setting.agreeFits, setting.ctxFits⟩

/-- Width-fitting preservation for `Exp.armsCons`. -/
private theorem den_fits_armsCons (env : FitsEnv) {c d : Code} (head : ArmHead env.scope d)
    (first : FitsExp { env with scope := d :: env.scope } c) (rest : FitsExp env c) :
    FitsAt env (.armsCons head.var head.ctor first.exp rest.exp) := by
  rcases head with ⟨e, v, con⟩
  intro hf run h
  obtain ⟨hfc, hfr⟩ := and_true_pair hf
  obtain ⟨hfcon, hff⟩ := and_true_pair hfc
  rcases
    con.split (v.get run.store)
      (fun p => first.exp.den env.ctx (p, run.store) run.world run.kont.under)
      (fun x => rest.exp.den env.ctx (v.set run.store x) run.world run.kont) with
    ⟨p, hx, hcase⟩ | ⟨_, _, _, _, hcase⟩
  · simp only [Exp.den, hcase] at h
    exact
      first.fits hff
        (run.under ⟨p, con.split_fits hfcon ⟨v.get run.store, p, v.get_fits run.storeFits, hx⟩⟩) h
  · simp only [Exp.den, hcase, Var.set_get] at h
    exact rest.fits hfr run h

/-- Width-fitting preservation for `Exp.bin`. -/
private theorem den_fits_bin (env : FitsEnv) (op : Core.BinOp) (s : Core.Scalar)
    (a b : Atom env.scope s.code) : FitsAt env (.bin op s a b) := fun _ run h =>
  binK_den_fits env.ctx.width
    ⟨⟨op, s⟩, ⟨a.den run.store, b.den run.store⟩,
      ⟨_, run.kont.next run.store run.world, run.answer⟩⟩
    ⟨run.post, a.den_fits _ run.storeFits, b.den_fits _ run.storeFits, fun _ hx =>
      run.kontFits.next run.storeFits hx⟩
    h

/-- Width-fitting preservation for `Exp.checked`. -/
private theorem den_fits_checked (env : FitsEnv) (op : Core.CheckedOp) (s : Core.Scalar)
    (a b : Atom env.scope s.code) : FitsAt env (.checked op s a b) := fun _ run h =>
  checkedK_den_fits env.ctx.width
    ⟨⟨op, s⟩, ⟨a.den run.store, b.den run.store⟩,
      ⟨_, run.kont.next run.store run.world, run.answer⟩⟩
    ⟨run.post, a.den_fits _ run.storeFits, fun _ hx => run.kontFits.next run.storeFits hx⟩ h

/-- Width-fitting preservation for `Exp.un`. -/
private theorem den_fits_un (env : FitsEnv) (op : Core.UnOp) (s : Core.Scalar)
    (a : Atom env.scope s.code) : FitsAt env (.un op s a) := fun _ run h =>
  unK_den_fits env.ctx.width
    ⟨⟨op, s⟩, a.den run.store, ⟨_, run.kont.next run.store run.world, run.answer⟩⟩
    ⟨run.post, fun _ hx => run.kontFits.next run.storeFits hx⟩ h

/-- Width-fitting preservation for `Exp.read`. -/
private theorem den_fits_read (env : FitsEnv) {c : Code} (p : Place env.scope c) :
    FitsAt env (.read p) := fun hf run h =>
  p.getK_fits
    ⟨hf, ⟨run.store, run.storeFits⟩,
      ⟨run.answerTy, run.post, run.kont.next run.store run.world, run.answer, fun _ hx =>
        run.kontFits.next run.storeFits hx⟩,
      h⟩

/-- Width-fitting preservation for `Exp.mk`. -/
private theorem den_fits_mk (env : FitsEnv) {cs : List Code} {c : Code} (shape : Shape cs c)
    (args : Atoms env.scope cs) : FitsAt env (.mk shape args) := fun hf run h =>
  shape.buildK_fits
    ⟨hf, ⟨args.store run.store, Atoms.store_fits env.ctx.width args run.storeFits⟩,
      ⟨run.answerTy, run.post, run.kont.next run.store run.world, run.answer, fun _ hz =>
        run.kontFits.next run.storeFits hz⟩,
      h⟩

/-- Width-fitting preservation for `Exp.sliceOf`. -/
private theorem den_fits_sliceOf (env : FitsEnv) (spec : SliceOfSpec env.scope) :
    FitsAt env (.sliceOf spec.exclusive spec.base spec.located spec.lo spec.hi) := by
  intro hf run h
  refine
    spec.base.getK_fits
      ⟨hf, ⟨run.store, run.storeFits⟩, ⟨run.answerTy, run.post, _, run.answer, fun _ _ hka => ?_⟩,
        h⟩
  simp only [Op.span] at hka
  obtain ⟨v, hv, hkx⟩ := Option.bind_eq_some_iff.mp hka
  obtain ⟨_, rfl⟩ := ite_throw_eq_some hv
  exact
    run.kontFits.next run.storeFits
      (valFits_span_sub (spec := ⟨_, _, _⟩) ⟨run.store, run.storeFits⟩
        ⟨spec.lo.den run.store, spec.lo.den run.store⟩ spec.hi)
      hkx

/-- Width-fitting preservation for `Exp.subspan`. -/
private theorem den_fits_subspan (env : FitsEnv) {spec : SpanSpec} (exclusive : Bool)
    (sv : Var env.scope spec.code) (bounds : SpanBounds env.scope) :
    FitsAt env (.subspan exclusive sv bounds.lo bounds.hi) := by
  intro _ run h
  simp only [Exp.den, Op.subspan] at h
  obtain ⟨v, hv, hkx⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, rfl⟩ := ite_throw_eq_some hv
  exact
    run.kontFits.next run.storeFits
      (valFits_span_sub (spec := ⟨_, _, _⟩) ⟨run.store, run.storeFits⟩
        ⟨(sv.get run.store).start + bounds.lo.den run.store, bounds.lo.den run.store⟩ bounds.hi)
      hkx

/-- Width-fitting preservation for `Exp.letIn`. -/
private theorem den_fits_letIn (env : FitsEnv) {c d : Code} (name : Option String)
    (bound : FitsExp env c) (body : FitsExp { env with scope := c :: env.scope } d) :
    FitsAt env (.letIn name bound.exp body.exp) := by
  intro hf run h
  obtain ⟨hf1, hf2⟩ := and_true_pair hf
  refine bound.fits hf1 (run.withNext _ fun {s' w' x a} hs' hx hkx => ?_) h
  rw [bindName_eq] at hkx
  exact
    body.fits hf2
      ({ run with
            store := s', world := w', answer := a, storeFits := hs' }.under
        ⟨x, hx⟩)
      hkx

/-- Width-fitting preservation for `Exp.assign`. -/
private theorem den_fits_assign (env : FitsEnv) {c : Code} (p : Place env.scope c)
    (rhs : FitsExp env c) : FitsAt env (.assign p rhs.exp) := by
  intro hf run h
  obtain ⟨hfp, hfr⟩ := and_true_pair hf
  exact
    rhs.fits hfr
      (run.withNext _ fun hs' hx hset =>
        p.setK_fits
          ⟨hfp, ⟨_, hs'⟩, ⟨_, hx⟩,
            ⟨run.answerTy, run.post, fun s'' => run.kont.next s'' _ (), _, fun _ hs'' =>
              run.kontFits.next hs'' rfl⟩,
            hset⟩)
      h

/-- Width-fitting preservation for `Exp.seq`. -/
private theorem den_fits_seq (env : FitsEnv) {c d : Code} (first : FitsExp env c)
    (second : FitsExp env d) : FitsAt env (.seq first.exp second.exp) := by
  intro hf run h
  obtain ⟨hf1, hf2⟩ := and_true_pair hf
  exact
    first.fits hf1
      (run.withNext _ fun hs' _ =>
        second.fits hf2 ⟨run.answerTy, run.post, _, _, run.kont, _, hs', run.kontFits⟩)
      h

/-- Running a well-typed term on a fitting store with fitting callees and context preserves any
postcondition satisfied by its continuations on fitting inputs. -/
private theorem Exp.den_fits {callees : List Callee} {result : Code} (setting : FitsSetting callees)
    {scope : List Code} {c : Code} (t : Exp callees result scope c) :
    FitsAt (setting.env result scope) t := by
  induction t with
  | atom a => exact fun _ run h => run.kontFits.next run.storeFits (a.den_fits _ run.storeFits) h
  | bin op s a b => exact den_fits_bin (setting.env _ _) op s a b
  | checked op s a b => exact den_fits_checked (setting.env _ _) op s a b
  | un op s a => exact den_fits_un (setting.env _ _) op s a
  | read p => exact den_fits_read (setting.env _ _) p
  | sliceOf excl base loc lo hi =>
    exact den_fits_sliceOf (setting.env _ _) ⟨_, _, _, excl, base, loc, lo, hi⟩
  | subspan excl sv lo hi =>
    exact den_fits_subspan (setting.env _ _) (spec := ⟨_, _, _⟩) excl sv ⟨lo, hi⟩
  | lenOf sv =>
    exact fun _ run h =>
      run.kontFits.next run.storeFits (valFits_scalar.mpr (sv.get_fits run.storeFits)) h
  | mk shape args => exact den_fits_mk (setting.env _ _) shape args
  | call g mem args => exact den_fits_call (setting.env _ _) g mem args
  | callFx g args => exact den_fits_callFx (setting.env _ _) g args
  | letIn name bound body ihb ihbody =>
    exact den_fits_letIn (setting.env _ _) name ⟨bound, ihb⟩ ⟨body, ihbody⟩
  | assign p rhs ih => exact den_fits_assign (setting.env _ _) p ⟨rhs, ih⟩
  | seq first second ihf ihs => exact den_fits_seq (setting.env _ _) ⟨first, ihf⟩ ⟨second, ihs⟩
  | ite _ _ _ iht ihe =>
    intro hf run h
    obtain ⟨hf1, hf2⟩ := and_true_pair hf
    simp only [Exp.den] at h
    split at h
    · exact iht hf1 run h
    · exact ihe hf2 run h
  | armsCons v con first rest ihf ihr =>
    exact den_fits_armsCons (setting.env _ _) ⟨_, v, con⟩ ⟨first, ihf⟩ ⟨rest, ihr⟩
  | armsNil _ => exact fun _ _ h => by cases h
  | ctor con a =>
    exact fun hf run h =>
      run.kontFits.next run.storeFits (con.build_fits hf ⟨_, a.den_fits _ run.storeFits⟩) h
  | join vars returns leaves world body ih =>
    exact den_fits_join (setting.env _ _) vars ⟨returns, leaves, world⟩ ⟨body, ih⟩
  | ret a => exact fun _ run h => run.kontFits.ret run.storeFits (a.den_fits _ run.storeFits) h
  | brk => exact fun _ run h => run.kontFits.brk run.storeFits h
  | cont => exact fun _ run h => run.kontFits.cont run.storeFits h
  | guard pre dec body ih =>
    intro hf run h
    change
      @_root_.ite _ (pre run.store) (dec run.store)
          (body.den setting.ctx run.store run.world run.kont) (throw ()) =
        _ at h
    split at h
    · exact ih hf run h
    · cases h
  | loop head vars body ih => exact den_fits_loop (setting.env _ _) head vars ⟨body, ih⟩

/-! ## Functions -/

/-- `Store.revOnto` reverses the first store's cells onto the second store's cells. -/
private theorem Store.revOnto_cells :
    ∀ {as bs : List Code} (a : Store as) (b : Store bs),
      (Store.revOnto a b).cells = a.cells.reverseAux b.cells
  | [], _, _, _ => rfl
  | _ :: _, _, a, b => Store.revOnto_cells (bs := _ :: _) a.2 (a.1, b)

/-- `Store.unrevK` inverts `Store.revOnto`. -/
private theorem Store.unrevK_revOnto {T : Type} :
    ∀ (as : List Code) {bs : List Code} (a : Store as) (b : Store bs) (k : Store as → Store bs → T),
      Store.unrevK as (Store.revOnto a b) k = k a b
  | [], _, _, _, _ => rfl
  | _ :: as, _, a, b, _ => Store.unrevK_revOnto as (bs := _ :: _) a.2 (a.1, b) _

/-- Every store of `as.reverseAux bs` decomposes as `Store.revOnto a b`. -/
private theorem Store.revOnto_surj :
    ∀ (as : List Code) {bs : List Code} (s : Store (as.reverseAux bs)),
      ∃ (a : Store as) (b : Store bs), s = Store.revOnto a b
  | [], _, s => ⟨(), s, rfl⟩
  | c :: as, bs, s =>
    let ⟨a, b, h⟩ := Store.revOnto_surj as (bs := c :: bs) s
    ⟨(b.1, a), b.2, h⟩

/-- `Store.revOnto` preserves `StoreFits`. -/
private theorem Store.revOnto_fits {width : Width} :
    ∀ {as bs : List Code} {a : Store as} {b : Store bs},
      StoreFits width a → StoreFits width b → StoreFits width (Store.revOnto a b)
  | [], _, _, _, _, hb => hb
  | _ :: _, _, _, _, ha, hb => Store.revOnto_fits (bs := _ :: _) ha.2 ⟨ha.1, hb⟩

/-- Splitting a fitting `Store.revOnto` yields fitting component stores. -/
private theorem Store.fits_of_revOnto {width : Width} :
    ∀ {as bs : List Code} {a : Store as} {b : Store bs},
      StoreFits width (Store.revOnto a b) → StoreFits width a ∧ StoreFits width b
  | [], _, _, _, h => ⟨trivial, h⟩
  | _ :: _, _, _, _, h =>
    let ⟨ha2, h1, hb⟩ := Store.fits_of_revOnto (bs := _ :: _) h
    ⟨⟨h1, ha2⟩, hb⟩

/-- A non-by-reference parameter passes straight into `Core.entryCells`'s parameter list. -/
private theorem entryCells_byVal {ty : Core.Ty} {tys : List Core.Ty} {v : Val} {vs : List Val}
    {next : Nat} (h : ty.isByRef = false) :
    Core.entryCells (ty :: tys) (v :: vs) next =
      (Core.entryCells tys vs next).map fun l => ⟨v :: l.params, l.targets⟩ := by
  cases ty <;>
    first
    | rfl
    | cases h

/-- `Core.entryCells` builds the exact parameter and target cells produced by `Param.cellsOf` and
`Param.targetsOf`. -/
private theorem entryCells_params :
    ∀ (ps : List Param) (xs : Store (Param.codes ps)) (next : Nat),
      Param.wf ps = true →
        Param.Enters ps xs →
        Core.entryCells (ps.map Param.ty) xs.cells next =
          some ⟨(Param.cellsOf ps next xs).cells, (Param.targetsOf ps xs).cells⟩
  | [], _, _, _, _ => rfl
  | .val _ :: ps, xs, next, wf, enters => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true, Param.byValueOk, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    rw [Param.cells_codes xs, List.map_cons, Param.ty, entryCells_byVal wf.1,
      entryCells_params ps xs.2 next wf.2 enters]
    rfl
  | .ref .. :: ps, xs, next, wf, enters => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    rw [Param.cells_codes xs]
    simp only [List.map_cons, Param.ty, Core.entryCells,
      entryCells_params ps xs.2 (next + 1) wf.2 enters.2, Param.cellsOf, Param.targetsOf,
      Store.cells, enters.1, Code.ref, Param.code, Param.cellCodes, Param.targetCodes, Code.val,
      Option.map_some]
    rfl
  | .slice _ elem _ _ :: ps, xs, next, wf, enters => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    have hcells :
      xs.cells = .agg (xs.1.toList.map elem.val) :: Store.cells (codes := Param.codes ps) xs.2 :=
      rfl
    have ht :
      (Param.targetsOf (.slice _ elem _ _ :: ps) xs).cells =
        .agg (xs.1.toList.map elem.val) :: (Param.targetsOf ps xs.2).cells :=
      congrArg (· :: _) enters.1
    rw [hcells, ht]
    simp only [List.map_cons, Param.ty, Core.entryCells,
      entryCells_params ps xs.2 (next + 1) wf.2 enters.2, Param.cellsOf, Store.cells, Code.span,
      Param.cellCodes, Code.val, List.length_map, Option.map_some]
    rfl

/-- `Core.finalValues` reads the exact exclusive final values produced by `Param.finalsOf`. -/
private theorem finalValues_params (st : State) :
    ∀ (ps : List Param) (next : Nat) (t : Store (Param.targetCodes ps)),
      Param.wf ps = true →
        (∀ j, j < t.cells.length → st.cellAt (next + j) = t.cells[j]?) →
        Core.finalValues st (ps.map Param.ty) next = some (Param.finalsOf ps t).cells
  | [], _, _, _, _ => rfl
  | .val _ :: ps, next, t, wf, ht => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true, Param.byValueOk, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    simp only [List.map_cons, Param.ty, Core.finalValues, wf.1]
    exact finalValues_params st ps next t wf.2 ht
  | .ref e _ inner _ :: ps, next, t, wf, ht | .slice e _ inner _ :: ps, next, t, wf, ht => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    have hcells : t.cells = inner.val t.1 :: Store.cells (codes := Param.targetCodes ps) t.2 := rfl
    rw [hcells] at ht
    have later :=
      finalValues_params st ps (next + 1) t.2 wf.2 fun j hj => by
        rw [show next + 1 + j = next + (j + 1) by omega]
        exact
          ht (j + 1)
            (by
              simp only [List.length_cons]
              omega)
    have h0 := ht 0 (by simp)
    cases e <;>
      simp only [List.map_cons, Param.ty, Core.finalValues, Core.Ty.isByRef, Core.Ty.isExclusive,
        ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] at h0 ⊢
    · exact later
    · simp only [h0, later, List.getElem?_cons_zero]
      rfl

/-- Bottom-up cell lookup on `P.reverseAux (T.reverseAux [])` reads `T[j]?`. -/
private theorem cellAt_targets {st : State} {P T : List Val}
    (h : st.cells = P.reverseAux (T.reverseAux [])) : ∀ j, j < T.length → st.cellAt j = T[j]? := by
  intro j hj
  simp only [State.cellAt, h, List.reverseAux_eq, List.append_nil, List.length_append,
    List.length_reverse]
  rw [ite_eq_left (by omega),
    List.getElem?_append_right
      (by
        simp
        omega),
    List.getElem?_reverse
      (by
        simp
        omega)]
  congr 1
  simp only [List.length_reverse]
  omega

/-- A `Fun.collect` body agrees with a Core meaning when its uncurried body agrees on all stores. -/
private theorem Fun.collect_agree {m : Core.FnMeaning} {T : Type}
    {read : T → World → Core.CallResult} :
    ∀ (cs : List Code) (body : World → Store cs → Option T) (vals : List Val),
      (∀ (xs : Store cs) (world : World),
          (body world xs).isSome = true →
            m (vals ++ xs.cells) world = (body world xs).map fun x => read x world) →
        Agree m read cs (fun w => Fun.collect cs (body w)) vals
  | [], _, _, agree => fun world some => by
    simpa [Store.cells, Fun.collect] using agree () world (by simpa [Fun.collect] using some)
  | c :: cs, body, vals, agree => fun x =>
    Fun.collect_agree cs (fun w xs => body w (x, xs)) (vals ++ [c.val x]) fun xs world some => by
      simpa [Store.cells] using agree (x, xs) world some

/-- A callee seen through conversions agrees with a meaning when the callee does at the arguments
the conversions give, those arguments encode as the arguments of the view do, and what the view
gives back encodes as what the callee gave back. -/
-- readability-allow: binders (public signature invoked via mkAppM in Millipede/Meta/Translate.lean)
public theorem Fun.via_agree {m : Core.FnMeaning} {cs : List Code} {T Y : Type} {R : Y → Type}
    {read : T → World → Core.CallResult} (pre : Store cs → (Y → Option T) → Option T)
    (call : (y : Y) → Option (R y)) (post : (y : Y) → R y → Option T) (enc : Y → List Val)
    (readR : (y : Y) → R y → World → Core.CallResult)
    (hcall :
      ∀ y world, (call y).isSome = true → m (enc y) world = (call y).map fun r => readR y r world)
    (hpre : ∀ xs k o, pre xs k = some o → ∃ y, enc y = xs.cells ∧ k y = some o)
    (hpost : ∀ y r o world, post y r = some o → read o world = readR y r world) :
    Agree m read cs (fun _ => Fun.via pre call post) [] :=
  Fun.collect_agree cs _ [] fun xs world hs => by
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs
    rw [ho]
    obtain ⟨y, hy, ho'⟩ := hpre xs _ o ho
    obtain ⟨r, hr, ho'⟩ := Option.bind_eq_some_iff.mp ho'
    have hm := hcall y world (by simp [hr])
    rw [hr, Option.map_some] at hm
    rw [List.nil_append, ← hy, hm, Option.map_some, hpost y r o world ho']

/-- What `mp def` checks of a function's typed term: the body of the function's Core term is the
term's erasure, its parameters are those of the term, each passed by value has a type that Core
passes by value, and each join of the term covers what its branches assign. Each is checked by the
kernel's evaluation. This is proof-only evidence. -/
public structure Erases {callees : List Callee} {result : Code} (fn : Core.Fn) (params : List Param)
    (body : Exp callees result (entryScope params) result) : Prop where
  /-- the Core body is the erasure -/
  erasure : fn.body = body.erase
  /-- the Core parameters are the parameters' types -/
  sig : fn.sig.params = params.map Param.ty
  /-- every parameter passed by value has a type Core passes by value -/
  wf : Param.wf params = true
  /-- every join covers its branches' assignments -/
  joins : body.ok = true

/-- Whether the target cells of `params` fit their inner codes at `width` on the arguments `xs`. -/
@[expose]
public def Param.TargetsFit (width : Width) : (ps : List Param) → Store (Param.codes ps) → Prop
  | [], _ => True
  | .val _ :: ps, xs => TargetsFit width ps xs.2
  | .ref _ _ inner enter :: ps, xs => ValFits width inner (enter xs.1) ∧ TargetsFit width ps xs.2
  | .slice _ _ inner enter :: ps, xs => ValFits width inner (enter xs.1) ∧ TargetsFit width ps xs.2

/-- Parameter entry cells fit at `width` when the argument store fits at `width`. -/
private theorem Param.cellsOf_fits (width : Width) :
    ∀ (ps : List Param) (next : Nat) (xs : Store (Param.codes ps)),
      StoreFits width xs → StoreFits width (Param.cellsOf ps next xs)
  | [], _, _, _ => trivial
  | .val _ :: ps, next, xs, hxs => ⟨hxs.1, cellsOf_fits width ps next xs.2 hxs.2⟩
  | .ref .. :: ps, next, xs, hxs => ⟨rfl, cellsOf_fits width ps (next + 1) xs.2 hxs.2⟩
  | .slice .. :: ps, next, xs, hxs =>
    ⟨Nat.lt_of_le_of_lt xs.1.bounded (usize_lt_pow_bits (Nat.lt_succ_self _)),
      cellsOf_fits width ps (next + 1) xs.2 hxs.2⟩

/-- Target entry cells fit at `width` when `Param.TargetsFit` holds. -/
private theorem Param.targetsOf_fits (width : Width) :
    ∀ (ps : List Param) (xs : Store (Param.codes ps)),
      Param.TargetsFit width ps xs → StoreFits width (Param.targetsOf ps xs)
  | [], _, _ => trivial
  | .val _ :: ps, xs, h => targetsOf_fits width ps xs.2 h
  | .ref .. :: ps, xs, h | .slice .. :: ps, xs, h => ⟨h.1, targetsOf_fits width ps xs.2 h.2⟩

/-- Final exclusive values extracted from fitting target cells fit at `width`. -/
private theorem Param.finalsOf_fits {width : Width} :
    ∀ (ps : List Param) (t : Store (Param.targetCodes ps)),
      StoreFits width t → StoreFits width (Param.finalsOf ps t)
  | [], _, _ => trivial
  | .val _ :: ps, t, ht => finalsOf_fits ps t ht
  | .ref false .. :: ps, t, ht | .slice false .. :: ps, t, ht => finalsOf_fits ps t.2 ht.2
  | .ref true .. :: ps, t, ht | .slice true .. :: ps, t, ht => ⟨ht.1, finalsOf_fits ps t.2 ht.2⟩

/-- Inputs for evaluating a whole function body via `Exp.call_body`. This is a mix: `callees`,
`result`, `params`, `fn`, `body`, `setting`, `args`, and `world` are data and `erases`, `enters`
are evidence. -/
private structure BodyCall where
  /-- the functions the body may call -/
  callees : List Callee
  /-- the function's return code -/
  result : Code
  /-- the function's parameter specifications -/
  params : List Param
  /-- the erased Core function -/
  fn : Core.Fn
  /-- the typed function body -/
  body : Exp callees result (entryScope params) result
  /-- the evaluation context and callee agreement -/
  setting : Setting callees
  /-- evidence that `fn` is the erasure of `body` -/
  erases : Erases fn params body
  /-- the call's argument values -/
  args : Store (Param.codes params)
  /-- evidence that `Param.enter` preserves argument encodings -/
  enters : Param.Enters params args
  /-- the world before the call -/
  world : World

/-- Return value, exclusive finals, and output world produced by evaluating a function body. This
is data. -/
private structure BodyResult (result : Code) (params : List Param) where
  /-- the function's return value -/
  val : result.lean
  /-- the final values of exclusive reference and slice parameters -/
  finals : Store (Param.finals params)
  /-- the world after the call -/
  world : World

/-- Soundness outcome of `Exp.call_body` for a concrete `BodyResult`. This is proof-only evidence. -/
private structure BodyCallOut (call : BodyCall) {T : Type}
    (finish : call.result.lean → Store (Param.finals call.params) → World → T) (answer : T)
    (res : BodyResult call.result call.params) : Prop where
  /-- `Core.Fn.meaning` produces `res`'s encoded value, finals, and world -/
  meaningEq :
    Core.Fn.meaning call.setting.ctx call.fn call.args.cells call.world =
      some ⟨call.result.val res.val, res.finals.cells, res.world⟩
  /-- pure bodies leave the world unchanged -/
  worldEq : call.body.fx = false → res.world = call.world
  /-- applying `finish` to `res` yields `answer` -/
  finishEq : finish res.val res.finals res.world = answer

/-- Evaluating a function body's denotation soundly relates it to `Core.Fn.meaning`. -/
private theorem Exp.call_body (call : BodyCall) {T : Type}
    (finish : call.result.lean → Store (Param.finals call.params) → World → T) {answer : T}
    (h :
      call.body.den call.setting.ctx (entryStore call.params call.args) call.world
          (Kont.body call.result _ fun x s w => exitK call.params s fun fs => finish x fs w) =
        some answer) :
    ∃ res : BodyResult call.result call.params, BodyCallOut call finish answer res := by
  have hstart :
    (entryStore call.params call.args).cells =
      (Param.cellsOf call.params 0 call.args).cells.reverse ++
        (Param.targetsOf call.params call.args).cells.reverse := by
    have h2 := Store.revOnto_cells (bs := []) (Param.targetsOf call.params call.args) ()
    refine (Store.revOnto_cells _ _).trans ?_
    rw [h2]
    simp [List.reverseAux_eq, Store.cells]
  obtain ⟨out, ev⟩ :=
    call.body.sound call.setting call.erases.joins
      ⟨_, entryStore call.params call.args, _, answer, ⟨_, call.world, 0⟩, hstart.symm⟩ h
  rcases out with ⟨sig, stO⟩
  obtain ⟨s', reach⟩ := ev.reaches
  obtain ⟨P, R, rfl⟩ := Store.revOnto_surj _ s'
  obtain ⟨Tg, _, rfl⟩ := Store.revOnto_surj _ R
  have hfin :=
    finalValues_params stO call.params 0 Tg call.erases.wf fun j hj => by
      rw [Nat.zero_add]
      refine cellAt_targets (P := P.cells) ?_ j hj
      refine reach.cellsEq.trans ((Store.revOnto_cells P _).trans ?_)
      rw [Store.revOnto_cells]
      rfl
  have ht := reach.takes
  cases sig <;> simp only [Kont.Takes] at ht
  all_goals
    first
    | ( obtain ⟨x, rfl, hx⟩ := ht
        simp only [exitK, Store.unrevK_revOnto] at hx
        refine ⟨⟨x, Param.finalsOf call.params Tg, stO.world⟩, ?_, ev.worldEq, Option.some.inj hx⟩
        simp only [Core.Fn.meaning, call.erases.sig,
          entryCells_params call.params call.args 0 call.erases.wf call.enters, call.erases.erasure,
          ev.evalEq, hfin, Core.Signal.result])
    | cases ht

/-- Inputs for proving width-fitting preservation on a whole function body via
`Exp.call_body_fits`. This is a mix: `callees`, `result`, `params`, `body`, `ctx`, `args`, and
`world` are data and the remaining fields are evidence. -/
private structure BodyFitsCall where
  /-- the functions the body may call -/
  callees : List Callee
  /-- the function's return code -/
  result : Code
  /-- the function's parameter specifications -/
  params : List Param
  /-- the typed function body -/
  body : Exp callees result (entryScope params) result
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- every callee agrees with its normal form and preserves fitting -/
  agreeFits : CalleesAgreeFits ctx.width ctx.env callees
  /-- every context call preserves type admission -/
  ctxFits : CtxFits ctx
  /-- the body passes the static fits check -/
  bodyFits : body.fitsOk = true
  /-- the call's argument values -/
  args : Store (Param.codes params)
  /-- every argument fits at `ctx.width` -/
  argsFits : StoreFits ctx.width args
  /-- every parameter target cell fits at `ctx.width` -/
  targetsFit : Param.TargetsFit ctx.width params args
  /-- the world before the call -/
  world : World

/-- Post-body `finish` function paired with a postcondition preserved on fitting return value and
finals. This is a mix: `answerTy`, `post`, and `finish` are data and `preserves` is evidence. -/
private structure BodyFitsFinish (width : Width) (result : Code) (params : List Param) where
  /-- the result type produced by `finish` -/
  answerTy : Type
  /-- the postcondition proved about the final answer -/
  post : answerTy → Prop
  /-- combines return value, exclusive finals, and final world -/
  finish : result.lean → Store (Param.finals params) → World → answerTy
  /-- `finish` satisfies `post` whenever return value and finals fit `width` -/
  preserves : ∀ x fs w, ValFits width result x → StoreFits width fs → post (finish x fs w)

/-- Running a well-typed function body on fitting arguments establishes `fin.post` for its
answer. -/
private theorem Exp.call_body_fits (call : BodyFitsCall)
    (fin : BodyFitsFinish call.ctx.width call.result call.params) {answer : fin.answerTy}
    (h :
      call.body.den call.ctx (entryStore call.params call.args) call.world
          (Kont.body call.result _ fun x s w => exitK call.params s fun fs => fin.finish x fs w) =
        some answer) :
    fin.post answer := by
  have hentry : StoreFits call.ctx.width (entryStore call.params call.args) :=
    Store.revOnto_fits (Param.cellsOf_fits call.ctx.width call.params 0 call.args call.argsFits)
      (Store.revOnto_fits
        (Param.targetsOf_fits call.ctx.width call.params call.args call.targetsFit) trivial)
  have hbranch :
    ∀ {s : Store (entryScope call.params)} {w : World} {x : call.result.lean} {a : fin.answerTy},
      StoreFits call.ctx.width s →
        ValFits call.ctx.width call.result x →
        pure (exitK call.params s fun fs => fin.finish x fs w) = some a → fin.post a := by
    intro s w x a hs hx ha
    obtain ⟨_, R, rfl⟩ := Store.revOnto_surj _ s
    obtain ⟨Tg, _, rfl⟩ := Store.revOnto_surj _ R
    simp only [exitK, Store.unrevK_revOnto, pure, Option.some.injEq] at ha
    rw [← ha]
    exact
      fin.preserves x _ w hx
        (Param.finalsOf_fits call.params Tg (Store.fits_of_revOnto (Store.fits_of_revOnto hs).2).1)
  exact
    call.body.den_fits ⟨call.ctx, call.agreeFits, call.ctxFits⟩ call.bodyFits
      ⟨fin.answerTy, fin.post, entryStore call.params call.args, call.world, _, answer, hentry,
        ⟨hbranch, (fun _ h => by cases h), (fun _ h => by cases h), hbranch⟩⟩
      h

/-- The Core meaning of a function without effects whose body is the erasure of a typed term agrees
with the normal form the term denotes at the arguments `xs`, in every setting whose callees agree
with theirs: where the normal form gives a result, the meaning gives its encoding. This is
`f.Agrees` of the function at its parameters, so `f.denote_eq` is this theorem at the function's
typed term. -/
-- readability-allow: binders (public signature invoked via mkAppN in Millipede/Meta/Translate.lean)
public theorem Exp.agrees {callees : List Callee} {result : Code} (setting : Setting callees)
    {params : List Param} {body : Exp callees result (entryScope params) result} {fn : Core.Fn}
    (erases : Erases fn params body) (pure : body.fx = false) (xs : Store (Param.codes params))
    (enters : Param.Enters params xs) (world : World)
    (some : (normalForm setting.ctx world params body xs).isSome = true) :
    Core.Fn.meaning setting.ctx fn xs.cells world =
      (normalForm setting.ctx world params body xs).map fun o => outRead result params o world := by
  obtain ⟨answer, hans⟩ := Option.isSome_iff_exists.mp some
  unfold normalForm at hans ⊢
  obtain ⟨res, out⟩ :=
    Exp.call_body ⟨callees, result, params, fn, body, setting, erases, xs, enters, world⟩
      (fun x fs _ => Tuple.ofStore (cs := result :: Param.finals params) (x, fs)) hans
  rw [hans, out.meaningEq, out.worldEq pure, ← out.finishEq]
  have ht := Tuple.toStore_ofStore (cs := result :: Param.finals params) (res.val, res.finals)
  simp [outRead, Out.result, Out.finals, ht]

/-- The Core meaning of an effectful function whose body is the erasure of a typed term agrees
with the normal form the term denotes at the arguments `xs`, in every setting whose callees without
effects agree with theirs. This is `f.Agrees` of the function at the setting's context. -/
-- readability-allow: binders (public signature invoked via mkAppN in Millipede/Meta/Translate.lean)
public theorem Exp.agreesFx {callees : List Callee} {result : Code} (setting : Setting callees)
    {params : List Param} {body : Exp callees result (entryScope params) result} {fn : Core.Fn}
    (erases : Erases fn params body) (xs : Store (Param.codes params))
    (enters : Param.Enters params xs) (world : World)
    (some : (normalFormFx params body setting.ctx world xs).isSome = true) :
    Core.Fn.meaning setting.ctx fn xs.cells world =
      (normalFormFx params body setting.ctx world xs).map fun o =>
        fxRead result params o world := by
  obtain ⟨answer, hans⟩ := Option.isSome_iff_exists.mp some
  unfold normalFormFx at hans ⊢
  obtain ⟨res, out⟩ :=
    Exp.call_body ⟨callees, result, params, fn, body, setting, erases, xs, enters, world⟩
      (fun x fs w => OutFx.mk (cs := result :: Param.finals params) (x, fs) w) hans
  rw [hans, out.meaningEq, ← out.finishEq]
  simp [fxRead,
    OutFx.store_mk (cs := result :: Param.finals params) (res.val, res.finals) res.world,
    OutFx.world_mk (cs := result :: Param.finals params) (res.val, res.finals) res.world]

/-- Inputs for one typed function-body call evaluated against a Core function and setting. This
is a mix where `setting.agree` is proof-only evidence and all other fields are data. -/
public structure FnBodyCall where
  /-- the functions the body may call -/
  callees : List Callee
  /-- the function's return code -/
  result : Code
  /-- the function's parameter specifications -/
  params : List Param
  /-- the erased Core function -/
  fn : Core.Fn
  /-- the typed function body -/
  body : Exp callees result (entryScope params) result
  /-- the evaluation context and callee agreement -/
  setting : Setting callees
  /-- the call's argument values -/
  args : Store (Param.codes params)
  /-- the world before the call -/
  world : World

/-- Preconditions under which a typed function-body call agrees with its Core erasure and
preserves width fitting. This is proof-only evidence. -/
public structure BodyFitsPre (call : FnBodyCall) : Prop where
  /-- the Core function is the erasure of the typed body -/
  erases : Erases call.fn call.params call.body
  /-- parameter entry encodings match the argument values -/
  enters : Param.Enters call.params call.args
  /-- every callee agrees with its normal form and preserves width fitting -/
  agreeFits : CalleesAgreeFits call.setting.ctx.width call.setting.ctx.env call.callees
  /-- every context call preserves type admission -/
  ctxFits : CtxFits call.setting.ctx
  /-- the body passes the static fits check -/
  bodyFits : call.body.fitsOk = true
  /-- every argument value fits at the context width -/
  argsFits : StoreFits call.setting.ctx.width call.args
  /-- every parameter target cell fits at the context width -/
  targetsFit : Param.TargetsFit call.setting.ctx.width call.params call.args

/-- Builds the private `BodyFitsCall` bundle for `Exp.call_body_fits` from a `FnBodyCall` and its
preconditions. -/
private abbrev BodyFitsPre.toFitsCall {call : FnBodyCall} (pre : BodyFitsPre call) : BodyFitsCall :=
  ⟨call.callees, call.result, call.params, call.body, call.setting.ctx, pre.agreeFits, pre.ctxFits,
    pre.bodyFits, call.args, pre.argsFits, pre.targetsFit, call.world⟩

/-- The Core meaning of a function without effects agrees with its normal form and preserves
`ValFits` and `StoreFits` on every result and final value, when the arguments, callees, and context
fit. -/
public theorem Exp.agrees_fits (call : FnBodyCall) (pre : BodyFitsPre call)
    (pure : call.body.fx = false)
    (hsome :
      (normalForm call.setting.ctx call.world call.params call.body call.args).isSome = true) :
    Core.Fn.meaning call.setting.ctx call.fn call.args.cells call.world =
        (normalForm call.setting.ctx call.world call.params call.body call.args).map
          (fun o => outRead call.result call.params o call.world) ∧
      ∀ o,
        normalForm call.setting.ctx call.world call.params call.body call.args = some o →
          ValFits call.setting.ctx.width call.result o.result ∧
            StoreFits call.setting.ctx.width o.finals :=
  ⟨Exp.agrees call.setting pre.erases pure call.args pre.enters call.world hsome, fun _ ho =>
    Exp.call_body_fits pre.toFitsCall
      ⟨Out call.result call.params, fun o =>
        ValFits call.setting.ctx.width call.result o.result ∧
          StoreFits call.setting.ctx.width o.finals,
        fun x fs _ => Tuple.ofStore (cs := call.result :: Param.finals call.params) (x, fs),
        fun x fs _ hx hfs => by
        simpa [Out.result, Out.finals,
          Tuple.toStore_ofStore (cs := call.result :: Param.finals call.params) (x, fs)] using
          And.intro hx hfs⟩
      ho⟩

/-- The Core meaning of an effectful function agrees with its normal form and preserves `ValFits`
and `StoreFits` on every result and final value, when the arguments, callees, and context fit. -/
public theorem Exp.agreesFx_fits (call : FnBodyCall) (pre : BodyFitsPre call)
    (hsome :
      (normalFormFx call.params call.body call.setting.ctx call.world call.args).isSome = true) :
    Core.Fn.meaning call.setting.ctx call.fn call.args.cells call.world =
        (normalFormFx call.params call.body call.setting.ctx call.world call.args).map
          (fun o => fxRead call.result call.params o call.world) ∧
      ∀ o,
        normalFormFx call.params call.body call.setting.ctx call.world call.args = some o →
          ValFits call.setting.ctx.width call.result (OutFx.store o).1 ∧
            StoreFits call.setting.ctx.width (OutFx.store o).2 :=
  ⟨Exp.agreesFx call.setting pre.erases call.args pre.enters call.world hsome, fun _ ho =>
    Exp.call_body_fits pre.toFitsCall
      ⟨OutFx (call.result :: Param.finals call.params), fun o =>
        ValFits call.setting.ctx.width call.result (OutFx.store o).1 ∧
          StoreFits call.setting.ctx.width (OutFx.store o).2,
        fun x fs w => OutFx.mk (cs := call.result :: Param.finals call.params) (x, fs) w,
        fun x fs w hx hfs => by
        simpa [OutFx.store_mk (cs := call.result :: Param.finals call.params) (x, fs) w] using
          And.intro hx hfs⟩
      ho⟩

end Millipede.Typed
