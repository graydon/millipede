module

public import Millipede.Translate.SoundScalar

/-!
# The soundness of the typed denotation

`Exp.sound` says that where the denotation of a typed term gives a result, the Core meaning of the
term's erasure gives its encoding. It is proved once, by induction on typed terms, for every
environment in which each function the term calls agrees with its normal form, which is all a
call reads of a callee. `Exp.agrees` takes it to a whole function: the Core meaning of a function
whose body is the erasure agrees with the normal form `normalForm`, in the sense of `Agree`, which
is the shape of the statement `f.Agrees` that `mp def` makes. `mp def` proves `f.denote_eq` as
`Exp.agrees` at the function's typed term, with the equations of `f.core` and of `f` checked by
the kernel.

The lemmas `binK_some` and `unK_some` relate each operation on Lean values to Core's operation
on their numbers, and `Vars.restore_pick` says that a join gives back what its branches left.
-/

namespace Millipede.Typed

open Millipede.Core (Val State Outcome Signal Ctx Width BinOp CheckedOp UnOp)

/-! ## Values and stores -/

private theorem scalar_val (s : Core.Scalar) (x : s.code.lean) : s.code.val x = .scalar s (s.nat x) := by
  cases s <;> rfl

private theorem Store.length_cells : {codes : List Code} → (s : Store codes) → s.cells.length = codes.length
  | [], _ => rfl
  | _ :: _, s => by simp [Store.cells, Store.length_cells s.2]

private theorem Var.idx_lt {scope : List Code} {c : Code} (v : Var scope c) : v.idx < scope.length := by
  induction v <;> simp [Var.idx, *]

private theorem Var.getElem_cells {scope : List Code} {c : Code} (v : Var scope c) (s : Store scope) :
    s.cells[v.idx]? = some (c.val (v.get s)) := by
  induction v <;> simp [Var.idx, Var.get, Store.cells, *]

private theorem Var.set_get {scope : List Code} {c : Code} (v : Var scope c) (s : Store scope) :
    v.set s (v.get s) = s := by
  induction v with
  | zero => rfl
  | succ _ ih => exact congrArg (Prod.mk _) (ih _)

private theorem Var.set_frame {scope : List Code} {c : Code} (v : Var scope c) (s : Store scope)
    (x : c.lean) {i : Nat} (hi : i ≠ v.idx) : (v.set s x).cells[i]? = s.cells[i]? := by
  induction v generalizing i <;> cases i <;> simp_all [Var.idx, Var.set, Store.cells]

private theorem Var.set_cells {scope : List Code} {c : Code} (v : Var scope c) (s : Store scope)
    (x : c.lean) : (v.set s x).cells = s.cells.set v.idx (c.val x) := by
  induction v <;> simp [Var.idx, Var.set, Store.cells, *]

/-- A numeral below the size of its type on a 32-bit target is below it on every target. -/
private theorem size_w32_le (s : Core.Scalar) (width : Width) : s.size .w32 ≤ s.size width := by
  cases s <;> simp only [Core.Scalar.size, Width.w32, Nat.le_refl]
  rcases width.valid with h | h <;> simp [h]

/-- A Lean value fits a code at `width` when its Core encoding is admitted at the code's Core
type, or as a slice's elements when the code is a slice. -/
@[expose] public def ValFits (width : Width) (c : Code) (x : c.lean) : Prop :=
  match c.ty, c.val x with
  | .slice _ elem, .agg elems => elems.all (elem.admits width) = true
  | .slice _ _, .slice _ _ len => len < 2 ^ width.bits
  | ty, v => ty.admits width v = true

/-- Every value in a store fits its code at `width`. -/
@[expose] public def StoreFits (width : Width) : {codes : List Code} → Store codes → Prop
  | [], _ => True
  | c :: _, s => ValFits width c s.1 ∧ StoreFits width s.2

private theorem valFits_of_not_byRef {width : Width} {c : Code} (h : c.ty.isByRef = false)
    {x : c.lean} : ValFits width c x ↔ c.ty.admits width (c.val x) = true := by
  unfold ValFits
  cases hty : c.ty <;> simp_all [Core.Ty.isByRef]

private theorem valFits_scalar {width : Width} {s : Core.Scalar} {x : s.code.lean} :
    ValFits width s.code x ↔ s.nat x < s.size width := by
  have hnot : s.code.ty.isByRef = false := by cases s <;> rfl
  rw [valFits_of_not_byRef hnot, scalar_val]
  have hty : s.code.ty = .scalar s := by cases s <;> rfl
  rw [hty, Core.Ty.admits_scalar, decide_eq_true_eq]

private theorem valFits_nonUsize {width : Width} {s : Core.Scalar} (hs : s ≠ .usize)
    (x : s.code.lean) : ValFits width s.code x := by
  rw [valFits_scalar]
  have hle := size_w32_le s width
  cases s with
  | u64 => exact Nat.lt_of_lt_of_le (UInt64.toNat_lt_size x) hle
  | u8 => exact Nat.lt_of_lt_of_le (UInt8.toNat_lt_size x) hle
  | bool => cases x <;> simp [Core.Scalar.nat, Core.Scalar.size]
  | usize => exact absurd rfl hs
  | i64 => exact Nat.lt_of_lt_of_le x.toBitVec.isLt hle
  | u32 => exact Nat.lt_of_lt_of_le (UInt32.toNat_lt_size x) hle
  | i32 => exact Nat.lt_of_lt_of_le x.toBitVec.isLt hle

private theorem valFits_unit (width : Width) : ValFits width Code.unit () := rfl

private theorem Var.get_fits {width : Width} {scope : List Code} {c : Code} (v : Var scope c)
    {s : Store scope} (hs : StoreFits width s) : ValFits width c (v.get s) := by
  induction v with
  | zero => exact hs.1
  | succ _ ih => exact ih hs.2

private theorem Var.set_fits {width : Width} {scope : List Code} {c : Code} (v : Var scope c)
    {s : Store scope} (hs : StoreFits width s) {x : c.lean} (hx : ValFits width c x) :
    StoreFits width (v.set s x) := by
  induction v with
  | zero => exact ⟨hx, hs.2⟩
  | succ _ ih => exact ⟨hs.1, ih hs.2 hx⟩

private theorem Store.revOnto_fits {width : Width} :
    ∀ {as bs : List Code} {a : Store as} {b : Store bs},
      StoreFits width a → StoreFits width b → StoreFits width (Store.revOnto a b) := by
  intro as
  induction as with
  | nil => intro _ _ _ _ hb; exact hb
  | cons c cs ih => intro bs a b ha hb; exact ih ha.2 ⟨ha.1, hb⟩

private theorem and_true_pair {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Bool.and_eq_true _ _ |>.mp h

private theorem or_false_pair {a b : Bool} (h : (a || b) = false) : a = false ∧ b = false :=
  Bool.or_eq_false_iff.mp h

private theorem ofNat_val (s : Core.Scalar) {n : Nat} (fits : n < s.size .w32) :
    s.code.val (ofNat s n) = .scalar s n := by
  cases s with
  | bool =>
    match n, fits with
    | 0, _ => rfl
    | 1, _ => rfl
  | _ =>
    simp_all [ofNat, Code.val, Data.toVal, Core.Scalar.size, Width.w32, UInt64.toNat_ofNat,
      UInt8.toNat_ofNat, UInt32.toNat_ofNat, Nat.mod_eq_of_lt];
    try rfl

private theorem Atom.eval_erase (width : Width) {scope : List Code} {c : Code} (a : Atom scope c)
    (s : Store scope) : a.erase.eval width s.cells = some (c.val (a.den s)) := by
  cases a with
  | var v => exact v.getElem_cells s
  | lit ty n fits =>
    simp [Atom.erase, Core.Atom.eval, Atom.den, ofNat_val ty fits,
      Nat.lt_of_lt_of_le fits (size_w32_le ty width)]
  | unit => rfl

private theorem Atom.evalScalar_erase (width : Width) {scope : List Code} {s : Core.Scalar}
    (a : Atom scope s.code) (st : Store scope) :
    a.erase.evalScalar width st.cells s = some (s.nat (a.den st)) := by
  simp [Core.Atom.evalScalar, a.eval_erase, scalar_val]

/-! ## Operations -/

private theorem binK_some {A : Type} {op : BinOp} {s : Core.Scalar} {a b : s.code.lean}
    {k : (binResult op s).code.lean → Option A} {r : A} (width : Width)
    (h : binK op s a b k = some r) :
    ∃ x,
      op.apply width s (s.nat a) (s.nat b) = some ((binResult op s).code.val x) ∧ k x = some r := by
  -- `Int64` and `Int32` have their own lemmas; for the rest each case is a Lean operation, one through `Op` with
  -- its obligation, or no operation
  cases s
  case i64 => exact binK_some_signed (.inl rfl) width h
  case i32 => exact binK_some_signed (.inr rfl) width h
  all_goals cases op <;> simp only [binK] at h
  all_goals
    first
    | (cases h; done)
    | (refine ⟨_, ?_, h⟩; clear h k)
    | ( obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
        refine ⟨x, ?_, hk⟩; clear h hk k
        simp only [Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.shl, Op.shr] at hx
        split at hx <;>
          simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw,
            Option.some.injEq] at hx
        subst hx)
  all_goals
    simp_all [BinOp.apply, BinOp.applyNat, BinOp.isSigned, Core.Scalar.signed, Core.Scalar.result,
      Core.Scalar.hasWrap, Core.Scalar.hasBits, Core.Scalar.hasArith, Core.Scalar.size,
      Core.Scalar.nat, Code.val, Data.toVal, Core.Scalar.shiftBits, Scalar.toNat, Scalar.bound,
      sizeMax, UInt64.toNat_inj, UInt8.toNat_inj, UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt,
      UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le, UInt64.toNat_sub, UInt8.toNat_sub,
      Nat.mod_eq_of_lt, decide_eq_true_eq, UInt32.toNat_inj, UInt32.lt_iff_toNat_lt,
      UInt32.le_iff_toNat_le, UInt32.toNat_sub]
  all_goals
    first
    | omega
    | (have : UInt64.toNat b < 18446744073709551616 := UInt64.toNat_lt_size b; omega)
    | (have : UInt8.toNat b < 256 := UInt8.toNat_lt_size b; omega)
    | (have : UInt32.toNat b < 4294967296 := UInt32.toNat_lt_size b; omega)
    | (split <;> split <;> simp_all; done)
    | exact decide_eq_true (Nat.lt_of_lt_of_le ‹_› (pow32_le width))
    | (cases a <;> cases b <;> rfl)

private theorem ite_throw_eq_some {α : Type} {P : Prop} [Decidable P] {v a : α}
    (h : (if P then (pure v : Option α) else throw ()) = some a) : P ∧ v = a := by
  split at h <;> simp_all [pure, throw, throwThe, MonadExceptOf.throw]

private theorem checkedK_some {A : Type} {op : CheckedOp} {s : Core.Scalar} {a b : s.code.lean}
    {k : (checkedResult s).lean → Option A} {r : A} (width : Width)
    (h : checkedK op s a b k = some r) :
    ∃ x, op.apply width s (s.nat a) (s.nat b) = some ((checkedResult s).val x) ∧ k x = some r := by
  cases op <;> cases s <;> simp only [checkedK] at h
  all_goals try (cases h; done)
  case add.usize | mul.usize =>
    obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
    simp only [Op.add, Op.mul, Scalar.toNat, Scalar.bound, sizeMax] at hx
    obtain ⟨hlt, rfl⟩ := ite_throw_eq_some hx
    have h32 : _ < 2 ^ width.bits := Nat.lt_of_lt_of_le (show _ < 2 ^ 32 by omega) (pow32_le width)
    exact
      ⟨.ok _, by
        simp only [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size, Core.Scalar.nat,
          Code.val, Data.toVal, id] at h32 ⊢;
        simp [h32], hk⟩
  all_goals
    split at h <;> rename_i hcond <;> refine ⟨_, ?_, h⟩
    all_goals
      simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size, Core.Scalar.nat, Code.val,
        Data.toVal, UInt64.toNat_add, UInt8.toNat_add, UInt64.toNat_mul, UInt8.toNat_mul,
        UInt64.toNat_sub, UInt8.toNat_sub]
    all_goals try (simp [hcond]; try omega; done)
    all_goals
      first
      | (simp [show _ < 256 by omega, Nat.mod_eq_of_lt (by omega : _ < 256)]; done)
      | (simp [show ¬_ < 256 by omega]; done)
      | (have : a.toNat < 18446744073709551616 := a.toNat_lt_size;
         have : b.toNat < 18446744073709551616 := b.toNat_lt_size; omega)
      | (have : a.toNat < 256 := a.toNat_lt_size; have : b.toNat < 256 := b.toNat_lt_size; omega)

private theorem unK_some {A : Type} {op : UnOp} {s : Core.Scalar} {a : s.code.lean}
    {k : (unResult op s).code.lean → Option A} {r : A} (width : Width) (h : unK op s a k = some r) :
    ∃ x, op.apply width s (s.nat a) = some ((unResult op s).code.val x) ∧ k x = some r := by
  -- the conversions of the signed and 32-bit types have their own lemmas
  cases op
  case conv t => exact unK_conv width h
  case convW t => exact unK_convW width h
  all_goals cases s <;> simp only [unK] at h
  all_goals
    first
    | (cases h; done)
    | (refine ⟨_, ?_, h⟩; clear h k)
    | ( obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
        refine ⟨x, ?_, hk⟩; clear h hk k
        simp only [Op.wordToU8, Op.usizeToU8, Op.wordToUsize, Op.usizeToWord] at hx
        split at hx <;>
          simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw,
            Option.some.injEq] at hx
        subst hx)
  all_goals
    simp_all [UnOp.apply, Core.Scalar.size, Core.Scalar.nat, Code.val, Data.toVal, Width.max,
      sizeMax, UInt64.toNat_not, UInt8.toNat_not, UInt64.toNat_toUInt8, UInt8.toNat_toUInt64,
      Nat.mod_eq_of_lt, UInt32.toNat_not]
  case not.bool => cases a <;> rfl
  case toU64.usize.isTrue h => exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))).symm
  -- a size from a word is below `2^32`, which every target's word holds
  case toUsize.u64.isTrue h =>
    have := pow32_le width; simp [show UInt64.toNat a ≤ 2 ^ width.bits - 1 by omega]
  case toUsize.u8 =>
    have := pow32_le width; have : UInt8.toNat a < 256 := UInt8.toNat_lt_size a
    simp [show UInt8.toNat a ≤ 2 ^ width.bits - 1 by omega]

private theorem Atom.den_fits (width : Width) {scope : List Code} {c : Code} (a : Atom scope c)
    {s : Store scope} (hs : StoreFits width s) : ValFits width c (a.den s) := by
  cases a with
  | var v => exact v.get_fits hs
  | lit ty n fits =>
    rw [valFits_scalar]
    have hval : ty.nat (ofNat ty n) = n := by
      have h := ofNat_val ty fits
      rw [scalar_val] at h
      exact (Core.Val.scalar.inj h).2
    rw [Atom.den, hval]
    exact Nat.lt_of_lt_of_le fits (size_w32_le ty width)
  | unit => exact valFits_unit width

private theorem usize_lt_pow_bits {width : Width} {n : Nat} (h : n < sizeMax + 1) :
    n < 2 ^ width.bits :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h (by simp [sizeMax])) (pow32_le width)

private theorem binK_fits {A : Type} {op : BinOp} {s : Core.Scalar} {a b : s.code.lean}
    {k : (binResult op s).code.lean → Option A} {r : A} (width : Width) (fits : Bool)
    (hfit : fits = true → ValFits width s.code a ∧ ValFits width s.code b)
    (h : binK op s a b k = some r) :
    ∃ x,
      op.apply width s (s.nat a) (s.nat b) = some ((binResult op s).code.val x) ∧
        (fits = true → ValFits width (binResult op s).code x) ∧ k x = some r := by
  obtain ⟨x, happly, hk⟩ := binK_some width h
  refine ⟨x, happly, fun hf => ?_, hk⟩
  obtain ⟨ha, hb⟩ := hfit hf
  by_cases hres : binResult op s = .usize
  · have hs : s = .usize := by cases op <;> simp_all [binResult]
    subst hs
    rw [valFits_scalar] at ha hb ⊢
    have happly' := happly
    simp only [BinOp.apply, BinOp.isSigned, Core.Scalar.signed, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte, BinOp.applyNat, Core.Scalar.hasArith,
      Core.Scalar.hasWrap, Core.Scalar.hasBits, Core.Scalar.nat, Code.val,
      Core.Scalar.result, Core.Scalar.size] at happly' ha hb ⊢
    cases op with
    | add | mul =>
      simp only [Bool.true_and] at happly'
      split at happly' <;> simp_all
    | sub =>
      simp only [Bool.true_and] at happly'
      split at happly' <;> simp_all; omega
    | div | mod =>
      simp only [Bool.true_and, bne_iff_ne] at happly'
      split at happly' <;> simp_all
      subst happly'
      first
      | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
      | exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero ‹_›)) hb
    | addW | subW | mulW | mulHi | band | bor | bxor | shl | shr => simp at happly'
    | eq | ne | lt | le => simp [binResult] at hres
  · exact valFits_nonUsize hres x

private theorem checkedK_fits {A : Type} {op : CheckedOp} {s : Core.Scalar} {a b : s.code.lean}
    {k : (checkedResult s).lean → Option A} {r : A} (width : Width) (fits : Bool)
    (hfit : fits = true → ValFits width s.code a)
    (h : checkedK op s a b k = some r) :
    ∃ x,
      op.apply width s (s.nat a) (s.nat b) = some ((checkedResult s).val x) ∧
        (fits = true → ValFits width (checkedResult s) x) ∧ k x = some r := by
  obtain ⟨x, happly, hk⟩ := checkedK_some width h
  refine ⟨x, happly, fun hf => ?_, hk⟩
  have ha := hfit hf
  by_cases hs : s = .usize
  · subst hs
    rw [valFits_scalar] at ha
    cases x with
    | err _ => rfl
    | ok v =>
      simp only [ValFits, Code.ty, Code.val, Data.ty, Data.toVal, Core.Ty.admits,
        Core.TyList.admitsAt, beq_self_eq_true, Bool.true_and, decide_eq_true_eq]
      have hval : (checkedResult Core.Scalar.usize).val (ok v) =
          Val.enum 0 (Val.scalar Core.Scalar.usize v) := rfl
      rw [hval] at happly
      cases op <;> simp only [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.nat,
        Core.Scalar.size, ite_true] at happly ha ⊢
      all_goals
        replace happly := Option.some.inj happly
        split at happly
        · next hcond =>
          simp only [hcond, ↓reduceIte] at happly
          have hv : _ = v := (Core.Val.scalar.inj (Core.Val.enum.inj happly).2).2
          rw [← hv]
          first | exact hcond | exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
        · next hcond =>
          simp [hcond, Val.err] at happly
  · unfold ValFits
    cases s with
    | usize => exact absurd rfl hs
    | _ =>
      cases x with
      | err _ => simp_all [Code.ty, Code.val, Data.ty, Data.toVal, Core.Ty.admits, Core.TyList.admitsAt]
      | ok v =>
        have hv := @valFits_nonUsize width _ hs v
        rw [valFits_scalar] at hv
        simp_all [Code.ty, Code.val, Data.ty, Data.toVal, Core.Ty.admits, Core.TyList.admitsAt,
          Core.Scalar.nat, Core.Scalar.size]

private theorem unK_fits {A : Type} {op : UnOp} {s : Core.Scalar} {a : s.code.lean}
    {k : (unResult op s).code.lean → Option A} {r : A} (width : Width) (fits : Bool)
    (h : unK op s a k = some r) :
    ∃ x,
      op.apply width s (s.nat a) = some ((unResult op s).code.val x) ∧
        (fits = true → ValFits width (unResult op s).code x) ∧ k x = some r := by
  obtain ⟨x, happly, hk⟩ := unK_some width h
  refine ⟨x, happly, fun _ => ?_, hk⟩
  by_cases hres : unResult op s = .usize
  · rw [valFits_scalar]
    cases op with
    | not => cases s <;> simp_all [unResult, unK]
    | toU64 | toU8 | toU8W => simp_all [unResult]
    | toUsize =>
      simp only [UnOp.apply] at happly
      split at happly <;> simp only [Option.some.injEq, reduceCtorEq] at happly
      rename_i hle
      have hmax : width.max < 2 ^ width.bits := by
        rcases width.valid with hw | hw <;> simp [Width.max, hw]
      exact (Core.Val.scalar.inj happly).2 ▸ Nat.lt_of_le_of_lt hle hmax
    | conv target =>
      have : target = .usize := by simpa [unResult] using hres
      subst this; dsimp only [unResult] at happly ⊢
      simp only [UnOp.apply] at happly
      split at happly <;> simp only [Option.some.injEq, reduceCtorEq] at happly
      rename_i hcond
      obtain ⟨_, hfit⟩ := and_true_pair hcond
      simp only [Core.Scalar.fits, Core.Scalar.minInt, Core.Scalar.maxInt, Core.Scalar.signed,
        Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hfit
      have hlt : s.toInt width (s.nat a) < ↑(Core.Scalar.size width .usize) :=
        Int.lt_of_le_sub_one hfit.2
      rw [← (Core.Val.scalar.inj happly).2, Core.Scalar.ofInt, Int.emod_eq_of_lt hfit.1 hlt]
      exact (Int.toNat_lt hfit.1).mpr hlt
    | convW target =>
      have : target = .usize := by simpa [unResult] using hres
      subst this; simp [UnOp.apply, Core.Scalar.hasWrap] at happly
  · exact valFits_nonUsize hres x

/-! ## Places and calls -/

private theorem resolve_var (width : Width) (st : State) {i : Nat} (h : i < st.cells.length) :
    (Core.Place.var i).resolve width st = some ⟨st.cells.length - 1 - i, []⟩ := by
  simp [Core.Place.resolve, h]

private theorem get_var (st : State) {i : Nat} (h : i < st.cells.length) :
    st.get ⟨st.cells.length - 1 - i, []⟩ = st.cells[i]? := by
  simp only [State.get, State.cellAt]
  rw [ite_eq_left (by omega), show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega]
  cases st.cells[i]? <;> rfl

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
        simp only [Option.bind_some]; cases w.set [k] new <;> rfl
  | .unit, _ :: _, _, _ | .scalar .., _ :: _, _, _ | .enum .., _ :: _, _, _ | .ref _, _ :: _, _, _ |
    .slice .., _ :: _, _, _ => rfl

private theorem State.get_snoc (st : State) (path : Core.Path) (k : Nat) :
    st.get { path with sel := path.sel ++ [k] } = (st.get path).bind (·.get [k]) := by
  simp only [State.get]; split <;> simp [Core.Val.get_append]

private theorem State.set_snoc (st : State) (path : Core.Path) (k : Nat) (v : Val) :
    st.set { path with sel := path.sel ++ [k] } v =
      (st.get path).bind fun w => (w.set [k] v).bind (st.set path) := by
  simp only [State.set, State.get]
  split
  · rename_i cell hcell; simp only [Val.set_snoc]
    cases cell.get path.sel with
    | none => rfl
    | some w =>
      simp only [Option.bind_some]; cases w.set [k] v <;> simp [State.set, hcell]
  · rfl

/-- The place a reference parameter names resolves to the path of its target cell. -/
private theorem resolve_deref (width : Width) {scope : List Code} {c : Code} {exclusive : Bool}
    {level : Nat} (ref : Var scope (Code.ref exclusive level c)) (target : Var scope c)
    (located : (target.idx + level + 1 == scope.length) = true) {s : Store scope} {st : State}
    (hst : st.cells = s.cells) :
    (Core.Place.deref (.var ref.idx)).resolve width st =
      some ⟨st.cells.length - 1 - target.idx, []⟩ := by
  have hlen : st.cells.length = scope.length := by rw [hst, Store.length_cells]
  have hlt : ref.idx < st.cells.length := hlen ▸ ref.idx_lt
  have hvar := resolve_var width st hlt; have hget := get_var st hlt
  simp only [Core.Place.resolve] at hvar ⊢; simp only [hvar]; rw [hget]
  simp only [hst, Var.getElem_cells]; simp only [beq_iff_eq] at located
  show some (⟨level, []⟩ : Core.Path) = _
  rw [show level = st.cells.length - 1 - target.idx by omega, hst]

/-- A Core place under no more binders is itself. -/
private theorem shiftPlace_zero : ∀ p : Core.Place, shiftPlace 0 p = p
  | .var _ => rfl
  | .field base _ => by rw [shiftPlace, shiftPlace_zero base]
  | .index base a => by cases a <;> simp [shiftPlace, shiftAtom, shiftPlace_zero base]
  | .deref base => by rw [shiftPlace, shiftPlace_zero base]

/-- A place resolves alike in two states with the same cells. -/
private theorem resolve_cells (width : Width) {st st' : State} (h : st.cells = st'.cells) :
    ∀ p : Core.Place, p.resolve width st = p.resolve width st'
  | .var _ => by simp [Core.Place.resolve, h]
  | .field base _ => by simp [Core.Place.resolve, resolve_cells width h base]
  | .index base _ => by
    simp [Core.Place.resolve, resolve_cells width h base, State.get, State.cellAt, h]
  | .deref base => by
    simp [Core.Place.resolve, resolve_cells width h base, State.get, State.cellAt, h]

/-- A place without an element resolves to its static path in a state that holds a store of its
scope under more cells innermost, read under as many more binders. -/
private theorem Place.resolve_static (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    (hp : p.static = true) {s : Store scope} {st : State} {pre : List Val}
    (hst : st.cells = pre ++ s.cells) :
    (shiftPlace pre.length p.erase).resolve width st = some p.staticPath := by
  have hlen : st.cells.length = pre.length + scope.length := by simp [hst, Store.length_cells]
  induction p with
  | var _ v =>
    have := v.idx_lt;
    simp only [Place.erase, shiftPlace, Core.Place.resolve, hlen, Place.staticPath]
    split <;> simp_all <;> omega
  | field _ _ ih =>
    simp_all [Place.erase, shiftPlace, Core.Place.resolve, Place.static, Place.staticPath]
  | elem
  | span => simp [Place.static] at hp
  | @deref _ _ level _ ref target located =>
    have := ref.idx_lt; have hi : ref.idx + pre.length < st.cells.length := by omega
    have hg :
      st.get ⟨st.cells.length - 1 - (ref.idx + pre.length), []⟩ = some (.ref ⟨level, []⟩) := by
      rw [get_var st hi, hst, List.getElem?_append_right (by omega), Nat.add_sub_cancel,
        Var.getElem_cells];
      rfl
    simp only [beq_iff_eq] at located
    simp only [Place.erase, shiftPlace, Core.Place.resolve, hi, ite_true, hg, Place.staticPath]
    congr 2; omega

private theorem span_val {e : Bool} {path : Core.Path} {c : Code} (sp : (Code.span e path c).lean) :
    (Code.span e path c).val sp = .slice path sp.start sp.len :=
  (rfl)

private theorem slice_val {c : Code} (x : (Code.slice c).lean) :
    (Code.slice c).val x = .agg (x.toList.map c.val) :=
  (rfl)

private theorem arr_val {c : Code} {n : Nat} (a : (Code.arr c n).lean) :
    (Code.arr c n).val a = .agg (a.toList.map c.val) :=
  (rfl)

private theorem arr_getElem? {α : Type} {n : Nat} (a : Arr α n) (i : usize) (h : i < n) :
    a.toList[i]? = some a[i] := by simp [h]

private theorem tyList_admitsAll_get? {width : Width} :
    ∀ {fields : Core.TyList} {elems : List Val} {idx : Nat} {ty : Core.Ty} {v : Val},
      fields.admitsAll width elems = true → fields.get? idx = some ty → elems[idx]? = some v →
      ty.admits width v = true
  | .nil, _, _, _, _, _, hget, _ => by simp [Core.TyList.get?] at hget
  | .cons _ _, [], _, _, _, hadm, _, _ => by simp [Core.TyList.admitsAll] at hadm
  | .cons _ _, _ :: _, 0, _, _, hadm, hget, helem => by
    simp_all [Core.TyList.admitsAll, Core.TyList.get?]
  | .cons _ _, _ :: _, _ + 1, _, _, hadm, hget, helem => by
    simp only [Core.TyList.admitsAll, Bool.and_eq_true] at hadm
    exact tyList_admitsAll_get? hadm.2 hget helem

private theorem tyList_admitsAll_set {width : Width} :
    ∀ {fields : Core.TyList} {elems : List Val} {idx : Nat} {ty : Core.Ty} {v : Val},
      fields.admitsAll width elems = true → fields.get? idx = some ty → ty.admits width v = true →
      fields.admitsAll width (elems.set idx v) = true
  | .nil, _, _, _, _, _, hget, _ => by simp [Core.TyList.get?] at hget
  | .cons _ _, [], _, _, _, hadm, _, _ => by simp [Core.TyList.admitsAll] at hadm
  | .cons _ _, _ :: _, 0, _, _, hadm, hget, hv => by
    simp_all [Core.TyList.admitsAll, Core.TyList.get?]
  | .cons _ _, _ :: _, idx + 1, _, _, hadm, hget, hv => by
    obtain ⟨h1, h2⟩ := and_true_pair (by simpa [Core.TyList.admitsAll] using hadm)
    simp [Core.TyList.admitsAll, h1, tyList_admitsAll_set h2 hget hv]

private theorem tyList_admitsAll_ofList {width : Width} :
    ∀ {cs : List Code} (s : Store cs),
      cs.all (fun d => !d.ty.isByRef) = true →
      StoreFits width s →
      (Core.TyList.ofList (cs.map Code.ty)).admitsAll width s.cells = true := by
  intro cs
  induction cs with
  | nil => intro _ _ _; rfl
  | cons _ _ ih =>
    intro (x, s) hby hs
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hby
    simp only [List.map_cons, Core.TyList.ofList, Store.cells, Core.TyList.admitsAll,
      Bool.and_eq_true]
    exact ⟨(valFits_of_not_byRef hby.1).mp hs.1, ih s hby.2 hs.2⟩

private theorem tyList_admitsAt_get? {width : Width} :
    ∀ {payloads : Core.TyList} {tag : Nat} {ty : Core.Ty} {v : Val},
      payloads.admitsAt width tag v = true → payloads.get? tag = some ty → ty.admits width v = true
  | .nil, _, _, _, hadm, _ => by simp [Core.TyList.admitsAt] at hadm
  | .cons _ _, 0, _, _, hadm, hget => by
    simp only [Core.TyList.get?, Option.some.injEq] at hget; subst hget; exact hadm
  | .cons _ _, _ + 1, _, _, hadm, hget =>
    tyList_admitsAt_get? (by simpa [Core.TyList.admitsAt] using hadm)
      (by simpa [Core.TyList.get?] using hget)

private theorem tyList_admitsAt_of_get? {width : Width} :
    ∀ {payloads : Core.TyList} {tag : Nat} {ty : Core.Ty} {v : Val},
      payloads.get? tag = some ty → ty.admits width v = true → payloads.admitsAt width tag v = true
  | .nil, _, _, _, hget, _ => by simp [Core.TyList.get?] at hget
  | .cons _ _, 0, _, _, hget, hv => by
    simp only [Core.TyList.get?, Option.some.injEq] at hget; subst hget; exact hv
  | .cons _ ts, k + 1, ty, v, hget, hv =>
    tyList_admitsAt_of_get? (payloads := ts) (tag := k) hget hv

private theorem fieldTy_some {ty e : Core.Ty} {idx : Nat} (h : ty.fieldTy idx = some e) :
    ∃ fields linear, ty = .struct fields linear ∧ fields.get? idx = some e := by
  cases ty with
  | struct fields linear => exact ⟨fields, linear, rfl, h⟩
  | _ => cases h

private theorem Field.get_fits {width : Width} {c d : Code} (f : Field c d)
    (hty : c.ty.fieldTy f.idx = some d.ty) (hnot : d.ty.isByRef = false)
    {x : c.lean} (hx : ValFits width c x) : ValFits width d (f.get x) := by
  obtain ⟨fields, linear, hcty, hget⟩ := fieldTy_some hty
  rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty] at hx
  have hval := f.get_val x
  cases hcv : c.val x with
  | agg elems =>
    rw [hcv] at hx hval
    simp only [Core.Val.get] at hval
    cases hget_el : elems[f.idx]? with
    | none => rw [hget_el] at hval; cases hval
    | some elem =>
      rw [hget_el, Option.some.injEq] at hval
      exact (valFits_of_not_byRef hnot).mpr (tyList_admitsAll_get? hx hget (hval ▸ hget_el))
  | _ => rw [hcv] at hval; cases hval

private theorem valFits_of_set_field {width : Width} {c d : Code} {idx : Nat}
    (hty : c.ty.fieldTy idx = some d.ty) (hnot : d.ty.isByRef = false)
    {x : c.lean} (hx : ValFits width c x) {y : d.lean} (hy : ValFits width d y)
    {z : c.lean} (hz : (c.val x).set [idx] (d.val y) = some (c.val z)) : ValFits width c z := by
  obtain ⟨fields, linear, hcty, hget⟩ := fieldTy_some hty
  rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty] at hx ⊢
  rw [valFits_of_not_byRef hnot] at hy
  cases hcv : c.val x with
  | agg elems =>
    rw [hcv] at hx hz
    simp only [Core.Val.set] at hz
    split at hz <;> simp only [Option.some.injEq, reduceCtorEq] at hz
    rw [← hz]; exact tyList_admitsAll_set hx hget hy
  | _ => rw [hcv] at hz; cases hz

private theorem Fields.tyOk_cons {c d e : Code} {base : Fields c d} {f : Field d e}
    (h : (Fields.cons base f).tyOk = true) :
    base.tyOk = true ∧ d.ty.fieldTy f.idx = some e.ty ∧ e.ty.isByRef = false := by
  simpa [Fields.tyOk, Bool.and_eq_true, beq_iff_eq, and_assoc] using h

private theorem Place.tyOk_field {scope : List Code} {c d : Code} {base : Place scope c}
    {f : Field c d} (h : (Place.field base f).tyOk = true) :
    base.tyOk = true ∧ c.ty.fieldTy f.idx = some d.ty ∧ d.ty.isByRef = false := by
  simpa [Place.tyOk, Bool.and_eq_true, beq_iff_eq, and_assoc] using h

private theorem Place.tyOk_elem {scope : List Code} {c : Code} {n : Nat}
    {base : Place scope (Code.arr c n)} {i : Atom scope (Core.Scalar.code .usize)}
    (h : (Place.elem base i).tyOk = true) :
    base.tyOk = true ∧ c.ty.isByRef = false := by
  simpa [Place.tyOk, Bool.and_eq_true] using h

private theorem Place.tyOk_span {scope : List Code} {c root : Code} {e : Bool}
    {path : Core.Path} {n : Nat} {sv : Var scope (Code.span e path c)} {base : Var scope root}
    {fs : Fields root (Code.arr c n)}
    {located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true}
    {i : Atom scope (Core.Scalar.code .usize)}
    (h : (Place.span "" sv base fs located i).tyOk = true) :
    fs.tyOk = true ∧ c.ty.isByRef = false := by
  simpa [Place.tyOk, Bool.and_eq_true] using h

private theorem Fields.get_fits {width : Width} {c d : Code} (fs : Fields c d)
    (hty : fs.tyOk = true) {x : c.lean} (hx : ValFits width c x) : ValFits width d (fs.get x) := by
  induction fs with
  | nil => exact hx
  | cons _ f ih =>
    obtain ⟨hb, hft, hnot⟩ := Fields.tyOk_cons hty
    exact f.get_fits hft hnot (ih hb)

private theorem tyList_ofList_toList :
    ∀ (l : Core.TyList), Core.TyList.ofList l.toList = l
  | .nil => rfl
  | .cons _ ts => congrArg _ (tyList_ofList_toList ts)

private theorem all_admits_of_arr {width : Width} {elem : Core.Ty} :
    ∀ {cs : List Code} (s : Store cs),
      (cs.all fun d => !d.ty.isByRef) = true →
      (∀ d ∈ cs, d.ty = elem) →
      StoreFits width s →
      s.cells.all (elem.admits width) = true
  | [], _, _, _, _ => rfl
  | d :: ds, (s1, s2), hby, hty, hs => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hby
    simp only [Store.cells, List.all_cons, Bool.and_eq_true]
    have hd : d.ty = elem := hty d (by simp)
    exact ⟨hd ▸ (valFits_of_not_byRef hby.1).mp hs.1,
      all_admits_of_arr s2 hby.2 (fun d' hd' => hty d' (by simp [hd'])) hs.2⟩

private theorem Shape.buildK_fits {width : Width} {cs : List Code} {c : Code} (shape : Shape cs c)
    (fits : Bool) (hfit : fits = true → Shape.tyOk cs c = true)
    {s : Store cs} (hs : fits = true → StoreFits width s) {A : Type}
    {k : c.lean → Option A} {a : A} (h : shape.buildK s k = some a) :
    ∃ z, c.val z = .agg s.cells ∧ (fits = true → ValFits width c z) ∧ k z = some a := by
  obtain ⟨z, hz, hk⟩ := shape.buildK_val s k h
  refine ⟨z, hz, fun hf => ?_, hk⟩
  have hty := hfit hf
  have hs := hs hf
  simp only [Shape.tyOk, Bool.and_eq_true] at hty
  obtain ⟨hshape, hby⟩ := hty
  cases hcty : c.ty with
  | struct fields linear =>
    rw [hcty] at hshape
    simp only [beq_iff_eq] at hshape
    rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, hz, Core.Ty.admits]
    have hfields : fields = Core.TyList.ofList (cs.map Code.ty) := by
      rw [← hshape, tyList_ofList_toList]
    rw [hfields]
    exact tyList_admitsAll_ofList s hby hs
  | arr elem n =>
    rw [hcty] at hshape
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hshape
    rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, hz, Core.Ty.admits]
    have hlen : s.cells.length = n := by rw [Store.length_cells, hshape.1]
    simp [hlen, all_admits_of_arr s hby hshape.2 hs]
  | _ => rw [hcty] at hshape; cases hshape

private theorem Ctor.build_fits {width : Width} {c d : Code} (con : Ctor c d)
    (hty : Ctor.tyOk c d con.tag = true) {p : d.lean} (hp : ValFits width d p) :
    ValFits width c (con.build p) := by
  simp only [Ctor.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
  cases hcty : c.ty with
  | enum payloads linear =>
    rw [hcty, beq_iff_eq] at hty
    rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, con.build_val, Core.Ty.admits]
    exact tyList_admitsAt_of_get? hty.1 ((valFits_of_not_byRef hty.2).mp hp)
  | _ => rw [hcty] at hty; cases hty.1

private theorem Ctor.split_fits {width : Width} {c d : Code} (con : Ctor c d)
    (hty : Ctor.tyOk c d con.tag = true) {x : c.lean} (hx : ValFits width c x) {p : d.lean}
    (hp : c.val x = .enum con.tag (d.val p)) : ValFits width d p := by
  simp only [Ctor.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
  cases hcty : c.ty with
  | enum payloads linear =>
    rw [hcty, beq_iff_eq] at hty
    rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, hp, Core.Ty.admits] at hx
    exact (valFits_of_not_byRef hty.2).mpr (tyList_admitsAt_get? hx hty.1)
  | _ => rw [hcty] at hty; cases hty.1

private theorem arr_get_fits {width : Width} {c : Code} {n : Nat} {a : Arr c.lean n}
    (hnot : c.ty.isByRef = false) (ha : ValFits width (Code.arr c n) a) {i : usize}
    (hi : i < n) : ValFits width c a[i] := by
  have ha' : ((a.toList.map c.val).length == n &&
      (a.toList.map c.val).all (c.ty.admits width)) = true := ha
  simp only [Bool.and_eq_true, List.all_eq_true] at ha'
  exact (valFits_of_not_byRef hnot).mpr
    (ha'.2 _ (List.mem_map_of_mem (Vector.mem_toList_iff.mpr (Vector.getElem_mem hi))))

private theorem arr_set_fits {width : Width} {c : Code} {n : Nat} {a : Arr c.lean n}
    (hnot : c.ty.isByRef = false) (ha : ValFits width (Code.arr c n) a) {i : usize}
    (hi : i < n) (y : c.lean) (hy : ValFits width c y) :
    ValFits width (Code.arr c n) (a.set i y hi) := by
  have ha' : ((a.toList.map c.val).length == n &&
      (a.toList.map c.val).all (c.ty.admits width)) = true := ha
  simp only [Bool.and_eq_true, List.all_eq_true] at ha'
  change (((a.set i y hi).toList.map c.val).length == n &&
    ((a.set i y hi).toList.map c.val).all (c.ty.admits width)) = true
  simp only [Bool.and_eq_true, List.all_eq_true, List.length_map, Vector.length_toList,
    beq_iff_eq, true_and]
  rw [valFits_of_not_byRef hnot] at hy
  intro v hv
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  rw [Vector.getElem_toList, Vector.getElem_set]
  split
  · exact hy
  · exact ha'.2 _ (List.mem_map_of_mem (Vector.mem_toList_iff.mpr (Vector.getElem_mem _)))

private theorem arr_splice_fits {width : Width} {c : Code} {n : Nat} {a : Arr c.lean n}
    {y : Slice c.lean} {a' : Arr c.lean n} {start len : Nat}
    (ha : ValFits width (Code.arr c n) a) (hy : ValFits width (Code.slice c) y)
    (heq : a'.toList = a.toList.take start ++ y.toList ++ a.toList.drop (start + len)) :
    ValFits width (Code.arr c n) a' := by
  have ha' : ((a.toList.map c.val).length == n &&
      (a.toList.map c.val).all (c.ty.admits width)) = true := ha
  simp only [Bool.and_eq_true, List.all_eq_true] at ha'
  have hyfit : ∀ e ∈ y.toList, c.ty.admits width (c.val e) = true := by
    change (y.toList.map c.val).all (c.ty.admits width) = true at hy
    simpa [List.all_eq_true] using hy
  change ((a'.toList.map c.val).length == n &&
    (a'.toList.map c.val).all (c.ty.admits width)) = true
  simp only [Bool.and_eq_true, List.all_eq_true, List.length_map, Vector.length_toList,
    beq_iff_eq, true_and]
  intro v hv
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  rw [heq] at he
  simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · exact ha'.2 _ (List.mem_map_of_mem (List.mem_of_mem_take he))
  · exact hyfit _ he
  · exact ha'.2 _ (List.mem_map_of_mem (List.mem_of_mem_drop he))

private theorem admitsPassed_of_not_byRef {width : Width} {ty : Core.Ty} (h : ty.isByRef = false)
    {v : Val} : Core.Ty.admitsPassed width ty v = ty.admits width v := by
  cases ty <;> simp_all [Core.Ty.isByRef, Core.Ty.admitsPassed]

private theorem valFits_slice_iff {width : Width} {c : Code} {x : (Code.slice c).lean} :
    ValFits width (Code.slice c) x ↔
      ∀ e ∈ x.toList, c.ty.admits width (c.val e) = true := by
  change (x.toList.map c.val).all (c.ty.admits width) = true ↔ _
  simp [List.all_eq_true]

private theorem Fields.get_val {c d : Code} (fs : Fields c d) (x : c.lean) {st : State} {path : Core.Path}
    (hg : st.get path = some (c.val x)) :
    st.get { path with sel := path.sel ++ fs.sel } = some (d.val (fs.get x)) := by
  induction fs generalizing path with
  | nil => simpa [sel, get] using hg
  | cons base f ih =>
    rw [sel, get, ← List.append_assoc,
      State.get_snoc st { path with sel := path.sel ++ base.sel } f.idx, ih hg, Option.bind_some,
      f.get_val]

private theorem Fields.setK_val {c d : Code} (fs : Fields c d) (x : c.lean) (y : d.lean) {st : State}
    {path : Core.Path} (hg : st.get path = some (c.val x)) {A : Type} (k : c.lean → Option A)
    {a : A} (fits : Bool) (width : Width)
    (hfit : fits = true → fs.tyOk = true ∧ ValFits width c x ∧ ValFits width d y)
    (h : fs.setK x y k = some a) :
    ∃ z,
      st.set { path with sel := path.sel ++ fs.sel } (d.val y) = st.set path (c.val z) ∧
        (fits = true → ValFits width c z) ∧ k z = some a := by
  induction fs generalizing A with
  | nil => exact ⟨y, by simp [sel], fun hf => (hfit hf).2.2, h⟩
  | cons base f ih =>
    obtain ⟨w, hw, hk⟩ := f.setK_val (base.get x) y _ h
    have hwfit : fits = true → base.tyOk = true ∧ ValFits width c x ∧ ValFits width _ w := fun hf => by
      obtain ⟨hb, hft, hnot⟩ := Fields.tyOk_cons (hfit hf).1
      exact ⟨hb, (hfit hf).2.1, valFits_of_set_field hft hnot (base.get_fits hb (hfit hf).2.1) (hfit hf).2.2 hw⟩
    obtain ⟨z, hz, hzfit, hk'⟩ := ih w k hwfit hk
    refine ⟨z, ?_, hzfit, hk'⟩
    rw [sel, ← List.append_assoc, State.set_snoc st { path with sel := path.sel ++ base.sel } f.idx,
      base.get_val x hg]
    simp only [Option.bind_some, hw, hz]

/-- A chain of fields below a cell variable reads that cell's part at `path`. -/
private theorem Fields.span_at {scope : List Code} {root d : Code} {path : Core.Path}
    (base : Var scope root) (fs : Fields root d)
    (located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) :
    base.idx < st.cells.length ∧
      path.root = st.cells.length - 1 - base.idx ∧
      st.get ⟨path.root, []⟩ = some (root.val (base.get s)) ∧
      st.get path = some (d.val (fs.get (base.get s))) := by
  have hlen : st.cells.length = scope.length := by rw [hst, Store.length_cells]
  have hlt : base.idx < st.cells.length := hlen ▸ base.idx_lt
  simp only [Bool.and_eq_true, beq_iff_eq] at located
  have hroot : path.root = st.cells.length - 1 - base.idx := by omega
  have hbase : st.get ⟨path.root, []⟩ = some (root.val (base.get s)) := by
    rw [hroot, get_var st hlt, hst, Var.getElem_cells]
  refine ⟨hlt, hroot, hbase, ?_⟩
  have hfs := fs.get_val (base.get s) hbase
  cases path; simpa [located.2] using hfs

/-- Replace the part along `fields` below a cell variable, yielding the updated root value and
translating the state update at `path` to the root cell. -/
private theorem Fields.setK_span_at {scope : List Code} {root d : Code} {path : Core.Path}
    (base : Var scope root) (fs : Fields root d)
    (located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) (y : d.lean) {A : Type}
    (k : root.lean → Option A) {a : A} (fits : Bool) (width : Width)
    (hfit : fits = true → fs.tyOk = true ∧ ValFits width root (base.get s) ∧ ValFits width d y)
    (h : fs.setK (base.get s) y k = some a) :
    ∃ z, st.set path (d.val y) = st.set ⟨path.root, []⟩ (root.val z) ∧
      (fits = true → ValFits width root z) ∧ k z = some a := by
  obtain ⟨_, _, hbase, _⟩ := Fields.span_at base fs located hst
  obtain ⟨z, hz, hzfit, hk⟩ := fs.setK_val (base.get s) y hbase k fits width hfit h
  simp only [Bool.and_eq_true, beq_iff_eq] at located
  refine ⟨z, ?_, hzfit, hk⟩; cases path; simpa [located.2] using hz

/-- The cell of a slice variable holds a slice of `path`. -/
private theorem span_cells (width : Width) {scope : List Code} {c : Code} {e : Bool} {path : Core.Path}
    (sv : Var scope (Code.span e path c)) {s : Store scope} {st : State}
    (hst : st.cells = s.cells) :
    (Core.Place.var sv.idx).resolve width st = some ⟨st.cells.length - 1 - sv.idx, []⟩ ∧
      st.get ⟨st.cells.length - 1 - sv.idx, []⟩ =
        some (.slice path (sv.get s).start (sv.get s).len) := by
  have hlt : sv.idx < st.cells.length := by
    rw [hst, Store.length_cells]; exact sv.idx_lt
  exact
    ⟨resolve_var width st hlt, by
      rw [get_var st hlt, hst, Var.getElem_cells]; rfl⟩

private theorem bind_ite_throw {α A : Type} {P : Prop} [Decidable P] {v : α} {k : α → Option A}
    {r : A} (h : bind (if P then (pure v : Option α) else throw ()) k = some r) :
    P ∧ k v = some r := by
  obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
  split at hx <;> simp_all [pure, throw, throwThe, MonadExceptOf.throw]

private theorem bind_dite_throw {α A : Type} {P : Prop} [Decidable P] {v : P → α} {k : α → Option A}
    {r : A} (h : bind (if h : P then (pure (v h) : Option α) else throw ()) k = some r) :
    ∃ hp : P, k (v hp) = some r := by
  obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
  split at hx <;> simp_all [pure, throw, throwThe, MonadExceptOf.throw]

private theorem bind_guard_dite {α A : Type} {P Q : Prop} [Decidable P] [Decidable Q] {v : Q → α}
    {k : α → Option A} {r : A}
    (h :
      bind (if P then (if h : Q then (pure (v h) : Option α) else throw ()) else throw ()) k =
        some r) :
    ∃ _ : P, ∃ hq : Q, k (v hq) = some r := by
  split at h
  · exact ⟨‹_›, bind_dite_throw h⟩
  · obtain ⟨_, hx, _⟩ := Option.bind_eq_some_iff.mp h
    simp [throw, throwThe, MonadExceptOf.throw] at hx

private theorem arr_val_get {c : Code} {n : Nat} (a : Vector c.lean n) (i : usize) (h : i < n) :
    ((Code.arr c n).val a).get [i] = some (c.val a[i]) := by
  change (Val.agg (a.toList.map c.val)).get [i] = _
  simp [Core.Val.get, arr_getElem? a i h]

private theorem arr_val_set {c : Code} {n : Nat} (a : Vector c.lean n) (i : usize) (y : c.lean)
    (h : i < n) :
    ((Code.arr c n).val a).set [i] (c.val y) = some ((Code.arr c n).val (a.set i y h)) := by
  change
    (Val.agg (a.toList.map c.val)).set [i] (c.val y) = some (.agg ((a.set i y h).toList.map c.val))
  simp [Core.Val.set, arr_getElem? a i h, Vector.toList_set, ← List.map_set]

private theorem var_at_cells {scope : List Code} {c : Code} (v : Var scope c) {s : Store scope}
    {st : State} (hst : st.cells = s.cells) :
    v.idx < st.cells.length ∧
      st.get ⟨st.cells.length - 1 - v.idx, []⟩ = some (c.val (v.get s)) := by
  have hlt : v.idx < st.cells.length := by
    rw [hst, Store.length_cells]; exact v.idx_lt
  exact ⟨hlt, by rw [get_var st hlt, hst, Var.getElem_cells]⟩

/-- Where a place's value, passed to `k`, gives an answer, Core resolves the place to a path of
the place's variable that holds the value's encoding. -/
private theorem Place.getK_sound (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) (fits : Bool)
    (hfit : fits = true → p.tyOk = true ∧ StoreFits width s) :
    ∀ {A : Type} {k : c.lean → Option A} {a : A},
      p.getK s k = some a →
        ∃ path x,
          p.erase.resolve width st = some path ∧ st.get path = some (c.val x) ∧
            (fits = true → ValFits width c x) ∧ k x = some a := by
  induction p with
  | var _ v =>
    intro _ _ _ h; obtain ⟨hlt, hg⟩ := var_at_cells v hst
    exact ⟨_, v.get s, resolve_var width st hlt, hg, fun hf => v.get_fits (hfit hf).2, h⟩
  | field _ f ih =>
    intro _ _ _ h
    have hfit' : fits = true → _ ∧ StoreFits width s := fun hf =>
      ⟨(Place.tyOk_field (hfit hf).1).1, (hfit hf).2⟩
    obtain ⟨path, x, hr, hg, hxfit, hk⟩ := ih hfit' h
    refine ⟨{ path with sel := path.sel ++ [f.idx] }, f.get x,
      by simp [Place.erase, Core.Place.resolve, hr],
      by simp [State.get_snoc, hg, f.get_val], fun hf => ?_, hk⟩
    obtain ⟨_, hft, hnot⟩ := Place.tyOk_field (hfit hf).1
    exact f.get_fits hft hnot (hxfit hf)
  | @elem c' n _ i ih =>
    intro _ _ _ h
    have hfit' : fits = true → _ ∧ StoreFits width s := fun hf =>
      ⟨(Place.tyOk_elem (hfit hf).1).1, (hfit hf).2⟩
    obtain ⟨path, arr, hr, hg, harrfit, hk⟩ := ih hfit' h
    simp only [Op.idx] at hk; obtain ⟨hlt, hk⟩ := bind_dite_throw hk
    have hi := hst ▸ i.evalScalar_erase width s
    have hlen : (Vector.toList (arr : Vector c'.lean n)).length = n := Vector.length_toList
    rw [arr_val] at hg
    refine ⟨{ path with sel := path.sel ++ [i.den s] }, _,
      by simp [Place.erase, Core.Place.resolve, hr, hi, hg, Core.Scalar.nat, hlen, hlt],
      by simp [State.get_snoc, hg, Core.Val.get, arr_getElem? arr (i.den s) hlt], fun hf => ?_, hk⟩
    exact arr_get_fits (Place.tyOk_elem (hfit hf).1).2 (harrfit hf) hlt
  | deref _ ref target located =>
    intro _ _ _ h; obtain ⟨-, hg⟩ := var_at_cells target hst
    exact ⟨_, target.get s, resolve_deref width ref target located hst, hg,
      fun hf => target.get_fits (hfit hf).2, h⟩
  | @span c' _ _ path n _ sv base fs located i =>
    intro _ _ _ h; obtain ⟨hr, hg⟩ := span_cells width sv hst
    obtain ⟨-, -, -, harr⟩ := Fields.span_at base fs located hst
    obtain ⟨hi, hin, hk⟩ := bind_guard_dite (by simpa only [Place.getK, Op.spanIdx, Op.idx] using h)
    have hie := hst ▸ i.evalScalar_erase width s
    refine ⟨{ path with sel := path.sel ++ [(sv.get s).start + i.den s] }, _,
      by rw [Place.erase, Core.Place.resolve, hr, hie]; simp [hg, Core.Scalar.nat, hi],
      by rw [State.get_snoc, harr, Option.bind_some]; exact arr_val_get (c := c') (n := n) _ _ hin,
      fun hf => ?_, hk⟩
    obtain ⟨hfs, hnot⟩ := by simpa [Place.tyOk, Bool.and_eq_true] using (hfit hf).1
    exact arr_get_fits hnot (fs.get_fits hfs (base.get_fits (hfit hf).2)) hin

private theorem Place.getK_path (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    {s : Store scope} {st : State} (hst : st.cells = s.cells)
    {A : Type} {k : c.lean → Option A} {a : A} (h : p.getK s k = some a) :
    p.erase.resolve width st = some (p.path s) := by
  induction p generalizing A with
  | var _ v =>
    have hv := resolve_var width st (var_at_cells v hst).1
    simpa [Place.erase, Place.path, hst, Store.length_cells] using hv
  | field base f ih =>
    simp only [Place.getK] at h
    simp only [Place.erase, Place.path, Core.Place.resolve, ih h]
  | @elem c' n base i ih =>
    simp only [Place.getK] at h
    obtain ⟨_, arr, hr, hg, _, hk⟩ :=
      base.getK_sound width hst false (fun h => Bool.noConfusion h) h
    have hbase : base.erase.resolve width st = some (base.path s) := ih h
    cases hr.symm.trans hbase
    simp only [Op.idx] at hk; obtain ⟨hlt, _⟩ := bind_dite_throw hk
    have hi := hst ▸ i.evalScalar_erase width s
    have hlen : (Vector.toList (arr : Vector c'.lean n)).length = n := Vector.length_toList
    rw [arr_val] at hg
    simp [Place.erase, Place.path, Core.Place.resolve, hbase, hi, hg, Core.Scalar.nat, hlen, hlt]
  | deref _ ref target located =>
    have hd := resolve_deref width ref target located hst
    simpa [Place.erase, Place.path, hst, Store.length_cells] using hd
  | @span c' _ _ path n _ sv base fs located i =>
    obtain ⟨hr, hg⟩ := span_cells width sv hst
    obtain ⟨hi, _, _⟩ := bind_guard_dite (by simpa only [Place.getK, Op.spanIdx, Op.idx] using h)
    have hie := hst ▸ i.evalScalar_erase width s
    rw [Place.erase, Place.path, Core.Place.resolve, hr, hie]
    simp [hg, Core.Scalar.nat, hi]

private theorem atom_eq_of_frame {scope : List Code} {c : Code} (i : Atom scope c)
    (hval : ∀ x y : c.lean, c.val x = c.val y → x = y)
    (r : Nat) {s s1 : Store scope}
    (hidx : ∀ v, Place.atomVarIdx? i = some v → v ≠ r)
    (hframe : ∀ j ≠ r, s1.cells[j]? = s.cells[j]?) :
    i.den s1 = i.den s := by
  cases i with
  | var v =>
    have h1 := Var.getElem_cells v s1
    have h0 := Var.getElem_cells v s
    rw [hframe v.idx (hidx v.idx rfl)] at h1
    exact hval _ _ (Option.some.inj (h1.symm.trans h0))
  | lit _ _ => rfl
  | unit => rfl

private theorem usize_val_inj (x y : (Core.Scalar.code .usize).lean)
    (h : (Core.Scalar.code .usize).val x = (Core.Scalar.code .usize).val y) : x = y := by
  simp only [Code.val] at h
  exact Core.Val.scalar.inj h |>.2

private theorem atom_usize_eq_of_frame {scope : List Code}
    (i : Atom scope (Core.Scalar.code .usize)) (r : Nat) {s s1 : Store scope}
    (hidx : ∀ v, Place.atomVarIdx? i = some v → v ≠ r)
    (hframe : ∀ j ≠ r, s1.cells[j]? = s.cells[j]?) :
    i.den s1 = i.den s :=
  atom_eq_of_frame i usize_val_inj r hidx hframe

private theorem span_var_eq_of_frame {scope : List Code} {e : Bool} {path : Core.Path} {c : Code}
    (sv : Var scope (Code.span e path c)) (r : Nat) {s s1 : Store scope}
    (hne : sv.idx ≠ r) (hframe : ∀ j ≠ r, s1.cells[j]? = s.cells[j]?) :
    sv.get s1 = sv.get s := by
  have h1 : s1.cells[sv.idx]? = some ((Code.span e path c).val (sv.get s1)) :=
    Var.getElem_cells sv s1
  have h0 : s.cells[sv.idx]? = some ((Code.span e path c).val (sv.get s)) :=
    Var.getElem_cells sv s
  rw [hframe sv.idx hne] at h1
  have heq := Option.some.inj (h1.symm.trans h0)
  simp only [span_val] at heq
  cases h1' : sv.get s1; cases h0' : sv.get s
  rw [h1', h0'] at heq
  simp only [Core.Val.slice.injEq] at heq
  simp [heq.2.1, heq.2.2]
  rfl

private theorem placeGetKMono {scope : List Code} {c : Code} (p : Place scope c)
    {s : Store scope} {A B : Type} {f : c.lean → Option A} {g : c.lean → Option B}
    {a : A} {b : B} (h : p.getK s f = some a)
    (hfg : ∀ x, f x = some a → g x = some b) :
    p.getK s g = some b := by
  induction p generalizing A B with
  | var _ _ => exact hfg _ h
  | field base _ ih => exact ih h (fun _ hx => hfg _ hx)
  | elem base _ ih =>
    exact ih h (fun arr harr => by
      simp only [Op.idx] at harr ⊢
      obtain ⟨hlt, hk⟩ := bind_dite_throw harr
      simp [hlt, hfg _ hk])
  | deref _ _ _ _ => exact hfg _ h
  | span _ _ _ _ _ _ =>
    simp only [Place.getK, Op.spanIdx, Op.idx] at h ⊢
    obtain ⟨h1, h2, hk⟩ := bind_guard_dite h
    simp [h1, h2, hfg _ hk]

private theorem Place.path_eq_of_frame {scope : List Code} {c : Code} (p : Place scope c)
    (r : Nat) {s s1 : Store scope}
    (hidx : ∀ j ∈ p.indexVars, j ≠ r) (hframe : ∀ j ≠ r, s1.cells[j]? = s.cells[j]?) :
    p.path s1 = p.path s := by
  induction p with
  | var _ _ => rfl
  | deref _ _ _ _ => rfl
  | field base f ih =>
    simp only [Place.path, ih hidx]
  | elem base i ih =>
    simp only [Place.indexVars, List.mem_append, Option.mem_toList] at hidx
    have hi : ∀ v, Place.atomVarIdx? i = some v → v ≠ r := fun v hv => hidx v (.inl hv)
    have hbase : ∀ j ∈ base.indexVars, j ≠ r := fun j hj => hidx j (.inr hj)
    simp only [Place.path, ih hbase, atom_usize_eq_of_frame i r hi hframe]
  | span _ sv _ _ _ i =>
    simp only [Place.indexVars, List.mem_cons, Option.mem_toList] at hidx
    have hsv : sv.idx ≠ r := hidx sv.idx (.inl rfl)
    have hi : ∀ v, Place.atomVarIdx? i = some v → v ≠ r := fun v hv => hidx v (.inr hv)
    simp only [Place.path, span_var_eq_of_frame sv r hsv hframe,
      atom_usize_eq_of_frame i r hi hframe]

private theorem Place.getK_of_frame {scope : List Code} {c : Code} (p : Place scope c)
    (r : Nat) {s s1 : Store scope}
    (hidx : ∀ j ∈ p.indexVars, j ≠ r) (hframe : ∀ j ≠ r, s1.cells[j]? = s.cells[j]?)
    {A : Type} {k : c.lean → Option A} {a : A} (h : p.getK s k = some a) :
    ∃ x, p.getK s1 (fun y => some y) = some x := by
  induction p generalizing A with
  | var _ v => exact ⟨v.get s1, rfl⟩
  | field base f ih =>
    simp only [Place.getK] at h ⊢
    obtain ⟨x, hx⟩ := ih hidx h
    exact ⟨f.get x, placeGetKMono base hx (fun _ hy => by cases hy; rfl)⟩
  | @elem c' n base i ih =>
    simp only [Place.indexVars, List.mem_append, Option.mem_toList] at hidx
    have hi : ∀ v, Place.atomVarIdx? i = some v → v ≠ r := fun v hv => hidx v (.inl hv)
    have hbase : ∀ j ∈ base.indexVars, j ≠ r := fun j hj => hidx j (.inr hj)
    simp only [Place.getK] at h ⊢
    obtain ⟨arr, harr⟩ := ih hbase h
    obtain ⟨_, arr0, _, _, _, hk⟩ :=
      base.getK_sound .w64 (st := ⟨s.cells, [], 0⟩) rfl false (fun h => Bool.noConfusion h) h
    simp only [Op.idx] at hk; obtain ⟨hlt, _⟩ := bind_dite_throw hk
    have hid : i.den s1 = i.den s := atom_usize_eq_of_frame i r hi hframe
    let v : Vector c'.lean n := arr
    exact ⟨v[i.den s]'hlt, placeGetKMono base harr (fun _ hy => by
      cases hy; simp [v, hid, Op.idx, hlt])⟩
  | deref _ _ target _ => exact ⟨target.get s1, rfl⟩
  | span _ sv base fs _ i =>
    simp only [Place.indexVars, List.mem_cons, Option.mem_toList] at hidx
    have hsv : sv.idx ≠ r := hidx sv.idx (.inl rfl)
    have hi : ∀ v, Place.atomVarIdx? i = some v → v ≠ r := fun v hv => hidx v (.inr hv)
    obtain ⟨h1, h2, _⟩ := bind_guard_dite (by simpa only [Place.getK, Op.spanIdx, Op.idx] using h)
    have hid : i.den s1 = i.den s := atom_usize_eq_of_frame i r hi hframe
    simp only [Place.getK, Op.spanIdx, Op.idx, span_var_eq_of_frame sv r hsv hframe, hid]
    simp [h1, h2]

/-- Where replacing a place's value by `y` in a store, and passing the store to `k`, gives an
answer, Core resolves the place to a path, and replacing the value there by the encoding of `y`
gives the cells of that store, which differs from the first only at the place's variable. -/
private theorem Place.setK_sound (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) (fits : Bool) :
    ∀ {A : Type} (y : c.lean) {k : Store scope → Option A} {a : A},
      (fits = true → p.tyOk = true ∧ StoreFits width s ∧ ValFits width c y) →
      p.setK s y k = some a →
        ∃ path s',
          p.erase.resolve width st = some path ∧
            st.set path (c.val y) = some { st with cells := s'.cells } ∧
            (∀ i, i ≠ p.root → s'.cells[i]? = s.cells[i]?) ∧
            (fits = true → StoreFits width s') ∧ k s' = some a := by
  induction p with
  | var _ v =>
    intro _ y _ _ hfit h
    have hlt : v.idx < st.cells.length := (hst ▸ Store.length_cells s).symm ▸ v.idx_lt
    exact
      ⟨_, v.set s y, resolve_var width st hlt, by rw [set_var _ hlt, hst, Var.set_cells],
        fun _ hi => Var.set_frame v s _ hi, fun hf => v.set_fits (hfit hf).2.1 (hfit hf).2.2, h⟩
  | field base f ih =>
    intro _ y _ _ hfit h
    have hfit' : fits = true → base.tyOk = true ∧ StoreFits width s := fun hf =>
      ⟨(Place.tyOk_field (hfit hf).1).1, (hfit hf).2.1⟩
    obtain ⟨path, x, hr, hg, hxfit, hk⟩ := base.getK_sound width hst fits hfit' h
    obtain ⟨z, hz, hk⟩ := f.setK_val x y _ hk
    have hzfit : fits = true → base.tyOk = true ∧ StoreFits width s ∧ ValFits width _ z := fun hf => by
      obtain ⟨hb, hft, hnot⟩ := Place.tyOk_field (hfit hf).1
      exact ⟨hb, (hfit hf).2.1, valFits_of_set_field hft hnot (hxfit hf) (hfit hf).2.2 hz⟩
    obtain ⟨path', s', hr', hset, hframe, hs'fit, hk'⟩ := ih z hzfit hk
    cases hr.symm.trans hr'
    exact
      ⟨{ path with sel := path.sel ++ [f.idx] }, s', by simp [Place.erase, Core.Place.resolve, hr],
        by simp [State.set_snoc, hg, hz, hset], hframe, hs'fit, hk'⟩
  | @elem c' n base i ih =>
    intro _ y _ _ hfit h
    have hfit' : fits = true → base.tyOk = true ∧ StoreFits width s := fun hf =>
      ⟨(Place.tyOk_elem (hfit hf).1).1, (hfit hf).2.1⟩
    obtain ⟨path, arr, hr, hg, harrfit, hk⟩ := base.getK_sound width hst fits hfit' h
    simp only [Op.set] at hk; obtain ⟨hlt, hk⟩ := bind_dite_throw hk
    have ha'fit : fits = true → base.tyOk = true ∧ StoreFits width s ∧
        ValFits width (Code.arr c' n) (Vector.set arr (i.den s) y hlt) := fun hf => by
      obtain ⟨hb, hnot⟩ := Place.tyOk_elem (hfit hf).1
      exact ⟨hb, (hfit hf).2.1, arr_set_fits hnot (harrfit hf) hlt y (hfit hf).2.2⟩
    obtain ⟨_, s', hr', hset, hframe, hs'fit, hk'⟩ := ih _ ha'fit hk
    cases hr.symm.trans hr'
    have hi := hst ▸ i.evalScalar_erase width s
    have hlen : (Vector.toList (arr : Vector c'.lean n)).length = n := Vector.length_toList
    rw [arr_val] at hg
    exact
      ⟨{ path with sel := path.sel ++ [i.den s] }, s', by
        simp [Place.erase, Core.Place.resolve, hr, hi, hg, Core.Scalar.nat, hlen, hlt], by
        simp [State.set_snoc, hg, Core.Val.set, arr_getElem? arr (i.den s) hlt, ← List.map_set];
        exact hset, hframe, hs'fit, hk'⟩
  | deref _ ref target located =>
    intro _ y _ _ hfit h
    have hlt : target.idx < st.cells.length := (hst ▸ Store.length_cells s).symm ▸ target.idx_lt
    exact
      ⟨_, target.set s y, resolve_deref width ref target located hst, by
        rw [set_var _ hlt, hst, Var.set_cells], fun _ hi => Var.set_frame target s _ hi,
        fun hf => target.set_fits (hfit hf).2.1 (hfit hf).2.2, h⟩
  | @span c' root _ path n _ sv base fs located i =>
    intro _ y _ _ hfit h; obtain ⟨hr, hg⟩ := span_cells width sv hst
    obtain ⟨hlt, hroot, _, harr⟩ := Fields.span_at base fs located hst
    obtain ⟨hi, hin, hk⟩ := bind_guard_dite (by simpa only [Place.setK, Op.spanSet, Op.set] using h)
    dsimp only [named] at hk
    have ha'fit : fits = true → fs.tyOk = true ∧ ValFits width root (base.get s) ∧
        ValFits width (Code.arr c' n) (Vector.set (fs.get (base.get s)) ((sv.get s).start + i.den s) y hin) :=
      fun hf => by
        obtain ⟨hfs, hnot⟩ := by simpa [Place.tyOk, Bool.and_eq_true] using (hfit hf).1
        exact ⟨hfs, base.get_fits (hfit hf).2.1,
          arr_set_fits hnot (fs.get_fits hfs (base.get_fits (hfit hf).2.1)) hin y (hfit hf).2.2⟩
    obtain ⟨z, hz', hzfit, hk'⟩ :=
      Fields.setK_span_at base fs located hst _ _ fits width ha'fit hk
    have hie := hst ▸ i.evalScalar_erase width s; have hsetv := set_var st hlt (root.val z);
    rw [← hroot] at hsetv
    have harr_set :=
      arr_val_set (c := c') (n := n) (fs.get (base.get s)) ((sv.get s).start + i.den s) y hin
    exact
      ⟨{ path with sel := path.sel ++ [(sv.get s).start + i.den s] }, base.set s z, by
        rw [Place.erase, Core.Place.resolve, hr, hie]; simp [hg, Core.Scalar.nat, hi], by
        rw [State.set_snoc, harr, Option.bind_some, harr_set, Option.bind_some, hz', hsetv, hst,
          Var.set_cells],
        fun _ hj => Var.set_frame base s _ hj,
        fun hf => base.set_fits (hfit hf).2.1 (hzfit hf), hk'⟩

private theorem Atoms.mapM_eval (width : Width) {scope cs : List Code} (args : Atoms scope cs)
    (s : Store scope) :
    args.erase.mapM (Core.Atom.eval width s.cells) = some (args.store s).cells := by
  induction args <;> simp_all [Atoms.erase, Atoms.store, Store.cells, Atom.eval_erase]

/-- An atom under more binders, in cells with more variables innermost, has its value. -/
private theorem shiftAtom_eval (width : Width) (pre cells : List Val) (a : Core.Atom) :
    (shiftAtom pre.length a).eval width (pre ++ cells) = a.eval width cells := by
  cases a <;> simp [shiftAtom, Core.Atom.eval, List.getElem?_append_right]

private theorem State.cellAt_pre {st st' : State} {pre : List Val}
    (hcells : st'.cells = pre ++ st.cells) {r : Nat} (h : r < st.cells.length) :
    st'.cellAt r = st.cellAt r := by
  simp only [State.cellAt, hcells, List.length_append, h, ite_true,
    Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)]
  rw [List.getElem?_append_right (by omega),
    show pre.length + st.cells.length - 1 - r - pre.length = st.cells.length - 1 - r by omega]

/-- The value at a path of a state with more cells innermost. -/
private theorem State.get_pre {st st' : State} {pre : List Val} (hcells : st'.cells = pre ++ st.cells)
    {path : Core.Path} (h : path.root < st.cells.length) : st'.get path = st.get path := by
  simp only [State.get, State.cellAt_pre hcells h]

/-- Replacing the value at a path of a state with more cells innermost. -/
private theorem State.set_pre {st st' : State} {pre : List Val} (hcells : st'.cells = pre ++ st.cells)
    {path : Core.Path} (h : path.root < st.cells.length) (v : Val) :
    st'.set path v = (st.set path v).map fun st'' => { st' with cells := pre ++ st''.cells } := by
  simp only [State.set, State.cellAt_pre hcells h]
  cases hcell : st.cellAt path.root with
  | none => rfl
  | some cell =>
    have hidx : pre.length ≤ pre.length + st.cells.length - 1 - path.root := by omega
    cases hset : cell.set path.sel v <;>
      simp [hset, hcells, List.length_append, List.set_append_right _ _ hidx,
        show pre.length + st.cells.length - 1 - path.root - pre.length =
          st.cells.length - 1 - path.root by omega]

private theorem State.root_lt_of_get {st : State} {path : Core.Path} {v : Val} (h : st.get path = some v) :
    path.root < st.cells.length := by
  simp only [State.get, State.cellAt] at h; split at h <;> (try split at h) <;> simp_all

private theorem State.root_lt_of_set {st st' : State} {path : Core.Path} {v : Val}
    (h : st.set path v = some st') : path.root < st.cells.length := by
  simp only [State.set, State.cellAt] at h; split at h <;> (try split at h) <;> simp_all

private theorem Param.cells_codes {p : Param} {ps : List Param} (xs : Store (Param.codes (p :: ps))) :
    xs.cells = p.code.val xs.1 :: Store.cells (codes := Param.codes ps) xs.2 :=
  rfl

namespace Args

variable {scope : List Code} {ps : List Param}

/-- The Core values the atoms of a call give, where the variables the borrows bind hold
references to `paths`, in the order of the arguments. -/
def coreVals : {ps : List Param} → Args scope ps → Store scope → List Core.Path → List Val
  | _, .nil, _, _ => []
  | _, .val (c := c) a rest, s, paths => c.val (a.den s) :: rest.coreVals s paths
  | _, .ref _ _ rest, s, paths => .ref (paths.headD ⟨0, []⟩) :: rest.coreVals s paths.tail
  | _, .span (c := c) (e := e) (path := path) _ sv _ _ _ rest, s, paths =>
    (Code.span e path c).val (sv.get s) :: rest.coreVals s paths

/-- The places passed by reference resolve, in order, to `paths` in the state `st`. -/
inductive Resolve (width : Width) (st : State) :
    {ps : List Param} → Args scope ps → List Core.Path → Prop
  /-- no arguments -/
  | nil : Resolve width st .nil []
  /-- an atom, then the rest -/
  |
  val {c : Code} {ps : List Param} {a : Atom scope c} {rest : Args scope ps}
    {paths : List Core.Path} : Resolve width st rest paths → Resolve width st (.val a rest) paths
  /-- a place that resolves to `path`, then the rest -/
  |
  ref {c : Code} {ps : List Param} {exclusive : Bool} {p : Place scope c} {rest : Args scope ps}
    {path : Core.Path} {paths : List Core.Path} :
    p.erase.resolve width st = some path →
      Resolve width st rest paths → Resolve width st (.ref exclusive p rest) (path :: paths)
  /-- a slice, then the rest -/
  |
  span {c root : Code} {ps : List Param} {e exclusive : Bool} {path : Core.Path} {n : Nat}
    {sv : Var scope (Code.span e path c)} {base : Var scope root} {fs : Fields root (Code.arr c n)}
    {located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true}
    {rest : Args scope ps} {paths : List Core.Path} :
    Resolve width st rest paths → Resolve width st (.span exclusive sv base fs located rest) paths

/-- The values `xs` that the arguments pass in the store `s`: each atom's value, and for each
place passed by reference the value at its path of `paths` in the state `st`. -/
def Pass (st : State) (s : Store scope) :
    {ps : List Param} → Args scope ps → List Core.Path → Store (Param.codes ps) → Prop
  | _, .nil, _, _ => True
  | _, .val a rest, paths, xs => xs.1 = a.den s ∧ rest.Pass st s paths xs.2
  | _, .ref (c := c) _ _ rest, paths, xs =>
    st.get (paths.headD ⟨0, []⟩) = some (c.val xs.1) ∧ rest.Pass st s paths.tail xs.2
  | _, .span (c := c) (path := path) _ sv _ _ _ rest, paths, xs =>
    (∃ elems,
        st.get path = some (.agg elems) ∧
          (Code.slice c).val xs.1 = .agg ((elems.drop (sv.get s).start).take (sv.get s).len)) ∧
      rest.Pass st s paths xs.2

private theorem Resolve.length {width : Width} {st : State} {args : Args scope ps} {paths : List Core.Path}
    (h : args.Resolve width st paths) : paths.length = args.refs := by
  induction h <;> simp_all [refs]

private theorem static_of_lent {args : Args scope ps} (h : args.lent = 0) : args.static = true := by
  induction args with
  | span e _ _ _ _ _ _ => cases e <;> simp_all [lent, static]
  | _ => simp_all [lent, static]

private theorem refs_le_lent (args : Args scope ps) : args.refs ≤ args.lent := by
  induction args with
  | span e _ _ _ _ _ _ => cases e <;> simp [refs, lent] <;> omega
  | _ => simp [refs, lent] <;> omega

private def argsBasicOk {ps : List Param} (args : Args scope ps) : Bool :=
  args.lent ≤ 1 || args.static

private theorem basicOk_of_ok_not_borrow2 {ps : List Param} (args : Args scope ps)
    (hok : args.ok = true) (hnb : args.isBorrow2 = false) : argsBasicOk args = true := by
  simpa [Args.ok, argsBasicOk, hnb] using hok

/-- After a place passed by reference, the arguments of a call that is `argsBasicOk` are
`argsBasicOk` and pass places without elements, and the place has none either or is the only one. -/
private theorem ok_ref {exclusive : Bool} {c : Code} {p : Place scope c} {rest : Args scope ps}
    (h : argsBasicOk (Args.ref exclusive p rest) = true) :
    argsBasicOk rest = true ∧ rest.static = true ∧ (p.static = true ∨ rest.refs = 0) := by
  simp only [argsBasicOk, lent, static, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨hp, h⟩
  · have h0 : rest.lent = 0 := by
      have := of_decide_eq_true h; omega
    have := refs_le_lent rest; exact ⟨by simp [argsBasicOk, h0], static_of_lent h0, .inr (by omega)⟩
  · exact ⟨by simp [argsBasicOk, h], h, .inl hp⟩

/-- After a slice, the arguments of a call that is `argsBasicOk` are `argsBasicOk`, and after an
exclusive slice they pass places without elements. -/
private theorem ok_span {c root : Code} {e exclusive : Bool} {path : Core.Path} {n : Nat}
    {sv : Var scope (Code.span e path c)} {base : Var scope root} {fs : Fields root (Code.arr c n)}
    {located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true}
    {rest : Args scope ps} (h : argsBasicOk (Args.span exclusive sv base fs located rest) = true) :
    argsBasicOk rest = true ∧ (exclusive = true → rest.static = true) := by
  cases exclusive
  · exact ⟨h, by simp⟩
  · simp only [argsBasicOk, lent, static, Bool.or_eq_true] at h
    rcases h with h | h
    · have h0 : rest.lent = 0 := by
        have := of_decide_eq_true h; omega
      exact ⟨by simp [argsBasicOk, h0], fun _ => static_of_lent h0⟩
    · exact ⟨by simp [argsBasicOk, h], fun _ => h⟩

/-- Places without elements resolve to the same paths in any state that holds a store of the
scope. -/
private theorem Resolve.move {width : Width} {st st' : State} {s s' : Store scope}
    (hst : st.cells = s.cells) (hst' : st'.cells = s'.cells) :
    ∀ {ps : List Param} {args : Args scope ps} {paths : List Core.Path},
      args.static = true → args.Resolve width st paths → args.Resolve width st' paths
  | _, .nil, _, _, .nil => .nil
  | _, .val _ rest, _, hok, .val h => .val (Resolve.move hst hst' (args := rest) hok h)
  | _, .span _ _ _ _ _ rest, _, hok, .span h => .span (Resolve.move hst hst' (args := rest) hok h)
  | _, .ref _ p rest, _, hok, .ref hr h => by
    simp only [static, Bool.and_eq_true] at hok
    have e := p.resolve_static width hok.1 (pre := []) (by simpa using hst)
    have e' := p.resolve_static width hok.1 (pre := []) (by simpa using hst')
    simp only [List.length_nil, shiftPlace_zero] at e e'
    exact .ref (e'.trans (e.symm.trans hr)) (Resolve.move hst hst' hok.2 h)

/-- Where the arguments pass their values to `k`, each place resolves, in a Core state that holds
the store, to a path at which the place's value is, and `k` takes the values passed to the
answer. -/
private theorem storeK_sound (width : Width) (args : Args scope ps) {s : Store scope} {st : State}
    (hst : st.cells = s.cells) (fits : Bool)
    (hfit : fits = true → args.tyOk = true ∧ StoreFits width s)
    {A : Type} {k : Store (Param.codes ps) → Option A} {a : A}
    (h : args.storeK s k = some a) :
    ∃ xs paths, k xs = some a ∧ args.Pass st s paths xs ∧ args.Resolve width st paths ∧
      (fits = true → StoreFits width xs) := by
  induction args with
  | nil => exact ⟨(), [], h, trivial, .nil, fun _ => trivial⟩
  | val a _ ih =>
    obtain ⟨xs, paths, hk, pass, hr, hxs⟩ := ih hfit h
    exact ⟨(a.den s, xs), paths, hk, ⟨rfl, pass⟩, .val hr,
      fun hf => ⟨a.den_fits width (hfit hf).2, hxs hf⟩⟩
  | ref _ p _ ih =>
    have hfit' : fits = true → p.tyOk = true ∧ StoreFits width s := fun hf => by
      have hty := (hfit hf).1
      simp only [Args.tyOk, Bool.and_eq_true] at hty
      exact ⟨hty.1.1, (hfit hf).2⟩
    have hfit'' : fits = true → _ ∧ StoreFits width s := fun hf => by
      have hty := (hfit hf).1
      simp only [Args.tyOk, Bool.and_eq_true] at hty
      exact ⟨hty.2, (hfit hf).2⟩
    obtain ⟨path, x, hr, hg, hxfit, hk⟩ := p.getK_sound width hst fits hfit' h
    obtain ⟨xs, paths, hk', pass, hres, hxs⟩ := ih hfit'' hk
    exact ⟨(x, xs), path :: paths, hk', ⟨hg, pass⟩, .ref hr hres,
      fun hf => ⟨hxfit hf, hxs hf⟩⟩
  | span _ sv base fs located _ ih =>
    obtain ⟨-, -, -, harr⟩ := Fields.span_at base fs located hst
    obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
    have hfit'' : fits = true → _ ∧ StoreFits width s := fun hf => by
      have hty := (hfit hf).1
      simp only [Args.tyOk, Bool.and_eq_true] at hty
      exact ⟨hty.2, (hfit hf).2⟩
    obtain ⟨xs, paths, hk', pass, hres, hxs⟩ := ih hfit'' hk
    refine ⟨(x, xs), paths, hk', ⟨⟨_, by rwa [arr_val] at harr, ?_⟩, pass⟩, .span hres,
      fun hf => ?_⟩
    · obtain ⟨-, rfl⟩ := Op.sliceArr_eq_some.mp hx
      exact congrArg Val.agg (by simp [List.map_take, List.map_drop])
    · obtain ⟨-, rfl⟩ := Op.sliceArr_eq_some.mp hx
      have hty := (hfit hf).1
      simp only [Args.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
      have harr'' : (((fs.get (base.get s)).toList.map _).length == _ &&
          ((fs.get (base.get s)).toList.map _).all _) = true :=
        fs.get_fits hty.1.1 (base.get_fits (hfit hf).2)
      simp only [Bool.and_eq_true, List.all_eq_true] at harr''
      exact ⟨valFits_slice_iff.mpr fun e he =>
        harr''.2 _ (List.mem_map_of_mem (List.mem_of_mem_drop (List.mem_of_mem_take he))), hxs hf⟩

private theorem atoms_eval (width : Width) (s : Store scope) (pre : List Val) :
    ∀ {ps : List Param} (args : Args scope ps) (paths : List Core.Path),
      paths.length = args.refs →
        (∀ i (h : i < paths.length), pre[paths.length - 1 - i]? = some (.ref paths[i])) →
        (args.atoms pre.length).mapM (Core.Atom.eval width (pre ++ s.cells)) =
          some (args.coreVals s paths)
  | _, .nil, _, _, _ => by simp [atoms, coreVals]
  | _, .val _ rest, paths, hlen, hpre => by
    simp [atoms, coreVals, shiftAtom_eval, Atom.eval_erase,
      atoms_eval width s pre rest paths hlen hpre]
  | _, .span _ _ _ _ _ rest, paths, hlen, hpre => by
    simp only [atoms, coreVals, List.mapM_cons, shiftAtom_eval]
    simp [Core.Atom.eval, Var.getElem_cells, atoms_eval width s pre rest paths hlen hpre]
  | _, .ref _ _ _, [], hlen, _ => by simp [refs] at hlen
  | _, .ref _ _ rest, path :: paths, hlen, hpre => by
    simp only [refs, List.length_cons, Nat.add_right_cancel_iff] at hlen
    have h0 := hpre 0 (by simp)
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero,
      hlen] at h0
    have ih := atoms_eval width s pre rest paths hlen fun i h => by
      have := hpre (i + 1) (by simp; omega)
      simp only [List.length_cons, List.getElem_cons_succ] at this
      rwa [show paths.length + 1 - 1 - (i + 1) = paths.length - 1 - i by omega] at this
    simp [atoms, coreVals, Core.Atom.eval,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h0).1, h0, ih]

private theorem passArgs (args : Args scope ps) (wf : Param.wf ps = true) {st st' : State} {s : Store scope}
    {paths : List Core.Path} {xs : Store (Param.codes ps)} (pass : args.Pass st s paths xs)
    (hget : ∀ path v, st.get path = some v → st'.get path = some v) :
    st'.passArgs (ps.map Param.ty) (args.coreVals s paths) = some xs.cells := by
  induction args generalizing paths with
  | nil => exact rfl
  | val _ _
    ih =>
    simp only [Param.wf, List.all_cons, Bool.and_eq_true, Param.byValueOk, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    simp [State.passArgs, State.passArg, Param.ty, coreVals, wf.1, ih wf.2 pass.2, pass.1,
      Param.cells_codes, Param.code]
  | ref _ _ _ ih =>
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    simp only [List.map_cons, State.passArgs, State.passArg, Param.ty, Core.Ty.isByRef, coreVals,
      hget _ _ pass.1, ih wf.2 pass.2];
    rfl
  | span _ _ _ _ _ _
    ih =>
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    obtain ⟨⟨_, hg, hval⟩, pass⟩ := pass
    simp only [List.map_cons, State.passArgs, State.passArg, Param.ty, Core.Ty.isByRef, coreVals,
      span_val, hget _ _ hg, ih wf.2 pass, Param.cells_codes, Param.code, hval]

private theorem writeK_skip {width : Width} {scope : List Code} {ps : List Param} {s : Store scope}
    {st : State} {paths : List Core.Path} {fs : Store (Param.finals ps)} {B : Type}
    {k : Store scope → Option B} {b : B} {restKeeps : Nat → Bool} (p : Param) (coreVal : Val)
    (cv : List Core.Path → List Val) (hex : p.ty.isExclusive = false) (fits : Bool)
    (rest :
      ∃ s',
        k s' = some b ∧
          (∀ i, restKeeps i = true → s'.cells[i]? = s.cells[i]?) ∧
          (fits = true → StoreFits width s') ∧
          ∀ (st' : State) (pre : List Val),
            st'.cells = pre ++ st.cells →
              st'.writeBack (ps.map Param.ty) (cv paths) fs.cells =
                some { st' with cells := pre ++ s'.cells }) :
    ∃ s',
      k s' = some b ∧
        (∀ i, restKeeps i = true → s'.cells[i]? = s.cells[i]?) ∧
        (fits = true → StoreFits width s') ∧
        ∀ (st' : State) (pre : List Val),
          st'.cells = pre ++ st.cells →
            st'.writeBack ((p :: ps).map Param.ty) (coreVal :: cv paths) fs.cells =
              some { st' with cells := pre ++ s'.cells } :=
  let ⟨s', hk, frame, hs'fit, hwb⟩ := rest
  ⟨s', hk, frame, hs'fit, fun st' pre hst' => by
    simp only [List.map_cons, State.writeBack, hex]; exact hwb st' pre hst'⟩

private theorem isExclusive_false_of_byValueOk {c : Code}
    (h : Param.byValueOk (.val c) = true) : c.ty.isExclusive = false := by
  cases hty : c.ty <;> simp_all [Param.byValueOk, Core.Ty.isByRef, Core.Ty.isExclusive]

/-- Where writing back the final values `fs` gives an answer, Core's write-back of them, in any
state with more cells innermost than one that holds the store, writes the cells of the store that
`k` takes to the answer. The values Core passed, `coreVals` of any store `s0`, matter only at the
places passed by reference, and each place resolves where Core borrowed it, because it is the one
place or it has no element. -/
private theorem writeK_sound (width : Width) {s0 : Store scope} :
    ∀ {ps : List Param} (args : Args scope ps),
      Param.wf ps = true →
        argsBasicOk args = true →
        ∀ {s : Store scope} {st : State} {paths : List Core.Path},
          st.cells = s.cells →
            args.Resolve width st paths →
            ∀ {fs : Store (Param.finals ps)} {B : Type} {k : Store scope → Option B} {b : B}
              (fits : Bool),
              (fits = true →
                args.tyOk = true ∧ StoreFits width s0 ∧ StoreFits width s ∧ StoreFits width fs) →
              args.writeK s0 s fs k = some b →
                ∃ s',
                  k s' = some b ∧
                    (∀ i, args.keeps i = true → s'.cells[i]? = s.cells[i]?) ∧
                    (fits = true → StoreFits width s') ∧
                    ∀ (st' : State) (pre : List Val),
                      st'.cells = pre ++ st.cells →
                        st'.writeBack (ps.map Param.ty) (args.coreVals s0 paths) fs.cells =
                          some { st' with cells := pre ++ s'.cells }
  | _, .nil, _, _, s, st, _, hst, .nil, _, _, _, _, _, hfit, h =>
    ⟨s, h, fun _ _ => rfl, fun hf => (hfit hf).2.2.1, fun st' pre hst' => by
      show some st' = some { st' with cells := pre ++ s.cells }; rw [← hst, ← hst']⟩
  | _, .val (c := c) a rest, wf, hok, _, _, _, hst, .val hres, _, _, _, _, fits, hfit, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    exact writeK_skip (.val c) (c.val (a.den s0)) (rest.coreVals s0)
      (isExclusive_false_of_byValueOk wf.1) fits
      (writeK_sound width (s0 := s0) rest wf.2 hok hst hres fits hfit h)
  | _, .span (c := c) (e := e) (path := path) false sv _ _ _ rest, wf, hok, _, _, _, hst,
    .span hres, _, _, _, _, fits, hfit, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    exact writeK_skip (Param.bySlice false c) ((Code.span e path c).val (sv.get s0))
      (rest.coreVals s0) rfl fits
      (writeK_sound width (s0 := s0) rest wf.2 (ok_span hok).1 hst hres fits
        (fun hf => ⟨(and_true_pair (hfit hf).1).2, (hfit hf).2⟩) h)
  | _,
    .span (c := c) (root := root) (ps := ps) (path := path) (n := n) true sv base fs located rest,
    wf, hok, s, st, _, hst, .span hres, ys, _, _, _, fits, hfit, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    obtain ⟨hlt, hroot, _, harr⟩ := Fields.span_at base fs located hst
    obtain ⟨a', ha', hk1⟩ := Option.bind_eq_some_iff.mp h;
    obtain ⟨⟨_, _, h3⟩, ha''⟩ := Op.splice_eq_some.mp ha'
    have hfit' : fits = true → fs.tyOk = true ∧ ValFits width root (base.get s) ∧
        ValFits width (Code.arr c n) a' := fun hf => by
      have hty := (hfit hf).1
      simp only [Args.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
      have hs := (hfit hf).2.2.1
      refine ⟨hty.1.1, base.get_fits hs, arr_splice_fits (fs.get_fits hty.1.1 (base.get_fits hs))
        (hfit hf).2.2.2.1 (by rw [← ha'']; rfl)⟩
    obtain ⟨z, hz', hzfit, hk2⟩ :=
      Fields.setK_span_at base fs located hst a' _ fits width hfit' hk1
    let hfit'' : fits = true →
        rest.tyOk = true ∧ StoreFits width s0 ∧ StoreFits width (base.set s z) ∧
          StoreFits width ys.2 := fun hf =>
      ⟨(and_true_pair (hfit hf).1).2, (hfit hf).2.1,
        base.set_fits (hfit hf).2.2.1 (hzfit hf), (hfit hf).2.2.2.2⟩
    obtain ⟨s', hk, frame, hs'fit, hwb⟩ :=
      writeK_sound width (s0 := s0) rest wf.2 (ok_span hok).1 (st :=
        { st with cells := (base.set s z).cells }) rfl
        (Resolve.move hst rfl ((ok_span hok).2 rfl) hres) fits hfit'' hk2
    refine ⟨s', hk, fun i hi => ?_, hs'fit, fun st' pre hst' => ?_⟩
    · simp only [keeps, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
      exact (frame i hi.2).trans (Var.set_frame base s _ (Ne.symm hi.1))
    · have hsetv := set_var st hlt (root.val z);
      rw [← hroot, hst, ← Var.set_cells base s z] at hsetv
      rw [show ys.cells = (Code.slice c).val ys.1 :: Store.cells (codes := Param.finals ps) ys.2
          from rfl]
      have hlen : (ys.1.toList.map c.val).length = (sv.get s0).len := by
        simp only [List.length_map]; simp only [Slice.len] at h3; omega
      have hroot_lt := State.root_lt_of_get harr; rw [arr_val] at harr
      simp only [List.map_cons, Param.ty, coreVals, State.writeBack, Core.Ty.isExclusive, ite_true,
        State.writeArg, span_val, slice_val, State.get_pre hst' hroot_lt, harr, hlen,
        State.set_pre hst' hroot_lt]
      have hset' :
        st.set path
            (Val.agg
              (List.take (sv.get s0).start (List.map c.val (fs.get (base.get s)).toList) ++
                List.map c.val ys.1.toList ++
                List.drop ((sv.get s0).start + (sv.get s0).len)
                  (List.map c.val (fs.get (base.get s)).toList))) =
          some { st with cells := (base.set s z).cells } := by
        refine (congrArg (st.set path) ?_).trans (hz'.trans hsetv)
        refine Eq.trans ?_ (congrArg (Code.arr c n).val ha'');
        change Val.agg _ = Val.agg (List.map c.val _); simp [List.map_take, List.map_drop]; rfl
      simp only [hset', Option.map_some];
      exact hwb { st' with cells := pre ++ (base.set s z).cells } pre rfl
  | _, .ref (c := c) false _ rest, wf, hok, _, _, path :: paths, hst, .ref _ hres', _, _, _, _,
    fits, hfit, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    exact writeK_skip (paths := path :: paths) (Param.byRef false c) (.ref path)
      (fun ps => rest.coreVals s0 ps.tail) rfl fits
      (writeK_sound width (s0 := s0) rest wf.2 (ok_ref hok).1 hst hres' fits
        (fun hf => ⟨(and_true_pair (hfit hf).1).2, (hfit hf).2⟩) h)
  | _, .ref (c := c) (ps := ps) true p rest, wf, hok, s, st, _, hst, .ref hr hres', fs, _, _, _,
    fits, hfit, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    have hfit1 : fits = true → p.tyOk = true ∧ StoreFits width s ∧ ValFits width c fs.1 := fun hf =>
      ⟨(and_true_pair (and_true_pair (hfit hf).1).1).1, (hfit hf).2.2.1, (hfit hf).2.2.2.1⟩
    obtain ⟨_, s1, hr1, hset, hframe, hs1fit, hk1⟩ := p.setK_sound width hst fits fs.1 hfit1 h
    cases Option.some.inj (hr1.symm.trans hr)
    let hfit2 : fits = true →
        rest.tyOk = true ∧ StoreFits width s0 ∧ StoreFits width s1 ∧ StoreFits width fs.2 := fun hf =>
      ⟨(and_true_pair (hfit hf).1).2, (hfit hf).2.1, hs1fit hf, (hfit hf).2.2.2.2⟩
    obtain ⟨s', hk, frame, hs'fit, hwb⟩ :=
      writeK_sound width (s0 := s0) rest wf.2 (ok_ref hok).1 (st := { st with cells := s1.cells })
        rfl (Resolve.move hst rfl (ok_ref hok).2.1 hres') fits hfit2 hk1
    refine ⟨s', hk, fun i hi => ?_, hs'fit, fun st' pre hst' => ?_⟩
    · simp only [keeps, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi;
      rw [frame i hi.2, hframe i (Ne.symm hi.1)]
    · rw [show fs.cells = c.val fs.1 :: Store.cells (codes := Param.finals ps) fs.2 from rfl]
      simp only [List.map_cons, Param.ty, coreVals, State.writeBack, Core.Ty.isExclusive, ite_true,
        State.writeArg, State.set_pre hst' (State.root_lt_of_set hset), hset, Option.map_some,
        List.headD_cons, List.tail_cons]
      exact hwb { st' with cells := pre ++ s1.cells } pre rfl

/-- Each borrow of `bs`, under `n` binders and the borrows before it, resolves to its path of
`paths` in every state that holds `cells` under as many more cells. -/
inductive BorrowsResolve (width : Width) (cells : List Val) :
    Nat → List (Bool × Core.Ty × Core.Place) → List Core.Path → Prop
  /-- no borrows -/
  | nil {n : Nat} : BorrowsResolve width cells n [] []
  /-- a borrow whose place resolves to `path`, then the rest -/
  |
  cons {n : Nat} {exclusive : Bool} {ty : Core.Ty} {p : Core.Place}
    {bs : List (Bool × Core.Ty × Core.Place)} {path : Core.Path} {paths : List Core.Path} :
    (∀ (st : State) (more : List Val),
        more.length = n →
          st.cells = more ++ cells → (shiftPlace n p).resolve width st = some path) →
      BorrowsResolve width cells (n + 1) bs paths →
      BorrowsResolve width cells n ((exclusive, ty, p) :: bs) (path :: paths)

/-- The places passed by reference resolve as Core borrows them: the one place where Core borrows
it, and each place without an element whatever cells the borrows before it push. -/
private theorem Resolve.borrows {width : Width} {st : State} {s : Store scope} (hst : st.cells = s.cells) :
    ∀ {ps : List Param} {args : Args scope ps} {paths : List Core.Path} (n : Nat),
      (n = 0 ∧ argsBasicOk args = true) ∨ args.static = true →
        args.Resolve width st paths → BorrowsResolve width s.cells n args.borrows paths
  | _, .nil, _, _, _, .nil => .nil
  | _, .val _ rest, _, n, hok, .val h => Resolve.borrows hst (args := rest) n hok h
  | _, .span _ _ _ _ _ rest, _, n, hok, .span h =>
    Resolve.borrows hst (args := rest) n
      (hok.elim (fun h => .inl ⟨h.1, (ok_span h.2).1⟩) fun h => .inr (by simpa [static] using h)) h
  | _, .ref _ p rest, _, n, hok, .ref hr h => by
    refine
      .cons (fun st' more hn hc => ?_)
        (Resolve.borrows hst (n + 1)
          (hok.elim (fun h => .inr (ok_ref h.2).2.1) fun h => .inr (by simp_all [static])) h)
    by_cases hp : p.static = true
    · have e := p.resolve_static width hp (pre := []) (by simpa using hst)
      rw [List.length_nil, shiftPlace_zero] at e; rw [← hn, p.resolve_static width hp hc, ← e, hr]
    · have hn0 : n = 0 := by rcases hok with h | h <;> simp_all [static]
      subst hn0; rw [List.length_eq_zero_iff.mp hn, List.nil_append] at hc
      rw [shiftPlace_zero, resolve_cells width (hc.trans hst.symm), hr]

/-- The borrows of `bs` around a call, each place resolving to its path: the borrows push
references to the paths, and the call then runs on them and leaves the cells below them as it
leaves them. -/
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
        rw [← e]; exact hbody st' (by rw [hc, e]) hw
    refine ⟨steps, ?_⟩
    simp only [borrowLets, Core.Exp.eval, hr st.tick pre rfl hst, Option.map_some]
    rw [show pre.length + 1 = (Val.ref path :: pre).length from rfl]
    simp only [Outcome.value, he, Option.map_some]; rfl

private theorem storeK_unit {scope : List Code} {s : Store scope} :
    ∀ {ps : List Param} {a : Args scope ps} {A : Type} {k : Store (Param.codes ps) → Option A}
      {res : A}, a.storeK s k = some res → a.storeK s (fun _ => some ()) = some ()
  | _, .nil, _, _, _, _ => rfl
  | _, .val _ rest, _, _, _, h => storeK_unit (a := rest) h
  | _, .ref _ p rest, _, _, _, h => placeGetKMono p h (fun _ hx => storeK_unit (a := rest) hx)
  | _, .span _ _ _ _ _ rest, _, _, _, h => by
    simp only [Args.storeK] at h ⊢
    obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
    rw [hx]; exact storeK_unit (a := rest) hk

private theorem exclRefs_le_refs : ∀ {ps : List Param} (args : Args scope ps), args.exclRefs ≤ args.refs
  | _, .nil => Nat.le_refl 0
  | _, .val _ rest | _, .span _ _ _ _ _ rest => exclRefs_le_refs rest
  | _, .ref false _ rest => Nat.le_succ_of_le (exclRefs_le_refs rest)
  | _, .ref true _ rest => Nat.succ_le_succ (exclRefs_le_refs rest)

private theorem Resolve.move_after_setK {width : Width} {s s1 : Store scope} {st st1 : State}
    (hst : st.cells = s.cells) (hst1 : st1.cells = s1.cells) (r : Nat)
    (hframe : ∀ j ≠ r, s1.cells[j]? = s.cells[j]?) :
    ∀ {ps : List Param} {args : Args scope ps} {paths : List Core.Path},
      args.lent = 1 → args.refs = 1 → args.exclRefs = 1 →
        ∀ (pErase : Core.Place), args.borrow2Check (some (pErase, r)) = true →
        args.storeK s (fun _ => some ()) = some () →
        args.Resolve width st paths →
        args.Resolve width st1 paths
  | _, .nil, _, hl, _, _, _, _, _, _ => by simp [lent] at hl
  | _, .val _ rest, _, hl, hr, he, pE, hc, hsk, .val hres =>
    .val (Resolve.move_after_setK hst hst1 r hframe hl hr he pE hc hsk hres)
  | _, .span false _ _ _ _ rest, _, hl, hr, he, pE, hc, hsk, .span hres =>
    let ⟨_, _, hsk'⟩ := Option.bind_eq_some_iff.mp hsk
    .span (Resolve.move_after_setK hst hst1 r hframe hl hr he pE hc (storeK_unit hsk') hres)
  | _, .span true _ _ _ _ rest, _, hl, hr, _, _, _, _, _ => by
    have := refs_le_lent rest; simp [lent, refs] at hl hr; omega
  | _, .ref false _ rest, _, _, hr, he, _, _, _, _ => by
    have := exclRefs_le_refs rest
    simp [refs, exclRefs] at hr he; omega
  | _, .ref true q rest, _, hl, hr, _, pE, hc, hsk, .ref hrq hres => by
    have hl0 : rest.lent = 0 := by simp [lent] at hl; omega
    simp only [borrow2Check, Bool.and_eq_true, Bool.not_eq_eq_eq_not] at hc
    have hidx : ∀ j ∈ q.indexVars, j ≠ r := fun j hj => by
      intro heq; subst heq; simp_all
    obtain ⟨x, hx⟩ := q.getK_of_frame r hidx hframe hsk
    have hres_q : q.erase.resolve width st1 = some (q.path s1) := q.getK_path width hst1 hx
    rw [q.path_eq_of_frame r hidx hframe] at hres_q
    have hq_old : q.erase.resolve width st = some (q.path s) := q.getK_path width hst hsk
    cases Option.some.inj (hq_old.symm.trans hrq)
    exact .ref hres_q (Resolve.move hst hst1 (static_of_lent hl0) hres)

private theorem writeK_sound_borrow2 (width : Width) {s0 : Store scope} :
    ∀ {ps : List Param} (args : Args scope ps),
      Param.wf ps = true →
        args.lent = 2 → args.refs = 2 → args.exclRefs = 2 →
        args.borrow2Check none = true →
        ∀ {s : Store scope} {st : State} {paths : List Core.Path},
          st.cells = s.cells →
            args.Resolve width st paths →
            args.storeK s (fun _ => some ()) = some () →
            ∀ {fs : Store (Param.finals ps)} {B : Type} {k : Store scope → Option B} {b : B}
              (fits : Bool),
              (fits = true →
                args.tyOk = true ∧ StoreFits width s0 ∧ StoreFits width s ∧ StoreFits width fs) →
              args.writeK s0 s fs k = some b →
                ∃ s',
                  k s' = some b ∧
                    (∀ i, args.keeps i = true → s'.cells[i]? = s.cells[i]?) ∧
                    (fits = true → StoreFits width s') ∧
                    ∀ (st' : State) (pre : List Val),
                      st'.cells = pre ++ st.cells →
                        st'.writeBack (ps.map Param.ty) (args.coreVals s0 paths) fs.cells =
                          some { st' with cells := pre ++ s'.cells }
  | _, .nil, _, hl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [lent] at hl
  | _, .val (c := c) a rest, wf, hl, hr, he, hc, _, _, _, hst, .val hres, hsk, _, _, _, _, fits,
    hfit, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    exact writeK_skip (Param.val c) (c.val (a.den s0)) (fun ps => rest.coreVals s0 ps)
      (isExclusive_false_of_byValueOk wf.1) fits
      (writeK_sound_borrow2 width rest wf.2 hl hr he hc hst hres hsk fits hfit h)
  | _, .span (path := path) false sv base fs located rest, wf, hl, hr, he, hc, _, _, _, hst,
    .span hres, hsk, _, _, _, _, fits, hfit, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    obtain ⟨_, _, hsk'⟩ := Option.bind_eq_some_iff.mp hsk
    exact writeK_skip (Param.slice false _ _ _) (Val.slice path (sv.get s0).start (sv.get s0).len)
      (fun ps => rest.coreVals s0 ps) rfl fits
      (writeK_sound_borrow2 width rest wf.2 hl hr he hc hst hres (storeK_unit hsk') fits
        (fun hf => ⟨(and_true_pair (hfit hf).1).2, (hfit hf).2⟩) h)
  | _, .span true _ _ _ _ rest, _, hl, hr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    have := refs_le_lent rest; simp [lent, refs] at hl hr; omega
  | _, .ref false _ rest, _, _, hr, he, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by
    have := exclRefs_le_refs rest
    simp [refs, exclRefs] at hr he; omega
  | _, .ref (c := c) (ps := ps) true p rest, wf, hl, hr, he, hc, s, st, _, hst, .ref hrp hres',
    hsk, fs, _, _, _, fits, hfit, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    simp only [lent, refs, exclRefs] at hl hr he
    have hl1 : rest.lent = 1 := by omega
    have hr1' : rest.refs = 1 := by omega
    have he1 : rest.exclRefs = 1 := by omega
    have hrest_basic : argsBasicOk rest = true := by simp [argsBasicOk, hl1]
    have hfit1 : fits = true → p.tyOk = true ∧ StoreFits width s ∧ ValFits width c fs.1 := fun hf =>
      ⟨(and_true_pair (and_true_pair (hfit hf).1).1).1, (hfit hf).2.2.1, (hfit hf).2.2.2.1⟩
    obtain ⟨_, s1, hr1, hset, hframe, hs1fit, hk1⟩ := p.setK_sound width hst fits fs.1 hfit1 h
    cases Option.some.inj (hr1.symm.trans hrp)
    have hfit2 : fits = true →
        rest.tyOk = true ∧ StoreFits width s0 ∧ StoreFits width s1 ∧ StoreFits width fs.2 := fun hf =>
      ⟨(and_true_pair (hfit hf).1).2, (hfit hf).2.1, hs1fit hf, (hfit hf).2.2.2.2⟩
    obtain ⟨_, _, _, _, _, hsk_rest⟩ :=
      p.getK_sound width hst false (fun h => Bool.noConfusion h) hsk
    have hres'' :=
      Resolve.move_after_setK hst (st1 := { st with cells := s1.cells }) rfl p.root hframe hl1 hr1'
        he1 p.erase hc hsk_rest hres'
    obtain ⟨s', hk, frame, hs'fit, hwb⟩ :=
      writeK_sound width (s0 := s0) rest wf.2 hrest_basic (st := { st with cells := s1.cells }) rfl
        hres'' fits hfit2 hk1
    refine ⟨s', hk, fun i hi => ?_, hs'fit, fun st' pre hst' => ?_⟩
    · simp only [keeps, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
      rw [frame i hi.2, hframe i (Ne.symm hi.1)]
    · rw [show fs.cells = c.val fs.1 :: Store.cells (codes := Param.finals ps) fs.2 from rfl]
      simp only [List.map_cons, Param.ty, coreVals, State.writeBack, Core.Ty.isExclusive, ite_true,
        State.writeArg, State.set_pre hst' (State.root_lt_of_set hset), hset, Option.map_some,
        List.headD_cons, List.tail_cons]
      exact hwb { st' with cells := pre ++ s1.cells } pre rfl

private theorem borrow2Paths_eq_of_Resolve {width : Width} {s : Store scope} {st : State}
    (hst : st.cells = s.cells) :
    ∀ {ps : List Param} (args : Args scope ps) {paths : List Core.Path},
      args.refs = args.exclRefs →
      args.Resolve width st paths →
      args.storeK s (fun _ => some ()) = some () →
      args.borrow2Paths s = paths
  | _, .nil, _, _, .nil, _ => rfl
  | _, .val _ rest, _, hre, .val hres, hsk =>
    borrow2Paths_eq_of_Resolve hst rest hre hres hsk
  | _, .span _ _ _ _ _ rest, _, hre, .span hres, hsk =>
    let ⟨_, _, hsk'⟩ := Option.bind_eq_some_iff.mp hsk
    borrow2Paths_eq_of_Resolve hst rest hre hres (storeK_unit hsk')
  | _, .ref false _ rest, _, hre, .ref _ _, _ => by
    have := exclRefs_le_refs rest
    simp [refs, exclRefs] at hre; omega
  | _, .ref true p rest, _, hre, .ref hrp hres, hsk => by
    simp only [refs, exclRefs, Nat.add_right_cancel_iff] at hre
    have hp := p.getK_path width hst hsk
    cases Option.some.inj (hp.symm.trans hrp)
    obtain ⟨_, _, _, _, _, hsk'⟩ :=
      p.getK_sound width hst false (fun h => Bool.noConfusion h) hsk
    simp [borrow2Paths, borrow2Paths_eq_of_Resolve hst rest hre hres hsk']
where
  exclRefs_le_refs : ∀ {ps : List Param} (args : Args scope ps), args.exclRefs ≤ args.refs
    | _, .nil => Nat.le_refl 0
    | _, .val _ rest | _, .span _ _ _ _ _ rest => exclRefs_le_refs rest
    | _, .ref false _ rest => Nat.le_succ_of_le (exclRefs_le_refs rest)
    | _, .ref true _ rest => Nat.succ_le_succ (exclRefs_le_refs rest)

private theorem borrows_of_borrow1 :
    ∀ {ps : List Param} (args : Args scope ps),
      args.lent = 1 → args.refs = 1 → args.exclRefs = 1 →
      ∃ ty p, args.borrows = [(true, ty, p)]
  | _, .nil, hl, _, _ => by simp [lent] at hl
  | _, .val _ rest, hl, hr, he => borrows_of_borrow1 rest hl hr he
  | _, .span false _ _ _ _ rest, hl, hr, he => borrows_of_borrow1 rest hl hr he
  | _, .span true _ _ _ _ rest, hl, hr, _ => by
    have := refs_le_lent rest; simp [lent, refs] at hl hr; omega
  | _, .ref false _ rest, _, hr, he => by
    have := borrow2Paths_eq_of_Resolve.exclRefs_le_refs rest
    simp [refs, exclRefs] at hr he; omega
  | _, .ref (c := c) true q r, hl, hr, _ => by
    simp only [lent, refs] at hl hr
    have hr0 : r.refs = 0 := by omega
    have hnil : ∀ {ps : List Param} (a : Args scope ps), a.refs = 0 → a.borrows = [] := by
      intro _ a ha; induction a with
      | nil => rfl
      | val _ r ih => exact ih ha
      | span _ _ _ _ _ r ih => exact ih ha
      | ref _ _ _ => simp [refs] at ha
    refine ⟨.ref true c.ty, q.erase, ?_⟩
    simp [Args.borrows, hnil r hr0]

private theorem borrows_of_borrow2 :
    ∀ {ps : List Param} (args : Args scope ps),
      args.lent = 2 → args.refs = 2 → args.exclRefs = 2 →
      ∃ ty1 p1 ty2 p2, args.borrows = [(true, ty1, p1), (true, ty2, p2)]
  | _, .nil, hl, _, _ => by simp [lent] at hl
  | _, .val _ rest, hl, hr, he => borrows_of_borrow2 rest hl hr he
  | _, .span false _ _ _ _ rest, hl, hr, he => borrows_of_borrow2 rest hl hr he
  | _, .span true _ _ _ _ rest, hl, hr, _ => by
    have := refs_le_lent rest; simp [lent, refs] at hl hr; omega
  | _, .ref false _ rest, _, hr, he => by
    have := borrow2Paths_eq_of_Resolve.exclRefs_le_refs rest
    simp [refs, exclRefs] at hr he; omega
  | _, .ref (c := c) true p rest, hl, hr, he => by
    simp only [lent, refs, exclRefs] at hl hr he
    obtain ⟨ty2, p2, hrest⟩ := borrows_of_borrow1 rest (by omega) (by omega) (by omega)
    refine ⟨.ref true c.ty, p.erase, ty2, p2, ?_⟩
    simp [Args.borrows, hrest]

private theorem eval_borrow2Lets (ctx : Ctx) {body : Core.Exp} {cells cells' : List Val} {v : Val}
    {w : World} (ty1 ty2 : Core.Ty) (p1 p2 : Core.Place) (path1 path2 : Core.Path) (st : State)
    (hst : st.cells = cells)
    (hr1 : p1.resolve ctx.width st = some path1)
    (hr2 : p2.resolve ctx.width st = some path2)
    (hdisj : path1.disjoint path2 = true)
    (hbody :
      ∀ st' : State,
        st'.cells = [.ref path2, .ref path1, .agg [.ref path1, .ref path2]] ++ cells →
          st'.world = st.world →
          body.eval ctx st' =
            some ⟨.normal v, ⟨[.ref path2, .ref path1, .agg [.ref path1, .ref path2]] ++ cells',
              w, st'.steps + 1⟩⟩) :
    ∃ steps,
      (borrow2Lets [(true, ty1, p1), (true, ty2, p2)] body).eval ctx st =
        some ⟨.normal v, ⟨cells', w, steps⟩⟩ := by
  let pairVal : Val := .agg [.ref path1, .ref path2]
  let st1 := st.tick.tick.push pairVal
  let st2 := st1.tick.tick.push (.ref path1)
  let st3 := st2.tick.tick.push (.ref path2)
  have hb := hbody st3 (by simp [st3, st2, st1, pairVal, State.push, State.tick, hst]) rfl
  refine ⟨st3.steps + 1, ?_⟩
  have hr1' : p1.resolve ctx.width st.tick = some path1 := by
    rw [resolve_cells ctx.width (st := st.tick) (st' := st) rfl, hr1]
  have hr2' : p2.resolve ctx.width st.tick = some path2 := by
    rw [resolve_cells ctx.width (st := st.tick) (st' := st) rfl, hr2]
  have hlt1 : 0 < st1.tick.cells.length := by simp [st1, State.push, State.tick]
  have hget0 :
      Core.Place.resolve ctx.width st1.tick (.field (.var 0) 0) =
        some ⟨st.cells.length, [0]⟩ := by
    simp [Core.Place.resolve, st1, State.push, State.tick, hst]
  have hg0 : st1.tick.get ⟨st.cells.length, [0]⟩ = some (.ref path1) := by
    simp [State.get, State.cellAt, State.tick, st1, State.push, hst, pairVal, Core.Val.get]
  have hlt2 : 1 < st2.tick.cells.length := by simp [st2, st1, State.push, State.tick]
  have hget1 :
      Core.Place.resolve ctx.width st2.tick (.field (.var 1) 1) =
        some ⟨st.cells.length, [1]⟩ := by
    simp [Core.Place.resolve, st2, st1, State.push, State.tick, hst]
  have hg1 : st2.tick.get ⟨st.cells.length, [1]⟩ = some (.ref path2) := by
    simp [State.get, State.cellAt, State.tick, st2, st1, State.push, hst, pairVal,
      show cells.length < cells.length + 1 + 1 by omega, Core.Val.get]
  dsimp only [borrow2Lets]
  simp only [Core.Exp.eval, hr1', hr2', hdisj, ite_true, Outcome.value]
  rw [show st.tick.tick.push (Val.agg [Val.ref path1, Val.ref path2]) = st1 from rfl, hget0]
  dsimp only
  rw [hg0]
  dsimp only [Option.map_some]
  rw [show st1.tick.tick.push (Val.ref path1) = st2 from rfl, hget1]
  dsimp only
  rw [hg1]
  dsimp only [Option.map_some]
  rw [show st2.tick.tick.push (Val.ref path2) = st3 from rfl, hb]
  rfl

private theorem Resolve.borrows_resolve_2 {width : Width} {st : State} {s : Store scope}
    (_hst : st.cells = s.cells) {ps : List Param} {args : Args scope ps} {path1 path2 : Core.Path}
    {ty1 ty2 : Core.Ty} {p1 p2 : Core.Place}
    (hres : args.Resolve width st [path1, path2])
    (hb : args.borrows = [(true, ty1, p1), (true, ty2, p2)]) :
    p1.resolve width st = some path1 ∧ p2.resolve width st = some path2 := by
  induction args generalizing ty1 ty2 p1 p2 path1 path2 with
  | nil => simp [Args.borrows] at hb
  | val _ rest ih =>
    cases hres with
    | val h => exact ih h hb
  | span _ _ _ _ _ rest ih =>
    cases hres with
    | span h => exact ih h hb
  | ref exclusive q rest ih =>
    cases hres with
    | ref hrq h =>
      simp only [Args.borrows, List.cons.injEq, Prod.mk.injEq] at hb
      obtain ⟨⟨_, _, rfl⟩, hrest⟩ := hb
      have h2 : ∀ {ps : List Param} {a : Args scope ps} {paths : List Core.Path}
          {ty2 : Core.Ty} {p2 : Core.Place},
          a.Resolve width st paths → a.borrows = [(true, ty2, p2)] →
            paths = [path2] → p2.resolve width st = some path2 := by
        intro _ a paths ty2 p2 ha hba hp
        induction a generalizing paths with
        | nil => simp [Args.borrows] at hba
        | val _ r ih' => cases ha with | val h' => exact ih' h' hba hp
        | span _ _ _ _ _ r ih' => cases ha with | span h' => exact ih' h' hba hp
        | ref _ q2 r _ =>
          cases ha with
          | ref hrq2 _ =>
            simp only [Args.borrows, List.cons.injEq, Prod.mk.injEq] at hba
            cases hp; rwa [← hba.1.2.2]
      exact ⟨hrq, h2 h hrest rfl⟩

/-- Where the arguments pass their values to `k`, the Core term of a call of them gives back what
a Core call of those values gives back, with its final values written back as `writeK` writes
them. -/
private theorem eval_erase (ctx : Ctx) (callee : Core.Callee) (sig : Core.Sig) (args : Args scope ps)
    (hsig : sig.params = ps.map Param.ty) (wf : Param.wf ps = true) (hok : args.ok = true)
    {s : Store scope} (hdisj : args.disjointOk s = true) {st : State} (hst : st.cells = s.cells)
    (fits : Bool)
    (hfit : fits = true → args.tyOk = true ∧ StoreFits ctx.width s)
    {A : Type} {k : Store (Param.codes ps) → Option A} {a : A} (h : args.storeK s k = some a) :
    ∃ xs,
      k xs = some a ∧ (fits = true → StoreFits ctx.width xs) ∧
        ∀ (r : Core.CallResult) (fs : Store (Param.finals ps)),
          ctx.call callee sig xs.cells st.world = some r →
            r.finals = fs.cells →
            ∀ {B : Type} {k' : Store scope → Option B} {b : B},
              (fits = true → StoreFits ctx.width fs) →
              args.writeK s s fs k' = some b →
                ∃ s',
                  k' s' = some b ∧
                    (∀ i, args.keeps i = true → s'.cells[i]? = s.cells[i]?) ∧
                    (fits = true → StoreFits ctx.width s') ∧
                    ∃ steps,
                      (args.erase (.call callee sig)).eval ctx st =
                        some ⟨.normal r.result, ⟨s'.cells, r.world, steps⟩⟩ := by
  obtain ⟨xs, paths, hk, pass, hres, hxsfit⟩ := storeK_sound ctx.width args hst fits hfit h
  refine ⟨xs, hk, hxsfit, fun r fs hr hfs _ _ _ hfsfit hw => ?_⟩
  have hwfit : fits = true → args.tyOk = true ∧ StoreFits ctx.width s ∧ StoreFits ctx.width s ∧
      StoreFits ctx.width fs := fun hf => ⟨(hfit hf).1, (hfit hf).2, (hfit hf).2, hfsfit hf⟩
  by_cases hb : args.isBorrow2 = true
  · have hok2 : args.lent = 2 ∧ args.refs = 2 ∧ args.exclRefs = 2 ∧ args.borrow2Check none = true := by
      simp only [Args.isBorrow2, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        beq_iff_eq] at hb
      have hnb : argsBasicOk args = false := by simp [argsBasicOk, hb.1.1.1, hb.1.1.2]
      simp only [Args.ok] at hok
      change (argsBasicOk args || (args.isBorrow2 && args.borrow2Check none)) = true at hok
      simp_all
    obtain ⟨s', hk', frame, hs'fit, hwb⟩ :=
      writeK_sound_borrow2 ctx.width (s0 := s) args wf hok2.1 hok2.2.1 hok2.2.2.1 hok2.2.2.2
        hst hres (storeK_unit h) fits hwfit hw
    refine ⟨s', hk', frame, hs'fit, ?_⟩
    have hlen := hres.length
    have hlen2 : paths.length = 2 := by rw [hlen, hok2.2.1]
    rcases paths with _ | ⟨path1, _ | ⟨path2, _ | _⟩⟩
    · simp at hlen2
    · simp at hlen2
    · have hbp : args.borrow2Paths s = [path1, path2] :=
        borrow2Paths_eq_of_Resolve hst args (by rw [hok2.2.1, hok2.2.2.1]) hres (storeK_unit h)
      simp only [Args.disjointOk, hb, ite_true, hbp] at hdisj
      obtain ⟨ty1, p1, ty2, p2, hbor⟩ := borrows_of_borrow2 args hok2.1 hok2.2.1 hok2.2.2.1
      obtain ⟨hr1, hr2⟩ := Resolve.borrows_resolve_2 hst hres hbor
      have hat :=
        atoms_eval ctx.width s [.ref path2, .ref path1, .agg [.ref path1, .ref path2]] args
          [path1, path2] hlen fun i hi => by
          rcases i with _ | _ | _
          · rfl
          · rfl
          · exfalso; omega
      simp only [List.length_cons, List.length_nil] at hat
      rw [show (0 + 1 + 1 + 1 : Nat) = args.refs + 1 from by rw [hok2.2.1]] at hat
      obtain ⟨steps, he⟩ :=
        eval_borrow2Lets ctx (body := .call callee sig (args.atoms (args.refs + 1)))
          (cells := s.cells) (cells' := s'.cells) (v := r.result) (w := r.world)
          ty1 ty2 p1 p2 path1 path2 st hst hr1 hr2 hdisj fun st' hc hw' => by
          have hc' : st'.cells = [.ref path2, .ref path1, .agg [.ref path1, .ref path2]] ++ st.cells := by
            rw [hc, hst]
          have hpass :=
            passArgs args wf pass (st' := st') fun _ _ hv =>
              (State.get_pre hc' (State.root_lt_of_get hv)).trans hv
          simp only [Core.Exp.eval, hc, hat, hsig, hpass, hw', hr, hfs, hwb st' _ hc',
            Option.map_some, Core.Outcome.value]
      exact ⟨steps, by simp only [erase, hb, ite_true, hbor]; exact he⟩
    · simp at hlen2
  · have hnb : args.isBorrow2 = false := Bool.eq_false_iff.mpr hb
    have hbasic := basicOk_of_ok_not_borrow2 args hok hnb
    obtain ⟨s', hk', frame, hs'fit, hwb⟩ :=
      writeK_sound ctx.width (s0 := s) args wf hbasic hst hres fits hwfit hw
    refine ⟨s', hk', frame, hs'fit, ?_⟩
    have hlen := hres.length
    have hat :=
      atoms_eval ctx.width s ((paths.map Val.ref).reverse) args paths hlen fun i h => by
        rw [List.getElem?_reverse (by simp; omega)]
        simp only [List.length_map, List.getElem?_map]
        rw [show paths.length - 1 - (paths.length - 1 - i) = i by omega, List.getElem?_eq_getElem h]
        rfl
    simp only [List.length_reverse, List.length_map, hlen] at hat
    obtain ⟨steps, he⟩ :=
      eval_borrowLets ctx (body := .call callee sig (args.atoms args.refs)) (cells := s.cells)
        (cells' := s'.cells) (v := r.result) (w := r.world) args.borrows paths [] st
        (Resolve.borrows hst 0 (.inl ⟨rfl, hbasic⟩) hres) (by simp [hst]) fun st' hc hw' => by
        simp only [List.append_nil] at hc ⊢
        have hc' : st'.cells = (paths.map Val.ref).reverse ++ st.cells := by rw [hc, hst]
        have hpass :=
          passArgs args wf pass (st' := st') fun _ _ hv =>
            (State.get_pre hc' (State.root_lt_of_get hv)).trans hv
        simp only [Core.Exp.eval, hc, hat, hsig, hpass, hw', hr, hfs, hwb st' _ hc',
          Option.map_some, Core.Outcome.value]
    exact ⟨steps, by simpa [erase, hnb] using he⟩

private theorem admitsArgList_of_storeFits (width : Width) :
    ∀ {ps : List Param} (args : Args scope ps) (xs : Store (Param.codes ps)),
      Param.wf ps = true → args.tyOk = true → StoreFits width xs →
      Core.admitsArgList width (ps.map Param.ty) xs.cells = true
  | _, .nil, _, _, _, _ => rfl
  | _, .val _ rest, xs, wf, hty, hxs => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true, Param.byValueOk,
      Bool.not_eq_eq_eq_not, Bool.not_true] at wf
    simp only [List.map_cons, Param.ty, Param.cells_codes, Core.admitsArgList,
      admitsPassed_of_not_byRef wf.1, Bool.and_eq_true]
    exact ⟨(valFits_of_not_byRef wf.1).mp hxs.1,
      admitsArgList_of_storeFits width rest xs.2 wf.2 hty hxs.2⟩
  | _, .ref _ _ rest, xs, wf, hty, hxs => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    simp only [Args.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    simp only [List.map_cons, Param.ty, Param.cells_codes, Core.admitsArgList,
      Core.Ty.admitsPassed, Bool.and_eq_true]
    exact ⟨(valFits_of_not_byRef hty.1.2).mp hxs.1,
      admitsArgList_of_storeFits width rest xs.2 wf.2 hty.2 hxs.2⟩
  | _, .span (c := c) _ _ _ _ _ rest, xs, wf, hty, hxs => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    simp only [Args.tyOk, Bool.and_eq_true] at hty
    simp only [List.map_cons, Param.ty, Param.cells_codes, Core.admitsArgList,
      Core.Ty.admitsPassed, Bool.and_eq_true, Param.code, slice_val, List.all_eq_true]
    exact ⟨fun v hv => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv; exact valFits_slice_iff.mp hxs.1 e he,
      admitsArgList_of_storeFits width rest xs.2 wf.2 hty.2 hxs.2⟩

private theorem finals_fits_of_admitsFinalList (width : Width) :
    ∀ {ps : List Param} (args : Args scope ps) (xs : Store (Param.codes ps))
      (fs : Store (Param.finals ps)),
      Param.wf ps = true → args.tyOk = true →
      Core.admitsFinalList width (ps.map Param.ty) xs.cells fs.cells = true → StoreFits width fs
  | _, .nil, _, _, _, _, _ => trivial
  | _, .val _ rest, xs, fs, wf, hty, hadm => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    simp only [List.map_cons, Param.ty, Param.cells_codes, Core.admitsFinalList,
      isExclusive_false_of_byValueOk wf.1, Bool.false_eq_true, ↓reduceIte] at hadm
    exact finals_fits_of_admitsFinalList width rest xs.2 fs wf.2 hty hadm
  | _, .ref false _ rest, xs, fs, wf, hty, hadm
  | _, .span false _ _ _ _ rest, xs, fs, wf, hty, hadm => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    simp only [Args.tyOk, Bool.and_eq_true] at hty
    simp only [List.map_cons, Param.ty, Param.cells_codes, Core.admitsFinalList,
      Core.Ty.isExclusive, Bool.false_eq_true, ↓reduceIte] at hadm
    exact finals_fits_of_admitsFinalList width rest xs.2 fs wf.2 hty.2 hadm
  | _, .ref (c := c) true _ rest, xs, fs, wf, hty, hadm => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    simp only [Args.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    have hfs : fs.cells = c.val fs.1 :: Store.cells (codes := Param.finals _) fs.2 := rfl
    simp only [List.map_cons, Param.ty, Param.cells_codes, Core.admitsFinalList,
      Core.Ty.isExclusive, ↓reduceIte, hfs, Core.Ty.admitsPassed, Bool.and_eq_true] at hadm
    exact ⟨(valFits_of_not_byRef hty.1.2).mpr hadm.1.1,
      finals_fits_of_admitsFinalList width rest xs.2 fs.2 wf.2 hty.2 hadm.2⟩
  | _, .span (c := c) true _ _ _ _ rest, xs, fs, wf, hty, hadm => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    simp only [Args.tyOk, Bool.and_eq_true] at hty
    have hfs : fs.cells = (Code.slice c).val fs.1 :: Store.cells (codes := Param.finals _) fs.2 := rfl
    simp only [List.map_cons, Param.ty, Param.cells_codes, Core.admitsFinalList,
      Core.Ty.isExclusive, ↓reduceIte, hfs, Core.Ty.admitsPassed, Bool.and_eq_true,
      slice_val, List.all_eq_true] at hadm
    exact ⟨valFits_slice_iff.mpr fun e he => hadm.1.1 _ (List.mem_map_of_mem he),
      finals_fits_of_admitsFinalList width rest xs.2 fs.2 wf.2 hty.2 hadm.2⟩

end Args

/-- A Core meaning agrees with a function of the normal form over the world before a call: for
all arguments and worlds on which the function gives a result `x`, the meaning gives `read x` of
the world. The arguments are taken one by one, after the encoded values `vals` of those taken
before, so that `f.Agrees` of a function `f` that `mp def` made is this statement at `f`'s
parameters. -/
@[expose] public def Agree (m : Core.FnMeaning) {T : Type} (read : T → World → Core.CallResult) :
    (params : List Code) → (World → Fun params (Option T)) → List Val → Prop
  | [], f, vals =>
    ∀ world : World,
      (f world : Option T).isSome = true →
        m vals world = (f world : Option T).map fun x => read x world
  | p :: ps, f, vals => ∀ x : p.lean, Agree m read ps (fun w => f w x) (vals ++ [p.val x])

/-- What a function without effects gives back: its result's encoding and those of the final
values of its exclusive reference parameters, with the world as it was. -/
@[expose] public def outRead (result : Code) (ps : List Param) (o : Out result ps) (world : World) :
    Core.CallResult :=
  ⟨result.val o.result, o.finals.cells, world⟩

/-- The values of what an effectful call gives back, before the world. -/
@[expose] public def OutFx.store : {cs : List Code} → OutFx cs → Store cs
  | [], _ => ()
  | _ :: _, o => (o.1, OutFx.store o.2)

/-- The world after an effectful call. -/
@[expose] public def OutFx.world : {cs : List Code} → OutFx cs → World
  | [], w => w
  | _ :: _, o => OutFx.world o.2

/-- What an effectful function gives back: what `outRead` reads, with the world after the call. -/
@[expose] public def fxRead (result : Code) (ps : List Param) (o : OutFx (result :: Param.finals ps)) (_ : World) :
    Core.CallResult :=
  ⟨result.val (OutFx.store o).1, (OutFx.store o).2.cells, OutFx.world o⟩

private theorem OutFx.store_mk : {cs : List Code} → (s : Store cs) → (w : World) → (OutFx.mk s w).store = s
  | [], (), _ => rfl
  | _ :: _, (_, s), w => congrArg (Prod.mk _) (OutFx.store_mk s w)

private theorem OutFx.world_mk : {cs : List Code} → (s : Store cs) → (w : World) → (OutFx.mk s w).world = w
  | [], (), _ => rfl
  | _ :: _, (_, s), w => OutFx.world_mk s w

private theorem Fun.apply_agree {m : Core.FnMeaning} {T : Type} {read : T → World → Core.CallResult} :
    ∀ {cs : List Code} {f : Fun cs (Option T)} {vals : List Val} (xs : Store cs),
      Agree m read cs (fun _ => f) vals →
        ∀ {x : T},
          Fun.apply f xs = some x → ∀ world, m (vals ++ xs.cells) world = some (read x world)
  | [], _, _, _, agree, _, h, world => by
    simp only [Store.cells, List.append_nil]; simp only [Fun.apply] at h
    exact (agree world (by simp [h])).trans (by simp [h])
  | _ :: _, _, _, xs, agree, _, h, world => by
    simpa [Store.cells] using Fun.apply_agree xs.2 (agree xs.1) h world

/-- Every callee of a list agrees in an environment with its normal form. -/
@[expose] public def CalleesAgree (env : Core.Env) : List Callee → Prop
  | [] => True
  | g :: gs =>
    Agree (env g.sym) (outRead g.result g.params) (Param.codes g.params) (fun _ => g.fn) [] ∧
      CalleesAgree env gs

private theorem CalleesAgree.of_mem {env : Core.Env} {callees : List Callee} {g : Callee}
    (agree : CalleesAgree env callees) (mem : g ∈ callees) :
    Agree (env g.sym) (outRead g.result g.params) (Param.codes g.params) (fun _ => g.fn) [] := by
  induction mem with
  | head => exact agree.1
  | tail _ _ ih => exact ih agree.2

/-- A Core meaning agrees with a function of the normal form over arguments that fit their types,
and every result and final value it produces fits its type. -/
@[expose] public def AgreeFits (width : Width) (m : Core.FnMeaning) {T : Type}
    (fits : T → Prop) (read : T → World → Core.CallResult) :
    (params : List Code) → (World → Fun params (Option T)) → List Val → Prop
  | [], f, vals =>
    ∀ world : World,
      (f world : Option T).isSome = true →
        m vals world = (f world : Option T).map (fun x => read x world) ∧
          ∀ x, f world = some x → fits x
  | p :: ps, f, vals =>
    ∀ x : p.lean, ValFits width p x →
      AgreeFits width m fits read ps (fun w => f w x) (vals ++ [p.val x])

private theorem Fun.apply_agreeFits {width : Width} {m : Core.FnMeaning} {T : Type}
    {fits : T → Prop} {read : T → World → Core.CallResult} :
    ∀ {cs : List Code} {f : Fun cs (Option T)} {vals : List Val} (xs : Store cs),
      StoreFits width xs →
        AgreeFits width m fits read cs (fun _ => f) vals →
          ∀ {x : T},
            Fun.apply f xs = some x →
              ∀ world, m (vals ++ xs.cells) world = some (read x world) ∧ fits x
  | [], _, _, _, _, agree, _, h, world => by
    simp only [Store.cells, List.append_nil]; simp only [Fun.apply] at h
    obtain ⟨hm, hf⟩ := agree world (by simp [h])
    exact ⟨hm.trans (by simp [h]), hf _ h⟩
  | _ :: _, _, _, xs, hxs, agree, _, h, world => by
    simpa [Store.cells] using Fun.apply_agreeFits xs.2 hxs.2 (agree xs.1 hxs.1) h world

/-- Every callee of a list agrees in an environment with its normal form and preserves
`ValFits` / `StoreFits`. -/
@[expose] public def CalleesAgreeFits (width : Width) (env : Core.Env) : List Callee → Prop
  | [] => True
  | g :: gs =>
    AgreeFits width (env g.sym) (fun o => ValFits width g.result o.result ∧ StoreFits width o.finals)
      (outRead g.result g.params) (Param.codes g.params) (fun _ => g.fn) [] ∧
      CalleesAgreeFits width env gs

private theorem CalleesAgreeFits.of_mem {width : Width} {env : Core.Env} {callees : List Callee}
    {g : Callee} (agree : CalleesAgreeFits width env callees) (mem : g ∈ callees) :
    AgreeFits width (env g.sym) (fun o => ValFits width g.result o.result ∧ StoreFits width o.finals)
      (outRead g.result g.params) (Param.codes g.params) (fun _ => g.fn) [] := by
  induction mem with
  | head => exact agree.1
  | tail _ _ ih => exact ih agree.2

/-- A context whose calls return values admitted by the callee's signature when given admitted
arguments. -/
@[expose] public def CtxFits (ctx : Ctx) : Prop :=
  ∀ callee sig args world r,
    sig.admitsArgs ctx.width args = true →
      ctx.call callee sig args world = some r →
        sig.admitsResult ctx.width args r = true

/-! ## Joins and loops -/

private theorem afterJoin_next {result c : Code} {A : Type} (returns leaves : Bool) (x : c.lean)
    (ret : result.lean → Option A) (brk cont : Option A) (next : c.lean → Option A) :
    afterJoin returns leaves (joinNext returns leaves x) ret brk cont next = next x := by
  cases leaves <;> cases returns <;> rfl

/-- The store with the variables' values replaced by those of a tuple. -/
def Vars.restore {scope cs : List Code} : Vars scope cs → Store cs → Store scope → Store scope
  | .nil, _, s => s
  | .cons _ v rest, p, s => rest.restore p.2 (v.set s p.1)

private theorem Vars.pick_fits {width : Width} {scope cs : List Code} (vars : Vars scope cs)
    {s : Store scope} (hs : StoreFits width s) : StoreFits width (vars.pick s) := by
  induction vars with
  | nil => trivial
  | cons _ v _ ih => exact ⟨v.get_fits hs, ih⟩

private theorem Vars.restore_fits {width : Width} {scope cs : List Code} (vars : Vars scope cs)
    {p : Store cs} {s : Store scope} (hp : StoreFits width p) (hs : StoreFits width s) :
    StoreFits width (vars.restore p s) := by
  induction vars generalizing s with
  | nil => exact hs
  | cons _ v _ ih => exact ih hp.2 (v.set_fits hs hp.1)

private theorem Vars.unpick_eq {scope cs : List Code} {A : Type} (vars : Vars scope cs) (p : Store cs)
    (s : Store scope) (k : Store scope → Option A) : vars.unpick p s k = k (vars.restore p s) := by
  induction vars generalizing s <;> simp [Vars.unpick, Vars.restore, *]

private theorem Tuple.toStore_ofStore : {cs : List Code} → (s : Store cs) → toStore (ofStore s) = s
  | [], () => rfl
  | [_], (_, ()) => rfl
  | _ :: _ :: _, (_, s) => congrArg (Prod.mk _) (Tuple.toStore_ofStore s)

namespace Carried

variable {T : Type} {world : Bool}

@[simp]
private theorem val_mk (w : World) (x : T) : (mk w x : Carried world T).val = x := by cases world <;> rfl

/-- A state that holds the world `w'` gives it back, and one without the world gives `w`. -/
private theorem world_mk {w w' : World} (x : T) (h : world = true ∨ w' = w) :
    (mk w' x : Carried world T).world w = w' := by
  cases world; exact (h.resolve_left Bool.false_ne_true).symm; rfl

private theorem world_of_false (h : world = false) (p : Carried world T) (w : World) : p.world w = w := by
  subst h; rfl

end Carried

private theorem joinThen_eq {T B : Type} (world : Bool) (w : World) (x : Option (Carried world T))
    (k : World → T → Option B) : joinThen world w x k = bind x fun p => k (p.world w) p.val := by
  cases world <;> rfl

/-- Restoring the variables changes no other variable. -/
private theorem Vars.restore_other {scope cs : List Code} (vars : Vars scope cs) {i : Nat}
    (hi : i ∉ vars.idxs) :
    ∀ (p : Store cs) (s : Store scope), (vars.restore p s).cells[i]? = s.cells[i]? := by
  induction vars with
  | nil =>
    intro _ _; rfl
  | cons _ _ _ ih =>
    intro p s; simp only [Vars.idxs, List.mem_cons, not_or] at hi
    rw [Vars.restore, ih hi.2, Var.set_cells, List.getElem?_set_ne (Ne.symm hi.1)]

/-- A join gives back what its branches left: restoring the variables a store `s'` holds, over a
store `s` that differs from it only at those variables, gives `s'`. -/
private theorem Vars.restore_pick {scope cs : List Code} (vars : Vars scope cs) {s' : Store scope} :
    ∀ (s : Store scope),
      (∀ i, i ∉ vars.idxs → s'.cells[i]? = s.cells[i]?) →
        (vars.restore (vars.pick s') s).cells = s'.cells := by
  induction vars with
  | nil =>
    intro _ same; exact List.ext_getElem? fun i => (same i (by simp [Vars.idxs])).symm
  | cons _ v _ ih =>
    intro s same; apply ih; intro i hi; rw [Var.set_cells, List.getElem?_set]
    by_cases hv : v.idx = i
    · subst hv; rw [Var.getElem_cells v s']; simp [Store.length_cells, Var.idx_lt, Vars.pick]
    · simp only [hv, ite_false]; exact same i (by simp [Vars.idxs, hi, Ne.symm hv])

/-- The variables of a store `s'` that keeps each variable `keeps` holds of, given back as a tuple
over a store `s` that it agrees with there, give `s'`, when the variables and `keeps` cover the
scope. -/
private theorem Vars.restore_tuple {scope cs : List Code} (vars : Vars scope cs) {keeps : Nat → Bool}
    (covers : vars.covers keeps = true) {s s' : Store scope}
    (frame : ∀ i, i ∉ vars.idxs → keeps i = true → s'.cells[i]? = s.cells[i]?) :
    (vars.restore (Tuple.toStore (Tuple.ofStore (vars.pick s'))) s).cells = s'.cells := by
  rw [Tuple.toStore_ofStore]; refine vars.restore_pick s fun i hi => ?_
  by_cases hlt : i < scope.length
  · exact frame i hi (by simpa [hi] using List.all_eq_true.mp covers i (List.mem_range.mpr hlt))
  · simp [Store.length_cells, Nat.le_of_not_lt hlt]

/-- How a Core state holds the carried state of a loop that carries `vars` from the store `s` and
the world, or keeps the world `w` when it does not carry it. -/
def Vars.frame {scope cs : List Code} (vars : Vars scope cs) (world : Bool) (s : Store scope)
    (w : World) : Loop.Frame (Carried world (Tuple cs)) :=
  ⟨fun p => (vars.restore (Tuple.toStore p.val) s).cells, fun p => p.world w⟩

private theorem afterLoop_none {result : Code} {A : Type} (returns : Bool) (ret : result.lean → Option A)
    (next : Option A) : afterLoop returns none ret next = next := by cases returns <;> rfl

/-- The loop counter's number is the scalar's. -/
private theorem counter_toNat (s : Core.Scalar) (x : s.code.lean) :
    @Scalar.toNat _ s.counter.toScalar x = s.nat x := by cases s <;> rfl

/-! ## Arms of a `match` -/

private theorem evalArm_pad (ctx : Ctx) (a : Core.Exp) (rest : Core.ExpList) (st : State) :
    ∀ n, (padArms n (.cons a rest)).evalArm ctx n st = a.eval ctx st
  | 0 => by simp [padArms, Core.ExpList.evalArm]
  | n + 1 => by simp [padArms, Core.ExpList.evalArm, evalArm_pad ctx a rest st n]

/-- An arm before the arm of tag `n`, or after it, is the same arm of the arms without arm `n`. -/
private theorem evalArm_pad_ne (ctx : Ctx) (a : Core.Exp) (rest : Core.ExpList) (st : State) :
    ∀ {t : Nat} (n : Nat),
      t ≠ n → (padArms n (.cons a rest)).evalArm ctx t st = (padArms (n + 1) rest).evalArm ctx t st
  | 0, 0, h => absurd rfl h
  | _ + 1, 0, _ | 0, _ + 1, _ => by simp [padArms, Core.ExpList.evalArm]
  | _ + 1, n + 1, h => by
    simp only [padArms, Core.ExpList.evalArm]; exact evalArm_pad_ne ctx a rest st n (by omega)

private theorem dropArms_pad (arms : Core.ExpList) : ∀ n, dropArms n (padArms n arms) = arms
  | 0 => rfl
  | n + 1 => dropArms_pad arms n

/-! ## The theorem -/

private theorem bindName_eq {α β : Type} (name : Option String) (x : α) (k : α → β) :
    bindName name x k = k x := by cases name <;> rfl

/-- The setting of a run of a body: the context Core terms are evaluated in, and the evidence
that each callee agrees there with its normal form. This is a mix: `ctx` is data and `agree` is
evidence. -/
public structure Setting (callees : List Callee) where
  /-- the width, the environment of meanings and the oracle -/
  ctx : Ctx
  /-- each callee's meaning agrees with its normal form -/
  agree : CalleesAgree ctx.env callees

/-- A run of a term's denotation that gave an answer: the store it ran on, its continuations, and
the answer. This is data. -/
structure Ran (result : Code) (scope : List Code) (c : Code) (A : Type) where
  /-- the store the term ran on -/
  store : Store scope
  /-- what the term goes on to -/
  kont : Kont result scope c A
  /-- the answer -/
  answer : A

/-- The continuation of `k` for a Core signal takes the store `s` and the world `w` to the answer
`a`: the end of the term or a `return` with the encoding of a value, a `break`, or a
`continue`. -/
def Kont.Takes (fits : Bool) (width : Width) {result : Code} {scope : List Code} {c : Code} {A : Type}
    (k : Kont result scope c A) (s : Store scope) (w : World) : Signal → A → Prop
  | .normal v, a => ∃ x, v = c.val x ∧ (fits = true → ValFits width c x) ∧ k.next s w x = some a
  | .ret v, a => ∃ x, v = result.val x ∧ (fits = true → ValFits width result x) ∧ k.ret s w x = some a
  | .brk, a => k.brk s w = some a
  | .cont, a => k.cont s w = some a

/-- A Core outcome reaches the answer of a run: it leaves the term on the cells of a store that
keeps each variable `keeps` names, which with the outcome's world the run's continuation for its
signal takes to the answer. -/
def Ran.Reaches (fits : Bool) (width : Width) {result : Code} {scope : List Code} {c : Code} {A : Type}
    (run : Ran result scope c A) (keeps : Nat → Bool) (out : Outcome) : Prop :=
  ∃ s : Store scope,
    out.state.cells = s.cells ∧
      (fits = true → StoreFits width s) ∧
      (∀ i, keeps i = true → s.cells[i]? = run.store.cells[i]?) ∧
      run.kont.Takes fits width s out.state.world out.signal run.answer

variable {result : Code} {scope : List Code} {c : Code} {A : Type}

/-- A run reaches an outcome from a store `s1` that agrees with its own where `keeps1` holds. -/
private theorem Ran.Reaches.from {fits : Bool} {width : Width} {run : Ran result scope c A}
    {s1 : Store scope} {keeps1 keeps2 fewer : Nat → Bool} {out : Outcome}
    (reach : (⟨s1, run.kont, run.answer⟩ : Ran result scope c A).Reaches fits width keeps2 out)
    (frame : ∀ i, keeps1 i = true → s1.cells[i]? = run.store.cells[i]?)
    (sub : ∀ i, fewer i = true → keeps1 i = true ∧ keeps2 i = true) :
    run.Reaches fits width fewer out :=
  let ⟨s, hc, hfit, hf, ht⟩ := reach
  ⟨s, hc, hfit, fun i hi => (hf i (sub i hi).2).trans (frame i (sub i hi).1), ht⟩

/-- A term that leaves before its end leaves the term around it as it is: the continuations of
the term around it take its signal alike. -/
private theorem Ran.Reaches.abrupt {fits : Bool} {width : Width} {run : Ran result scope c A}
    {d : Code} {n : Store scope → World → d.lean → Option A} {keeps fewer : Nat → Bool}
    {sig : Signal} {st : State}
    (reach :
      (⟨run.store, run.kont.withNext n, run.answer⟩ : Ran result scope d A).Reaches fits width
        keeps ⟨sig, st⟩)
    (abrupt : ∀ v, sig ≠ .normal v) (sub : ∀ i, fewer i = true → keeps i = true) :
    run.Reaches fits width fewer ⟨sig, st⟩ := by
  obtain ⟨s, hc, hfit, hf, ht⟩ := reach
  refine ⟨s, hc, hfit, fun i hi => hf i (sub i hi), ?_⟩
  cases sig
  · exact absurd rfl (abrupt _)
  all_goals exact ht

/-- A run under the binder of one more variable reaches, once the binder is popped, what the run
around it reaches. -/
private theorem Ran.Reaches.pop {fits : Bool} {width : Width} {run : Ran result scope c A} {d : Code}
    {x : d.lean} {keeps : Nat → Bool} {out : Outcome}
    (reach :
      (⟨(x, run.store), run.kont.under, run.answer⟩ : Ran result (d :: scope) c A).Reaches fits
        width keeps out) :
    run.Reaches fits width (fun i => keeps (i + 1)) out.pop := by
  obtain ⟨s, hc, hfit, hf, ht⟩ := reach
  refine
    ⟨s.2, by simp [Outcome.pop, State.pop, hc, Store.cells], fun h => (hfit h).2, fun _ hi => by
      simpa [Store.cells] using hf _ hi, ?_⟩
  obtain ⟨sig, _⟩ := out; cases sig <;> exact ht

private theorem sound_val {fits : Bool} {run : Ran result scope c A} {st : State}
    (hst : st.cells = run.store.cells) {ce : Core.Exp} {ctx : Ctx} (x : c.lean)
    (hev : ce.eval ctx st = some (.value (c.val x) st.tick))
    (hstore : fits = true → StoreFits ctx.width run.store)
    (hx : fits = true → ValFits ctx.width c x)
    (hk : run.kont.next run.store st.world x = some run.answer) :
    ∃ out,
      ce.eval ctx st = some out ∧
        (false = false → out.state.world = st.world) ∧
          run.Reaches fits ctx.width (fun _ => true) out :=
  ⟨.value (c.val x) st.tick, hev, fun _ => rfl, run.store, hst, hstore, fun _ _ => rfl, x, rfl,
    hx, hk⟩

private def SoundAt (fits : Bool) {callees : List Callee} {result : Code} (setting : Setting callees)
    {scope : List Code} {c : Code} (t : Exp callees result scope c) : Prop :=
  t.ok = true →
    (fits = true →
      CalleesAgreeFits setting.ctx.width setting.ctx.env callees ∧ CtxFits setting.ctx ∧
        t.fitsOk = true) →
      ∀ {A : Type} (run : Ran result scope c A) (st : State),
        st.cells = run.store.cells →
          (fits = true → StoreFits setting.ctx.width run.store) →
            t.den setting.ctx run.store st.world run.kont = some run.answer →
            ∃ out,
              t.erase.eval setting.ctx st = some out ∧
                (t.fx = false → out.state.world = st.world) ∧
                run.Reaches fits setting.ctx.width t.keeps out

private theorem sound_letIn {fits : Bool} {callees : List Callee} {result : Code}
    (setting : Setting callees) {scope : List Code} {c d : Code} (name : Option String)
    (bound : Exp callees result scope c) (body : Exp callees result (c :: scope) d)
    (ihb : SoundAt fits setting bound) (ihbody : SoundAt fits setting body) :
    SoundAt fits setting (.letIn name bound body) := by
  intro hok hfits _ run st hst hstore h
  obtain ⟨hok1, hok2⟩ := and_true_pair hok
  obtain ⟨⟨sig, st1⟩, h1, hw1, reach1⟩ :=
    ihb hok1 (fun hf => ⟨(hfits hf).1, (hfits hf).2.1, (and_true_pair (hfits hf).2.2).1⟩)
      ⟨run.store, _, run.answer⟩ st.tick hst hstore h
  cases sig
  case normal =>
    obtain ⟨s1, hcells, hs1fit, hframe, x, rfl, hxfit, hk⟩ := reach1
    dsimp only [Kont.withNext] at hk hcells hw1; rw [bindName_eq] at hk
    obtain ⟨out2, h2, hw2, reach2⟩ :=
      ihbody hok2 (fun hf => ⟨(hfits hf).1, (hfits hf).2.1, (and_true_pair (hfits hf).2.2).2⟩)
        ⟨(x, s1), run.kont.under, run.answer⟩ (st1.push (c.val x))
        (by simp only [State.push, hcells, Store.cells])
        (fun hf => ⟨hxfit hf, hs1fit hf⟩) hk
    exact
      ⟨out2.pop, by simp only [Exp.erase, Core.Exp.eval, h1, h2, Option.map_some], fun hfx =>
        have ⟨hb, hbo⟩ := or_false_pair hfx;
        (hw2 hbo).trans (hw1 hb),
        reach2.pop.from hframe fun _ hi => and_true_pair hi⟩
  all_goals
    exact
      ⟨_, by simp only [Exp.erase, Core.Exp.eval, h1], fun hfx => hw1 (or_false_pair hfx).1,
        reach1.abrupt (by simp) fun _ hi => (and_true_pair hi).1⟩

private theorem sound_assign {fits : Bool} {callees : List Callee} {result : Code}
    (setting : Setting callees) {scope : List Code} {c : Code} (p : Place scope c)
    (rhs : Exp callees result scope c) (ih : SoundAt fits setting rhs) :
    SoundAt fits setting (.assign p rhs) := by
  intro hok hfits _ run st hst hstore h
  obtain ⟨⟨sig, st1⟩, h1, hw1, reach1⟩ :=
    ih hok (fun hf => ⟨(hfits hf).1, (hfits hf).2.1, (and_true_pair (hfits hf).2.2).2⟩)
      ⟨run.store, _, run.answer⟩ st.tick hst hstore h
  cases sig
  case normal =>
    obtain ⟨s1, hcells, hs1fit, hframe, x, rfl, hxfit, hk⟩ := reach1; dsimp only at hcells hw1 hk
    have hsetfit :
        fits = true → p.tyOk = true ∧ StoreFits setting.ctx.width s1 ∧ ValFits setting.ctx.width c x :=
      fun hf => ⟨(and_true_pair (hfits hf).2.2).1, hs1fit hf, hxfit hf⟩
    obtain ⟨path, s2, hr, hset, hframe2, hs2fit, hk2⟩ :=
      p.setK_sound setting.ctx.width hcells fits x hsetfit hk
    exact
      ⟨.value .unit { st1 with cells := s2.cells }, by
        simp only [Exp.erase, Core.Exp.eval, h1, hr, hset, Option.map_some, Core.Outcome.value],
        hw1, s2, rfl, hs2fit, fun i hi => by
        obtain ⟨hpi, hri⟩ := and_true_pair hi;
        rw [hframe2 i (Ne.symm (bne_iff_ne.mp hpi)), hframe i hri], (), rfl,
        fun _ => valFits_unit setting.ctx.width, hk2⟩
  all_goals
    exact
      ⟨_, by simp only [Exp.erase, Core.Exp.eval, h1], hw1,
        reach1.abrupt (by simp) fun _ hi => (and_true_pair hi).2⟩

private theorem sound_seq {fits : Bool} {callees : List Callee} {result : Code}
    (setting : Setting callees) {scope : List Code} {c d : Code} (first : Exp callees result scope c)
    (second : Exp callees result scope d) (ihf : SoundAt fits setting first)
    (ihs : SoundAt fits setting second) :
    SoundAt fits setting (.seq first second) := by
  intro hok hfits _ run st hst hstore h
  obtain ⟨hok1, hok2⟩ := and_true_pair hok
  obtain ⟨⟨sig, st1⟩, h1, hw1, reach1⟩ :=
    ihf hok1 (fun hf => ⟨(hfits hf).1, (hfits hf).2.1, (and_true_pair (hfits hf).2.2).1⟩)
      ⟨run.store, _, run.answer⟩ st.tick hst hstore h
  cases sig
  case normal =>
    obtain ⟨s1, hcells, hs1fit, hframe, _, rfl, _, hk⟩ := reach1
    obtain ⟨out2, h2, hw2, reach2⟩ :=
      ihs hok2 (fun hf => ⟨(hfits hf).1, (hfits hf).2.1, (and_true_pair (hfits hf).2.2).2⟩)
        ⟨s1, run.kont, run.answer⟩ st1 hcells hs1fit hk
    exact
      ⟨out2, by simp only [Exp.erase, Core.Exp.eval, h1, h2], fun hfx =>
        have ⟨hf, hs⟩ := or_false_pair hfx;
        (hw2 hs).trans (hw1 hf),
        reach2.from hframe fun _ hi => and_true_pair hi⟩
  all_goals
    exact
      ⟨_, by simp only [Exp.erase, Core.Exp.eval, h1], fun hfx => hw1 (or_false_pair hfx).1,
        reach1.abrupt (by simp) fun _ hi => (and_true_pair hi).1⟩

private theorem sound_join {fits : Bool} {callees : List Callee} {result : Code}
    (setting : Setting callees) {scope cs : List Code} {c : Code} (vars : Vars scope cs)
    (returns leaves world : Bool) (body : Exp callees result scope c)
    (ih : SoundAt fits setting body) :
    SoundAt fits setting (.join vars returns leaves world body) := by
  intro hok hfits _ run st hst hstore h
  obtain ⟨hkbc, hworld⟩ := and_true_pair hok; obtain ⟨hokb, hcov⟩ := and_true_pair hkbc
  have hworld : world = body.fx := beq_iff_eq.mp hworld
  rw [Exp.den, joinThen_eq] at h; obtain ⟨p, hp, hrest⟩ := Option.bind_eq_some_iff.mp h;
  rw [Vars.unpick_eq] at hrest
  obtain ⟨⟨sig, stO⟩, he, hw, s1, hcells, hs1fit, hframe, ht⟩ :=
    ih hokb hfits ⟨run.store, _, p⟩ st hst hstore hp
  have hwo : world = true ∨ stO.world = st.world := by
    cases world
    · exact .inr (hw hworld.symm)
    · exact .inl rfl
  have same := vars.restore_tuple hcov fun i _ hi => hframe i hi
  have hsrest : fits = true →
      StoreFits setting.ctx.width
        (vars.restore (Tuple.toStore (Tuple.ofStore (vars.pick s1))) run.store) :=
    fun hf => by
      rw [Tuple.toStore_ofStore]
      exact vars.restore_fits (vars.pick_fits (hs1fit hf)) (hstore hf)
  refine
    ⟨⟨sig, stO⟩, he, hw, vars.restore (Tuple.toStore (Tuple.ofStore (vars.pick s1))) run.store,
      hcells.trans same.symm, hsrest, fun i hi => by
      rw [same]; exact hframe i hi, ?_⟩
  cases sig <;> simp only [Kont.Takes] at ht ⊢
  case normal =>
    obtain ⟨x, hx, hxfit, hk⟩ := ht; cases hk
    simp only [Carried.val_mk, afterJoin_next, Carried.world_mk _ hwo] at hrest;
    exact ⟨x, hx, hxfit, hrest⟩
  case ret =>
    obtain ⟨x, hx, hxfit, hk⟩ := ht
    cases leaves <;> cases returns <;>
      simp only [joinRet, reduceCtorEq, pure, Option.some.injEq] at hk
    all_goals subst hk; refine ⟨x, hx, hxfit, ?_⟩
    all_goals
      simp only [Carried.val_mk, Carried.world_mk _ hwo, afterJoin, Loop.afterLeave,
        Loop.afterIf] at hrest ⊢;
      exact hrest
  all_goals
    cases leaves <;> simp only [joinLeave, reduceCtorEq, pure, Option.some.injEq] at ht
    subst ht
    simp only [Carried.val_mk, Carried.world_mk _ hwo, afterJoin, Loop.afterLeave] at hrest ⊢;
    exact hrest

private theorem iterate_fits {α ρ β : Type} [Counter α] {Inv : β → Prop} {RetFits : ρ → Prop}
    (body : α → β → Option (Loop.Step ρ β)) :
    ∀ (count lo : Nat) (s : β) {ret? : Option ρ} {p : β},
      (∀ i s', lo ≤ i → i < lo + count → Inv s' →
        ∀ step, body (Counter.ofNat i) s' = some step →
          match step with
          | .next s'' => Inv s''
          | .brk s'' => Inv s''
          | .ret v s'' => RetFits v ∧ Inv s'') →
      Inv s →
      Loop.iterate (fun i s => body (Counter.ofNat i) s) count lo s = some (ret?, p) →
      Inv p ∧ (∀ v, ret? = some v → RetFits v)
  | 0, _, s, _, _, _, hinv, h => by
    simp only [Loop.iterate, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hinv, fun _ hv => by cases hv⟩
  | count + 1, lo, s, ret?, p, hstep, hinv, h => by
    simp only [Loop.iterate] at h
    cases hb : body (Counter.ofNat lo) s with
    | none => rw [hb] at h; cases h
    | some step =>
      rw [hb] at h
      have hs' := hstep lo s (Nat.le_refl _) (by omega) hinv step hb
      cases step with
      | next s'' =>
        exact iterate_fits body count (lo + 1) s'' (fun i s' hlo hhi =>
          hstep i s' (by omega) (by omega)) hs' h
      | brk s'' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hs', fun _ hv => by cases hv⟩
      | ret v s'' =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hs'.2, fun _ hv => by cases hv; exact hs'.1⟩

private theorem counter_ofNat_fits (width : Width) :
    ∀ (ty : Core.Scalar) {hi : ty.code.lean}, ValFits width ty.code hi → ∀ (i : Nat),
      i < ty.nat hi → ValFits width ty.code (@Counter.ofNat _ ty.counter i)
  | .usize, hi, hhi, i, hlt => by
    rw [valFits_scalar] at hhi ⊢
    exact Nat.lt_trans hlt hhi
  | .u8, _, _, _, _ => valFits_nonUsize (by decide) _
  | .u32, _, _, _, _ => valFits_nonUsize (by decide) _
  | .u64, _, _, _, _ => valFits_nonUsize (by decide) _
  | .i32, _, _, _, _ => valFits_nonUsize (by decide) _
  | .i64, _, _, _, _ => valFits_nonUsize (by decide) _
  | .bool, _, _, _, _ => valFits_nonUsize (by decide) _

private theorem retCode_val_cast {result : Code} {b : Bool} (hb : b = true)
    (v : (retCode b result).lean) :
    (retCode b result).val v = result.val (cast (by simp [retCode, hb]) v) := by
  subst hb; rfl

private theorem afterLoop_true {result : Code} {A : Type} {returns : Bool} (hret : returns = true)
    (v : (retCode returns result).lean) (ret : result.lean → Option A) (next : Option A) :
    afterLoop returns (some v) ret next = ret (cast (by simp [retCode, hret]) v) := by
  subst hret; rfl

private theorem retStep_some_eq {result : Code} {β : Type} :
    ∀ {returns : Bool} {x : result.lean} {b : β}
      {step : Loop.Step (retCode returns result).lean β},
      retStep returns x b = some step →
        ∃ (hret : returns = true) (y : (retCode returns result).lean),
          step = .ret y b ∧ (retCode returns result).val y = result.val x ∧
            cast (by simp [retCode, hret]) y = x
  | false, _, _, _, h => by cases h
  | true, x, _, _, h => ⟨rfl, x, (Option.some.inj h).symm, rfl, rfl⟩

private theorem loop_body_step {fits : Bool} {callees : List Callee} {result : Code}
    (setting : Setting callees) {scope cs : List Code} {d : Code} (head : LoopHead scope)
    (vars : Vars scope cs) (body : Exp callees result (head.ty.code :: scope) d)
    (ih : SoundAt fits setting body) (hokb : body.ok = true)
    (hcov : vars.covers (fun i => body.keeps (i + 1)) = true)
    (hfits : fits = true → CalleesAgreeFits setting.ctx.width setting.ctx.env callees ∧
      CtxFits setting.ctx ∧ body.fitsOk = true)
    {s0 : Store scope} (hs0 : fits = true → StoreFits setting.ctx.width s0)
    (i : head.ty.code.lean) (hi : fits = true → ValFits setting.ctx.width head.ty.code i)
    (q : Carried head.world (Tuple cs)) (hq : fits = true → StoreFits setting.ctx.width (Tuple.toStore q.val))
    (st' : State) (hst' : st'.cells = (vars.restore (Tuple.toStore q.val) s0).cells)
    {step : Loop.Step (retCode head.returns result).lean (Carried head.world (Tuple cs))}
    (hstep : body.den setting.ctx (i, vars.restore (Tuple.toStore q.val) s0) st'.world
      (Kont.loop vars head.returns head.world) = some step) :
    ∃ (out : Outcome) (s2 : Store (head.ty.code :: scope)),
      body.erase.eval setting.ctx
          (st'.push (.scalar head.ty (@Scalar.toNat _ head.ty.counter.toScalar i))) = some out ∧
        (body.fx = false → out.state.world = st'.world) ∧
        out.pop.state.cells = (vars.restore (Tuple.toStore (Tuple.ofStore (vars.pick s2.2))) s0).cells ∧
        (fits = true → StoreFits setting.ctx.width (Tuple.toStore (Tuple.ofStore (vars.pick s2.2)))) ∧
        match step with
        | .next b =>
          (match out.signal with | .normal _ | .cont => True | _ => False) ∧
            b = Carried.mk out.state.world (Tuple.ofStore (vars.pick s2.2))
        | .brk b =>
          out.signal = .brk ∧
            b = Carried.mk out.state.world (Tuple.ofStore (vars.pick s2.2))
        | .ret y b =>
          ∃ v, out.signal = .ret v ∧ (retCode head.returns result).val y = v ∧
            b = Carried.mk out.state.world (Tuple.ofStore (vars.pick s2.2)) ∧
            (fits = true → ∀ (hret : head.returns = true),
              ValFits setting.ctx.width result (cast (by simp [retCode, hret]) y)) := by
  obtain ⟨out, he, hw, s2, hc2, hs2fit, hf2, ht⟩ :=
    ih hokb hfits ⟨(i, _), Kont.loop vars head.returns head.world, step⟩
      (st'.push (.scalar head.ty (@Scalar.toNat _ head.ty.counter.toScalar i)))
      (by simp only [State.push, Store.cells, hst', scalar_val, counter_toNat])
      (fun hf => ⟨hi hf, vars.restore_fits (hq hf) (hs0 hf)⟩) hstep
  have hcells : (vars.restore (Tuple.toStore (Tuple.ofStore (vars.pick s2.2))) s0).cells = s2.2.cells :=
    vars.restore_tuple hcov fun j hj hk => by
      have h' := hf2 (j + 1) hk; simp only [Store.cells, List.getElem?_cons_succ] at h'
      rw [h', vars.restore_other hj]
  have hpop : out.pop.state.cells =
      (vars.restore (Tuple.toStore (Tuple.ofStore (vars.pick s2.2))) s0).cells := by
    simp only [Outcome.pop, State.pop, hc2, Store.cells, List.tail_cons, hcells]
  have hpick : fits = true → StoreFits setting.ctx.width (Tuple.toStore (Tuple.ofStore (vars.pick s2.2))) :=
    fun hf => by rw [Tuple.toStore_ofStore]; exact vars.pick_fits (hs2fit hf).2
  refine ⟨out, s2, he, hw, hpop, hpick, ?_⟩
  obtain ⟨sig, _⟩ := out
  cases sig <;> simp only [Kont.Takes, Kont.loop] at ht
  · obtain ⟨_, _, _, hk⟩ := ht; cases hk; exact ⟨trivial, rfl⟩
  · cases ht; exact ⟨rfl, rfl⟩
  · cases ht; exact ⟨trivial, rfl⟩
  · obtain ⟨x, hx, hxfit, hk⟩ := ht
    obtain ⟨hret, y, rfl, hval, hcast⟩ := retStep_some_eq hk
    exact ⟨_, rfl, hval.trans hx.symm, rfl, fun hf _ => by rw [hcast]; exact hxfit hf⟩

private theorem sound_loop_fits {fits : Bool} {callees : List Callee} {result : Code}
    (setting : Setting callees) {scope cs : List Code} {d : Code} (head : LoopHead scope)
    (vars : Vars scope cs) (body : Exp callees result (head.ty.code :: scope) d)
    (ih1 : SoundAt fits setting body) (hokb : body.ok = true)
    (hcov : vars.covers (fun i => body.keeps (i + 1)) = true)
    (hfits : fits = true → CalleesAgreeFits setting.ctx.width setting.ctx.env callees ∧
      CtxFits setting.ctx ∧ body.fitsOk = true)
    {s : Store scope} (hstore : fits = true → StoreFits setting.ctx.width s) (w0 : World)
    {ret? : Option (retCode head.returns result).lean} {p : Carried head.world (Tuple cs)}
    (hrun : @Loop.run _ _ _ head.ty.counter ⟨head.lo.den s, head.hi.den s⟩ head.limit
      (Carried.mk w0 (Tuple.ofStore (vars.pick s)))
      (named head.name fun i q =>
        vars.unpick (Tuple.toStore q.val) s fun s' =>
          body.den setting.ctx (i, s') (q.world w0) (Kont.loop vars head.returns head.world)) =
      some (ret?, p))
    (hf : fits = true) :
    StoreFits setting.ctx.width (Tuple.toStore p.val) ∧
      (∀ v, ret? = some v → ∀ (hret : head.returns = true),
        ValFits setting.ctx.width result (cast (by simp [retCode, hret]) v)) := by
  simp only [Loop.run] at hrun
  split at hrun
  case isFalse => cases hrun
  case isTrue =>
    letI := head.ty.counter
    have hhi := head.hi.den_fits setting.ctx.width (hstore hf)
    exact iterate_fits
      (Inv := fun (q : Carried head.world (Tuple cs)) =>
        StoreFits setting.ctx.width (Tuple.toStore q.val))
      (RetFits := fun (v : (retCode head.returns result).lean) =>
        ∀ (hret : head.returns = true),
          ValFits setting.ctx.width result (cast (by simp [retCode, hret]) v))
      (named head.name fun i p =>
        vars.unpick (Tuple.toStore p.val) s fun s' =>
          body.den setting.ctx (i, s') (p.world w0) (Kont.loop vars head.returns head.world))
      (Scalar.toNat (head.hi.den s) - Scalar.toNat (head.lo.den s))
      (Scalar.toNat (head.lo.den s))
      (Carried.mk w0 (Tuple.ofStore (vars.pick s)))
      (fun i q _ hhi_lt hq step hstep => by
        simp only [named, Vars.unpick_eq] at hstep
        have hhi_lt' : i < head.ty.nat (head.hi.den s) :=
          lt_of_lt_of_eq (Nat.lt_of_lt_of_le hhi_lt (by omega))
            (counter_toNat head.ty (head.hi.den s))
        have hcnt : ValFits setting.ctx.width head.ty.code (@Counter.ofNat _ head.ty.counter i) :=
          counter_ofNat_fits setting.ctx.width head.ty hhi i hhi_lt'
        obtain ⟨out, s2, _, _, _, hpick, hsig⟩ :=
          loop_body_step setting head vars body ih1 hokb hcov hfits hstore
            (@Counter.ofNat _ head.ty.counter i) (fun _ => hcnt) q (fun _ => hq)
            ⟨(vars.restore (Tuple.toStore q.val) s).cells, q.world w0, 0⟩ rfl hstep
        cases step with
        | next _ | brk _ => simpa [hsig.2, Carried.val_mk] using hpick hf
        | ret _ _ =>
          obtain ⟨_, _, _, hb, hv⟩ := hsig
          exact ⟨hv hf, by simpa [hb, Carried.val_mk] using hpick hf⟩)
      (by simpa [Carried.val_mk, Tuple.toStore_ofStore] using vars.pick_fits (hstore hf))
      hrun

private theorem sound_loop {fits : Bool} {callees : List Callee} {result : Code}
    (setting : Setting callees) {scope cs : List Code} {d : Code} (head : LoopHead scope)
    (vars : Vars scope cs) (body : Exp callees result (head.ty.code :: scope) d)
    (ih0 : SoundAt false setting body) (ih1 : SoundAt fits setting body) :
    SoundAt fits setting (.loop head vars body) := by
  intro hok hfits _ run st hst hstore h
  obtain ⟨hkbv, hworld⟩ := and_true_pair hok; obtain ⟨hokb, hcov⟩ := and_true_pair hkbv
  have hworld : head.world = body.fx := beq_iff_eq.mp hworld
  obtain ⟨⟨ret?, p⟩, hrun, hafter⟩ := Option.bind_eq_some_iff.mp h; rw [Vars.unpick_eq] at hafter
  have kept :
    head.world = false → ∀ q : Carried head.world (Tuple cs), q.world st.world = st.world :=
    fun hwd q => Carried.world_of_false hwd q st.world
  have agrees :=
    @Loop.Agrees.mk _ _ _ head.ty.counter (retCode head.returns result).data
      ⟨setting.ctx, head.ty, head.lo.erase, head.hi.erase, body.erase⟩ st
      (vars.frame head.world run.store st.world)
      ⟨⟨head.lo.den run.store, head.hi.den run.store⟩, head.limit,
        Carried.mk st.world (Tuple.ofStore (vars.pick run.store)),
        named head.name fun i p =>
          vars.unpick (Tuple.toStore p.val) run.store fun s' =>
            body.den setting.ctx (i, s') (p.world st.world) (Kont.loop vars head.returns head.world)⟩
      (by simp only [hst, Atom.evalScalar_erase, counter_toNat])
      (by simp only [hst, Atom.evalScalar_erase, counter_toNat])
      (fun x q st' _ _ hold step hstep => by
        have hw' : q.world st.world = st'.world := hold.2.symm
        simp only [named, Vars.unpick_eq, hw'] at hstep
        obtain ⟨out, s2, he, hw, hpop, _, hsig⟩ :=
          loop_body_step setting head vars body ih0 hokb hcov (fun h => Bool.noConfusion h)
            (fun h => Bool.noConfusion h) x (fun h => Bool.noConfusion h) q
            (fun h => Bool.noConfusion h) st' hold.1 hstep
        have hworld' :
          out.pop.state.world =
            (vars.frame head.world run.store st.world).worldOf
              (Carried.mk out.state.world (Tuple.ofStore (vars.pick s2.2))) := by
          refine (Carried.world_mk _ ?_).symm
          rcases Bool.eq_false_or_eq_true head.world with hwd | hwd
          · exact .inl hwd
          · exact .inr ((hw (hworld ▸ hwd)).trans (hw'.symm.trans (kept hwd q)))
        dsimp only; rw [he, Option.map_some]
        cases step with
        | next b =>
          obtain ⟨sig, _⟩ := out
          cases sig <;> simp only at hsig
          all_goals first
            | exact False.elim hsig.1
            | exact ⟨by simpa [Vars.frame, Carried.val_mk, hsig.2, Outcome.pop] using hpop,
                hsig.2 ▸ hworld'⟩
        | brk b =>
          obtain ⟨sig, _⟩ := out
          cases hsig.1
          exact ⟨by simpa [Vars.frame, Carried.val_mk, hsig.2, Outcome.pop] using hpop,
            hsig.2 ▸ hworld'⟩
        | ret y b =>
          obtain ⟨v, hsig_eq, hval, hb, _⟩ := hsig
          simp only [Loop.StepAgrees, Outcome.pop, hsig_eq]
          exact ⟨hval.symm, by simpa [Vars.frame, Carried.val_mk, hb, Outcome.pop] using hpop,
            hb ▸ hworld'⟩)
      ⟨by
        simp only [Vars.frame, Carried.val_mk, Tuple.toStore_ofStore,
          vars.restore_pick run.store fun _ _ => rfl, hst],
        (Carried.world_mk _ (.inr rfl)).symm⟩
  have exit :=
    @Loop.eval_agrees _ _ _ head.ty.counter (retCode head.returns result).data _ _ _ _ _ agrees hrun
  have hloopFits :
      fits = true →
        StoreFits setting.ctx.width (Tuple.toStore p.val) ∧
          (∀ v, ret? = some v → ∀ (hret : head.returns = true),
            ValFits setting.ctx.width result (cast (by simp [retCode, hret]) v)) :=
    sound_loop_fits setting head vars body ih1 hokb hcov hfits hstore st.world hrun
  have frameAfter :
    ∀ i,
      (body.keeps (i + 1) && !vars.idxs.contains i) = true →
        (vars.restore (Tuple.toStore p.val) run.store).cells[i]? = run.store.cells[i]? :=
    fun _ hi => vars.restore_other (by simpa using (and_true_pair hi).2) _ _
  have hsrest :
      fits = true → StoreFits setting.ctx.width (vars.restore (Tuple.toStore p.val) run.store) :=
    fun hf => vars.restore_fits (hloopFits hf).1 (hstore hf)
  cases ret? with
  | none =>
    obtain ⟨stE, he, hold⟩ := exit; have hwE : p.world st.world = stE.world := hold.2.symm
    rw [hwE, afterLoop_none] at hafter
    exact
      ⟨_, he, fun hfx => hwE.symm.trans (kept (hworld.trans hfx) p), _, hold.1, hsrest, frameAfter,
        (), rfl, fun _ => valFits_unit setting.ctx.width, hafter⟩
  | some v =>
    obtain ⟨stE, he, hold⟩ := exit; have hwE : p.world st.world = stE.world := hold.2.symm
    rw [hwE] at hafter
    by_cases hret : head.returns = true
    · rw [afterLoop_true hret v] at hafter
      exact
        ⟨_, he, fun hfx => hwE.symm.trans (kept (hworld.trans hfx) p), _, hold.1, hsrest, frameAfter,
          cast (by simp [retCode, hret]) v, by simpa [Code.val] using retCode_val_cast hret v,
          fun hf => (hloopFits hf).2 v rfl hret, hafter⟩
    · have hfalse : head.returns = false := Bool.eq_false_iff.mpr hret
      have : (retCode false result).lean := cast (by simp [retCode, hfalse]) v
      exact (this : Empty).elim

private theorem Atoms.store_fits (width : Width) {scope : List Code} :
    ∀ {cs : List Code} (args : Atoms scope cs) {s : Store scope},
      StoreFits width s → StoreFits width (args.store s)
  | [], .nil, _, _ => trivial
  | _ :: _, .cons a rest, _, hs => ⟨a.den_fits width hs, Atoms.store_fits width rest hs⟩

private theorem sound_ite {fits : Bool} {callees : List Callee} {result : Code}
    (setting : Setting callees) {scope : List Code} {c : Code}
    (cond : Atom scope (Core.Scalar.code .bool)) (thenB elseB : Exp callees result scope c)
    (iht : SoundAt fits setting thenB) (ihe : SoundAt fits setting elseB) :
    SoundAt fits setting (.ite cond thenB elseB) := by
  intro hok hfits _ run st hst hstore h
  obtain ⟨hok1, hok2⟩ := and_true_pair hok
  have hcond := hst ▸ cond.evalScalar_erase setting.ctx.width run.store
  cases hb : cond.den run.store <;> simp only [Exp.den, hb, Bool.false_eq_true, ite_false, ite_true] at h
  · obtain ⟨out, he, hw, reach⟩ :=
      ihe hok2 (fun hf => ⟨(hfits hf).1, (hfits hf).2.1, (and_true_pair (hfits hf).2.2).2⟩)
        run st.tick hst hstore h
    exact ⟨out, by simp only [Exp.erase, Core.Exp.eval, hcond, hb, Core.Scalar.nat,
        Bool.false_eq_true, ite_false, he],
      fun hfx => hw (or_false_pair hfx).2,
      reach.from (keeps1 := fun _ => true) (fun _ _ => rfl) fun _ hi =>
        ⟨rfl, (and_true_pair hi).2⟩⟩
  · obtain ⟨out, he, hw, reach⟩ :=
      iht hok1 (fun hf => ⟨(hfits hf).1, (hfits hf).2.1, (and_true_pair (hfits hf).2.2).1⟩)
        run st.tick hst hstore h
    exact ⟨out, by simp only [Exp.erase, Core.Exp.eval, hcond, hb, Core.Scalar.nat, ite_true, he],
      fun hfx => hw (or_false_pair hfx).1,
      reach.from (keeps1 := fun _ => true) (fun _ _ => rfl) fun _ hi =>
        ⟨rfl, (and_true_pair hi).1⟩⟩

private theorem eval_matchEnum_var {ctx : Ctx} {st : State} {i t : Nat} {val : Val}
    {arms : Core.ExpList} (hlt : i < st.cells.length)
    (hval : st.get ⟨st.cells.length - 1 - i, []⟩ = some (.enum t val)) :
    (Core.Exp.matchEnum (.var i) arms).eval ctx st =
      (arms.evalArm ctx t (st.tick.push val)).map Core.Outcome.pop := by
  simp only [Core.Exp.eval, resolve_var _ _ hlt, hval]

private theorem sound_armsCons {fits : Bool} {callees : List Callee} {result : Code}
    (setting : Setting callees) {scope : List Code} {c d e : Code} (v : Var scope e)
    (con : Ctor e d) (first : Exp callees result (d :: scope) c)
    (rest : Exp callees result scope c) (ihf : SoundAt fits setting first)
    (ihr : SoundAt fits setting rest) :
    SoundAt fits setting (.armsCons v con first rest) := by
  intro hok hfits _ run st hst hstore h
  obtain ⟨hkfr, hat⟩ := and_true_pair hok; obtain ⟨hokf, hokr⟩ := and_true_pair hkfr
  obtain ⟨hlt, hval⟩ := var_at_cells v hst
  rcases
    con.split (v.get run.store)
      (fun p => first.den setting.ctx (p, run.store) st.world run.kont.under)
      (fun x => rest.den setting.ctx (v.set run.store x) st.world run.kont) with
    ⟨p, hx, hcase⟩ | ⟨t, _, hne, hx, hcase⟩
  · simp only [Exp.den, hcase] at h
    obtain ⟨out, he, hw, reach⟩ :=
      ihf hokf
        (fun hf =>
          ⟨(hfits hf).1, (hfits hf).2.1, (and_true_pair (and_true_pair (hfits hf).2.2).1).2⟩)
        ⟨(p, run.store), run.kont.under, run.answer⟩ (st.tick.push (d.val p))
        (by simp only [State.push, State.tick, hst, Store.cells])
        (fun hf =>
          ⟨con.split_fits (and_true_pair (and_true_pair (hfits hf).2.2).1).1
              (v.get_fits (hstore hf)) hx,
            hstore hf⟩)
        h
    exact
      ⟨out.pop, by
        rw [Exp.erase, eval_matchEnum_var hlt (hval.trans (congrArg some hx)), evalArm_pad, he,
          Option.map_some],
        fun hfx => hw (or_false_pair hfx).1,
        reach.pop.from (keeps1 := fun _ => true) (fun _ _ => rfl) fun _ hi =>
          ⟨rfl, (and_true_pair hi).1⟩⟩
  · simp only [Exp.den, hcase, Var.set_get] at h
    obtain ⟨out, he, hw, reach⟩ :=
      ihr hokr
        (fun hf => ⟨(hfits hf).1, (hfits hf).2.1, (and_true_pair (hfits hf).2.2).2⟩)
        run st hst hstore h
    refine
      ⟨out, ?_, fun hfx => hw (or_false_pair hfx).2,
        reach.from (keeps1 := fun _ => true) (fun _ _ => rfl) fun _ hi =>
          ⟨rfl, (and_true_pair hi).2⟩⟩
    cases rest with
    | armsCons _ _ _ _ =>
      obtain ⟨h1, h2⟩ := and_true_pair hat
      simp only [Exp.erase, armsAfter] at he ⊢
      rw [beq_iff_eq.mp h1] at he; rw [beq_iff_eq.mp h2] at he ⊢
      rw [dropArms_pad]
      rw [eval_matchEnum_var hlt (hval.trans (congrArg some hx))] at he ⊢
      rwa [evalArm_pad_ne _ _ _ _ _ hne]
    | armsNil _ => cases h
    | _ => cases hat

private theorem valFits_span_sub {width : Width} {scope : List Code} {c : Code} {exclusive : Bool}
    {path : Core.Path} {s : Store scope} (hs : StoreFits width s) (lo : Nat)
    (hi : Atom scope (Core.Scalar.code .usize)) :
    ValFits width (Code.span exclusive path c) ({ start := lo, len := hi.den s - lo : Span }) := by
  have hhi_fit := hi.den_fits width hs
  rw [valFits_scalar] at hhi_fit
  unfold ValFits; dsimp [Code.span]
  simp only [Core.Scalar.nat, Core.Scalar.size] at hhi_fit
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) hhi_fit

private theorem sound_sliceOf {fits : Bool} {callees : List Callee} {result : Code}
    (setting : Setting callees) {scope : List Code} {c : Code} {n : Nat} {path : Core.Path}
    (exclusive : Bool) (base : Place scope (Code.arr c n))
    (located : (base.static && base.staticPath == path) = true)
    (lo hi : Atom scope (Core.Scalar.code .usize)) :
    SoundAt fits setting (result := result) (.sliceOf exclusive base located lo hi) := by
  intro _ _ _ run st hst hstore h
  obtain ⟨_, x, hr, hg, _, hk⟩ :=
    base.getK_sound setting.ctx.width hst false (fun h => Bool.noConfusion h) h
  simp only [Op.span] at hk; obtain ⟨hle, hk⟩ := bind_ite_throw hk
  obtain ⟨hs1, hs2⟩ := and_true_pair located
  have hs := base.resolve_static setting.ctx.width hs1 (pre := []) (by simpa using hst)
  simp only [List.length_nil, shiftPlace_zero, beq_iff_eq.mp hs2] at hs; cases hr.symm.trans hs
  have hlo := hst ▸ lo.evalScalar_erase setting.ctx.width run.store
  have hhi := hst ▸ hi.evalScalar_erase setting.ctx.width run.store
  have hlen : (Vector.toList (x : Vector c.lean n)).length = n := Vector.length_toList
  rw [arr_val] at hg
  exact
    sound_val hst
      ({ start := lo.den run.store, len := hi.den run.store - lo.den run.store : Span })
      (by
        simp only [Exp.erase, Core.Exp.eval, hr, hlo, hhi, hg, Core.Scalar.nat, List.length_map,
          hlen, hle, and_self, ite_true]
        rfl)
      hstore (fun hf => valFits_span_sub (hstore hf) (lo.den run.store) hi) hk

private theorem sound_subspan {fits : Bool} {callees : List Callee} {result : Code}
    (setting : Setting callees) {scope : List Code} {c : Code} {e : Bool} {path : Core.Path}
    (exclusive : Bool) (sv : Var scope (Code.span e path c))
    (lo hi : Atom scope (Core.Scalar.code .usize)) :
    SoundAt fits setting (result := result) (.subspan exclusive sv lo hi) := by
  intro _ _ _ run st hst hstore h; simp only [Exp.den, Op.subspan] at h
  obtain ⟨hle, hk⟩ := bind_ite_throw h
  obtain ⟨hlt, hg⟩ := var_at_cells sv hst; rw [span_val] at hg
  have hlo := hst ▸ lo.evalScalar_erase setting.ctx.width run.store
  have hhi := hst ▸ hi.evalScalar_erase setting.ctx.width run.store
  exact
    sound_val hst
      ({ start := (sv.get run.store).start + lo.den run.store,
         len := hi.den run.store - lo.den run.store : Span })
      (by
        simp only [Exp.erase, Core.Exp.eval, resolve_var _ st hlt, hlo, hhi, hg, Core.Scalar.nat,
          hle]
        rfl)
      hstore (fun hf => valFits_span_sub (c := c) (exclusive := exclusive) (path := path)
        (hstore hf) _ hi) hk

private theorem staticEval_eq {ps : List Param} (args : Args scope ps) :
    args.staticEval = args.static := by
  induction args with
  | nil => rfl
  | val _ _ ih => exact ih
  | ref _ p _ ih => simp [Args.staticEval, Args.static, ih]; cases p.static <;> rfl
  | span _ _ _ _ _ _ ih => exact ih

private theorem exclRefs_le_lent {ps : List Param} (args : Args scope ps) :
    args.exclRefs ≤ args.lent := by
  induction args with
  | nil => simp [Args.exclRefs, Args.lent]
  | val _ _ ih => exact ih
  | ref b _ _ ih => cases b <;> simp [Args.exclRefs, Args.lent] <;> omega
  | span b _ _ _ _ _ ih => cases b <;> simp [Args.exclRefs, Args.lent] <;> omega

private theorem countExcl2_eq {ps : List Param} (args : Args scope ps) (c1 c2 : Bool) :
    args.countExcl2 c1 c2 =
      (let n := if c2 then 2 else if c1 then 1 else 0
       args.lent + n == 2 && args.refs + n == 2 && args.exclRefs + n == 2) := by
  induction args generalizing c1 c2 with
  | nil =>
    cases c1 <;> cases c2 <;> simp [Args.countExcl2, Args.lent, Args.refs, Args.exclRefs]
  | val _ rest ih => simp [Args.countExcl2, Args.lent, Args.refs, Args.exclRefs, ih]
  | ref b _ rest ih =>
    cases b
    · have hle := Args.exclRefs_le_refs rest
      cases c1 <;> cases c2 <;> simp [Args.countExcl2, Args.lent, Args.refs, Args.exclRefs] <;> omega
    · cases c2
      · cases c1
        · simpa [Args.countExcl2, Args.lent, Args.refs, Args.exclRefs, Nat.add_assoc] using
            ih true false
        · simpa [Args.countExcl2, Args.lent, Args.refs, Args.exclRefs, Nat.add_assoc] using
            ih true true
      · have hle := Args.exclRefs_le_refs rest
        cases c1 <;> simp [Args.countExcl2, Args.lent, Args.refs, Args.exclRefs] <;> omega
  | span b _ _ _ _ rest ih =>
    cases b
    · simpa [Args.countExcl2, Args.lent, Args.refs, Args.exclRefs] using ih c1 c2
    · have hle := exclRefs_le_lent rest
      cases c1 <;> cases c2 <;>
        · simp only [Args.countExcl2, Args.lent, Args.refs, Args.exclRefs]
          symm
          refine Bool.eq_false_iff.mpr fun h => ?_
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          omega

private theorem withDisjoint_eq {A : Type} {ps : List Param} (args : Args scope ps)
    (s : Store scope) (k : Option A) :
    args.withDisjoint s k = if args.disjointOk s then k else none := by
  simp only [Args.withDisjoint, Args.isBorrow2Eval, Args.disjointOk, Args.isBorrow2]
  have hcb : ∀ b (x y : Option A), Args.condBool b x y = if b then x else y := by
    intro b x y; cases b <;> rfl
  have hand : ∀ a b, Args.andBool a b = (a && b) := by intro a b; cases a <;> rfl
  have hnot : ∀ a, Args.notBool a = !a := by intro a; cases a <;> rfl
  rw [hcb, hand, hnot, staticEval_eq, countExcl2_eq]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
  have hthrow : (throw () : Option A) = none := rfl
  rw [hthrow]
  simp only [Bool.and_assoc]
  cases (!args.static && (args.lent == 2 && (args.refs == 2 && args.exclRefs == 2))) <;> rfl

private theorem sound_call {fits : Bool} {callees : List Callee} {result : Code}
    (setting : Setting callees) {scope : List Code} (g : Callee) (mem : g ∈ callees)
    (args : Args scope g.params) :
    SoundAt fits setting (result := result) (.call g mem args) := by
  intro hok hfits _ run st hst hstore h
  simp only [Exp.den, withDisjoint_eq] at h
  split at h
  case isFalse => cases h
  case isTrue hdisj =>
    obtain ⟨xs, hk, hxsfit, after⟩ :=
      args.eval_erase setting.ctx (.fn g.sym) g.sig rfl g.paramsWf hok hdisj hst fits
        (fun hf => ⟨(hfits hf).2.2, hstore hf⟩) h
    obtain ⟨out, hout, hw⟩ := Option.bind_eq_some_iff.mp hk
    have hm := Fun.apply_agree xs (setting.agree.of_mem mem) hout st.world
    rw [List.nil_append] at hm
    have houtfit : fits = true → ValFits setting.ctx.width g.result out.result ∧
        StoreFits setting.ctx.width out.finals := fun hf =>
      (Fun.apply_agreeFits xs (hxsfit hf) ((hfits hf).1.of_mem mem) hout st.world).2
    obtain ⟨s', hk', frame, hs'fit, _, heval⟩ :=
      after _ out.finals hm rfl (fun hf => (houtfit hf).2) hw
    exact ⟨_, heval, fun _ => rfl, s', rfl, hs'fit, frame, out.result, rfl,
      fun hf => (houtfit hf).1, hk'⟩

private theorem sound_callFx {fits : Bool} {callees : List Callee} {result : Code}
    (setting : Setting callees) {scope : List Code} (g : FxCallee) (args : Args scope g.params) :
    SoundAt fits setting (result := result) (.callFx g args) := by
  intro hok hfits _ run st hst hstore h
  simp only [Exp.den, withDisjoint_eq] at h
  split at h
  case isFalse => cases h
  case isTrue hdisj =>
    have hargfit : fits = true → args.tyOk = true ∧ StoreFits setting.ctx.width run.store :=
      fun hf => by
        have hty := (hfits hf).2.2
        simp only [Exp.fitsOk, Bool.and_eq_true] at hty
        exact ⟨hty.2, hstore hf⟩
    obtain ⟨xs, hk, hxsfit, after⟩ :=
      args.eval_erase setting.ctx g.callee g.sig g.sigParams g.paramsWf hok hdisj hst fits hargfit h
    obtain ⟨r, hr, hw⟩ := Option.bind_eq_some_iff.mp hk
    have hcore := Effect.call_some hr
    have hrfit : fits = true → ValFits setting.ctx.width g.result r.1.result ∧
        StoreFits setting.ctx.width r.1.finals := fun hf => by
      obtain ⟨_, hctx, hty⟩ := hfits hf
      simp only [Exp.fitsOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
        Bool.not_true] at hty
      have hres_adm := hctx g.callee g.sig xs.cells st.world _
        (by simpa [Core.Sig.admitsArgs, g.sigParams] using
          args.admitsArgList_of_storeFits setting.ctx.width xs g.paramsWf hty.2 (hxsfit hf))
        hcore
      simp only [Core.Sig.admitsResult, Bool.and_eq_true, g.sigParams, hty.1.1] at hres_adm
      exact ⟨(valFits_of_not_byRef hty.1.2).mpr hres_adm.1,
        args.finals_fits_of_admitsFinalList setting.ctx.width xs r.1.finals g.paramsWf hty.2 hres_adm.2⟩
    obtain ⟨s', hk', frame, hs'fit, _, heval⟩ :=
      after _ r.1.finals hcore rfl (fun hf => (hrfit hf).2) hw
    exact ⟨_, heval, nofun, s', rfl, hs'fit, frame, r.1.result, rfl,
      fun hf => (hrfit hf).1, hk'⟩

/-- Where the denotation of a typed term gives an answer, run on a store and the world of a Core
state that holds its cells, the Core meaning of its erasure gives an outcome that reaches the
answer, and that leaves the world as it was when the term does not call it. The proof is by
induction on the term, with each callee without effects read through its agreement and each call
of the world through Core's call. -/
private theorem Exp.sound {callees : List Callee} (setting : Setting callees) {scope : List Code}
    {c : Code} (t : Exp callees result scope c) :
    ∀ (fits : Bool), SoundAt fits setting t := by
  induction t with
  | atom a =>
    intro fits _ _ _ run st hst hstore h
    exact
      sound_val hst (a.den run.store)
        (by
          simp only [Exp.erase, Core.Exp.eval, hst, Atom.eval_erase, Option.map_some,
            Core.Outcome.value])
        hstore (fun hf => a.den_fits setting.ctx.width (hstore hf)) h
  | bin op ty a b =>
    intro fits _ _ _ run st hst hstore h
    obtain ⟨x, happly, hx, hk⟩ := binK_fits setting.ctx.width fits
      (fun hf => ⟨a.den_fits setting.ctx.width (hstore hf), b.den_fits setting.ctx.width (hstore hf)⟩) h
    exact sound_val hst x (by simp only [Exp.erase, Core.Exp.eval, hst, Atom.evalScalar_erase,
      happly, Option.map_some, Core.Outcome.value]) hstore hx hk
  | checked op ty a b =>
    intro fits _ _ _ run st hst hstore h
    obtain ⟨x, happly, hx, hk⟩ :=
      checkedK_fits setting.ctx.width fits (fun hf => a.den_fits setting.ctx.width (hstore hf)) h
    exact sound_val hst x (by simp only [Exp.erase, Core.Exp.eval, hst, Atom.evalScalar_erase,
      happly, Option.map_some, Core.Outcome.value]) hstore hx hk
  | un op ty a =>
    intro fits _ _ _ run st hst hstore h
    obtain ⟨x, happly, hx, hk⟩ := unK_fits setting.ctx.width fits h
    exact sound_val hst x (by simp only [Exp.erase, Core.Exp.eval, hst, Atom.evalScalar_erase,
      happly, Option.map_some, Core.Outcome.value]) hstore hx hk
  | read p =>
    intro fits _ hfits _ run st hst hstore h
    obtain ⟨_, x, hr, hg, hx, hk⟩ :=
      p.getK_sound setting.ctx.width hst fits (fun hf => ⟨(hfits hf).2.2, hstore hf⟩) h
    exact
      sound_val hst x
        (by simp only [Exp.erase, Core.Exp.eval, hr, hg, Option.map_some, Core.Outcome.value])
        hstore hx hk
  | sliceOf exclusive base located lo hi =>
    intro fits; exact sound_sliceOf setting exclusive base located lo hi
  | subspan exclusive sv lo hi =>
    intro fits; exact sound_subspan setting exclusive sv lo hi
  | lenOf sv =>
    intro fits _ _ _ run st hst hstore h
    obtain ⟨hlt, hg⟩ := var_at_cells sv hst; rw [span_val] at hg
    have hlen : fits = true → ValFits setting.ctx.width (Core.Scalar.code .usize) (sv.get run.store).len :=
      fun hf => by
        have hsv := sv.get_fits (hstore hf)
        unfold ValFits at hsv
        dsimp [Code.span] at hsv
        rw [valFits_scalar]; exact hsv
    exact
      sound_val hst (sv.get run.store).len
        (by
          simp only [Exp.erase, Core.Exp.eval, resolve_var _ st hlt, hg, Core.Outcome.value]; rfl)
        hstore hlen h
  | mk shape args =>
    intro fits _ hfits _ run st hst hstore h
    obtain ⟨z, hz, hzfit, hk⟩ :=
      shape.buildK_fits fits (fun hf => (hfits hf).2.2)
        (fun hf => Atoms.store_fits setting.ctx.width args (hstore hf)) h
    exact
      sound_val hst z
        (by
          simp only [Exp.erase, Core.Exp.eval, hst, Atoms.mapM_eval, hz, Option.map_some,
            Core.Outcome.value])
        hstore hzfit hk
  | call g mem args =>
    intro fits; exact sound_call setting g mem args
  | callFx g args =>
    intro fits; exact sound_callFx setting g args
  | letIn name bound body ihb ihbody =>
    intro fits; exact sound_letIn setting name bound body (ihb fits) (ihbody fits)
  | assign p rhs ih =>
    intro fits; exact sound_assign setting p rhs (ih fits)
  | seq first second ihf ihs =>
    intro fits; exact sound_seq setting first second (ihf fits) (ihs fits)
  | ite cond thenB elseB iht ihe =>
    intro fits; exact sound_ite setting cond thenB elseB (iht fits) (ihe fits)
  | armsCons v con first rest ihf ihr =>
    intro fits; exact sound_armsCons setting v con first rest (ihf fits) (ihr fits)
  | armsNil _ =>
    intro _ _ _ _ _ _ _ _ h; cases h
  | ctor con a =>
    intro fits _ hfits _ run st hst hstore h
    exact
      sound_val hst (con.build (a.den run.store))
        (by
          simp only [Exp.erase, Core.Exp.eval, hst, Atom.eval_erase, con.build_val,
            Option.map_some])
        hstore (fun hf => con.build_fits (hfits hf).2.2 (a.den_fits setting.ctx.width (hstore hf))) h
  | join vars returns leaves world body ih =>
    intro fits; exact sound_join setting vars returns leaves world body (ih fits)
  | ret a =>
    intro fits _ _ _ run st hst hstore h
    exact
      ⟨⟨.ret (Code.val _ (a.den run.store)), st.tick⟩, by
        simp only [Exp.erase, Core.Exp.eval, hst, Atom.eval_erase, Option.map_some], fun _ => rfl,
        run.store, hst, hstore, fun _ _ => rfl, _, rfl,
        fun hf => a.den_fits setting.ctx.width (hstore hf), h⟩
  | brk
  | cont =>
    exact fun _ _ _ _ run st hst hstore h =>
      ⟨⟨_, st.tick⟩, rfl, fun _ => rfl, run.store, hst, hstore, fun _ _ => rfl, h⟩
  | guard pre dec body ih =>
    intro fits hok hfits _ run st hst hstore h
    change
      @_root_.ite _ (pre run.store) (dec run.store)
          (body.den setting.ctx run.store st.world run.kont) (throw ()) =
        _ at h
    split at h
    · exact ih fits hok hfits run st hst hstore h
    · cases h
  | loop head vars body ih =>
    intro fits; exact sound_loop setting head vars body (ih false) (ih fits)

/-! ## Functions -/

private theorem Store.revOnto_cells :
    ∀ {as bs : List Code} (a : Store as) (b : Store bs),
      (Store.revOnto a b).cells = a.cells.reverseAux b.cells
  | [], _, _, _ => rfl
  | _ :: _, _, a, b => Store.revOnto_cells (bs := _ :: _) a.2 (a.1, b)

private theorem Store.unrevK_revOnto {T : Type} :
    ∀ (as : List Code) {bs : List Code} (a : Store as) (b : Store bs) (k : Store as → Store bs → T),
      Store.unrevK as (Store.revOnto a b) k = k a b
  | [], _, _, _, _ => rfl
  | _ :: as, _, a, b, _ => Store.unrevK_revOnto as (bs := _ :: _) a.2 (a.1, b) _

private theorem Store.revOnto_surj :
    ∀ (as : List Code) {bs : List Code} (s : Store (as.reverseAux bs)),
      ∃ (a : Store as) (b : Store bs), s = Store.revOnto a b
  | [], _, s => ⟨(), s, rfl⟩
  | c :: as, bs, s =>
    let ⟨a, b, h⟩ := Store.revOnto_surj as (bs := c :: bs) s;
    ⟨(b.1, a), b.2, h⟩

private theorem entryCells_byVal {ty : Core.Ty} {tys : List Core.Ty} {v : Val} {vs : List Val}
    {next : Nat} (h : ty.isByRef = false) :
    Core.entryCells (ty :: tys) (v :: vs) next =
      (Core.entryCells tys vs next).map fun l => ⟨v :: l.params, l.targets⟩ := by
  cases ty <;>
    first
    | rfl
    | cases h

/-- Core lays out the arguments of a call as the cells and the targets of the parameters, when the
target cells start with the encodings of the values passed. -/
private theorem entryCells_params :
    ∀ (ps : List Param) (xs : Store (Param.codes ps)) (next : Nat),
      Param.wf ps = true →
        Param.Enters ps xs →
        Core.entryCells (ps.map Param.ty) xs.cells next =
          some ⟨(Param.cellsOf ps next xs).cells, (Param.targetsOf ps xs).cells⟩
  | [], _, _, _, _ => rfl
  | .val c :: ps, xs, next, wf, enters => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true, Param.byValueOk, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    rw [Param.cells_codes xs, List.map_cons, Param.ty, entryCells_byVal wf.1,
      entryCells_params ps xs.2 next wf.2 enters];
    rfl
  | .ref _ c _ _ :: ps, xs, next, wf, enters => by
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

/-- Core reads the final values of the exclusive reference and slice parameters from the target
cells. -/
private theorem finalValues_params (st : State) :
    ∀ (ps : List Param) (next : Nat) (t : Store (Param.targetCodes ps)),
      Param.wf ps = true →
        (∀ j, j < t.cells.length → st.cellAt (next + j) = t.cells[j]?) →
        Core.finalValues st (ps.map Param.ty) next = some (Param.finalsOf ps t).cells
  | [], _, _, _, _ => rfl
  | .val _ :: ps, next, t, wf, ht => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true, Param.byValueOk, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    simp only [List.map_cons, Param.ty, Core.finalValues, wf.1];
    exact finalValues_params st ps next t wf.2 ht
  | .ref e _ inner _ :: ps, next, t, wf, ht | .slice e _ inner _ :: ps, next, t, wf, ht => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    have hcells : t.cells = inner.val t.1 :: Store.cells (codes := Param.targetCodes ps) t.2 := rfl
    rw [hcells] at ht
    have later :=
      finalValues_params st ps (next + 1) t.2 wf.2 fun j hj => by
        rw [show next + 1 + j = next + (j + 1) by omega]
        exact ht (j + 1) (by simp only [List.length_cons]; omega)
    have h0 := ht 0 (by simp)
    cases e <;>
      simp only [List.map_cons, Param.ty, Core.finalValues, Core.Ty.isByRef, Core.Ty.isExclusive,
        ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] at h0 ⊢
    · exact later
    · simp only [h0, later, List.getElem?_cons_zero]; rfl

/-- In cells that hold the cells `P` over the targets `T`, both last innermost, the level of each
target is its position in `T`. -/
private theorem cellAt_targets {st : State} {P T : List Val}
    (h : st.cells = P.reverseAux (T.reverseAux [])) : ∀ j, j < T.length → st.cellAt j = T[j]? := by
  intro j hj
  simp only [State.cellAt, h, List.reverseAux_eq, List.append_nil, List.length_append,
    List.length_reverse]
  rw [ite_eq_left (by omega),
    List.getElem?_append_right
      (by
        simp; omega),
    List.getElem?_reverse
      (by
        simp; omega)]
  congr 1; simp only [List.length_reverse]; omega

/-- A function of the normal form agrees with a meaning when its body does on every store of its
arguments: `Fun.collect` takes the arguments one by one, as `Agree` does. -/
private theorem Fun.collect_agree {m : Core.FnMeaning} {T : Type} {read : T → World → Core.CallResult} :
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
    obtain ⟨o, ho⟩ := Option.isSome_iff_exists.mp hs; rw [ho]
    obtain ⟨y, hy, ho'⟩ := hpre xs _ o ho; obtain ⟨r, hr, ho'⟩ := Option.bind_eq_some_iff.mp ho'
    have hm := hcall y world (by simp [hr]); rw [hr, Option.map_some] at hm
    rw [List.nil_append, ← hy, hm, Option.map_some, hpost y r o world ho']

/-- What `mp def` checks of a function's typed term: the body of the function's Core term is the
term's erasure, its parameters are those of the term, each passed by value has a type that Core
passes by value, and each join of the term covers what its branches assign. Each is checked by the
kernel's evaluation. -/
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
@[expose] public def Param.TargetsFit (width : Width) :
    (ps : List Param) → Store (Param.codes ps) → Prop
  | [], _ => True
  | .val _ :: ps, xs => TargetsFit width ps xs.2
  | .ref _ _ inner enter :: ps, xs =>
    ValFits width inner (enter xs.1) ∧ TargetsFit width ps xs.2
  | .slice _ _ inner enter :: ps, xs =>
    ValFits width inner (enter xs.1) ∧ TargetsFit width ps xs.2

private theorem Param.cellsOf_fits (width : Width) :
    ∀ (ps : List Param) (next : Nat) (xs : Store (Param.codes ps)),
      StoreFits width xs → StoreFits width (Param.cellsOf ps next xs)
  | [], _, _, _ => trivial
  | .val _ :: ps, next, xs, hxs => ⟨hxs.1, cellsOf_fits width ps next xs.2 hxs.2⟩
  | .ref _ _ _ _ :: ps, next, xs, hxs => ⟨rfl, cellsOf_fits width ps (next + 1) xs.2 hxs.2⟩
  | .slice _ _ _ _ :: ps, next, xs, hxs =>
    ⟨Nat.lt_of_le_of_lt xs.1.bounded (usize_lt_pow_bits (Nat.lt_succ_self _)),
      cellsOf_fits width ps (next + 1) xs.2 hxs.2⟩

private theorem Param.targetsOf_fits (width : Width) :
    ∀ (ps : List Param) (xs : Store (Param.codes ps)),
      Param.TargetsFit width ps xs → StoreFits width (Param.targetsOf ps xs)
  | [], _, _ => trivial
  | .val _ :: ps, xs, h => targetsOf_fits width ps xs.2 h
  | .ref _ _ _ _ :: ps, xs, h => ⟨h.1, targetsOf_fits width ps xs.2 h.2⟩
  | .slice _ _ _ _ :: ps, xs, h => ⟨h.1, targetsOf_fits width ps xs.2 h.2⟩

private theorem Store.fits_of_revOnto {width : Width} :
    ∀ {as bs : List Code} {a : Store as} {b : Store bs},
      StoreFits width (Store.revOnto a b) → StoreFits width a ∧ StoreFits width b := by
  intro as
  induction as with
  | nil => intro _ _ _ h; exact ⟨trivial, h⟩
  | cons c cs ih =>
    intro bs (x, a') b h
    obtain ⟨ha2, h1, hb⟩ := ih h
    exact ⟨⟨h1, ha2⟩, hb⟩

private theorem Param.finalsOf_fits {width : Width} :
    ∀ (ps : List Param) (t : Store (Param.targetCodes ps)),
      StoreFits width t → StoreFits width (Param.finalsOf ps t)
  | [], _, _ => trivial
  | .val _ :: ps, t, ht => finalsOf_fits ps t ht
  | .ref false .. :: ps, t, ht | .slice false .. :: ps, t, ht => finalsOf_fits ps t.2 ht.2
  | .ref true .. :: ps, t, ht | .slice true .. :: ps, t, ht => ⟨ht.1, finalsOf_fits ps t.2 ht.2⟩

/-- Where the denotation of a function's body gives an answer, on the store the arguments `xs`
lay out and a world, the Core meaning of the function gives back the encoding of a value `x`, final
values `fs` and a world that `finish` takes, with `x` and `fs`, to the answer, and that is the world
before the call when the body does not call the world. -/
private theorem Exp.call_body {callees : List Callee} {result : Code} (setting : Setting callees)
    {params : List Param} {body : Exp callees result (entryScope params) result} {fn : Core.Fn}
    (erases : Erases fn params body) (fits : Bool)
    (hfits : fits = true →
      CalleesAgreeFits setting.ctx.width setting.ctx.env callees ∧ CtxFits setting.ctx ∧
        body.fitsOk = true)
    {T : Type} {finish : result.lean → Store (Param.finals params) → World → T}
    (xs : Store (Param.codes params)) (enters : Param.Enters params xs)
    (hxs : fits = true → StoreFits setting.ctx.width xs ∧ Param.TargetsFit setting.ctx.width params xs)
    (world : World) {answer : T}
    (h :
      body.den setting.ctx (entryStore params xs) world
          (Kont.body result _ fun x s w => exitK params s fun fs => finish x fs w) =
        some answer) :
    ∃ (x : result.lean) (fs : Store (Param.finals params)) (after : World),
      Core.Fn.meaning setting.ctx fn xs.cells world = some ⟨result.val x, fs.cells, after⟩ ∧
        (body.fx = false → after = world) ∧ finish x fs after = answer ∧
        (fits = true → ValFits setting.ctx.width result x ∧ StoreFits setting.ctx.width fs) := by
  have hstart :
    (entryStore params xs).cells =
      (Param.cellsOf params 0 xs).cells.reverse ++ (Param.targetsOf params xs).cells.reverse := by
    have :=
      Store.revOnto_cells (Param.cellsOf params 0 xs)
        (Store.revOnto (bs := []) (Param.targetsOf params xs) ())
    rw [Store.revOnto_cells (bs := []) (Param.targetsOf params xs) ()] at this
    exact this.trans (by simp [List.reverseAux_eq, Store.cells])
  have hentry : fits = true → StoreFits setting.ctx.width (entryStore params xs) := fun hf =>
    Store.revOnto_fits (Param.cellsOf_fits setting.ctx.width params 0 xs (hxs hf).1)
      (Store.revOnto_fits (Param.targetsOf_fits setting.ctx.width params xs (hxs hf).2) trivial)
  obtain ⟨⟨sig, stO⟩, heval, hw, s', hcells, hs'fit, _, ht⟩ :=
    body.sound setting fits erases.joins hfits ⟨entryStore params xs, _, answer⟩ ⟨_, world, 0⟩
      hstart.symm hentry h
  obtain ⟨P, R, rfl⟩ := Store.revOnto_surj _ s'; obtain ⟨Tg, _, rfl⟩ := Store.revOnto_surj _ R
  have hfin :=
    finalValues_params stO params 0 Tg erases.wf fun j hj => by
      rw [Nat.zero_add]
      exact cellAt_targets (P := P.cells)
        (hcells.trans ((Store.revOnto_cells P _).trans (by rw [Store.revOnto_cells]; rfl))) j hj
  simp only [Core.Fn.meaning, erases.sig, entryCells_params params xs 0 erases.wf enters,
    erases.erasure, heval, hfin]
  cases sig <;> simp only [Kont.Takes] at ht
  all_goals
    first
    | (obtain ⟨x, rfl, hxfit, hx⟩ := ht
       have hfs : fits = true → StoreFits setting.ctx.width (Param.finalsOf params Tg) := fun hf =>
         Param.finalsOf_fits params Tg (Store.fits_of_revOnto (Store.fits_of_revOnto (hs'fit hf)).2).1
       simp only [exitK, Store.unrevK_revOnto] at hx
       exact ⟨x, _, _, rfl, hw, Option.some.inj hx, fun hf => ⟨hxfit hf, hfs hf⟩⟩)
    | cases ht

/-- The Core meaning of a function without effects whose body is the erasure of a typed term agrees
with the normal form the term denotes at the arguments `xs`, in every setting whose callees agree
with theirs: where the normal form gives a result, the meaning gives its encoding. This is
`f.Agrees` of the function at its parameters, so `f.denote_eq` is this theorem at the function's
typed term. -/
public theorem Exp.agrees {callees : List Callee} {result : Code} (setting : Setting callees)
    {params : List Param} {body : Exp callees result (entryScope params) result} {fn : Core.Fn}
    (erases : Erases fn params body) (pure : body.fx = false) (xs : Store (Param.codes params))
    (enters : Param.Enters params xs) (world : World)
    (some : (normalForm setting.ctx world params body xs).isSome = true) :
    Core.Fn.meaning setting.ctx fn xs.cells world =
      (normalForm setting.ctx world params body xs).map fun o => outRead result params o world := by
  obtain ⟨answer, hans⟩ := Option.isSome_iff_exists.mp some; unfold normalForm at hans ⊢
  obtain ⟨x, fs, after, hm, hw, rfl, -⟩ :=
    Exp.call_body setting erases false (fun h => Bool.noConfusion h)
      (finish := fun x fs _ => Tuple.ofStore (cs := result :: Param.finals params) (x, fs))
      xs enters (fun h => Bool.noConfusion h) world hans
  rw [hans, hm, hw pure]
  have ht := Tuple.toStore_ofStore (cs := result :: Param.finals params) (x, fs)
  simp [outRead, Out.result, Out.finals, ht]

/-- The Core meaning of an effectful function whose body is the erasure of a typed term agrees
with the normal form the term denotes at the arguments `xs`, in every setting whose callees without
effects agree with theirs. This is `f.Agrees` of the function at the setting's context. -/
public theorem Exp.agreesFx {callees : List Callee} {result : Code} (setting : Setting callees)
    {params : List Param} {body : Exp callees result (entryScope params) result} {fn : Core.Fn}
    (erases : Erases fn params body) (xs : Store (Param.codes params))
    (enters : Param.Enters params xs) (world : World)
    (some : (normalFormFx params body setting.ctx world xs).isSome = true) :
    Core.Fn.meaning setting.ctx fn xs.cells world =
      (normalFormFx params body setting.ctx world xs).map fun o =>
        fxRead result params o world := by
  obtain ⟨answer, hans⟩ := Option.isSome_iff_exists.mp some; unfold normalFormFx at hans ⊢
  obtain ⟨x, fs, after, hm, -, rfl, -⟩ :=
    Exp.call_body setting erases false (fun h => Bool.noConfusion h)
      (finish := fun x fs w => OutFx.mk (cs := result :: Param.finals params) (x, fs) w)
      xs enters (fun h => Bool.noConfusion h) world hans
  rw [hans, hm]
  simp [fxRead, OutFx.store_mk (cs := result :: Param.finals params) (x, fs) after,
    OutFx.world_mk (cs := result :: Param.finals params) (x, fs) after]

/-- The Core meaning of a function without effects agrees with its normal form and preserves
`ValFits` / `StoreFits` on every result and final value, when the arguments, callees and context
fit. -/
public theorem Exp.agrees_fits {callees : List Callee} {result : Code} (setting : Setting callees)
    {params : List Param} {body : Exp callees result (entryScope params) result} {fn : Core.Fn}
    (erases : Erases fn params body) (pure : body.fx = false)
    (hagree : CalleesAgreeFits setting.ctx.width setting.ctx.env callees)
    (hctx : CtxFits setting.ctx) (hfits : body.fitsOk = true)
    (xs : Store (Param.codes params)) (enters : Param.Enters params xs)
    (hxs : StoreFits setting.ctx.width xs) (htargets : Param.TargetsFit setting.ctx.width params xs)
    (world : World) (hsome : (normalForm setting.ctx world params body xs).isSome = true) :
    Core.Fn.meaning setting.ctx fn xs.cells world =
        (normalForm setting.ctx world params body xs).map (fun o => outRead result params o world) ∧
      ∀ o, normalForm setting.ctx world params body xs = some o →
        ValFits setting.ctx.width result o.result ∧ StoreFits setting.ctx.width o.finals := by
  obtain ⟨answer, hans⟩ := Option.isSome_iff_exists.mp hsome; unfold normalForm at hans ⊢
  obtain ⟨x, fs, after, hm, hw, rfl, hres⟩ :=
    Exp.call_body setting erases true (fun _ => ⟨hagree, hctx, hfits⟩)
      (finish := fun x fs _ => Tuple.ofStore (cs := result :: Param.finals params) (x, fs))
      xs enters (fun _ => ⟨hxs, htargets⟩) world hans
  have ht := Tuple.toStore_ofStore (cs := result :: Param.finals params) (x, fs)
  refine ⟨?_, fun o ho => ?_⟩
  · rw [hans, hm, hw pure]; simp [outRead, Out.result, Out.finals, ht]
  · cases hans.symm.trans ho
    simpa [Out.result, Out.finals, ht] using hres rfl

/-- The Core meaning of an effectful function agrees with its normal form and preserves
`ValFits` / `StoreFits` on every result and final value, when the arguments, callees and context
fit. -/
public theorem Exp.agreesFx_fits {callees : List Callee} {result : Code} (setting : Setting callees)
    {params : List Param} {body : Exp callees result (entryScope params) result} {fn : Core.Fn}
    (erases : Erases fn params body)
    (hagree : CalleesAgreeFits setting.ctx.width setting.ctx.env callees)
    (hctx : CtxFits setting.ctx) (hfits : body.fitsOk = true)
    (xs : Store (Param.codes params)) (enters : Param.Enters params xs)
    (hxs : StoreFits setting.ctx.width xs) (htargets : Param.TargetsFit setting.ctx.width params xs)
    (world : World) (hsome : (normalFormFx params body setting.ctx world xs).isSome = true) :
    Core.Fn.meaning setting.ctx fn xs.cells world =
        (normalFormFx params body setting.ctx world xs).map (fun o => fxRead result params o world) ∧
      ∀ o, normalFormFx params body setting.ctx world xs = some o →
        ValFits setting.ctx.width result (OutFx.store o).1 ∧
          StoreFits setting.ctx.width (OutFx.store o).2 := by
  obtain ⟨answer, hans⟩ := Option.isSome_iff_exists.mp hsome; unfold normalFormFx at hans ⊢
  obtain ⟨x, fs, after, hm, -, rfl, hres⟩ :=
    Exp.call_body setting erases true (fun _ => ⟨hagree, hctx, hfits⟩)
      (finish := fun x fs w => OutFx.mk (cs := result :: Param.finals params) (x, fs) w)
      xs enters (fun _ => ⟨hxs, htargets⟩) world hans
  refine ⟨?_, fun o ho => ?_⟩
  · rw [hans, hm]
    simp [fxRead, OutFx.store_mk (cs := result :: Param.finals params) (x, fs) after,
      OutFx.world_mk (cs := result :: Param.finals params) (x, fs) after]
  · cases hans.symm.trans ho
    simpa [OutFx.store_mk (cs := result :: Param.finals params) (x, fs) after] using hres rfl

end Millipede.Typed
