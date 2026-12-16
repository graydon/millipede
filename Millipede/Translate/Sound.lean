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

@[expose] public section

namespace Millipede.Typed

open Millipede.Core (Val State Outcome Signal Ctx Width BinOp CheckedOp UnOp)

/-! ## Values and stores -/

theorem scalar_val (s : Core.Scalar) (x : s.code.lean) : s.code.val x = .scalar s (s.nat x) := by
  cases s <;> rfl

theorem Store.length_cells : {codes : List Code} → (s : Store codes) →
    s.cells.length = codes.length
  | [], _ => rfl
  | _ :: _, s => by simp [Store.cells, Store.length_cells s.2]

theorem Var.idx_lt {scope : List Code} {c : Code} (v : Var scope c) : v.idx < scope.length := by
  induction v <;> simp [Var.idx, *]

theorem Var.getElem_cells {scope : List Code} {c : Code} (v : Var scope c) (s : Store scope) :
    s.cells[v.idx]? = some (c.val (v.get s)) := by
  induction v with
  | zero => rfl
  | succ v ih => simp [Var.idx, Var.get, Store.cells, ih]

theorem Var.set_get {scope : List Code} {c : Code} (v : Var scope c) (s : Store scope) :
    v.set s (v.get s) = s := by
  induction v with
  | zero => rfl
  | succ v ih => exact congrArg (Prod.mk _) (ih _)

theorem Var.set_frame {scope : List Code} {c : Code} (v : Var scope c) (s : Store scope)
    (x : c.lean) {i : Nat} (hi : i ≠ v.idx) : (v.set s x).cells[i]? = s.cells[i]? := by
  induction v generalizing i with
  | zero => cases i <;> simp_all [Var.idx, Var.set, Store.cells]
  | succ v ih => cases i <;> simp_all [Var.idx, Var.set, Store.cells]

theorem Var.set_cells {scope : List Code} {c : Code} (v : Var scope c) (s : Store scope)
    (x : c.lean) : (v.set s x).cells = s.cells.set v.idx (c.val x) := by
  induction v with
  | zero => rfl
  | succ v ih => simp [Var.idx, Var.set, Store.cells, ih]

/-- A numeral below the size of its type on a 32-bit target is below it on every target. -/
theorem size_w32_le (s : Core.Scalar) (width : Width) : s.size .w32 ≤ s.size width := by
  cases s <;> simp only [Core.Scalar.size, Width.w32, Nat.le_refl]
  rcases width.valid with h | h <;> simp [h]

theorem ofNat_val (s : Core.Scalar) {n : Nat} (fits : n < s.size .w32) :
    s.code.val (ofNat s n) = .scalar s n := by
  cases s
  case bool =>
    match n, fits with
    | 0, _ => rfl
    | 1, _ => rfl
  all_goals simp only [ofNat, Code.val, Core.Scalar.code]
  all_goals simp_all [Data.toVal, Core.Scalar.size, Width.w32, UInt64.toNat_ofNat, UInt8.toNat_ofNat,
    UInt32.toNat_ofNat]
  rfl

theorem Atom.eval_erase (width : Width) {scope : List Code} {c : Code} (a : Atom scope c)
    (s : Store scope) : a.erase.eval width s.cells = some (c.val (a.den s)) := by
  cases a with
  | var v => exact v.getElem_cells s
  | lit ty n fits =>
    simp [Atom.erase, Core.Atom.eval, Atom.den, ofNat_val ty fits,
      Nat.lt_of_lt_of_le fits (size_w32_le ty width)]
  | unit => rfl

theorem Atom.evalScalar_erase (width : Width) {scope : List Code} {s : Core.Scalar}
    (a : Atom scope s.code) (st : Store scope) :
    a.erase.evalScalar width st.cells s = some (s.nat (a.den st)) := by
  simp [Core.Atom.evalScalar, a.eval_erase, scalar_val]

/-! ## Operations -/

theorem binK_some {A : Type} {op : BinOp} {s : Core.Scalar} {a b : s.code.lean}
    {k : (binResult op s).code.lean → Option A} {r : A} (width : Width)
    (h : binK op s a b k = some r) :
    ∃ x, op.apply width s (s.nat a) (s.nat b) = some ((binResult op s).code.val x) ∧
      k x = some r := by
  -- `Int64` and `Int32` have their own lemmas; for the rest each case is a Lean operation, one through `Op` with
  -- its obligation, or no operation
  cases s
  case i64 => exact binK_some_i64 width h
  case i32 => exact binK_some_i32 width h
  all_goals cases op <;> simp only [binK] at h
  all_goals first
    | (cases h; done)
    | (refine ⟨_, ?_, h⟩; clear h k)
    | (obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
       refine ⟨x, ?_, hk⟩
       clear h hk k
       simp only [Op.add, Op.sub, Op.mul, Op.div, Op.mod, Op.shl, Op.shr] at hx
       split at hx <;> simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw,
         Option.some.injEq] at hx
       subst hx)
  all_goals simp_all [BinOp.apply, BinOp.applyNat, BinOp.isSigned, Core.Scalar.signed,
    Core.Scalar.result, Core.Scalar.hasWrap, Core.Scalar.hasBits,
    Core.Scalar.hasArith, Core.Scalar.size, Core.Scalar.nat, Code.val, Data.toVal,
    Core.Scalar.shiftBits, Scalar.toNat, Scalar.bound, sizeMax, UInt64.toNat_inj, UInt8.toNat_inj,
    UInt64.lt_iff_toNat_lt, UInt8.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, UInt8.le_iff_toNat_le,
    UInt64.toNat_sub, UInt8.toNat_sub, Nat.mod_eq_of_lt, decide_eq_true_eq, UInt32.toNat_inj,
    UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, UInt32.toNat_sub]
  all_goals first
    | omega
    | (have : UInt64.toNat b < 18446744073709551616 := UInt64.toNat_lt_size b; omega)
    | (have : UInt8.toNat b < 256 := UInt8.toNat_lt_size b; omega)
    | (have : UInt32.toNat b < 4294967296 := UInt32.toNat_lt_size b; omega)
    | (split <;> split <;> simp_all; done)
    | exact decide_eq_true (Nat.lt_of_lt_of_le ‹_› (pow32_le width))
    | (cases a <;> cases b <;> rfl)

theorem checkedK_some {A : Type} {op : CheckedOp} {s : Core.Scalar} {a b : s.code.lean}
    {k : (checkedResult s).lean → Option A} {r : A} (width : Width)
    (h : checkedK op s a b k = some r) :
    ∃ x, op.apply width s (s.nat a) (s.nat b) = some ((checkedResult s).val x) ∧
      k x = some r := by
  cases op <;> cases s <;> simp only [checkedK] at h
  case add.usize =>
    obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
    simp only [Op.add, Scalar.toNat, Scalar.bound, sizeMax] at hx
    by_cases hlt : a + b < 2 ^ 32
    · simp only [id, show (2 ^ 32 - 1 + 1 = 2 ^ 32) by decide, hlt, ↓reduceIte, pure,
        Option.some.injEq] at hx
      subst hx
      have h32 := Nat.lt_of_lt_of_le hlt (pow32_le width)
      exact ⟨.ok (a + b), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size,
        Core.Scalar.nat, Code.val, Data.toVal, h32], hk⟩
    · simp [id, show ¬ a + b < 2 ^ 32 - 1 + 1 by omega, throw, throwThe,
        MonadExceptOf.throw] at hx
  case mul.usize =>
    obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
    simp only [Op.mul, Scalar.toNat, Scalar.bound, sizeMax] at hx
    by_cases hlt : a * b < 2 ^ 32
    · simp only [id, show (2 ^ 32 - 1 + 1 = 2 ^ 32) by decide, hlt, ↓reduceIte, pure,
        Option.some.injEq] at hx
      subst hx
      have h32 := Nat.lt_of_lt_of_le hlt (pow32_le width)
      exact ⟨.ok (a * b), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size,
        Core.Scalar.nat, Code.val, Data.toVal, h32], hk⟩
    · simp [id, show ¬ a * b < 2 ^ 32 - 1 + 1 by omega, throw, throwThe,
        MonadExceptOf.throw] at hx
  case add.u64 =>
    by_cases hlt : a.toNat + b.toNat < 2 ^ 64 <;> simp only [hlt, ↓reduceIte] at h
    · exact ⟨.ok (a + b), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size,
        Core.Scalar.nat, Code.val, Data.toVal, hlt, UInt64.toNat_add, Nat.mod_eq_of_lt hlt], h⟩
    · exact ⟨.err (), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size,
        Core.Scalar.nat, Code.val, Data.toVal, hlt], h⟩
  case add.u8 =>
    by_cases hlt : a.toNat + b.toNat < 2 ^ 8 <;> simp only [hlt, ↓reduceIte] at h
    · exact ⟨.ok (a + b), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size,
        Core.Scalar.nat, Code.val, Data.toVal, UInt8.toNat_add, Nat.mod_eq_of_lt hlt,
        show a.toNat + b.toNat < 256 by omega], h⟩
    · exact ⟨.err (), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size,
        Core.Scalar.nat, Code.val, Data.toVal, show ¬ a.toNat + b.toNat < 256 by omega], h⟩
  case sub.u64 =>
    by_cases hle : b.toNat ≤ a.toNat <;> simp only [hle, ↓reduceIte] at h
    · have : a.toNat < 18446744073709551616 := a.toNat_lt_size
      have : b.toNat < 18446744073709551616 := b.toNat_lt_size
      exact ⟨.ok (a - b), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.nat,
        Code.val, Data.toVal, hle, UInt64.toNat_sub]; omega, h⟩
    · exact ⟨.err (), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.nat,
        Code.val, Data.toVal, hle], h⟩
  case sub.u8 =>
    by_cases hle : b.toNat ≤ a.toNat <;> simp only [hle, ↓reduceIte] at h
    · have : a.toNat < 256 := a.toNat_lt_size
      have : b.toNat < 256 := b.toNat_lt_size
      exact ⟨.ok (a - b), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.nat,
        Code.val, Data.toVal, hle, UInt8.toNat_sub]; omega, h⟩
    · exact ⟨.err (), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.nat,
        Code.val, Data.toVal, hle], h⟩
  case sub.usize =>
    by_cases hle : b ≤ a <;> simp only [hle, ↓reduceIte] at h
    · exact ⟨.ok (a - b), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.nat,
        Code.val, Data.toVal, hle], h⟩
    · exact ⟨.err (), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.nat,
        Code.val, Data.toVal, hle], h⟩
  case mul.u64 =>
    by_cases hlt : a.toNat * b.toNat < 2 ^ 64 <;> simp only [hlt, ↓reduceIte] at h
    · exact ⟨.ok (a * b), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size,
        Core.Scalar.nat, Code.val, Data.toVal, hlt, UInt64.toNat_mul, Nat.mod_eq_of_lt hlt], h⟩
    · exact ⟨.err (), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size,
        Core.Scalar.nat, Code.val, Data.toVal, hlt], h⟩
  case mul.u8 =>
    by_cases hlt : a.toNat * b.toNat < 2 ^ 8 <;> simp only [hlt, ↓reduceIte] at h
    · exact ⟨.ok (a * b), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size,
        Core.Scalar.nat, Code.val, Data.toVal, UInt8.toNat_mul, Nat.mod_eq_of_lt hlt,
        show a.toNat * b.toNat < 256 by omega], h⟩
    · exact ⟨.err (), by simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size,
        Core.Scalar.nat, Code.val, Data.toVal, show ¬ a.toNat * b.toNat < 256 by omega], h⟩
  all_goals cases h

theorem unK_some {A : Type} {op : UnOp} {s : Core.Scalar} {a : s.code.lean}
    {k : (unResult op s).code.lean → Option A} {r : A} (width : Width)
    (h : unK op s a k = some r) :
    ∃ x, op.apply width s (s.nat a) = some ((unResult op s).code.val x) ∧ k x = some r := by
  -- the conversions of the signed and 32-bit types have their own lemmas
  cases op
  case conv t => exact unK_conv width h
  case convW t => exact unK_convW width h
  all_goals cases s <;> simp only [unK] at h
  all_goals first
    | (cases h; done)
    | (refine ⟨_, ?_, h⟩; clear h k)
    | (obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
       refine ⟨x, ?_, hk⟩
       clear h hk k
       simp only [Op.wordToU8, Op.usizeToU8, Op.wordToUsize, Op.usizeToWord] at hx
       split at hx <;> simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw,
         Option.some.injEq] at hx
       subst hx)
  all_goals simp_all [UnOp.apply, Core.Scalar.size, Core.Scalar.nat, Code.val, Data.toVal,
    Width.max, sizeMax, UInt64.toNat_not, UInt8.toNat_not, UInt64.toNat_toUInt8,
    UInt8.toNat_toUInt64, Nat.mod_eq_of_lt, UInt32.toNat_not]
  case not.bool => cases a <;> rfl
  case toU64.usize.isTrue h => exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))).symm
  -- a size from a word is below `2^32`, which every target's word holds
  case toUsize.u64.isTrue h =>
    have := pow32_le width
    simp [show UInt64.toNat a ≤ 2 ^ width.bits - 1 by omega]
  case toUsize.u8 =>
    have := pow32_le width
    have : UInt8.toNat a < 256 := UInt8.toNat_lt_size a
    simp [show UInt8.toNat a ≤ 2 ^ width.bits - 1 by omega]

/-! ## Places and calls -/

theorem resolve_var (width : Width) (st : State) {i : Nat} (h : i < st.cells.length) :
    (Core.Place.var i).resolve width st = some ⟨st.cells.length - 1 - i, []⟩ := by
  simp [Core.Place.resolve, h]

theorem get_var (st : State) {i : Nat} (h : i < st.cells.length) :
    st.get ⟨st.cells.length - 1 - i, []⟩ = st.cells[i]? := by
  simp only [State.get, State.cellAt]
  rw [ite_eq_left (by omega), show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega]
  cases st.cells[i]? <;> rfl

theorem set_var (st : State) {i : Nat} (h : i < st.cells.length) (v : Val) :
    st.set ⟨st.cells.length - 1 - i, []⟩ v = some { st with cells := st.cells.set i v } := by
  simp only [State.set, State.cellAt]
  rw [ite_eq_left (by omega), show st.cells.length - 1 - (st.cells.length - 1 - i) = i by omega]
  obtain ⟨cell, hcell⟩ := Option.isSome_iff_exists.mp (by simp [h] : st.cells[i]?.isSome)
  simp [hcell, Core.Val.set]

/-- Replacing a part one step below a path replaces, at the path, the value there by that value
with the part replaced. -/
theorem Val.set_snoc : ∀ (v : Val) (sel : List Nat) (k : Nat) (new : Val),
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
  | .unit, _ :: _, _, _ | .scalar .., _ :: _, _, _ | .enum .., _ :: _, _, _ | .ref _, _ :: _, _, _
  | .slice .., _ :: _, _, _ => rfl

theorem State.get_snoc (st : State) (path : Core.Path) (k : Nat) :
    st.get { path with sel := path.sel ++ [k] } = (st.get path).bind (·.get [k]) := by
  simp only [State.get]
  split <;> simp [Core.Val.get_append]

theorem State.set_snoc (st : State) (path : Core.Path) (k : Nat) (v : Val) :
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

/-- The place a reference parameter names resolves to the path of its target cell. -/
theorem resolve_deref (width : Width) {scope : List Code} {c : Code} {exclusive : Bool} {level : Nat}
    (ref : Var scope (Code.ref exclusive level c)) (target : Var scope c)
    (located : (target.idx + level + 1 == scope.length) = true) {s : Store scope} {st : State}
    (hst : st.cells = s.cells) :
    (Core.Place.deref (.var ref.idx)).resolve width st = some ⟨st.cells.length - 1 - target.idx, []⟩ := by
  have hlen : st.cells.length = scope.length := by rw [hst, Store.length_cells]
  have hlt : ref.idx < st.cells.length := hlen ▸ ref.idx_lt
  have hvar := resolve_var width st hlt
  have hget := get_var st hlt
  simp only [Core.Place.resolve] at hvar ⊢
  simp only [hvar]
  rw [hget]
  simp only [hst, Var.getElem_cells]
  simp only [beq_iff_eq] at located
  show some (⟨level, []⟩ : Core.Path) = _
  rw [show level = st.cells.length - 1 - target.idx by omega, hst]

/-- A Core place under no more binders is itself. -/
theorem shiftPlace_zero : ∀ p : Core.Place, shiftPlace 0 p = p
  | .var _ => rfl
  | .field base _ => by rw [shiftPlace, shiftPlace_zero base]
  | .index base a => by cases a <;> simp [shiftPlace, shiftAtom, shiftPlace_zero base]
  | .deref base => by rw [shiftPlace, shiftPlace_zero base]

/-- A place resolves alike in two states with the same cells. -/
theorem resolve_cells (width : Width) {st st' : State} (h : st.cells = st'.cells) :
    ∀ p : Core.Place, p.resolve width st = p.resolve width st'
  | .var _ => by simp [Core.Place.resolve, h]
  | .field base _ => by simp [Core.Place.resolve, resolve_cells width h base]
  | .index base _ => by
    simp [Core.Place.resolve, resolve_cells width h base, State.get, State.cellAt, h]
  | .deref base => by simp [Core.Place.resolve, resolve_cells width h base, State.get, State.cellAt, h]

/-- A place without an element resolves to its static path in a state that holds a store of its
scope under more cells innermost, read under as many more binders. -/
theorem Place.resolve_static (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    (hp : p.static = true) {s : Store scope} {st : State} {pre : List Val}
    (hst : st.cells = pre ++ s.cells) :
    (shiftPlace pre.length p.erase).resolve width st = some p.staticPath := by
  have hlen : st.cells.length = pre.length + scope.length := by simp [hst, Store.length_cells]
  induction p with
  | var n v =>
    have := v.idx_lt
    simp only [Place.erase, shiftPlace, Core.Place.resolve, hlen, Place.staticPath]
    split <;> simp_all <;> omega
  | field base f ih =>
    simp_all [Place.erase, shiftPlace, Core.Place.resolve, Place.static, Place.staticPath]
  | elem | span => simp [Place.static] at hp
  | @deref c exclusive level n ref target located =>
    -- the reference's cell holds the reference to the target's level
    have := ref.idx_lt
    have hi : ref.idx + pre.length < st.cells.length := by omega
    have hg : st.get ⟨st.cells.length - 1 - (ref.idx + pre.length), []⟩ =
        some (.ref ⟨level, []⟩) := by
      rw [get_var st hi, hst, List.getElem?_append_right (by omega), Nat.add_sub_cancel,
        Var.getElem_cells]; rfl
    simp only [beq_iff_eq] at located
    simp only [Place.erase, shiftPlace, Core.Place.resolve, hi, ite_true, hg, Place.staticPath]
    congr 2
    omega

theorem span_val {e : Bool} {path : Core.Path} {c : Code} (sp : (Code.span e path c).lean) :
    (Code.span e path c).val sp = .slice path sp.start sp.len := (rfl)

theorem slice_val {c : Code} (x : (Code.slice c).lean) :
    (Code.slice c).val x = .agg (x.toList.map c.val) := (rfl)

theorem arr_val {c : Code} {n : Nat} (a : (Code.arr c n).lean) :
    (Code.arr c n).val a = .agg (a.toList.map c.val) := (rfl)

theorem arr_getElem? {α : Type} {n : Nat} (a : Arr α n) (i : usize) (h : i < n) :
    a.toList[i]? = some a[i] := by simp [h]

theorem Fields.get_val {c d : Code} (fs : Fields c d) (x : c.lean) {st : State}
    {path : Core.Path} (hg : st.get path = some (c.val x)) :
    st.get { path with sel := path.sel ++ fs.sel } = some (d.val (fs.get x)) := by
  induction fs generalizing path with
  | nil => simpa [sel, get] using hg
  | cons base f ih =>
    rw [sel, get, ← List.append_assoc]
    rw [State.get_snoc st { path with sel := path.sel ++ base.sel } f.idx, ih hg,
      Option.bind_some, f.get_val]

theorem Fields.setK_val {c d : Code} (fs : Fields c d) (x : c.lean) (y : d.lean) {st : State}
    {path : Core.Path} (hg : st.get path = some (c.val x)) {A : Type} (k : c.lean → Option A)
    {a : A} (h : fs.setK x y k = some a) :
    ∃ z, st.set { path with sel := path.sel ++ fs.sel } (d.val y) = st.set path (c.val z) ∧
      k z = some a := by
  induction fs generalizing A with
  | nil => exact ⟨y, by simp [sel], h⟩
  | cons base f ih =>
    obtain ⟨w, hw, hk⟩ := f.setK_val (base.get x) y _ h
    obtain ⟨z, hz, hk'⟩ := ih w k hk
    refine ⟨z, ?_, hk'⟩
    rw [sel, ← List.append_assoc]
    rw [State.set_snoc st { path with sel := path.sel ++ base.sel } f.idx, base.get_val x hg]
    simp only [Option.bind_some, hw, hz]

/-- A chain of fields below a cell variable reads that cell's part at `path`. -/
theorem Fields.span_at {scope : List Code} {root d : Code} {path : Core.Path}
    (base : Var scope root) (fs : Fields root d)
    (located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) :
    base.idx < st.cells.length ∧ path.root = st.cells.length - 1 - base.idx ∧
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
  cases path
  simpa [located.2] using hfs

/-- Replace the part along `fields` below a cell variable, yielding the updated root value and
translating the state update at `path` to the root cell. -/
theorem Fields.setK_span_at {scope : List Code} {root d : Code} {path : Core.Path}
    (base : Var scope root) (fs : Fields root d)
    (located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) (y : d.lean) {A : Type}
    (k : root.lean → Option A) {a : A} (h : fs.setK (base.get s) y k = some a) :
    ∃ z, st.set path (d.val y) = st.set ⟨path.root, []⟩ (root.val z) ∧ k z = some a := by
  obtain ⟨_, _, hbase, _⟩ := Fields.span_at base fs located hst
  obtain ⟨z, hz, hk⟩ := fs.setK_val (base.get s) y hbase k h
  simp only [Bool.and_eq_true, beq_iff_eq] at located
  refine ⟨z, ?_, hk⟩
  cases path
  simp only [List.nil_append, located.2] at hz
  exact hz

/-- The cell of a slice variable holds a slice of `path`. -/
theorem span_cells (width : Width) {scope : List Code} {c : Code} {e : Bool} {path : Core.Path}
    (sv : Var scope (Code.span e path c)) {s : Store scope} {st : State} (hst : st.cells = s.cells) :
    (Core.Place.var sv.idx).resolve width st = some ⟨st.cells.length - 1 - sv.idx, []⟩ ∧
    st.get ⟨st.cells.length - 1 - sv.idx, []⟩ =
      some (.slice path (sv.get s).start (sv.get s).len) := by
  have hlt : sv.idx < st.cells.length := by rw [hst, Store.length_cells]; exact sv.idx_lt
  exact ⟨resolve_var width st hlt, by rw [get_var st hlt, hst, Var.getElem_cells]; rfl⟩

/-- Where a place's value, passed to `k`, gives an answer, Core resolves the place to a path of
the place's variable that holds the value's encoding. -/
theorem Place.getK_sound (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) :
    ∀ {A : Type} {k : c.lean → Option A} {a : A}, p.getK s k = some a →
      ∃ path x, p.erase.resolve width st = some path ∧ st.get path = some (c.val x) ∧ k x = some a := by
  induction p with
  | var n v =>
    intro A k a h
    have hlt : v.idx < st.cells.length := by rw [hst, Store.length_cells]; exact v.idx_lt
    exact ⟨_, v.get s, resolve_var width st hlt, by rw [get_var _ hlt, hst, Var.getElem_cells], h⟩
  | field base f ih =>
    intro A k a h
    obtain ⟨path, x, hr, hg, hk⟩ := ih h
    exact ⟨{ path with sel := path.sel ++ [f.idx] }, f.get x,
      by simp [Place.erase, Core.Place.resolve, hr], by simp [State.get_snoc, hg, f.get_val], hk⟩
  | @elem c' n base i ih =>
    intro A k a h
    obtain ⟨path, arr, hr, hg, hk⟩ := ih h
    obtain ⟨e, he, hk⟩ := Option.bind_eq_some_iff.mp hk
    simp only [Op.idx] at he
    split at he <;> simp only [reduceCtorEq, pure, Option.some.injEq] at he
    rename_i hlt
    subst he
    rw [arr_val] at hg
    have hi := i.evalScalar_erase width s
    rw [← hst] at hi
    have hlen : (Vector.toList (arr : Vector c'.lean n)).length = n := Vector.length_toList
    have hget := arr_getElem? arr (i.den s) hlt
    exact ⟨{ path with sel := path.sel ++ [i.den s] }, _,
      by simp [Place.erase, Core.Place.resolve, hr, hi, hg, Core.Scalar.nat, hlen, hlt],
      by simp [State.get_snoc, hg, Core.Val.get, hget], hk⟩
  | deref n ref target located =>
    intro A k a h
    have hlt : target.idx < st.cells.length := by rw [hst, Store.length_cells]; exact target.idx_lt
    exact ⟨_, target.get s, resolve_deref width ref target located hst,
      by rw [get_var _ hlt, hst, Var.getElem_cells], h⟩
  | @span c' root e path n name sv base fs located i =>
    intro A k a h
    obtain ⟨hr, hg⟩ := span_cells width sv hst
    obtain ⟨-, -, -, harr⟩ := Fields.span_at base fs located hst
    obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
    simp only [Op.spanIdx, Op.idx] at hx
    split at hx <;> try split at hx
    all_goals simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw,
      Option.some.injEq] at hx
    rename_i hi hin
    subst hx
    have hie := i.evalScalar_erase width s
    rw [← hst] at hie
    have hlen : (Vector.toList (fs.get (base.get s) : Vector c'.lean n)).length = n :=
      Vector.length_toList
    have hget := arr_getElem? (fs.get (base.get s)) _ hin
    refine ⟨{ path with sel := path.sel ++ [(sv.get s).start + i.den s] }, _, ?_, ?_, hk⟩
    · rw [Place.erase, Core.Place.resolve, hr, hie]
      simp [hg, Core.Scalar.nat, hi]
    · rw [arr_val] at harr
      rw [State.get_snoc st path ((sv.get s).start + i.den s), harr]
      simp [Core.Val.get, hget]

/-- Where replacing a place's value by `y` in a store, and passing the store to `k`, gives an
answer, Core resolves the place to a path, and replacing the value there by the encoding of `y`
gives the cells of that store, which differs from the first only at the place's variable. -/
theorem Place.setK_sound (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) :
    ∀ {A : Type} (y : c.lean) {k : Store scope → Option A} {a : A}, p.setK s y k = some a →
      ∃ path s', p.erase.resolve width st = some path ∧
        st.set path (c.val y) = some { st with cells := s'.cells } ∧
        (∀ i, i ≠ p.root → s'.cells[i]? = s.cells[i]?) ∧ k s' = some a := by
  induction p with
  | var n v =>
    intro A y k a h
    have hlt : v.idx < st.cells.length := by rw [hst, Store.length_cells]; exact v.idx_lt
    exact ⟨_, v.set s y, resolve_var width st hlt, by rw [set_var _ hlt, hst, Var.set_cells],
      fun i hi => by rw [Var.set_cells, List.getElem?_set_ne (Ne.symm hi : v.idx ≠ i)], h⟩
  | field base f ih =>
    intro A y k a h
    obtain ⟨path, x, hr, hg, hk⟩ := base.getK_sound width hst h
    obtain ⟨z, hz, hk⟩ := f.setK_val x y _ hk
    obtain ⟨path', s', hr', hset, hframe, hk'⟩ := ih z hk
    rw [hr] at hr'
    cases hr'
    exact ⟨{ path with sel := path.sel ++ [f.idx] }, s', by simp [Place.erase, Core.Place.resolve, hr],
      by simp [State.set_snoc, hg, hz, hset], hframe, hk'⟩
  | @elem c' n base i ih =>
    intro A y k a h
    obtain ⟨path, arr, hr, hg, hk⟩ := base.getK_sound width hst h
    obtain ⟨arr', hset0, hk⟩ := Option.bind_eq_some_iff.mp hk
    simp only [Op.set] at hset0
    split at hset0 <;> simp only [reduceCtorEq, pure, Option.some.injEq] at hset0
    rename_i hlt
    subst hset0
    obtain ⟨path', s', hr', hset, hframe, hk'⟩ := ih _ hk
    rw [hr] at hr'
    cases hr'
    have hi := i.evalScalar_erase width s
    rw [← hst] at hi
    rw [arr_val] at hg
    rw [arr_val (c := c') (n := n) (Vector.set arr _ y hlt)] at hset
    have hlen : (Vector.toList (arr : Vector c'.lean n)).length = n := Vector.length_toList
    have hget := arr_getElem? arr (i.den s) hlt
    refine ⟨{ path with sel := path.sel ++ [i.den s] }, s',
      by simp [Place.erase, Core.Place.resolve, hr, hi, hg, Core.Scalar.nat, hlen, hlt], ?_, hframe,
      hk'⟩
    rw [State.set_snoc, hg, ← hset]
    simp [Core.Val.set, hget]
    rw [← List.map_set]
    rfl
  | deref n ref target located =>
    intro A y k a h
    have hlt : target.idx < st.cells.length := by rw [hst, Store.length_cells]; exact target.idx_lt
    exact ⟨_, target.set s y, resolve_deref width ref target located hst,
      by rw [set_var _ hlt, hst, Var.set_cells],
      fun i hi => by rw [Var.set_cells, List.getElem?_set_ne (Ne.symm hi : target.idx ≠ i)], h⟩
  | @span c' root e path n name sv base fs located i =>
    intro A y k a h
    obtain ⟨hr, hg⟩ := span_cells width sv hst
    obtain ⟨hlt, hroot, hbase, harr⟩ := Fields.span_at base fs located hst
    obtain ⟨arr', hset0, hk⟩ := Option.bind_eq_some_iff.mp h
    simp only [Op.spanSet, Op.set] at hset0
    split at hset0 <;> try split at hset0
    all_goals simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw,
      Option.some.injEq] at hset0
    rename_i hi hin
    subst hset0
    dsimp only [named] at hk
    obtain ⟨z, hz', hk'⟩ := Fields.setK_span_at base fs located hst _ _ hk
    have hie := i.evalScalar_erase width s
    rw [← hst] at hie
    have hlen : (Vector.toList (fs.get (base.get s) : Vector c'.lean n)).length = n :=
      Vector.length_toList
    have hget := arr_getElem? (fs.get (base.get s)) _ hin
    have hsetv := set_var st hlt (root.val z)
    rw [← hroot] at hsetv
    refine ⟨{ path with sel := path.sel ++ [(sv.get s).start + i.den s] }, base.set s z, ?_, ?_,
      fun j hj => Var.set_frame base s _ hj, hk'⟩
    · rw [Place.erase, Core.Place.resolve, hr, hie]
      simp [hg, Core.Scalar.nat, hi]
    · rw [arr_val] at harr
      rw [State.set_snoc, harr, Option.bind_some]
      have hsetc : (Val.agg ((fs.get (base.get s)).toList.map c'.val)).set
          [(sv.get s).start + i.den s] (c'.val y) =
          some ((Code.arr c' n).val (Vector.set (fs.get (base.get s)) _ y hin)) := by
        simp [Core.Val.set, hget, ← List.map_set]
        rfl
      rw [hsetc, Option.bind_some, hz', hsetv, hst, Var.set_cells]

theorem Atoms.mapM_eval (width : Width) {scope cs : List Code} (args : Atoms scope cs)
    (s : Store scope) : args.erase.mapM (Core.Atom.eval width s.cells) = some (args.store s).cells := by
  induction args <;> simp_all [Atoms.erase, Atoms.store, Store.cells, Atom.eval_erase]

/-- An atom under more binders, in cells with more variables innermost, has its value. -/
theorem shiftAtom_eval (width : Width) (pre cells : List Val) (a : Core.Atom) :
    (shiftAtom pre.length a).eval width (pre ++ cells) = a.eval width cells := by
  cases a <;> simp [shiftAtom, Core.Atom.eval, List.getElem?_append_right]

/-- The value at a path of a state with more cells innermost. -/
theorem State.get_pre {st st' : State} {pre : List Val} (hcells : st'.cells = pre ++ st.cells)
    {path : Core.Path} (h : path.root < st.cells.length) : st'.get path = st.get path := by
  have hidx : pre.length + st.cells.length - 1 - path.root - pre.length =
      st.cells.length - 1 - path.root := by omega
  simp only [State.get, State.cellAt, hcells, List.length_append, h, ite_true,
    Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)]
  rw [List.getElem?_append_right (by omega), hidx]

/-- Replacing the value at a path of a state with more cells innermost. -/
theorem State.set_pre {st st' : State} {pre : List Val} (hcells : st'.cells = pre ++ st.cells)
    {path : Core.Path} (h : path.root < st.cells.length) (v : Val) :
    st'.set path v = (st.set path v).map fun st'' => { st' with cells := pre ++ st''.cells } := by
  have hidx : pre.length + st.cells.length - 1 - path.root - pre.length =
      st.cells.length - 1 - path.root := by omega
  simp only [State.set, State.cellAt, hcells, List.length_append, h, ite_true,
    Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)]
  rw [List.getElem?_append_right (by omega), hidx]
  split <;> (try split) <;>
    simp [List.set_append_right _ _ (by omega : pre.length ≤ pre.length + st.cells.length - 1 - path.root),
      hidx]

theorem State.root_lt_of_get {st : State} {path : Core.Path} {v : Val}
    (h : st.get path = some v) : path.root < st.cells.length := by
  simp only [State.get, State.cellAt] at h
  split at h <;> (try split at h) <;> simp_all

theorem State.root_lt_of_set {st st' : State} {path : Core.Path} {v : Val}
    (h : st.set path v = some st') : path.root < st.cells.length := by
  simp only [State.set, State.cellAt] at h
  split at h <;> (try split at h) <;> simp_all

theorem Param.cells_codes {p : Param} {ps : List Param} (xs : Store (Param.codes (p :: ps))) :
    xs.cells = p.code.val xs.1 :: Store.cells (codes := Param.codes ps) xs.2 := rfl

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
inductive Resolve (width : Width) (st : State) : {ps : List Param} → Args scope ps →
    List Core.Path → Prop
  /-- no arguments -/
  | nil : Resolve width st .nil []
  /-- an atom, then the rest -/
  | val {c : Code} {ps : List Param} {a : Atom scope c} {rest : Args scope ps} {paths : List Core.Path} :
    Resolve width st rest paths → Resolve width st (.val a rest) paths
  /-- a place that resolves to `path`, then the rest -/
  | ref {c : Code} {ps : List Param} {exclusive : Bool} {p : Place scope c} {rest : Args scope ps}
      {path : Core.Path} {paths : List Core.Path} :
    p.erase.resolve width st = some path → Resolve width st rest paths →
      Resolve width st (.ref exclusive p rest) (path :: paths)
  /-- a slice, then the rest -/
  | span {c root : Code} {ps : List Param} {e exclusive : Bool} {path : Core.Path} {n : Nat}
      {sv : Var scope (Code.span e path c)} {base : Var scope root} {fs : Fields root (Code.arr c n)}
      {located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true}
      {rest : Args scope ps} {paths : List Core.Path} :
    Resolve width st rest paths →
      Resolve width st (.span exclusive sv base fs located rest) paths

/-- The values `xs` that the arguments pass in the store `s`: each atom's value, and for each
place passed by reference the value at its path of `paths` in the state `st`. -/
def Pass (st : State) (s : Store scope) : {ps : List Param} → Args scope ps → List Core.Path →
    Store (Param.codes ps) → Prop
  | _, .nil, _, _ => True
  | _, .val a rest, paths, xs => xs.1 = a.den s ∧ rest.Pass st s paths xs.2
  | _, .ref (c := c) _ _ rest, paths, xs =>
    st.get (paths.headD ⟨0, []⟩) = some (c.val xs.1) ∧ rest.Pass st s paths.tail xs.2
  | _, .span (c := c) (path := path) _ sv _ _ _ rest, paths, xs =>
    (∃ elems, st.get path = some (.agg elems) ∧
      (Code.slice c).val xs.1 = .agg ((elems.drop (sv.get s).start).take (sv.get s).len)) ∧
    rest.Pass st s paths xs.2

theorem Resolve.length {width : Width} {st : State} {args : Args scope ps}
    {paths : List Core.Path} (h : args.Resolve width st paths) : paths.length = args.refs := by
  induction h <;> simp_all [refs]

theorem static_of_lent {args : Args scope ps} (h : args.lent = 0) : args.static = true := by
  induction args with
  | span e _ _ _ _ _ ih => cases e <;> simp_all [lent, static]
  | _ => simp_all [lent, static]

theorem refs_le_lent (args : Args scope ps) : args.refs ≤ args.lent := by
  induction args with
  | span e _ _ _ _ _ ih => cases e <;> simp [refs, lent] <;> omega
  | _ => simp [refs, lent] <;> omega

/-- After a place passed by reference, the arguments of a call that is `ok` are `ok` and pass
places without elements, and the place has none either or is the only one. -/
theorem ok_ref {exclusive : Bool} {c : Code} {p : Place scope c} {rest : Args scope ps}
    (h : (Args.ref exclusive p rest).ok = true) :
    rest.ok = true ∧ rest.static = true ∧ (p.static = true ∨ rest.refs = 0) := by
  simp only [ok, lent, static, Bool.or_eq_true, Bool.and_eq_true] at h
  rcases h with h | ⟨hp, h⟩
  · have h0 : rest.lent = 0 := by have := of_decide_eq_true h; omega
    have := refs_le_lent rest
    exact ⟨by simp [ok, h0], static_of_lent h0, .inr (by omega)⟩
  · exact ⟨by simp [ok, h], h, .inl hp⟩

/-- After a slice, the arguments of a call that is `ok` are `ok`, and after an exclusive slice
they pass places without elements. -/
theorem ok_span {c root : Code} {e exclusive : Bool} {path : Core.Path} {n : Nat}
    {sv : Var scope (Code.span e path c)} {base : Var scope root} {fs : Fields root (Code.arr c n)}
    {located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true}
    {rest : Args scope ps} (h : (Args.span exclusive sv base fs located rest).ok = true) :
    rest.ok = true ∧ (exclusive = true → rest.static = true) := by
  cases exclusive
  · exact ⟨h, by simp⟩
  · simp only [ok, lent, static, Bool.or_eq_true] at h
    rcases h with h | h
    · have h0 : rest.lent = 0 := by have := of_decide_eq_true h; omega
      exact ⟨by simp [ok, h0], fun _ => static_of_lent h0⟩
    · exact ⟨by simp [ok, h], fun _ => h⟩

/-- Places without elements resolve to the same paths in any state that holds a store of the
scope. -/
theorem Resolve.move {width : Width} {st st' : State} {s s' : Store scope}
    (hst : st.cells = s.cells) (hst' : st'.cells = s'.cells) :
    ∀ {ps : List Param} {args : Args scope ps} {paths : List Core.Path}, args.static = true →
      args.Resolve width st paths → args.Resolve width st' paths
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
theorem storeK_sound (width : Width) (args : Args scope ps) {s : Store scope} {st : State}
    (hst : st.cells = s.cells) {A : Type} {k : Store (Param.codes ps) → Option A} {a : A}
    (h : args.storeK s k = some a) :
    ∃ xs paths, k xs = some a ∧ args.Pass st s paths xs ∧ args.Resolve width st paths := by
  induction args with
  | nil => exact ⟨(), [], h, trivial, .nil⟩
  | val a rest ih =>
    obtain ⟨xs, paths, hk, pass, hr⟩ := ih h
    exact ⟨(a.den s, xs), paths, hk, ⟨rfl, pass⟩, .val hr⟩
  | ref e p rest ih =>
    obtain ⟨path, x, hr, hg, hk⟩ := p.getK_sound width hst h
    obtain ⟨xs, paths, hk', pass, hres⟩ := ih hk
    exact ⟨(x, xs), path :: paths, hk', ⟨hg, pass⟩, .ref hr hres⟩
  | span exclusive sv base fs located rest ih =>
    obtain ⟨-, -, -, harr⟩ := Fields.span_at base fs located hst
    obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs, paths, hk', pass, hres⟩ := ih hk
    refine ⟨(x, xs), paths, hk', ⟨⟨_, by rwa [arr_val] at harr, ?_⟩, pass⟩, .span hres⟩
    obtain ⟨-, rfl⟩ := Op.sliceArr_eq_some.mp hx
    exact congrArg Val.agg (by simp [List.map_take, List.map_drop])

theorem atoms_eval (width : Width) (s : Store scope) (pre : List Val) :
    ∀ {ps : List Param} (args : Args scope ps) (paths : List Core.Path), paths.length = args.refs →
      (∀ i (h : i < paths.length), pre[paths.length - 1 - i]? = some (.ref paths[i])) →
      (args.atoms pre.length).mapM (Core.Atom.eval width (pre ++ s.cells)) =
        some (args.coreVals s paths)
  | _, .nil, _, _, _ => by simp [atoms, coreVals]
  | _, .val a rest, paths, hlen, hpre => by
    simp [atoms, coreVals, shiftAtom_eval, Atom.eval_erase, atoms_eval width s pre rest paths hlen hpre]
  | _, .span _ sv _ _ _ rest, paths, hlen, hpre => by
    simp only [atoms, coreVals, List.mapM_cons, shiftAtom_eval]
    simp [Core.Atom.eval, Var.getElem_cells, atoms_eval width s pre rest paths hlen hpre]
  | _, .ref _ _ rest, [], hlen, _ => by simp [refs] at hlen
  | _, .ref _ _ rest, path :: paths, hlen, hpre => by
    simp only [refs, List.length_cons, Nat.add_right_cancel_iff] at hlen
    have h0 := hpre 0 (by simp)
    simp only [List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero, hlen] at h0
    have hlt : rest.refs < pre.length := (List.getElem?_eq_some_iff.mp h0).1
    have ih := atoms_eval width s pre rest paths hlen fun i h => by
      have := hpre (i + 1) (by simp; omega)
      simp only [List.length_cons, List.getElem_cons_succ] at this
      rwa [show paths.length + 1 - 1 - (i + 1) = paths.length - 1 - i by omega] at this
    simp [atoms, coreVals, Core.Atom.eval, List.getElem?_append_left hlt, h0, ih]

theorem passArgs (args : Args scope ps) (wf : Param.wf ps = true) {st st' : State}
    {s : Store scope} {paths : List Core.Path} {xs : Store (Param.codes ps)}
    (pass : args.Pass st s paths xs) (hget : ∀ path v, st.get path = some v → st'.get path = some v) :
    st'.passArgs (ps.map Param.ty) (args.coreVals s paths) = some xs.cells := by
  induction args generalizing paths with
  | nil => exact rfl
  | val a rest ih =>
    simp only [Param.wf, List.all_cons, Bool.and_eq_true, Param.byValueOk, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    simp [State.passArgs, State.passArg, Param.ty, coreVals, wf.1, ih wf.2 pass.2, pass.1,
      Param.cells_codes, Param.code]
  | ref e p rest ih =>
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    simp only [List.map_cons, State.passArgs, State.passArg, Param.ty, Core.Ty.isByRef, coreVals,
      hget _ _ pass.1, ih wf.2 pass.2]
    rfl
  | span e sv base fs located rest ih =>
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    obtain ⟨⟨elems, hg, hval⟩, pass⟩ := pass
    simp only [List.map_cons, State.passArgs, State.passArg, Param.ty, Core.Ty.isByRef, coreVals,
      span_val, hget _ _ hg, ih wf.2 pass, Param.cells_codes, Param.code, hval]

/-- Where writing back the final values `fs` gives an answer, Core's write-back of them, in any
state with more cells innermost than one that holds the store, writes the cells of the store that
`k` takes to the answer. The values Core passed, `coreVals` of any store `s0`, matter only at the
places passed by reference, and each place resolves where Core borrowed it, because it is the one
place or it has no element. -/
theorem writeK_sound (width : Width) {s0 : Store scope} :
    ∀ {ps : List Param} (args : Args scope ps), Param.wf ps = true → args.ok = true →
      ∀ {s : Store scope} {st : State} {paths : List Core.Path},
      st.cells = s.cells → args.Resolve width st paths →
      ∀ {fs : Store (Param.finals ps)} {B : Type} {k : Store scope → Option B} {b : B},
      args.writeK s0 s fs k = some b →
      ∃ s', k s' = some b ∧ (∀ i, args.keeps i = true → s'.cells[i]? = s.cells[i]?) ∧
        ∀ (st' : State) (pre : List Val), st'.cells = pre ++ st.cells →
          st'.writeBack (ps.map Param.ty) (args.coreVals s0 paths) fs.cells =
            some { st' with cells := pre ++ s'.cells }
  | _, .nil, _, _, s, st, _, hst, .nil, _, _, _, _, h => ⟨s, h, fun _ _ => rfl, fun st' pre hst' => by
      show some st' = some { st' with cells := pre ++ s.cells }
      rw [← hst, ← hst']⟩
  | _, .val (c := c) a rest, wf, hok, s, st, paths, hst, .val hres, fs, _, k, b, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true, Param.byValueOk, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    have hex : c.ty.isExclusive = false := by
      cases hc : c.ty <;> simp_all [Core.Ty.isByRef, Core.Ty.isExclusive]
    obtain ⟨s', hk, frame, hwb⟩ :=
      writeK_sound width (s0 := s0) rest wf.2 hok hst hres h
    refine ⟨s', hk, frame, fun st' pre hst' => ?_⟩
    simp only [List.map_cons, Param.ty, coreVals, State.writeBack, hex]
    exact hwb st' pre hst'
  | _, .span false _ _ _ _ rest, wf, hok, s, st, paths, hst, .span hres, fs, _, k, b, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    obtain ⟨s', hk, frame, hwb⟩ :=
      writeK_sound width (s0 := s0) rest wf.2 (ok_span hok).1 hst hres h
    refine ⟨s', hk, frame, fun st' pre hst' => ?_⟩
    simp only [List.map_cons, Param.ty, coreVals, State.writeBack, Core.Ty.isExclusive]
    exact hwb st' pre hst'
  | _, .span (c := c) (root := root) (ps := ps) (path := path) (n := n) true sv base fs located
      rest, wf, hok, s, st, paths, hst, .span hres, ys, _, k, b, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    obtain ⟨hlt, hroot, hbase, harr⟩ := Fields.span_at base fs located hst
    obtain ⟨a', ha', hk1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨h1, h2, h3⟩, ha''⟩ := Op.splice_eq_some.mp ha'
    obtain ⟨z, hz', hk2⟩ := Fields.setK_span_at base fs located hst a' _ hk1
    obtain ⟨s', hk, frame, hwb⟩ := writeK_sound width (s0 := s0) rest wf.2 (ok_span hok).1
      (st := { st with cells := (base.set s z).cells }) rfl
      (Resolve.move hst rfl ((ok_span hok).2 rfl) hres) hk2
    refine ⟨s', hk, fun i hi => ?_, fun st' pre hst' => ?_⟩
    · simp only [keeps, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
      exact (frame i hi.2).trans (Var.set_frame base s _ (Ne.symm hi.1))
    · have hsetv := set_var st hlt (root.val z)
      rw [← hroot, hst, ← Var.set_cells base s z] at hsetv
      rw [show ys.cells = (Code.slice c).val ys.1 :: Store.cells (codes := Param.finals ps) ys.2
        from rfl]
      have hlen : (ys.1.toList.map c.val).length = (sv.get s0).len := by
        simp only [List.length_map]; simp only [Slice.len] at h3; omega
      have hroot_lt := State.root_lt_of_get harr
      rw [arr_val] at harr
      simp only [List.map_cons, Param.ty, coreVals, State.writeBack, Core.Ty.isExclusive,
        ite_true, State.writeArg, span_val, slice_val, State.get_pre hst' hroot_lt, harr, hlen,
        State.set_pre hst' hroot_lt]
      have hset' : st.set path (Val.agg (List.take (sv.get s0).start
          (List.map c.val (fs.get (base.get s)).toList) ++ List.map c.val ys.1.toList ++
          List.drop ((sv.get s0).start + (sv.get s0).len)
            (List.map c.val (fs.get (base.get s)).toList))) =
          some { cells := (base.set s z).cells, world := st.world, steps := st.steps } := by
        refine (congrArg (st.set path) ?_).trans (hz'.trans hsetv)
        refine Eq.trans ?_ (congrArg (Code.arr c n).val ha'')
        change Val.agg _ = Val.agg (List.map c.val _)
        simp [List.map_take, List.map_drop]
        rfl
      simp only [hset', Option.map_some]
      exact hwb { st' with cells := pre ++ (base.set s z).cells } pre rfl
  | _, .ref false p rest, wf, hok, s, st, _, hst, .ref _ hres', fs, _, k, b, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    obtain ⟨s', hk, frame, hwb⟩ :=
      writeK_sound width (s0 := s0) rest wf.2 (ok_ref hok).1 hst hres' h
    refine ⟨s', hk, frame, fun st' pre hst' => ?_⟩
    simp only [List.map_cons, Param.ty, coreVals, State.writeBack, Core.Ty.isExclusive,
      List.tail_cons]
    exact hwb st' pre hst'
  | _, .ref (c := c) (ps := ps) true p rest, wf, hok, s, st, _, hst, .ref hr hres', fs, _, k, b,
      h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    obtain ⟨path'', s1, hr1, hset, hframe, hk1⟩ := p.setK_sound width hst fs.1 h
    have hpath := Option.some.inj (hr1.symm.trans hr)
    subst hpath
    -- the places after this one resolve where they did, in the state it leaves
    obtain ⟨s', hk, frame, hwb⟩ := writeK_sound width (s0 := s0) rest wf.2 (ok_ref hok).1
      (st := { st with cells := s1.cells }) rfl (Resolve.move hst rfl (ok_ref hok).2.1 hres') hk1
    refine ⟨s', hk, fun i hi => ?_, fun st' pre hst' => ?_⟩
    · simp only [keeps, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
      rw [frame i hi.2, hframe i (Ne.symm hi.1)]
    · rw [show fs.cells = c.val fs.1 :: Store.cells (codes := Param.finals ps) fs.2 from rfl]
      simp only [List.map_cons, Param.ty, coreVals, State.writeBack, Core.Ty.isExclusive,
        ite_true, State.writeArg, State.set_pre hst' (State.root_lt_of_set hset), hset,
        Option.map_some, List.headD_cons, List.tail_cons]
      exact hwb { st' with cells := pre ++ s1.cells } pre rfl

/-- Each borrow of `bs`, under `n` binders and the borrows before it, resolves to its path of
`paths` in every state that holds `cells` under as many more cells. -/
inductive BorrowsResolve (width : Width) (cells : List Val) :
    Nat → List (Bool × Core.Ty × Core.Place) → List Core.Path → Prop
  /-- no borrows -/
  | nil {n : Nat} : BorrowsResolve width cells n [] []
  /-- a borrow whose place resolves to `path`, then the rest -/
  | cons {n : Nat} {exclusive : Bool} {ty : Core.Ty} {p : Core.Place}
      {bs : List (Bool × Core.Ty × Core.Place)} {path : Core.Path} {paths : List Core.Path} :
    (∀ (st : State) (more : List Val), more.length = n → st.cells = more ++ cells →
        (shiftPlace n p).resolve width st = some path) →
      BorrowsResolve width cells (n + 1) bs paths →
      BorrowsResolve width cells n ((exclusive, ty, p) :: bs) (path :: paths)

/-- The places passed by reference resolve as Core borrows them: the one place where Core borrows
it, and each place without an element whatever cells the borrows before it push. -/
theorem Resolve.borrows {width : Width} {st : State} {s : Store scope} (hst : st.cells = s.cells) :
    ∀ {ps : List Param} {args : Args scope ps} {paths : List Core.Path} (n : Nat),
      (n = 0 ∧ args.ok = true) ∨ args.static = true → args.Resolve width st paths →
      BorrowsResolve width s.cells n args.borrows paths
  | _, .nil, _, _, _, .nil => .nil
  | _, .val _ rest, _, n, hok, .val h =>
    Resolve.borrows hst (args := rest) n hok h
  | _, .span _ _ _ _ _ rest, _, n, hok, .span h =>
    Resolve.borrows hst (args := rest) n (by
      rcases hok with h | h
      · exact .inl ⟨h.1, (ok_span h.2).1⟩
      · exact .inr (by simpa [static] using h)) h
  | _, .ref _ p rest, _, n, hok, .ref hr h => by
    refine .cons (fun st' more hn hc => ?_) (Resolve.borrows hst (n + 1) ?_ h)
    · by_cases hp : p.static = true
      · have e := p.resolve_static width hp (pre := []) (by simpa using hst)
        rw [List.length_nil, shiftPlace_zero] at e
        rw [← hn, p.resolve_static width hp hc, ← e, hr]
      · have hn0 : n = 0 := by rcases hok with h | h <;> simp_all [static]
        subst hn0
        rw [List.length_eq_zero_iff.mp hn, List.nil_append] at hc
        rw [shiftPlace_zero, resolve_cells width (hc.trans hst.symm), hr]
    · rcases hok with h | h
      · exact .inr (ok_ref h.2).2.1
      · exact .inr (by simp_all [static])

/-- The borrows of `bs` around a call, each place resolving to its path: the borrows push
references to the paths, and the call then runs on them and leaves the cells below them as it
leaves them. -/
theorem eval_borrowLets (ctx : Ctx) {body : Core.Exp} {cells cells' : List Val} {v : Val}
    {w : World} : ∀ (bs : List (Bool × Core.Ty × Core.Place)) (paths : List Core.Path)
      (pre : List Val) (st : State), BorrowsResolve ctx.width cells pre.length bs paths →
      st.cells = pre ++ cells →
      (∀ st' : State, st'.cells = (paths.map Val.ref).reverse ++ pre ++ cells →
        st'.world = st.world → body.eval ctx st' =
          some ⟨.normal v, ⟨(paths.map Val.ref).reverse ++ pre ++ cells', w, st'.steps + 1⟩⟩) →
      ∃ steps, (borrowLets pre.length bs body).eval ctx st =
        some ⟨.normal v, ⟨pre ++ cells', w, steps⟩⟩
  | [], _, pre, st, .nil, hst, hbody => by
    exact ⟨_, hbody st (by simp [hst]) rfl⟩
  | (e, ty, p) :: bs, path :: paths, pre, st, .cons hr hb, hst, hbody => by
    obtain ⟨steps, he⟩ := eval_borrowLets ctx bs paths (.ref path :: pre)
      (st.tick.tick.push (.ref path)) hb (by simp [State.push, State.tick, hst])
      fun st' hc hw => by
        have e : ∀ l, (List.map Val.ref (path :: paths)).reverse ++ pre ++ l =
            (List.map Val.ref paths).reverse ++ (Val.ref path :: pre) ++ l := by simp
        rw [← e]
        exact hbody st' (by rw [hc, e]) hw
    refine ⟨steps, ?_⟩
    simp only [borrowLets, Core.Exp.eval, hr st.tick pre rfl hst, Option.map_some]
    rw [show pre.length + 1 = (Val.ref path :: pre).length from rfl]
    simp only [Outcome.value, he, Option.map_some]
    rfl

/-- Where the arguments pass their values to `k`, the Core term of a call of them gives back what
a Core call of those values gives back, with its final values written back as `writeK` writes
them. -/
theorem eval_erase (ctx : Ctx) (callee : Core.Callee) (sig : Core.Sig) (args : Args scope ps)
    (hsig : sig.params = ps.map Param.ty) (wf : Param.wf ps = true) (hok : args.ok = true)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) {A : Type}
    {k : Store (Param.codes ps) → Option A} {a : A} (h : args.storeK s k = some a) :
    ∃ xs, k xs = some a ∧ ∀ (r : Core.CallResult) (fs : Store (Param.finals ps)),
      ctx.call callee sig xs.cells st.world = some r → r.finals = fs.cells →
      ∀ {B : Type} {k' : Store scope → Option B} {b : B}, args.writeK s s fs k' = some b →
        ∃ s', k' s' = some b ∧ (∀ i, args.keeps i = true → s'.cells[i]? = s.cells[i]?) ∧
          ∃ steps, (args.erase (.call callee sig)).eval ctx st =
            some ⟨.normal r.result, ⟨s'.cells, r.world, steps⟩⟩ := by
  obtain ⟨xs, paths, hk, pass, hres⟩ := storeK_sound ctx.width args hst h
  refine ⟨xs, hk, fun r fs hr hfs B k' b hw => ?_⟩
  obtain ⟨s', hk', frame, hwb⟩ := writeK_sound ctx.width (s0 := s) args wf hok hst hres hw
  refine ⟨s', hk', frame, ?_⟩
  -- the call runs below the references that the borrows push
  have hlen := hres.length
  have hat := atoms_eval ctx.width s ((paths.map Val.ref).reverse) args paths hlen fun i h => by
    rw [List.getElem?_reverse (by simp; omega)]
    simp only [List.length_map, List.getElem?_map]
    rw [show paths.length - 1 - (paths.length - 1 - i) = i by omega, List.getElem?_eq_getElem h]
    rfl
  simp only [List.length_reverse, List.length_map, hlen] at hat
  obtain ⟨steps, he⟩ := eval_borrowLets ctx (body := .call callee sig (args.atoms args.refs))
    (cells := s.cells) (cells' := s'.cells) (v := r.result) (w := r.world) args.borrows paths []
    st (Resolve.borrows hst 0 (.inl ⟨rfl, hok⟩) hres) (by simp [hst]) fun st' hc hw' => by
      simp only [List.append_nil] at hc ⊢
      have hc' : st'.cells = (paths.map Val.ref).reverse ++ st.cells := by rw [hc, hst]
      have hpass := passArgs args wf pass (st' := st') fun path v hv =>
        (State.get_pre hc' (State.root_lt_of_get hv)).trans hv
      simp only [Core.Exp.eval, hc, hat, hsig, hpass, hw', hr, hfs, hwb st' _ hc',
        Option.map_some, Core.Outcome.value]
  exact ⟨steps, by simpa [erase] using he⟩

end Args

/-- A Core meaning agrees with a function of the normal form over the world before a call: for
all arguments and worlds on which the function gives a result `x`, the meaning gives `read x` of
the world. The arguments are taken one by one, after the encoded values `vals` of those taken
before, so that `f.Agrees` of a function `f` that `mp def` made is this statement at `f`'s
parameters. -/
def Agree (m : Core.FnMeaning) {T : Type} (read : T → World → Core.CallResult) :
    (params : List Code) → (World → Fun params (Option T)) → List Val → Prop
  | [], f, vals => ∀ world : World, (f world : Option T).isSome = true →
    m vals world = (f world : Option T).map fun x => read x world
  | p :: ps, f, vals => ∀ x : p.lean, Agree m read ps (fun w => f w x) (vals ++ [p.val x])

/-- What a function without effects gives back: its result's encoding and those of the final
values of its exclusive reference parameters, with the world as it was. -/
def outRead (result : Code) (ps : List Param) (o : Out result ps) (world : World) :
    Core.CallResult :=
  ⟨result.val o.result, o.finals.cells, world⟩

/-- The values of what an effectful call gives back, before the world. -/
def OutFx.store : {cs : List Code} → OutFx cs → Store cs
  | [], _ => ()
  | _ :: _, o => (o.1, OutFx.store o.2)

/-- The world after an effectful call. -/
def OutFx.world : {cs : List Code} → OutFx cs → World
  | [], w => w
  | _ :: _, o => OutFx.world o.2

/-- What an effectful function gives back: what `outRead` reads, with the world after the call. -/
def fxRead (result : Code) (ps : List Param) (o : OutFx (result :: Param.finals ps)) (_ : World) :
    Core.CallResult :=
  ⟨result.val (OutFx.store o).1, (OutFx.store o).2.cells, OutFx.world o⟩

theorem OutFx.store_mk : {cs : List Code} → (s : Store cs) → (w : World) → (OutFx.mk s w).store = s
  | [], (), _ => rfl
  | _ :: _, (_, s), w => congrArg (Prod.mk _) (OutFx.store_mk s w)

theorem OutFx.world_mk : {cs : List Code} → (s : Store cs) → (w : World) → (OutFx.mk s w).world = w
  | [], (), _ => rfl
  | _ :: _, (_, s), w => OutFx.world_mk s w

theorem Fun.apply_agree {m : Core.FnMeaning} {T : Type} {read : T → World → Core.CallResult} :
    ∀ {cs : List Code} {f : Fun cs (Option T)} {vals : List Val} (xs : Store cs),
      Agree m read cs (fun _ => f) vals → ∀ {x : T}, Fun.apply f xs = some x →
      ∀ world, m (vals ++ xs.cells) world = some (read x world)
  | [], f, vals, _, agree, x, h, world => by
    have := agree world (by simp [Fun.apply] at h; simp [h])
    simp_all [Fun.apply, Store.cells]
  | _ :: _, f, vals, xs, agree, x, h, world => by
    simpa [Store.cells] using Fun.apply_agree xs.2 (agree xs.1) h world

/-- Every callee of a list agrees in an environment with its normal form. -/
def CalleesAgree (env : Core.Env) : List Callee → Prop
  | [] => True
  | g :: gs => Agree (env g.sym) (outRead g.result g.params) (Param.codes g.params) (fun _ => g.fn) [] ∧
    CalleesAgree env gs

theorem CalleesAgree.of_mem {env : Core.Env} {callees : List Callee} {g : Callee}
    (agree : CalleesAgree env callees) (mem : g ∈ callees) :
    Agree (env g.sym) (outRead g.result g.params) (Param.codes g.params) (fun _ => g.fn) [] := by
  induction mem with
  | head => exact agree.1
  | tail _ _ ih => exact ih agree.2

/-! ## Joins and loops -/

theorem afterJoin_next {result c : Code} {A : Type} (returns leaves : Bool) (x : c.lean)
    (ret : result.lean → Option A) (brk cont : Option A) (next : c.lean → Option A) :
    afterJoin returns leaves (joinNext returns leaves x) ret brk cont next = next x := by
  cases leaves <;> cases returns <;> rfl

/-- The store with the variables' values replaced by those of a tuple. -/
def Vars.restore {scope cs : List Code} : Vars scope cs → Store cs → Store scope → Store scope
  | .nil, _, s => s
  | .cons _ v rest, p, s => rest.restore p.2 (v.set s p.1)

theorem Vars.unpick_eq {scope cs : List Code} {A : Type} (vars : Vars scope cs) (p : Store cs)
    (s : Store scope) (k : Store scope → Option A) : vars.unpick p s k = k (vars.restore p s) := by
  induction vars generalizing s with
  | nil => rfl
  | cons n v rest ih => exact ih p.2 _

theorem Tuple.toStore_ofStore : {cs : List Code} → (s : Store cs) → toStore (ofStore s) = s
  | [], () => rfl
  | [_], (_, ()) => rfl
  | _ :: _ :: _, (_, s) => congrArg (Prod.mk _) (Tuple.toStore_ofStore s)

namespace Carried

variable {T : Type} {world : Bool}

@[simp] theorem val_mk (w : World) (x : T) : (mk w x : Carried world T).val = x := by
  cases world <;> rfl

/-- A state that holds the world `w'` gives it back, and one without the world gives `w`. -/
theorem world_mk {w w' : World} (x : T) (h : world = true ∨ w' = w) :
    (mk w' x : Carried world T).world w = w' := by
  cases world
  · exact (h.resolve_left Bool.false_ne_true).symm
  · rfl

theorem world_of_false (h : world = false) (p : Carried world T) (w : World) : p.world w = w := by
  subst h
  rfl

end Carried

theorem joinThen_eq {T B : Type} (world : Bool) (w : World) (x : Option (Carried world T))
    (k : World → T → Option B) : joinThen world w x k = bind x fun p => k (p.world w) p.val := by
  cases world <;> rfl

/-- Restoring the variables changes no other variable. -/
theorem Vars.restore_other {scope cs : List Code} (vars : Vars scope cs) {i : Nat}
    (hi : i ∉ vars.idxs) : ∀ (p : Store cs) (s : Store scope),
      (vars.restore p s).cells[i]? = s.cells[i]? := by
  induction vars with
  | nil => intro _ _; rfl
  | cons n v rest ih =>
    intro p s
    simp only [Vars.idxs, List.mem_cons, not_or] at hi
    rw [Vars.restore, ih hi.2, Var.set_cells, List.getElem?_set_ne (Ne.symm hi.1)]

/-- A join gives back what its branches left: restoring the variables a store `s'` holds, over a
store `s` that differs from it only at those variables, gives `s'`. -/
theorem Vars.restore_pick {scope cs : List Code} (vars : Vars scope cs) {s' : Store scope} :
    ∀ (s : Store scope), (∀ i, i ∉ vars.idxs → s'.cells[i]? = s.cells[i]?) →
      (vars.restore (vars.pick s') s).cells = s'.cells := by
  induction vars with
  | nil => intro s same; exact List.ext_getElem? fun i => (same i (by simp [Vars.idxs])).symm
  | cons n v rest ih =>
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

/-- The variables of a store `s'` that keeps each variable `keeps` holds of, given back as a tuple
over a store `s` that it agrees with there, give `s'`, when the variables and `keeps` cover the
scope. -/
theorem Vars.restore_tuple {scope cs : List Code} (vars : Vars scope cs) {keeps : Nat → Bool}
    (covers : vars.covers keeps = true) {s s' : Store scope}
    (frame : ∀ i, i ∉ vars.idxs → keeps i = true → s'.cells[i]? = s.cells[i]?) :
    (vars.restore (Tuple.toStore (Tuple.ofStore (vars.pick s'))) s).cells = s'.cells := by
  rw [Tuple.toStore_ofStore]
  refine vars.restore_pick s fun i hi => ?_
  by_cases hlt : i < scope.length
  · have := List.all_eq_true.mp covers i (List.mem_range.mpr hlt)
    exact frame i hi (by simpa [hi] using this)
  · simp [Store.length_cells, Nat.le_of_not_lt hlt]

/-- How a Core state holds the carried state of a loop that carries `vars` from the store `s` and
the world, or keeps the world `w` when it does not carry it. -/
def Vars.frame {scope cs : List Code} (vars : Vars scope cs) (world : Bool) (s : Store scope)
    (w : World) : Loop.Frame (Carried world (Tuple cs)) :=
  ⟨fun p => (vars.restore (Tuple.toStore p.val) s).cells, fun p => p.world w⟩

theorem retStep_some {result : Code} {β : Type} {returns : Bool} {x : result.lean} {b : β}
    {step : Loop.Step (retCode returns result).lean β} (h : retStep returns x b = some step) :
    ∃ y, step = .ret y b ∧ (retCode returns result).val y = result.val x := by
  cases returns
  · cases h
  · exact ⟨x, (Option.some.inj h).symm, rfl⟩

theorem afterLoop_some {result : Code} {A : Type} {returns : Bool} {v : (retCode returns result).lean}
    {ret : result.lean → Option A} {next : Option A} {a : A}
    (h : afterLoop returns (some v) ret next = some a) :
    ∃ x, (retCode returns result).val v = result.val x ∧ ret x = some a := by
  cases returns
  · exact (v : Empty).elim
  · exact ⟨v, rfl, h⟩

theorem afterLoop_none {result : Code} {A : Type} (returns : Bool) (ret : result.lean → Option A)
    (next : Option A) : afterLoop returns none ret next = next := by
  cases returns <;> rfl

/-- The loop counter's number is the scalar's. -/
theorem counter_toNat (s : Core.Scalar) (x : s.code.lean) :
    @Scalar.toNat _ s.counter.toScalar x = s.nat x := by
  cases s <;> rfl

/-! ## Arms of a `match` -/

theorem evalArm_pad (ctx : Ctx) (a : Core.Exp) (rest : Core.ExpList) (st : State) :
    ∀ n, (padArms n (.cons a rest)).evalArm ctx n st = a.eval ctx st
  | 0 => by simp [padArms, Core.ExpList.evalArm]
  | n + 1 => by simp [padArms, Core.ExpList.evalArm, evalArm_pad ctx a rest st n]

/-- An arm before the arm of tag `n`, or after it, is the same arm of the arms without arm `n`. -/
theorem evalArm_pad_ne (ctx : Ctx) (a : Core.Exp) (rest : Core.ExpList) (st : State) :
    ∀ {t : Nat} (n : Nat), t ≠ n →
      (padArms n (.cons a rest)).evalArm ctx t st = (padArms (n + 1) rest).evalArm ctx t st
  | 0, 0, h => absurd rfl h
  | t + 1, 0, _ => by simp [padArms, Core.ExpList.evalArm]
  | 0, n + 1, _ => by simp [padArms, Core.ExpList.evalArm]
  | t + 1, n + 1, h => by
    simp only [padArms, Core.ExpList.evalArm]
    exact evalArm_pad_ne ctx a rest st (t := t) n (by omega)

theorem dropArms_pad (arms : Core.ExpList) : ∀ n, dropArms n (padArms n arms) = arms
  | 0 => rfl
  | n + 1 => dropArms_pad arms n

/-! ## The theorem -/

theorem bindName_eq {α β : Type} (name : Option String) (x : α) (k : α → β) :
    bindName name x k = k x := by
  cases name <;> rfl

/-- The setting of a run of a body: the context Core terms are evaluated in, and the evidence
that each callee agrees there with its normal form. This is a mix: `ctx` is data and `agree` is
evidence. -/
structure Setting (callees : List Callee) where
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
def Kont.Takes {result : Code} {scope : List Code} {c : Code} {A : Type}
    (k : Kont result scope c A) (s : Store scope) (w : World) : Signal → A → Prop
  | .normal v, a => ∃ x, v = c.val x ∧ k.next s w x = some a
  | .ret v, a => ∃ x, v = result.val x ∧ k.ret s w x = some a
  | .brk, a => k.brk s w = some a
  | .cont, a => k.cont s w = some a

/-- A Core outcome reaches the answer of a run: it leaves the term on the cells of a store that
keeps each variable `keeps` names, which with the outcome's world the run's continuation for its
signal takes to the answer. -/
def Ran.Reaches {result : Code} {scope : List Code} {c : Code} {A : Type}
    (run : Ran result scope c A) (keeps : Nat → Bool) (out : Outcome) : Prop :=
  ∃ s : Store scope, out.state.cells = s.cells ∧
    (∀ i, keeps i = true → s.cells[i]? = run.store.cells[i]?) ∧
    run.kont.Takes s out.state.world out.signal run.answer

variable {result : Code} {scope : List Code} {c : Code} {A : Type}

/-- A run reaches an outcome from a store `s1` that agrees with its own where `keeps1` holds. -/
theorem Ran.Reaches.from {run : Ran result scope c A} {s1 : Store scope} {keeps1 keeps2 fewer : Nat → Bool}
    {out : Outcome} (reach : (⟨s1, run.kont, run.answer⟩ : Ran result scope c A).Reaches keeps2 out)
    (frame : ∀ i, keeps1 i = true → s1.cells[i]? = run.store.cells[i]?)
    (sub : ∀ i, fewer i = true → keeps1 i = true ∧ keeps2 i = true) : run.Reaches fewer out := by
  obtain ⟨s, hc, hf, ht⟩ := reach
  exact ⟨s, hc, fun i hi => (hf i (sub i hi).2).trans (frame i (sub i hi).1), ht⟩

/-- A term that leaves before its end leaves the term around it as it is: the continuations of
the term around it take its signal alike. -/
theorem Ran.Reaches.abrupt {run : Ran result scope c A} {d : Code}
    {n : Store scope → World → d.lean → Option A} {keeps fewer : Nat → Bool} {sig : Signal}
    {st : State}
    (reach : (⟨run.store, run.kont.withNext n, run.answer⟩ : Ran result scope d A).Reaches keeps ⟨sig, st⟩)
    (abrupt : ∀ v, sig ≠ .normal v) (sub : ∀ i, fewer i = true → keeps i = true) :
    run.Reaches fewer ⟨sig, st⟩ := by
  obtain ⟨s, hc, hf, ht⟩ := reach
  refine ⟨s, hc, fun i hi => hf i (sub i hi), ?_⟩
  cases sig
  · exact absurd rfl (abrupt _)
  all_goals exact ht

/-- A run under the binder of one more variable reaches, once the binder is popped, what the run
around it reaches. -/
theorem Ran.Reaches.pop {run : Ran result scope c A} {d : Code} {x : d.lean} {keeps : Nat → Bool}
    {out : Outcome}
    (reach : (⟨(x, run.store), run.kont.under, run.answer⟩ : Ran result (d :: scope) c A).Reaches
      keeps out) : run.Reaches (fun i => keeps (i + 1)) out.pop := by
  obtain ⟨s, hc, hf, ht⟩ := reach
  refine ⟨s.2, by simp [Outcome.pop, State.pop, hc, Store.cells], fun i hi => by
    simpa [Store.cells] using hf (i + 1) hi, ?_⟩
  obtain ⟨sig, st⟩ := out
  cases sig <;> exact ht

/-- Where the denotation of a typed term gives an answer, run on a store and the world of a Core
state that holds its cells, the Core meaning of its erasure gives an outcome that reaches the
answer, and that leaves the world as it was when the term does not call it. The proof is by
induction on the term, with each callee without effects read through its agreement and each call
of the world through Core's call. -/
theorem Exp.sound {callees : List Callee} (setting : Setting callees) {scope : List Code} {c : Code}
    (t : Exp callees result scope c) :
    t.ok = true → ∀ {A : Type} (run : Ran result scope c A) (st : State),
      st.cells = run.store.cells → t.den setting.ctx run.store st.world run.kont = some run.answer →
      ∃ out, t.erase.eval setting.ctx st = some out ∧
        (t.fx = false → out.state.world = st.world) ∧ run.Reaches t.keeps out := by
  induction t with
  | atom a =>
    intro _ A run st hst h
    exact ⟨.value (Code.val _ (a.den run.store)) st.tick,
      by show (Core.Exp.atom a.erase).eval _ _ = _; simp [Core.Exp.eval, hst, Atom.eval_erase],
      fun _ => rfl, run.store, hst, fun _ _ => rfl, _, rfl, h⟩
  | bin op ty a b =>
    intro _ A run st hst h
    obtain ⟨x, happly, hk⟩ := binK_some setting.ctx.width h
    exact ⟨.value _ st.tick,
      by show (Core.Exp.bin op ty a.erase b.erase).eval _ _ = _
         simp [Core.Exp.eval, hst, Atom.evalScalar_erase, happly],
      fun _ => rfl, run.store, hst, fun _ _ => rfl, x, rfl, hk⟩
  | checked op ty a b =>
    intro _ A run st hst h
    obtain ⟨x, happly, hk⟩ := checkedK_some setting.ctx.width h
    exact ⟨.value _ st.tick, by simp [Exp.erase, Core.Exp.eval, hst, Atom.evalScalar_erase, happly],
      fun _ => rfl, run.store, hst, fun _ _ => rfl, x, rfl, hk⟩
  | un op ty a =>
    intro _ A run st hst h
    obtain ⟨x, happly, hk⟩ := unK_some setting.ctx.width h
    exact ⟨.value _ st.tick,
      by show (Core.Exp.un op ty a.erase).eval _ _ = _
         simp [Core.Exp.eval, hst, Atom.evalScalar_erase, happly],
      fun _ => rfl, run.store, hst, fun _ _ => rfl, x, rfl, hk⟩
  | read p =>
    intro _ A run st hst h
    obtain ⟨path, x, hr, hg, hk⟩ := p.getK_sound setting.ctx.width hst h
    exact ⟨.value (Code.val _ x) st.tick,
      by show (Core.Exp.read p.erase).eval _ _ = _; simp [Core.Exp.eval, hr, hg],
      fun _ => rfl, run.store, hst, fun _ _ => rfl, x, rfl, hk⟩
  | @sliceOf scope c n path exclusive base located lo hi =>
    intro _ A run st hst h
    obtain ⟨path0, x, hr, hg, hk⟩ := base.getK_sound setting.ctx.width hst h
    obtain ⟨sp, hsp, hk⟩ := Option.bind_eq_some_iff.mp hk
    simp only [Op.span] at hsp
    split at hsp <;> simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw,
      Option.some.injEq] at hsp
    rename_i hle
    subst hsp
    simp only [Bool.and_eq_true, beq_iff_eq] at located
    have hs := base.resolve_static setting.ctx.width located.1 (pre := []) (by simpa using hst)
    simp only [List.length_nil, shiftPlace_zero, located.2] at hs
    rw [hr] at hs
    cases hs
    have hlo := lo.evalScalar_erase setting.ctx.width run.store
    have hhi := hi.evalScalar_erase setting.ctx.width run.store
    rw [← hst] at hlo hhi
    have hlen : (Vector.toList (x : Vector c.lean n)).length = n := Vector.length_toList
    rw [arr_val] at hg
    exact ⟨.value ((Code.span exclusive path c).val ⟨lo.den run.store, hi.den run.store - lo.den run.store⟩)
      st.tick, by
        show (Core.Exp.slice exclusive base.erase lo.erase hi.erase).eval _ _ = _
        simp [Core.Exp.eval, hr, hlo, hhi, hg, Core.Scalar.nat, hlen, hle]; rfl,
      fun _ => rfl, run.store, hst, fun _ _ => rfl, _, rfl, hk⟩
  | subspan exclusive sv lo hi =>
    intro _ A run st hst h
    obtain ⟨sp, hsp, hk⟩ := Option.bind_eq_some_iff.mp h
    simp only [Op.subspan] at hsp
    split at hsp <;> simp only [reduceCtorEq, pure, throw, throwThe, MonadExceptOf.throw,
      Option.some.injEq] at hsp
    rename_i hle
    subst hsp
    have hlt : sv.idx < st.cells.length := by rw [hst, Store.length_cells]; exact sv.idx_lt
    have hg : st.get ⟨st.cells.length - 1 - sv.idx, []⟩ = some (Code.val _ (sv.get run.store)) := by
      rw [get_var st hlt, hst, Var.getElem_cells]
    rw [span_val] at hg
    have hlo := lo.evalScalar_erase setting.ctx.width run.store
    have hhi := hi.evalScalar_erase setting.ctx.width run.store
    rw [← hst] at hlo hhi
    exact ⟨.value (Code.val _ _) st.tick, by
      show (Core.Exp.slice exclusive (.var sv.idx) lo.erase hi.erase).eval _ _ = _
      simp [Core.Exp.eval, resolve_var _ st hlt, hlo, hhi, hg, Core.Scalar.nat, hle]; rfl,
      fun _ => rfl, run.store, hst, fun _ _ => rfl, _, rfl, hk⟩
  | lenOf sv =>
    intro _ A run st hst h
    have hlt : sv.idx < st.cells.length := by rw [hst, Store.length_cells]; exact sv.idx_lt
    have hg : st.get ⟨st.cells.length - 1 - sv.idx, []⟩ = some (Code.val _ (sv.get run.store)) := by
      rw [get_var st hlt, hst, Var.getElem_cells]
    rw [span_val] at hg
    exact ⟨.value (Code.val (Core.Scalar.code .usize) (sv.get run.store).len) st.tick, by
      show (Core.Exp.len (.var sv.idx)).eval _ _ = _
      simp [Core.Exp.eval, resolve_var _ st hlt, hg]; rfl,
      fun _ => rfl, run.store, hst, fun _ _ => rfl, (sv.get run.store).len, rfl, h⟩
  | mk shape args =>
    intro _ A run st hst h
    obtain ⟨z, hz, hk⟩ := shape.buildK_val _ _ h
    exact ⟨.value (Code.val _ z) st.tick,
      by show (Core.Exp.mk _ args.erase).eval _ _ = _; simp [Core.Exp.eval, hst, Atoms.mapM_eval, hz],
      fun _ => rfl, run.store, hst, fun _ _ => rfl, _, rfl, hk⟩
  | call g mem args =>
    -- the callee is read through its agreement, and its final values are written back
    intro hok A run st hst h
    obtain ⟨xs, hk, after⟩ := args.eval_erase setting.ctx (.fn g.sym) g.sig rfl g.paramsWf hok hst h
    obtain ⟨out, hout, hw⟩ := Option.bind_eq_some_iff.mp hk
    have hm := Fun.apply_agree xs (setting.agree.of_mem mem) hout st.world
    rw [List.nil_append] at hm
    obtain ⟨s', hk', frame, _, heval⟩ := after _ out.finals hm rfl hw
    exact ⟨_, heval, fun _ => rfl, s', rfl, frame, out.result, rfl, hk'⟩
  | callFx g args =>
    intro hok A run st hst h
    obtain ⟨xs, hk, after⟩ := args.eval_erase setting.ctx g.callee g.sig g.sigParams g.paramsWf hok
      hst h
    obtain ⟨r, hr, hw⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨s', hk', frame, _, heval⟩ := after _ r.1.finals (Effect.call_some hr) rfl hw
    exact ⟨_, heval, nofun, s', rfl, frame, r.1.result, rfl, hk'⟩
  | letIn name bound body ihb ihbody =>
    intro hok A run st hst h
    have ⟨hok1, hok2⟩ := Bool.and_eq_true _ _ |>.mp (hok : (bound.ok && body.ok) = true)
    obtain ⟨⟨sig, st1⟩, h1, hw1, reach1⟩ := ihb hok1 ⟨run.store, _, run.answer⟩ st.tick hst h
    have sub : ∀ i, (Exp.letIn name bound body).keeps i = true → bound.keeps i = true :=
      fun i hi => (Bool.and_eq_true _ _ |>.mp (hi : (bound.keeps i && body.keeps (i + 1)) = true)).1
    cases sig
    case normal v =>
      obtain ⟨s1, hcells, hframe, x, rfl, hk⟩ := reach1
      dsimp only [Kont.withNext] at hk hcells hw1
      rw [bindName_eq] at hk
      obtain ⟨out2, h2, hw2, reach2⟩ := ihbody hok2 ⟨(x, s1), run.kont.under, run.answer⟩
        (st1.push (Code.val _ x)) (by simp [State.push, hcells, Store.cells]) hk
      exact ⟨out2.pop,
        by show (Core.Exp.letIn _ bound.erase body.erase).eval _ _ = _; simp [Core.Exp.eval, h1, h2],
        fun hfx => by
          have ⟨hb, hbo⟩ := Bool.or_eq_false_iff.mp (hfx : (bound.fx || body.fx) = false)
          simp [hw1 hb, hw2 hbo, Outcome.pop, State.pop, State.push, State.tick],
        reach2.pop.from hframe fun i hi =>
          Bool.and_eq_true _ _ |>.mp (hi : (bound.keeps i && body.keeps (i + 1)) = true)⟩
    all_goals exact ⟨_,
      by show (Core.Exp.letIn _ bound.erase body.erase).eval _ _ = _; simp [Core.Exp.eval, h1],
      fun hfx => hw1 (Bool.or_eq_false_iff.mp (hfx : (bound.fx || body.fx) = false)).1,
      reach1.abrupt (by simp) sub⟩
  | assign p rhs ih =>
    intro hok A run st hst h
    obtain ⟨⟨sig, st1⟩, h1, hw1, reach1⟩ := ih hok ⟨run.store, _, run.answer⟩ st.tick hst h
    have sub : ∀ i, (Exp.assign p rhs).keeps i = true → rhs.keeps i = true :=
      fun i hi => (Bool.and_eq_true _ _ |>.mp (hi : ((p.root != i) && rhs.keeps i) = true)).2
    cases sig
    case normal w =>
      obtain ⟨s1, hcells, hframe, x, rfl, hk⟩ := reach1
      dsimp only at hcells hw1 hk
      obtain ⟨path, s2, hr, hset, hframe2, hk2⟩ := p.setK_sound setting.ctx.width hcells x hk
      refine ⟨.value .unit { st1 with cells := s2.cells },
        by show (Core.Exp.assign p.erase rhs.erase).eval _ _ = _; simp [Core.Exp.eval, h1, hr, hset],
        hw1, s2, rfl, ?_, (), rfl, hk2⟩
      intro i hi
      change ((p.root != i) && rhs.keeps i) = true at hi
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
      rw [hframe2 i (Ne.symm hi.1), hframe i hi.2]
    all_goals exact ⟨_,
      by show (Core.Exp.assign p.erase rhs.erase).eval _ _ = _; simp [Core.Exp.eval, h1],
      hw1, reach1.abrupt (by simp) sub⟩
  | seq first second ihf ihs =>
    intro hok A run st hst h
    have ⟨hok1, hok2⟩ := Bool.and_eq_true _ _ |>.mp (hok : (first.ok && second.ok) = true)
    obtain ⟨⟨sig, st1⟩, h1, hw1, reach1⟩ := ihf hok1 ⟨run.store, _, run.answer⟩ st.tick hst h
    have sub : ∀ i, (Exp.seq first second).keeps i = true → first.keeps i = true :=
      fun i hi => (Bool.and_eq_true _ _ |>.mp (hi : (first.keeps i && second.keeps i) = true)).1
    cases sig
    case normal w =>
      obtain ⟨s1, hcells, hframe, x, rfl, hk⟩ := reach1
      obtain ⟨out2, h2, hw2, reach2⟩ := ihs hok2 ⟨s1, run.kont, run.answer⟩ st1 hcells hk
      exact ⟨out2,
        by show (Core.Exp.seq first.erase second.erase).eval _ _ = _; simp [Core.Exp.eval, h1, h2],
        fun hfx =>
          have ⟨hf, hs⟩ := Bool.or_eq_false_iff.mp (hfx : (first.fx || second.fx) = false)
          (hw2 hs).trans (hw1 hf),
        reach2.from hframe fun i hi =>
          Bool.and_eq_true _ _ |>.mp (hi : (first.keeps i && second.keeps i) = true)⟩
    all_goals exact ⟨_,
      by show (Core.Exp.seq first.erase second.erase).eval _ _ = _; simp [Core.Exp.eval, h1],
      fun hfx => hw1 (Bool.or_eq_false_iff.mp (hfx : (first.fx || second.fx) = false)).1,
      reach1.abrupt (by simp) sub⟩
  | ite cond thenB elseB iht ihe =>
    intro hok A run st hst h
    have ⟨hok1, hok2⟩ := Bool.and_eq_true _ _ |>.mp (hok : (thenB.ok && elseB.ok) = true)
    have hcond := cond.evalScalar_erase setting.ctx.width run.store
    rw [← hst] at hcond
    simp only [Exp.den] at h
    cases hb : cond.den run.store <;> simp only [hb, Bool.false_eq_true, ite_false, ite_true] at h
    · obtain ⟨out, he, hw, reach⟩ := ihe hok2 run st.tick hst h
      exact ⟨out,
        by show (Core.Exp.ite cond.erase thenB.erase elseB.erase).eval _ _ = _
           simp [Core.Exp.eval, hcond, hb, Core.Scalar.nat, he],
        fun hfx => hw (Bool.or_eq_false_iff.mp (hfx : (thenB.fx || elseB.fx) = false)).2,
        reach.from (keeps1 := fun _ => true) (fun _ _ => rfl) fun i hi =>
          ⟨rfl, (Bool.and_eq_true _ _ |>.mp (hi : (thenB.keeps i && elseB.keeps i) = true)).2⟩⟩
    · obtain ⟨out, he, hw, reach⟩ := iht hok1 run st.tick hst h
      exact ⟨out,
        by show (Core.Exp.ite cond.erase thenB.erase elseB.erase).eval _ _ = _
           simp [Core.Exp.eval, hcond, hb, Core.Scalar.nat, he],
        fun hfx => hw (Bool.or_eq_false_iff.mp (hfx : (thenB.fx || elseB.fx) = false)).1,
        reach.from (keeps1 := fun _ => true) (fun _ _ => rfl) fun i hi =>
          ⟨rfl, (Bool.and_eq_true _ _ |>.mp (hi : (thenB.keeps i && elseB.keeps i) = true)).1⟩⟩
  | @armsCons scope c d e v con first rest ihf ihr =>
    intro hok A run st hst h
    have ⟨hkfr, hat⟩ := Bool.and_eq_true _ _ |>.mp
      (hok : ((first.ok && rest.ok) && rest.armsAt v.idx (con.tag + 1)) = true)
    have ⟨hokf, hokr⟩ := Bool.and_eq_true _ _ |>.mp hkfr
    change con.case (v.get run.store) (fun p => first.den setting.ctx (p, run.store) st.world
        run.kont.under) (fun x => rest.den setting.ctx (v.set run.store x) st.world run.kont) = _ at h
    have hlt : v.idx < st.cells.length := by rw [hst, Store.length_cells]; exact v.idx_lt
    have hval : st.get ⟨st.cells.length - 1 - v.idx, []⟩ = some (c.val (v.get run.store)) := by
      rw [get_var st hlt, hst, Var.getElem_cells]
    rcases con.split (v.get run.store) (fun p => first.den setting.ctx (p, run.store) st.world
        run.kont.under) (fun x => rest.den setting.ctx (v.set run.store x) st.world run.kont) with
      ⟨p, hx, hcase⟩ | ⟨t, val, hne, hx, hcase⟩
    · rw [hcase] at h
      obtain ⟨out, he, hw, reach⟩ := ihf hokf ⟨(p, run.store), run.kont.under, run.answer⟩
        (st.tick.push (d.val p)) (by simp [State.push, State.tick, hst, Store.cells]) h
      refine ⟨out.pop, ?_, fun hfx => by
        have hf := (Bool.or_eq_false_iff.mp (hfx : (first.fx || rest.fx) = false)).1
        simp [hw hf, Outcome.pop, State.pop, State.push, State.tick],
        reach.pop.from (keeps1 := fun _ => true) (fun _ _ => rfl) fun i hi =>
          ⟨rfl, (Bool.and_eq_true _ _ |>.mp (hi : (first.keeps (i + 1) && rest.keeps i) = true)).1⟩⟩
      show (Core.Exp.matchEnum (.var v.idx)
        (padArms con.tag (.cons first.erase (armsAfter (con.tag + 1) rest.erase)))).eval _ _ = _
      simp only [Core.Exp.eval, resolve_var _ _ hlt, hval, hx, evalArm_pad, he, Option.map_some]
    · rw [hcase, Var.set_get] at h
      obtain ⟨out, he, hw, reach⟩ := ihr hokr run st hst h
      refine ⟨out, ?_,
        fun hfx => hw (Bool.or_eq_false_iff.mp (hfx : (first.fx || rest.fx) = false)).2,
        reach.from (keeps1 := fun _ => true) (fun _ _ => rfl) fun i hi =>
          ⟨rfl, (Bool.and_eq_true _ _ |>.mp (hi : (first.keeps (i + 1) && rest.keeps i) = true)).2⟩⟩
      cases rest with
      | armsCons v' con' first' rest' =>
        have hat := Bool.and_eq_true _ _ |>.mp (hat : (v'.idx == v.idx && con'.tag == con.tag + 1) = true)
        have h1 : v'.idx = v.idx := beq_iff_eq.mp hat.1
        have h2 : con'.tag = con.tag + 1 := beq_iff_eq.mp hat.2
        change (Core.Exp.matchEnum (.var v'.idx)
          (padArms con'.tag (.cons first'.erase (armsAfter (con'.tag + 1) rest'.erase)))).eval _ _ = _ at he
        show (Core.Exp.matchEnum (.var v.idx)
          (padArms con.tag (.cons first.erase (armsAfter (con.tag + 1) (.matchEnum (.var v'.idx)
            (padArms con'.tag (.cons first'.erase (armsAfter (con'.tag + 1) rest'.erase)))))))).eval _ _ = _
        rw [h1, h2] at he ⊢
        simp only [armsAfter, dropArms_pad]
        simp only [Core.Exp.eval, resolve_var _ _ hlt, hval, hx] at he ⊢
        rw [evalArm_pad_ne _ _ _ _ _ hne]
        exact he
      | armsNil v' => cases h
      | _ => cases hat
  | armsNil v =>
    intro _ A run st hst h
    cases h
  | ctor con a =>
    intro _ A run st hst h
    exact ⟨.value (Code.val _ (con.build (a.den run.store))) st.tick,
      by show (Core.Exp.ctor _ con.tag a.erase).eval _ _ = _
         simp [Core.Exp.eval, hst, Atom.eval_erase, con.build_val],
      fun _ => rfl, run.store, hst, fun _ _ => rfl, _, rfl, h⟩
  | @join scope cs c vars returns leaves world body ih =>
    intro hok A run st hst h
    have ⟨hkbc, hworld⟩ := Bool.and_eq_true _ _ |>.mp
      (hok : ((body.ok && vars.covers body.keeps) && world == body.fx) = true)
    have ⟨hokb, hcov⟩ := Bool.and_eq_true _ _ |>.mp hkbc
    have hworld : world = body.fx := beq_iff_eq.mp hworld
    change joinThen world st.world
      (body.den setting.ctx run.store st.world (Kont.join vars returns leaves world)) _ = _ at h
    rw [joinThen_eq] at h
    obtain ⟨p, hp, hrest⟩ := Option.bind_eq_some_iff.mp h
    rw [Vars.unpick_eq] at hrest
    obtain ⟨⟨sig, stO⟩, he, hw, s1, hcells, hframe, ht⟩ := ih hokb ⟨run.store, _, p⟩ st hst hp
    have hwo : world = true ∨ stO.world = st.world := by
      cases world
      · exact .inr (hw hworld.symm)
      · exact .inl rfl
    refine ⟨⟨sig, stO⟩, he, fun hfx => hw hfx, ?_⟩
    -- the body finishes with the value, the store and the world the join gives back
    have same := vars.restore_tuple hcov fun i _ hi => hframe i hi
    cases sig <;> simp only [Kont.Takes] at ht
    case normal =>
      obtain ⟨x, hx, hk⟩ := ht
      cases hk
      simp only [Carried.val_mk, afterJoin_next, Carried.world_mk _ hwo] at hrest
      exact ⟨_, hcells.trans same.symm,
        fun i hi => by rw [same]; exact hframe i hi, x, hx, hrest⟩
    case ret =>
      obtain ⟨x, hx, hk⟩ := ht
      cases leaves <;> cases returns <;>
        simp only [joinRet, reduceCtorEq, pure, Option.some.injEq] at hk <;> subst hk <;>
        simp only [Carried.val_mk, Carried.world_mk _ hwo] at hrest <;>
        exact ⟨_, hcells.trans same.symm,
        fun i hi => by rw [same]; exact hframe i hi, x, hx, hrest⟩
    all_goals
      cases leaves <;> simp only [joinLeave, reduceCtorEq, pure, Option.some.injEq] at ht
      subst ht
      simp only [Carried.val_mk, Carried.world_mk _ hwo] at hrest
      exact ⟨_, hcells.trans same.symm,
        fun i hi => by rw [same]; exact hframe i hi, hrest⟩
  | ret a =>
    intro _ A run st hst h
    exact ⟨⟨.ret (Code.val _ (a.den run.store)), st.tick⟩,
      by show (Core.Exp.ret a.erase).eval _ _ = _; simp [Core.Exp.eval, hst, Atom.eval_erase],
      fun _ => rfl, run.store, hst, fun _ _ => rfl, _, rfl, h⟩
  | brk =>
    intro _ A run st hst h
    exact ⟨⟨.brk, st.tick⟩, rfl, fun _ => rfl, run.store, hst, fun _ _ => rfl, h⟩
  | cont =>
    intro _ A run st hst h
    exact ⟨⟨.cont, st.tick⟩, rfl, fun _ => rfl, run.store, hst, fun _ _ => rfl, h⟩
  | guard pre dec body ih =>
    intro hok A run st hst h
    change @_root_.ite _ (pre run.store) (dec run.store)
      (body.den setting.ctx run.store st.world run.kont) (throw ()) = _ at h
    split at h
    · exact ih hok run st hst h
    · cases h
  | @loop scope cs d head vars body ih =>
    intro hok A run st hst h
    have ⟨hkbv, hworld⟩ := Bool.and_eq_true _ _ |>.mp
      (hok : ((body.ok && vars.covers (fun i => body.keeps (i + 1))) && head.world == body.fx) = true)
    have ⟨hokb, hcov⟩ := Bool.and_eq_true _ _ |>.mp hkbv
    have hworld : head.world = body.fx := beq_iff_eq.mp hworld
    change bind (@Loop.run _ _ _ head.ty.counter ⟨head.lo.den run.store, head.hi.den run.store⟩ head.limit
      (Carried.mk st.world (Tuple.ofStore (vars.pick run.store)))
      (named head.name fun i p => vars.unpick (Tuple.toStore p.val) run.store fun s' =>
        body.den setting.ctx (i, s') (p.world st.world) (Kont.loop vars head.returns head.world))) _ = _ at h
    obtain ⟨⟨ret?, p⟩, hrun, hafter⟩ := Option.bind_eq_some_iff.mp h
    rw [Vars.unpick_eq] at hafter
    -- a loop that does not carry the world keeps it
    have kept : head.world = false → ∀ q : Carried head.world (Tuple cs), q.world st.world = st.world :=
      fun hwd q => Carried.world_of_false hwd q st.world
    have agrees : @Loop.Agrees _ _ _ head.ty.counter (retCode head.returns result).data
        ⟨setting.ctx, head.ty, head.lo.erase, head.hi.erase, body.erase⟩ st
        (vars.frame head.world run.store st.world)
        ⟨⟨head.lo.den run.store, head.hi.den run.store⟩, head.limit,
          Carried.mk st.world (Tuple.ofStore (vars.pick run.store)), named head.name fun i p =>
            vars.unpick (Tuple.toStore p.val) run.store fun s' =>
              body.den setting.ctx (i, s') (p.world st.world)
                (Kont.loop vars head.returns head.world)⟩ := by
      refine @Loop.Agrees.mk _ _ _ head.ty.counter (retCode head.returns result).data _ _ _ _ ?_ ?_ ?_
        ⟨?_, (Carried.world_mk _ (.inr rfl)).symm⟩
      · simp [hst, Atom.evalScalar_erase, counter_toNat]
      · simp [hst, Atom.evalScalar_erase, counter_toNat]
      · -- an iteration of the body: its outcome is a step with the state it leaves
        intro x p st' _ _ hold step hstep
        have hw' : p.world st.world = st'.world := hold.2.symm
        simp only [named, Vars.unpick_eq, hw'] at hstep
        obtain ⟨out, he, hw, s2, hc2, hf2, ht⟩ :=
          ih hokb ⟨(x, _), Kont.loop vars head.returns head.world, step⟩
          (st'.push (.scalar head.ty (@Scalar.toNat _ head.ty.counter.toScalar x)))
          (by simp [State.push, Store.cells, hold.1, Vars.frame, scalar_val, counter_toNat]) hstep
        have hcells : (vars.frame head.world run.store st.world).cellsOf
            (Carried.mk out.state.world (Tuple.ofStore (vars.pick s2.2))) = s2.2.cells := by
          simp only [Vars.frame, Carried.val_mk]
          exact vars.restore_tuple hcov fun i hi hk => by
            have := hf2 (i + 1) hk
            simp only [Store.cells, List.getElem?_cons_succ] at this
            rw [this, vars.restore_other hi]
        have hpop : out.pop.state.cells = s2.2.cells := by
          simp [Outcome.pop, State.pop, hc2, Store.cells]
        have hworld : out.pop.state.world = (vars.frame head.world run.store st.world).worldOf
            (Carried.mk out.state.world (Tuple.ofStore (vars.pick s2.2))) := by
          refine (Carried.world_mk _ ?_).symm
          rcases Bool.eq_false_or_eq_true head.world with hwd | hwd
          · exact .inl hwd
          · exact .inr ((hw (hworld ▸ hwd)).trans (hw'.symm.trans (kept hwd p)))
        dsimp only
        rw [he, Option.map_some]
        obtain ⟨sig, stE⟩ := out
        cases sig <;> simp only [Kont.Takes, Kont.loop] at ht
        · obtain ⟨_, _, hk⟩ := ht
          obtain rfl := Option.some.inj hk
          exact ⟨hpop.trans hcells.symm, hworld⟩
        · obtain rfl := Option.some.inj ht
          exact ⟨hpop.trans hcells.symm, hworld⟩
        · obtain rfl := Option.some.inj ht
          exact ⟨hpop.trans hcells.symm, hworld⟩
        · obtain ⟨_, rfl, hk⟩ := ht
          obtain ⟨y, rfl, hy⟩ := retStep_some hk
          exact ⟨hy.symm, hpop.trans hcells.symm, hworld⟩
      · simp only [Vars.frame, Carried.val_mk, Tuple.toStore_ofStore,
          vars.restore_pick run.store fun _ _ => rfl, hst]
    have exit := @Loop.eval_agrees _ _ _ head.ty.counter (retCode head.returns result).data _ _ _ _ _
      agrees hrun
    -- after the loop, the store holds the carried variables it ended with
    have frameAfter : ∀ i, (Exp.loop head vars body).keeps i = true →
        (vars.restore (Tuple.toStore p.val) run.store).cells[i]? = run.store.cells[i]? := fun i hi =>
      vars.restore_other
        (by have hk := (Bool.and_eq_true _ _ |>.mp (hi : (body.keeps (i + 1) && !vars.idxs.contains i) = true)).2
            simpa using hk) _ _
    cases ret? with
    | none =>
      obtain ⟨stE, he, hold⟩ := exit
      have hwE : p.world st.world = stE.world := hold.2.symm
      rw [hwE, afterLoop_none] at hafter
      exact ⟨_, he, fun hfx => hwE.symm.trans (kept (hworld.trans hfx) p), _, hold.1, frameAfter,
        (), rfl, hafter⟩
    | some v =>
      obtain ⟨stE, he, hold⟩ := exit
      have hwE : p.world st.world = stE.world := hold.2.symm
      rw [hwE] at hafter
      obtain ⟨x, hx, hk⟩ := afterLoop_some hafter
      exact ⟨_, he, fun hfx => hwE.symm.trans (kept (hworld.trans hfx) p), _, hold.1, frameAfter,
        x, hx, hk⟩

/-! ## Functions -/

theorem Store.revOnto_cells : ∀ {as bs : List Code} (a : Store as) (b : Store bs),
    (Store.revOnto a b).cells = a.cells.reverseAux b.cells
  | [], _, _, _ => rfl
  | _ :: _, _, a, b => Store.revOnto_cells (bs := _ :: _) a.2 (a.1, b)

theorem Store.unrevK_revOnto {T : Type} : ∀ (as : List Code) {bs : List Code} (a : Store as)
    (b : Store bs) (k : Store as → Store bs → T), Store.unrevK as (Store.revOnto a b) k = k a b
  | [], _, _, _, _ => rfl
  | _ :: as, _, a, b, _ => Store.unrevK_revOnto as (bs := _ :: _) a.2 (a.1, b) _

theorem Store.revOnto_surj : ∀ (as : List Code) {bs : List Code} (s : Store (as.reverseAux bs)),
    ∃ (a : Store as) (b : Store bs), s = Store.revOnto a b
  | [], _, s => ⟨(), s, rfl⟩
  | c :: as, bs, s => by
    obtain ⟨a, b, rfl⟩ := Store.revOnto_surj as (bs := c :: bs) s
    exact ⟨(b.1, a), b.2, rfl⟩

/-- Core lays out the arguments of a call as the cells and the targets of the parameters, when the
target cells start with the encodings of the values passed. -/
theorem entryCells_params : ∀ (ps : List Param) (xs : Store (Param.codes ps)) (next : Nat),
    Param.wf ps = true → Param.Enters ps xs → Core.entryCells (ps.map Param.ty) xs.cells next =
      some ⟨(Param.cellsOf ps next xs).cells, (Param.targetsOf ps xs).cells⟩
  | [], _, _, _, _ => rfl
  | .val c :: ps, xs, next, wf, enters => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true, Param.byValueOk, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    have later := entryCells_params ps xs.2 next wf.2 enters
    have hcells : xs.cells = c.val xs.1 :: Store.cells (codes := Param.codes ps) xs.2 := rfl
    rw [hcells]
    simp only [List.map_cons, Param.ty]
    cases hc : c.ty <;> simp_all [Core.entryCells, Core.Ty.isByRef, Param.cellsOf, Param.targetsOf,
      Store.cells, Param.codes, Param.code, Param.cellCodes] <;> rfl
  | .ref e c inner enter :: ps, xs, next, wf, enters => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    have later := entryCells_params ps xs.2 (next + 1) wf.2 enters.2
    have hcells : xs.cells = c.val xs.1 :: Store.cells (codes := Param.codes ps) xs.2 := rfl
    rw [hcells]
    simp [Param.ty, Core.entryCells, later, Param.cellsOf, Param.targetsOf, Store.cells, enters.1,
      Code.ref, Param.code, Param.cellCodes, Param.targetCodes, Code.val] <;> rfl
  | .slice e elem inner enter :: ps, xs, next, wf, enters => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    have later := entryCells_params ps xs.2 (next + 1) wf.2 enters.2
    have hcells : xs.cells = .agg (xs.1.toList.map elem.val) ::
        Store.cells (codes := Param.codes ps) xs.2 := rfl
    have ht : (Param.targetsOf (.slice e elem inner enter :: ps) xs).cells =
        .agg (xs.1.toList.map elem.val) :: (Param.targetsOf ps xs.2).cells :=
      congrArg (· :: _) enters.1
    rw [hcells, ht]
    simp [Param.ty, Core.entryCells, later, Param.cellsOf, Store.cells, Code.span, Param.cellCodes,
      Code.val]
    rfl

/-- Core reads the final values of the exclusive reference and slice parameters from the target
cells. -/
theorem finalValues_params (st : State) : ∀ (ps : List Param) (next : Nat)
    (t : Store (Param.targetCodes ps)), Param.wf ps = true →
    (∀ j, j < t.cells.length → st.cellAt (next + j) = t.cells[j]?) →
    Core.finalValues st (ps.map Param.ty) next = some (Param.finalsOf ps t).cells
  | [], _, _, _, _ => rfl
  | .val c :: ps, next, t, wf, ht => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true, Param.byValueOk, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    simp only [List.map_cons, Param.ty, Core.finalValues, wf.1]
    exact finalValues_params st ps next t wf.2 ht
  | p@(.ref e c inner _) :: ps, next, t, wf, ht | p@(.slice e c inner _) :: ps, next, t, wf, ht => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    have hcells : t.cells = inner.val t.1 :: Store.cells (codes := Param.targetCodes ps) t.2 := rfl
    rw [hcells] at ht
    have later := finalValues_params st ps (next + 1) t.2 wf.2 fun j hj => by
      rw [show next + 1 + j = next + (j + 1) by omega]
      exact ht (j + 1) (by simp; omega)
    have h0 := ht 0 (by simp)
    cases e
    all_goals simp only [List.map_cons, Param.ty, Core.finalValues, Core.Ty.isByRef,
      Core.Ty.isExclusive, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] at h0 ⊢
    all_goals first
      | exact later
      | (simp only [h0, later, List.getElem?_cons_zero]; rfl)

/-- In cells that hold the cells `P` over the targets `T`, both last innermost, the level of each
target is its position in `T`. -/
theorem cellAt_targets {st : State} {P T : List Val}
    (h : st.cells = P.reverseAux (T.reverseAux [])) : ∀ j, j < T.length → st.cellAt j = T[j]? := by
  intro j hj
  simp only [State.cellAt, h, List.reverseAux_eq, List.append_nil, List.length_append,
    List.length_reverse]
  rw [ite_eq_left (by omega), List.getElem?_append_right (by simp; omega),
    List.getElem?_reverse (by simp; omega)]
  congr 1
  simp only [List.length_reverse]
  omega

/-- A function of the normal form agrees with a meaning when its body does on every store of its
arguments: `Fun.collect` takes the arguments one by one, as `Agree` does. -/
theorem Fun.collect_agree {m : Core.FnMeaning} {T : Type} {read : T → World → Core.CallResult} :
    ∀ (cs : List Code) (body : World → Store cs → Option T) (vals : List Val),
      (∀ (xs : Store cs) (world : World), (body world xs).isSome = true →
        m (vals ++ xs.cells) world = (body world xs).map fun x => read x world) →
      Agree m read cs (fun w => Fun.collect cs (body w)) vals
  | [], body, vals, agree => fun world some => by
    simpa [Store.cells, Fun.collect] using agree () world (by simpa [Fun.collect] using some)
  | c :: cs, body, vals, agree => fun x =>
    Fun.collect_agree cs (fun w xs => body w (x, xs)) (vals ++ [c.val x]) fun xs world some => by
      simpa [Store.cells] using agree (x, xs) world some

/-- A callee seen through conversions agrees with a meaning when the callee does at the arguments
the conversions give, those arguments encode as the arguments of the view do, and what the view
gives back encodes as what the callee gave back. -/
theorem Fun.via_agree {m : Core.FnMeaning} {cs : List Code} {T Y : Type} {R : Y → Type}
    {read : T → World → Core.CallResult} (pre : Store cs → (Y → Option T) → Option T)
    (call : (y : Y) → Option (R y))
    (post : (y : Y) → R y → Option T) (enc : Y → List Val)
    (readR : (y : Y) → R y → World → Core.CallResult)
    (hcall : ∀ y world, (call y).isSome = true →
      m (enc y) world = (call y).map fun r => readR y r world)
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
kernel's evaluation. -/
structure Erases {callees : List Callee} {result : Code} (fn : Core.Fn) (params : List Param)
    (body : Exp callees result (entryScope params) result) : Prop where
  /-- the Core body is the erasure -/
  erasure : fn.body = body.erase
  /-- the Core parameters are the parameters' types -/
  sig : fn.sig.params = params.map Param.ty
  /-- every parameter passed by value has a type Core passes by value -/
  wf : Param.wf params = true
  /-- every join covers its branches' assignments -/
  joins : body.ok = true

/-- Where the denotation of a function's body gives an answer, on the store the arguments `xs`
lay out and a world, the Core meaning of the function gives back the encoding of a value `x`, final
values `fs` and a world that `finish` takes, with `x` and `fs`, to the answer, and that is the world
before the call when the body does not call the world. -/
theorem Exp.call_body {callees : List Callee} {result : Code} (setting : Setting callees)
    {params : List Param} {body : Exp callees result (entryScope params) result} {fn : Core.Fn}
    (erases : Erases fn params body) {T : Type}
    {finish : result.lean → Store (Param.finals params) → World → T}
    (xs : Store (Param.codes params)) (enters : Param.Enters params xs) (world : World)
    {answer : T}
    (h : body.den setting.ctx (entryStore params xs) world
      (Kont.body result _ fun x s w => exitK params s fun fs => finish x fs w) = some answer) :
    ∃ (x : result.lean) (fs : Store (Param.finals params)) (after : World),
      Core.Fn.meaning setting.ctx fn xs.cells world = some ⟨result.val x, fs.cells, after⟩ ∧
      (body.fx = false → after = world) ∧ finish x fs after = answer := by
  have hstart : (entryStore params xs).cells =
      (Param.cellsOf params 0 xs).cells.reverse ++ (Param.targetsOf params xs).cells.reverse := by
    have := Store.revOnto_cells (Param.cellsOf params 0 xs)
      (Store.revOnto (bs := []) (Param.targetsOf params xs) ())
    rw [Store.revOnto_cells (bs := []) (Param.targetsOf params xs) ()] at this
    exact this.trans (by simp [List.reverseAux_eq, Store.cells])
  obtain ⟨out, heval, hw, s', hcells, _, ht⟩ := body.sound setting erases.joins
    ⟨entryStore params xs, _, answer⟩ ⟨_, world, 0⟩ hstart.symm h
  obtain ⟨P, R, rfl⟩ := Store.revOnto_surj _ s'
  obtain ⟨Tg, U, rfl⟩ := Store.revOnto_surj _ R
  have hfin := finalValues_params out.state params 0 Tg erases.wf fun j hj => by
    rw [Nat.zero_add]
    exact cellAt_targets (P := P.cells)
      (hcells.trans ((Store.revOnto_cells P _).trans (by rw [Store.revOnto_cells]; rfl))) j hj
  simp only [Core.Fn.meaning, erases.sig, entryCells_params params xs 0 erases.wf enters,
    erases.erasure, heval, hfin]
  cases hsig : out.signal <;> rw [hsig] at ht <;> simp only [Kont.Takes] at ht
  all_goals first
    | (obtain ⟨x, rfl, hx⟩ := ht
       simp only [exitK, Store.unrevK_revOnto] at hx
       exact ⟨x, _, _, by simp [Core.Signal.result], hw, Option.some.inj hx⟩)
    | cases ht

/-- The Core meaning of a function without effects whose body is the erasure of a typed term agrees
with the normal form the term denotes at the arguments `xs`, in every setting whose callees agree
with theirs: where the normal form gives a result, the meaning gives its encoding. This is
`f.Agrees` of the function at its parameters, so `f.denote_eq` is this theorem at the function's
typed term. -/
theorem Exp.agrees {callees : List Callee} {result : Code} (setting : Setting callees)
    {params : List Param} {body : Exp callees result (entryScope params) result} {fn : Core.Fn}
    (erases : Erases fn params body) (pure : body.fx = false) (xs : Store (Param.codes params))
    (enters : Param.Enters params xs) (world : World)
    (some : (normalForm setting.ctx world params body xs).isSome = true) :
    Core.Fn.meaning setting.ctx fn xs.cells world =
      (normalForm setting.ctx world params body xs).map fun o => outRead result params o world := by
  obtain ⟨answer, hans⟩ := Option.isSome_iff_exists.mp some
  unfold normalForm at hans ⊢
  obtain ⟨x, fs, after, hm, hw, rfl⟩ :=
    Exp.call_body setting erases
      (finish := fun x fs _ => Tuple.ofStore (cs := result :: Param.finals params) (x, fs)) xs enters
      world hans
  rw [hans, hm, hw pure]
  have ht := Tuple.toStore_ofStore (cs := result :: Param.finals params) (x, fs)
  simp [outRead, Out.result, Out.finals, ht]

/-- The Core meaning of an effectful function whose body is the erasure of a typed term agrees
with the normal form the term denotes at the arguments `xs`, in every setting whose callees without
effects agree with theirs. This is `f.Agrees` of the function at the setting's context. -/
theorem Exp.agreesFx {callees : List Callee} {result : Code} (setting : Setting callees)
    {params : List Param} {body : Exp callees result (entryScope params) result} {fn : Core.Fn}
    (erases : Erases fn params body) (xs : Store (Param.codes params))
    (enters : Param.Enters params xs) (world : World)
    (some : (normalFormFx params body setting.ctx world xs).isSome = true) :
    Core.Fn.meaning setting.ctx fn xs.cells world =
      (normalFormFx params body setting.ctx world xs).map fun o => fxRead result params o world := by
  obtain ⟨answer, hans⟩ := Option.isSome_iff_exists.mp some
  unfold normalFormFx at hans ⊢
  obtain ⟨x, fs, after, hm, -, rfl⟩ := Exp.call_body setting erases
    (finish := fun x fs w => OutFx.mk (cs := result :: Param.finals params) (x, fs) w) xs enters
    world hans
  rw [hans, hm]
  have hs := OutFx.store_mk (cs := result :: Param.finals params) (x, fs) after
  have hw := OutFx.world_mk (cs := result :: Param.finals params) (x, fs) after
  simp [fxRead, hs, hw]

end Millipede.Typed
