module

public import Millipede.Translate.SoundScalar

/-!
# The soundness of the typed denotation

`Exp.sound` says that where the denotation of a typed term gives a result, the Core meaning of the
term's erasure gives its encoding. It is proved once, by induction on typed terms, for every
environment in which each function the term calls agrees with its normal form, which is all a
call reads of a callee. `Exp.den_fits` proves orthogonally, by a continuation invariant over
`Exp.den`, that when the store, callees and context fit a target width, every value produced by
the denotation fits that width.

`Exp.agrees` and `Exp.agreesFx` lift `Exp.sound` to whole functions, and `Exp.agrees_fits` and
`Exp.agreesFx_fits` pair them with `Exp.den_fits`. `mp def` proves `f.denote_eq` as `Exp.agrees`
at the function's typed term, with the equations of `f.core` and of `f` checked by the kernel.
-/

namespace Millipede.Typed

open Millipede.Core (Val State Outcome Signal Ctx Width BinOp CheckedOp UnOp)

/-! ## Values and stores -/

private theorem scalar_val (s : Core.Scalar) (x : s.code.lean) :
    s.code.val x = .scalar s (s.nat x) := by
  cases s <;> rfl

private theorem Store.length_cells :
    {codes : List Code} → (s : Store codes) → s.cells.length = codes.length
  | [], _ => rfl
  | _ :: _, s => by simp [Store.cells, Store.length_cells s.2]

private theorem Var.idx_lt {scope : List Code} {c : Code} (v : Var scope c) :
    v.idx < scope.length := by
  induction v <;> simp [Var.idx, *]

private theorem Var.getElem_cells {scope : List Code} {c : Code} (v : Var scope c)
    (s : Store scope) : s.cells[v.idx]? = some (c.val (v.get s)) := by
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
      UInt8.toNat_ofNat, UInt32.toNat_ofNat, Nat.mod_eq_of_lt]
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

private theorem ite_throw_eq_some {α : Type} {P : Prop} [Decidable P] {v a : α}
    (h : (if P then (pure v : Option α) else throw ()) = some a) : P ∧ v = a := by
  split at h <;> simp_all [pure, throw, throwThe, MonadExceptOf.throw]

private theorem bind_ite_throw {α A : Type} {P : Prop} [Decidable P] {v : α} {k : α → Option A}
    {r : A} (h : bind (if P then (pure v : Option α) else throw ()) k = some r) :
    P ∧ k v = some r := by
  obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨hp, rfl⟩ := ite_throw_eq_some hx
  exact ⟨hp, hk⟩

private theorem bind_dite_throw {α A : Type} {P : Prop} [Decidable P] {v : P → α}
    {k : α → Option A} {r : A}
    (h : bind (if h : P then (pure (v h) : Option α) else throw ()) k = some r) :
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

private theorem binK_some {A : Type} {op : BinOp} {s : Core.Scalar} {a b : s.code.lean}
    {k : (binResult op s).code.lean → Option A} {r : A} (width : Width)
    (h : binK op s a b k = some r) :
    ∃ x,
      op.apply width s (s.nat a) (s.nat b) = some ((binResult op s).code.val x) ∧ k x = some r := by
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
        obtain ⟨_, rfl⟩ := ite_throw_eq_some hx)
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
    exact ⟨.ok _, by
      simp only [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size, Core.Scalar.nat,
        Code.val, Data.toVal, id] at h32 ⊢; simp [h32], hk⟩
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
  case toUsize.u64.isTrue h =>
    have := pow32_le width; simp [show UInt64.toNat a ≤ 2 ^ width.bits - 1 by omega]
  case toUsize.u8 =>
    have := pow32_le width; have : UInt8.toNat a < 256 := UInt8.toNat_lt_size a
    simp [show UInt8.toNat a ≤ 2 ^ width.bits - 1 by omega]

/-! ## Places -/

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
      | some w => simp only [Option.bind_some]; cases w.set [k] new <;> rfl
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
    | some w => simp only [Option.bind_some]; cases w.set [k] v <;> simp [State.set, hcell]
  · rfl

private theorem var_at_cells {scope : List Code} {c : Code} (v : Var scope c) {s : Store scope}
    {st : State} (hst : st.cells = s.cells) :
    v.idx < st.cells.length ∧
      st.get ⟨st.cells.length - 1 - v.idx, []⟩ = some (c.val (v.get s)) := by
  have hlt : v.idx < st.cells.length := by rw [hst, Store.length_cells]; exact v.idx_lt
  exact ⟨hlt, by rw [get_var st hlt, hst, Var.getElem_cells]⟩

/-- The place a reference parameter names resolves to the path of its target cell. -/
private theorem resolve_deref (width : Width) {scope : List Code} {c : Code} {exclusive : Bool}
    {level : Nat} (ref : Var scope (Code.ref exclusive level c)) (target : Var scope c)
    (located : (target.idx + level + 1 == scope.length) = true) {s : Store scope} {st : State}
    (hst : st.cells = s.cells) :
    (Core.Place.deref (.var ref.idx)).resolve width st =
      some ⟨scope.length - 1 - target.idx, []⟩ := by
  obtain ⟨hlt, hget⟩ := var_at_cells ref hst
  have hvar := resolve_var width st hlt
  simp only [Core.Place.resolve] at hvar ⊢; simp only [hvar]; rw [hget]
  simp only [beq_iff_eq] at located
  show some (⟨level, []⟩ : Core.Path) = _
  congr 2; omega

private theorem shiftPlace_zero : ∀ p : Core.Place, shiftPlace 0 p = p
  | .var _ => rfl
  | .field base _ => by rw [shiftPlace, shiftPlace_zero base]
  | .index base a => by cases a <;> simp [shiftPlace, shiftAtom, shiftPlace_zero base]
  | .deref base => by rw [shiftPlace, shiftPlace_zero base]

private theorem resolve_cells (width : Width) {st st' : State} (h : st.cells = st'.cells) :
    ∀ p : Core.Place, p.resolve width st = p.resolve width st'
  | .var _ => by simp [Core.Place.resolve, h]
  | .field base _ => by simp [Core.Place.resolve, resolve_cells width h base]
  | .index base _ | .deref base => by
    simp [Core.Place.resolve, resolve_cells width h base, State.get, State.cellAt, h]

/-- A place without an element resolves to its static path in a state that holds a store of its
scope under more cells innermost, read under as many more binders. -/
private theorem Place.resolve_static (width : Width) {scope : List Code} {c : Code}
    (p : Place scope c) (hp : p.static = true) {s : Store scope} {st : State} {pre : List Val}
    (hst : st.cells = pre ++ s.cells) :
    (shiftPlace pre.length p.erase).resolve width st = some p.staticPath := by
  have hlen : st.cells.length = pre.length + scope.length := by simp [hst, Store.length_cells]
  induction p with
  | var _ v =>
    have := v.idx_lt
    simp only [Place.erase, shiftPlace, Core.Place.resolve, hlen, Place.staticPath]
    split <;> simp_all <;> omega
  | field _ _ ih =>
    simp_all [Place.erase, shiftPlace, Core.Place.resolve, Place.static, Place.staticPath]
  | elem | span => simp [Place.static] at hp
  | @deref _ _ level _ ref target located =>
    have := ref.idx_lt; have hi : ref.idx + pre.length < st.cells.length := by omega
    have hg :
        st.get ⟨st.cells.length - 1 - (ref.idx + pre.length), []⟩ = some (.ref ⟨level, []⟩) := by
      rw [get_var st hi, hst, List.getElem?_append_right (by omega), Nat.add_sub_cancel,
        Var.getElem_cells]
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

private theorem arr_val_get {c : Code} {n : Nat} (a : Vector c.lean n) (i : usize) (h : i < n) :
    ((Code.arr c n).val a).get [i] = some (c.val a[i]) := by
  change (Val.agg (a.toList.map c.val)).get [i] = _
  simp [Core.Val.get, arr_getElem? a i h]

private theorem arr_val_set {c : Code} {n : Nat} (a : Vector c.lean n) (i : usize) (y : c.lean)
    (h : i < n) :
    ((Code.arr c n).val a).set [i] (c.val y) = some ((Code.arr c n).val (a.set i y h)) := by
  change (Val.agg (a.toList.map c.val)).set [i] (c.val y) =
    some (.agg ((a.set i y h).toList.map c.val))
  simp [Core.Val.set, arr_getElem? a i h, Vector.toList_set, ← List.map_set]

private theorem Fields.get_val {c d : Code} (fs : Fields c d) (x : c.lean) {st : State}
    {path : Core.Path} (hg : st.get path = some (c.val x)) :
    st.get { path with sel := path.sel ++ fs.sel } = some (d.val (fs.get x)) := by
  induction fs generalizing path with
  | nil => simpa [sel, get] using hg
  | cons base f ih =>
    rw [sel, get, ← List.append_assoc,
      State.get_snoc st { path with sel := path.sel ++ base.sel } f.idx, ih hg, Option.bind_some,
      f.get_val]

private theorem Fields.setK_val {c d : Code} (fs : Fields c d) (x : c.lean) (y : d.lean)
    {st : State} {path : Core.Path} (hg : st.get path = some (c.val x)) {A : Type}
    (k : c.lean → Option A) {a : A} (h : fs.setK x y k = some a) :
    ∃ z, st.set { path with sel := path.sel ++ fs.sel } (d.val y) = st.set path (c.val z) ∧
      k z = some a := by
  induction fs generalizing A with
  | nil => exact ⟨y, by simp [sel], h⟩
  | cons base f ih =>
    obtain ⟨w, hw, hk⟩ := f.setK_val (base.get x) y _ h
    obtain ⟨z, hz, hk'⟩ := ih w k hk
    refine ⟨z, ?_, hk'⟩
    rw [sel, ← List.append_assoc, State.set_snoc st { path with sel := path.sel ++ base.sel } f.idx,
      base.get_val x hg]
    simp only [Option.bind_some, hw, hz]

/-- A chain of fields below a cell variable reads that cell's part at `path`. -/
private theorem Fields.span_at {scope : List Code} {root d : Code} {path : Core.Path}
    (base : Var scope root) (fs : Fields root d)
    (located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) :
    st.get path = some (d.val (fs.get (base.get s))) := by
  have hlen : st.cells.length = scope.length := by rw [hst, Store.length_cells]
  have hlt : base.idx < st.cells.length := hlen ▸ base.idx_lt
  simp only [Bool.and_eq_true, beq_iff_eq] at located
  have hbase : st.get ⟨path.root, []⟩ = some (root.val (base.get s)) := by
    rw [show path.root = st.cells.length - 1 - base.idx by omega, get_var st hlt, hst,
      Var.getElem_cells]
  have hfs := fs.get_val (base.get s) hbase
  cases path; simpa [located.2] using hfs

private theorem set_var_at {scope : List Code} {c : Code} (v : Var scope c) {s : Store scope}
    {st : State} (hst : st.cells = s.cells) (y : c.lean) :
    st.set ⟨scope.length - 1 - v.idx, []⟩ (c.val y) =
      some { st with cells := (v.set s y).cells } := by
  have hlen : st.cells.length = scope.length := by rw [hst, Store.length_cells]
  rw [← hlen, set_var _ (hlen ▸ v.idx_lt), hst, Var.set_cells]

private theorem Fields.setK_span_at {scope : List Code} {root d : Code} {path : Core.Path}
    (base : Var scope root) (fs : Fields root d)
    (located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) (y : d.lean) {A : Type}
    (k : root.lean → Option A) {a : A} (h : fs.setK (base.get s) y k = some a) :
    ∃ z, st.set path (d.val y) = some { st with cells := (base.set s z).cells } ∧ k z = some a := by
  have hlen : st.cells.length = scope.length := by rw [hst, Store.length_cells]
  simp only [Bool.and_eq_true, beq_iff_eq] at located
  have hroot : path.root = scope.length - 1 - base.idx := by omega
  have hbase : st.get ⟨path.root, []⟩ = some (root.val (base.get s)) := by
    rw [hroot, ← hlen, get_var st (hlen ▸ base.idx_lt), hst, Var.getElem_cells]
  obtain ⟨z, hz, hk⟩ := fs.setK_val (base.get s) y hbase k h
  refine ⟨z, ?_, hk⟩
  have hset := set_var_at base hst z; rw [← hroot] at hset
  cases path; simpa [located.2, hset] using hz

private theorem resolve_var_at (width : Width) {scope : List Code} {c : Code} (v : Var scope c)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) :
    (Core.Place.var v.idx).resolve width st = some ⟨scope.length - 1 - v.idx, []⟩ ∧
      st.get ⟨scope.length - 1 - v.idx, []⟩ = some (c.val (v.get s)) := by
  obtain ⟨hlt, hg⟩ := var_at_cells v hst
  have hlen : st.cells.length = scope.length := by rw [hst, Store.length_cells]
  exact ⟨by simpa [hlen] using resolve_var width st hlt, by simpa [hlen] using hg⟩

private theorem resolve_elem_at (width : Width) {scope : List Code} {c : Code} {n : Nat}
    {base : Core.Place} {i : Atom scope (Core.Scalar.code .usize)} {s : Store scope}
    {st : State} (hst : st.cells = s.cells) {path : Core.Path} {arr : Arr c.lean n}
    (hr : base.resolve width st = some path) (hg : st.get path = some ((Code.arr c n).val arr))
    {idx : Nat} (hi : i.den s = idx) (hlt : idx < n) :
    (Core.Place.index base i.erase).resolve width st = some { path with sel := path.sel ++ [idx] } ∧
      st.get { path with sel := path.sel ++ [idx] } = some (c.val arr[idx]) := by
  have hie := hst ▸ i.evalScalar_erase width s; rw [hi] at hie
  have hlen : arr.toList.length = n := Vector.length_toList
  have hg' : st.get path = some (.agg (arr.toList.map c.val)) := hg.trans (congrArg some (arr_val arr))
  exact ⟨by simp [Core.Place.resolve, hr, hie, hg', Core.Scalar.nat, hlen, hlt],
    by simp [State.get_snoc, hg', Core.Val.get, arr_getElem? arr idx hlt]⟩

private theorem resolve_span_idx (width : Width) {scope : List Code} {c : Code} {e : Bool}
    {path : Core.Path} (sv : Var scope (Code.span e path c))
    {i : Atom scope (Core.Scalar.code .usize)} {s : Store scope} {st : State}
    (hst : st.cells = s.cells) {sp : Span} {idx : Nat} (hsp : sv.get s = sp) (hi : i.den s = idx)
    (h1 : idx < sp.len) :
    (Core.Place.index (.var sv.idx) i.erase).resolve width st =
      some { path with sel := path.sel ++ [sp.start + idx] } := by
  obtain ⟨hr, hg⟩ := resolve_var_at width sv hst; rw [hsp] at hg
  have hg' := hg.trans (congrArg some (span_val sp))
  have hie := hst ▸ i.evalScalar_erase width s; rw [hi] at hie
  rw [Core.Place.resolve, hr, hie]; simp [hg', Core.Scalar.nat, h1]

private theorem get_span_at {scope : List Code} {c root : Code} {path : Core.Path} {n : Nat}
    (base : Var scope root) (fs : Fields root (Code.arr c n))
    (located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) {k : Nat} (h2 : k < n) :
    st.get { path with sel := path.sel ++ [k] } =
      some (c.val (Vector.get (fs.get (base.get s)) ⟨k, h2⟩)) := by
  rw [State.get_snoc, Fields.span_at base fs located hst, Option.bind_some]; exact arr_val_get _ _ h2

/-- Every dynamic index of a place is in bounds of its array or slice in `s`. -/
private def Place.InBounds {scope : List Code} (s : Store scope) : {c : Code} → Place scope c → Prop
  | _, .var _ _ | _, .deref .. => True
  | _, .field base _ => base.InBounds s
  | _, .elem (n := n) base i => base.InBounds s ∧ i.den s < n
  | _, .span (n := n) _ sv _ _ _ i => i.den s < (sv.get s).len ∧ (sv.get s).start + i.den s < n

/-- Where a place's value, passed to `k`, gives an answer, Core resolves the place to `p.path s`,
which holds the value's encoding, and all dynamic indices in `p` are in bounds in `s`. -/
private theorem Place.getK_sound (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) :
    ∀ {A : Type} {k : c.lean → Option A} {a : A},
      p.getK s k = some a →
        ∃ x, p.erase.resolve width st = some (p.path s) ∧
          st.get (p.path s) = some (c.val x) ∧ p.InBounds s ∧ k x = some a := by
  induction p with
  | var _ v =>
    intro _ _ _ h; obtain ⟨hr, hg⟩ := resolve_var_at width v hst; exact ⟨v.get s, hr, hg, trivial, h⟩
  | field _ f ih =>
    intro _ _ _ h; obtain ⟨x, hr, hg, hb, hk⟩ := ih h
    exact ⟨f.get x, by simp [Place.erase, Place.path, Core.Place.resolve, hr],
      by simp [Place.path, State.get_snoc, hg, f.get_val], hb, hk⟩
  | elem _ i ih =>
    intro _ _ _ h; obtain ⟨arr, hr, hg, hb, hk⟩ := ih h
    obtain ⟨hlt, hk⟩ := bind_dite_throw (by simpa only [Op.idx] using hk)
    obtain ⟨hr', hg'⟩ := resolve_elem_at width hst hr hg rfl hlt
    exact ⟨_, hr', hg', ⟨hb, hlt⟩, hk⟩
  | deref _ ref target located =>
    intro _ _ _ h
    exact ⟨target.get s, resolve_deref width ref target located hst,
      (resolve_var_at width target hst).2, trivial, h⟩
  | span _ sv base fs located i =>
    intro _ _ _ h
    obtain ⟨hi, hin, hk⟩ := bind_guard_dite (by simpa only [Place.getK, Op.spanIdx, Op.idx] using h)
    exact ⟨_, resolve_span_idx width sv hst rfl rfl hi, get_span_at base fs located hst hin,
      ⟨hi, hin⟩, hk⟩

private theorem var_val_eq_of_frame {scope : List Code} {c : Code} (v : Var scope c) {r : Nat}
    {s s1 : Store scope} (hne : v.idx ≠ r) (hframe : ∀ j ≠ r, s1.cells[j]? = s.cells[j]?) :
    c.val (v.get s1) = c.val (v.get s) := by
  have h1 := Var.getElem_cells v s1; rw [hframe v.idx hne] at h1
  exact Option.some.inj (h1.symm.trans (Var.getElem_cells v s))

private theorem atom_usize_eq_of_frame {scope : List Code}
    (i : Atom scope (Core.Scalar.code .usize)) (r : Nat) {s s1 : Store scope}
    (hidx : ∀ v, Place.atomVarIdx? i = some v → v ≠ r)
    (hframe : ∀ j ≠ r, s1.cells[j]? = s.cells[j]?) : i.den s1 = i.den s :=
  have go : ∀ {c : Code} (a : Atom scope c), (∀ x y : c.lean, c.val x = c.val y → x = y) →
      (∀ v, Place.atomVarIdx? a = some v → v ≠ r) → a.den s1 = a.den s
    | _, .var v, hval, hi => hval _ _ (var_val_eq_of_frame v (hi v.idx rfl) hframe)
    | _, .lit _ _ _, _, _ | _, .unit, _, _ => rfl
  go i (fun _ _ h => (Core.Val.scalar.inj h).2) hidx

private theorem span_var_eq_of_frame {scope : List Code} {e : Bool} {path : Core.Path} {c : Code}
    (sv : Var scope (Code.span e path c)) (r : Nat) {s s1 : Store scope}
    (hne : sv.idx ≠ r) (hframe : ∀ j ≠ r, s1.cells[j]? = s.cells[j]?) :
    sv.get s1 = sv.get s := by
  have heq := var_val_eq_of_frame sv hne hframe
  simp only [span_val] at heq
  cases h1 : sv.get s1; cases h0 : sv.get s; rw [h1, h0] at heq
  simp only [Core.Val.slice.injEq] at heq; cases heq.2.1; cases heq.2.2; rfl

/-- A place whose dynamic indices are in bounds in `s` and whose index variables are untouched by
an update to cell `r` still resolves to `p.path s` in `st1`. -/
private theorem Place.resolve_of_frame {width : Width} {scope : List Code} {c : Code}
    (p : Place scope c) (r : Nat) {s s1 : Store scope} {st1 : State} (hst1 : st1.cells = s1.cells)
    (hb : p.InBounds s) (hidx : ∀ j ∈ p.indexVars, j ≠ r)
    (hframe : ∀ j ≠ r, s1.cells[j]? = s.cells[j]?) :
    ∃ x1 : c.lean, p.erase.resolve width st1 = some (p.path s) ∧
      st1.get (p.path s) = some (c.val x1) := by
  induction p with
  | var _ v => exact ⟨v.get s1, resolve_var_at width v hst1⟩
  | deref _ ref target located =>
    exact ⟨target.get s1, resolve_deref width ref target located hst1,
      (resolve_var_at width target hst1).2⟩
  | field _ f ih =>
    obtain ⟨x1, hr1, hg1⟩ := ih hb hidx
    exact ⟨f.get x1, by simp [Place.erase, Place.path, Core.Place.resolve, hr1],
      by simp [Place.path, State.get_snoc, hg1, f.get_val]⟩
  | elem _ i ih =>
    simp only [Place.indexVars, List.mem_append, Option.mem_toList] at hidx
    obtain ⟨_, hr1, hg1⟩ := ih hb.1 fun j hj => hidx j (.inr hj)
    exact ⟨_, resolve_elem_at width hst1 hr1 hg1
      (atom_usize_eq_of_frame i r (fun v hv => hidx v (.inl hv)) hframe) hb.2⟩
  | span _ sv base fs located i =>
    simp only [Place.indexVars, List.mem_cons, Option.mem_toList] at hidx
    exact ⟨_, resolve_span_idx width sv hst1
        (span_var_eq_of_frame sv r (hidx sv.idx (.inl rfl)) hframe)
        (atom_usize_eq_of_frame i r (fun v hv => hidx v (.inr hv)) hframe) hb.1,
      get_span_at base fs located hst1 hb.2⟩

/-- Where replacing a place's value by `y` in a store, and passing the store to `k`, gives an
answer, Core resolves the place to `p.path s`, and replacing the value there by the encoding of `y`
gives the cells of that store, which differs from the first only at the place's variable. -/
private theorem Place.setK_sound (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    {s : Store scope} {st : State} (hst : st.cells = s.cells) :
    ∀ {A : Type} (y : c.lean) {k : Store scope → Option A} {a : A},
      p.setK s y k = some a →
        ∃ s',
          p.erase.resolve width st = some (p.path s) ∧
            st.set (p.path s) (c.val y) = some { st with cells := s'.cells } ∧
            (∀ i, i ≠ p.root → s'.cells[i]? = s.cells[i]?) ∧ k s' = some a := by
  induction p with
  | var _ v =>
    intro _ y _ _ h
    exact ⟨v.set s y, (resolve_var_at width v hst).1, set_var_at v hst y,
      fun _ hi => Var.set_frame v s _ hi, h⟩
  | field base f ih =>
    intro _ y _ _ h
    obtain ⟨x, hr, hg, _, hk⟩ := base.getK_sound width hst h
    obtain ⟨z, hz, hk⟩ := f.setK_val x y _ hk
    obtain ⟨s', _, hset, hframe, hk'⟩ := ih z hk
    exact ⟨s', by simp [Place.erase, Place.path, Core.Place.resolve, hr],
      by simp [Place.path, State.set_snoc, hg, hz, hset], hframe, hk'⟩
  | elem base i ih =>
    intro _ y _ _ h
    obtain ⟨arr, hr, hg, _, hk⟩ := base.getK_sound width hst h
    obtain ⟨hlt, hk⟩ := bind_dite_throw (by simpa only [Op.set] using hk)
    obtain ⟨s', _, hset, hframe, hk'⟩ := ih _ hk
    exact ⟨s', (resolve_elem_at width hst hr hg rfl hlt).1,
      by rw [Place.path, State.set_snoc, hg, Option.bind_some, arr_val_set arr _ y hlt,
          Option.bind_some]; exact hset, hframe, hk'⟩
  | deref _ ref target located =>
    intro _ y _ _ h
    exact ⟨target.set s y, resolve_deref width ref target located hst, set_var_at target hst y,
      fun _ hi => Var.set_frame target s _ hi, h⟩
  | span _ sv base fs located i =>
    intro _ y _ _ h
    obtain ⟨hi, hin, hk⟩ := bind_guard_dite (by simpa only [Place.setK, Op.spanSet, Op.set] using h)
    obtain ⟨z, hz', hk'⟩ := Fields.setK_span_at base fs located hst _ _ hk
    have hsetarr := arr_val_set (fs.get (base.get s)) ((sv.get s : Span).start + i.den s) y hin
    exact ⟨base.set s z, resolve_span_idx width sv hst rfl rfl hi,
      by rw [Place.path, State.set_snoc, Fields.span_at base fs located hst, Option.bind_some,
          hsetarr, Option.bind_some, hz'],
      fun _ hj => Var.set_frame base s _ hj, hk'⟩

private theorem Atoms.mapM_eval (width : Width) {scope cs : List Code} (args : Atoms scope cs)
    (s : Store scope) :
    args.erase.mapM (Core.Atom.eval width s.cells) = some (args.store s).cells := by
  induction args <;> simp_all [Atoms.erase, Atoms.store, Store.cells, Atom.eval_erase]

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

private theorem State.get_pre {st st' : State} {pre : List Val}
    (hcells : st'.cells = pre ++ st.cells) {path : Core.Path} (h : path.root < st.cells.length) :
    st'.get path = st.get path := by
  simp only [State.get, State.cellAt_pre hcells h]

private theorem State.set_pre {st st' : State} {pre : List Val}
    (hcells : st'.cells = pre ++ st.cells) {path : Core.Path} (h : path.root < st.cells.length)
    (v : Val) :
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

private theorem State.root_lt_of_get {st : State} {path : Core.Path} {v : Val}
    (h : st.get path = some v) : path.root < st.cells.length := by
  simp only [State.get, State.cellAt] at h; split at h <;> (try split at h) <;> simp_all

private theorem State.root_lt_of_set {st st' : State} {path : Core.Path} {v : Val}
    (h : st.set path v = some st') : path.root < st.cells.length := by
  simp only [State.set, State.cellAt] at h; split at h <;> (try split at h) <;> simp_all

private theorem Param.cells_codes {p : Param} {ps : List Param}
    (xs : Store (Param.codes (p :: ps))) :
    xs.cells = p.code.val xs.1 :: Store.cells (codes := Param.codes ps) xs.2 :=
  rfl

/-! ## Calls -/

namespace Args

variable {scope : List Code} {ps : List Param}

/-- The paths of the arguments passed by reference in `s`, in order. -/
private def refPaths : {ps : List Param} → Args scope ps → Store scope → List Core.Path
  | _, .nil, _ => []
  | _, .val _ rest, s | _, .span _ _ _ _ _ rest, s => rest.refPaths s
  | _, .ref _ p rest, s => p.path s :: rest.refPaths s

private theorem refPaths_length (args : Args scope ps) (s : Store scope) :
    (args.refPaths s).length = args.refs := by
  induction args <;> simp_all [refPaths, refs]

/-- The Core values the atoms of a call give in `s`, where each reference argument holds a
reference to its path in `s`. -/
private def coreVals : {ps : List Param} → Args scope ps → Store scope → List Val
  | _, .nil, _ => []
  | _, .val (c := c) a rest, s => c.val (a.den s) :: rest.coreVals s
  | _, .ref _ p rest, s => .ref (p.path s) :: rest.coreVals s
  | _, .span (c := c) (e := e) (path := path) _ sv _ _ _ rest, s =>
    (Code.span e path c).val (sv.get s) :: rest.coreVals s

/-- Each place passed by reference resolves in `st` to its path in `s0` with in-bounds indices. -/
private def Resolves (width : Width) (st : State) (s0 : Store scope) :
    {ps : List Param} → Args scope ps → Prop
  | _, .nil => True
  | _, .val _ rest | _, .span _ _ _ _ _ rest => rest.Resolves width st s0
  | _, .ref _ p rest =>
    (p.erase.resolve width st = some (p.path s0) ∧ p.InBounds s0) ∧ rest.Resolves width st s0

/-- The values `xs` that the arguments pass in `s` from Core state `st`. -/
private def Pass (st : State) (s : Store scope) :
    {ps : List Param} → Args scope ps → Store (Param.codes ps) → Prop
  | _, .nil, _ => True
  | _, .val a rest, xs => xs.1 = a.den s ∧ rest.Pass st s xs.2
  | _, .ref (c := c) _ p rest, xs =>
    st.get (p.path s) = some (c.val xs.1) ∧ rest.Pass st s xs.2
  | _, .span (c := c) (path := path) _ sv _ _ _ rest, xs =>
    (∃ elems, st.get path = some (.agg elems) ∧
      (Code.slice c).val xs.1 = .agg ((elems.drop (sv.get s).start).take (sv.get s).len)) ∧
    rest.Pass st s xs.2

/-- Every borrow entry in `bs` is exclusive and resolves in `st` to its path in `paths`. -/
private inductive ExclBorrowsResolve (width : Width) (st : State) :
    List (Bool × Core.Ty × Core.Place) → List Core.Path → Prop
  | nil : ExclBorrowsResolve width st [] []
  | cons {ty p path bs paths} :
      p.resolve width st = some path → ExclBorrowsResolve width st bs paths →
      ExclBorrowsResolve width st ((true, ty, p) :: bs) (path :: paths)

@[simp]
private theorem static_ref {exclusive : Bool} {c : Code} {p : Place scope c} {rest : Args scope ps} :
    (Args.ref exclusive p rest).static = (p.static && rest.static) := by
  simp only [static]; cases p.static <;> rfl

private theorem isBorrow2_eq (args : Args scope ps) :
    args.isBorrow2 = (!args.static && args.countExcl2 false false) := by
  simp only [isBorrow2]; cases args.static <;> rfl

/-- Counting exclusive references determines `lent`, `refs`, `borrow2Paths`, and the resolution
of every borrow entry in `args.borrows`. -/
private theorem countExcl2_props {width : Width} {s : Store scope} {st : State} :
    ∀ {ps : List Param} (args : Args scope ps) {c1 c2 : Bool},
      args.countExcl2 c1 c2 = true →
      args.lent = (if c2 then 0 else if c1 then 1 else 2) ∧
      args.refs = (if c2 then 0 else if c1 then 1 else 2) ∧
      args.borrow2Paths s = args.refPaths s ∧
      (args.Resolves width st s → ExclBorrowsResolve width st args.borrows (args.refPaths s))
  | _, .nil, _, c2, h => by
    cases c2
    · cases h
    · exact ⟨rfl, rfl, rfl, fun _ => .nil⟩
  | _, .val _ rest, _, _, h => countExcl2_props rest h
  | _, .span b _ _ _ _ rest, _, _, h => by
    cases b
    · exact countExcl2_props rest h
    · cases h
  | _, .ref b p rest, c1, c2, h => by
    cases b <;> cases c2 <;> simp only [countExcl2] at h <;> try (cases h; done)
    cases c1 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢ <;>
      (obtain ⟨hl, hr, hbp, hfor⟩ := countExcl2_props (width := width) (s := s) (st := st) rest h
       simp only [Bool.false_eq_true, ↓reduceIte] at hl hr
       exact ⟨by simp [lent, hl], by simp [refs, hr], by simp [borrow2Paths, refPaths, hbp],
         fun hres => .cons hres.1.1 (hfor hres.2)⟩)

private theorem static_of_lent {args : Args scope ps} (h : args.lent = 0) : args.static = true := by
  induction args with
  | span e _ _ _ _ _ _ => cases e <;> simp_all [lent, static]
  | _ => simp_all [lent, static]

private def argsBasicOk (args : Args scope ps) : Bool :=
  args.lent ≤ 1 || args.static

private theorem basicOk_of_ok_not_borrow2 (args : Args scope ps) (hok : args.ok = true)
    (hnb : args.isBorrow2 = false) : argsBasicOk args = true := by
  simpa [Args.ok, argsBasicOk, hnb] using hok

private theorem ok_of_basic {args : Args scope ps} (h : argsBasicOk args = true) :
    args.ok = true := by
  simp only [Args.ok, argsBasicOk, Bool.or_eq_true] at h ⊢; exact .inl h

private theorem ok_tail_of_succ {rest : Args scope ps}
    (h : (rest.lent + 1 ≤ 1 || rest.static) = true) :
    argsBasicOk rest = true ∧ rest.static = true := by
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · have h0 : rest.lent = 0 := by have := of_decide_eq_true h; omega
    exact ⟨by simp [argsBasicOk, h0], static_of_lent h0⟩
  · exact ⟨by simp [argsBasicOk, h], h⟩

private theorem ok_ref {exclusive : Bool} {c : Code} {p : Place scope c} {rest : Args scope ps}
    (h : argsBasicOk (Args.ref exclusive p rest) = true) :
    argsBasicOk rest = true ∧ rest.static = true :=
  ok_tail_of_succ (by
    simp only [argsBasicOk, lent, static_ref, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
    exact h.imp id And.right)

private theorem ok_span {c root : Code} {e exclusive : Bool} {path : Core.Path} {n : Nat}
    {sv : Var scope (Code.span e path c)} {base : Var scope root} {fs : Fields root (Code.arr c n)}
    {located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true}
    {rest : Args scope ps} (h : argsBasicOk (Args.span exclusive sv base fs located rest) = true) :
    argsBasicOk rest = true ∧ (exclusive = true → rest.static = true) := by
  cases exclusive
  · exact ⟨h, nofun⟩
  · exact let ⟨h1, h2⟩ := ok_tail_of_succ h; ⟨h1, fun _ => h2⟩

private theorem Resolves.move {width : Width} {st st' : State} {s0 s s' : Store scope}
    (hst : st.cells = s.cells) (hst' : st'.cells = s'.cells) :
    ∀ {ps : List Param} {args : Args scope ps},
      args.static = true → args.Resolves width st s0 → args.Resolves width st' s0
  | _, .nil, _, _ => trivial
  | _, .val _ rest, hok, h | _, .span _ _ _ _ _ rest, hok, h =>
    Resolves.move hst hst' (args := rest) hok h
  | _, .ref _ p rest, hok, hres => by
    simp only [static_ref, Bool.and_eq_true] at hok
    have e := p.resolve_static width hok.1 (pre := []) (by simpa using hst)
    have e' := p.resolve_static width hok.1 (pre := []) (by simpa using hst')
    simp only [List.length_nil, shiftPlace_zero] at e e'
    exact ⟨⟨e'.trans (e.symm.trans hres.1.1), hres.1.2⟩, Resolves.move hst hst' hok.2 hres.2⟩

private theorem Resolves.move_after_setK {width : Width} {s s1 : Store scope} {st st1 : State}
    (hst : st.cells = s.cells) (hst1 : st1.cells = s1.cells) (r : Nat)
    (hframe : ∀ j ≠ r, s1.cells[j]? = s.cells[j]?) :
    ∀ {ps : List Param} {args : Args scope ps},
      args.countExcl2 true false = true → args.borrow2Check (some r) = true →
      args.Resolves width st s → args.Resolves width st1 s
  | _, .nil, hc2, _, _ => by cases hc2
  | _, .val _ rest, hc2, hc, hres | _, .span false _ _ _ _ rest, hc2, hc, hres =>
    Resolves.move_after_setK hst hst1 r hframe (args := rest) hc2 hc hres
  | _, .span true .., hc2, _, _ | _, .ref false .., hc2, _, _ => by cases hc2
  | _, .ref true q rest, hc2, hc, hres => by
    have hl0 : rest.lent = 0 := (countExcl2_props (width := width) (s := s) (st := st) rest hc2).1
    simp only [borrow2Check, Bool.and_eq_true, Bool.not_eq_eq_eq_not] at hc
    have hidx : ∀ j ∈ q.indexVars, j ≠ r := fun j hj heq => by subst heq; simp_all
    obtain ⟨_, hrq, _⟩ := q.resolve_of_frame r hst1 hres.1.2 hidx hframe
    exact ⟨⟨hrq, hres.1.2⟩, Resolves.move hst hst1 (static_of_lent hl0) hres.2⟩

private theorem storeK_sound (width : Width) (args : Args scope ps) {s : Store scope} {st : State}
    (hst : st.cells = s.cells) {A : Type} {k : Store (Param.codes ps) → Option A} {a : A}
    (h : args.storeK s k = some a) :
    ∃ xs, k xs = some a ∧ args.Pass st s xs ∧ args.Resolves width st s := by
  induction args with
  | nil => simp only [storeK] at h; exact ⟨(), h, trivial, trivial⟩
  | val a _ ih =>
    obtain ⟨xs, hk, pass, hr⟩ := ih h
    exact ⟨(a.den s, xs), hk, ⟨rfl, pass⟩, hr⟩
  | ref _ p _ ih =>
    obtain ⟨x, hr, hg, hb, hk⟩ := p.getK_sound width hst h
    obtain ⟨xs, hk', pass, hres⟩ := ih hk
    exact ⟨(x, xs), hk', ⟨hg, pass⟩, ⟨⟨hr, hb⟩, hres⟩⟩
  | span _ sv base fs located _ ih =>
    have harr := Fields.span_at base fs located hst
    obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs, hk', pass, hres⟩ := ih hk
    refine ⟨(x, xs), hk', ⟨⟨_, by rwa [arr_val] at harr, ?_⟩, pass⟩, hres⟩
    obtain ⟨-, rfl⟩ := Op.sliceArr_eq_some.mp hx
    exact congrArg Val.agg (by simp [List.map_take, List.map_drop])

private theorem atoms_eval (width : Width) (s : Store scope) (pre : List Val) :
    ∀ {ps : List Param} (args : Args scope ps),
      (∀ i (h : i < (args.refPaths s).length),
          pre[(args.refPaths s).length - 1 - i]? = some (.ref (args.refPaths s)[i])) →
        (args.atoms pre.length).mapM (Core.Atom.eval width (pre ++ s.cells)) =
          some (args.coreVals s)
  | _, .nil, _ => by simp [atoms, coreVals]
  | _, .val _ rest, hpre => by
    simp [atoms, coreVals, shiftAtom_eval, Atom.eval_erase, atoms_eval width s pre rest hpre]
  | _, .span _ _ _ _ _ rest, hpre => by
    simp only [atoms, coreVals, List.mapM_cons, shiftAtom_eval]
    simp [Core.Atom.eval, Var.getElem_cells, atoms_eval width s pre rest hpre]
  | _, .ref _ _ rest, hpre => by
    have h0 := hpre 0 (by simp [refPaths])
    simp only [refPaths, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero,
      List.getElem_cons_zero, refPaths_length] at h0
    have ih := atoms_eval width s pre rest fun i h => by
      have := hpre (i + 1) (by simp [refPaths]; omega)
      simp only [refPaths, List.length_cons, List.getElem_cons_succ] at this
      rwa [show (rest.refPaths s).length + 1 - 1 - (i + 1) = (rest.refPaths s).length - 1 - i
        by omega] at this
    simp [atoms, coreVals, Core.Atom.eval,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h0).1, h0, ih]

private theorem passArgs (args : Args scope ps) (wf : Param.wf ps = true) {st st' : State}
    {s : Store scope} {xs : Store (Param.codes ps)} (pass : args.Pass st s xs)
    (hget : ∀ path v, st.get path = some v → st'.get path = some v) :
    st'.passArgs (ps.map Param.ty) (args.coreVals s) = some xs.cells := by
  induction args with
  | nil => rfl
  | val _ _ ih =>
    simp only [Param.wf, List.all_cons, Bool.and_eq_true, Param.byValueOk, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    simp [State.passArgs, State.passArg, Param.ty, coreVals, wf.1, ih wf.2 pass.2, pass.1,
      Param.cells_codes, Param.code]
  | ref _ _ _ ih =>
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    simp only [List.map_cons, State.passArgs, State.passArg, Param.ty, Core.Ty.isByRef, coreVals,
      hget _ _ pass.1, ih wf.2 pass.2]
    rfl
  | span _ _ _ _ _ _ ih =>
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    obtain ⟨⟨_, hg, hval⟩, pass⟩ := pass
    simp only [List.map_cons, State.passArgs, State.passArg, Param.ty, Core.Ty.isByRef, coreVals,
      span_val, hget _ _ hg, ih wf.2 pass, Param.cells_codes, Param.code, hval]

/-- Postcondition of `writeK_sound`: `k` succeeds on a store `s'` preserving `args.keeps` and
matching Core's `writeBack` under any prefix `pre` of cells. -/
private def WriteKPost {ps : List Param} (args : Args scope ps) (s0 s : Store scope) (st : State)
    (fs : Store (Param.finals ps)) {B : Type} (k : Store scope → Option B) (b : B) : Prop :=
  ∃ s', k s' = some b ∧ (∀ i, args.keeps i = true → s'.cells[i]? = s.cells[i]?) ∧
    ∀ (st' : State) (pre : List Val), st'.cells = pre ++ st.cells →
      st'.writeBack (ps.map Param.ty) (args.coreVals s0) fs.cells =
        some { st' with cells := pre ++ s'.cells }

private theorem writeK_skip {s0 s : Store scope} {st : State} {p : Param} {ps : List Param}
    {fs : Store (Param.finals ps)} {fs' : Store (Param.finals (p :: ps))}
    {B : Type} {k : Store scope → Option B} {b : B} (coreVal : Val)
    (args : Args scope (p :: ps)) (rest : Args scope ps)
    (hcv : args.coreVals s0 = coreVal :: rest.coreVals s0) (hkeeps : args.keeps = rest.keeps)
    (hfc : fs'.cells = fs.cells) (hex : p.ty.isExclusive = false)
    (hrest : rest.WriteKPost s0 s st fs k b) :
    args.WriteKPost s0 s st fs' k b :=
  let ⟨s', hk, frame, hwb⟩ := hrest
  ⟨s', hk, hkeeps ▸ frame, fun st' pre hst' => by
    simp only [hcv, List.map_cons, State.writeBack, hex, hfc]; exact hwb st' pre hst'⟩

private theorem isExclusive_false_of_byValueOk {c : Code}
    (h : Param.byValueOk (.val c) = true) : c.ty.isExclusive = false := by
  cases hty : c.ty <;> simp_all [Param.byValueOk, Core.Ty.isByRef, Core.Ty.isExclusive]

private theorem writeK_span_mut {s0 s : Store scope} {st : State}
    {c root : Code} {e : Bool} {path : Core.Path} {n : Nat} {ps : List Param}
    (sv : Var scope (Code.span e path c)) (base : Var scope root) (fs : Fields root (Code.arr c n))
    (located : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true)
    (rest : Args scope ps) (hst : st.cells = s.cells)
    (ys : Store (Param.finals (Param.bySlice true c :: ps)))
    {B : Type} {k : Store scope → Option B} {b : B}
    (h : (Args.span true sv base fs located rest).writeK s0 s ys k = some b)
    (hrest : ∀ z, rest.writeK s0 (base.set s z) ys.2 k = some b →
      rest.WriteKPost s0 (base.set s z) { st with cells := (base.set s z).cells } ys.2 k b) :
    (Args.span true sv base fs located rest).WriteKPost s0 s st ys k b := by
  have harr := Fields.span_at base fs located hst
  obtain ⟨a', ha', hk1⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _, h3⟩, ha''⟩ := Op.splice_eq_some.mp ha'
  obtain ⟨z, hz', hk2⟩ := Fields.setK_span_at base fs located hst a' _ hk1
  obtain ⟨s', hk, frame, hwb⟩ := hrest z hk2
  refine ⟨s', hk, fun i hi => ?_, fun st' pre hst' => ?_⟩
  · simp only [keeps, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    exact (frame i hi.2).trans (Var.set_frame base s _ (Ne.symm hi.1))
  · rw [show ys.cells = (Code.slice c).val ys.1 :: Store.cells (codes := Param.finals ps) ys.2 from rfl]
    have hlen : (ys.1.toList.map c.val).length = (sv.get s0).len := by
      simp only [List.length_map]; simp only [Slice.len] at h3; omega
    have hroot_lt := State.root_lt_of_get harr; rw [arr_val] at harr
    simp only [List.map_cons, Param.ty, coreVals, State.writeBack, Core.Ty.isExclusive, ite_true,
      State.writeArg, span_val, slice_val, State.get_pre hst' hroot_lt, harr, hlen,
      State.set_pre hst' hroot_lt]
    have hagg : Val.agg
        (List.take (sv.get s0).start (List.map c.val (fs.get (base.get s)).toList) ++
          List.map c.val ys.1.toList ++
          List.drop ((sv.get s0).start + (sv.get s0).len)
            (List.map c.val (fs.get (base.get s)).toList)) = (Code.arr c n).val a' := by
      refine Eq.trans ?_ (congrArg (Code.arr c n).val ha'')
      change Val.agg _ = Val.agg (List.map c.val _); simp [List.map_take, List.map_drop]; rfl
    rw [hagg, hz']; simp only [Option.map_some]
    exact hwb { st' with cells := pre ++ (base.set s z).cells } pre rfl

private theorem writeK_ref_next {width : Width} {c : Code} {ps : List Param}
    {p : Place scope c} {rest : Args scope ps} {s0 s s1 : Store scope} {st : State}
    (hst : st.cells = s.cells) (hok : (Args.ref true p rest).ok = true)
    (hres' : rest.Resolves width st s0)
    (hinit : (Args.ref true p rest).isBorrow2 = true → s = s0)
    (hframe : ∀ i, i ≠ p.root → s1.cells[i]? = s.cells[i]?) :
    rest.ok = true ∧ rest.isBorrow2 = false ∧
      rest.Resolves width { st with cells := s1.cells } s0 := by
  by_cases hb : (Args.ref true p rest).isBorrow2 = true
  · have hc1 : rest.countExcl2 true false = true := (and_true_pair (isBorrow2_eq _ ▸ hb)).2
    have hl1 : rest.lent = 1 :=
      (countExcl2_props (width := width) (s := s0) (st := st) rest hc1).1
    have hchk : rest.borrow2Check (some p.root) = true := by
      have hnb : argsBasicOk (Args.ref true p rest) = false := by
        rw [isBorrow2_eq, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
        simp [argsBasicOk, hb.1, lent, hl1]
      simp only [Args.ok] at hok
      change (argsBasicOk _ || ((Args.ref true p rest).isBorrow2 &&
        rest.borrow2Check (some p.root))) = true at hok
      simp_all
    have hnb2 : rest.isBorrow2 = false := Bool.eq_false_iff.mpr fun hb2 => by
      have hl2 : rest.lent = 2 :=
        (countExcl2_props (width := width) (s := s0) (st := st) (c1 := false) (c2 := false)
          rest (and_true_pair (isBorrow2_eq _ ▸ hb2)).2).1
      omega
    obtain rfl := hinit hb
    exact ⟨by simp [Args.ok, hl1], hnb2,
      Resolves.move_after_setK hst rfl p.root hframe hc1 hchk hres'⟩
  · have ⟨hr, hs⟩ := ok_ref (basicOk_of_ok_not_borrow2 _ hok (Bool.eq_false_iff.mpr hb))
    exact ⟨ok_of_basic hr, by simp [isBorrow2_eq, hs], Resolves.move hst rfl hs hres'⟩

/-- Where writing back the final values `fs` gives an answer, Core's write-back of them, in any
state with more cells innermost than one that holds the store, writes the cells of the store that
`k` takes to the answer. Handles single-borrow, static-place, and `borrow2` calls uniformly. -/
private theorem writeK_sound (width : Width) {s0 : Store scope} :
    ∀ {ps : List Param} (args : Args scope ps),
      Param.wf ps = true → args.ok = true →
      ∀ {s : Store scope} {st : State},
        st.cells = s.cells → args.Resolves width st s0 → (args.isBorrow2 = true → s = s0) →
        ∀ {fs : Store (Param.finals ps)} {B : Type} {k : Store scope → Option B} {b : B},
          args.writeK s0 s fs k = some b → args.WriteKPost s0 s st fs k b
  | _, .nil, _, _, s, st, hst, _, _, _, _, _, _, h =>
    ⟨s, h, fun _ _ => rfl, fun st' pre hst' => by
      show some st' = some { st' with cells := pre ++ s.cells }; rw [← hst, ← hst']⟩
  | _, .val (c := c) a rest, wf, hok, _, _, hst, hres, hinit, _, _, _, _, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    exact writeK_skip (c.val (a.den s0)) (.val a rest) rest rfl rfl rfl
      (isExclusive_false_of_byValueOk wf.1) (writeK_sound width rest wf.2 hok hst hres hinit h)
  | _, .span (c := c) (e := e) (path := path) false sv base fs located rest, wf, hok, _, _, hst,
    hres, hinit, _, _, _, _, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    exact writeK_skip ((Code.span e path c).val (sv.get s0))
      (.span false sv base fs located rest) rest rfl rfl rfl rfl
      (writeK_sound width rest wf.2 hok hst hres hinit h)
  | _, .span true sv base fs located rest, wf, hok, _, _, hst, hres, _, ys, _, _, _, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    have ⟨hr, hs⟩ := ok_span (basicOk_of_ok_not_borrow2 _ hok (by simp [isBorrow2_eq, countExcl2]))
    refine writeK_span_mut sv base fs located rest hst ys h fun z hk2 => ?_
    exact writeK_sound width rest wf.2 (ok_of_basic hr) rfl (Resolves.move hst rfl (hs rfl) hres)
      (fun hb => by simp [isBorrow2_eq, hs rfl] at hb) hk2
  | _, .ref false p rest, wf, hok, _, _, hst, hres, _, _, _, _, _, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    have ⟨hr, hs⟩ := ok_ref (basicOk_of_ok_not_borrow2 _ hok (by simp [isBorrow2_eq, countExcl2]))
    exact writeK_skip (.ref (p.path s0)) (.ref false p rest) rest rfl rfl rfl rfl
      (writeK_sound width rest wf.2 (ok_of_basic hr) hst hres.2
        (fun hb => by simp [isBorrow2_eq, hs] at hb) h)
  | _, .ref (c := c) (ps := ps) true p rest, wf, hok, s, st, hst, hres, hinit, fs, _, _, _, h => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    obtain ⟨s1, hr1, hset, hframe, hk1⟩ := p.setK_sound width hst fs.1 h
    rw [Option.some.inj (hr1.symm.trans hres.1.1)] at hset
    obtain ⟨hok', hnb2, hres''⟩ := writeK_ref_next hst hok hres.2 hinit hframe
    obtain ⟨s', hk, frame, hwb⟩ :=
      writeK_sound width rest wf.2 hok' (st := { st with cells := s1.cells })
        rfl hres'' (fun hb => by rw [hnb2] at hb; cases hb) hk1
    refine ⟨s', hk, fun i hi => ?_, fun st' pre hst' => ?_⟩
    · simp only [keeps, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
      rw [frame i hi.2, hframe i (Ne.symm hi.1)]
    · rw [show fs.cells = c.val fs.1 :: Store.cells (codes := Param.finals ps) fs.2 from rfl]
      simp only [List.map_cons, Param.ty, coreVals, State.writeBack, Core.Ty.isExclusive, ite_true,
        State.writeArg, State.set_pre hst' (State.root_lt_of_set hset), hset, Option.map_some]
      exact hwb { st' with cells := pre ++ s1.cells } pre rfl

/-- Each borrow of `bs`, under `n` binders and the borrows before it, resolves to its path of
`paths` in every state that holds `cells` under as many more cells. -/
private inductive BorrowsResolve (width : Width) (cells : List Val) :
    Nat → List (Bool × Core.Ty × Core.Place) → List Core.Path → Prop
  | nil {n : Nat} : BorrowsResolve width cells n [] []
  | cons {n : Nat} {exclusive : Bool} {ty : Core.Ty} {p : Core.Place}
      {bs : List (Bool × Core.Ty × Core.Place)} {path : Core.Path} {paths : List Core.Path} :
      (∀ (st : State) (more : List Val),
          more.length = n → st.cells = more ++ cells → (shiftPlace n p).resolve width st = some path) →
      BorrowsResolve width cells (n + 1) bs paths →
      BorrowsResolve width cells n ((exclusive, ty, p) :: bs) (path :: paths)

private theorem Resolves.borrows {width : Width} {st : State} {s : Store scope}
    (hst : st.cells = s.cells) :
    ∀ {ps : List Param} {args : Args scope ps} (n : Nat),
      (n = 0 ∧ argsBasicOk args = true) ∨ args.static = true →
        args.Resolves width st s → BorrowsResolve width s.cells n args.borrows (args.refPaths s)
  | _, .nil, _, _, _ => .nil
  | _, .val _ rest, n, hok, h => Resolves.borrows hst (args := rest) n hok h
  | _, .span _ _ _ _ _ rest, n, hok, h =>
    Resolves.borrows hst (args := rest) n
      (hok.elim (fun h => .inl ⟨h.1, (ok_span h.2).1⟩) fun h => .inr (by simpa [static] using h)) h
  | _, .ref _ p rest, n, hok, hres => by
    refine .cons (fun st' more hn hc => ?_)
      (Resolves.borrows hst (n + 1)
        (hok.elim (fun h => .inr (ok_ref h.2).2) fun h => .inr (by simp_all [static_ref])) hres.2)
    by_cases hp : p.static = true
    · have e := p.resolve_static width hp (pre := []) (by simpa using hst)
      rw [List.length_nil, shiftPlace_zero] at e; rw [← hn, p.resolve_static width hp hc, ← e, hres.1.1]
    · have hn0 : n = 0 := by rcases hok with h | h <;> simp_all [static_ref]
      subst hn0; rw [List.length_eq_zero_iff.mp hn, List.nil_append] at hc
      rw [shiftPlace_zero, resolve_cells width (hc.trans hst.symm), hres.1.1]

private theorem eval_borrowLets (ctx : Ctx) {body : Core.Exp} {cells cells' : List Val} {v : Val}
    {w : World} :
    ∀ (bs : List (Bool × Core.Ty × Core.Place)) (paths : List Core.Path) (pre : List Val)
      (st : State),
      BorrowsResolve ctx.width cells pre.length bs paths →
        st.cells = pre ++ cells →
        (∀ st' : State,
          st'.cells = (paths.map Val.ref).reverse ++ pre ++ cells → st'.world = st.world →
          body.eval ctx st' =
            some ⟨.normal v, ⟨(paths.map Val.ref).reverse ++ pre ++ cells', w, st'.steps + 1⟩⟩) →
        ∃ steps,
          (borrowLets pre.length bs body).eval ctx st = some ⟨.normal v, ⟨pre ++ cells', w, steps⟩⟩
  | [], _, pre, st, .nil, hst, hbody => ⟨_, hbody st (by simp [hst]) rfl⟩
  | (_, _, _) :: bs, path :: paths, pre, st, .cons hr hb, hst, hbody => by
    obtain ⟨steps, he⟩ :=
      eval_borrowLets ctx bs paths (.ref path :: pre) (st.tick.tick.push (.ref path)) hb
        (by simp [State.push, State.tick, hst]) fun st' hc hw => by
        have e : ∀ l, (List.map Val.ref (path :: paths)).reverse ++ pre ++ l =
            (List.map Val.ref paths).reverse ++ (Val.ref path :: pre) ++ l := by simp
        rw [← e]; exact hbody st' (by rw [hc, e]) hw
    refine ⟨steps, ?_⟩
    simp only [borrowLets, Core.Exp.eval, hr st.tick pre rfl hst, Option.map_some]
    rw [show pre.length + 1 = (Val.ref path :: pre).length from rfl]
    simp only [Outcome.value, he, Option.map_some]; rfl

private theorem eval_borrow2Lets (ctx : Ctx) {body : Core.Exp} {cells cells' : List Val} {v : Val}
    {w : World} (ty1 ty2 : Core.Ty) (p1 p2 : Core.Place) (path1 path2 : Core.Path) (st : State)
    (hst : st.cells = cells) (hr1 : p1.resolve ctx.width st = some path1)
    (hr2 : p2.resolve ctx.width st = some path2) (hdisj : path1.disjoint path2 = true)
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
  let st1 := st.tick.tick.push (.agg [.ref path1, .ref path2])
  let st2 := st1.tick.tick.push (.ref path1)
  let st3 := st2.tick.tick.push (.ref path2)
  have hb := hbody st3 (by simp [st3, st2, st1, State.push, State.tick, hst]) rfl
  have hr1' := (resolve_cells ctx.width (show st.tick.cells = st.cells from rfl) p1).trans hr1
  have hr2' := (resolve_cells ctx.width (show st.tick.cells = st.cells from rfl) p2).trans hr2
  have h1 : Core.Place.resolve ctx.width st1.tick (.field (.var 0) 0) = some ⟨cells.length, [0]⟩ ∧
      st1.tick.get ⟨cells.length, [0]⟩ = some (.ref path1) := by
    simp [Core.Place.resolve, State.get, State.cellAt, st1, State.push, State.tick, hst, Core.Val.get]
  have h2 : Core.Place.resolve ctx.width st2.tick (.field (.var 1) 1) = some ⟨cells.length, [1]⟩ ∧
      st2.tick.get ⟨cells.length, [1]⟩ = some (.ref path2) := by
    simp [Core.Place.resolve, State.get, State.cellAt, st2, st1, State.push, State.tick, hst,
      show cells.length < cells.length + 1 + 1 by omega, Core.Val.get]
  refine ⟨st3.steps + 1, ?_⟩
  simp only [borrow2Lets, Core.Exp.eval, hr1', hr2', hdisj, ite_true, Outcome.value]
  rw [show st.tick.tick.push (.agg [.ref path1, .ref path2]) = st1 from rfl]
  simp only [h1.1, h1.2, Option.map_some]
  rw [show st1.tick.tick.push (.ref path1) = st2 from rfl]
  simp only [h2.1, h2.2, Option.map_some]
  rw [show st2.tick.tick.push (.ref path2) = st3 from rfl, hb]; rfl

/-- Where the arguments pass their values to `k`, the Core term of a call of them gives back what
a Core call of those values gives back, with its final values written back as `writeK` writes
them. -/
private theorem eval_erase (ctx : Ctx) (callee : Core.Callee) (sig : Core.Sig) (args : Args scope ps)
    (hsig : sig.params = ps.map Param.ty) (wf : Param.wf ps = true) (hok : args.ok = true)
    {s : Store scope} (hdisj : args.isBorrow2 = true → args.disjointOk s = true)
    {st : State} (hst : st.cells = s.cells)
    {A : Type} {k : Store (Param.codes ps) → Option A} {a : A} (h : args.storeK s k = some a) :
    ∃ xs, k xs = some a ∧
      ∀ (r : Core.CallResult) (fs : Store (Param.finals ps)),
        ctx.call callee sig xs.cells st.world = some r → r.finals = fs.cells →
        ∀ {B : Type} {k' : Store scope → Option B} {b : B},
          args.writeK s s fs k' = some b →
            ∃ s', k' s' = some b ∧
              (∀ i, args.keeps i = true → s'.cells[i]? = s.cells[i]?) ∧
              ∃ steps,
                (args.erase (.call callee sig)).eval ctx st =
                  some ⟨.normal r.result, ⟨s'.cells, r.world, steps⟩⟩ := by
  obtain ⟨xs, hk, pass, hres⟩ := storeK_sound ctx.width args hst h
  refine ⟨xs, hk, fun r fs hr hfs _ _ _ hw => ?_⟩
  obtain ⟨s', hk', frame, hwb⟩ :=
    writeK_sound ctx.width args wf hok hst hres (fun _ => rfl) hw
  refine ⟨s', hk', frame, ?_⟩
  have hcall : ∀ (pre : List Val) (shift : Nat) (st' : State),
      (args.atoms shift).mapM (Core.Atom.eval ctx.width (pre ++ s.cells)) = some (args.coreVals s) →
      st'.cells = pre ++ s.cells → st'.world = st.world →
      (Core.Exp.call callee sig (args.atoms shift)).eval ctx st' =
        some ⟨.normal r.result, ⟨pre ++ s'.cells, r.world, st'.steps + 1⟩⟩ := fun pre _ st' hat hc hw' => by
    have hc' : st'.cells = pre ++ st.cells := by rw [hc, hst]
    have hpass := passArgs args wf pass (st' := st') fun _ _ hv =>
      (State.get_pre hc' (State.root_lt_of_get hv)).trans hv
    simp only [Core.Exp.eval, hc, hat, hsig, hpass, hw', hr, hfs, hwb st' _ hc',
      Option.map_some, Core.Outcome.value]
  by_cases hb : args.isBorrow2 = true
  · have hc2 : args.countExcl2 false false = true := (and_true_pair (isBorrow2_eq args ▸ hb)).2
    obtain ⟨_, hrefs, hbp, hfor⟩ := countExcl2_props (width := ctx.width) (s := s) (st := st) args hc2
    have hlen2 : (args.refPaths s).length = 2 := (refPaths_length args s).trans hrefs
    have hfor' := hfor hres
    generalize hbor : args.borrows = bs at hfor'
    generalize hpaths : args.refPaths s = ps at hfor' hlen2 hbp
    rcases hfor' with _ | ⟨hr1, _ | ⟨hr2, _ | _⟩⟩
    all_goals try (simp_all; done)
    rename_i ty1 p1 path1 ty2 p2 path2
    have hat :=
      atoms_eval ctx.width s [.ref path2, .ref path1, .agg [.ref path1, .ref path2]] args
        fun i hi => by
          simp only [hpaths] at hi ⊢; rcases i with _ | _ | _ <;> first | rfl | (simp at hi; omega)
    rw [show ([Val.ref path2, Val.ref path1, Val.agg [Val.ref path1, Val.ref path2]]).length =
        args.refs + 1 from by simp [hrefs]] at hat
    obtain ⟨steps, he⟩ := eval_borrow2Lets ctx ty1 ty2 p1 p2 path1 path2 st hst hr1 hr2
      (by simpa [disjointOk, hbp, hpaths] using hdisj hb) (fun st' hc hw' => hcall _ _ st' hat hc hw')
    exact ⟨steps, by simp only [erase, hb, ite_true, hbor]; exact he⟩
  · have hnb : args.isBorrow2 = false := Bool.eq_false_iff.mpr hb
    have hbasic := basicOk_of_ok_not_borrow2 args hok hnb
    have hat :=
      atoms_eval ctx.width s (((args.refPaths s).map Val.ref).reverse) args fun i h => by
        rw [List.getElem?_reverse (by simp; omega)]
        simp only [List.length_map, List.getElem?_map]
        rw [show (args.refPaths s).length - 1 - ((args.refPaths s).length - 1 - i) = i by omega,
          List.getElem?_eq_getElem h]; rfl
    simp only [List.length_reverse, List.length_map, refPaths_length] at hat
    obtain ⟨steps, he⟩ := eval_borrowLets ctx args.borrows (args.refPaths s) [] st
      (Resolves.borrows hst 0 (.inl ⟨rfl, hbasic⟩) hres) (by simp [hst])
      (fun st' hc hw' => by
        simp only [List.append_nil] at hc ⊢
        exact hcall ((args.refPaths s).map Val.ref).reverse args.refs st' hat hc hw')
    exact ⟨steps, by simpa [erase, hnb] using he⟩

end Args

/-! ## Agreement, joins, loops, and match arms -/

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
@[expose] public def fxRead (result : Code) (ps : List Param)
    (o : OutFx (result :: Param.finals ps)) (_ : World) : Core.CallResult :=
  ⟨result.val (OutFx.store o).1, (OutFx.store o).2.cells, OutFx.world o⟩

private theorem OutFx.store_mk :
    {cs : List Code} → (s : Store cs) → (w : World) → (OutFx.mk s w).store = s
  | [], (), _ => rfl
  | _ :: _, (_, s), w => congrArg (Prod.mk _) (OutFx.store_mk s w)

private theorem OutFx.world_mk :
    {cs : List Code} → (s : Store cs) → (w : World) → (OutFx.mk s w).world = w
  | [], (), _ => rfl
  | _ :: _, (_, s), w => OutFx.world_mk s w

private theorem Fun.apply_agree {m : Core.FnMeaning} {T : Type}
    {read : T → World → Core.CallResult} :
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
    (agree : CalleesAgree env callees) :
    g ∈ callees →
      Agree (env g.sym) (outRead g.result g.params) (Param.codes g.params) (fun _ => g.fn) []
  | .head _ => agree.1
  | .tail _ h => of_mem agree.2 h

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
    {g : Callee} (agree : CalleesAgreeFits width env callees) :
    g ∈ callees →
      AgreeFits width (env g.sym)
        (fun o => ValFits width g.result o.result ∧ StoreFits width o.finals)
        (outRead g.result g.params) (Param.codes g.params) (fun _ => g.fn) []
  | .head _ => agree.1
  | .tail _ h => of_mem agree.2 h

/-- A context whose calls return values admitted by the callee's signature when given admitted
arguments. -/
@[expose] public def CtxFits (ctx : Ctx) : Prop :=
  ∀ callee sig args world r,
    sig.admitsArgs ctx.width args = true →
      ctx.call callee sig args world = some r →
        sig.admitsResult ctx.width args r = true

private theorem afterJoin_next {result c : Code} {A : Type} (returns leaves : Bool) (x : c.lean)
    (ret : result.lean → Option A) (brk cont : Option A) (next : c.lean → Option A) :
    afterJoin returns leaves (joinNext returns leaves x) ret brk cont next = next x := by
  cases leaves <;> cases returns <;> rfl

/-- The store with the variables' values replaced by those of a tuple. -/
private def Vars.restore {scope cs : List Code} :
    Vars scope cs → Store cs → Store scope → Store scope
  | .nil, _, s => s
  | .cons _ v rest, p, s => rest.restore p.2 (v.set s p.1)

private theorem Vars.unpick_eq {scope cs : List Code} {A : Type} (vars : Vars scope cs)
    (p : Store cs) (s : Store scope) (k : Store scope → Option A) :
    vars.unpick p s k = k (vars.restore p s) := by
  induction vars generalizing s <;> simp [Vars.unpick, Vars.restore, *]

private theorem Tuple.toStore_ofStore : {cs : List Code} → (s : Store cs) → toStore (ofStore s) = s
  | [], () => rfl
  | [_], (_, ()) => rfl
  | _ :: _ :: _, (_, s) => congrArg (Prod.mk _) (Tuple.toStore_ofStore s)

namespace Carried

variable {T : Type} {world : Bool}

@[simp]
private theorem val_mk (w : World) (x : T) : (mk w x : Carried world T).val = x := by
  cases world <;> rfl

private theorem world_mk {w w' : World} (x : T) (h : world = true ∨ w' = w) :
    (mk w' x : Carried world T).world w = w' := by
  cases world; exact (h.resolve_left Bool.false_ne_true).symm; rfl

private theorem world_of_false (h : world = false) (p : Carried world T) (w : World) :
    p.world w = w := by
  subst h; rfl

end Carried

private theorem joinThen_eq {T B : Type} (world : Bool) (w : World) (x : Option (Carried world T))
    (k : World → T → Option B) : joinThen world w x k = bind x fun p => k (p.world w) p.val := by
  cases world <;> rfl

private theorem Vars.restore_other {scope cs : List Code} (vars : Vars scope cs) {i : Nat}
    (hi : i ∉ vars.idxs) :
    ∀ (p : Store cs) (s : Store scope), (vars.restore p s).cells[i]? = s.cells[i]? := by
  induction vars with
  | nil => intro _ _; rfl
  | cons _ _ _ ih =>
    intro p s; simp only [Vars.idxs, List.mem_cons, not_or] at hi
    rw [Vars.restore, ih hi.2, Var.set_cells, List.getElem?_set_ne (Ne.symm hi.1)]

private theorem Vars.restore_pick {scope cs : List Code} (vars : Vars scope cs) {s' : Store scope} :
    ∀ (s : Store scope),
      (∀ i, i ∉ vars.idxs → s'.cells[i]? = s.cells[i]?) →
        (vars.restore (vars.pick s') s).cells = s'.cells := by
  induction vars with
  | nil => intro _ same; exact List.ext_getElem? fun i => (same i (by simp [Vars.idxs])).symm
  | cons _ v _ ih =>
    intro s same; apply ih; intro i hi; rw [Var.set_cells, List.getElem?_set]
    by_cases hv : v.idx = i
    · subst hv; rw [Var.getElem_cells v s']; simp [Store.length_cells, Var.idx_lt, Vars.pick]
    · simp only [hv, ite_false]; exact same i (by simp [Vars.idxs, hi, Ne.symm hv])

private theorem Vars.restore_tuple {scope cs : List Code} (vars : Vars scope cs)
    {keeps : Nat → Bool} (covers : vars.covers keeps = true) {s s' : Store scope}
    (frame : ∀ i, i ∉ vars.idxs → keeps i = true → s'.cells[i]? = s.cells[i]?) :
    (vars.restore (Tuple.toStore (Tuple.ofStore (vars.pick s'))) s).cells = s'.cells := by
  rw [Tuple.toStore_ofStore]; refine vars.restore_pick s fun i hi => ?_
  by_cases hlt : i < scope.length
  · exact frame i hi (by simpa [hi] using List.all_eq_true.mp covers i (List.mem_range.mpr hlt))
  · simp [Store.length_cells, Nat.le_of_not_lt hlt]

/-- How a Core state holds the carried state of a loop that carries `vars` from the store `s` and
the world, or keeps the world `w` when it does not carry it. -/
private def Vars.frame {scope cs : List Code} (vars : Vars scope cs) (world : Bool)
    (s : Store scope) (w : World) : Loop.Frame (Carried world (Tuple cs)) :=
  ⟨fun p => (vars.restore (Tuple.toStore p.val) s).cells, fun p => p.world w⟩

private theorem afterLoop_none {result : Code} {A : Type} (returns : Bool)
    (ret : result.lean → Option A) (next : Option A) :
    afterLoop returns none ret next = next := by
  cases returns <;> rfl

private theorem afterLoop_true {result : Code} {A : Type} {returns : Bool} (hret : returns = true)
    (v : (retCode returns result).lean) (ret : result.lean → Option A) (next : Option A) :
    afterLoop returns (some v) ret next = ret (cast (by simp [retCode, hret]) v) := by
  subst hret; rfl

private theorem retCode_val_cast {result : Code} {b : Bool} (hb : b = true)
    (v : (retCode b result).lean) :
    (retCode b result).val v = result.val (cast (by simp [retCode, hb]) v) := by
  subst hb; rfl

private theorem retStep_some_eq {result : Code} {β : Type} :
    ∀ {returns : Bool} {x : result.lean} {b : β}
      {step : Loop.Step (retCode returns result).lean β},
      retStep returns x b = some step →
        ∃ (hret : returns = true) (y : (retCode returns result).lean),
          step = .ret y b ∧ (retCode returns result).val y = result.val x ∧
            cast (by simp [retCode, hret]) y = x
  | false, _, _, _, h => by cases h
  | true, x, _, _, h => ⟨rfl, x, (Option.some.inj h).symm, rfl, rfl⟩

private theorem counter_toNat (s : Core.Scalar) (x : s.code.lean) :
    @Scalar.toNat _ s.counter.toScalar x = s.nat x := by
  cases s <;> rfl

private theorem evalArm_pad (ctx : Ctx) (a : Core.Exp) (rest : Core.ExpList) (st : State) :
    ∀ n, (padArms n (.cons a rest)).evalArm ctx n st = a.eval ctx st
  | 0 => by simp [padArms, Core.ExpList.evalArm]
  | n + 1 => by simp [padArms, Core.ExpList.evalArm, evalArm_pad ctx a rest st n]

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

private theorem bindName_eq {α β : Type} (name : Option String) (x : α) (k : α → β) :
    bindName name x k = k x := by
  cases name <;> rfl

private theorem withDisjoint_some {scope : List Code} {A : Type} {ps : List Param}
    {args : Args scope ps} {s : Store scope} {k : Option A} {a : A}
    (h : args.withDisjoint s k = some a) :
    (args.isBorrow2 = true → args.disjointOk s = true) ∧ k = some a := by
  cases hb : args.isBorrow2 <;> simp only [Args.withDisjoint, hb] at h
  · exact ⟨nofun, h⟩
  · split at h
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

section Sound

variable {result c : Code} {scope : List Code} {A : Type}

/-- A run of a term's denotation that gave an answer: the store it ran on, its continuations, and
the answer. This is data. -/
private structure Ran (result : Code) (scope : List Code) (c : Code) (A : Type) where
  store : Store scope
  kont : Kont result scope c A
  answer : A

private def Kont.Takes (k : Kont result scope c A) (s : Store scope) (w : World) :
    Signal → A → Prop
  | .normal v, a => ∃ x, v = c.val x ∧ k.next s w x = some a
  | .ret v, a => ∃ x, v = result.val x ∧ k.ret s w x = some a
  | .brk, a => k.brk s w = some a
  | .cont, a => k.cont s w = some a

private def Ran.Reaches (run : Ran result scope c A) (keeps : Nat → Bool) (out : Outcome) : Prop :=
  ∃ s : Store scope, out.state.cells = s.cells ∧
    (∀ i, keeps i = true → s.cells[i]? = run.store.cells[i]?) ∧
    run.kont.Takes s out.state.world out.signal run.answer

private theorem Ran.Reaches.from {run : Ran result scope c A} {s1 : Store scope}
    {keeps1 keeps2 fewer : Nat → Bool} {out : Outcome}
    (reach : (⟨s1, run.kont, run.answer⟩ : Ran result scope c A).Reaches keeps2 out)
    (frame : ∀ i, keeps1 i = true → s1.cells[i]? = run.store.cells[i]?)
    (sub : ∀ i, fewer i = true → keeps1 i = true ∧ keeps2 i = true) : run.Reaches fewer out :=
  let ⟨s, hc, hf, ht⟩ := reach
  ⟨s, hc, fun i hi => (hf i (sub i hi).2).trans (frame i (sub i hi).1), ht⟩

private theorem Ran.Reaches.mono {run : Ran result scope c A} {keeps fewer : Nat → Bool}
    {out : Outcome} (reach : run.Reaches keeps out) (sub : ∀ i, fewer i = true → keeps i = true) :
    run.Reaches fewer out :=
  reach.from (keeps1 := fun _ => true) (fun _ _ => rfl) fun _ hi => ⟨rfl, sub _ hi⟩

private theorem Ran.Reaches.abrupt {run : Ran result scope c A} {d : Code}
    {n : Store scope → World → d.lean → Option A} {keeps fewer : Nat → Bool}
    {sig : Signal} {st : State}
    (reach : (⟨run.store, run.kont.withNext n, run.answer⟩ : Ran result scope d A).Reaches keeps
      ⟨sig, st⟩)
    (abrupt : ∀ v, sig ≠ .normal v) (sub : ∀ i, fewer i = true → keeps i = true) :
    run.Reaches fewer ⟨sig, st⟩ := by
  obtain ⟨s, hc, hf, ht⟩ := reach
  refine ⟨s, hc, fun i hi => hf i (sub i hi), ?_⟩
  cases sig
  · exact absurd rfl (abrupt _)
  all_goals exact ht

private theorem Ran.Reaches.pop {run : Ran result scope c A} {d : Code} {x : d.lean}
    {keeps : Nat → Bool} {out : Outcome}
    (reach : (⟨(x, run.store), run.kont.under, run.answer⟩ : Ran result (d :: scope) c A).Reaches
      keeps out) : run.Reaches (fun i => keeps (i + 1)) out.pop := by
  obtain ⟨s, hc, hf, ht⟩ := reach
  refine ⟨s.2, by simp [Outcome.pop, State.pop, hc, Store.cells], fun _ hi => by
    simpa [Store.cells] using hf _ hi, ?_⟩
  obtain ⟨sig, _⟩ := out; cases sig <;> exact ht

private theorem sound_val {run : Ran result scope c A} {st : State}
    (hst : st.cells = run.store.cells) {ce : Core.Exp} {ctx : Ctx} (x : c.lean)
    (hev : ce.eval ctx st = some (.value (c.val x) st.tick))
    (hk : run.kont.next run.store st.world x = some run.answer) :
    ∃ out, ce.eval ctx st = some out ∧ (false = false → out.state.world = st.world) ∧
      run.Reaches (fun _ => true) out :=
  ⟨.value (c.val x) st.tick, hev, fun _ => rfl, run.store, hst, fun _ _ => rfl, x, rfl, hk⟩

variable {callees : List Callee}

private def SoundAt (setting : Setting callees) (t : Exp callees result scope c) : Prop :=
  t.ok = true → ∀ {A : Type} (run : Ran result scope c A) (st : State),
    st.cells = run.store.cells → t.den setting.ctx run.store st.world run.kont = some run.answer →
      ∃ out, t.erase.eval setting.ctx st = some out ∧
        (t.fx = false → out.state.world = st.world) ∧ run.Reaches t.keeps out

private theorem sound_letIn (setting : Setting callees) {d : Code} (name : Option String)
    (bound : Exp callees result scope c) (body : Exp callees result (c :: scope) d)
    (ihb : SoundAt setting bound) (ihbody : SoundAt setting body) :
    SoundAt setting (.letIn name bound body) := by
  intro hok _ run st hst h; obtain ⟨hok1, hok2⟩ := and_true_pair hok
  obtain ⟨⟨sig, st1⟩, h1, hw1, reach1⟩ := ihb hok1 ⟨run.store, _, run.answer⟩ st.tick hst h
  cases sig
  case normal =>
    obtain ⟨s1, hcells, hframe, x, rfl, hk⟩ := reach1
    dsimp only [Kont.withNext] at hk hcells hw1; rw [bindName_eq] at hk
    obtain ⟨out2, h2, hw2, reach2⟩ := ihbody hok2 ⟨(x, s1), run.kont.under, run.answer⟩
      (st1.push (c.val x)) (by simp only [State.push, hcells, Store.cells]) hk
    exact ⟨out2.pop, by simp only [Exp.erase, Core.Exp.eval, h1, h2, Option.map_some],
      fun hf => let ⟨hb, hbo⟩ := or_false_pair hf; (hw2 hbo).trans (hw1 hb),
      reach2.pop.from hframe fun _ hi => and_true_pair hi⟩
  all_goals
    exact ⟨_, by simp only [Exp.erase, Core.Exp.eval, h1], fun hf => hw1 (or_false_pair hf).1,
      reach1.abrupt (by simp) fun _ hi => (and_true_pair hi).1⟩

private theorem sound_assign (setting : Setting callees) (p : Place scope c)
    (rhs : Exp callees result scope c) (ih : SoundAt setting rhs) :
    SoundAt setting (.assign p rhs) := by
  intro hok _ run st hst h
  obtain ⟨⟨sig, st1⟩, h1, hw1, reach1⟩ := ih hok ⟨run.store, _, run.answer⟩ st.tick hst h
  cases sig
  case normal =>
    obtain ⟨s1, hcells, hframe, x, rfl, hk⟩ := reach1
    obtain ⟨s2, hr, hset, hframe2, hk2⟩ := p.setK_sound setting.ctx.width hcells x hk
    exact ⟨.value .unit { st1 with cells := s2.cells },
      by simp only [Exp.erase, Core.Exp.eval, h1, hr, hset, Option.map_some, Outcome.value],
      hw1, s2, rfl, fun i hi => by
        obtain ⟨hpi, hri⟩ := and_true_pair hi
        rw [hframe2 i (Ne.symm (bne_iff_ne.mp hpi)), hframe i hri], (), rfl, hk2⟩
  all_goals
    exact ⟨_, by simp only [Exp.erase, Core.Exp.eval, h1], hw1,
      reach1.abrupt (by simp) fun _ hi => (and_true_pair hi).2⟩

private theorem sound_seq (setting : Setting callees) {d : Code}
    (first : Exp callees result scope c) (second : Exp callees result scope d)
    (ihf : SoundAt setting first) (ihs : SoundAt setting second) :
    SoundAt setting (.seq first second) := by
  intro hok _ run st hst h; obtain ⟨hok1, hok2⟩ := and_true_pair hok
  obtain ⟨⟨sig, st1⟩, h1, hw1, reach1⟩ := ihf hok1 ⟨run.store, _, run.answer⟩ st.tick hst h
  cases sig
  case normal =>
    obtain ⟨s1, hcells, hframe, _, rfl, hk⟩ := reach1
    obtain ⟨out2, h2, hw2, reach2⟩ := ihs hok2 ⟨s1, run.kont, run.answer⟩ st1 hcells hk
    exact ⟨out2, by simp only [Exp.erase, Core.Exp.eval, h1, h2],
      fun hf => let ⟨h1f, h2f⟩ := or_false_pair hf; (hw2 h2f).trans (hw1 h1f),
      reach2.from hframe fun _ hi => and_true_pair hi⟩
  all_goals
    exact ⟨_, by simp only [Exp.erase, Core.Exp.eval, h1], fun hf => hw1 (or_false_pair hf).1,
      reach1.abrupt (by simp) fun _ hi => (and_true_pair hi).1⟩

private theorem sound_join (setting : Setting callees) {cs : List Code} (vars : Vars scope cs)
    (returns leaves world : Bool) (body : Exp callees result scope c) (ih : SoundAt setting body) :
    SoundAt setting (.join vars returns leaves world body) := by
  intro hok _ run st hst h
  obtain ⟨hkbc, hworld⟩ := and_true_pair hok; obtain ⟨hokb, hcov⟩ := and_true_pair hkbc
  have hworld : world = body.fx := beq_iff_eq.mp hworld
  rw [Exp.den, joinThen_eq] at h; obtain ⟨p, hp, hrest⟩ := Option.bind_eq_some_iff.mp h
  rw [Vars.unpick_eq] at hrest
  obtain ⟨⟨sig, stO⟩, he, hw, s1, hcells, hframe, ht⟩ := ih hokb ⟨run.store, _, p⟩ st hst hp
  have hwo : world = true ∨ stO.world = st.world :=
    match world, hworld with | true, _ => .inl rfl | false, hw' => .inr (hw hw'.symm)
  have same := vars.restore_tuple hcov fun i _ hi => hframe i hi
  refine ⟨⟨sig, stO⟩, he, hw, vars.restore (Tuple.toStore (Tuple.ofStore (vars.pick s1))) run.store,
    hcells.trans same.symm, fun i hi => by rw [same]; exact hframe i hi, ?_⟩
  cases sig <;> simp only [Kont.Takes] at ht ⊢
  case normal =>
    obtain ⟨x, hx, hk⟩ := ht; cases hk
    simp only [Carried.val_mk, afterJoin_next, Carried.world_mk _ hwo] at hrest
    exact ⟨x, hx, hrest⟩
  case ret =>
    obtain ⟨x, hx, hk⟩ := ht
    cases leaves <;> cases returns <;>
      simp only [joinRet, reduceCtorEq, pure, Option.some.injEq] at hk
    all_goals
      subst hk; refine ⟨x, hx, ?_⟩
      simp only [Carried.val_mk, Carried.world_mk _ hwo, afterJoin, Loop.afterLeave,
        Loop.afterIf] at hrest ⊢
      exact hrest
  all_goals
    cases leaves <;> simp only [joinLeave, reduceCtorEq, pure, Option.some.injEq] at ht
    subst ht
    simp only [Carried.val_mk, Carried.world_mk _ hwo, afterJoin, Loop.afterLeave] at hrest ⊢
    exact hrest

private theorem sound_loop (setting : Setting callees) {cs : List Code} {d : Code}
    (head : LoopHead scope) (vars : Vars scope cs)
    (body : Exp callees result (head.ty.code :: scope) d) (ih : SoundAt setting body) :
    SoundAt setting (.loop head vars body) := by
  intro hok _ run st hst h
  obtain ⟨hkbv, hworld⟩ := and_true_pair hok; obtain ⟨hokb, hcov⟩ := and_true_pair hkbv
  have hworld : head.world = body.fx := beq_iff_eq.mp hworld
  obtain ⟨⟨ret?, p⟩, hrun, hafter⟩ := Option.bind_eq_some_iff.mp h; rw [Vars.unpick_eq] at hafter
  have kept : head.world = false → ∀ q : Carried head.world (Tuple cs), q.world st.world = st.world :=
    fun hwd q => Carried.world_of_false hwd q st.world
  have agrees :=
    @Loop.Agrees.mk _ _ _ head.ty.counter (retCode head.returns result).data
      ⟨setting.ctx, head.ty, head.lo.erase, head.hi.erase, body.erase⟩ st
      (vars.frame head.world run.store st.world)
      ⟨⟨head.lo.den run.store, head.hi.den run.store⟩, head.limit,
        Carried.mk st.world (Tuple.ofStore (vars.pick run.store)),
        named head.name fun i q =>
          vars.unpick (Tuple.toStore q.val) run.store fun s' =>
            body.den setting.ctx (i, s') (q.world st.world) (Kont.loop vars head.returns head.world)⟩
      (by simp only [hst, Atom.evalScalar_erase, counter_toNat])
      (by simp only [hst, Atom.evalScalar_erase, counter_toNat])
      (fun x q st' _ _ hold step hstep => by
        have hw' : q.world st.world = st'.world := hold.2.symm
        simp only [named, Vars.unpick_eq, hw'] at hstep
        obtain ⟨out, he, hw, s2, hc2, hf2, ht⟩ :=
          ih hokb ⟨(x, _), Kont.loop vars head.returns head.world, step⟩
            (st'.push (.scalar head.ty (@Scalar.toNat _ head.ty.counter.toScalar x)))
            (by simp only [State.push, Store.cells, Vars.frame, hold.1, scalar_val, counter_toNat]) hstep
        have hcells : (vars.restore (Tuple.toStore (Tuple.ofStore (vars.pick s2.2)))
            run.store).cells = s2.2.cells :=
          vars.restore_tuple hcov fun j hj hk => by
            have h' := hf2 (j + 1) hk; simp only [Store.cells, List.getElem?_cons_succ] at h'
            rw [h', vars.restore_other hj]
        have hpop : out.state.pop.cells =
            (vars.restore (Tuple.toStore (Tuple.ofStore (vars.pick s2.2))) run.store).cells := by
          simp only [State.pop, hc2, Store.cells, List.tail_cons, hcells]
        have hworld' : out.state.world =
            (vars.frame head.world run.store st.world).worldOf
              (Carried.mk out.state.world (Tuple.ofStore (vars.pick s2.2))) := by
          refine (Carried.world_mk _ ?_).symm
          rcases Bool.eq_false_or_eq_true head.world with hwd | hwd
          · exact .inl hwd
          · exact .inr ((hw (hworld ▸ hwd)).trans (hw'.symm.trans (kept hwd q)))
        dsimp only; rw [he, Option.map_some]
        obtain ⟨sig, stO⟩ := out
        cases sig <;> simp only [Kont.Takes, Kont.loop] at ht
        case normal =>
          obtain ⟨_, _, hk⟩ := ht; cases hk
          exact ⟨by simpa [Vars.frame, Carried.val_mk] using hpop, hworld'⟩
        case brk | cont =>
          cases ht; exact ⟨by simpa [Vars.frame, Carried.val_mk] using hpop, hworld'⟩
        case ret =>
          obtain ⟨v, hv, hk⟩ := ht; obtain ⟨_, y, rfl, hval, _⟩ := retStep_some_eq hk
          simp only [Loop.StepAgrees, Outcome.pop]
          exact ⟨(hval.trans hv.symm).symm, by simpa [Vars.frame, Carried.val_mk] using hpop, hworld'⟩)
      ⟨by simp only [Vars.frame, Carried.val_mk, Tuple.toStore_ofStore,
          vars.restore_pick run.store fun _ _ => rfl, hst], (Carried.world_mk _ (.inr rfl)).symm⟩
  have exit :=
    @Loop.eval_agrees _ _ _ head.ty.counter (retCode head.returns result).data _ _ _ _ _ agrees hrun
  have frameAfter :
      ∀ i, (body.keeps (i + 1) && !vars.idxs.contains i) = true →
        (vars.restore (Tuple.toStore p.val) run.store).cells[i]? = run.store.cells[i]? :=
    fun _ hi => vars.restore_other (by simpa using (and_true_pair hi).2) _ _
  cases ret? with
  | none =>
    obtain ⟨stE, he, hold⟩ := exit; have hwE : p.world st.world = stE.world := hold.2.symm
    rw [hwE, afterLoop_none] at hafter
    exact ⟨_, he, fun hfx => hwE.symm.trans (kept (hworld.trans hfx) p), _, hold.1, frameAfter,
      (), rfl, hafter⟩
  | some v =>
    obtain ⟨stE, he, hold⟩ := exit; have hwE : p.world st.world = stE.world := hold.2.symm
    rw [hwE] at hafter
    by_cases hret : head.returns = true
    · rw [afterLoop_true hret v] at hafter
      exact ⟨_, he, fun hfx => hwE.symm.trans (kept (hworld.trans hfx) p), _, hold.1, frameAfter,
        cast (by simp [retCode, hret]) v, by simpa [Code.val] using retCode_val_cast hret v, hafter⟩
    · exact (cast (by rw [Bool.eq_false_iff.mpr hret]; rfl) v : Empty).elim

private theorem sound_ite (setting : Setting callees)
    (cond : Atom scope (Core.Scalar.code .bool)) (thenB elseB : Exp callees result scope c)
    (iht : SoundAt setting thenB) (ihe : SoundAt setting elseB) :
    SoundAt setting (.ite cond thenB elseB) := by
  intro hok _ run st hst h; obtain ⟨hok1, hok2⟩ := and_true_pair hok
  have hcond := hst ▸ cond.evalScalar_erase setting.ctx.width run.store
  cases hb : cond.den run.store <;>
    simp only [Exp.den, hb, Bool.false_eq_true, ite_false, ite_true] at h
  · obtain ⟨out, he, hw, reach⟩ := ihe hok2 run st.tick hst h
    exact ⟨out, by simp only [Exp.erase, Core.Exp.eval, hcond, hb, Core.Scalar.nat,
        Bool.false_eq_true, ite_false, he],
      fun hf => hw (or_false_pair hf).2, reach.mono fun _ hi => (and_true_pair hi).2⟩
  · obtain ⟨out, he, hw, reach⟩ := iht hok1 run st.tick hst h
    exact ⟨out, by simp only [Exp.erase, Core.Exp.eval, hcond, hb, Core.Scalar.nat, ite_true, he],
      fun hf => hw (or_false_pair hf).1, reach.mono fun _ hi => (and_true_pair hi).1⟩

private theorem eval_matchEnum_var {ctx : Ctx} {st : State} {i t : Nat} {val : Val}
    {arms : Core.ExpList} (hlt : i < st.cells.length)
    (hval : st.get ⟨st.cells.length - 1 - i, []⟩ = some (.enum t val)) :
    (Core.Exp.matchEnum (.var i) arms).eval ctx st =
      (arms.evalArm ctx t (st.tick.push val)).map Core.Outcome.pop := by
  simp only [Core.Exp.eval, resolve_var _ _ hlt, hval]

private theorem sound_armsCons (setting : Setting callees) {d e : Code} (v : Var scope e)
    (con : Ctor e d) (first : Exp callees result (d :: scope) c)
    (rest : Exp callees result scope c) (ihf : SoundAt setting first) (ihr : SoundAt setting rest) :
    SoundAt setting (.armsCons v con first rest) := by
  intro hok _ run st hst h
  obtain ⟨hkfr, hat⟩ := and_true_pair hok; obtain ⟨hokf, hokr⟩ := and_true_pair hkfr
  obtain ⟨hlt, hval⟩ := var_at_cells v hst
  rcases con.split (v.get run.store)
      (fun p => first.den setting.ctx (p, run.store) st.world run.kont.under)
      (fun x => rest.den setting.ctx (v.set run.store x) st.world run.kont) with
    ⟨p, hx, hcase⟩ | ⟨t, _, hne, hx, hcase⟩
  · simp only [Exp.den, hcase] at h
    obtain ⟨out, he, hw, reach⟩ := ihf hokf ⟨(p, run.store), run.kont.under, run.answer⟩
      (st.tick.push (d.val p)) (by simp only [State.push, State.tick, hst, Store.cells]) h
    exact ⟨out.pop, by rw [Exp.erase, eval_matchEnum_var hlt (hval.trans (congrArg some hx)),
        evalArm_pad, he, Option.map_some],
      fun hf => hw (or_false_pair hf).1, reach.pop.mono fun _ hi => (and_true_pair hi).1⟩
  · simp only [Exp.den, hcase, Var.set_get] at h
    obtain ⟨out, he, hw, reach⟩ := ihr hokr run st hst h
    refine ⟨out, ?_, fun hf => hw (or_false_pair hf).2, reach.mono fun _ hi => (and_true_pair hi).2⟩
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

/-- Where the denotation of a typed term gives an answer, run on a store and the world of a Core
state that holds its cells, the Core meaning of its erasure gives an outcome that reaches the
answer, and that leaves the world as it was when the term does not call it. -/
private theorem Exp.sound (setting : Setting callees) (t : Exp callees result scope c) :
    SoundAt setting t := by
  induction t with
  | atom a =>
    exact fun _ _ run st hst h => sound_val hst (a.den run.store)
      (by simp only [Exp.erase, Core.Exp.eval, hst, Atom.eval_erase, Option.map_some, Outcome.value]) h
  | bin _ _ _ _ =>
    intro _ _ run st hst h; obtain ⟨x, ha, hk⟩ := binK_some setting.ctx.width h
    exact sound_val hst x (by simp only [Exp.erase, Core.Exp.eval, hst, Atom.evalScalar_erase, ha,
      Option.map_some, Outcome.value]) hk
  | checked _ _ _ _ =>
    intro _ _ run st hst h; obtain ⟨x, ha, hk⟩ := checkedK_some setting.ctx.width h
    exact sound_val hst x (by simp only [Exp.erase, Core.Exp.eval, hst, Atom.evalScalar_erase, ha,
      Option.map_some, Outcome.value]) hk
  | un _ _ _ =>
    intro _ _ run st hst h; obtain ⟨x, ha, hk⟩ := unK_some setting.ctx.width h
    exact sound_val hst x (by simp only [Exp.erase, Core.Exp.eval, hst, Atom.evalScalar_erase, ha,
      Option.map_some, Outcome.value]) hk
  | read p =>
    intro _ _ run st hst h; obtain ⟨x, hr, hg, _, hk⟩ := p.getK_sound setting.ctx.width hst h
    exact sound_val hst x
      (by simp only [Exp.erase, Core.Exp.eval, hr, hg, Option.map_some, Outcome.value]) hk
  | @sliceOf _ _ _ path _ base located lo hi =>
    intro _ _ run st hst h; obtain ⟨x, hr, hg, _, hk⟩ := base.getK_sound setting.ctx.width hst h
    obtain ⟨hle, hk⟩ := bind_ite_throw (by simpa only [Op.span] using hk)
    obtain ⟨hs1, hs2⟩ := and_true_pair located
    have hs := base.resolve_static setting.ctx.width hs1 (pre := []) (by simpa using hst)
    simp only [List.length_nil, shiftPlace_zero, beq_iff_eq.mp hs2] at hs
    have hpath : base.path run.store = path := Option.some.inj (hr.symm.trans hs)
    rw [hpath] at hr hg; rw [arr_val] at hg
    have hlo := hst ▸ lo.evalScalar_erase setting.ctx.width run.store
    have hhi := hst ▸ hi.evalScalar_erase setting.ctx.width run.store
    have hlen : (Vector.toList x).length = _ := Vector.length_toList
    exact sound_val hst ({ start := lo.den run.store, len := hi.den run.store - lo.den run.store : Span })
      (by simp only [Exp.erase, Core.Exp.eval, hr, hlo, hhi, hg, Core.Scalar.nat, List.length_map,
        hlen, hle, and_self, ite_true]; rfl) hk
  | subspan _ sv lo hi =>
    intro _ _ run st hst h
    obtain ⟨hle, hk⟩ := bind_ite_throw (by simpa only [Exp.den, Op.subspan] using h)
    obtain ⟨hlt, hg⟩ := var_at_cells sv hst; rw [span_val] at hg
    have hlo := hst ▸ lo.evalScalar_erase setting.ctx.width run.store
    have hhi := hst ▸ hi.evalScalar_erase setting.ctx.width run.store
    exact sound_val hst
      ({ start := (sv.get run.store).start + lo.den run.store,
         len := hi.den run.store - lo.den run.store : Span })
      (by simp only [Exp.erase, Core.Exp.eval, resolve_var _ st hlt, hlo, hhi, hg,
        Core.Scalar.nat, hle]; rfl) hk
  | lenOf sv =>
    intro _ _ run st hst h; obtain ⟨hlt, hg⟩ := var_at_cells sv hst; rw [span_val] at hg
    exact sound_val hst (sv.get run.store).len
      (by simp only [Exp.erase, Core.Exp.eval, resolve_var _ st hlt, hg, Outcome.value]; rfl) h
  | mk shape args =>
    intro _ _ run st hst h; obtain ⟨z, hz, hk⟩ := shape.buildK_val _ _ h
    exact sound_val hst z (by simp only [Exp.erase, Core.Exp.eval, hst, Atoms.mapM_eval, hz,
      Option.map_some, Outcome.value]) hk
  | call g mem args =>
    intro hok _ run st hst h; obtain ⟨hdisj, h⟩ := withDisjoint_some h
    obtain ⟨xs, hk, after⟩ :=
      args.eval_erase setting.ctx (.fn g.sym) g.sig rfl g.paramsWf hok hdisj hst h
    obtain ⟨out, hout, hw⟩ := Option.bind_eq_some_iff.mp hk
    have hm := List.nil_append _ ▸ Fun.apply_agree xs (setting.agree.of_mem mem) hout st.world
    obtain ⟨s', hk', frame, _, heval⟩ := after _ out.finals hm rfl hw
    exact ⟨_, heval, fun _ => rfl, s', rfl, frame, out.result, rfl, hk'⟩
  | callFx g args =>
    intro hok _ run st hst h; obtain ⟨hdisj, h⟩ := withDisjoint_some h
    obtain ⟨xs, hk, after⟩ :=
      args.eval_erase setting.ctx g.callee g.sig g.sigParams g.paramsWf hok hdisj hst h
    obtain ⟨r, hr, hw⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨s', hk', frame, _, heval⟩ := after _ r.1.finals (Effect.call_some hr) rfl hw
    exact ⟨_, heval, nofun, s', rfl, frame, r.1.result, rfl, hk'⟩
  | letIn name bound body ihb ihbody => exact sound_letIn setting name bound body ihb ihbody
  | assign p rhs ih => exact sound_assign setting p rhs ih
  | seq first second ihf ihs => exact sound_seq setting first second ihf ihs
  | ite cond thenB elseB iht ihe => exact sound_ite setting cond thenB elseB iht ihe
  | armsCons v con first rest ihf ihr => exact sound_armsCons setting v con first rest ihf ihr
  | armsNil _ => exact fun _ _ _ _ _ h => by cases h
  | ctor con a =>
    exact fun _ _ run st hst h => sound_val hst (con.build (a.den run.store))
      (by simp only [Exp.erase, Core.Exp.eval, hst, Atom.eval_erase, con.build_val, Option.map_some]) h
  | join vars returns leaves world body ih => exact sound_join setting vars returns leaves world body ih
  | ret a =>
    exact fun _ _ run st hst h => ⟨⟨.ret (Code.val _ (a.den run.store)), st.tick⟩,
      by simp only [Exp.erase, Core.Exp.eval, hst, Atom.eval_erase, Option.map_some], fun _ => rfl,
      run.store, hst, fun _ _ => rfl, _, rfl, h⟩
  | brk | cont =>
    exact fun _ _ run st hst h => ⟨⟨_, st.tick⟩, rfl, fun _ => rfl, run.store, hst, fun _ _ => rfl, h⟩
  | guard pre dec body ih =>
    intro hok _ run st hst h
    change @_root_.ite _ (pre run.store) (dec run.store)
        (body.den setting.ctx run.store st.world run.kont) (throw ()) = _ at h
    split at h
    · exact ih hok run st hst h
    · cases h
  | loop head vars body ih => exact sound_loop setting head vars body ih

end Sound

/-! ## Width-fitting preservation (`Exp.den_fits`) -/

section Fits

variable {width : Width} {scope : List Code}

private theorem valFits_of_not_byRef {c : Code} (h : c.ty.isByRef = false) {x : c.lean} :
    ValFits width c x ↔ c.ty.admits width (c.val x) = true := by
  unfold ValFits; cases hty : c.ty <;> simp_all [Core.Ty.isByRef]

private theorem valFits_scalar {s : Core.Scalar} {x : s.code.lean} :
    ValFits width s.code x ↔ s.nat x < s.size width := by
  have hnot : s.code.ty.isByRef = false := by cases s <;> rfl
  have hty : s.code.ty = .scalar s := by cases s <;> rfl
  rw [valFits_of_not_byRef hnot, scalar_val, hty, Core.Ty.admits_scalar, decide_eq_true_eq]

private theorem valFits_nonUsize {s : Core.Scalar} (hs : s ≠ .usize) (x : s.code.lean) :
    ValFits width s.code x := by
  rw [valFits_scalar]
  have hle := size_w32_le s width
  cases s with
  | usize => exact absurd rfl hs
  | bool => cases x <;> simp [Core.Scalar.nat, Core.Scalar.size]
  | u64 => exact Nat.lt_of_lt_of_le (UInt64.toNat_lt_size x) hle
  | u8 => exact Nat.lt_of_lt_of_le (UInt8.toNat_lt_size x) hle
  | u32 => exact Nat.lt_of_lt_of_le (UInt32.toNat_lt_size x) hle
  | i64 | i32 => exact Nat.lt_of_lt_of_le x.toBitVec.isLt hle

private theorem valFits_arr_iff {c : Code} {n : Nat} {a : Arr c.lean n} :
    ValFits width (Code.arr c n) a ↔ ∀ e ∈ a.toList, c.ty.admits width (c.val e) = true := by
  change ((a.toList.map c.val).length == n && (a.toList.map c.val).all (c.ty.admits width)) = true ↔ _
  simp only [Bool.and_eq_true, List.length_map, Vector.length_toList, beq_self_eq_true, true_and,
    List.all_eq_true, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

private theorem valFits_slice_iff {c : Code} {x : (Code.slice c).lean} :
    ValFits width (Code.slice c) x ↔ ∀ e ∈ x.toList, c.ty.admits width (c.val e) = true := by
  change (x.toList.map c.val).all (c.ty.admits width) = true ↔ _; simp [List.all_eq_true]

private theorem usize_lt_pow_bits {n : Nat} (h : n < sizeMax + 1) : n < 2 ^ width.bits :=
  Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h (by simp [sizeMax])) (pow32_le width)

private theorem Var.get_fits {c : Code} :
    ∀ {scope : List Code} (v : Var scope c) {s : Store scope}, StoreFits width s → ValFits width c (v.get s)
  | _, .zero, _, hs => hs.1
  | _, .succ v, _, hs => v.get_fits hs.2

private theorem Var.set_fits {c : Code} :
    ∀ {scope : List Code} (v : Var scope c) {s : Store scope},
      StoreFits width s → {x : c.lean} → ValFits width c x → StoreFits width (v.set s x)
  | _, .zero, _, hs, _, hx => ⟨hx, hs.2⟩
  | _, .succ v, _, hs, _, hx => ⟨hs.1, v.set_fits hs.2 hx⟩

private theorem Atom.den_fits (width : Width) {c : Code} (a : Atom scope c) {s : Store scope}
    (hs : StoreFits width s) : ValFits width c (a.den s) := by
  cases a with
  | var v => exact v.get_fits hs
  | lit ty n fits =>
    have hval : ty.nat (ofNat ty n) = n := (Core.Val.scalar.inj (scalar_val ty _ ▸ ofNat_val ty fits)).2
    rw [valFits_scalar, Atom.den, hval]
    exact Nat.lt_of_lt_of_le fits (size_w32_le ty width)
  | unit => rfl

private theorem Atoms.store_fits (width : Width) :
    ∀ {cs : List Code} (args : Atoms scope cs) {s : Store scope},
      StoreFits width s → StoreFits width (args.store s)
  | [], .nil, _, _ => trivial
  | _ :: _, .cons a rest, _, hs => ⟨a.den_fits width hs, Atoms.store_fits width rest hs⟩

private theorem Vars.pick_fits :
    ∀ {cs : List Code} (vars : Vars scope cs) {s : Store scope},
      StoreFits width s → StoreFits width (vars.pick s)
  | _, .nil, _, _ => trivial
  | _, .cons _ v rest, _, hs => ⟨v.get_fits hs, rest.pick_fits hs⟩

private theorem Vars.restore_fits :
    ∀ {cs : List Code} (vars : Vars scope cs) {p : Store cs} {s : Store scope},
      StoreFits width p → StoreFits width s → StoreFits width (vars.restore p s)
  | _, .nil, _, _, _, hs => hs
  | _, .cons _ v rest, _, _, hp, hs => rest.restore_fits hp.2 (v.set_fits hs hp.1)

private theorem tyList_admitsAll_get? :
    ∀ {fields : Core.TyList} {elems : List Val} {idx : Nat} {ty : Core.Ty} {v : Val},
      fields.admitsAll width elems = true → fields.get? idx = some ty → elems[idx]? = some v →
      ty.admits width v = true
  | .cons _ _, _ :: _, 0, _, _, hadm, hget, helem => by simp_all [Core.TyList.admitsAll, Core.TyList.get?]
  | .cons _ _, _ :: _, _ + 1, _, _, hadm, hget, helem =>
    tyList_admitsAll_get? (and_true_pair hadm).2 hget helem

private theorem tyList_admitsAll_set :
    ∀ {fields : Core.TyList} {elems : List Val} {idx : Nat} {ty : Core.Ty} {v : Val},
      fields.admitsAll width elems = true → fields.get? idx = some ty → ty.admits width v = true →
      fields.admitsAll width (elems.set idx v) = true
  | .cons _ _, _ :: _, 0, _, _, hadm, hget, hv => by simp_all [Core.TyList.admitsAll, Core.TyList.get?]
  | .cons _ _, _ :: _, _ + 1, _, _, hadm, hget, hv => by
    obtain ⟨h1, h2⟩ := and_true_pair (by simpa [Core.TyList.admitsAll] using hadm)
    simp [Core.TyList.admitsAll, h1, tyList_admitsAll_set h2 hget hv]

private theorem tyList_admitsAll_ofList :
    ∀ {cs : List Code} (s : Store cs),
      cs.all (fun d => !d.ty.isByRef) = true → StoreFits width s →
      (Core.TyList.ofList (cs.map Code.ty)).admitsAll width s.cells = true
  | [], _, _, _ => rfl
  | _ :: _, (_, s), hby, hs => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hby
    simp only [List.map_cons, Core.TyList.ofList, Store.cells, Core.TyList.admitsAll, Bool.and_eq_true]
    exact ⟨(valFits_of_not_byRef hby.1).mp hs.1, tyList_admitsAll_ofList s hby.2 hs.2⟩

private theorem tyList_admitsAt_get? :
    ∀ {payloads : Core.TyList} {tag : Nat} {ty : Core.Ty} {v : Val},
      payloads.admitsAt width tag v = true → payloads.get? tag = some ty → ty.admits width v = true
  | .cons _ _, 0, _, _, hadm, hget => by cases hget; exact hadm
  | .cons _ ts, k + 1, _, _, hadm, hget => tyList_admitsAt_get? (payloads := ts) (tag := k) hadm hget

private theorem tyList_admitsAt_of_get? :
    ∀ {payloads : Core.TyList} {tag : Nat} {ty : Core.Ty} {v : Val},
      payloads.get? tag = some ty → ty.admits width v = true → payloads.admitsAt width tag v = true
  | .cons _ _, 0, _, _, hget, hv => by cases hget; exact hv
  | .cons _ ts, k + 1, _, _, hget, hv => tyList_admitsAt_of_get? (payloads := ts) (tag := k) hget hv

private theorem tyList_ofList_toList : ∀ l : Core.TyList, Core.TyList.ofList l.toList = l
  | .nil => rfl
  | .cons _ ts => congrArg _ (tyList_ofList_toList ts)

private theorem fieldTy_some {ty e : Core.Ty} {idx : Nat} (h : ty.fieldTy idx = some e) :
    ∃ fields linear, ty = .struct fields linear ∧ fields.get? idx = some e := by
  cases ty with | struct fields linear => exact ⟨fields, linear, rfl, h⟩ | _ => cases h

private theorem Field.get_fits {c d : Code} (f : Field c d) (hty : c.ty.fieldTy f.idx = some d.ty)
    (hnot : d.ty.isByRef = false) {x : c.lean} (hx : ValFits width c x) :
    ValFits width d (f.get x) := by
  obtain ⟨fields, linear, hcty, hget⟩ := fieldTy_some hty
  rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty] at hx
  have hval := f.get_val x
  cases hcv : c.val x <;> rw [hcv] at hx hval <;> try (cases hval; done)
  rename_i elems; simp only [Core.Val.get] at hval
  cases hge : elems[f.idx]? <;> rw [hge] at hval <;> try (cases hval; done)
  cases hval; exact (valFits_of_not_byRef hnot).mpr (tyList_admitsAll_get? hx hget hge)

private theorem valFits_of_set_field {c d : Code} {idx : Nat} (hty : c.ty.fieldTy idx = some d.ty)
    (hnot : d.ty.isByRef = false) {x : c.lean} (hx : ValFits width c x) {y : d.lean}
    (hy : ValFits width d y) {z : c.lean} (hz : (c.val x).set [idx] (d.val y) = some (c.val z)) :
    ValFits width c z := by
  obtain ⟨fields, linear, hcty, hget⟩ := fieldTy_some hty
  rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty] at hx ⊢
  rw [valFits_of_not_byRef hnot] at hy
  cases hcv : c.val x <;> rw [hcv] at hx hz <;> try (cases hz; done)
  simp only [Core.Val.set] at hz
  split at hz <;> simp only [Option.some.injEq, reduceCtorEq] at hz
  rw [← hz]; exact tyList_admitsAll_set hx hget hy

private theorem Fields.get_fits {c d : Code} (fs : Fields c d) (hty : fs.tyOk = true)
    {x : c.lean} (hx : ValFits width c x) : ValFits width d (fs.get x) := by
  induction fs with
  | nil => exact hx
  | cons _ f ih =>
    simp only [Fields.tyOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    exact f.get_fits hty.1.2 hty.2 (ih hty.1.1)

private theorem Fields.setK_fits {c d : Code} (fs : Fields c d) (hty : fs.tyOk = true)
    {x : c.lean} (hx : ValFits width c x) {y : d.lean} (hy : ValFits width d y) {A : Type}
    {P : A → Prop} {k : c.lean → Option A} {a : A}
    (hk : ∀ z, ValFits width c z → k z = some a → P a) (h : fs.setK x y k = some a) : P a := by
  induction fs generalizing A with
  | nil => exact hk y hy h
  | cons base f ih =>
    simp only [Fields.tyOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    obtain ⟨w, hw, hkw⟩ := f.setK_val (base.get x) y _ h
    exact ih hty.1.1 (valFits_of_set_field hty.1.2 hty.2 (base.get_fits hty.1.1 hx) hy hw) hk hkw

private theorem arr_get_fits {c : Code} {n : Nat} {a : Arr c.lean n} (hnot : c.ty.isByRef = false)
    (ha : ValFits width (Code.arr c n) a) {i : usize} (hi : i < n) : ValFits width c a[i] :=
  (valFits_of_not_byRef hnot).mpr
    (valFits_arr_iff.mp ha _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem hi)))

private theorem arr_set_fits {c : Code} {n : Nat} {a : Arr c.lean n} (hnot : c.ty.isByRef = false)
    (ha : ValFits width (Code.arr c n) a) {i : usize} (hi : i < n) (y : c.lean)
    (hy : ValFits width c y) : ValFits width (Code.arr c n) (a.set i y hi) := by
  refine valFits_arr_iff.mpr fun e he => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  rw [Vector.getElem_toList, Vector.getElem_set]
  split
  · exact (valFits_of_not_byRef hnot).mp hy
  · exact valFits_arr_iff.mp ha _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem _))

private theorem arr_splice_fits {c : Code} {n : Nat} {a : Arr c.lean n} {y : Slice c.lean}
    {a' : Arr c.lean n} {start len : Nat} (ha : ValFits width (Code.arr c n) a)
    (hy : ValFits width (Code.slice c) y)
    (heq : a'.toList = a.toList.take start ++ y.toList ++ a.toList.drop (start + len)) :
    ValFits width (Code.arr c n) a' := by
  refine valFits_arr_iff.mpr fun e he => ?_
  rw [heq] at he; simp only [List.mem_append] at he
  rcases he with (he | he) | he
  · exact valFits_arr_iff.mp ha _ (List.mem_of_mem_take he)
  · exact valFits_slice_iff.mp hy _ he
  · exact valFits_arr_iff.mp ha _ (List.mem_of_mem_drop he)

private theorem all_admits_of_arr {elem : Core.Ty} :
    ∀ {cs : List Code} (s : Store cs),
      (cs.all fun d => !d.ty.isByRef) = true → (∀ d ∈ cs, d.ty = elem) → StoreFits width s →
      s.cells.all (elem.admits width) = true
  | [], _, _, _, _ => rfl
  | d :: _, (_, s2), hby, hty, hs => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hby
    simp only [Store.cells, List.all_cons, Bool.and_eq_true]
    exact ⟨(hty d (by simp)) ▸ (valFits_of_not_byRef hby.1).mp hs.1,
      all_admits_of_arr s2 hby.2 (fun d' hd' => hty d' (by simp [hd'])) hs.2⟩

private theorem Shape.buildK_fits {cs : List Code} {c : Code} (shape : Shape cs c)
    (hty : Shape.tyOk cs c = true) {s : Store cs} (hs : StoreFits width s) {A : Type}
    {P : A → Prop} {k : c.lean → Option A} {a : A}
    (hk : ∀ z, ValFits width c z → k z = some a → P a) (h : shape.buildK s k = some a) : P a := by
  obtain ⟨z, hz, hkz⟩ := shape.buildK_val s k h; refine hk z ?_ hkz
  obtain ⟨hshape, hby⟩ := and_true_pair hty
  cases hcty : c.ty with
  | struct fields linear =>
    rw [hcty] at hshape; simp only [beq_iff_eq] at hshape
    rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, hz, Core.Ty.admits,
      show fields = Core.TyList.ofList (cs.map Code.ty) from by rw [← hshape, tyList_ofList_toList]]
    exact tyList_admitsAll_ofList s hby hs
  | arr elem n =>
    rw [hcty] at hshape; simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hshape
    rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, hz, Core.Ty.admits]
    simp [Store.length_cells, hshape.1, all_admits_of_arr s hby hshape.2 hs]
  | _ => rw [hcty] at hshape; cases hshape

private theorem Ctor.build_fits {c d : Code} (con : Ctor c d) (hty : Ctor.tyOk c d con.tag = true)
    {p : d.lean} (hp : ValFits width d p) : ValFits width c (con.build p) := by
  simp only [Ctor.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
  cases hcty : c.ty <;> rw [hcty] at hty <;> try (cases hty.1; done)
  rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, con.build_val, Core.Ty.admits]
  exact tyList_admitsAt_of_get? (beq_iff_eq.mp hty.1) ((valFits_of_not_byRef hty.2).mp hp)

private theorem Ctor.split_fits {c d : Code} (con : Ctor c d) (hty : Ctor.tyOk c d con.tag = true)
    {x : c.lean} (hx : ValFits width c x) {p : d.lean}
    (hp : c.val x = .enum con.tag (d.val p)) : ValFits width d p := by
  simp only [Ctor.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
  cases hcty : c.ty <;> rw [hcty] at hty <;> try (cases hty.1; done)
  rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, hp, Core.Ty.admits] at hx
  exact (valFits_of_not_byRef hty.2).mpr (tyList_admitsAt_get? hx (beq_iff_eq.mp hty.1))

private theorem binK_den_fits {A : Type} {op : BinOp} {s : Core.Scalar} {a b : s.code.lean}
    {k : (binResult op s).code.lean → Option A} {r : A} {P : A → Prop} (width : Width)
    (ha : ValFits width s.code a) (hb : ValFits width s.code b)
    (hk : ∀ x, ValFits width (binResult op s).code x → k x = some r → P r)
    (h : binK op s a b k = some r) : P r := by
  by_cases hres : binResult op s = .usize
  · have hs : s = .usize := by cases op <;> simp_all [binResult]
    subst hs; rw [valFits_scalar] at ha hb
    cases op with
    | add | sub | mul | div | mod =>
      simp only [binK, Op.add, Op.sub, Op.mul, Op.div, Op.mod, Scalar.toNat, Scalar.bound] at h
      obtain ⟨hc, hkr⟩ := bind_ite_throw h
      refine hk _ (valFits_scalar.mpr ?_) hkr
      simp only [Core.Scalar.nat, Core.Scalar.size] at ha hb ⊢
      first
      | exact usize_lt_pow_bits hc
      | omega
      | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
      | exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hc)) hb
    | _ => simp [binK, binResult] at h hres
  · obtain ⟨x, _, hkr⟩ := binK_some width h; exact hk x (valFits_nonUsize hres x) hkr

private theorem valFits_checked_usize_ok {n : usize} (h : n < 2 ^ width.bits) :
    ValFits width (checkedResult .usize) (.ok n) := by
  simp [ValFits, Code.ty, Code.val, Data.ty, Data.toVal, Core.Ty.admits, Core.TyList.admitsAt,
    Core.Scalar.size, h]

private theorem checkedK_den_fits {A : Type} {op : CheckedOp} {s : Core.Scalar} {a b : s.code.lean}
    {k : (checkedResult s).lean → Option A} {r : A} {P : A → Prop} (width : Width)
    (ha : ValFits width s.code a)
    (hk : ∀ x, ValFits width (checkedResult s) x → k x = some r → P r)
    (h : checkedK op s a b k = some r) : P r := by
  by_cases hs : s = .usize
  · subst hs; rw [valFits_scalar] at ha
    cases op <;> simp only [checkedK] at h
    case add | mul =>
      obtain ⟨hc, hkr⟩ := bind_ite_throw (by simpa only [Op.add, Op.mul, Scalar.toNat, Scalar.bound, id] using h)
      exact hk (.ok _) (valFits_checked_usize_ok (usize_lt_pow_bits hc)) hkr
    case sub =>
      split at h
      · exact hk (.ok _) (valFits_checked_usize_ok (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha)) h
      · exact hk (.err ()) rfl h
  · obtain ⟨x, _, hkr⟩ := checkedK_some width h; refine hk x ?_ hkr; unfold ValFits
    cases s with
    | usize => exact absurd rfl hs
    | _ =>
      cases x with
      | err _ => simp_all [Code.ty, Code.val, Data.ty, Data.toVal, Core.Ty.admits, Core.TyList.admitsAt]
      | ok v =>
        have hv := valFits_scalar.mp (@valFits_nonUsize width _ hs v)
        simp_all [Code.ty, Code.val, Data.ty, Data.toVal, Core.Ty.admits, Core.TyList.admitsAt,
          Core.Scalar.nat, Core.Scalar.size]

private theorem unK_den_fits {A : Type} {op : UnOp} {s : Core.Scalar} {a : s.code.lean}
    {k : (unResult op s).code.lean → Option A} {r : A} {P : A → Prop} (width : Width)
    (hk : ∀ x, ValFits width (unResult op s).code x → k x = some r → P r)
    (h : unK op s a k = some r) : P r := by
  by_cases hres : unResult op s = .usize
  · have h32 := pow32_le width
    cases op with
    | not => cases s <;> simp_all [unResult, unK]
    | toU64 | toU8 | toU8W => simp_all [unResult]
    | convW t =>
      have : t = .usize := by simpa [unResult] using hres
      subst this; cases s <;> simp [unK] at h
    | toUsize =>
      cases s <;> simp only [unK] at h <;> try (cases h; done)
      · obtain ⟨hc, hkr⟩ := bind_ite_throw (by simpa only [Op.wordToUsize] using h)
        exact hk _ (valFits_scalar.mpr (by
          simpa only [unResult, Core.Scalar.nat, Core.Scalar.size] using
            usize_lt_pow_bits (width := width) (by simp only [sizeMax] at hc ⊢; omega))) hkr
      · have : a.toNat < 256 := a.toNat_lt_size
        exact hk _ (valFits_scalar.mpr (by simp only [Core.Scalar.nat, Core.Scalar.size]; omega)) h
    | conv t =>
      have : t = .usize := by simpa [unResult] using hres
      subst this; cases s <;> simp only [unK] at h <;> try (cases h; done)
      · obtain ⟨hc, hkr⟩ := bind_ite_throw (by simpa only [Op.i64ToUsize] using h)
        exact hk _ (valFits_scalar.mpr (by
          simpa only [unResult, Core.Scalar.nat, Core.Scalar.size] using
            usize_lt_pow_bits (width := width) (by simp only [sizeMax] at hc ⊢; omega))) hkr
      · have : a.toNat < 4294967296 := a.toNat_lt_size
        exact hk _ (valFits_scalar.mpr (by simp only [Core.Scalar.nat, Core.Scalar.size]; omega)) h
      · obtain ⟨hc, hkr⟩ := bind_ite_throw (by simpa only [Op.i32ToUsize] using h)
        have := Int32.toInt_lt a
        exact hk _ (valFits_scalar.mpr (by simp only [Core.Scalar.nat, Core.Scalar.size]; omega)) hkr
  · obtain ⟨x, _, hkr⟩ := unK_some width h; exact hk x (valFits_nonUsize hres x) hkr

private theorem Place.getK_fits {c : Code} (p : Place scope c) (hty : p.tyOk = true)
    {s : Store scope} (hs : StoreFits width s) {A : Type} {P : A → Prop} {k : c.lean → Option A}
    {a : A} (hk : ∀ x, ValFits width c x → k x = some a → P a) (h : p.getK s k = some a) : P a := by
  induction p generalizing A with
  | var _ v => exact hk _ (v.get_fits hs) h
  | deref _ _ target _ => exact hk _ (target.get_fits hs) h
  | field _ f ih =>
    simp only [Place.tyOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    exact ih hty.1.1 (fun _ hx => hk _ (f.get_fits hty.1.2 hty.2 hx)) h
  | elem _ _ ih =>
    simp only [Place.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    exact ih hty.1 (fun _ harr hka => by
      obtain ⟨hlt, hkx⟩ := bind_dite_throw (by simpa only [Op.idx] using hka)
      exact hk _ (arr_get_fits hty.2 harr hlt) hkx) h
  | span _ _ base fs _ _ =>
    simp only [Place.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    obtain ⟨_, hin, hkx⟩ := bind_guard_dite (by simpa only [Place.getK, Op.spanIdx, Op.idx] using h)
    exact hk _ (arr_get_fits hty.2 (fs.get_fits hty.1 (base.get_fits hs)) hin) hkx

private theorem Place.setK_fits {c : Code} (p : Place scope c) (hty : p.tyOk = true)
    {s : Store scope} (hs : StoreFits width s) {y : c.lean} (hy : ValFits width c y) {A : Type}
    {P : A → Prop} {k : Store scope → Option A} {a : A}
    (hk : ∀ s', StoreFits width s' → k s' = some a → P a) (h : p.setK s y k = some a) : P a := by
  induction p generalizing A with
  | var _ v => exact hk _ (v.set_fits hs hy) h
  | deref _ _ target _ => exact hk _ (target.set_fits hs hy) h
  | field base f ih =>
    simp only [Place.tyOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    exact base.getK_fits hty.1.1 hs (fun x hx hkx =>
      let ⟨_, hz, hkz⟩ := f.setK_val x y _ hkx
      ih hty.1.1 (valFits_of_set_field hty.1.2 hty.2 hx hy hz) hk hkz) h
  | elem base _ ih =>
    simp only [Place.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    exact base.getK_fits hty.1 hs (fun _ harr hka => by
      obtain ⟨hlt, hkz⟩ := bind_dite_throw (by simpa only [Op.set] using hka)
      exact ih hty.1 (arr_set_fits hty.2 harr hlt y hy) hk hkz) h
  | span _ _ base fs _ _ =>
    simp only [Place.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    obtain ⟨_, hin, hk1⟩ := bind_guard_dite (by simpa only [Place.setK, Op.spanSet, Op.set] using h)
    exact fs.setK_fits hty.1 (base.get_fits hs)
      (arr_set_fits hty.2 (fs.get_fits hty.1 (base.get_fits hs)) hin y hy)
      (fun _ hz => hk _ (base.set_fits hs hz)) hk1

private theorem Args.storeK_fits :
    ∀ {ps : List Param} (args : Args scope ps),
      args.tyOk = true → ∀ {s : Store scope}, StoreFits width s →
      ∀ {A : Type} {P : A → Prop} {k : Store (Param.codes ps) → Option A} {a : A},
        (∀ xs, StoreFits width xs → k xs = some a → P a) → args.storeK s k = some a → P a
  | _, .nil, _, _, _, _, _, _, _, hk, h => hk () trivial h
  | _, .val a rest, hty, _, hs, _, _, _, _, hk, h =>
    rest.storeK_fits hty hs (fun xs hxs => hk (a.den _, xs) ⟨a.den_fits width hs, hxs⟩) h
  | _, .ref _ p rest, hty, _, hs, _, _, _, _, hk, h =>
    let ⟨hp, hr⟩ := and_true_pair hty
    p.getK_fits (and_true_pair hp).1 hs
      (fun x hx => rest.storeK_fits hr hs (fun xs hxs => hk (x, xs) ⟨hx, hxs⟩)) h
  | _, .span _ _ base fs _ rest, hty, _, hs, _, _, _, _, hk, h => by
    obtain ⟨hp, hr⟩ := and_true_pair hty
    obtain ⟨x, hx, hk1⟩ := Option.bind_eq_some_iff.mp h
    have hxf : ValFits width (Code.slice _) x := by
      obtain ⟨-, rfl⟩ := Op.sliceArr_eq_some.mp hx
      exact valFits_slice_iff.mpr fun e he =>
        valFits_arr_iff.mp (fs.get_fits (and_true_pair hp).1 (base.get_fits hs)) e
          (List.mem_of_mem_drop (List.mem_of_mem_take he))
    exact rest.storeK_fits hr hs (fun xs hxs => hk (x, xs) ⟨hxf, hxs⟩) hk1

private theorem Args.writeK_fits {s0 : Store scope} :
    ∀ {ps : List Param} (args : Args scope ps),
      args.tyOk = true → ∀ {s : Store scope} {fs : Store (Param.finals ps)},
        StoreFits width s → StoreFits width fs →
        ∀ {B : Type} {P : B → Prop} {k : Store scope → Option B} {b : B},
          (∀ s', StoreFits width s' → k s' = some b → P b) →
          args.writeK s0 s fs k = some b → P b
  | _, .nil, _, _, _, hs, _, _, _, _, _, hk, h => hk _ hs h
  | _, .val _ rest, hty, _, _, hs, hfs, _, _, _, _, hk, h => rest.writeK_fits hty hs hfs hk h
  | _, .ref false _ rest, hty, _, _, hs, hfs, _, _, _, _, hk, h
  | _, .span false _ _ _ _ rest, hty, _, _, hs, hfs, _, _, _, _, hk, h =>
    rest.writeK_fits (and_true_pair hty).2 hs hfs hk h
  | _, .ref true p rest, hty, _, _, hs, hfs, _, _, _, _, hk, h =>
    let ⟨hp, hr⟩ := and_true_pair hty
    p.setK_fits (and_true_pair hp).1 hs hfs.1 (fun _ hs1 => rest.writeK_fits hr hs1 hfs.2 hk) h
  | _, .span true _ base fs _ rest, hty, _, _, hs, hfs, _, _, _, _, hk, h => by
    obtain ⟨hp, hr⟩ := and_true_pair hty
    obtain ⟨a', ha', hk1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, ha''⟩ := Op.splice_eq_some.mp ha'
    exact fs.setK_fits (and_true_pair hp).1 (base.get_fits hs)
      (arr_splice_fits (fs.get_fits (and_true_pair hp).1 (base.get_fits hs)) hfs.1 (by rw [← ha'']; rfl))
      (fun _ hz => rest.writeK_fits hr (base.set_fits hs hz) hfs.2 hk) hk1

private theorem admitsPassed_of_not_byRef {ty : Core.Ty} (h : ty.isByRef = false) {v : Val} :
    Core.Ty.admitsPassed width ty v = ty.admits width v := by
  cases ty <;> simp_all [Core.Ty.isByRef, Core.Ty.admitsPassed]

private theorem admitsPassed_slice_iff {e : Bool} {c : Code} {x : (Code.slice c).lean} :
    (Core.Ty.slice e c.ty).admitsPassed width ((Code.slice c).val x) = true ↔
      ValFits width (Code.slice c) x := by
  simp only [Core.Ty.admitsPassed, slice_val, valFits_slice_iff, List.all_eq_true, List.mem_map,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

private def Param.okForCall : Param → Prop
  | .val c => c.ty.isByRef = false
  | .ref _ c inner _ => c.ty.isByRef = false ∧ inner = c
  | .slice _ elem inner _ => inner = Code.slice elem

private theorem param_admitsPassed_iff {p : Param} {x : p.code.lean} (h : p.okForCall) :
    p.ty.admitsPassed width (p.code.val x) = true ↔ ValFits width p.code x := by
  cases p with
  | val _ => simp only [Param.ty, Param.code, admitsPassed_of_not_byRef h]; exact (valFits_of_not_byRef h).symm
  | ref _ _ _ _ => exact (valFits_of_not_byRef h.1).symm
  | slice _ _ _ _ => exact admitsPassed_slice_iff

private theorem Args.params_okForCall :
    ∀ {ps : List Param} (args : Args scope ps),
      Param.wf ps = true → args.tyOk = true → ∀ p ∈ ps, p.okForCall
  | _, .nil, _, _, _, h => by cases h
  | _, .val _ rest, wf, hty, _, h => by
    simp only [Param.wf, List.all_cons, Param.byValueOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    exact (List.mem_cons.mp h).elim (fun h => h ▸ wf.1) (rest.params_okForCall wf.2 hty _)
  | _, .ref _ _ rest, wf, hty, _, h => by
    simp only [Param.wf, List.all_cons, Args.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf hty
    exact (List.mem_cons.mp h).elim (fun h => h ▸ ⟨hty.1.2, rfl⟩) (rest.params_okForCall wf.2 hty.2 _)
  | _, .span _ _ _ _ _ rest, wf, hty, _, h => by
    simp only [Param.wf, List.all_cons, Args.tyOk, Bool.and_eq_true] at wf hty
    exact (List.mem_cons.mp h).elim (fun h => h ▸ rfl) (rest.params_okForCall wf.2 hty.2 _)

private theorem admitsArgList_of_storeFits (width : Width) :
    ∀ {ps : List Param} (xs : Store (Param.codes ps)),
      (∀ p ∈ ps, p.okForCall) → StoreFits width xs →
      Core.admitsArgList width (ps.map Param.ty) xs.cells = true
  | [], _, _, _ => rfl
  | p :: _, xs, hnr, hxs => by
    simp only [List.map_cons, Param.cells_codes, Core.admitsArgList, Bool.and_eq_true]
    exact ⟨(param_admitsPassed_iff (hnr p (.head _))).mpr hxs.1,
      admitsArgList_of_storeFits width xs.2 (fun q hq => hnr q (.tail _ hq)) hxs.2⟩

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
    obtain ⟨hnb, heq⟩ := hnr _ (.head _); subst inner
    have hfs : fs.cells = c.val fs.1 :: Store.cells (codes := Param.finals ps) fs.2 := rfl
    simp only [List.map_cons, Param.ty, Param.cells_codes, Core.admitsFinalList,
      Core.Ty.isExclusive, ↓reduceIte, hfs, Core.Ty.admitsPassed, Bool.and_eq_true] at hadm
    exact ⟨(valFits_of_not_byRef hnb).mpr hadm.1.1,
      finals_fits_of_admitsFinalList width xs.2 fs.2 (fun q hq => hnr q (.tail _ hq)) hadm.2⟩
  | .slice true e inner _ :: ps, xs, fs, hnr, hadm => by
    have heq : inner = Code.slice e := hnr _ (.head _); subst inner
    have hfs : fs.cells = (Code.slice e).val fs.1 :: Store.cells (codes := Param.finals ps) fs.2 := rfl
    simp only [List.map_cons, Param.ty, Param.cells_codes, Core.admitsFinalList,
      Core.Ty.isExclusive, ↓reduceIte, hfs, Bool.and_eq_true] at hadm
    exact ⟨admitsPassed_slice_iff.mp hadm.1.1,
      finals_fits_of_admitsFinalList width xs.2 fs.2 (fun q hq => hnr q (.tail _ hq)) hadm.2⟩

private theorem valFits_span_sub {c : Code} {exclusive : Bool} {path : Core.Path} {s : Store scope}
    (hs : StoreFits width s) (start lo : Nat) (hi : Atom scope (Core.Scalar.code .usize)) :
    ValFits width (Code.span exclusive path c) ({ start := start, len := hi.den s - lo : Span }) :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (valFits_scalar.mp (hi.den_fits width hs))

private theorem counter_ofNat_fits (width : Width) :
    ∀ (ty : Core.Scalar) {hi : ty.code.lean}, ValFits width ty.code hi → ∀ (i : Nat),
      i < ty.nat hi → ValFits width ty.code (@Counter.ofNat _ ty.counter i)
  | .usize, _, hhi, _, hlt => valFits_scalar.mpr (Nat.lt_trans hlt (valFits_scalar.mp hhi))
  | .u8, _, _, _, _ | .u32, _, _, _, _ | .u64, _, _, _, _ | .i32, _, _, _, _ | .i64, _, _, _, _
  | .bool, _, _, _, _ => valFits_nonUsize (by decide) _

private theorem iterate_fits {α ρ β : Type} [Counter α] {Inv : β → Prop} {RetFits : ρ → Prop}
    (body : α → β → Option (Loop.Step ρ β)) :
    ∀ (count lo : Nat) (s : β) {ret? : Option ρ} {p : β},
      (∀ i s', lo ≤ i → i < lo + count → Inv s' →
        ∀ step, body (Counter.ofNat i) s' = some step →
          match step with | .next s'' | .brk s'' => Inv s'' | .ret v s'' => RetFits v ∧ Inv s'') →
      Inv s →
      Loop.iterate (fun i s => body (Counter.ofNat i) s) count lo s = some (ret?, p) →
      Inv p ∧ (∀ v, ret? = some v → RetFits v)
  | 0, _, s, _, _, _, hinv, h => by cases h; exact ⟨hinv, nofun⟩
  | count + 1, lo, s, _, _, hstep, hinv, h => by
    simp only [Loop.iterate] at h
    cases hb : body (Counter.ofNat lo) s with
    | none => rw [hb] at h; cases h
    | some step =>
      rw [hb] at h; have hs' := hstep lo s (Nat.le_refl _) (by omega) hinv step hb
      cases step with
      | next s'' =>
        exact iterate_fits body count (lo + 1) s'' (fun i s' _ _ => hstep i s' (by omega) (by omega))
          hs' h
      | brk _ => cases h; exact ⟨hs', nofun⟩
      | ret _ _ => cases h; exact ⟨hs'.2, fun _ hv => by cases hv; exact hs'.1⟩

/-- A continuation preserves `P` when every branch (`ret`, `brk`, `cont`, `next`) fed a fitting
store and value produces an answer satisfying `P`. -/
private structure Kont.PreservesFits (width : Width) {result : Code} {scope : List Code} {c : Code}
    {A : Type} (k : Kont result scope c A) (P : A → Prop) : Prop where
  ret : ∀ s w x a, StoreFits width s → ValFits width result x → k.ret s w x = some a → P a
  brk : ∀ s w a, StoreFits width s → k.brk s w = some a → P a
  cont : ∀ s w a, StoreFits width s → k.cont s w = some a → P a
  next : ∀ s w x a, StoreFits width s → ValFits width c x → k.next s w x = some a → P a

private theorem Kont.PreservesFits.under {result c d : Code} {A : Type}
    {k : Kont result scope c A} {P : A → Prop} (hk : k.PreservesFits width P) :
    (k.under (d := d)).PreservesFits width P :=
  ⟨fun _ _ _ _ hs hx => hk.ret _ _ _ _ hs.2 hx, fun _ _ _ hs => hk.brk _ _ _ hs.2,
    fun _ _ _ hs => hk.cont _ _ _ hs.2, fun _ _ _ _ hs hx => hk.next _ _ _ _ hs.2 hx⟩

private theorem Kont.PreservesFits.withNext {result c d : Code} {A : Type}
    {k : Kont result scope c A} {P : A → Prop} (hk : k.PreservesFits width P)
    {n : Store scope → World → d.lean → Option A}
    (hn : ∀ s w x a, StoreFits width s → ValFits width d x → n s w x = some a → P a) :
    (k.withNext n).PreservesFits width P :=
  ⟨hk.ret, hk.brk, hk.cont, hn⟩

/-- Whether a joined branch's carried value fits `width`. -/
private def JoinValFits (width : Width) {result c : Code} :
    (returns leaves : Bool) → joinVal returns leaves result c → Prop
  | _, true, .inl (.ret x) | true, false, .inl x => ValFits width result x
  | _, true, .inl .brk | _, true, .inl .cont => True
  | _, true, .inr x | true, false, .inr x | false, false, x => ValFits width c x

private theorem join_fits_post {result c : Code} {cs : List Code} {A : Type} {P : A → Prop}
    (vars : Vars scope cs) (returns leaves world : Bool) {s : Store scope}
    (hs : StoreFits width s) {k : Kont result scope c A} (hk : k.PreservesFits width P)
    (w : World) (p : Carried world (joinVal returns leaves result c × Tuple cs))
    (hp : StoreFits width (Tuple.toStore p.val.2) ∧ JoinValFits width returns leaves p.val.1)
    {a : A}
    (hrest : afterJoin returns leaves p.val.1
      (k.ret (vars.restore (Tuple.toStore p.val.2) s) (p.world w))
      (k.brk (vars.restore (Tuple.toStore p.val.2) s) (p.world w))
      (k.cont (vars.restore (Tuple.toStore p.val.2) s) (p.world w))
      (k.next (vars.restore (Tuple.toStore p.val.2) s) (p.world w)) = some a) : P a := by
  have hs' := vars.restore_fits hp.1 hs; obtain ⟨_, hp1⟩ := hp
  cases leaves <;> cases returns
  · exact hk.next _ _ _ _ hs' hp1 hrest
  · rcases h : p.val.1 with _ | _ <;> rw [h] at hp1 hrest
    · exact hk.ret _ _ _ _ hs' hp1 hrest
    · exact hk.next _ _ _ _ hs' hp1 hrest
  all_goals
    rcases h : p.val.1 with (_ | _ | _) | _ <;> rw [h] at hp1 hrest
    · exact hk.ret _ _ _ _ hs' hp1 hrest
    · exact hk.brk _ _ _ hs' hrest
    · exact hk.cont _ _ _ hs' hrest
    · exact hk.next _ _ _ _ hs' hp1 hrest

private def FitsAt {callees : List Callee} {result : Code} (ctx : Ctx) {scope : List Code}
    {c : Code} (t : Exp callees result scope c) : Prop :=
  t.fitsOk = true →
    ∀ {A : Type} {P : A → Prop} {s : Store scope} {w : World} {k : Kont result scope c A} {a : A},
      StoreFits ctx.width s → k.PreservesFits ctx.width P → t.den ctx s w k = some a → P a

private theorem den_fits_join {callees : List Callee} {result : Code} {ctx : Ctx}
    {cs : List Code} {c : Code} (vars : Vars scope cs) (returns leaves world : Bool)
    (body : Exp callees result scope c) (ih : FitsAt ctx body) :
    FitsAt ctx (.join vars returns leaves world body) := by
  intro hf _ _ s w _ _ hs hk h
  rw [Exp.den, joinThen_eq] at h; obtain ⟨p, hp, hrest⟩ := Option.bind_eq_some_iff.mp h
  rw [Vars.unpick_eq] at hrest
  have hpick : ∀ {s' : Store scope}, StoreFits ctx.width s' →
      StoreFits ctx.width (Tuple.toStore (Tuple.ofStore (vars.pick s'))) := fun hs' => by
    simpa [Tuple.toStore_ofStore] using vars.pick_fits hs'
  have hpfit : StoreFits ctx.width (Tuple.toStore p.val.2) ∧
      JoinValFits ctx.width returns leaves p.val.1 :=
    ih hf
      (P := fun q : Carried world (joinVal returns leaves result c × Tuple cs) =>
        StoreFits ctx.width (Tuple.toStore q.val.2) ∧ JoinValFits ctx.width returns leaves q.val.1)
      (k := Kont.join vars returns leaves world) hs ⟨fun s' _ x _ hs' hx hret => by
        change joinRet _ _ _ _ = some _ at hret
        cases leaves <;> cases returns <;>
          simp only [joinRet, reduceCtorEq, pure, Option.some.injEq] at hret
        all_goals subst hret; simp only [Carried.val_mk]; exact ⟨hpick hs', hx⟩,
      fun s' _ _ hs' hbrk => by
        change joinLeave _ _ _ = some _ at hbrk
        cases leaves <;> simp only [joinLeave, reduceCtorEq, pure, Option.some.injEq] at hbrk
        subst hbrk; simp only [Carried.val_mk]; exact ⟨hpick hs', trivial⟩,
      fun s' _ _ hs' hcnt => by
        change joinLeave _ _ _ = some _ at hcnt
        cases leaves <;> simp only [joinLeave, reduceCtorEq, pure, Option.some.injEq] at hcnt
        subst hcnt; simp only [Carried.val_mk]; exact ⟨hpick hs', trivial⟩,
      fun s' _ x _ hs' hx hnxt => by
        cases hnxt; simp only [Carried.val_mk]; refine ⟨hpick hs', ?_⟩
        cases leaves <;> cases returns <;> exact hx⟩ hp
  exact join_fits_post vars returns leaves world hs hk w p hpfit hrest

private theorem den_fits_loop {callees : List Callee} {result : Code} {ctx : Ctx}
    {cs : List Code} {d : Code} (head : LoopHead scope) (vars : Vars scope cs)
    (body : Exp callees result (head.ty.code :: scope) d) (ih : FitsAt ctx body) :
    FitsAt ctx (.loop head vars body) := by
  intro hf _ _ s w k _ hs hk h
  obtain ⟨⟨ret?, p⟩, hrun, hafter⟩ := Option.bind_eq_some_iff.mp h; rw [Vars.unpick_eq] at hafter
  simp only [Loop.run] at hrun; split at hrun <;> try (cases hrun; done)
  letI := head.ty.counter
  have hpick : ∀ {s' : Store (head.ty.code :: scope)}, StoreFits ctx.width s' →
      StoreFits ctx.width (Tuple.toStore (Tuple.ofStore (vars.pick s'.2))) := fun hs' => by
    simpa [Tuple.toStore_ofStore] using vars.pick_fits hs'.2
  let Inv := fun q : Carried head.world (Tuple cs) => StoreFits ctx.width (Tuple.toStore q.val)
  let RetFits := fun v : (retCode head.returns result).lean =>
    ∀ hret : head.returns = true, ValFits ctx.width result (cast (by simp [retCode, hret]) v)
  let LoopP : Loop.Step (retCode head.returns result).lean (Carried head.world (Tuple cs)) → Prop
    | .next s'' | .brk s'' => Inv s'' | .ret v s'' => RetFits v ∧ Inv s''
  have hkp : (Kont.loop (d := head.ty.code) (e := d) vars head.returns head.world).PreservesFits
      ctx.width LoopP :=
    ⟨fun s' _ x _ hs' hx hret => by
      obtain ⟨_, _, rfl, _, hcast⟩ := retStep_some_eq hret
      exact ⟨fun _ => by rwa [hcast], by simpa [Inv, Carried.val_mk] using hpick hs'⟩,
    fun s' _ _ hs' hbrk => by cases hbrk; simpa [LoopP, Inv, Carried.val_mk] using hpick hs',
    fun s' _ _ hs' hcnt => by cases hcnt; simpa [LoopP, Inv, Carried.val_mk] using hpick hs',
    fun s' _ _ _ hs' _ hnxt => by cases hnxt; simpa [LoopP, Inv, Carried.val_mk] using hpick hs'⟩
  have ⟨hpfit, hretfit⟩ := iterate_fits (Inv := Inv) (RetFits := RetFits)
    (named head.name fun i q => vars.unpick (Tuple.toStore q.val) s fun s' =>
      body.den ctx (i, s') (q.world w) (Kont.loop vars head.returns head.world))
    _ _ _ (fun i q _ hhi_lt hq step hstep => by
      simp only [named, Vars.unpick_eq] at hstep
      have hcnt := counter_ofNat_fits ctx.width head.ty (head.hi.den_fits _ hs) i
        (lt_of_lt_of_eq (Nat.lt_of_lt_of_le hhi_lt (by omega)) (counter_toNat _ _))
      have hres : LoopP step := ih hf ⟨hcnt, vars.restore_fits hq hs⟩ hkp hstep
      cases step <;> exact hres)
    (by simpa [Inv, Carried.val_mk, Tuple.toStore_ofStore] using vars.pick_fits hs) hrun
  have hs' := vars.restore_fits hpfit hs
  cases ret? with
  | none => rw [afterLoop_none] at hafter; exact hk.next _ _ () _ hs' rfl hafter
  | some v =>
    by_cases hret : head.returns = true
    · rw [afterLoop_true hret v] at hafter; exact hk.ret _ _ _ _ hs' (hretfit v rfl hret) hafter
    · exact (cast (by rw [Bool.eq_false_iff.mpr hret]; rfl) v : Empty).elim

/-- Running a well-typed term on a fitting store with fitting callees and context preserves any
postcondition `P` satisfied by its continuations on fitting inputs. -/
private theorem Exp.den_fits {callees : List Callee} {result : Code} {ctx : Ctx}
    (hagree : CalleesAgreeFits ctx.width ctx.env callees) (hctx : CtxFits ctx)
    {scope : List Code} {c : Code} (t : Exp callees result scope c) : FitsAt ctx t := by
  induction t with
  | atom a => exact fun _ _ _ _ _ _ _ hs hk h => hk.next _ _ _ _ hs (a.den_fits _ hs) h
  | bin _ _ a b =>
    exact fun _ _ _ _ _ _ _ hs hk h => binK_den_fits ctx.width (a.den_fits _ hs) (b.den_fits _ hs)
      (fun _ hx => hk.next _ _ _ _ hs hx) h
  | checked _ _ a _ =>
    exact fun _ _ _ _ _ _ _ hs hk h =>
      checkedK_den_fits ctx.width (a.den_fits _ hs) (fun _ hx => hk.next _ _ _ _ hs hx) h
  | un _ _ _ =>
    exact fun _ _ _ _ _ _ _ hs hk h => unK_den_fits ctx.width (fun _ hx => hk.next _ _ _ _ hs hx) h
  | read p =>
    exact fun hf _ _ _ _ _ _ hs hk h => p.getK_fits hf hs (fun _ hx => hk.next _ _ _ _ hs hx) h
  | sliceOf _ base _ _ hi =>
    exact fun hf _ _ _ _ _ _ hs hk h => base.getK_fits hf hs (fun _ _ hka => by
      obtain ⟨_, hkx⟩ := bind_ite_throw (by simpa only [Op.span] using hka)
      exact hk.next _ _ _ _ hs (valFits_span_sub (c := _) hs _ _ hi) hkx) h
  | subspan _ _ _ hi =>
    intro _ _ _ _ _ _ _ hs hk h
    obtain ⟨_, hkx⟩ := bind_ite_throw (by simpa only [Exp.den, Op.subspan] using h)
    exact hk.next _ _ _ _ hs (valFits_span_sub hs _ _ hi) hkx
  | lenOf sv =>
    intro _ _ _ _ _ _ _ hs hk h
    have hsv := sv.get_fits hs; unfold ValFits at hsv; dsimp [Code.span] at hsv
    exact hk.next _ _ _ _ hs (valFits_scalar.mpr hsv) h
  | mk shape args =>
    exact fun hf _ _ _ _ _ _ hs hk h =>
      shape.buildK_fits hf (Atoms.store_fits ctx.width args hs) (fun _ hz => hk.next _ _ _ _ hs hz) h
  | call g mem args =>
    intro hf _ _ _ w _ _ hs hk h; obtain ⟨_, h⟩ := withDisjoint_some h
    refine args.storeK_fits hf hs (fun xs hxs hkx => ?_) h
    obtain ⟨out, hout, hw⟩ := Option.bind_eq_some_iff.mp hkx
    obtain ⟨hres, hfin⟩ := (Fun.apply_agreeFits xs hxs (hagree.of_mem mem) hout w).2
    exact args.writeK_fits hf hs hfin (fun s' hs' => hk.next s' _ _ _ hs' hres) hw
  | callFx g args =>
    intro hf _ _ _ _ _ _ hs hk h; obtain ⟨_, h⟩ := withDisjoint_some h
    simp only [Exp.fitsOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hf
    refine args.storeK_fits hf.2 hs (fun xs hxs hkx => ?_) h
    obtain ⟨r, hr, hw⟩ := Option.bind_eq_some_iff.mp hkx
    have hnr := args.params_okForCall g.paramsWf hf.2
    have hadm := hctx g.callee g.sig xs.cells _ _
      (by simpa [Core.Sig.admitsArgs, g.sigParams] using admitsArgList_of_storeFits ctx.width xs hnr hxs)
      (Effect.call_some hr)
    simp only [Core.Sig.admitsResult, Bool.and_eq_true, g.sigParams, hf.1.1] at hadm
    exact args.writeK_fits hf.2 hs
      (finals_fits_of_admitsFinalList ctx.width xs r.1.finals hnr hadm.2)
      (fun s' hs' => hk.next s' _ _ _ hs' ((valFits_of_not_byRef hf.1.2).mpr hadm.1)) hw
  | letIn _ _ _ ihb ihbody =>
    exact fun hf _ _ _ _ _ _ hs hk h =>
      let ⟨hf1, hf2⟩ := and_true_pair hf
      ihb hf1 hs (hk.withNext fun s' _ x _ hs' hx hkx => by
        rw [bindName_eq] at hkx; exact ihbody hf2 ⟨hx, hs'⟩ hk.under hkx) h
  | assign p _ ih =>
    exact fun hf _ _ _ _ _ _ hs hk h =>
      let ⟨hfp, hfr⟩ := and_true_pair hf
      ih hfr hs (hk.withNext fun _ _ _ _ hs' hx =>
        p.setK_fits hfp hs' hx fun s'' hs'' => hk.next s'' _ () _ hs'' rfl) h
  | seq _ _ ihf ihs =>
    exact fun hf _ _ _ _ _ _ hs hk h =>
      let ⟨hf1, hf2⟩ := and_true_pair hf
      ihf hf1 hs (hk.withNext fun _ _ _ _ hs' _ => ihs hf2 hs' hk) h
  | ite _ _ _ iht ihe =>
    intro hf _ _ _ _ _ _ hs hk h; obtain ⟨hf1, hf2⟩ := and_true_pair hf
    simp only [Exp.den] at h; split at h
    · exact iht hf1 hs hk h
    · exact ihe hf2 hs hk h
  | armsCons v con first rest ihf ihr =>
    intro hf _ _ s w k _ hs hk h
    obtain ⟨hfc, hfr⟩ := and_true_pair hf; obtain ⟨hfcon, hff⟩ := and_true_pair hfc
    rcases con.split (v.get s)
        (fun p => first.den ctx (p, s) w k.under) (fun x => rest.den ctx (v.set s x) w k) with
      ⟨_, hx, hcase⟩ | ⟨_, _, _, _, hcase⟩
    · simp only [Exp.den, hcase] at h
      exact ihf hff ⟨con.split_fits hfcon (v.get_fits hs) hx, hs⟩ hk.under h
    · simp only [Exp.den, hcase, Var.set_get] at h; exact ihr hfr hs hk h
  | armsNil _ => exact fun _ _ _ _ _ _ _ _ _ h => by cases h
  | ctor con a =>
    exact fun hf _ _ _ _ _ _ hs hk h => hk.next _ _ _ _ hs (con.build_fits hf (a.den_fits _ hs)) h
  | join vars returns leaves world body ih => exact den_fits_join vars returns leaves world body ih
  | ret a => exact fun _ _ _ _ _ _ _ hs hk h => hk.ret _ _ _ _ hs (a.den_fits _ hs) h
  | brk => exact fun _ _ _ _ _ _ _ hs hk h => hk.brk _ _ _ hs h
  | cont => exact fun _ _ _ _ _ _ _ hs hk h => hk.cont _ _ _ hs h
  | guard pre dec body ih =>
    intro hf _ _ s w k _ hs hk h
    change @_root_.ite _ (pre s) (dec s) (body.den ctx s w k) (throw ()) = _ at h
    split at h
    · exact ih hf hs hk h
    · cases h
  | loop head vars body ih => exact den_fits_loop head vars body ih

end Fits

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
    let ⟨a, b, h⟩ := Store.revOnto_surj as (bs := c :: bs) s
    ⟨(b.1, a), b.2, h⟩

private theorem Store.revOnto_fits {width : Width} :
    ∀ {as bs : List Code} {a : Store as} {b : Store bs},
      StoreFits width a → StoreFits width b → StoreFits width (Store.revOnto a b)
  | [], _, _, _, _, hb => hb
  | _ :: _, _, _, _, ha, hb => Store.revOnto_fits (bs := _ :: _) ha.2 ⟨ha.1, hb⟩

private theorem Store.fits_of_revOnto {width : Width} :
    ∀ {as bs : List Code} {a : Store as} {b : Store bs},
      StoreFits width (Store.revOnto a b) → StoreFits width a ∧ StoreFits width b
  | [], _, _, _, h => ⟨trivial, h⟩
  | _ :: _, _, _, _, h =>
    let ⟨ha2, h1, hb⟩ := Store.fits_of_revOnto (bs := _ :: _) h
    ⟨⟨h1, ha2⟩, hb⟩

private theorem entryCells_byVal {ty : Core.Ty} {tys : List Core.Ty} {v : Val} {vs : List Val}
    {next : Nat} (h : ty.isByRef = false) :
    Core.entryCells (ty :: tys) (v :: vs) next =
      (Core.entryCells tys vs next).map fun l => ⟨v :: l.params, l.targets⟩ := by
  cases ty <;> first | rfl | cases h

private theorem entryCells_params :
    ∀ (ps : List Param) (xs : Store (Param.codes ps)) (next : Nat),
      Param.wf ps = true → Param.Enters ps xs →
        Core.entryCells (ps.map Param.ty) xs.cells next =
          some ⟨(Param.cellsOf ps next xs).cells, (Param.targetsOf ps xs).cells⟩
  | [], _, _, _, _ => rfl
  | .val _ :: ps, xs, next, wf, enters => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true, Param.byValueOk, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    rw [Param.cells_codes xs, List.map_cons, Param.ty, entryCells_byVal wf.1,
      entryCells_params ps xs.2 next wf.2 enters]; rfl
  | .ref .. :: ps, xs, next, wf, enters => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    rw [Param.cells_codes xs]
    simp only [List.map_cons, Param.ty, Core.entryCells,
      entryCells_params ps xs.2 (next + 1) wf.2 enters.2, Param.cellsOf, Param.targetsOf,
      Store.cells, enters.1, Code.ref, Param.code, Param.cellCodes, Param.targetCodes, Code.val,
      Option.map_some]; rfl
  | .slice _ elem _ _ :: ps, xs, next, wf, enters => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    have hcells :
        xs.cells = .agg (xs.1.toList.map elem.val) :: Store.cells (codes := Param.codes ps) xs.2 := rfl
    have ht :
        (Param.targetsOf (.slice _ elem _ _ :: ps) xs).cells =
          .agg (xs.1.toList.map elem.val) :: (Param.targetsOf ps xs.2).cells :=
      congrArg (· :: _) enters.1
    rw [hcells, ht]
    simp only [List.map_cons, Param.ty, Core.entryCells,
      entryCells_params ps xs.2 (next + 1) wf.2 enters.2, Param.cellsOf, Store.cells, Code.span,
      Param.cellCodes, Code.val, List.length_map, Option.map_some]; rfl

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
    have later := finalValues_params st ps (next + 1) t.2 wf.2 fun j hj => by
      rw [show next + 1 + j = next + (j + 1) by omega]
      exact ht (j + 1) (by simp only [List.length_cons]; omega)
    have h0 := ht 0 (by simp)
    cases e <;> simp only [List.map_cons, Param.ty, Core.finalValues, Core.Ty.isByRef,
      Core.Ty.isExclusive, ite_true, Bool.false_eq_true, ite_false, Nat.add_zero] at h0 ⊢
    · exact later
    · simp only [h0, later, List.getElem?_cons_zero]; rfl

private theorem cellAt_targets {st : State} {P T : List Val}
    (h : st.cells = P.reverseAux (T.reverseAux [])) : ∀ j, j < T.length → st.cellAt j = T[j]? := by
  intro j hj
  simp only [State.cellAt, h, List.reverseAux_eq, List.append_nil, List.length_append,
    List.length_reverse]
  rw [ite_eq_left (by omega), List.getElem?_append_right (by simp; omega),
    List.getElem?_reverse (by simp; omega)]
  congr 1; simp only [List.length_reverse]; omega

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
  | .ref .. :: ps, next, xs, hxs => ⟨rfl, cellsOf_fits width ps (next + 1) xs.2 hxs.2⟩
  | .slice .. :: ps, next, xs, hxs =>
    ⟨Nat.lt_of_le_of_lt xs.1.bounded (usize_lt_pow_bits (Nat.lt_succ_self _)),
      cellsOf_fits width ps (next + 1) xs.2 hxs.2⟩

private theorem Param.targetsOf_fits (width : Width) :
    ∀ (ps : List Param) (xs : Store (Param.codes ps)),
      Param.TargetsFit width ps xs → StoreFits width (Param.targetsOf ps xs)
  | [], _, _ => trivial
  | .val _ :: ps, xs, h => targetsOf_fits width ps xs.2 h
  | .ref .. :: ps, xs, h | .slice .. :: ps, xs, h => ⟨h.1, targetsOf_fits width ps xs.2 h.2⟩

private theorem Param.finalsOf_fits {width : Width} :
    ∀ (ps : List Param) (t : Store (Param.targetCodes ps)),
      StoreFits width t → StoreFits width (Param.finalsOf ps t)
  | [], _, _ => trivial
  | .val _ :: ps, t, ht => finalsOf_fits ps t ht
  | .ref false .. :: ps, t, ht | .slice false .. :: ps, t, ht => finalsOf_fits ps t.2 ht.2
  | .ref true .. :: ps, t, ht | .slice true .. :: ps, t, ht => ⟨ht.1, finalsOf_fits ps t.2 ht.2⟩

private theorem Exp.call_body {callees : List Callee} {result : Code} (setting : Setting callees)
    {params : List Param} {body : Exp callees result (entryScope params) result} {fn : Core.Fn}
    (erases : Erases fn params body)
    {T : Type} {finish : result.lean → Store (Param.finals params) → World → T}
    (xs : Store (Param.codes params)) (enters : Param.Enters params xs) (world : World)
    {answer : T}
    (h : body.den setting.ctx (entryStore params xs) world
        (Kont.body result _ fun x s w => exitK params s fun fs => finish x fs w) = some answer) :
    ∃ (x : result.lean) (fs : Store (Param.finals params)) (after : World),
      Core.Fn.meaning setting.ctx fn xs.cells world = some ⟨result.val x, fs.cells, after⟩ ∧
        (body.fx = false → after = world) ∧ finish x fs after = answer := by
  have hstart :
      (entryStore params xs).cells =
        (Param.cellsOf params 0 xs).cells.reverse ++ (Param.targetsOf params xs).cells.reverse := by
    have h2 := Store.revOnto_cells (bs := []) (Param.targetsOf params xs) ()
    exact (Store.revOnto_cells _ _).trans (by rw [h2]; simp [List.reverseAux_eq, Store.cells])
  obtain ⟨⟨sig, stO⟩, heval, hw, s', hcells, _, ht⟩ :=
    body.sound setting erases.joins ⟨entryStore params xs, _, answer⟩ ⟨_, world, 0⟩ hstart.symm h
  obtain ⟨P, R, rfl⟩ := Store.revOnto_surj _ s'; obtain ⟨Tg, _, rfl⟩ := Store.revOnto_surj _ R
  have hfin := finalValues_params stO params 0 Tg erases.wf fun j hj => by
    rw [Nat.zero_add]
    exact cellAt_targets (P := P.cells)
      (hcells.trans ((Store.revOnto_cells P _).trans (by rw [Store.revOnto_cells]; rfl))) j hj
  simp only [Core.Fn.meaning, erases.sig, entryCells_params params xs 0 erases.wf enters,
    erases.erasure, heval, hfin]
  cases sig <;> simp only [Kont.Takes] at ht
  all_goals
    first
    | (obtain ⟨x, rfl, hx⟩ := ht
       simp only [exitK, Store.unrevK_revOnto] at hx
       exact ⟨x, _, _, rfl, hw, Option.some.inj hx⟩)
    | cases ht

private theorem Exp.call_body_fits {callees : List Callee} {result : Code} {ctx : Ctx}
    {params : List Param} {body : Exp callees result (entryScope params) result}
    (hagree : CalleesAgreeFits ctx.width ctx.env callees) (hctx : CtxFits ctx)
    (hfits : body.fitsOk = true) {T : Type} {P : T → Prop}
    {finish : result.lean → Store (Param.finals params) → World → T}
    (hfinish : ∀ x fs w, ValFits ctx.width result x → StoreFits ctx.width fs → P (finish x fs w))
    (xs : Store (Param.codes params)) (hxs : StoreFits ctx.width xs)
    (htargets : Param.TargetsFit ctx.width params xs) (world : World) {answer : T}
    (h : body.den ctx (entryStore params xs) world
        (Kont.body result _ fun x s w => exitK params s fun fs => finish x fs w) = some answer) :
    P answer := by
  have hentry : StoreFits ctx.width (entryStore params xs) :=
    Store.revOnto_fits (Param.cellsOf_fits ctx.width params 0 xs hxs)
      (Store.revOnto_fits (Param.targetsOf_fits ctx.width params xs htargets) trivial)
  have hbranch : ∀ (s : Store (entryScope params)) (w : World) (x : result.lean) (a : T),
      StoreFits ctx.width s → ValFits ctx.width result x →
      pure (exitK params s fun fs => finish x fs w) = some a → P a := by
    intro s w x a hs hx ha
    obtain ⟨_, R, rfl⟩ := Store.revOnto_surj _ s; obtain ⟨Tg, _, rfl⟩ := Store.revOnto_surj _ R
    simp only [exitK, Store.unrevK_revOnto, pure, Option.some.injEq] at ha
    rw [← ha]
    exact hfinish x _ w hx
      (Param.finalsOf_fits params Tg (Store.fits_of_revOnto (Store.fits_of_revOnto hs).2).1)
  exact body.den_fits hagree hctx hfits hentry
    ⟨hbranch, (fun _ _ _ _ h => by cases h), (fun _ _ _ _ h => by cases h), hbranch⟩ h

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
  obtain ⟨x, fs, after, hm, hw, rfl⟩ :=
    Exp.call_body setting erases
      (finish := fun x fs _ => Tuple.ofStore (cs := result :: Param.finals params) (x, fs))
      xs enters world hans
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
  obtain ⟨x, fs, after, hm, -, rfl⟩ :=
    Exp.call_body setting erases
      (finish := fun x fs w => OutFx.mk (cs := result :: Param.finals params) (x, fs) w)
      xs enters world hans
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
        ValFits setting.ctx.width result o.result ∧ StoreFits setting.ctx.width o.finals :=
  ⟨Exp.agrees setting erases pure xs enters world hsome, fun _ ho =>
    Exp.call_body_fits hagree hctx hfits
      (P := fun o => ValFits setting.ctx.width result o.result ∧ StoreFits setting.ctx.width o.finals)
      (fun x fs _ hx hfs => by
        simpa [Out.result, Out.finals, Tuple.toStore_ofStore (cs := result :: Param.finals params) (x, fs)]
          using And.intro hx hfs)
      xs hxs htargets world ho⟩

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
          StoreFits setting.ctx.width (OutFx.store o).2 :=
  ⟨Exp.agreesFx setting erases xs enters world hsome, fun _ ho =>
    Exp.call_body_fits hagree hctx hfits
      (P := fun (o : OutFx (result :: Param.finals params)) =>
        ValFits setting.ctx.width result (OutFx.store o).1 ∧
          StoreFits setting.ctx.width (OutFx.store o).2)
      (fun x fs w hx hfs => by
        simpa [OutFx.store_mk (cs := result :: Param.finals params) (x, fs) w] using And.intro hx hfs)
      xs hxs htargets world ho⟩

end Millipede.Typed
