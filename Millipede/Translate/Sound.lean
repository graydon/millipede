module

public import Millipede.Translate.SoundScalar

/-!
# Soundness of the typed denotation

`Exp.sound` proves that whenever the denotation of a typed term produces a result, the Core
meaning of the term's erasure produces its encoding. `Exp.den_fits` proves orthogonally that when
the store, callees, and context fit a target width, every value produced by the denotation fits
that width. Both theorems are instantiated from one parametric CPS invariant algebra `DenAlg`
without sharing preconditions.

## Theorem map

- `CpsWP` and `CpsLens` provide the CPS weakest-precondition and optic algebra.
- `binK_wp`, `checkedK_wp`, and `unK_wp` relate scalar operations to Core, and `binK_fits_wp`,
  `checkedK_fits_wp`, and `unK_fits_wp` derive width-fitting directly from them.
- `PlaceAlg` and `Place.optic_wp` prove one parametric place optic unifying `Place.soundLens` and
  `Place.fitsLens` across all five place constructors orthogonally.
- `ArgsWalkAlg`, `Args.walk_wp`, and `Args.runCall` prove one parametric call-argument walker
  unifying soundness and width-fitting for `Args.storeK` and `Args.writeK` orthogonally.
- `TypedExit`, `AbruptExit`, `Kont.accepts`, `Kont.join_afterJoin`, `Kont.loop_step`, and
  `afterLoop_accepts` factor continuation acceptance across joins and loops.
- `DenAlg` and `Exp.den_hoare` prove one parametric structural CPS Hoare theorem over all control
  flow; `soundDenAlg` and `fitsDenAlg` instantiate `Exp.sound` and `Exp.den_fits`.
- `Setting`, `Erases`, `FnBodyCall`, and `BodyFitsPre` package function-body obligations for the
  public theorems `Exp.agrees`, `Exp.agreesFx`, `Exp.agrees_fits`, `Exp.agreesFx_fits`, and
  `Fun.via_agree` invoked by `mp def` and the test suite.
-/

namespace Millipede.Typed

open Millipede.Core (Val State Outcome Signal Ctx Width BinOp CheckedOp UnOp)

/-! ## Values, stores, and width fitting -/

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

/-- Updating a variable preserves every cell at any other de Bruijn index. -/
private theorem Var.set_frame {scope : List Code} {c : Code} (v : Var scope c) (s : Store scope)
    (val : c.lean) : ∀ {i : Nat}, i ≠ v.idx → (v.set s val).cells[i]? = s.cells[i]? := by
  intro _ hi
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

/-- A slice fits at `width` if and only if every element's encoding is admitted at `c.ty`. -/
private theorem valFits_slice_iff {width : Width} {c : Code} {x : (Code.slice c).lean} :
    ValFits width (Code.slice c) x ↔ ∀ e ∈ x.toList, c.ty.admits width (c.val e) = true := by
  change (x.toList.map c.val).all (c.ty.admits width) = true ↔ _
  simp [List.all_eq_true]

/-- An array fits at `width` if and only if every element's encoding is admitted at `c.ty`. -/
private theorem valFits_arr_iff {width : Width} {c : Code} {n : Nat} {a : (Code.arr c n).lean} :
    ValFits width (Code.arr c n) a ↔ ∀ e ∈ a.toList, c.ty.admits width (c.val e) = true := by
  have hlen : (Vector.toList a).length = n := Vector.length_toList
  change
    ((a.toList.map c.val).length == n && (a.toList.map c.val).all (c.ty.admits width)) = true ↔ _
  simp [List.all_eq_true, hlen]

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

/-! ## CPS weakest preconditions and optics -/

/-- A guarded `pure` that returns `some a` guarantees its guard holds and `v = a`. -/
private theorem ite_throw_eq_some {α : Type} {P : Prop} [Decidable P] {v a : α}
    (h : (if P then (pure v : Option α) else throw ()) = some a) : P ∧ v = a := by
  split at h <;> simp_all [pure, throw, throwThe, MonadExceptOf.throw]

/-- A CPS computation `m` satisfies `CpsWP m P` when any `some a` result of `m k` satisfies
`post a` whenever `k` establishes `post a` on every input satisfying `P`. -/
private def CpsWP {α A : Type} (m : (α → Option A) → Option A) (P : α → Prop) : Prop :=
  ∀ (post : A → Prop) (k : α → Option A) (a : A),
    (∀ x, P x → k x = some a → post a) → m k = some a → post a

/-- Extracts an existential witness `x` satisfying `P` and `k x = some a` from a `CpsWP`
derivation. -/
private theorem CpsWP.elim {α A : Type} {m : (α → Option A) → Option A} {P : α → Prop}
    (h : CpsWP m P) : ∀ {k : α → Option A} {a : A}, m k = some a → ∃ x, P x ∧ k x = some a :=
  fun {k a} hm => h (fun a' => ∃ x, P x ∧ k x = some a') k a (fun x hx hkx => ⟨x, hx, hkx⟩) hm

/-- Builds a `CpsWP` specification from an existential witness lemma for `m`. -/
private theorem CpsWP.of_elim {α A : Type} {m : (α → Option A) → Option A} {P : α → Prop}
    (h : ∀ (k : α → Option A) {a : A}, m k = some a → ∃ x, P x ∧ k x = some a) : CpsWP m P :=
  fun _ k _ hk hm =>
    let ⟨x, hx, hkx⟩ := h k hm
    hk x hx hkx

/-- Weakens the postcondition predicate of a `CpsWP` specification. -/
private theorem CpsWP.weaken {α A : Type} {P Q : α → Prop} {m : (α → Option A) → Option A}
    (hm : CpsWP m P) (h : ∀ x, P x → Q x) : CpsWP m Q := fun post k a hk =>
  hm post k a fun x hx => hk x (h x hx)

/-- Passing a value satisfying `P` directly to its continuation satisfies `CpsWP`. -/
private theorem CpsWP.pure {α A : Type} {P : α → Prop} {x : α} (hx : P x) :
    CpsWP (A := A) (fun k => k x) P := fun _ _ _ hk => hk x hx

/-- The always-failing CPS computation `fun _ => none` vacuously satisfies `CpsWP`. -/
private theorem CpsWP.none {α A : Type} {P : α → Prop} : CpsWP (A := A) (fun _ => none) P :=
  fun _ _ _ hk h => by cases h

/-- Binding an `Option` computation whose `some` results satisfy `P` satisfies `CpsWP`. -/
private theorem CpsWP.bind_opt {α A : Type} {P : α → Prop} {mx : Option α}
    (hmx : ∀ x, mx = some x → P x) : CpsWP (A := A) (fun k => bind mx k) P := by
  intro _ _ _ hk h
  obtain ⟨x, hx, hkx⟩ := Option.bind_eq_some_iff.mp h
  exact hk x (hmx x hx) hkx

/-- Binding a dependent guarded `pure` satisfies `CpsWP` when the guard implies `P (v hg)`. -/
private theorem CpsWP.dguard {α A : Type} {G : Prop} [Decidable G] {P : α → Prop} {v : G → α}
    (hv : ∀ hg : G, P (v hg)) :
    CpsWP (A := A) (fun k => bind (if h : G then (Pure.pure (v h) : Option α) else throw ()) k) P :=
  CpsWP.bind_opt fun _ hx => by
    split at hx
    · simp only [Pure.pure, Option.some.injEq] at hx
      subst hx
      exact hv ‹_›
    · cases hx

/-- Binding a guarded `pure` satisfies `CpsWP` when the guard implies `P v`. -/
private theorem CpsWP.guard {α A : Type} {G : Prop} [Decidable G] {P : α → Prop} {v : α}
    (hv : G → P v) :
    CpsWP (A := A) (fun k => bind (if G then (Pure.pure v : Option α) else throw ()) k) P :=
  CpsWP.dguard hv

/-- Sequences two CPS computations in `CpsWP`. -/
private theorem CpsWP.comp {α β A : Type} {P : α → Prop} {m : (α → Option A) → Option A}
    (hm : CpsWP m P) :
    ∀ {Q : β → Prop} {f : α → (β → Option A) → Option A},
      (∀ x, P x → CpsWP (f x) Q) → CpsWP (fun k => m fun x => f x k) Q :=
  fun hf post k a hk => hm post _ a fun x hx => hf x hx post k a hk

/-- Post-composes a pure function `g` onto a CPS computation in `CpsWP`. -/
private theorem CpsWP.map {α β A : Type} {P : α → Prop} {m : (α → Option A) → Option A}
    (hm : CpsWP m P) :
    ∀ {Q : β → Prop} {g : α → β}, (∀ x, P x → Q (g x)) → CpsWP (fun k => m fun x => k (g x)) Q :=
  fun hg => hm.comp fun x hx => CpsWP.pure (hg x hx)

/-- Composable CPS optic laws for a read/write pair `(getK, setK)` between container `S` and
focus `T` under read postcondition `GetP` and write postcondition `SetP`. This is proof-only
evidence. -/
private structure CpsLens {S T : Type} (getK : {A : Type} → S → (T → Option A) → Option A)
    (setK : {A : Type} → S → T → (S → Option A) → Option A) (GetP : S → T → Prop)
    (SetP : S → T → S → Prop) : Prop where
  /-- reading `s` satisfies `GetP s` -/
  getWP : ∀ {A : Type} (s : S), CpsWP (A := A) (getK s) (GetP s)
  /-- updating `s` with `y` satisfies `SetP s y` -/
  setWP : ∀ {A : Type} (s : S) (y : T), CpsWP (A := A) (setK s y) (SetP s y)

/-- Weakens the read and write postconditions of a `CpsLens`. -/
private theorem CpsLens.weaken {S T : Type} {getK : {A : Type} → S → (T → Option A) → Option A}
    {setK : {A : Type} → S → T → (S → Option A) → Option A} {G1 : S → T → Prop}
    {S1 : S → T → S → Prop} (hl : CpsLens getK setK G1 S1) :
    ∀ {G2 : S → T → Prop} {S2 : S → T → S → Prop},
      (∀ s t, G1 s t → G2 s t) → (∀ s y s', S1 s y s' → S2 s y s') → CpsLens getK setK G2 S2 :=
  fun hg hs => ⟨fun s => (hl.getWP s).weaken (hg s), fun s y => (hl.setWP s y).weaken (hs s y)⟩

/-- Composes an outer CPS optic with a state-dependent inner CPS optic. -/
private theorem CpsLens.compDep {S M T : Type} {oGet : {A : Type} → S → (M → Option A) → Option A}
    {oSet : {A : Type} → S → M → (S → Option A) → Option A} {OGet : S → M → Prop}
    {OSet : S → M → S → Prop} (ho : CpsLens oGet oSet OGet OSet) :
    ∀ {iGet : {A : Type} → S → M → (T → Option A) → Option A}
      {iSet : {A : Type} → S → M → T → (M → Option A) → Option A} {IGet : S → M → T → Prop}
      {ISet : S → M → T → M → Prop} {GetP : S → T → Prop} {SetP : S → T → S → Prop},
      (∀ s, CpsLens (iGet s) (iSet s) (IGet s) (ISet s)) →
        (∀ {s m t}, OGet s m → IGet s m t → GetP s t) →
        (∀ {s m m' y s'}, OGet s m → ISet s m y m' → OSet s m' s' → SetP s y s') →
        CpsLens (fun s k => oGet s fun m => iGet s m k)
          (fun s y k => oGet s fun m => iSet s m y fun m' => oSet s m' k) GetP SetP :=
  fun hi hGet hSet =>
  ⟨fun s => (ho.getWP s).comp fun m hm => ((hi s).getWP m).weaken fun _ ht => hGet hm ht, fun s y =>
    (ho.getWP s).comp fun m hm =>
      ((hi s).setWP m y).comp fun m' hm' => (ho.setWP s m').weaken fun _ hs' => hSet hm hm' hs'⟩

/-! ## Scalar operations -/

/-- Every binary operation in `binK` satisfies `CpsWP` for agreement with Core's `BinOp.apply`. -/
private theorem binK_wp (width : Width) (op : BinOp) (s : Core.Scalar) (lhs rhs : s.code.lean) :
    ∀ {A : Type},
      CpsWP (A := A) (binK op s lhs rhs) fun x =>
        op.apply width s (s.nat lhs) (s.nat rhs) = some ((binResult op s).code.val x) := by
  intro _
  refine CpsWP.of_elim fun k {a} ran => ?_
  cases s with
  | i64 => exact binK_some_signed width ⟨⟨op, .i64⟩, ⟨lhs, rhs⟩, ⟨_, k, a⟩⟩ (.inl rfl) ran
  | i32 => exact binK_some_signed width ⟨⟨op, .i32⟩, ⟨lhs, rhs⟩, ⟨_, k, a⟩⟩ (.inr rfl) ran
  | _ =>
    cases op <;> simp only [binK, reduceCtorEq] at ran
    all_goals
      first
      | contradiction
      | ( refine ⟨_, ?_, ran⟩
          clear ran k)
      | ( obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp ran
          refine ⟨x, ?_, hk⟩
          clear ran hk k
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
      | ( have : UInt64.toNat rhs < 18446744073709551616 := UInt64.toNat_lt_size rhs
          omega)
      | ( have : UInt8.toNat rhs < 256 := UInt8.toNat_lt_size rhs
          omega)
      | ( have : UInt32.toNat rhs < 4294967296 := UInt32.toNat_lt_size rhs
          omega)
      | (split <;> split <;> simp_all)
      | exact decide_eq_true (Nat.lt_of_lt_of_le ‹_› (pow32_le width))
      | (cases lhs <;> cases rhs <;> rfl)

/-- Every checked operation in `checkedK` satisfies `CpsWP` for agreement with Core's
`CheckedOp.apply`. -/
private theorem checkedK_wp (width : Width) (op : CheckedOp) (s : Core.Scalar)
    (lhs rhs : s.code.lean) :
    ∀ {A : Type},
      CpsWP (A := A) (checkedK op s lhs rhs) fun x =>
        op.apply width s (s.nat lhs) (s.nat rhs) = some ((checkedResult s).val x) := by
  intro _
  refine CpsWP.of_elim fun k {a} ran => ?_
  cases op <;> cases s <;> simp only [checkedK, reduceCtorEq] at ran
  all_goals try contradiction
  case add.usize | mul.usize =>
    obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp ran
    simp only [Op.add, Op.mul, Scalar.toNat, Scalar.bound, sizeMax] at hx
    obtain ⟨hlt, rfl⟩ := ite_throw_eq_some hx
    have h32 : _ < 2 ^ width.bits := Nat.lt_of_lt_of_le (show _ < 2 ^ 32 by omega) (pow32_le width)
    refine ⟨.ok _, ?_, hk⟩
    simp only [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size, Core.Scalar.nat, Code.val,
      Data.toVal, id] at h32 ⊢
    simp [h32]
  all_goals
    split at ran <;> rename_i hcond <;> refine ⟨_, ?_, ran⟩
    all_goals
      simp [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size, Core.Scalar.nat, Code.val,
        Data.toVal, UInt64.toNat_add, UInt8.toNat_add, UInt64.toNat_mul, UInt8.toNat_mul,
        UInt64.toNat_sub, UInt8.toNat_sub]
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

/-- Every unary operation in `unK` satisfies `CpsWP` for agreement with Core's `UnOp.apply`. -/
private theorem unK_wp (width : Width) (op : UnOp) (s : Core.Scalar) (arg : s.code.lean) :
    ∀ {A : Type},
      CpsWP (A := A) (unK op s arg) fun x =>
        op.apply width s (s.nat arg) = some ((unResult op s).code.val x) := by
  intro _
  refine CpsWP.of_elim fun k {a} ran => ?_
  cases op
  case conv target => exact unK_conv width ⟨⟨.conv target, s⟩, arg, ⟨_, k, a⟩⟩ rfl ran
  case convW target => exact unK_convW width ⟨⟨.convW target, s⟩, arg, ⟨_, k, a⟩⟩ rfl ran
  all_goals
    cases s <;> simp only [unK, reduceCtorEq] at ran
    all_goals
      first
      | contradiction
      | ( refine ⟨_, ?_, ran⟩
          clear ran k)
      | ( obtain ⟨x, hx, hk⟩ := Option.bind_eq_some_iff.mp ran
          refine ⟨x, ?_, hk⟩
          clear ran hk k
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

/-- A `binK` call on fitting operands satisfies `CpsWP` for `ValFits` of its result, derived from
`binK_wp`. -/
private theorem binK_fits_wp {width : Width} (op : Core.BinOp) (s : Core.Scalar)
    {lhs rhs : s.code.lean} (hl : ValFits width s.code lhs) (hr : ValFits width s.code rhs) :
    ∀ {A : Type}, CpsWP (A := A) (binK op s lhs rhs) (ValFits width (binResult op s).code) := by
  intro _
  refine (binK_wp width op s lhs rhs).weaken fun x hx => ?_
  by_cases hres : binResult op s = .usize
  · have hs : s = .usize := by cases op <;> simp_all [binResult]
    subst hs
    have ha := valFits_scalar.mp hl
    have hb := valFits_scalar.mp hr
    rw [BinOp.apply_of_nat rfl, scalar_val] at hx
    cases op <;>
      simp only [BinOp.applyNat, Core.Scalar.hasArith, Core.Scalar.hasWrap, Core.Scalar.hasBits,
        Core.Scalar.result, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false,
        reduceCtorEq, binResult, beq_iff_eq] at hres hx
    all_goals
      split at hx <;> simp only [Option.some.injEq, Val.scalar.injEq, true_and, reduceCtorEq] at hx
      subst hx
      rename_i hc
      rw [valFits_scalar]
      simp only [Core.Scalar.nat, Core.Scalar.size, bne_iff_ne] at ha hb hc ⊢
      first
      | exact of_decide_eq_true hc
      | exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
      | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
      | exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hc)) hb
  · exact valFits_nonUsize hres x

/-- A `checkedK` call with fitting left operand satisfies `CpsWP` for `ValFits` of its result,
derived from `checkedK_wp`. -/
private theorem checkedK_fits_wp {width : Width} (op : Core.CheckedOp) (s : Core.Scalar)
    {lhs rhs : s.code.lean} (hl : ValFits width s.code lhs) :
    ∀ {A : Type}, CpsWP (A := A) (checkedK op s lhs rhs) (ValFits width (checkedResult s)) := by
  intro _
  refine (checkedK_wp width op s lhs rhs).weaken fun x hx => ?_
  by_cases hs : s = .usize
  · subst hs
    have ha := valFits_scalar.mp hl
    cases x with
    | err _ =>
      simp [ValFits, Code.ty, Code.val, Data.ty, Data.toVal, Core.Ty.admits, Core.TyList.admitsAt]
    | ok
      v =>
      have hok : ∀ {v : Nat}, v < 2 ^ width.bits → ValFits width (checkedResult .usize) (.ok v) :=
        fun hv => by
        simp [ValFits, Code.ty, Code.val, Data.ty, Data.toVal, Core.Ty.admits, Core.TyList.admitsAt,
          Core.Scalar.size, hv]
      cases op <;>
        simp only [CheckedOp.apply, Core.Scalar.hasChecked, Core.Scalar.size, Core.Scalar.nat,
          Code.val, Data.toVal, Val.ok, Val.err, ↓reduceIte, Option.some.injEq] at hx
      · by_cases hc : lhs + rhs < 2 ^ width.bits <;> simp [hc, Val.usize] at hx
        subst hx
        exact hok hc
      · by_cases hc : rhs ≤ lhs <;> simp [hc, Val.usize] at hx
        subst hx
        exact hok (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha)
      · by_cases hc : lhs * rhs < 2 ^ width.bits <;> simp [hc, Val.usize] at hx
        subst hx
        exact hok hc
  · cases s with
    | usize => exact absurd rfl hs
    | _ =>
      cases x with
      | err _ =>
        simp_all [ValFits, Code.ty, Code.val, Data.ty, Data.toVal, Core.Ty.admits,
          Core.TyList.admitsAt]
      | ok v =>
        have hv := valFits_scalar.mp (valFits_nonUsize (width := width) hs v)
        simp_all [ValFits, Code.ty, Code.val, Data.ty, Data.toVal, Core.Ty.admits,
          Core.TyList.admitsAt, Core.Scalar.nat, Core.Scalar.size]

/-- A `unK` call satisfies `CpsWP` for `ValFits` of its result, derived from `unK_wp`. -/
private theorem unK_fits_wp {width : Width} (op : Core.UnOp) (s : Core.Scalar) (arg : s.code.lean) :
    ∀ {A : Type}, CpsWP (A := A) (unK op s arg) (ValFits width (unResult op s).code) := by
  intro _
  refine (unK_wp width op s arg).weaken fun x hx => ?_
  by_cases hres : unResult op s = .usize
  · have hpow := pow32_le width
    cases op with
    | toUsize =>
      rw [scalar_val] at hx
      simp only [UnOp.apply, Val.usize, unResult, Width.max] at hx
      by_cases hle : s.nat arg ≤ 2 ^ width.bits - 1 <;> simp [hle] at hx
      rw [valFits_scalar, ← hx, Core.Scalar.size]
      omega
    | conv target =>
      have ht : target = .usize := by simpa [unResult] using hres
      subst ht
      rw [scalar_val] at hx
      simp only [UnOp.apply, unResult] at hx
      split at hx <;> simp only [Option.some.injEq, Val.scalar.injEq, true_and, reduceCtorEq] at hx
      have hpos : (0 : Int) < (2 ^ width.bits : Nat) := by omega
      have hlt := Int.emod_lt_of_pos (s.toInt width (s.nat arg)) hpos
      have hnn := Int.emod_nonneg (s.toInt width (s.nat arg)) (Int.ne_of_gt hpos)
      rw [valFits_scalar, ← hx, Core.Scalar.ofInt, Core.Scalar.size]
      omega
    | convW target =>
      have ht : target = .usize := by simpa [unResult] using hres
      subst ht
      simp [UnOp.apply, Core.Scalar.hasWrap] at hx
    | not =>
      have hs : s = .usize := by simpa [unResult] using hres
      subst hs
      simp [UnOp.apply] at hx
    | _ => simp [unResult] at hres
  · exact valFits_nonUsize hres x

/-! ## Core type admission for aggregates and paths -/

/-- Indexing and updating an admitted `Core.TyList` preserve field type admission. -/
private theorem tyList_admitsAll_get? {width : Width} :
    ∀ {fields : Core.TyList} {elems : List Val} {idx : Nat} {ty : Core.Ty} {v : Val},
      fields.admitsAll width elems = true →
        fields.get? idx = some ty → elems[idx]? = some v → ty.admits width v = true
  | .cons _ _, _ :: _, 0, _, _, hadm, hget, helem => by
    simp_all [Core.TyList.admitsAll, Core.TyList.get?]
  | .cons _ _, _ :: _, _ + 1, _, _, hadm, hget, helem =>
    tyList_admitsAll_get? (and_true_pair hadm).2 hget helem

/-- Replacing one element of an admitted list with an admitted value preserves `admitsAll`. -/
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
    exact
      Bool.and_eq_true _ _ |>.mpr
        ⟨(valFits_of_not_byRef hby.1).mp hs.1, tyList_admitsAll_ofList s hby.2 hs.2⟩

/-- For a known variant type `payloads.get? tag = some ty`, `admitsAt` agrees with `ty.admits`. -/
private theorem tyList_admitsAt_iff {width : Width} :
    ∀ {payloads : Core.TyList} {tag : Nat} {ty : Core.Ty} {v : Val},
      payloads.get? tag = some ty →
        (payloads.admitsAt width tag v = true ↔ ty.admits width v = true)
  | .cons _ _, 0, _, _, hget => by
    cases hget
    rfl
  | .cons _ ts, k + 1, _, _, hget => tyList_admitsAt_iff (payloads := ts) (tag := k) hget

/-- Converting a `Core.TyList` to a `List` and back yields the original `Core.TyList`. -/
private theorem tyList_ofList_toList : ∀ l : Core.TyList, Core.TyList.ofList l.toList = l
  | .nil => rfl
  | .cons _ ts => congrArg _ (tyList_ofList_toList ts)

/-- Updating an element of a fitting array with a fitting non-by-ref value preserves `ValFits`. -/
private theorem arr_set_fits {width : Width} {c : Code} {n : Nat} (hnr : c.ty.isByRef = false) :
    ∀ {a a' : Arr c.lean n} {i : Nat} {y : c.lean} (hin : i < n),
      a' = a.set i y hin →
        ValFits width (Code.arr c n) a → ValFits width c y → ValFits width (Code.arr c n) a' := by
  intro a a' i y hin ha' ha hy
  subst ha'
  refine valFits_arr_iff.mpr fun e he => ?_
  rw [Vector.toList_set] at he
  obtain ⟨j, _, rfl⟩ := List.mem_iff_getElem.mp he
  rw [List.getElem_set]
  split
  · exact (valFits_of_not_byRef hnr).mp hy
  · exact valFits_arr_iff.mp ha _ (List.getElem_mem _)

/-- Slicing a fitting array via `Op.spanElems` yields a fitting slice. -/
private theorem spanElems_fits {width : Width} {c : Code} {n : Nat} :
    ∀ {a : Arr c.lean n} {sp : Span} {x : Slice c.lean},
      ValFits width (Code.arr c n) a →
        Op.spanElems a sp = some x → ValFits width (Code.slice c) x := by
  intro a sp x ha hx
  obtain ⟨_, rfl⟩ := Op.sliceArr_eq_some.mp hx
  exact
    valFits_slice_iff.mpr fun e he =>
      valFits_arr_iff.mp ha e (List.mem_of_mem_drop (List.mem_of_mem_take he))

/-- Splicing a fitting slice into a fitting array via `Op.spanWrite` yields a fitting array. -/
private theorem spanWrite_fits {width : Width} {c : Code} {n : Nat} :
    ∀ {a a' : Arr c.lean n} {sp : Span} {y : Slice c.lean},
      ValFits width (Code.arr c n) a →
        ValFits width (Code.slice c) y →
        Op.spanWrite a sp y = some a' → ValFits width (Code.arr c n) a' := by
  intro a a' sp y ha hy ha'
  obtain ⟨_, hlist⟩ := Op.splice_eq_some.mp ha'
  refine valFits_arr_iff.mpr fun e he => ?_
  have hmem : e ∈ a.toList.take sp.start ++ y.toList ++ a.toList.drop (sp.start + sp.len) := by
    rwa [← hlist] at he
  simp only [List.mem_append] at hmem
  rcases hmem with (h1 | h2) | h3
  · exact valFits_arr_iff.mp ha e (List.mem_of_mem_take h1)
  · exact valFits_slice_iff.mp hy e h2
  · exact valFits_arr_iff.mp ha e (List.mem_of_mem_drop h3)

/-- A fitting tuple store whose codes all have Core type `elem` encodes to a list of `elem`-admitted
values. -/
private theorem all_admits_of_arr {width : Width} {elem : Core.Ty} :
    ∀ {cs : List Code} (s : Store cs),
      (cs.all fun d => !d.ty.isByRef) = true →
        (∀ d ∈ cs, d.ty = elem) → StoreFits width s → s.cells.all (elem.admits width) = true
  | [], _, _, _, _ => rfl
  | d :: _, (x, s2), hby, hty, hs => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hby
    refine
      Bool.and_eq_true _ _ |>.mpr
        ⟨?_, all_admits_of_arr s2 hby.2 (fun _ h => hty _ (by simp [h])) hs.2⟩
    rw [← hty d (by simp)]
    exact (valFits_of_not_byRef hby.1).mp hs.1

/-- Building a value with a well-typed `Shape` from a fitting store satisfies `CpsWP`. -/
private theorem Shape.buildK_wp {width : Width} {cs : List Code} {c : Code} (shape : Shape cs c)
    (hty : Shape.tyOk cs c = true) :
    ∀ {A : Type} {parts : Store cs},
      StoreFits width parts → CpsWP (A := A) (shape.buildK parts) (ValFits width c) := by
  intro _ parts hparts
  refine (CpsWP.of_elim (shape.buildK_val parts)).weaken fun z hz => ?_
  obtain ⟨hshape, hby⟩ := and_true_pair hty
  cases hcty : c.ty with
  | struct fields _ =>
    rw [hcty] at hshape
    rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, hz, Core.Ty.admits,
      show fields = Core.TyList.ofList (cs.map Code.ty) from by
        rw [← beq_iff_eq.mp hshape, tyList_ofList_toList]]
    exact tyList_admitsAll_ofList parts hby hparts
  | arr elem n =>
    rw [hcty] at hshape
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hshape
    rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, hz, Core.Ty.admits]
    simp [Store.length_cells, hshape.1, all_admits_of_arr parts hby hshape.2 hparts]
  | _ =>
    rw [hcty] at hshape
    cases hshape

/-- Constructing or splitting an enum value with a well-typed `Ctor` preserves `ValFits`. -/
private theorem Ctor.fits_iff {width : Width} {c d : Code} (con : Ctor c d)
    (hty : Ctor.tyOk c d con.tag = true) :
    ∀ {x : c.lean} {p : d.lean},
      c.val x = .enum con.tag (d.val p) → (ValFits width c x ↔ ValFits width d p) := by
  intro x p henc
  simp only [Ctor.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
  cases hcty : c.ty <;> rw [hcty] at hty
  all_goals try cases hty.1
  rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, henc, Core.Ty.admits,
    tyList_admitsAt_iff (beq_iff_eq.mp hty.1), ← valFits_of_not_byRef hty.2]

/-! ## Places and parametric `Place.optic_wp` -/

/-- Canonical Core state holding `s.cells`, used for cells-only Core operations. -/
private abbrev Store.cellsState {scope : List Code} (s : Store scope) : State :=
  ⟨s.cells, [], 0⟩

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
      cases e.get sel <;> simp only [Option.bind_none, Option.bind_some]
      cases Core.Val.set _ [k] new <;> rfl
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
  cases hc : st.cellAt path.root with
  | none => rfl
  | some cell =>
    simp only [Val.set_snoc]
    cases cell.get path.sel <;> simp only [Option.bind_none, Option.bind_some]
    cases Core.Val.set _ [k] v <;> simp [State.set, hc]

/-- `State.get` depends only on a Core state's cell list. -/
private theorem get_cells {st st' : State} (h : st.cells = st'.cells) (path : Core.Path) :
    st.get path = st'.get path := by simp [State.get, State.cellAt, h]

/-- `State.set` produces the same updated cell list on any two states sharing `cells`. -/
private theorem set_cells {st st' : State} (h : st.cells = st'.cells) {path : Core.Path} {v : Val}
    {cells' : List Val} (hs : st.set path v = some { st with cells := cells' }) :
    st'.set path v = some { st' with cells := cells' } := by
  simp only [State.set, State.cellAt, ← h] at hs ⊢
  cases hc :
      (if path.root < st.cells.length then st.cells[st.cells.length - 1 - path.root]? else none) <;>
    simp only [hc, reduceCtorEq] at hs ⊢
  cases hv : Core.Val.set _ path.sel v <;>
    simp only [hv, Option.some.injEq, State.mk.injEq, reduceCtorEq] at hs ⊢
  exact ⟨hs.1, trivial, trivial⟩

/-- Place resolution depends only on a Core state's cell list. -/
private theorem resolve_cells (width : Width) {st st' : State} (h : st.cells = st'.cells) :
    ∀ p : Core.Place, p.resolve width st = p.resolve width st'
  | .var _ => by simp [Core.Place.resolve, h]
  | .field base _ => by simp [Core.Place.resolve, resolve_cells width h base]
  | .index base _ | .deref base => by
    simp [Core.Place.resolve, resolve_cells width h base, State.get, State.cellAt, h]

/-- A variable's index is within `s.cellsState.cells` and its root path holds its encoded value. -/
private theorem var_at_cells {scope : List Code} {c : Code} (v : Var scope c) (s : Store scope) :
    v.idx < s.cellsState.cells.length ∧
      s.cellsState.get ⟨s.cellsState.cells.length - 1 - v.idx, []⟩ = some (c.val (v.get s)) :=
  have hlt : v.idx < s.cellsState.cells.length := by simpa [Store.length_cells] using v.idx_lt
  ⟨hlt, by rw [get_var s.cellsState hlt, Var.getElem_cells]⟩

/-- Resolving and reading a variable place in `s.cellsState` returns its root path and encoded
value. -/
private theorem resolve_var_at (width : Width) {scope : List Code} {c : Code} (v : Var scope c)
    (s : Store scope) :
    (Core.Place.var v.idx).resolve width s.cellsState = some ⟨scope.length - 1 - v.idx, []⟩ ∧
      s.cellsState.get ⟨scope.length - 1 - v.idx, []⟩ = some (c.val (v.get s)) := by
  obtain ⟨hlt, hg⟩ := var_at_cells v s
  have hlen : s.cellsState.cells.length = scope.length := Store.length_cells s
  exact ⟨by simpa [hlen] using resolve_var width s.cellsState hlt, by simpa [hlen] using hg⟩

/-- The place a reference parameter names resolves to the path of its target cell. -/
private theorem resolve_deref {width : Width} {scope : List Code} {c : Code} :
    ∀ {exclusive : Bool} {level : Nat} (ref : Var scope (Code.ref exclusive level c))
      (target : Var scope c),
      (target.idx + level + 1 == scope.length) = true →
        ∀ (s : Store scope),
          (Core.Place.deref (.var ref.idx)).resolve width s.cellsState =
            some ⟨scope.length - 1 - target.idx, []⟩ := by
  intro _ level ref target located s
  obtain ⟨hres, hget⟩ := resolve_var_at width ref s
  have hloc := beq_iff_eq.mp located
  rw [Core.Place.resolve, hres]
  simp only [hget]
  show some (⟨level, []⟩ : Core.Path) = _
  congr 2
  omega

/-- Writing a variable's encoded value at its root path updates `s.cellsState.cells` to
`(v.set s y).cells`. -/
private theorem set_var_at {scope : List Code} {c : Code} (v : Var scope c) (s : Store scope)
    (y : c.lean) :
    s.cellsState.set ⟨scope.length - 1 - v.idx, []⟩ (c.val y) =
      some { s.cellsState with cells := (v.set s y).cells } := by
  have hlen : s.cellsState.cells.length = scope.length := Store.length_cells s
  rw [← hlen, set_var _ (by simpa [hlen] using v.idx_lt), Var.set_cells]

/-- Shifting a Core place by zero binders leaves it unchanged. -/
private theorem shiftPlace_zero : ∀ p : Core.Place, shiftPlace 0 p = p
  | .var _ => rfl
  | .field base _ => by rw [shiftPlace, shiftPlace_zero base]
  | .index base a => by cases a <;> simp [shiftPlace, shiftAtom, shiftPlace_zero base]
  | .deref base => by rw [shiftPlace, shiftPlace_zero base]

/-- A place without an element resolves to its static path in a state that holds a store of its
scope under more cells innermost, read under as many more binders. -/
private theorem Place.resolve_static (width : Width) {scope : List Code} {c : Code}
    (p : Place scope c) (hp : p.static = true) :
    ∀ {pre : List Val} {s : Store scope} {st : State},
      st.cells = pre ++ s.cells →
        (shiftPlace pre.length p.erase).resolve width st = some p.staticPath := by
  intro pre s st hcells
  have hlen : st.cells.length = pre.length + scope.length := by simp [hcells, Store.length_cells]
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
    have hi : ref.idx + pre.length < st.cells.length := by omega
    have hg :
      st.get ⟨st.cells.length - 1 - (ref.idx + pre.length), []⟩ = some (.ref ⟨level, []⟩) := by
      rw [get_var st hi, hcells, List.getElem?_append_right (by omega), Nat.add_sub_cancel,
        Var.getElem_cells]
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

/-- Reading index `i` from an encoded array returns the encoded element `a[i]`. -/
private theorem arr_val_get {c : Code} {n : Nat} (a : Vector c.lean n) (i : usize) (h : i < n) :
    ((Code.arr c n).val a).get [i] = some (c.val a[i]) := by
  change (Val.agg (a.toList.map c.val)).get [i] = _
  simp [Core.Val.get, h]

/-- Updating index `i` of an encoded array matches encoding `a.set i y h`. -/
private theorem arr_val_set {c : Code} {n : Nat} (a : Vector c.lean n) (i : usize) (y : c.lean)
    (h : i < n) :
    ((Code.arr c n).val a).set [i] (c.val y) = some ((Code.arr c n).val (a.set i y h)) := by
  change
    (Val.agg (a.toList.map c.val)).set [i] (c.val y) = some (.agg ((a.set i y h).toList.map c.val))
  simp [Core.Val.set, h, Vector.toList_set, ← List.map_set]

/-- Reading a field chain in Core from `c.val x` yields `d.val (fs.get x)`. -/
private theorem Fields.get_val_raw {c d : Code} (fs : Fields c d) (x : c.lean) :
    (c.val x).get fs.sel = some (d.val (fs.get x)) := by
  induction fs with
  | nil => rfl
  | cons base f ih => rw [sel, get, Core.Val.get_append, ih, Option.bind_some, f.get_val]

/-- Updating a field chain via `Fields.setK` satisfies `CpsWP` for matching Core's `Val.set`. -/
private theorem Fields.setK_val {c d : Code} (fs : Fields c d) (x : c.lean) :
    ∀ {A : Type} (y : d.lean),
      CpsWP (A := A) (fs.setK x y) fun z => (c.val x).set fs.sel (d.val y) = some (c.val z) := by
  induction fs with
  | nil => exact fun _ => CpsWP.pure rfl
  | cons base f ih =>
    intro _ y
    exact
      (CpsWP.of_elim (f.setK_val (base.get x) y)).comp fun w hw =>
        (ih w).weaken fun z hz => by
          rw [sel, Val.set_snoc, base.get_val_raw x, Option.bind_some, hw, Option.bind_some, hz]

/-- A well-typed `Field` forms a width-fitting `CpsLens`. -/
private theorem Field.fitsLens (width : Width) {c d : Code} (f : Field c d)
    (hf : (c.ty.fieldTy f.idx == some d.ty && !d.ty.isByRef) = true) :
    CpsLens (fun x k => k (f.get x)) f.setK (fun x z => ValFits width c x → ValFits width d z)
      (fun x y z => ValFits width c x → ValFits width d y → ValFits width c z) := by
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hf
  cases hcty : c.ty <;> rw [hcty] at hf
  all_goals try cases hf.1
  have hnr : c.ty.isByRef = false := by simp [hcty, Core.Ty.isByRef]
  refine
    ⟨fun x => CpsWP.pure fun hx => ?_, fun x y =>
      (CpsWP.of_elim (f.setK_val x y)).weaken fun z hz hx hy => ?_⟩
  · have hget := f.get_val x
    rw [valFits_of_not_byRef hnr, hcty] at hx
    cases hv : c.val x <;> rw [hv] at hx hget <;> simp only [Core.Val.get, reduceCtorEq] at hget
    rename_i elems
    cases hge : elems[f.idx]? <;> rw [hge] at hget <;> cases hget
    exact (valFits_of_not_byRef hf.2).mpr (tyList_admitsAll_get? hx hf.1 hge)
  · rw [valFits_of_not_byRef hnr, hcty] at hx ⊢
    cases hv : c.val x <;> rw [hv] at hx hz <;> simp only [Core.Val.set, reduceCtorEq] at hz
    split at hz <;> simp only [Option.some.injEq, reduceCtorEq] at hz
    rw [← hz]
    exact tyList_admitsAll_set hx hf.1 ((valFits_of_not_byRef hf.2).mp hy)

/-- A well-typed field chain `Fields` forms a width-fitting `CpsLens`. -/
private theorem Fields.fitsLens (width : Width) {c d : Code} (fs : Fields c d)
    (hty : fs.tyOk = true) :
    CpsLens (fun x k => k (fs.get x)) fs.setK (fun x z => ValFits width c x → ValFits width d z)
      (fun x y z => ValFits width c x → ValFits width d y → ValFits width c z) := by
  induction fs with
  | nil => exact ⟨fun _ => CpsWP.pure id, fun _ _ => CpsWP.pure fun _ hy => hy⟩
  | cons base f ih =>
    simp only [Fields.tyOk, Bool.and_eq_true] at hty
    exact
      (ih hty.1.1).compDep
        (fun _ => f.fitsLens width (Bool.and_eq_true _ _ |>.mpr ⟨hty.1.2, hty.2⟩))
        (fun h1 h2 hx => h2 (h1 hx)) (fun h1 h2 h3 hx hy => h3 hx (h2 (h1 hx) hy))

/-- Reading a well-typed field chain from a fitting root value yields a fitting value. -/
private theorem Fields.get_fits {width : Width} {c d : Code} (fs : Fields c d)
    (hty : fs.tyOk = true) {x : c.lean} (hx : ValFits width c x) : ValFits width d (fs.get x) := by
  obtain ⟨_, hv, heq⟩ := ((fs.fitsLens width hty).getWP x).elim (k := some) rfl
  cases heq
  exact hv hx

/-- Looking up a located field chain's root cell in `s.cellsState` returns `loc.base.get s`. -/
private theorem LocatedFields.cellAt {scope : List Code} {d : Code} (loc : LocatedFields scope d)
    (s : Store scope) :
    s.cellsState.cellAt loc.path.root = some (loc.root.val (loc.base.get s)) ∧
      s.cellsState.cells.length - 1 - loc.path.root = loc.base.idx ∧
      loc.path.sel = loc.fields.sel := by
  have hloc := loc.located
  simp only [Bool.and_eq_true, beq_iff_eq] at hloc
  have hlt := loc.base.idx_lt
  have hidx : scope.length - 1 - loc.path.root = loc.base.idx := by omega
  refine ⟨?_, by simpa [Store.length_cells] using hidx, hloc.2.symm⟩
  simp only [State.cellAt, Store.length_cells]
  rw [ite_eq_left (by omega), hidx, Var.getElem_cells]

/-- A chain of fields below a cell variable reads that cell's part at `loc.path`. -/
private theorem Fields.span_at {scope : List Code} {d : Code} (loc : LocatedFields scope d)
    (s : Store scope) :
    s.cellsState.get loc.path = some (d.val (loc.fields.get (loc.base.get s))) := by
  obtain ⟨hc, _, hsel⟩ := loc.cellAt s
  simp only [State.get, hc, hsel]
  exact loc.fields.get_val_raw (loc.base.get s)

/-- Updating a located field chain via `Fields.setK` satisfies `CpsWP` for updating the root
variable in `s.cellsState`. -/
private theorem Fields.setK_span_wp {scope : List Code} {d : Code} (loc : LocatedFields scope d)
    (s : Store scope) :
    ∀ {A : Type} (y : d.lean),
      CpsWP (A := A) (loc.fields.setK (loc.base.get s) y) fun z =>
        s.cellsState.set loc.path (d.val y) =
          some { s.cellsState with cells := (loc.base.set s z).cells } := by
  intro _ y
  refine (loc.fields.setK_val (loc.base.get s) y).weaken fun z hz => ?_
  obtain ⟨hc, hidx, hsel⟩ := loc.cellAt s
  simp only [State.set, hc, hsel, hz, hidx, Var.set_cells]

/-- Resolving and reading an in-bounds array element extends `path` by `idx` and returns the
encoded element. -/
private theorem resolve_elem_at {width : Width} {scope : List Code} {c : Code} {n : Nat}
    (s : Store scope) :
    ∀ {base : Core.Place} {i : Atom scope (Core.Scalar.code .usize)} {path : Core.Path}
      {arr : Arr c.lean n} {idx : Nat},
      base.resolve width s.cellsState = some path →
        s.cellsState.get path = some ((Code.arr c n).val arr) →
        i.den s = idx →
        (hin : idx < n) →
          (Core.Place.index base i.erase).resolve width s.cellsState =
              some { path with sel := path.sel ++ [idx] } ∧
            s.cellsState.get { path with sel := path.sel ++ [idx] } = some (c.val (arr[idx]'hin)) :=
  fun {_ i path arr idx} hres hgot hidx hin => by
  have hie : i.erase.evalScalar width s.cells .usize = some idx := by
    simpa [hidx, Core.Scalar.nat] using i.evalScalar_erase width s
  have hlen : arr.toList.length = n := Vector.length_toList
  have hg' : s.cellsState.get path = some (.agg (arr.toList.map c.val)) :=
    hgot.trans (congrArg some (arr_val arr))
  exact
    ⟨by simp [Core.Place.resolve, hres, hie, hg', hlen, hin], by
      simp [State.get_snoc, hg', Core.Val.get, hin]⟩

/-- Resolving an in-bounds slice index extends the backing array path by `span.start + idx`. -/
private theorem resolve_span_idx {width : Width} {scope : List Code} {spec : SpanSpec}
    (sv : Var scope spec.code) (i : Atom scope (Core.Scalar.code .usize)) (s : Store scope) :
    i.den s < (sv.get s).len →
      (Core.Place.index (.var sv.idx) i.erase).resolve width s.cellsState =
        some { spec.path with sel := spec.path.sel ++ [(sv.get s).start + i.den s] } := by
  intro hi
  obtain ⟨hr, hg⟩ := resolve_var_at width sv s
  have hg' := hg.trans (congrArg some (span_val (sv.get s)))
  have hie : i.erase.evalScalar width s.cells .usize = some (i.den s) := by
    simpa [Core.Scalar.nat] using i.evalScalar_erase width s
  rw [Core.Place.resolve, hr, hie]
  simp [hg', hi]

/-- Reading index `k` from a located array field chain returns the encoded `k`-th element. -/
private theorem get_span_at {scope : List Code} {c : Code} {n : Nat}
    (loc : LocatedFields scope (Code.arr c n)) (s : Store scope) (k : Fin n) :
    s.cellsState.get { loc.path with sel := loc.path.sel ++ [k.val] } =
      some (c.val (Vector.get (loc.fields.get (loc.base.get s)) k)) := by
  rw [State.get_snoc, Fields.span_at loc s, Option.bind_some]
  exact arr_val_get _ k.val k.isLt

/-- Every dynamic index of a place is in bounds of its array or slice in `s`. -/
private def Place.InBounds {scope : List Code} (s : Store scope) : {c : Code} → Place scope c → Prop
  | _, .var _ _ | _, .deref .. => True
  | _, .field base _ => base.InBounds s
  | _, .elem (n := n) base i => base.InBounds s ∧ i.den s < n
  | _, .span (n := n) _ sv _ _ _ i => i.den s < (sv.get s).len ∧ (sv.get s).start + i.den s < n

/-- Core read specification for a place stating that resolving and reading `p` in `s.cellsState`
yields `p.path s`, `c.val val`, and `p.InBounds s`. This is proof-only evidence. -/
private structure PlaceGetSpec (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    (s : Store scope) (val : c.lean) : Prop where
  /-- Core resolves the erased place to `p.path s` -/
  resolved : p.erase.resolve width s.cellsState = some (p.path s)
  /-- `s.cellsState` holds `c.val val` at `p.path s` -/
  got : s.cellsState.get (p.path s) = some (c.val val)
  /-- every dynamic array or slice index in `p` is in bounds in `s` -/
  inBounds : p.InBounds s

/-- Core write specification for a place stating that resolving and updating `p` in `s.cellsState`
writes `s'.cells` and preserves every other cell. This is proof-only evidence. -/
private structure PlaceSetSpec (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    (s : Store scope) (y : c.lean) (s' : Store scope) : Prop where
  /-- Core resolves the erased place to `p.path s` -/
  resolved : p.erase.resolve width s.cellsState = some (p.path s)
  /-- Core's update at `p.path s` yields `s'.cells` -/
  updated : s.cellsState.set (p.path s) (c.val y) = some { s.cellsState with cells := s'.cells }
  /-- every cell other than `p.root` is unchanged -/
  frame : ∀ i, i ≠ p.root → s'.cells[i]? = s.cells[i]?

/-- A `Field` forms a `CpsLens` relating its `get`/`setK` to Core's `Val.set`. -/
private theorem Field.soundLens {c d : Code} (f : Field c d) :
    CpsLens (fun x k => k (f.get x)) f.setK (fun x z => z = f.get x)
      (fun x y z => (c.val x).set [f.idx] (d.val y) = some (c.val z)) :=
  ⟨fun _ => CpsWP.pure rfl, fun x y => CpsWP.of_elim (f.setK_val x y)⟩

/-- An array element index forms a `CpsLens` for `Op.idx` and `Op.set`. -/
private theorem Elem.soundLens {c : Code} {n : Nat} (idx : usize) :
    CpsLens (fun (a : Arr c.lean n) k => bind (Op.idx a idx) k)
      (fun (a : Arr c.lean n) y k => bind (Op.set a idx y) k)
      (fun a v => ∃ hlt : idx < n, v = a[idx]'hlt)
      (fun a y a' => ∃ hlt : idx < n, a' = a.set idx y hlt) :=
  ⟨fun _ => CpsWP.dguard fun hlt => ⟨hlt, rfl⟩, fun _ _ => CpsWP.dguard fun hlt => ⟨hlt, rfl⟩⟩

/-- A span element access forms a `CpsLens` for `Op.spanIdx` and `Op.spanSet`. -/
private theorem Span.soundLens {c : Code} {n : Nat} (sp : Span) (idx : usize) :
    CpsLens (fun (a : Arr c.lean n) k => bind (Op.spanIdx a sp idx) k)
      (fun (a : Arr c.lean n) y k => bind (Op.spanSet a sp idx y) k)
      (fun a v => ∃ (_ : idx < sp.len) (hin : sp.start + idx < n), v = a[sp.start + idx]'hin)
      (fun a y a' =>
        ∃ (_ : idx < sp.len) (hin : sp.start + idx < n), a' = a.set (sp.start + idx) y hin) :=
  ⟨fun a => by
    simp only [Op.spanIdx]
    split
    · exact ((Elem.soundLens (sp.start + idx)).getWP a).weaken fun _ h => ⟨‹_›, h⟩
    · exact CpsWP.none, fun a y => by
    simp only [Op.spanSet]
    split
    · exact ((Elem.soundLens (sp.start + idx)).setWP a y).weaken fun _ h => ⟨‹_›, h⟩
    · exact CpsWP.none⟩

/-- Reading an in-bounds element from a fitting array yields a fitting value. -/
private theorem arr_get_fits {width : Width} {c : Code} {n : Nat} (hnr : c.ty.isByRef = false) :
    ∀ {a : Arr c.lean n} {i : Nat} {v : c.lean} (hin : i < n),
      v = a[i]'hin → ValFits width (Code.arr c n) a → ValFits width c v := by
  intro a i v hin hv ha
  subst hv
  exact
    (valFits_of_not_byRef hnr).mpr
      (valFits_arr_iff.mp ha _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem hin)))

/-- Algebraic parameters for one `CpsLens` over `Place`, unifying Core soundness and width fitting
orthogonally. This is a mix: `PlaceOk`, `GetP`, and `SetP` are predicates and the remaining fields
are proof-only closure laws. -/
private structure PlaceAlg (scope : List Code) where
  /-- static side condition on a place (`True` for soundness, `Place.tyOk` for fits) -/
  PlaceOk : {c : Code} → Place scope c → Prop
  /-- read postcondition -/
  GetP : {c : Code} → Place scope c → Store scope → c.lean → Prop
  /-- write postcondition -/
  SetP : {c : Code} → Place scope c → Store scope → c.lean → Store scope → Prop
  /-- `var` leaf lens -/
  onVar :
    ∀ {c} (name : String) (v : Var scope c),
      CpsLens (fun s k => k (v.get s)) (fun s y k => k (v.set s y)) (GetP (.var name v))
        (SetP (.var name v))
  /-- `deref` leaf lens -/
  onDeref :
    ∀ {e l c} (name : String) (ref : Var scope (Code.ref e l c)) (target : Var scope c) (loc),
      CpsLens (fun s k => k (target.get s)) (fun s y k => k (target.set s y))
        (GetP (.deref name ref target loc)) (SetP (.deref name ref target loc))
  /-- `field` composition step -/
  onField :
    ∀ {c d} (base : Place scope c) (f : Field c d),
      PlaceOk (.field base f) →
        PlaceOk base ∧
          (CpsLens base.getK base.setK (GetP base) (SetP base) →
            CpsLens (Place.field base f).getK (Place.field base f).setK (GetP (.field base f))
              (SetP (.field base f)))
  /-- `elem` composition step -/
  onElem :
    ∀ {c n} (base : Place scope (Code.arr c n)) (i : Atom scope (Core.Scalar.code .usize)),
      PlaceOk (.elem base i) →
        PlaceOk base ∧
          (CpsLens base.getK base.setK (GetP base) (SetP base) →
            CpsLens (Place.elem base i).getK (Place.elem base i).setK (GetP (.elem base i))
              (SetP (.elem base i)))
  /-- `span` leaf lens -/
  onSpan :
    ∀ {c root e path n} (name : String) (sv : Var scope (Code.span e path c))
      (base : Var scope root) (fs : Fields root (Code.arr c n)) (loc)
      (i : Atom scope (Core.Scalar.code .usize)),
      PlaceOk (.span name sv base fs loc i) →
        CpsLens (Place.span name sv base fs loc i).getK (Place.span name sv base fs loc i).setK
          (GetP (.span name sv base fs loc i)) (SetP (.span name sv base fs loc i))

/-- Parametric CPS place optic unifying Core soundness and width fitting across all five
constructors of `Place`. -/
private theorem Place.optic_wp {scope : List Code} (alg : PlaceAlg scope) {c : Code}
    (p : Place scope c) (hok : alg.PlaceOk p) :
    CpsLens p.getK p.setK (alg.GetP p) (alg.SetP p) := by
  induction p with
  | var m v => exact alg.onVar m v
  | deref name ref target loc => exact alg.onDeref name ref target loc
  | field base f ih => exact (alg.onField base f hok).2 (ih (alg.onField base f hok).1)
  | elem base i ih => exact (alg.onElem base i hok).2 (ih (alg.onElem base i hok).1)
  | span excl sv base fs loc i => exact alg.onSpan excl sv base fs loc i hok

/-- Core soundness instantiation of `PlaceAlg`. -/
private def Place.soundAlg (width : Width) (scope : List Code) : PlaceAlg scope where
  PlaceOk _ := True
  GetP p := PlaceGetSpec width p
  SetP p := PlaceSetSpec width p
  onVar _ v :=
    ⟨fun s => CpsWP.pure ⟨(resolve_var_at width v s).1, (resolve_var_at width v s).2, trivial⟩,
      fun s y =>
      CpsWP.pure
        ⟨(resolve_var_at width v s).1, set_var_at v s y, fun _ hi => Var.set_frame v s y hi⟩⟩
  onDeref _ ref target loc :=
    ⟨fun s =>
      CpsWP.pure ⟨resolve_deref ref target loc s, (resolve_var_at width target s).2, trivial⟩,
      fun s y =>
      CpsWP.pure
        ⟨resolve_deref ref target loc s, set_var_at target s y, fun _ hi =>
          Var.set_frame target s y hi⟩⟩
  onField _ f _ :=
    ⟨trivial, fun ih =>
      ih.compDep (fun _ => f.soundLens)
        (fun hm ht => by
          subst ht
          exact
            ⟨by simp [Place.erase, Place.path, Core.Place.resolve, hm.resolved], by
              simp [Place.path, State.get_snoc, hm.got, f.get_val], hm.inBounds⟩)
        (fun hm hm' hs' =>
          ⟨by simp [Place.erase, Place.path, Core.Place.resolve, hm.resolved], by
            simp [Place.path, State.set_snoc, hm.got, hm', hs'.updated], hs'.frame⟩)⟩
  onElem _ i _ :=
    ⟨trivial, fun ih =>
      ih.compDep (fun s => Elem.soundLens (i.den s))
        (fun {s _ _} hm ⟨hlt, hv⟩ => by
          subst hv
          obtain ⟨hr, hg⟩ := resolve_elem_at s hm.resolved hm.got rfl hlt
          exact ⟨hr, hg, ⟨hm.inBounds, hlt⟩⟩)
        (fun {s arr _ y _} hm ⟨hlt, ha'⟩ hs' => by
          subst ha'
          exact
            ⟨(resolve_elem_at s hm.resolved hm.got rfl hlt).1, by
              rw [Place.path, State.set_snoc, hm.got, Option.bind_some, arr_val_set arr _ y hlt,
                Option.bind_some]
              exact hs'.updated, hs'.frame⟩)⟩
  onSpan _ sv base fs loc i _ :=
    let locF : LocatedFields scope (Code.arr _ _) := ⟨_, base, fs, _, loc⟩
    ⟨fun s =>
      ((Span.soundLens (sv.get s) (i.den s)).getWP _).weaken fun _ ⟨hi, hin, hv⟩ => by
        subst hv
        exact
          ⟨resolve_span_idx (spec := ⟨_, _, _⟩) sv i s hi, get_span_at locF s ⟨_, hin⟩, ⟨hi, hin⟩⟩,
      fun s y =>
      ((Span.soundLens (sv.get s) (i.den s)).setWP _ y).comp fun _ ⟨hi, hin, ha'⟩ => by
        subst ha'
        have hsetarr :=
          arr_val_set (locF.fields.get (locF.base.get s)) ((sv.get s : Span).start + i.den s) y hin
        exact
          (Fields.setK_span_wp locF s _).map fun r hr =>
            ⟨resolve_span_idx (spec := ⟨_, _, _⟩) sv i s hi, by
              rw [Place.path, State.set_snoc, Fields.span_at locF s, Option.bind_some, hsetarr,
                Option.bind_some]
              exact hr, fun _ hj => Var.set_frame base s r hj⟩⟩

/-- Width-fitting instantiation of `PlaceAlg`, completely orthogonal to Core soundness. -/
private def Place.fitsAlg (width : Width) (scope : List Code) : PlaceAlg scope where
  PlaceOk p := p.tyOk = true
  GetP {c} _ s v := StoreFits width s → ValFits width c v
  SetP {c} _ s y s' := StoreFits width s → ValFits width c y → StoreFits width s'
  onVar _ v :=
    ⟨fun _ => CpsWP.pure fun hs => v.get_fits hs, fun _ _ =>
      CpsWP.pure fun hs hy => v.set_fits hs hy⟩
  onDeref _ _ t _ :=
    ⟨fun _ => CpsWP.pure fun hs => t.get_fits hs, fun _ _ =>
      CpsWP.pure fun hs hy => t.set_fits hs hy⟩
  onField _ f hty := by
    simp only [Place.tyOk, Bool.and_eq_true] at hty
    exact
      ⟨hty.1.1, fun ih =>
        ih.compDep (fun _ => f.fitsLens width (Bool.and_eq_true _ _ |>.mpr ⟨hty.1.2, hty.2⟩))
          (fun h1 h2 hs => h2 (h1 hs)) (fun h1 h2 h3 hs hy => h3 hs (h2 (h1 hs) hy))⟩
  onElem _ i hty := by
    simp only [Place.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    exact
      ⟨hty.1, fun ih =>
        ih.compDep (fun s => Elem.soundLens (i.den s))
          (fun h1 ⟨hlt, hv⟩ hs => arr_get_fits hty.2 hlt hv (h1 hs))
          (fun h1 ⟨hlt, ha'⟩ h3 hs hy => h3 hs (arr_set_fits hty.2 hlt ha' (h1 hs) hy))⟩
  onSpan _ sv base fs _ i hty := by
    simp only [Place.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    exact
      ⟨fun s =>
        ((Span.soundLens (sv.get s) (i.den s)).getWP _).weaken fun _ ⟨_, hin, hv⟩ hs =>
          arr_get_fits hty.2 hin hv (fs.get_fits hty.1 (base.get_fits hs)),
        fun s y =>
        ((Span.soundLens (sv.get s) (i.den s)).setWP _ y).comp fun _ ⟨_, hin, ha'⟩ =>
          ((fs.fitsLens width hty.1).setWP (base.get s) _).map fun _ hz hs hy =>
            base.set_fits hs
              (hz (base.get_fits hs)
                (arr_set_fits hty.2 hin ha' (fs.get_fits hty.1 (base.get_fits hs)) hy))⟩

/-- Core soundness `CpsLens` for `Place`, instantiated from `Place.optic_wp`. -/
private theorem Place.soundLens (width : Width) {scope : List Code} {c : Code} (p : Place scope c) :
    CpsLens p.getK p.setK (PlaceGetSpec width p) (PlaceSetSpec width p) :=
  Place.optic_wp (Place.soundAlg width scope) p trivial

/-- Width-fitting `CpsLens` for any well-typed place, instantiated from `Place.optic_wp`. -/
private theorem Place.fitsLens (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    (hty : p.tyOk = true) :
    CpsLens p.getK p.setK (fun s v => StoreFits width s → ValFits width c v)
      (fun s y s' => StoreFits width s → ValFits width c y → StoreFits width s') :=
  Place.optic_wp (Place.fitsAlg width scope) p hty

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
  simp only [SpanSpec.code, span_val, Core.Val.slice.injEq] at heq
  rcases h1 : sv.get upd.after with ⟨s1, l1⟩
  rcases h0 : sv.get upd.before with ⟨s0, l0⟩
  rw [h1, h0] at heq
  have hs1 : s1 = s0 := heq.2.1
  have hl1 : l1 = l0 := heq.2.2
  subst hs1
  subst hl1
  rfl

/-- A place whose dynamic indices are in bounds in `upd.before` and whose index variables are
untouched by `upd` still resolves to `p.path upd.before` in `upd.after.cellsState`. -/
private theorem Place.resolve_of_frame {width : Width} {scope : List Code} {c : Code}
    (p : Place scope c) (upd : SingleCellUpdate scope) :
    p.InBounds upd.before →
      (∀ j ∈ p.indexVars, j ≠ upd.root) →
      ∃ x1 : c.lean,
        p.erase.resolve width upd.after.cellsState = some (p.path upd.before) ∧
          upd.after.cellsState.get (p.path upd.before) = some (c.val x1) := by
  induction p with
  | var _ v => exact fun _ _ => ⟨v.get upd.after, resolve_var_at width v upd.after⟩
  | deref _ ref target loc =>
    exact fun _ _ =>
      ⟨target.get upd.after, resolve_deref ref target loc upd.after,
        (resolve_var_at width target upd.after).2⟩
  | field _ f ih =>
    intro hb hdisj
    obtain ⟨x1, hr1, hg1⟩ := ih hb hdisj
    exact
      ⟨f.get x1, by simp [Place.erase, Place.path, Core.Place.resolve, hr1], by
        simp [Place.path, State.get_snoc, hg1, f.get_val]⟩
  | elem _ i ih =>
    intro hb hdisj
    simp only [Place.indexVars, List.mem_append, Option.mem_toList] at hdisj
    obtain ⟨_, hr1, hg1⟩ := ih hb.1 fun j hj => hdisj j (.inr hj)
    exact
      ⟨_,
        resolve_elem_at upd.after hr1 hg1
          (atom_usize_eq_of_frame i upd fun v hv => hdisj v (.inl hv)) hb.2⟩
  | span _ sv base fs loc i =>
    intro hb hdisj
    simp only [Place.indexVars, List.mem_cons, Option.mem_toList] at hdisj
    have hsv := span_var_eq_of_frame (spec := ⟨_, _, _⟩) sv upd (hdisj sv.idx (.inl rfl))
    have hi := atom_usize_eq_of_frame i upd fun v hv => hdisj v (.inr hv)
    have hlt : i.den upd.after < (sv.get upd.after).len := by
      rw [hsv, hi]
      exact hb.1
    exact
      ⟨_, by
        simpa [Place.erase, Place.path, hsv, hi] using
          resolve_span_idx (width := width) (spec := ⟨_, _, _⟩) sv i upd.after hlt,
        get_span_at ⟨_, base, fs, _, loc⟩ upd.after ⟨_, hb.2⟩⟩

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
  cases st.cellAt path.root with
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

/-! ## Calls and parametric `Args.walk_wp` -/

namespace Args

/-- The paths of the arguments passed by reference in `s`, in order. -/
private def refPaths {scope : List Code} :
    {ps : List Param} → Args scope ps → Store scope → List Core.Path
  | _, .nil, _ => []
  | _, .val _ rest, s | _, .span _excl _sv _base _fs _loc rest, s => rest.refPaths s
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

/-- Each place passed by reference resolves in `s.cellsState` to its path in `s0` with in-bounds
indices. -/
private def Resolves {scope : List Code} (width : Width) (s s0 : Store scope) :
    {ps : List Param} → Args scope ps → Prop
  | _, .nil => True
  | _, .val _ rest | _, .span _excl _sv _base _fs _loc rest => rest.Resolves width s s0
  | _, .ref _ p rest =>
    (p.erase.resolve width s.cellsState = some (p.path s0) ∧ p.InBounds s0) ∧
      rest.Resolves width s s0

/-- The values `xs` that the arguments pass in `s`. -/
private def Pass {scope : List Code} (s : Store scope) :
    {ps : List Param} → Args scope ps → Store (Param.codes ps) → Prop
  | _, .nil, _ => True
  | _, .val a rest, xs => xs.1 = a.den s ∧ rest.Pass s xs.2
  | _, .ref (c := c) _ p rest, xs =>
    s.cellsState.get (p.path s) = some (c.val xs.1) ∧ rest.Pass s xs.2
  | _, .span (c := c) (path := path) _ sv _ _ _ rest, xs =>
    (∃ elems,
        s.cellsState.get path = some (.agg elems) ∧
          (Code.slice c).val xs.1 = .agg ((elems.drop (sv.get s).start).take (sv.get s).len)) ∧
      rest.Pass s xs.2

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
    (s : Store scope) (args : Args scope ps) (c1 c2 : Bool) : Prop where
  /-- the count of lent arguments is determined by `c1` and `c2` -/
  lentEq : args.lent = (if c2 then 0 else if c1 then 1 else 2)
  /-- the count of reference arguments equals the remaining exclusive slots -/
  refsEq : args.refs = (if c2 then 0 else if c1 then 1 else 2)
  /-- `borrow2Paths` coincides with `refPaths` -/
  pathsEq : args.borrow2Paths s = args.refPaths s
  /-- every borrow entry in `args.borrows` is exclusive and resolves to its path -/
  borrowsResolve :
    args.Resolves width s s → ExclBorrowsResolve width s.cellsState args.borrows (args.refPaths s)

/-- Counting exclusive references determines `lent`, `refs`, `borrow2Paths`, and borrow
resolution. -/
private theorem countExcl2_props {scope : List Code} {width : Width} {s : Store scope} :
    ∀ {ps : List Param} (args : Args scope ps) {c1 c2 : Bool},
      args.countExcl2 c1 c2 = true → CountExcl2Out width s args c1 c2
  | _, .nil, _, false, h => by cases h
  | _, .nil, _, true, _ => ⟨rfl, rfl, rfl, fun _ => .nil⟩
  | _, .val _ rest, _, _, h | _, .span false sv _ _ _ rest, _, _, h =>
    let out := countExcl2_props (width := width) (s := s) rest h
    ⟨out.lentEq, out.refsEq, out.pathsEq, out.borrowsResolve⟩
  | _, .span true .., _, _, h => by cases h
  | _, .ref b _ rest, c1, c2, h => by
    cases b <;> cases c2 <;> simp only [countExcl2] at h
    all_goals try cases h
    cases c1
    all_goals
      have out := countExcl2_props (width := width) (s := s) rest h
      have hl := out.lentEq
      have hr := out.refsEq
      simp only [Bool.false_eq_true, ↓reduceIte] at hl hr
      exact
        ⟨by simp [lent, hl], by simp [refs, hr], by simp [borrow2Paths, refPaths, out.pathsEq],
          fun hres => .cons hres.1.1 (out.borrowsResolve hres.2)⟩

/-- An argument list with zero lent arguments is static. -/
private theorem static_of_lent {scope : List Code} {ps : List Param} {args : Args scope ps}
    (h : args.lent = 0) : args.static = true := by
  induction args with
  | span excl sv base fs loc rest ih => cases excl <;> simp_all [lent, static]
  | _ => simp_all [lent, static]

/-- Whether `args` satisfies the non-`borrow2` branch of `Args.ok`. -/
private abbrev argsBasicOk {scope : List Code} {ps : List Param} (args : Args scope ps) : Bool :=
  args.lent ≤ 1 || args.static

/-- If adding one lent argument still satisfies `argsBasicOk`, the tail is `argsBasicOk` and
static. -/
private theorem ok_tail_of_succ {scope : List Code} {ps : List Param} {rest : Args scope ps}
    (h : (rest.lent + 1 ≤ 1 || rest.static) = true) :
    argsBasicOk rest = true ∧ rest.static = true := by
  rcases Bool.or_eq_true _ _ |>.mp h with h | h
  · have h0 : rest.lent = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (of_decide_eq_true h))
    exact ⟨by simp [argsBasicOk, h0], static_of_lent h0⟩
  · exact ⟨by simp [argsBasicOk, h], h⟩

/-- A `basicOk` argument list starting with a reference argument has a `basicOk` and static tail. -/
private theorem ok_ref {scope : List Code} {ps : List Param} :
    ∀ {exclusive : Bool} {c : Code} {p : Place scope c} {rest : Args scope ps},
      argsBasicOk (Args.ref exclusive p rest) = true →
        argsBasicOk rest = true ∧ rest.static = true :=
  fun h =>
  ok_tail_of_succ
    (by
      simp only [argsBasicOk, lent, static_ref, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
      exact h.imp id And.right)

/-- A `basicOk` argument list starting with a span argument has a `basicOk` tail, which is static
when the span is exclusive. -/
private theorem ok_span {scope : List Code} {ps : List Param} {exclusive : Bool} :
    ∀ {c root : Code} {e : Bool} {path : Core.Path} {n : Nat} {sv : Var scope (Code.span e path c)}
      {base : Var scope root} {fs : Fields root (Code.arr c n)}
      {loc : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true}
      {rest : Args scope ps},
      argsBasicOk (Args.span exclusive sv base fs loc rest) = true →
        argsBasicOk rest = true ∧ (exclusive = true → rest.static = true) := by
  cases exclusive
  · exact fun h => ⟨h, nofun⟩
  · exact fun h => ⟨(ok_tail_of_succ h).1, fun _ => (ok_tail_of_succ h).2⟩

/-- Static reference arguments resolve identically in any other store of `scope`. -/
private theorem Resolves.move {scope : List Code} {width : Width} {s0 : Store scope}
    (s s' : Store scope) :
    ∀ {ps : List Param} {args : Args scope ps},
      args.static = true → args.Resolves width s s0 → args.Resolves width s' s0
  | _, .nil, _, _ => trivial
  | _, .val _ rest, hok, h => Resolves.move s s' (args := rest) hok h
  | _, .span excl sv _ _ _ rest, hok, h => Resolves.move s s' (args := rest) hok h
  | _, .ref _ p rest, hok, hres => by
    obtain ⟨hp, hr⟩ := and_true_pair (by simpa [static_ref] using hok)
    have e := p.resolve_static width hp (pre := []) (s := s) (st := s.cellsState) rfl
    have e' := p.resolve_static width hp (pre := []) (s := s') (st := s'.cellsState) rfl
    simp only [List.length_nil, shiftPlace_zero] at e e'
    exact ⟨⟨e'.trans (e.symm.trans hres.1.1), hres.1.2⟩, Resolves.move s s' hr hres.2⟩

/-- After writing the first exclusive reference argument of a `borrow2` call, the second argument
still resolves to its original path when `borrow2Check` holds. -/
private theorem Resolves.move_after_setK {scope : List Code} {width : Width}
    (upd : SingleCellUpdate scope) :
    ∀ {ps : List Param} {args : Args scope ps},
      args.countExcl2 true false = true →
        args.borrow2Check (some upd.root) = true →
        args.Resolves width upd.before upd.before → args.Resolves width upd.after upd.before
  | _, .nil, hc2, _, _ => by cases hc2
  | _, .val _ rest, hc2, hc, hres => Resolves.move_after_setK upd (args := rest) hc2 hc hres
  | _, .span false sv _ _ _ rest, hc2, hc, hres =>
    Resolves.move_after_setK upd (args := rest) hc2 hc hres
  | _, .span true .., hc2, _, _ | _, .ref false .., hc2, _, _ => by cases hc2
  | _, .ref true q rest, hc2, hc, hres => by
    have hl0 : rest.lent = 0 :=
      (countExcl2_props (width := width) (s := upd.before) rest hc2).lentEq
    simp only [borrow2Check, Bool.and_eq_true, Bool.not_eq_eq_eq_not] at hc
    obtain ⟨_, hrq, _⟩ :=
      q.resolve_of_frame upd hres.1.2 fun j hj heq => by
        subst heq
        simp_all
    exact ⟨⟨hrq, hres.1.2⟩, Resolves.move upd.before upd.after (static_of_lent hl0) hres.2⟩

/-- Evidence that the head argument of `args` is non-exclusive and skipped by `Args.writeK`. -/
private inductive Skip {scope : List Code} :
    {p : Param} →
      {ps : List Param} →
      Args scope (p :: ps) →
        Args scope ps → (Store (Param.finals (p :: ps)) → Store (Param.finals ps)) → Prop
  | val (a) (rest) : Skip (.val a rest) rest id
  | ref (p) (rest) : Skip (.ref false p rest) rest id
  | span (sv base fs loc) (rest) : Skip (.span false sv base fs loc rest) rest id

/-- Closure obligations for one `Args.ref` step in `ArgsWalkAlg.readRef`. This is proof-only
evidence. -/
private structure ReadRefStep {scope : List Code} {e : Bool} {c : Code} {ps : List Param}
    (placeAlg : PlaceAlg scope) (ReadPre : {qs : List Param} → Args scope qs → Store scope → Prop)
    (ReadPost : {qs : List Param} → Args scope qs → Store scope → Store (Param.codes qs) → Prop)
    (p : Place scope c) (rest : Args scope ps) (s : Store scope) : Prop where
  /-- static side condition for reading `p` via `placeAlg` -/
  placeOk : placeAlg.PlaceOk p
  /-- precondition for the tail arguments -/
  restPre : ReadPre rest s
  /-- combines the place read postcondition with the tail read postcondition -/
  combine : ∀ x xs, placeAlg.GetP p s x → ReadPost rest s xs → ReadPost (.ref e p rest) s (x, xs)

/-- Orthogonal algebraic parameters for `Args.walk_wp`, factoring both `Args.storeK` and
`Args.writeK` across Core soundness and width fitting via `placeAlg`. This is a mix: `placeAlg`,
`ReadPre`, `ReadPost`, `WritePre`, and `WritePost` are parameters and the remaining fields are
proof-only closure laws. -/
private structure ArgsWalkAlg (scope : List Code) where
  /-- place optic algebra used for reference arguments -/
  placeAlg : PlaceAlg scope
  /-- precondition for `Args.storeK` -/
  ReadPre : {ps : List Param} → Args scope ps → Store scope → Prop
  /-- postcondition for `Args.storeK` -/
  ReadPost : {ps : List Param} → Args scope ps → Store scope → Store (Param.codes ps) → Prop
  /-- `storeK` base case -/
  readNil : ∀ s, ReadPre .nil s → ReadPost .nil s ()
  /-- `storeK` by-value step -/
  readVal :
    ∀ {c ps s} (a : Atom scope c) (rest : Args scope ps),
      ReadPre (.val a rest) s →
        ReadPre rest s ∧ ∀ xs, ReadPost rest s xs → ReadPost (.val a rest) s (a.den s, xs)
  /-- `storeK` reference step -/
  readRef :
    ∀ {e c ps s} (p : Place scope c) (rest : Args scope ps),
      ReadPre (.ref e p rest) s → ReadRefStep (e := e) placeAlg ReadPre ReadPost p rest s
  /-- `storeK` slice step -/
  readSpan :
    ∀ {e c root path n ps s} (excl : Bool) (sv : Var scope (Code.span e path c))
      (base : Var scope root) (fs : Fields root (Code.arr c n)) (loc) (rest : Args scope ps),
      ReadPre (.span excl sv base fs loc rest) s →
        ReadPre rest s ∧
          ∀ x xs,
            Op.spanElems (fs.get (base.get s)) (sv.get s) = some x →
              ReadPost rest s xs → ReadPost (.span excl sv base fs loc rest) s (x, xs)
  /-- precondition for `Args.writeK` -/
  WritePre :
    {ps : List Param} → Args scope ps → Store scope → Store scope → Store (Param.finals ps) → Prop
  /-- postcondition for `Args.writeK` -/
  WritePost :
    {ps : List Param} →
      Args scope ps → Store scope → Store scope → Store (Param.finals ps) → Store scope → Prop
  /-- `writeK` base case -/
  writeNil : ∀ s0 s, WritePre .nil s0 s () → WritePost .nil s0 s () s
  /-- `writeK` non-exclusive head skip (by-value, shared ref, or shared span) -/
  writeSkip :
    ∀ {p ps s0 s ys toRest} {args : Args scope (p :: ps)} {rest : Args scope ps},
      Skip args rest toRest →
        WritePre args s0 s ys →
        WritePre rest s0 s (toRest ys) ∧
          ∀ s', WritePost rest s0 s (toRest ys) s' → WritePost args s0 s ys s'
  /-- `writeK` exclusive-reference update -/
  writeRef :
    ∀ {c ps s0 s ys} (p : Place scope c) (rest : Args scope ps),
      WritePre (.ref true p rest) s0 s ys →
        placeAlg.PlaceOk p ∧
          ∀ s1,
            placeAlg.SetP p s ys.1 s1 →
              WritePre rest s0 s1 ys.2 ∧
                ∀ s', WritePost rest s0 s1 ys.2 s' → WritePost (.ref true p rest) s0 s ys s'
  /-- `writeK` exclusive-span splice and field-chain update -/
  writeSpan :
    ∀ {c root ps e path n A s0 s ys a'} (sv : Var scope (Code.span e path c))
      (base : Var scope root) (fs : Fields root (Code.arr c n)) (loc) (rest : Args scope ps),
      WritePre (.span true sv base fs loc rest) s0 s ys →
        Op.spanWrite (fs.get (base.get s)) (sv.get s0) ys.1 = some a' →
        CpsWP (A := A) (fs.setK (base.get s) a') fun z =>
          WritePre rest s0 (base.set s z) ys.2 ∧
            ∀ s',
              WritePost rest s0 (base.set s z) ys.2 s' →
                WritePost (.span true sv base fs loc rest) s0 s ys s'

/-- Proves `Args.storeK` and `Args.writeK` parametrically once for every `ArgsWalkAlg`. -/
private theorem walk_wp {scope : List Code} (alg : ArgsWalkAlg scope) {ps : List Param}
    (args : Args scope ps) :
    (∀ {A : Type} (s : Store scope),
        alg.ReadPre args s → CpsWP (A := A) (args.storeK s) (alg.ReadPost args s)) ∧
      (∀ {A : Type} (s0 s : Store scope) (ys : Store (Param.finals ps)),
        alg.WritePre args s0 s ys →
          CpsWP (A := A) (args.writeK s0 s ys) (alg.WritePost args s0 s ys)) := by
  refine ⟨fun s hp => ?_, fun s0 s ys hp => ?_⟩
  · induction args with
    | nil => exact CpsWP.pure (alg.readNil s hp)
    | val a rest ih =>
      obtain ⟨h1, h2⟩ := alg.readVal a rest hp
      exact (ih h1).map fun _ => h2 _
    | ref _ p rest ih =>
      have hstep := alg.readRef p rest hp
      exact
        ((Place.optic_wp alg.placeAlg p hstep.placeOk).getWP s).comp fun x hx =>
          (ih hstep.restPre).map fun xs hxs => hstep.combine x xs hx hxs
    | span excl sv base fs loc rest
      ih =>
      obtain ⟨h1, h2⟩ := alg.readSpan excl sv base fs loc rest hp
      exact
        (CpsWP.bind_opt fun _ hx => hx).comp fun x hx => (ih h1).map fun xs hxs => h2 x xs hx hxs
  · induction args generalizing s with
    | nil => exact CpsWP.pure (alg.writeNil s0 s hp)
    | val a rest ih =>
      obtain ⟨h1, h2⟩ := alg.writeSkip (.val a rest) hp
      exact (ih s ys h1).weaken fun _ => h2 _
    | ref excl p rest ih =>
      cases excl with
      | false =>
        obtain ⟨h1, h2⟩ := alg.writeSkip (.ref p rest) hp
        exact (ih s ys h1).weaken fun _ => h2 _
      | true =>
        obtain ⟨hok, hstep⟩ := alg.writeRef p rest hp
        exact
          ((Place.optic_wp alg.placeAlg p hok).setWP s ys.1).comp fun s1 hs1 =>
            let ⟨h1, h2⟩ := hstep s1 hs1
            (ih s1 ys.2 h1).weaken fun _ => h2 _
    | span excl sv base fs loc rest ih =>
      cases excl with
      | false =>
        obtain ⟨h1, h2⟩ := alg.writeSkip (.span sv base fs loc rest) hp
        exact (ih s ys h1).weaken fun _ => h2 _
      | true =>
        exact
          (CpsWP.bind_opt fun _ ha' => ha').comp fun _ ha' =>
            (alg.writeSpan sv base fs loc rest hp ha').comp fun z ⟨h1, h2⟩ =>
              (ih (base.set s z) ys.2 h1).weaken fun _ => h2 _

/-- Inputs and result extractors for one CPS call skeleton eliminated by `Args.runCall`. This is
data. -/
private structure CallRun (scope : List Code) (ps : List Param) (result c : Code) where
  /-- return record type produced by the underlying callee -/
  callTy : Type
  /-- continuation answer type -/
  ansTy : Type
  /-- caller store before the call -/
  store : Store scope
  /-- caller continuation -/
  kont : Kont result scope c ansTy
  /-- final answer produced by the continuation -/
  ans : ansTy
  /-- callee invocation taking the marshaled argument store -/
  callOpt : Store (Param.codes ps) → Option callTy
  /-- extracts the return value from `callTy` -/
  toResult : callTy → c.lean
  /-- extracts the final exclusive argument values from `callTy` -/
  toFinals : callTy → Store (Param.finals ps)
  /-- extracts the post-call world from `callTy` -/
  toWorld : callTy → World

/-- Eliminates the `withDisjoint` / `storeK` / `bind` / `writeK` CPS call skeleton using
`Args.walk_wp`. -/
private theorem runCall {scope : List Code} {ps : List Param} {result c : Code}
    (alg : ArgsWalkAlg scope) (args : Args scope ps) (run : CallRun scope ps result c) :
    ∀ {P : Prop},
      alg.ReadPre args run.store →
        args.withDisjoint run.store
            (args.storeK run.store fun xs =>
              bind (run.callOpt xs) fun r =>
                args.writeK run.store run.store (run.toFinals r) fun s' =>
                  run.kont.next s' (run.toWorld r) (run.toResult r)) =
          some run.ans →
        ((args.isBorrow2 = true → args.disjointOk run.store = true) →
          ∀ xs r,
            alg.ReadPost args run.store xs →
              run.callOpt xs = some r →
              alg.WritePre args run.store run.store (run.toFinals r) ∧
                ∀ s',
                  alg.WritePost args run.store run.store (run.toFinals r) s' →
                    run.kont.next s' (run.toWorld r) (run.toResult r) = some run.ans → P) →
        P := by
  intro P hpre h hcont
  obtain ⟨hstore, hwrite⟩ := walk_wp alg args
  have hguard :
    (args.isBorrow2 = true → args.disjointOk run.store = true) ∧
      (args.storeK run.store fun xs =>
          bind (run.callOpt xs) fun r =>
            args.writeK run.store run.store (run.toFinals r) fun s' =>
              run.kont.next s' (run.toWorld r) (run.toResult r)) =
        some run.ans := by
    cases hb : args.isBorrow2 <;> simp only [withDisjoint, hb] at h
    · exact ⟨nofun, h⟩
    · split at h
      · exact ⟨fun _ => ‹_›, h⟩
      · cases h
  obtain ⟨xs, hxs, h2⟩ := (hstore _ hpre).elim hguard.2
  obtain ⟨r, hr, h3⟩ := Option.bind_eq_some_iff.mp h2
  obtain ⟨hwpre, hfinish⟩ := hcont hguard.1 xs r hxs hr
  obtain ⟨s', hs', h4⟩ := (hwrite _ _ _ hwpre).elim h3
  exact hfinish s' hs' h4

/-- Postcondition of `Args.writeK` soundness stating that an updated caller store `s'` retains
every kept variable and matches Core's `writeBack` under any cell prefix. This is proof-only
evidence. -/
private structure WriteBackSpec {scope : List Code} {ps : List Param} (args : Args scope ps)
    (s0 s : Store scope) (fs : Store (Param.finals ps)) (s' : Store scope) : Prop where
  /-- every variable kept by `args` retains its value -/
  frame : ∀ i, args.keeps i = true → s'.cells[i]? = s.cells[i]?
  /-- Core's `writeBack` under any prefix of cells writes `s'.cells` -/
  writeBack :
    ∀ (st' : State) (pre : List Val),
      st'.cells = pre ++ s.cells →
        st'.writeBack (ps.map Param.ty) (args.coreVals s0) fs.cells =
          some { st' with cells := pre ++ s'.cells }

/-- Preconditions for `Args.writeK` soundness in `soundArgsAlg`. This is proof-only evidence. -/
private structure SoundWritePre {scope : List Code} (width : Width) {ps : List Param}
    (args : Args scope ps) (s0 s : Store scope) : Prop where
  /-- every by-value parameter has a non-by-ref Core type -/
  wf : Param.wf ps = true
  /-- the call arguments satisfy `Args.ok` -/
  ok : args.ok = true
  /-- every reference argument resolves in `s` to its original path in `s0` -/
  resolves : args.Resolves width s s0
  /-- `borrow2` write-back begins from the original store `s0` -/
  initEq : args.isBorrow2 = true → s = s0

/-- Advancing write-back past an exclusive reference argument leaves the tail `ok`, non-`borrow2`,
and resolving in the updated state. -/
private theorem writeK_ref_next (width : Width) {scope : List Code} {c : Code} {ps : List Param}
    (p : Place scope c) (rest : Args scope ps) :
    ∀ {s0 s s1 : Store scope},
      (Args.ref true p rest).ok = true →
        rest.Resolves width s s0 →
        ((Args.ref true p rest).isBorrow2 = true → s = s0) →
        (∀ i, i ≠ p.root → s1.cells[i]? = s.cells[i]?) →
        rest.ok = true ∧ rest.isBorrow2 = false ∧ rest.Resolves width s1 s0 := by
  intro s0 s s1 hok hres hinit hframe
  by_cases hb : (Args.ref true p rest).isBorrow2 = true
  · have hb' := (isBorrow2_eq _).symm.trans hb
    have hc1 : rest.countExcl2 true false = true := (and_true_pair hb').2
    have hl1 : rest.lent = 1 := (countExcl2_props (width := width) (s := s0) rest hc1).lentEq
    have hchk : rest.borrow2Check (some p.root) = true := by
      have hstat : (Args.ref true p rest).static = false :=
        (Bool.not_eq_true' _).mp (and_true_pair hb').1
      simpa [Args.ok, lent, hl1, hb, hstat, borrow2Check] using hok
    have hnb2 : rest.isBorrow2 = false :=
      Bool.eq_false_iff.mpr fun hb2 => by
        have hl2 : rest.lent = 2 :=
          (countExcl2_props (width := width) (s := s0) rest
              (and_true_pair ((isBorrow2_eq _).symm.trans hb2)).2).lentEq
        omega
    have hEq := hinit hb
    subst hEq
    exact
      ⟨by simp [Args.ok, hl1], hnb2, Resolves.move_after_setK ⟨p.root, s, s1, hframe⟩ hc1 hchk hres⟩
  · obtain ⟨hr, hs⟩ := ok_ref (by simpa [Args.ok, hb] using hok)
    exact ⟨by simp [Args.ok, hr], by simp [isBorrow2_eq, hs], Resolves.move s s1 hs hres⟩

/-- Combines an exclusive slice splice and root-variable write-back with the tail `WriteBackSpec`. -/
private theorem writeBack_span_cons {scope : List Code} {c : Code} {ps : List Param} {e : Bool}
    {n : Nat} (locF : LocatedFields scope (Code.arr c n)) :
    ∀ {sv : Var scope (Code.span e locF.path c)} {rest : Args scope ps} {s0 s s' : Store scope}
      {ys : Store (Param.finals (Param.bySlice true c :: ps))} {a' : Arr c.lean n}
      {z : locF.root.lean},
      Op.spanWrite (locF.fields.get (locF.base.get s)) (sv.get s0) ys.1 = some a' →
        s.cellsState.set locF.path ((Code.arr c n).val a') =
          some { s.cellsState with cells := (locF.base.set s z).cells } →
        WriteBackSpec rest s0 (locF.base.set s z) ys.2 s' →
        WriteBackSpec (Args.span true sv locF.base locF.fields locF.located rest) s0 s ys s' :=
  fun {sv _ s0 s _ ys a' z} ha' hz' wb => by
  have harr := Fields.span_at locF s
  obtain ⟨hbounds, ha''⟩ := Op.splice_eq_some.mp ha'
  refine
    ⟨fun i hi => by
      simp only [keeps, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
      exact (wb.frame i hi.2).trans (Var.set_frame locF.base s z (Ne.symm hi.1)),
      fun st' pre hst' => ?_⟩
  have hlen : (ys.1.toList.map c.val).length = (sv.get s0).len := by
    simpa [List.length_map, Slice.len] using hbounds.2.2
  have hroot_lt := State.root_lt_of_get harr
  have hagg :
    Val.agg
        (List.take (sv.get s0).start (List.map c.val (locF.fields.get (locF.base.get s)).toList) ++
          List.map c.val ys.1.toList ++
          List.drop ((sv.get s0).start + (sv.get s0).len)
            (List.map c.val (locF.fields.get (locF.base.get s)).toList)) =
      (Code.arr c n).val a' := by
    refine Eq.trans ?_ (congrArg (Code.arr c n).val ha'')
    change Val.agg _ = Val.agg (List.map c.val _)
    simp [List.map_take, List.map_drop]
    rfl
  rw [arr_val] at harr
  rw [show ys.cells = (Code.slice c).val ys.1 :: Store.cells (codes := Param.finals ps) ys.2 from
      rfl]
  simp only [List.map_cons, Param.ty, coreVals, State.writeBack, Core.Ty.isExclusive, ite_true,
    State.writeArg, span_val, slice_val, State.get_pre (st := s.cellsState) hst' hroot_lt, harr,
    hlen, State.set_pre (st := s.cellsState) hst' hroot_lt, hagg, hz', Option.map_some]
  exact wb.writeBack { st' with cells := pre ++ (locF.base.set s z).cells } pre rfl

/-- Non-exclusive head skip step for `soundArgsAlg.writeSkip`. -/
private theorem soundArgs_writeSkip {scope : List Code} {width : Width} {p : Param}
    {ps : List Param} {toRest : Store (Param.finals (p :: ps)) → Store (Param.finals ps)} :
    ∀ {s0 s : Store scope} {ys : Store (Param.finals (p :: ps))} {args : Args scope (p :: ps)}
      {rest : Args scope ps},
      Skip args rest toRest →
        SoundWritePre width args s0 s →
        SoundWritePre width rest s0 s ∧
          ∀ s', WriteBackSpec rest s0 s (toRest ys) s' → WriteBackSpec args s0 s ys s' :=
  fun {s0 s ys args rest} hskip hp => by
  have hwf : Param.byValueOk p = true ∧ Param.wf ps = true := by
    simpa [Param.wf, List.all_cons, Bool.and_eq_true] using hp.wf
  cases hskip with
  | @val c a
    _ =>
    have hne : c.ty.isExclusive = false := by
      cases hty : c.ty <;> simp_all [Param.byValueOk, Core.Ty.isByRef, Core.Ty.isExclusive]
    exact
      ⟨⟨hwf.2, hp.ok, hp.resolves, hp.initEq⟩, fun _ wb =>
        ⟨wb.frame, fun st' pre hst' => by
          simp only [coreVals, List.map_cons, State.writeBack, Param.ty, hne]
          exact wb.writeBack st' pre hst'⟩⟩
  | ref q
    _ =>
    have hnb : (Args.ref false q rest).isBorrow2 = false := by simp [isBorrow2_eq, countExcl2]
    obtain ⟨hr, hs⟩ := ok_ref (by simpa [Args.ok, hnb] using hp.ok)
    exact
      ⟨⟨hwf.2, by simp [Args.ok, hr], hp.resolves.2, fun hb => by simp [isBorrow2_eq, hs] at hb⟩,
        fun _ wb =>
        ⟨wb.frame, fun st' pre hst' => by
          simp only [coreVals, List.map_cons, State.writeBack, Param.ty, Core.Ty.isExclusive]
          exact wb.writeBack st' pre hst'⟩⟩
  | span sv base fs loc _ =>
    exact
      ⟨⟨hwf.2, hp.ok, hp.resolves, hp.initEq⟩, fun _ wb =>
        ⟨wb.frame, fun st' pre hst' => by
          simp only [coreVals, List.map_cons, State.writeBack, Param.ty, Core.Ty.isExclusive]
          exact wb.writeBack st' pre hst'⟩⟩

/-- Exclusive reference write-back step for `soundArgsAlg.writeRef`. -/
private theorem soundArgs_writeRef {scope : List Code} {width : Width} {c : Code} {ps : List Param}
    (p : Place scope c) (rest : Args scope ps) :
    ∀ {s0 s : Store scope} {ys : Store (Param.finals (Param.byRef true c :: ps))},
      SoundWritePre width (.ref true p rest) s0 s →
        ∀ s1,
          PlaceSetSpec width p s ys.1 s1 →
            SoundWritePre width rest s0 s1 ∧
              ∀ s',
                WriteBackSpec rest s0 s1 ys.2 s' → WriteBackSpec (.ref true p rest) s0 s ys s' :=
  fun {s0 s ys} hp s1 sOut => by
  have hwf : Param.wf ps = true := (and_true_pair (by simpa [Param.wf] using hp.wf)).2
  obtain ⟨hok', hnb2, hres''⟩ :=
    writeK_ref_next width p rest hp.ok hp.resolves.2 hp.initEq sOut.frame
  have hset := sOut.updated
  rw [Option.some.inj (sOut.resolved.symm.trans hp.resolves.1.1)] at hset
  refine
    ⟨⟨hwf, hok', hres'', fun hb => by simp [hnb2] at hb⟩, fun s' wb =>
      ⟨fun i hi => by
        simp only [keeps, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
        rw [wb.frame i hi.2, sOut.frame i (Ne.symm hi.1)], fun st' pre hst' => by
        rw [show ys.cells = c.val ys.1 :: Store.cells (codes := Param.finals ps) ys.2 from rfl]
        simp only [List.map_cons, Param.ty, coreVals, State.writeBack, Core.Ty.isExclusive,
          ite_true, State.writeArg,
          State.set_pre (st := s.cellsState) hst' (State.root_lt_of_set hset), hset,
          Option.map_some]
        exact wb.writeBack { st' with cells := pre ++ s1.cells } pre rfl⟩⟩

/-- Soundness instantiation of `ArgsWalkAlg`, completely orthogonal to width fitting. -/
private def soundArgsAlg (width : Width) (scope : List Code) : ArgsWalkAlg scope where
  placeAlg := Place.soundAlg width scope
  ReadPre _args _s := True
  ReadPost args s xs := args.Pass s xs ∧ args.Resolves width s s
  readNil _ _ := ⟨trivial, trivial⟩
  readVal _ _ _ := ⟨trivial, fun _ h => ⟨⟨rfl, h.1⟩, h.2⟩⟩
  readRef _ _ _ :=
    ⟨trivial, trivial, fun _ _ g h => ⟨⟨g.got, h.1⟩, ⟨⟨g.resolved, g.inBounds⟩, h.2⟩⟩⟩
  readSpan {e c root path n ps s} _ sv base fs loc _ _ :=
    ⟨trivial, fun _ _ hx h => by
      obtain ⟨_, rfl⟩ := Op.sliceArr_eq_some.mp hx
      have harr := Fields.span_at ⟨_, base, fs, _, loc⟩ s
      exact
        ⟨⟨⟨_, by rwa [arr_val] at harr, congrArg Val.agg (by simp [List.map_take, List.map_drop])⟩,
            h.1⟩,
          h.2⟩⟩
  WritePre args s0 s _ys := SoundWritePre width args s0 s
  WritePost args s0 s ys s' := WriteBackSpec args s0 s ys s'
  writeNil _ _ _ :=
    ⟨fun _ _ => rfl, fun st' _ hst' => by
      rw [← hst']
      rfl⟩
  writeSkip hskip hp := soundArgs_writeSkip hskip hp
  writeRef p rest hp := ⟨trivial, soundArgs_writeRef p rest hp⟩
  writeSpan sv base fs loc rest hp ha' :=
    (Fields.setK_span_wp ⟨_, base, fs, _, loc⟩ _ _).weaken fun _ hz => by
      have hwf : Param.wf _ = true := (and_true_pair (by simpa [Param.wf] using hp.wf)).2
      have hnb : (Args.span true sv base fs loc rest).isBorrow2 = false := by
        simp [isBorrow2_eq, countExcl2]
      obtain ⟨hr, hs⟩ := ok_span (by simpa [Args.ok, hnb] using hp.ok)
      exact
        ⟨⟨hwf, by simp [Args.ok, hr], Resolves.move _ _ (hs rfl) hp.resolves, fun hb => by
            simp [isBorrow2_eq, hs rfl] at hb⟩,
          fun _ wb => writeBack_span_cons ⟨_, base, fs, _, loc⟩ ha' hz wb⟩

/-- Preconditions for `Args.writeK` width-fitting in `fitsArgsAlg`. This is proof-only evidence. -/
private structure FitsWritePre {scope : List Code} (width : Width) {ps : List Param}
    (args : Args scope ps) (s : Store scope) (ys : Store (Param.finals ps)) : Prop where
  /-- argument places and spans satisfy `Args.tyOk` -/
  tyOk : args.tyOk = true
  /-- caller store fits at `width` -/
  storeFits : StoreFits width s
  /-- exclusive final values fit at `width` -/
  finalsFits : StoreFits width ys

/-- Width-fitting instantiation of `ArgsWalkAlg`, completely orthogonal to Core soundness. -/
private def fitsArgsAlg (width : Width) (scope : List Code) : ArgsWalkAlg scope where
  placeAlg := Place.fitsAlg width scope
  ReadPre args s := args.tyOk = true ∧ StoreFits width s
  ReadPost _args _s xs := StoreFits width xs
  readNil _ _ := trivial
  readVal a _ hp := ⟨hp, fun _ hxs => ⟨a.den_fits width hp.2, hxs⟩⟩
  readRef _ _ hp :=
    let ⟨hp1, hrest⟩ := and_true_pair hp.1
    ⟨(and_true_pair hp1).1, ⟨hrest, hp.2⟩, fun _ _ hx hxs => ⟨hx hp.2, hxs⟩⟩
  readSpan _ _ base fs _ _ hp :=
    let ⟨hp1, hrest⟩ := and_true_pair hp.1
    ⟨⟨hrest, hp.2⟩, fun _ _ hx hxs =>
      ⟨spanElems_fits (fs.get_fits (and_true_pair hp1).1 (base.get_fits hp.2)) hx, hxs⟩⟩
  WritePre args _s0 s ys := FitsWritePre width args s ys
  WritePost _args _s0 _s _ys s' := StoreFits width s'
  writeNil _ _ hp := hp.storeFits
  writeSkip hskip hp := by
    cases hskip with
    | val _ _ => exact ⟨⟨hp.tyOk, hp.storeFits, hp.finalsFits⟩, fun _ h => h⟩
    | ref _ _ => exact ⟨⟨(and_true_pair hp.tyOk).2, hp.storeFits, hp.finalsFits⟩, fun _ h => h⟩
    | span sv base fs loc rest =>
      exact ⟨⟨(and_true_pair hp.tyOk).2, hp.storeFits, hp.finalsFits⟩, fun _ h => h⟩
  writeRef _ _ hp :=
    let ⟨hp1, hrest⟩ := and_true_pair hp.tyOk
    ⟨(and_true_pair hp1).1, fun _ hs1 =>
      ⟨⟨hrest, hs1 hp.storeFits hp.finalsFits.1, hp.finalsFits.2⟩, fun _ h => h⟩⟩
  writeSpan _ base fs _ _ hp ha' :=
    let ⟨hp1, hrest⟩ := and_true_pair hp.tyOk
    let hfs := (and_true_pair hp1).1
    ((fs.fitsLens width hfs).setWP (base.get _) _).weaken fun _ hz =>
      ⟨⟨hrest,
          base.set_fits hp.storeFits
            (hz (base.get_fits hp.storeFits)
              (spanWrite_fits (fs.get_fits hfs (base.get_fits hp.storeFits)) hp.finalsFits.1 ha')),
          hp.finalsFits.2⟩,
        fun _ h => h⟩

/-- Evaluating shifted call argument atoms under borrowed reference cells yields `args.coreVals`. -/
private theorem atoms_eval {scope : List Code} (width : Width) (s : Store scope) (pre : List Val) :
    ∀ {ps : List Param} (args : Args scope ps),
      (∀ i (h : i < (args.refPaths s).length),
          pre[(args.refPaths s).length - 1 - i]? = some (.ref (args.refPaths s)[i])) →
        (args.atoms pre.length).mapM (Core.Atom.eval width (pre ++ s.cells)) =
          some (args.coreVals s)
  | _, .nil, _ => rfl
  | _, .val _ rest, hpre => by
    simp [atoms, coreVals, shiftAtom_eval, Atom.eval_erase, atoms_eval width s pre rest hpre]
  | _, .span _ sv _ _ _ rest, hpre => by
    simp only [atoms, coreVals, List.mapM_cons, shiftAtom_eval]
    simp [Core.Atom.eval, Var.getElem_cells, atoms_eval width s pre rest hpre]
  | _, .ref excl p rest, hpre => by
    have h0 := hpre 0 (by simp [refPaths])
    simp only [refPaths, List.length_cons, Nat.add_sub_cancel, Nat.sub_zero, List.getElem_cons_zero,
      refPaths_length] at h0
    have ih :=
      atoms_eval width s pre rest fun i h => by
        have := hpre (i + 1) (by simpa [refPaths] using Nat.succ_lt_succ h)
        simp only [refPaths, List.length_cons, List.getElem_cons_succ] at this
        rwa [show (rest.refPaths s).length + 1 - 1 - (i + 1) = (rest.refPaths s).length - 1 - i by
            omega] at
          this
    simp [atoms, coreVals, Core.Atom.eval,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp h0).1, h0, ih]

/-- Core's `passArgs` on `args.coreVals` yields `xs.cells` whenever `st'` agrees with `s.cellsState`
on reads. -/
private theorem passArgs {scope : List Code} {ps : List Param} (args : Args scope ps)
    (wf : Param.wf ps = true) :
    ∀ {st' : State} {s : Store scope} {xs : Store (Param.codes ps)},
      args.Pass s xs →
        (∀ path v, s.cellsState.get path = some v → st'.get path = some v) →
        st'.passArgs (ps.map Param.ty) (args.coreVals s) = some xs.cells := by
  induction args with
  | nil => exact fun _ _ => rfl
  | val _ _ ih =>
    intro _ _ _ hp hpr
    simp only [Param.wf, List.all_cons, Bool.and_eq_true, Param.byValueOk, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    simp [State.passArgs, State.passArg, Param.ty, coreVals, wf.1, ih wf.2 hp.2 hpr, hp.1,
      Param.cells_codes, Param.code]
  | ref _ _ _ ih =>
    intro _ _ _ hp hpr
    have wf2 : Param.wf _ = true := (and_true_pair (by simpa [Param.wf] using wf)).2
    simp only [List.map_cons, State.passArgs, State.passArg, Param.ty, Core.Ty.isByRef, coreVals,
      hpr _ _ hp.1, ih wf2 hp.2 hpr]
    rfl
  | span excl sv base fs loc rest ih =>
    intro _ _ _ hp hpr
    have wf2 : Param.wf _ = true := (and_true_pair (by simpa [Param.wf] using wf)).2
    obtain ⟨_, hg, hval⟩ := hp.1
    simp only [List.map_cons, State.passArgs, State.passArg, Param.ty, Core.Ty.isByRef, coreVals,
      span_val, hpr _ _ hg, ih wf2 hp.2 hpr, Param.cells_codes, Param.code, hval]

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
private theorem Resolves.borrows {scope : List Code} {width : Width} (s : Store scope) :
    ∀ {ps : List Param} {args : Args scope ps} (n : Nat),
      (n = 0 ∧ argsBasicOk args = true) ∨ args.static = true →
        args.Resolves width s s → BorrowsResolve width s.cells n args.borrows (args.refPaths s)
  | _, .nil, _, _, _ => .nil
  | _, .val _ rest, n, hok, h => Resolves.borrows s (args := rest) n hok h
  | _, .span excl sv _ _ _ rest, n, hok, h =>
    Resolves.borrows s (args := rest) n
      (hok.elim (fun h => .inl ⟨h.1, (ok_span h.2).1⟩) fun h => .inr (by simpa [static] using h)) h
  | _, .ref _ p rest, n, hok, hres => by
    refine
      .cons (fun st' more hn hc => ?_)
        (Resolves.borrows s (n + 1)
          (hok.elim (fun h => .inr (ok_ref h.2).2) fun h => .inr (by simp_all [static_ref])) hres.2)
    by_cases hp : p.static = true
    · have e := p.resolve_static width hp (pre := []) (s := s) (st := s.cellsState) rfl
      rw [List.length_nil, shiftPlace_zero] at e
      rw [← hn, p.resolve_static width hp hc, ← e, hres.1.1]
    · have hn0 : n = 0 := by rcases hok with h | h <;> simp_all [static_ref]
      subst hn0
      rw [List.length_eq_zero_iff.mp hn, List.nil_append] at hc
      rw [shiftPlace_zero, resolve_cells width (st' := s.cellsState) hc, hres.1.1]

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
  | [], _, _, st, .nil, hst, hbody => ⟨_, hbody st (by simp [hst]) rfl⟩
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
    exact
      ⟨steps, by
        simp only [borrowLets, Core.Exp.eval, hr st.tick pre rfl hst, Option.map_some,
          Outcome.value]
        rw [show pre.length + 1 = (Val.ref path :: pre).length from rfl, he]
        rfl⟩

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

/-- Evaluation specification for the inner shifted Core call under any temporary cell prefix
`pre`. -/
private def InnerCallEval {scope : List Code} {ps : List Param} (target : CallTarget ps)
    (args : Args scope ps) (s s' : Store scope) (w : World) (r : Core.CallResult) : Prop :=
  ∀ (pre : List Val) (shift : Nat) (st' : State),
    (args.atoms shift).mapM (Core.Atom.eval target.ctx.width (pre ++ s.cells)) =
        some (args.coreVals s) →
      st'.cells = pre ++ s.cells →
      st'.world = w →
      (Core.Exp.call target.callee target.sig (args.atoms shift)).eval target.ctx st' =
        some ⟨.normal r.result, ⟨pre ++ s'.cells, r.world, st'.steps + 1⟩⟩

/-- `borrow2` branch of `eval_erase`: evaluates the paired exclusive borrow, unpacks both
references, executes the shifted Core call, and pops temporary cells. -/
private theorem eval_erase_borrow2 {scope : List Code} {ps : List Param} (target : CallTarget ps)
    (args : Args scope ps) {s s' : Store scope} {w : World} :
    ∀ {steps : Nat} {r : Core.CallResult},
      args.isBorrow2 = true →
        args.disjointOk s = true →
        args.Resolves target.ctx.width s s →
        InnerCallEval target args s s' w r →
        ∃ steps',
          (args.erase (.call target.callee target.sig)).eval target.ctx ⟨s.cells, w, steps⟩ =
            some ⟨.normal r.result, ⟨s'.cells, r.world, steps'⟩⟩ :=
  fun {steps r} hb hdisj hres hstep => by
  have cOut :=
    countExcl2_props (width := target.ctx.width) (s := s) args
      (and_true_pair ((isBorrow2_eq args).symm.trans hb)).2
  have hlen2 : (args.refPaths s).length = 2 := (refPaths_length args s).trans cOut.refsEq
  have hfor' := cOut.borrowsResolve hres
  generalize hbor : args.borrows = bs at hfor'
  generalize hpaths : args.refPaths s = rps at hfor' hlen2
  have hbp := cOut.pathsEq
  rw [hpaths] at hbp
  rcases hfor' with _ | ⟨hr1, _ | ⟨hr2, _ | _⟩⟩
  all_goals try simp_all
  rename_i ty1 p1 path1 ty2 p2 path2
  let st : State := ⟨s.cells, w, steps⟩
  let st1 := st.tick.tick.push (.agg [.ref path1, .ref path2])
  let st2 := st1.tick.tick.push (.ref path1)
  let st3 := st2.tick.tick.push (.ref path2)
  have hat :=
    atoms_eval target.ctx.width s [.ref path2, .ref path1, .agg [.ref path1, .ref path2]] args
      fun i hi => by
      simp only [hpaths] at hi ⊢
      rcases i with _ | _ | _
      · rfl
      · rfl
      · simp at hi
        omega
  rw [show ([Val.ref path2, .ref path1, .agg [.ref path1, .ref path2]]).length = args.refs + 1 from
      by simp [cOut.refsEq]] at hat
  have hr1' :=
    (resolve_cells target.ctx.width (st := st.tick) (st' := s.cellsState) rfl p1).trans hr1
  have hr2' :=
    (resolve_cells target.ctx.width (st := st.tick) (st' := s.cellsState) rfl p2).trans hr2
  have h1 :
    Core.Place.resolve target.ctx.width st1.tick (.field (.var 0) 0) = some ⟨s.cells.length, [0]⟩ ∧
      st1.tick.get ⟨s.cells.length, [0]⟩ = some (.ref path1) := by
    simp [Core.Place.resolve, State.get, State.cellAt, st1, st, State.push, State.tick,
      Core.Val.get]
  have h2 :
    Core.Place.resolve target.ctx.width st2.tick (.field (.var 1) 1) = some ⟨s.cells.length, [1]⟩ ∧
      st2.tick.get ⟨s.cells.length, [1]⟩ = some (.ref path2) := by
    simp [Core.Place.resolve, State.get, State.cellAt, st2, st1, st, State.push, State.tick,
      show s.cells.length < s.cells.length + 1 + 1 by omega, Core.Val.get]
  have hcall := hstep _ _ st3 hat (by simp [st3, st2, st1, st, State.push, State.tick]) rfl
  simp only [Core.Exp.eval, Outcome.value] at hcall
  refine ⟨st3.steps + 1, ?_⟩
  change (args.erase (.call target.callee target.sig)).eval target.ctx st = _
  simp only [erase, hb, hbor, borrow2Lets, Core.Exp.eval, hr1', hr2',
    show path1.disjoint path2 = true by simpa [disjointOk, hbp] using hdisj, ite_true,
    Outcome.value]
  rw [show st.tick.tick.push (.agg [.ref path1, .ref path2]) = st1 from rfl]
  simp only [h1.1, h1.2, Option.map_some]
  rw [show st1.tick.tick.push (.ref path1) = st2 from rfl]
  simp only [h2.1, h2.2, Option.map_some]
  rw [show st2.tick.tick.push (.ref path2) = st3 from rfl, hcall]
  rfl

/-- Preconditions for `Args.eval_erase` bundling argument passing, call evaluation, and
write-back. This is proof-only evidence. -/
private structure EvalErasePre {scope : List Code} {ps : List Param} (target : CallTarget ps)
    (args : Args scope ps) (s s' : Store scope) (w : World) (xs : Store (Param.codes ps))
    (r : Core.CallResult) (fs : Store (Param.finals ps)) : Prop where
  /-- call arguments satisfy `Args.ok` -/
  ok : args.ok = true
  /-- `borrow2` arguments are pairwise disjoint in `s` -/
  disjoint : args.isBorrow2 = true → args.disjointOk s = true
  /-- `args` passes `xs` from `s` -/
  pass : args.Pass s xs
  /-- every reference argument resolves in `s` -/
  resolves : args.Resolves target.ctx.width s s
  /-- the Core callee produces `r` on `xs.cells` and `w` -/
  callEq : target.ctx.call target.callee target.sig xs.cells w = some r
  /-- `r.finals` equals `fs.cells` -/
  finalsEq : r.finals = fs.cells
  /-- writing `fs` back to `s` yields `s'` -/
  writeBack : WriteBackSpec args s s fs s'

/-- Combines argument passing, Core call evaluation, and write-back into evaluating the erased call
expression (handling both `borrow2` and general borrow-let calls). -/
private theorem eval_erase {scope : List Code} {ps : List Param} (target : CallTarget ps)
    (args : Args scope ps) {s s' : Store scope} {w : World} :
    ∀ {steps : Nat} {xs : Store (Param.codes ps)} {r : Core.CallResult}
      {fs : Store (Param.finals ps)},
      EvalErasePre target args s s' w xs r fs →
        ∃ steps',
          (args.erase (.call target.callee target.sig)).eval target.ctx ⟨s.cells, w, steps⟩ =
            some ⟨.normal r.result, ⟨s'.cells, r.world, steps'⟩⟩ :=
  fun {steps _ r _} pre => by
  have hstep : InnerCallEval target args s s' w r := fun preCells _ st' hat hc hw' => by
    have hp :=
      passArgs args target.paramsWf pre.pass fun _ _ hv =>
        (State.get_pre (st := s.cellsState) hc (State.root_lt_of_get hv)).trans hv
    simp only [Core.Exp.eval, hc, hat, target.sigParams, hp, hw', pre.callEq, pre.finalsEq,
      pre.writeBack.writeBack st' _ hc, Option.map_some, Core.Outcome.value]
  by_cases hb : args.isBorrow2 = true
  · exact eval_erase_borrow2 target args hb (pre.disjoint hb) pre.resolves hstep
  · have hnb := Bool.eq_false_iff.mpr hb
    have hat :=
      atoms_eval target.ctx.width s ((args.refPaths s).map Val.ref).reverse args fun i h => by
        rw [List.getElem?_reverse
            (by
              rw [List.length_map]
              omega)]
        simp only [List.length_map, List.getElem?_map,
          show (args.refPaths s).length - 1 - ((args.refPaths s).length - 1 - i) = i by omega,
          List.getElem?_eq_getElem h]
        rfl
    simp only [List.length_reverse, List.length_map, refPaths_length] at hat
    obtain ⟨steps', he⟩ :=
      eval_borrowLets target.ctx args.borrows (args.refPaths s) [] ⟨s.cells, w, steps⟩
        (Resolves.borrows s 0 (.inl ⟨rfl, by simpa [Args.ok, hnb] using pre.ok⟩) pre.resolves)
        (by simp) fun st' hc hw' => by
        simp only [List.append_nil] at hc ⊢
        exact hstep ((args.refPaths s).map Val.ref).reverse args.refs st' hat hc hw'
    exact ⟨steps', by simpa [erase, hnb] using he⟩

/-- Parameter shape guaranteed by `Args.tyOk` and `Param.wf` at a call site. -/
private def okForCall : Param → Prop
  | .val c => c.ty.isByRef = false
  | .ref _ c inner _ => c.ty.isByRef = false ∧ inner = c
  | .slice _ elem inner _ => inner = Code.slice elem

/-- For any parameter satisfying `okForCall`, `admitsPassed` is equivalent to `ValFits`. -/
private theorem param_admitsPassed_iff {width : Width} {p : Param} {x : p.code.lean}
    (h : okForCall p) : p.ty.admitsPassed width (p.code.val x) = true ↔ ValFits width p.code x := by
  cases p with
  | val
    c =>
    have ha : Core.Ty.admitsPassed width c.ty (c.val x) = c.ty.admits width (c.val x) := by
      cases hty : c.ty <;> simp_all [okForCall, Core.Ty.isByRef, Core.Ty.admitsPassed]
    simp only [Param.ty, Param.code, ha]
    exact (valFits_of_not_byRef h).symm
  | ref e _ _ _ => exact (valFits_of_not_byRef h.1).symm
  | slice e _ _ _ => rfl

/-- Every parameter in a well-formed, `Args.tyOk` argument list satisfies `okForCall`. -/
private theorem params_okForCall {scope : List Code} :
    ∀ {ps : List Param} (args : Args scope ps),
      Param.wf ps = true → args.tyOk = true → ∀ p ∈ ps, okForCall p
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
  | _, .span excl sv _ _ _ rest, wf, hty, _, h => by
    simp only [Param.wf, List.all_cons, Args.tyOk, Bool.and_eq_true] at wf hty
    rcases List.mem_cons.mp h with rfl | hmem
    · rfl
    · exact rest.params_okForCall wf.2 hty.2 _ hmem

/-- A fitting argument store over `okForCall` parameters satisfies `Core.admitsArgList`. -/
private theorem admitsArgList_of_storeFits (width : Width) :
    ∀ {ps : List Param} (xs : Store (Param.codes ps)),
      (∀ p ∈ ps, okForCall p) →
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
      (∀ p ∈ ps, okForCall p) →
        Core.admitsFinalList width (ps.map Param.ty) xs.cells fs.cells = true → StoreFits width fs
  | [], _, _, _, _ => trivial
  | .val c :: _, xs, fs, hnr, hadm => by
    have hex : c.ty.isExclusive = false := by
      have := hnr (.val c) (.head _)
      cases h : c.ty <;> simp_all [okForCall, Core.Ty.isByRef, Core.Ty.isExclusive]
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
  | .slice true e inner enter :: ps, xs, fs, hnr, hadm => by
    have heq : inner = Code.slice e := hnr _ (.head _)
    subst inner
    have hfs : fs.cells = (Code.slice e).val fs.1 :: Store.cells (codes := Param.finals ps) fs.2 :=
      rfl
    simp only [List.map_cons, Param.ty, Param.cells_codes, Core.admitsFinalList,
      Core.Ty.isExclusive, ↓reduceIte, hfs, Bool.and_eq_true] at hadm
    exact
      ⟨(param_admitsPassed_iff (p := .slice true e _ enter) rfl).mp hadm.1.1,
        finals_fits_of_admitsFinalList width xs.2 fs.2 (fun q hq => hnr q (.tail _ hq)) hadm.2⟩

end Args

/-! ## Agreement, joins, loops, match arms, and typed exits -/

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

/-- `afterJoin` on a normal `joinNext` value invokes `next`. -/
private theorem afterJoin_next {result c : Code} {A : Type} (returns leaves : Bool) (x : c.lean) :
    ∀ (ret : result.lean → Option A) (brk cont : Option A) (next : c.lean → Option A),
      afterJoin returns leaves (joinNext returns leaves x) ret brk cont next = next x := by
  cases leaves <;> cases returns <;> intros <;> rfl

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

/-- Restoring a fitting tuple store into a fitting store yields a fitting store. -/
private theorem Vars.restore_fits {width : Width} {scope : List Code} :
    ∀ {cs : List Code} (vars : Vars scope cs) {p : Store cs} {s : Store scope},
      StoreFits width p → StoreFits width s → StoreFits width (vars.restore p s)
  | _, .nil, _, _, _, hs => hs
  | _, .cons _ v rest, _, _, hp, hs => rest.restore_fits hp.2 (v.set_fits hs hp.1)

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

/-- Reading the world component of `Carried.mk w' x` returns `if world then w' else w`. -/
@[simp]
private theorem world_mk_if {T : Type} {world : Bool} (w w' : World) (x : T) :
    (mk w' x : Carried world T).world w = if world then w' else w := by cases world <;> rfl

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
  | nil => exact fun _ _ => rfl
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

/-- Restoring a picked store into `s` recovers `s'.cells` when `vars` covers `keeps` and `s'`
preserves all kept variables. -/
private theorem Vars.restore_covered {scope cs : List Code} (vars : Vars scope cs)
    {keeps : Nat → Bool} (covers : vars.covers keeps = true) {s s' : Store scope}
    (frame : ∀ i, i ∉ vars.idxs → keeps i = true → s'.cells[i]? = s.cells[i]?) :
    (vars.restore (vars.pick s') s).cells = s'.cells := by
  refine vars.restore_pick s fun i hi => ?_
  by_cases hlt : i < scope.length
  · exact frame i hi (by simpa [hi] using List.all_eq_true.mp covers i (List.mem_range.mpr hlt))
  · simp [Store.length_cells, Nat.le_of_not_lt hlt]

/-- How a Core state holds the carried state of a loop that carries `vars` from the store `s` and
the world, or keeps the world `w` when it does not carry it. -/
private def Vars.frame {scope cs : List Code} (vars : Vars scope cs) (world : Bool)
    (s : Store scope) (w : World) : Loop.Frame (Carried world (Tuple cs)) :=
  ⟨fun p => (vars.restore (Tuple.toStore p.val) s).cells, fun p => p.world w⟩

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

/-- Abrupt control-flow exit of a typed expression: early `return`, `break`, or `continue`. -/
private inductive AbruptExit (result : Code) : Type
  /-- early return with function return value -/
  | ret (val : result.lean)
  /-- loop break -/
  | brk
  /-- loop continue -/
  | cont

/-- Core signal corresponding to an abrupt exit. -/
private def AbruptExit.toSignal {result : Code} : AbruptExit result → Signal
  | .ret x => .ret (result.val x)
  | .brk => .brk
  | .cont => .cont

/-- Typed outcome signal of a completed `Exp.den` evaluation, separating normal completion from
abrupt exits so both soundness and width-fitting share one continuation-acceptance relation. -/
private inductive TypedExit (result c : Code) : Type
  /-- normal completion with expression value -/
  | normal (val : c.lean)
  /-- abrupt control-flow exit -/
  | abrupt (exit : AbruptExit result)

/-- Core signal corresponding to a typed exit. -/
private def TypedExit.toSignal {result c : Code} : TypedExit result c → Signal
  | .normal x => .normal (c.val x)
  | .abrupt ab => ab.toSignal

/-- Continuation `k` accepts typed exit `exit` at store `s` and world `w` and produces `a`. -/
private def Kont.accepts {result c : Code} {scope : List Code} {A : Type}
    (k : Kont result scope c A) (s : Store scope) (w : World) : TypedExit result c → A → Prop
  | .normal x, a => k.next s w x = some a
  | .abrupt (.ret x), a => k.ret s w x = some a
  | .abrupt .brk, a => k.brk s w = some a
  | .abrupt .cont, a => k.cont s w = some a

/-- Discharges `Kont.join` followed by `afterJoin` once for both soundness and width-fitting. -/
private theorem Kont.join_afterJoin {result c : Code} {scope cs : List Code} {A : Type}
    (vars : Vars scope cs) (returns leaves world : Bool) :
    ∀ {s s1 : Store scope} {w w1 : World} {exit : TypedExit result c}
      {p : Carried world (joinVal returns leaves result c × Tuple cs)} {k : Kont result scope c A}
      {a : A},
      (Kont.join vars returns leaves world).accepts s1 w1 exit p →
        afterJoin returns leaves p.val.1
            (k.ret (vars.restore (Tuple.toStore p.val.2) s) (p.world w))
            (k.brk (vars.restore (Tuple.toStore p.val.2) s) (p.world w))
            (k.cont (vars.restore (Tuple.toStore p.val.2) s) (p.world w))
            (k.next (vars.restore (Tuple.toStore p.val.2) s) (p.world w)) =
          some a →
        k.accepts (vars.restore (vars.pick s1) s) (if world then w1 else w) exit a :=
  fun {_s _s1 _w _w1 exit _p _k _a} hacc hrest => by
  rcases exit with x | (x | _ | _)
  · simp only [Kont.accepts, Kont.join, pure, Option.some.injEq] at hacc
    subst hacc
    simpa [Kont.accepts, Tuple.toStore_ofStore, afterJoin_next] using hrest
  · cases leaves <;> cases returns <;>
      simp only [Kont.accepts, Kont.join, joinRet, reduceCtorEq, pure, Option.some.injEq] at hacc
    all_goals
      subst hacc
      simpa [Tuple.toStore_ofStore, afterJoin, Loop.afterLeave, Loop.afterIf, Kont.accepts] using
        hrest
  all_goals
    cases leaves <;>
      simp only [Kont.accepts, Kont.join, joinLeave, reduceCtorEq, pure, Option.some.injEq] at hacc
    subst hacc
    simpa [Tuple.toStore_ofStore, afterJoin, Loop.afterLeave, Kont.accepts] using hrest

/-- Unpacks `Kont.loop.accepts` into the corresponding `Loop.Step` equation. -/
private theorem Kont.loop_step {result d e : Code} {scope cs : List Code} (vars : Vars scope cs)
    (returns world : Bool) :
    ∀ {s : Store (d :: scope)} {w : World} {exit : TypedExit result e}
      {step : Loop.Step (retCode returns result).lean (Carried world (Tuple cs))},
      (Kont.loop vars returns world).accepts s w exit step →
        match exit with
        | .normal _ | .abrupt .cont => step = .next (Carried.mk w (Tuple.ofStore (vars.pick s.2)))
        | .abrupt .brk => step = .brk (Carried.mk w (Tuple.ofStore (vars.pick s.2)))
        | .abrupt (.ret x) =>
          ∃ (hret : returns = true) (y : (retCode returns result).lean),
            RetStepOut x (Carried.mk w (Tuple.ofStore (vars.pick s.2))) step hret y := by
  intro _ _ exit _ hacc
  rcases exit with _ | (x | _ | _)
  · exact (Option.some.inj hacc).symm
  · exact retStep_some_eq hacc
  · exact (Option.some.inj hacc).symm
  · exact (Option.some.inj hacc).symm

/-- Discharges `afterLoop` into `Kont.accepts` once for both soundness and width-fitting. -/
private theorem afterLoop_accepts {result : Code} {scope : List Code} {A : Type} {returns : Bool}
    {ret? : Option (retCode returns result).lean} :
    ∀ {s : Store scope} {w : World} {k : Kont result scope Code.unit A} {a : A},
      afterLoop returns ret? (k.ret s w) (k.next s w ()) = some a →
        match ret? with
        | none => k.accepts s w (.normal ()) a
        | some v =>
          ∃ hret : returns = true,
            k.accepts s w (.abrupt (.ret (cast (by simp [retCode, hret]) v))) a := by
  intro s w k a h
  cases returns <;>
    cases ret? with
    | none => exact h
    | some v =>
      first
      | exact v.elim
      | exact ⟨rfl, h⟩

/-! ## Parametric CPS invariant algebra `DenAlg` and `Exp.den_hoare` -/

/-- Whether a typed expression is a non-recursive leaf (including calls and abrupt leaves). -/
private def Exp.isLeaf {callees : List Callee} {result : Code} {scope : List Code} {c : Code} :
    Exp callees result scope c → Bool
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .sliceOf .. | .subspan .. | .lenOf _ |
    .mk .. | .call .. | .callFx .. | .ctor .. | .ret _ | .brk | .cont => true
  | _ => false

/-- Continuation-passing Hoare judgment for a single typed expression `t` evaluated from `(s, w)`:
whenever `t.den ctx s w k = some a`, any proposition `Q` entailed by `k.accepts` and `P` holds. -/
private def CpsStep {callees : List Callee} {result : Code} {scope : List Code} {c : Code}
    (ctx : Ctx) (t : Exp callees result scope c) (s : Store scope) (w : World)
    (P : Store scope → World → TypedExit result c → Prop) : Prop :=
  ∀ {A : Type} {Q : Prop} (k : Kont result scope c A) (a : A),
    t.den ctx s w k = some a → (∀ s' w' exit, k.accepts s' w' exit a → P s' w' exit → Q) → Q

/-- Weakens the postcondition of a `CpsStep` judgment. -/
private theorem CpsStep.weaken {callees : List Callee} {result c : Code} {scope : List Code}
    {ctx : Ctx} :
    ∀ {t : Exp callees result scope c} {s : Store scope} {w : World}
      {P Q : Store scope → World → TypedExit result c → Prop},
      CpsStep ctx t s w P → (∀ s' w' ex, P s' w' ex → Q s' w' ex) → CpsStep ctx t s w Q :=
  fun h hw _ _ k a hm hk => h k a hm fun s' w' ex ha hp => hk s' w' ex ha (hw s' w' ex hp)

/-- Sequences a `CpsStep` over `k.withNext`, routing normal completions to `onNorm` and abrupt
exits directly to `k`. -/
private theorem CpsStep.bind_next {callees : List Callee} {result c d : Code} {scope : List Code}
    {ctx : Ctx} :
    ∀ {e1 : Exp callees result scope c} {s : Store scope} {w : World}
      {P : Store scope → World → TypedExit result c → Prop} {A : Type} {k : Kont result scope d A}
      {f : Store scope → World → c.lean → Option A} {a : A} {Q : Prop},
      CpsStep ctx e1 s w P →
        e1.den ctx s w (k.withNext f) = some a →
        (∀ s1 w1 x, f s1 w1 x = some a → P s1 w1 (.normal x) → Q) →
        (∀ s1 w1 ab, k.accepts s1 w1 (.abrupt ab) a → P s1 w1 (.abrupt ab) → Q) → Q :=
  fun hstep h hnorm hab =>
  hstep _ _ h fun s1 w1 ex hacc hp =>
    match ex with
    | .normal x => hnorm s1 w1 x hacc hp
    | .abrupt ab => hab s1 w1 ab (by cases ab <;> exact hacc) hp

/-- Loop-body step function passed to `Loop.run` by `Exp.den (.loop head vars body)`. -/
private noncomputable abbrev loopStepFn {callees : List Callee} {result : Code} {sc cs : List Code}
    {d : Code} (ctx : Ctx) (head : LoopHead sc) (vars : Vars sc cs)
    (body : Exp callees result (head.ty.code :: sc) d) (s : Store sc) (w : World) :
    head.ty.code.lean →
      Carried head.world (Tuple cs) →
      Option (Loop.Step (retCode head.returns result).lean (Carried head.world (Tuple cs))) :=
  named head.name fun i q =>
    vars.unpick (Tuple.toStore q.val) s fun s' =>
      body.den ctx (i, s') (q.world w) (Kont.loop vars head.returns head.world)

/-- Parametric CPS invariant algebra unifying Core soundness (`Exp.sound`) and width-fitting
preservation (`Exp.den_fits`). Neither instantiation imposes any precondition from the other.
This is a mix: `ctx`, `PreState`, `tick`, `TermOk`, `StoreInv`, and `Rel` are parameters and the
remaining fields are proof-only structural laws. -/
private structure DenAlg (callees : List Callee) (result : Code) where
  /-- Core evaluation context -/
  ctx : Ctx
  /-- auxiliary pre-state threaded through expressions (step counter for soundness, `Unit` for fits) -/
  PreState : Type
  /-- advance pre-state on compound evaluation steps -/
  tick : PreState → PreState
  /-- static side condition required of expressions (`Exp.ok` for soundness, `Exp.fitsOk` for fits) -/
  TermOk : {scope : List Code} → {c : Code} → Exp callees result scope c → Prop
  /-- store invariant required on entry (`True` for soundness, `StoreFits` for fits) -/
  StoreInv : {scope : List Code} → Store scope → Prop
  /-- post-relation between input `(t, s, w, ps)` and completed exit `(s', w', exit)` -/
  Rel :
    {sc : List Code} →
      {c : Code} →
      Exp callees result sc c →
        Store sc → World → PreState → Store sc → World → TypedExit result c → Prop
  /-- non-recursive leaf discharge -/
  onLeaf :
    ∀ {sc c} (t : Exp callees result sc c),
      t.isLeaf = true → TermOk t → ∀ s w ps, StoreInv s → CpsStep ctx t s w (Rel t s w ps)
  /-- `letIn` side-condition projection -/
  letInOk :
    ∀ {sc c d n} {e1 : Exp callees result sc c} {e2 : Exp callees result (c :: sc) d},
      TermOk (.letIn n e1 e2) → TermOk e1 ∧ TermOk e2
  /-- `letIn` abrupt-exit propagation -/
  letInAbrupt :
    ∀ {sc c d n} {e1 : Exp callees result sc c} {e2 : Exp callees result (c :: sc) d}
      {s s1 w w1 ps ab},
      TermOk (.letIn n e1 e2) →
        Rel e1 s w (tick ps) s1 w1 (.abrupt ab) → Rel (.letIn n e1 e2) s w ps s1 w1 (.abrupt ab)
  /-- `letIn` normal continuation step -/
  letInNormal :
    ∀ {sc c d n} {e1 : Exp callees result sc c} {e2 : Exp callees result (c :: sc) d}
      {s s1 w w1 ps x},
      TermOk (.letIn n e1 e2) →
        Rel e1 s w (tick ps) s1 w1 (.normal x) →
        ∃ ps1,
          StoreInv (scope := c :: sc) (x, s1) ∧
            ∀ s2 w2 ex2, Rel e2 (x, s1) w1 ps1 s2 w2 ex2 → Rel (.letIn n e1 e2) s w ps s2.2 w2 ex2
  /-- `assign` side-condition projection -/
  assignOk :
    ∀ {sc c} {p : Place sc c} {rhs : Exp callees result sc c}, TermOk (.assign p rhs) → TermOk rhs
  /-- `assign` abrupt-exit propagation -/
  assignAbrupt :
    ∀ {sc c} {p : Place sc c} {rhs : Exp callees result sc c} {s s1 w w1 ps ab},
      TermOk (.assign p rhs) →
        Rel rhs s w (tick ps) s1 w1 (.abrupt ab) → Rel (.assign p rhs) s w ps s1 w1 (.abrupt ab)
  /-- `assign` place-write CPS step -/
  assignNormal :
    ∀ {sc c A} {p : Place sc c} {rhs : Exp callees result sc c} {s s1 w w1 ps x},
      TermOk (.assign p rhs) →
        Rel rhs s w (tick ps) s1 w1 (.normal x) →
        CpsWP (A := A) (p.setK s1 x) fun s2 => Rel (.assign p rhs) s w ps s2 w1 (.normal ())
  /-- `seq` side-condition projection -/
  seqOk :
    ∀ {sc c d} {e1 : Exp callees result sc c} {e2 : Exp callees result sc d},
      TermOk (.seq e1 e2) → TermOk e1 ∧ TermOk e2
  /-- `seq` abrupt-exit propagation -/
  seqAbrupt :
    ∀ {sc c d} {e1 : Exp callees result sc c} {e2 : Exp callees result sc d} {s s1 w w1 ps ab},
      TermOk (.seq e1 e2) →
        Rel e1 s w (tick ps) s1 w1 (.abrupt ab) → Rel (.seq e1 e2) s w ps s1 w1 (.abrupt ab)
  /-- `seq` normal continuation step -/
  seqNormal :
    ∀ {sc c d} {e1 : Exp callees result sc c} {e2 : Exp callees result sc d} {s s1 w w1 ps x},
      TermOk (.seq e1 e2) →
        Rel e1 s w (tick ps) s1 w1 (.normal x) →
        ∃ ps1,
          StoreInv s1 ∧ ∀ s2 w2 ex2, Rel e2 s1 w1 ps1 s2 w2 ex2 → Rel (.seq e1 e2) s w ps s2 w2 ex2
  /-- `ite` side-condition projection -/
  iteOk :
    ∀ {sc c cond} {t1 t2 : Exp callees result sc c},
      TermOk (.ite cond t1 t2) → TermOk t1 ∧ TermOk t2
  /-- `ite` branch outcome lift -/
  iteLift :
    ∀ {sc c cond} {t1 t2 : Exp callees result sc c} {s s' w w' ps ex} (b : Bool),
      TermOk (.ite cond t1 t2) →
        cond.den s = b →
        Rel (if b then t1 else t2) s w (tick ps) s' w' ex → Rel (.ite cond t1 t2) s w ps s' w' ex
  /-- `armsCons` side-condition projection -/
  armsOk :
    ∀ {sc e c d} {v : Var sc e} {con : Ctor e d} {f : Exp callees result (d :: sc) c}
      {r : Exp callees result sc c}, TermOk (.armsCons v con f r) → TermOk f ∧ TermOk r
  /-- `armsCons` matching-arm lift -/
  armsMatch :
    ∀ {sc e c d} {v : Var sc e} {con : Ctor e d} {f : Exp callees result (d :: sc) c}
      {r : Exp callees result sc c} {s w ps p},
      TermOk (.armsCons v con f r) →
        StoreInv s →
        e.val (v.get s) = .enum con.tag (d.val p) →
        StoreInv (scope := d :: sc) (p, s) ∧
          ∀ s' w' ex,
            Rel f (p, s) w (tick ps) s' w' ex → Rel (.armsCons v con f r) s w ps s'.2 w' ex
  /-- `armsCons` non-matching-arm lift -/
  armsMiss :
    ∀ {sc e c d} {v : Var sc e} {con : Ctor e d} {f : Exp callees result (d :: sc) c}
      {r : Exp callees result sc c} {s s' w w' ps t val ex},
      TermOk (.armsCons v con f r) →
        t ≠ con.tag →
        e.val (v.get s) = .enum t val →
        Rel r s w ps s' w' ex → Rel (.armsCons v con f r) s w ps s' w' ex
  /-- `join` side-condition projection and outcome lift -/
  onJoin :
    ∀ {sc cs c} (vars : Vars sc cs) (r l wd : Bool) (body : Exp callees result sc c),
      TermOk (.join vars r l wd body) →
        TermOk body ∧
          ∀ {s s1 w w1 ps ex},
            StoreInv s →
              Rel body s w ps s1 w1 ex →
              Rel (.join vars r l wd body) s w ps (vars.restore (vars.pick s1) s)
                (if wd then w1 else w) ex
  /-- `guard` side-condition projection and outcome lift -/
  onGuard :
    ∀ {sc c pre dec} {body : Exp callees result sc c},
      TermOk (.guard pre dec body) →
        TermOk body ∧
          ∀ {s s' w w' ps ex}, Rel body s w ps s' w' ex → Rel (.guard pre dec body) s w ps s' w' ex
  /-- `loop` discharge given the inductive hypothesis on the loop body -/
  onLoop :
    ∀ {sc cs d} (head : LoopHead sc) (vars : Vars sc cs)
      (body : Exp callees result (head.ty.code :: sc) d) (s : Store sc) (w : World) (ps : PreState)
      (ret? : Option (retCode head.returns result).lean) (p : Carried head.world (Tuple cs)),
      (TermOk body → ∀ sb wb psb, StoreInv sb → CpsStep ctx body sb wb (Rel body sb wb psb)) →
        TermOk (.loop head vars body) →
        StoreInv s →
        @Loop.run _ _ _ head.ty.counter ⟨head.lo.den s, head.hi.den s⟩ head.limit
            (Carried.mk w (Tuple.ofStore (vars.pick s))) (loopStepFn ctx head vars body s w) =
          some (ret?, p) →
        match ret? with
        | none =>
          Rel (.loop head vars body) s w ps (vars.restore (Tuple.toStore p.val) s) (p.world w)
            (.normal ())
        | some v =>
          ∀ hret : head.returns = true,
            Rel (.loop head vars body) s w ps (vars.restore (Tuple.toStore p.val) s) (p.world w)
              (.abrupt (.ret (cast (by simp [retCode, hret]) v)))

/-- Hoare judgment produced by `Exp.den_hoare` for one expression `t` under `alg`. -/
private abbrev DenAlg.Hoare {callees : List Callee} {result : Code} (alg : DenAlg callees result)
    {scope : List Code} {c : Code} (t : Exp callees result scope c) : Prop :=
  alg.TermOk t → ∀ s w ps, alg.StoreInv s → CpsStep alg.ctx t s w (alg.Rel t s w ps)

/-- `armsCons` case of `Exp.den_hoare`. -/
private theorem Exp.den_hoare_arms {callees : List Callee} {result : Code}
    (alg : DenAlg callees result) {sc : List Code} {e c d : Code} :
    ∀ {v : Var sc e} {con : Ctor e d} {first : Exp callees result (d :: sc) c}
      {rest : Exp callees result sc c},
      alg.Hoare first → alg.Hoare rest → alg.Hoare (.armsCons v con first rest) :=
  fun {v con first rest} ih1 ih2 hok s w ps hinv {_ _} k a h hk => by
  rcases
    con.split (v.get s) (fun p => first.den alg.ctx (p, s) w k.under)
      (fun x => rest.den alg.ctx (v.set s x) w k) with
    ⟨p, hx, hc⟩ | ⟨t, val, hne, hx, hc⟩
  · obtain ⟨hinv1, hcomb⟩ := alg.armsMatch hok hinv hx
    exact
      ih1 (alg.armsOk hok).1 (p, s) w (alg.tick ps) hinv1 k.under a (by simpa [Exp.den, hc] using h)
        fun s' w' ex ha hr => hk s'.2 w' ex ha (hcomb s' w' ex hr)
  · exact
      CpsStep.weaken (ih2 (alg.armsOk hok).2 s w ps hinv) (fun _ _ _ => alg.armsMiss hok hne hx) k a
        (by simpa [Exp.den, hc, Var.set_get] using h) hk

/-- `loop` case of `Exp.den_hoare`. -/
private theorem Exp.den_hoare_loop {callees : List Callee} {result : Code}
    (alg : DenAlg callees result) {sc cs : List Code} {d : Code} :
    ∀ {head : LoopHead sc} {vars : Vars sc cs} {body : Exp callees result (head.ty.code :: sc) d},
      alg.Hoare body → alg.Hoare (.loop head vars body) :=
  fun {head vars body} ih hok s w ps hinv {_ _} k a h hk => by
  obtain ⟨pair, hrun, hafter⟩ := Option.bind_eq_some_iff.mp h
  cases pair with
  | mk ret? p =>
    simp only [Vars.unpick_eq] at hafter
    have hloop := alg.onLoop head vars body s w ps ret? p ih hok hinv hrun
    cases ret?
    · exact hk _ _ (.normal ()) (afterLoop_accepts hafter) hloop
    · exact
        hk _ _ (.abrupt (.ret _)) (afterLoop_accepts hafter).2 (hloop (afterLoop_accepts hafter).1)

/-- Parametric structural CPS Hoare theorem covering all control-flow constructors once for every
`DenAlg`. -/
private theorem Exp.den_hoare {callees : List Callee} {result : Code}
    (alg : DenAlg callees result) :
    ∀ {scope : List Code} {c : Code} (t : Exp callees result scope c), alg.Hoare t := by
  intro _ _ t
  induction t
  case armsNil => exact fun _hok _s _w _ps _hinv {_A _Q} _k _a h _hk => by cases h
  case guard _ _ body ih =>
    intro hok s w ps hinv
    exact fun k a h hk => by
      obtain ⟨hok', hlift⟩ := alg.onGuard hok
      simp only [Exp.den] at h
      split at h <;> try cases h
      exact CpsStep.weaken (ih hok' s w ps hinv) (fun _ _ _ => hlift) k a h hk
  case letIn _ e1 e2 ih1 ih2 =>
    intro hok s w ps hinv
    exact fun k a h hk =>
      CpsStep.bind_next (ih1 (alg.letInOk hok).1 s w (alg.tick ps) hinv) h
        (fun s1 w1 x ha1 hr1 =>
          let ⟨ps1, hinv1, hcomb⟩ := alg.letInNormal hok hr1
          ih2 (alg.letInOk hok).2 (x, s1) w1 ps1 hinv1 k.under a (by simpa [bindName_eq] using ha1)
            fun s2 w2 ex2 ha2 hr2 => hk s2.2 w2 ex2 ha2 (hcomb s2 w2 ex2 hr2))
        (fun s1 w1 ab ha1 hr1 => hk s1 w1 (.abrupt ab) ha1 (alg.letInAbrupt hok hr1))
  case assign p rhs ih =>
    intro hok s w ps hinv
    exact fun k a h hk =>
      CpsStep.bind_next (ih (alg.assignOk hok) s w (alg.tick ps) hinv) h
        (fun _ w1 _ ha1 hr1 =>
          alg.assignNormal hok hr1 (fun _ => _) _ a
            (fun s2 hr2 hk2 => hk s2 w1 (.normal ()) hk2 hr2) ha1)
        (fun s1 w1 ab ha1 hr1 => hk s1 w1 (.abrupt ab) ha1 (alg.assignAbrupt hok hr1))
  case seq e1 e2 ih1 ih2 =>
    intro hok s w ps hinv
    exact fun k a h hk =>
      CpsStep.bind_next (ih1 (alg.seqOk hok).1 s w (alg.tick ps) hinv) h
        (fun s1 w1 _ ha1 hr1 =>
          let ⟨ps1, hinv1, hcomb⟩ := alg.seqNormal hok hr1
          CpsStep.weaken (ih2 (alg.seqOk hok).2 s1 w1 ps1 hinv1) hcomb k a ha1 hk)
        (fun s1 w1 ab ha1 hr1 => hk s1 w1 (.abrupt ab) ha1 (alg.seqAbrupt hok hr1))
  case ite cond t1 t2 ih1 ih2 =>
    intro hok s w ps hinv
    exact fun k a h hk => by
      cases hb : cond.den s <;>
        simp only [Exp.den, hb, Bool.false_eq_true, ite_false, ite_true] at h
      · exact
          CpsStep.weaken (ih2 (alg.iteOk hok).2 s w (alg.tick ps) hinv)
            (fun _ _ _ => alg.iteLift false hok hb) k a h hk
      · exact
          CpsStep.weaken (ih1 (alg.iteOk hok).1 s w (alg.tick ps) hinv)
            (fun _ _ _ => alg.iteLift true hok hb) k a h hk
  case armsCons _v _con _first _rest ih1 ih2 => exact Exp.den_hoare_arms alg ih1 ih2
  case join vars returns leaves world body
    ih =>
    intro hok s w ps hinv
    exact fun k a h hk => by
      obtain ⟨hok1, hlift⟩ := alg.onJoin vars returns leaves world body hok
      obtain ⟨p, hp, hrest⟩ := Option.bind_eq_some_iff.mp (by rwa [Exp.den, joinThen_eq] at h)
      simp only [Vars.unpick_eq] at hrest
      exact
        ih hok1 s w ps hinv (Kont.join vars returns leaves world) p hp fun s1 w1 ex ha hr =>
          hk _ _ ex (Kont.join_afterJoin vars returns leaves world ha hrest) (hlift hinv hr)
  case loop _ _ _ ih => exact Exp.den_hoare_loop alg ih
  all_goals exact fun hok s w ps hinv => alg.onLeaf _ rfl hok s w ps hinv

/-! ## Soundness instantiation `soundDenAlg` and `Exp.sound` -/

/-- The setting of a run of a body: the context Core terms are evaluated in, and the evidence
that each callee agrees there with its normal form. This is a mix: `ctx` is data and `agree` is
evidence. -/
public structure Setting (callees : List Callee) where
  /-- the width, the environment of meanings and the oracle -/
  ctx : Ctx
  /-- each callee's meaning agrees with its normal form -/
  agree : CalleesAgree ctx.env callees

/-- Core soundness postcondition for a typed expression `t` evaluated from `(s, w, steps)` to
`(s', w', exit)`. This is proof-only evidence. -/
private structure SoundExit {callees : List Callee} {result : Code} {scope : List Code} {c : Code}
    (ctx : Ctx) (t : Exp callees result scope c) (s : Store scope) (w : World) (steps : Nat)
    (s' : Store scope) (w' : World) (exit : TypedExit result c) : Prop where
  /-- Core evaluation of `t.erase` produces `exit.toSignal` and cells `s'.cells` at world `w'` -/
  evalEq :
    ∃ steps', t.erase.eval ctx ⟨s.cells, w, steps⟩ = some ⟨exit.toSignal, ⟨s'.cells, w', steps'⟩⟩
  /-- pure terms preserve the world -/
  worldEq : t.fx = false → w' = w
  /-- every variable preserved by `t.keeps` retains its value -/
  frame : ∀ i, t.keeps i = true → s'.cells[i]? = s.cells[i]?

/-- Closes a pure value-producing leaf step in `soundDenAlg` from a `CpsWP` witness. -/
private theorem sound_leaf_wp {callees : List Callee} {result : Code} {scope : List Code} {c : Code}
    (ctx : Ctx) (t : Exp callees result scope c) :
    ∀ {A : Type} {s : Store scope} {w : World} {steps : Nat} {k : Kont result scope c A} {a : A}
      {Q : Prop} {m : (c.lean → Option A) → Option A},
      (∀ s' w' exit, k.accepts s' w' exit a → SoundExit ctx t s w steps s' w' exit → Q) →
        CpsWP m
          (fun x =>
            t.erase.eval ctx ⟨s.cells, w, steps⟩ =
              some (.value (c.val x) ⟨s.cells, w, steps + 1⟩)) →
        m (k.next s w) = some a → Q :=
  fun hk hwp hm =>
  hwp (fun _ => _) _ _
    (fun x hev hkx => hk _ _ (.normal x) hkx ⟨⟨_, hev⟩, fun _ => rfl, fun _ _ => rfl⟩) hm

/-- Evaluating a `matchEnum` on a variable holding `.enum t val` dispatches directly to
`arms.evalArm` on `t` with `val` pushed. -/
private theorem eval_matchEnum_var (ctx : Ctx) {scope : List Code} {e : Code} (v : Var scope e)
    (s : Store scope) :
    ∀ {w : World} {steps t : Nat} {val : Val} (arms : Core.ExpList),
      e.val (v.get s) = .enum t val →
        (Core.Exp.matchEnum (.var v.idx) arms).eval ctx ⟨s.cells, w, steps⟩ =
          (arms.evalArm ctx t ((⟨s.cells, w, steps⟩ : State).tick.push val)).map Core.Outcome.pop :=
  fun {w steps _ _} arms hx => by
  obtain ⟨hlt, hval⟩ := var_at_cells v s
  have hval' :=
    (get_cells (st := ⟨s.cells, w, steps⟩) (st' := s.cellsState) rfl _).trans
      (hval.trans (congrArg some hx))
  simp only [Core.Exp.eval, resolve_var _ ⟨s.cells, w, steps⟩ (by simpa using hlt), hval']

/-- A span variable resolves and reads as `Val.slice` in any Core state carrying `s.cells`. -/
private theorem span_var_at {scope : List Code} {spec : SpanSpec} (sv : Var scope spec.code)
    (s : Store scope) (w : World) (steps : Nat) :
    sv.idx < (⟨s.cells, w, steps⟩ : State).cells.length ∧
      (⟨s.cells, w, steps⟩ : State).get ⟨s.cells.length - 1 - sv.idx, []⟩ =
        some (.slice spec.path (sv.get s).start (sv.get s).len) := by
  obtain ⟨hlt, hg⟩ := var_at_cells sv s
  exact
    ⟨hlt,
      (get_cells (st := ⟨s.cells, w, steps⟩) (st' := s.cellsState) rfl _).trans
        (hg.trans (congrArg some (span_val (sv.get s))))⟩

/-- Soundness discharge for `Exp.sliceOf`. -/
private theorem sound_sliceOf {callees : List Callee} {result : Code} {scope : List Code}
    (ctx : Ctx) {elem : Code} {len : Nat} :
    ∀ {path : Core.Path} {excl : Bool} {base : Place scope (Code.arr elem len)}
      {loc : (base.static && base.staticPath == path) = true}
      {lo hi : Atom scope (Core.Scalar.code .usize)} (s : Store scope) (w : World) (steps : Nat),
      CpsStep ctx (.sliceOf (callees := callees) (result := result) excl base loc lo hi) s w
        (SoundExit ctx (.sliceOf (callees := callees) (result := result) excl base loc lo hi) s w
          steps) :=
  fun {_ excl base loc lo hi} s w steps {_ _} k a h hk => by
  obtain ⟨x, gOut, hspan⟩ := ((base.soundLens ctx.width).getWP s).elim h
  obtain ⟨hs1, hs2⟩ := and_true_pair loc
  have hs := base.resolve_static ctx.width hs1 (pre := []) (s := s) (st := s.cellsState) rfl
  simp only [List.length_nil, shiftPlace_zero, beq_iff_eq.mp hs2] at hs
  have hpath : base.path s = _ := Option.some.inj (gOut.resolved.symm.trans hs)
  have hr :=
    (resolve_cells ctx.width (st := ⟨s.cells, w, steps⟩) (st' := s.cellsState) rfl base.erase).trans
      gOut.resolved
  have hg := (get_cells (st := ⟨s.cells, w, steps⟩) (st' := s.cellsState) rfl _).trans gOut.got
  rw [hpath] at hr hg
  have hlen : (Vector.toList x).length = len := Vector.length_toList
  simp only [Op.span] at hspan
  exact
    sound_leaf_wp ctx (.sliceOf excl base loc lo hi) hk
      (CpsWP.guard fun hle => by
        simp only [Exp.erase, Core.Exp.eval, hr, Atom.evalScalar_erase, hg, arr_val,
          Core.Scalar.nat, List.length_map, hlen, hle, and_self, ite_true, State.tick]
        rfl)
      hspan

/-- Bridge connecting a typed call expression (`Exp.call` or `Exp.callFx`) to its Core target and
CPS call skeleton. This is a mix: `callTy`, `callOpt`, `toRes`, `toFin`, and `toW` are data and the
remaining fields are evidence. -/
private structure CallBridge {callees : List Callee} {result c : Code} {scope : List Code}
    {ps : List Param} (target : Args.CallTarget ps) (t : Exp callees result scope c)
    (args : Args scope ps) (s : Store scope) (w : World) where
  /-- return record type of the callee -/
  callTy : Type
  /-- callee invocation taking marshaled arguments -/
  callOpt : Store (Param.codes ps) → Option callTy
  /-- extracts the result value from `callTy` -/
  toRes : callTy → c.lean
  /-- extracts exclusive final values from `callTy` -/
  toFin : callTy → Store (Param.finals ps)
  /-- extracts the post-call world from `callTy` -/
  toW : callTy → World
  /-- `t.den` unfolds to the standard `withDisjoint` / `storeK` / `writeK` call skeleton -/
  denEq :
    ∀ {A : Type} (k : Kont result scope c A),
      t.den target.ctx s w k =
        args.withDisjoint s
          (args.storeK s fun xs =>
            bind (callOpt xs) fun r =>
              args.writeK s s (toFin r) fun s' => k.next s' (toW r) (toRes r))
  /-- `t.erase` equals the erased call over `args` -/
  eraseEq : t.erase = args.erase (.call target.callee target.sig)
  /-- `t.keeps` matches `args.keeps` -/
  keepsEq : ∀ i, t.keeps i = args.keeps i
  /-- callee evaluation agrees with `target.ctx.call` and preserves `w` when pure -/
  callAgrees :
    ∀ {xs r},
      callOpt xs = some r →
        target.ctx.call target.callee target.sig xs.cells w =
            some ⟨c.val (toRes r), (toFin r).cells, toW r⟩ ∧
          (t.fx = false → toW r = w)

/-- Soundness discharge for pure and effectful calls (`Exp.call` and `Exp.callFx`). -/
private theorem sound_leaf_call {callees : List Callee} {result c : Code} {scope : List Code}
    {ps : List Param} {target : Args.CallTarget ps} :
    ∀ {t : Exp callees result scope c} {args : Args scope ps} {s : Store scope} {w : World}
      {steps : Nat},
      CallBridge target t args s w →
        args.ok = true → CpsStep target.ctx t s w (SoundExit target.ctx t s w steps) :=
  fun {t args s w steps} br hok {_ _} k a h hk => by
  have hden :
    args.withDisjoint s
        (args.storeK s fun xs =>
          bind (br.callOpt xs) fun r =>
            args.writeK s s (br.toFin r) fun s' => k.next s' (br.toW r) (br.toRes r)) =
      some a := by
    rwa [← br.denEq k]
  refine
    Args.runCall (Args.soundArgsAlg target.ctx.width scope) args
      ⟨br.callTy, _, s, k, a, br.callOpt, br.toRes, br.toFin, br.toW⟩ trivial hden
      fun hdisj xs r ⟨hpass, hres⟩ hr =>
      ⟨⟨target.paramsWf, hok, hres, fun _ => rfl⟩, fun s' wb hka => ?_⟩
  obtain ⟨hm, hwf⟩ := br.callAgrees hr
  refine hk s' _ (.normal _) hka ⟨?_, hwf, fun i hi => wb.frame i (by rwa [← br.keepsEq])⟩
  rw [br.eraseEq]
  exact Args.eval_erase target args ⟨hok, hdisj, hpass, hres, hm, rfl, wb⟩

/-- Soundness discharge for pure value-producing scalar, aggregate, and place-read leaves. -/
private theorem sound_leaf_val {callees : List Callee} {result c : Code} {scope : List Code}
    (ctx : Ctx) {t : Exp callees result scope c} :
    ∀ (s : Store scope) (w : World) (steps : Nat),
      (match t with
        | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .mk .. | .ctor .. => True
        | _ => False) →
        CpsStep ctx t s w (SoundExit ctx t s w steps) :=
  fun s w steps hval {_ _} k a h hk => by
  cases t with
  | atom _ =>
    exact
      sound_leaf_wp ctx _ hk
        (CpsWP.pure
          (by simp [Exp.erase, Core.Exp.eval, State.tick, Atom.eval_erase, Outcome.value]))
        h
  | bin op sc _ _ =>
    exact
      sound_leaf_wp ctx _ hk
        ((binK_wp ctx.width op sc _ _).weaken fun _ hx => by
          simp [Exp.erase, Core.Exp.eval, State.tick, Atom.evalScalar_erase, hx, Outcome.value])
        h
  | checked op sc _ _ =>
    exact
      sound_leaf_wp ctx _ hk
        ((checkedK_wp ctx.width op sc _ _).weaken fun _ hx => by
          simp [Exp.erase, Core.Exp.eval, State.tick, Atom.evalScalar_erase, hx, Outcome.value])
        h
  | un op sc _ =>
    exact
      sound_leaf_wp ctx _ hk
        ((unK_wp ctx.width op sc _).weaken fun _ hx => by
          simp [Exp.erase, Core.Exp.eval, State.tick, Atom.evalScalar_erase, hx, Outcome.value])
        h
  | read p =>
    exact
      sound_leaf_wp ctx _ hk
        (((p.soundLens ctx.width).getWP s).weaken fun _ g => by
          have hr :=
            (resolve_cells ctx.width (st := ⟨s.cells, w, steps⟩) (st' := s.cellsState) rfl
                  p.erase).trans
              g.resolved
          have hg := (get_cells (st := ⟨s.cells, w, steps⟩) (st' := s.cellsState) rfl _).trans g.got
          simp [Exp.erase, Core.Exp.eval, State.tick, hr, hg, Outcome.value])
        h
  | mk shape args =>
    exact
      sound_leaf_wp ctx _ hk
        ((CpsWP.of_elim (shape.buildK_val (args.store s))).weaken fun _ hz => by
          simp [Exp.erase, Core.Exp.eval, State.tick, Atoms.mapM_eval, hz, Outcome.value])
        h
  | ctor con _ =>
    exact
      sound_leaf_wp ctx _ hk
        (CpsWP.pure
          (by simp [Exp.erase, Core.Exp.eval, State.tick, Atom.eval_erase, con.build_val]))
        h
  | _ => cases hval

/-- Soundness discharge for all non-recursive leaves of `Exp`. -/
private theorem sound_leaf {callees : List Callee} {result : Code} (setting : Setting callees) :
    ∀ {scope : List Code} {c : Code} (t : Exp callees result scope c),
      t.isLeaf = true →
        t.ok = true →
        ∀ s w steps, CpsStep setting.ctx t s w (SoundExit setting.ctx t s w steps) := by
  intro _ _ t hl hok s w steps
  cases t with
  | sliceOf excl base loc lo hi => exact sound_sliceOf setting.ctx s w steps
  | subspan _ sv _ _ =>
    exact fun k a h hk => by
      obtain ⟨hlt, hg⟩ := span_var_at (spec := ⟨_, _, _⟩) sv s w steps
      simp only [Exp.den, Op.subspan] at h
      exact
        sound_leaf_wp setting.ctx _ hk
          (CpsWP.guard fun hle => by
            simp only [Exp.erase, Core.Exp.eval, State.tick, resolve_var _ ⟨s.cells, w, steps⟩ hlt,
              Atom.evalScalar_erase, hg, Core.Scalar.nat, hle, and_self, ite_true]
            rfl)
          h
  | lenOf sv =>
    exact fun k a h hk => by
      obtain ⟨hlt, hg⟩ := span_var_at (spec := ⟨_, _, _⟩) sv s w steps
      exact
        sound_leaf_wp setting.ctx _ hk
          (CpsWP.pure
            (by
              simp only [Exp.erase, Core.Exp.eval, State.tick,
                resolve_var _ ⟨s.cells, w, steps⟩ hlt, hg, Outcome.value]
              rfl))
          h
  | call g mem args =>
    exact
      sound_leaf_call (target := ⟨setting.ctx, .fn g.sym, g.sig, rfl, g.paramsWf⟩)
        ⟨_, Fun.apply g.fn, Out.result, Out.finals, fun _ => w, fun _ => rfl, rfl, fun _ => rfl,
          fun hr =>
          ⟨by
            simpa [Core.Ctx.call, outRead, List.nil_append] using
              Fun.apply_agree _ (setting.agree.of_mem mem) hr w,
            fun _ => rfl⟩⟩
        hok
  | callFx g args =>
    exact
      sound_leaf_call (target := ⟨setting.ctx, g.callee, g.sig, g.sigParams, g.paramsWf⟩)
        ⟨_, fun xs =>
          Effect.call setting.ctx g.callee g.sig xs.cells w fun (b : Out g.result g.params) =>
            (g.result.val b.result, b.finals.cells),
          fun r => r.1.result, fun r => r.1.finals, Prod.snd, fun _ => rfl, rfl, fun _ => rfl,
          fun hr => ⟨Effect.call_some hr, fun hf => by cases hf⟩⟩
        hok
  | ret a1 =>
    exact fun k a h hk =>
      hk s w (.abrupt (.ret (a1.den s))) h
        ⟨⟨steps + 1, by
            simp [Exp.erase, Core.Exp.eval, State.tick, Atom.eval_erase, TypedExit.toSignal,
              AbruptExit.toSignal]⟩,
          fun _ => rfl, fun _ _ => rfl⟩
  | brk =>
    exact fun k a h hk => hk s w (.abrupt .brk) h ⟨⟨steps + 1, rfl⟩, fun _ => rfl, fun _ _ => rfl⟩
  | cont =>
    exact fun k a h hk => hk s w (.abrupt .cont) h ⟨⟨steps + 1, rfl⟩, fun _ => rfl, fun _ _ => rfl⟩
  | _ =>
    first
    | exact sound_leaf_val setting.ctx s w steps trivial
    | cases hl

/-- Fixed loop context for `sound_loop_step` and `sound_loop`. This is a mix: `ctx`, `head`,
`vars`, `body`, `store`, and `startWorld` are data and the remaining fields are evidence. -/
private structure LoopSoundCtx {callees : List Callee} {result : Code} (scope cs : List Code)
    (d : Code) where
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- the loop header -/
  head : LoopHead scope
  /-- the variables carried across iterations -/
  vars : Vars scope cs
  /-- the loop body expression -/
  body : Exp callees result (head.ty.code :: scope) d
  /-- soundness inductive hypothesis for the loop body -/
  bodyHoare :
    body.ok = true → ∀ sb wb psb, True → CpsStep ctx body sb wb (SoundExit ctx body sb wb psb)
  /-- the store before the loop -/
  store : Store scope
  /-- the world before the loop -/
  startWorld : World
  /-- the loop body satisfies `Exp.ok` -/
  bodyOk : body.ok = true
  /-- `vars` covers all variables mutated by the loop body -/
  covers : vars.covers (fun i => body.keeps (i + 1)) = true
  /-- `head.world` matches whether the body calls the world -/
  worldEq : head.world = body.fx

/-- One iteration of a typed loop body agrees with its Core loop body under `vars.frame`. -/
private theorem sound_loop_step {callees : List Callee} {result : Code} {scope cs : List Code}
    {d : Code} (lc : LoopSoundCtx (callees := callees) (result := result) scope cs d) :
    ∀ (counter : lc.head.ty.code.lean) (carried : Carried lc.head.world (Tuple cs)) (state : State)
      (step : Loop.Step (retCode lc.head.returns result).lean (Carried lc.head.world (Tuple cs))),
      (lc.vars.frame lc.head.world lc.store lc.startWorld).Holds carried state →
        loopStepFn lc.ctx lc.head lc.vars lc.body lc.store lc.startWorld counter carried =
          some step →
        @Loop.StepAgrees _ _ (retCode lc.head.returns result).data
          (lc.vars.frame lc.head.world lc.store lc.startWorld) step
          ((lc.body.erase.eval lc.ctx
                (state.push
                  (.scalar lc.head.ty (@Scalar.toNat _ lc.head.ty.counter.toScalar counter)))).map
            Outcome.pop) := by
  intro counter carried state step holds hstep
  have hw' : carried.world lc.startWorld = state.world := holds.2.symm
  simp only [loopStepFn, named, Vars.unpick_eq, hw'] at hstep
  refine
    lc.bodyHoare lc.bodyOk (counter, _) state.world state.steps trivial
      (Kont.loop lc.vars lc.head.returns lc.head.world) step hstep fun s2 w2 exit hacc ev => ?_
  obtain ⟨steps2, hev⟩ := ev.evalEq
  have hstEq :
    state.push (.scalar lc.head.ty (@Scalar.toNat _ lc.head.ty.counter.toScalar counter)) =
      ⟨Store.cells (codes := lc.head.ty.code :: scope)
          (counter, lc.vars.restore (Tuple.toStore carried.val) lc.store),
        state.world, state.steps⟩ := by
    cases state
    simp only [State.push, counter_toNat, Store.cells, scalar_val, State.mk.injEq, and_true]
    exact congrArg (Val.scalar lc.head.ty (lc.head.ty.nat counter) :: ·) holds.1
  rw [hstEq, hev, Option.map_some]
  have hcells : (lc.vars.restore (lc.vars.pick s2.2) lc.store).cells = s2.2.cells :=
    lc.vars.restore_covered lc.covers fun j hj hk => by
      have h' := ev.frame (j + 1) hk
      simp only [Store.cells, List.getElem?_cons_succ] at h'
      rw [h', lc.vars.restore_other hj]
  have hpop :
    (lc.vars.frame lc.head.world lc.store lc.startWorld).Holds
      (Carried.mk w2 (Tuple.ofStore (lc.vars.pick s2.2))) ⟨s2.2.cells, w2, steps2⟩ :=
    ⟨by simp [Vars.frame, Tuple.toStore_ofStore, hcells], by
      simp only [Vars.frame, Carried.world_mk_if]
      cases hwd : lc.head.world
      · exact
          (ev.worldEq (lc.worldEq.symm.trans hwd)).trans
            (hw'.symm.trans (Carried.world_of_false hwd carried lc.startWorld))
      · rfl⟩
  have hls := Kont.loop_step lc.vars lc.head.returns lc.head.world hacc
  rcases exit with _ | (_ | _ | _)
  case ret =>
    obtain ⟨_, _, rOut⟩ := hls
    rw [rOut.stepEq]
    exact ⟨rOut.valEq.symm, hpop⟩
  all_goals
    rw [hls]
    exact hpop

/-- Soundness discharge for `Exp.loop` in `soundDenAlg`. -/
private theorem sound_loop {callees : List Callee} {result : Code} {scope cs : List Code} {d : Code}
    (lc : LoopSoundCtx (callees := callees) (result := result) scope cs d) :
    ∀ {steps : Nat} {ret? : Option (retCode lc.head.returns result).lean}
      {p : Carried lc.head.world (Tuple cs)},
      @Loop.run _ _ _ lc.head.ty.counter ⟨lc.head.lo.den lc.store, lc.head.hi.den lc.store⟩
            lc.head.limit (Carried.mk lc.startWorld (Tuple.ofStore (lc.vars.pick lc.store)))
            (loopStepFn lc.ctx lc.head lc.vars lc.body lc.store lc.startWorld) =
          some (ret?, p) →
        match ret? with
        | none =>
          SoundExit lc.ctx (.loop lc.head lc.vars lc.body) lc.store lc.startWorld steps
            (lc.vars.restore (Tuple.toStore p.val) lc.store) (p.world lc.startWorld) (.normal ())
        | some v =>
          ∀ hret : lc.head.returns = true,
            SoundExit lc.ctx (.loop lc.head lc.vars lc.body) lc.store lc.startWorld steps
              (lc.vars.restore (Tuple.toStore p.val) lc.store) (p.world lc.startWorld)
              (.abrupt (.ret (cast (by simp [retCode, hret]) v))) := by
  intro steps ret? p hrun
  letI := lc.head.ty.counter
  letI := (retCode lc.head.returns result).data
  have hag :
    @Loop.Agrees _ _ _ lc.head.ty.counter (retCode lc.head.returns result).data
      ⟨lc.ctx, lc.head.ty, lc.head.lo.erase, lc.head.hi.erase, lc.body.erase⟩
      ⟨lc.store.cells, lc.startWorld, steps⟩ (lc.vars.frame lc.head.world lc.store lc.startWorld)
      ⟨⟨lc.head.lo.den lc.store, lc.head.hi.den lc.store⟩, lc.head.limit,
        Carried.mk lc.startWorld (Tuple.ofStore (lc.vars.pick lc.store)),
        loopStepFn lc.ctx lc.head lc.vars lc.body lc.store lc.startWorld⟩ :=
    ⟨by simp [Atom.evalScalar_erase, counter_toNat], by simp [Atom.evalScalar_erase, counter_toNat],
      fun x q st' _ _ hold step hstep => sound_loop_step lc x q st' step hold hstep,
      ⟨by simp [Vars.frame, Tuple.toStore_ofStore, lc.vars.restore_pick lc.store fun _ _ => rfl], by
        simp only [Vars.frame, Carried.world_mk_if]
        split <;> rfl⟩⟩
  have exit := Loop.eval_agrees hag hrun
  have hframe :
    ∀ i,
      (lc.body.keeps (i + 1) && !lc.vars.idxs.contains i) = true →
        (lc.vars.restore (Tuple.toStore p.val) lc.store).cells[i]? = lc.store.cells[i]? :=
    fun _ hi => lc.vars.restore_other (by simpa using (and_true_pair hi).2) _ _
  have hworld : lc.body.fx = false → p.world lc.startWorld = lc.startWorld := fun hfx =>
    Carried.world_of_false (lc.worldEq.trans hfx) p lc.startWorld
  cases ret? with
  | none =>
    obtain ⟨stE, he, hold⟩ := exit
    cases stE with
    | mk _ _ sE =>
      obtain ⟨h1, h2⟩ := hold
      dsimp [Vars.frame] at h1 h2
      exact ⟨⟨sE, by rwa [← h1, ← h2]⟩, hworld, hframe⟩
  | some v =>
    intro hret
    obtain ⟨stE, he, hold⟩ := exit
    cases stE with
    | mk _ _ sE =>
      obtain ⟨h1, h2⟩ := hold
      dsimp [Vars.frame] at h1 h2
      refine ⟨⟨sE, ?_⟩, hworld, hframe⟩
      rw [← h1, ← h2]
      simpa only [TypedExit.toSignal, AbruptExit.toSignal, Code.val, ← retCode_val_cast hret v,
        Exp.erase] using he

/-- Lifts an abrupt-exit evaluation of a prefix subterm to a compound Core expression. -/
private theorem SoundExit.of_abrupt {callees : List Callee} {result : Code} {sc : List Code}
    {c d : Code} {ctx : Ctx} :
    ∀ {e1 : Exp callees result sc c} {e : Exp callees result sc d} {s s1 : Store sc} {w w1 : World}
      {steps : Nat} {ab : AbruptExit result},
      SoundExit ctx e1 s w (steps + 1) s1 w1 (.abrupt ab) →
        (∀ steps1,
          e1.erase.eval ctx ⟨s.cells, w, steps + 1⟩ = some ⟨ab.toSignal, ⟨s1.cells, w1, steps1⟩⟩ →
            e.erase.eval ctx ⟨s.cells, w, steps⟩ = some ⟨ab.toSignal, ⟨s1.cells, w1, steps1⟩⟩) →
        (e.fx = false → e1.fx = false) →
        (∀ i, e.keeps i = true → e1.keeps i = true) →
        SoundExit ctx e s w steps s1 w1 (.abrupt ab) :=
  fun hrel heval hfx hkeeps =>
  let ⟨steps1, hev⟩ := hrel.evalEq
  ⟨⟨steps1, heval steps1 hev⟩, fun hf => hrel.worldEq (hfx hf), fun i hi =>
    hrel.frame i (hkeeps i hi)⟩

/-- Normal-completion transition for `soundDenAlg.letInNormal`. -/
private theorem sound_letInNormal {callees : List Callee} {result c d : Code} {sc : List Code}
    (ctx : Ctx) :
    ∀ {n : Option String} {e1 : Exp callees result sc c} {e2 : Exp callees result (c :: sc) d}
      {s s1 : Store sc} {w w1 : World} {steps : Nat} {x : c.lean},
      SoundExit ctx e1 s w (steps + 1) s1 w1 (.normal x) →
        ∃ steps1,
          True ∧
            ∀ s2 w2 ex2,
              SoundExit ctx e2 (x, s1) w1 steps1 s2 w2 ex2 →
                SoundExit ctx (.letIn n e1 e2) s w steps s2.2 w2 ex2 :=
  fun hrel => by
  obtain ⟨steps1, hev⟩ := hrel.evalEq
  refine ⟨steps1, trivial, fun _ _ _ hrel2 => ?_⟩
  obtain ⟨steps2, hev2⟩ := hrel2.evalEq
  simp only [Store.cells] at hev2
  exact
    ⟨⟨steps2, by
        simp only [Exp.erase, Core.Exp.eval, State.tick, hev, TypedExit.toSignal, State.push, hev2,
          Option.map_some, Outcome.pop, State.pop, List.tail_cons]⟩,
      fun hf => (hrel2.worldEq (or_false_pair hf).2).trans (hrel.worldEq (or_false_pair hf).1),
      fun i hi => by
      have h' := hrel2.frame (i + 1) (and_true_pair hi).2
      simp only [Store.cells, List.getElem?_cons_succ] at h'
      exact h'.trans (hrel.frame i (and_true_pair hi).1)⟩

/-- Place-write CPS step for `soundDenAlg.assignNormal`. -/
private theorem sound_assignNormal {callees : List Callee} {result c : Code} {sc : List Code}
    (ctx : Ctx) (p : Place sc c) {rhs : Exp callees result sc c} :
    ∀ {A : Type} {s s1 : Store sc} {w w1 : World} {steps : Nat} {x : c.lean},
      SoundExit ctx rhs s w (steps + 1) s1 w1 (.normal x) →
        CpsWP (A := A) (p.setK s1 x) fun s2 =>
          SoundExit ctx (.assign p rhs) s w steps s2 w1 (.normal ()) :=
  fun {_ _ s1 _ w1 _ _} hrel => by
  obtain ⟨steps1, hev⟩ := hrel.evalEq
  exact
    ((p.soundLens ctx.width).setWP _ _).weaken fun _ sOut =>
      ⟨⟨steps1, by
          have hr :=
            (resolve_cells ctx.width (st := ⟨s1.cells, w1, steps1⟩) (st' := s1.cellsState) rfl
                  p.erase).trans
              sOut.resolved
          have hu :=
            set_cells (st := s1.cellsState) (st' := ⟨s1.cells, w1, steps1⟩) rfl sOut.updated
          simp only [Exp.erase, Core.Exp.eval, State.tick, hev, TypedExit.toSignal, hr, hu,
            Option.map_some, Outcome.value]
          rfl⟩,
        hrel.worldEq, fun i hi => by
        rw [sOut.frame i (Ne.symm (bne_iff_ne.mp (and_true_pair hi).1)),
          hrel.frame i (and_true_pair hi).2]⟩

/-- Normal-completion transition for `soundDenAlg.seqNormal`. -/
private theorem sound_seqNormal {callees : List Callee} {result c d : Code} {sc : List Code}
    (ctx : Ctx) {e1 : Exp callees result sc c} {e2 : Exp callees result sc d} :
    ∀ {s s1 : Store sc} {w w1 : World} {steps : Nat} {x : c.lean},
      SoundExit ctx e1 s w (steps + 1) s1 w1 (.normal x) →
        ∃ steps1,
          True ∧
            ∀ s2 w2 ex2,
              SoundExit ctx e2 s1 w1 steps1 s2 w2 ex2 →
                SoundExit ctx (.seq e1 e2) s w steps s2 w2 ex2 :=
  fun hrel => by
  obtain ⟨steps1, hev⟩ := hrel.evalEq
  refine ⟨steps1, trivial, fun _ _ _ hrel2 => ?_⟩
  obtain ⟨steps2, hev2⟩ := hrel2.evalEq
  exact
    ⟨⟨steps2, by simp only [Exp.erase, Core.Exp.eval, State.tick, hev, TypedExit.toSignal, hev2]⟩,
      fun hf => (hrel2.worldEq (or_false_pair hf).2).trans (hrel.worldEq (or_false_pair hf).1),
      fun i hi => (hrel2.frame i (and_true_pair hi).2).trans (hrel.frame i (and_true_pair hi).1)⟩

/-- Branch outcome lift for `soundDenAlg.iteLift`. -/
private theorem sound_iteLift {callees : List Callee} {result c : Code} {sc : List Code} (ctx : Ctx)
    {cond : Atom sc (Core.Scalar.code .bool)} {t1 t2 : Exp callees result sc c} :
    ∀ {s s' : Store sc} {w w' : World} {steps : Nat} {ex : TypedExit result c} (b : Bool),
      cond.den s = b →
        SoundExit ctx (if b then t1 else t2) s w (steps + 1) s' w' ex →
        SoundExit ctx (.ite cond t1 t2) s w steps s' w' ex :=
  fun {s _s' _w _w' _steps _ex} b hb hrel => by
  have hcond := cond.evalScalar_erase ctx.width s
  rw [hb] at hcond
  obtain ⟨steps', hev⟩ := hrel.evalEq
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] at hev
  all_goals
    exact
      ⟨⟨steps', by
          simp only [Exp.erase, Core.Exp.eval, State.tick, hcond, Core.Scalar.nat,
            Bool.false_eq_true, ite_false, ite_true, hev]⟩,
        fun hf =>
        hrel.worldEq
          (by
            first
            | exact (or_false_pair hf).1
            | exact (or_false_pair hf).2),
        fun i hi =>
        hrel.frame i
          (by
            first
            | exact (and_true_pair hi).1
            | exact (and_true_pair hi).2)⟩

/-- Matching-arm lift for `soundDenAlg.armsMatch`. -/
private theorem sound_armsMatch {callees : List Callee} {result e c d : Code} {sc : List Code}
    (ctx : Ctx) :
    ∀ {v : Var sc e} {con : Ctor e d} {first : Exp callees result (d :: sc) c}
      {rest : Exp callees result sc c} {s : Store sc} {w : World} {steps : Nat} {p : d.lean},
      e.val (v.get s) = .enum con.tag (d.val p) →
        True ∧
          ∀ s' w' ex,
            SoundExit ctx first (p, s) w (steps + 1) s' w' ex →
              SoundExit ctx (.armsCons v con first rest) s w steps s'.2 w' ex :=
  fun {v _con _first _rest _s _w _steps _p} hx =>
  ⟨trivial, fun _ _ _ hrel => by
    obtain ⟨steps', hev⟩ := hrel.evalEq
    simp only [Store.cells] at hev
    refine
      ⟨⟨steps', ?_⟩, fun hf => hrel.worldEq (or_false_pair hf).1, fun i hi => by
        simpa [Store.cells] using hrel.frame (i + 1) (and_true_pair hi).1⟩
    rw [Exp.erase, eval_matchEnum_var ctx v _ _ hx, evalArm_pad]
    simp only [State.push, State.tick, hev, Option.map_some, Outcome.pop, State.pop,
      List.tail_cons]⟩

/-- Non-matching-arm lift for `soundDenAlg.armsMiss`. -/
private theorem sound_armsMiss {callees : List Callee} {result e c d : Code} {sc : List Code}
    (ctx : Ctx) :
    ∀ {v : Var sc e} {con : Ctor e d} {first : Exp callees result (d :: sc) c}
      {rest : Exp callees result sc c} {s s' : Store sc} {w w' : World} {steps t : Nat} {val : Val}
      {ex : TypedExit result c},
      (Exp.armsCons v con first rest).ok = true →
        t ≠ con.tag →
        e.val (v.get s) = .enum t val →
        SoundExit ctx rest s w steps s' w' ex →
        SoundExit ctx (.armsCons v con first rest) s w steps s' w' ex :=
  fun {v con first rest _s _s' _w _w' _steps _t _val _ex} hok hne hx hrel => by
  have hat := (and_true_pair hok).2
  obtain ⟨steps', hev⟩ := hrel.evalEq
  refine
    ⟨⟨steps', ?_⟩, fun hf => hrel.worldEq (or_false_pair hf).2, fun i hi =>
      hrel.frame i (and_true_pair hi).2⟩
  cases rest with
  | armsCons v' con' first' rest' =>
    obtain ⟨h1, h2⟩ := and_true_pair hat
    simp only [Exp.erase, beq_iff_eq.mp h1, beq_iff_eq.mp h2] at hev ⊢
    rw [armsAfter, dropArms_pad, eval_matchEnum_var ctx v _ _ hx]
    rw [eval_matchEnum_var ctx v _ _ hx] at hev
    rwa [evalArm_pad_ne ctx first.erase _ _ con.tag hne]
  | armsNil v' =>
    rw [Exp.erase, beq_iff_eq.mp hat, eval_matchEnum_var ctx v _ _ hx] at hev
    cases hev
  | _ => cases hat

/-- Join outcome lift for `soundDenAlg.onJoin`. -/
private theorem sound_join {callees : List Callee} {result c : Code} {sc cs : List Code} (ctx : Ctx)
    (vars : Vars sc cs) :
    ∀ {r l wd : Bool} {body : Exp callees result sc c} {s s1 : Store sc} {w w1 : World}
      {steps : Nat} {ex : TypedExit result c},
      (Exp.join vars r l wd body).ok = true →
        SoundExit ctx body s w steps s1 w1 ex →
        SoundExit ctx (.join vars r l wd body) s w steps (vars.restore (vars.pick s1) s)
          (if wd then w1 else w) ex :=
  fun {_r _l wd _body _s _s1 w w1 _steps _ex} hok hrel => by
  obtain ⟨hkbc, hworld⟩ := and_true_pair hok
  have hcells := vars.restore_covered (and_true_pair hkbc).2 fun i _ hi => hrel.frame i hi
  have hweq : (if wd then w1 else w) = w1 := by
    cases wd
    · exact (hrel.worldEq (beq_iff_eq.mp hworld).symm).symm
    · rfl
  rw [hweq]
  obtain ⟨steps', hev⟩ := hrel.evalEq
  exact
    ⟨⟨steps', by rwa [hcells]⟩, hrel.worldEq, fun i hi => by
      rw [hcells]
      exact hrel.frame i hi⟩

/-- Soundness instantiation of `DenAlg`, completely orthogonal to width-fitting. -/
private def soundDenAlg {callees : List Callee} {result : Code} (setting : Setting callees) :
    DenAlg callees result
    where
  ctx := setting.ctx
  PreState := Nat
  tick := (· + 1)
  TermOk t := t.ok = true
  StoreInv _s := True
  Rel t s w steps s' w' exit := SoundExit setting.ctx t s w steps s' w' exit
  onLeaf t hl hok s w steps _ := sound_leaf setting t hl hok s w steps
  letInOk := and_true_pair
  letInAbrupt _ hrel :=
    hrel.of_abrupt
      (fun _ hev => by
        cases ‹AbruptExit _› <;>
          simp [Exp.erase, Core.Exp.eval, State.tick, hev, AbruptExit.toSignal])
      (fun hf => (or_false_pair hf).1) (fun _ hi => (and_true_pair hi).1)
  letInNormal _ hrel := sound_letInNormal setting.ctx hrel
  assignOk := id
  assignAbrupt _ hrel :=
    hrel.of_abrupt
      (fun _ hev => by
        cases ‹AbruptExit _› <;>
          simp [Exp.erase, Core.Exp.eval, State.tick, hev, AbruptExit.toSignal])
      id (fun _ hi => (and_true_pair hi).2)
  assignNormal _ hrel := sound_assignNormal setting.ctx _ hrel
  seqOk := and_true_pair
  seqAbrupt _ hrel :=
    hrel.of_abrupt
      (fun _ hev => by
        cases ‹AbruptExit _› <;>
          simp [Exp.erase, Core.Exp.eval, State.tick, hev, AbruptExit.toSignal])
      (fun hf => (or_false_pair hf).1) (fun _ hi => (and_true_pair hi).1)
  seqNormal _ hrel := sound_seqNormal setting.ctx hrel
  iteOk := and_true_pair
  iteLift b _ hb hrel := sound_iteLift setting.ctx b hb hrel
  armsOk hok := and_true_pair (and_true_pair hok).1
  armsMatch _ _ hx := sound_armsMatch setting.ctx hx
  armsMiss hok hne hx hrel := sound_armsMiss setting.ctx hok hne hx hrel
  onJoin vars _returns _leaves _world _body hok :=
    ⟨(and_true_pair (and_true_pair hok).1).1, fun _ hrel => sound_join setting.ctx vars hok hrel⟩
  onGuard hok := ⟨hok, fun h => ⟨h.evalEq, h.worldEq, h.frame⟩⟩
  onLoop head vars body s w steps ret? p ih hok _ hrun := by
    obtain ⟨hkbv, hworld⟩ := and_true_pair hok
    have h :=
      sound_loop (steps := steps)
        ⟨setting.ctx, head, vars, body, ih, s, w, (and_true_pair hkbv).1, (and_true_pair hkbv).2,
          beq_iff_eq.mp hworld⟩
        hrun
    cases ret? <;> exact h

/-- Soundness of `Exp.den` against `Core.Exp.eval`, instantiated from `Exp.den_hoare`. -/
private theorem Exp.sound {callees : List Callee} {result : Code} (setting : Setting callees)
    {scope : List Code} {c : Code} (t : Exp callees result scope c) :
    t.ok = true → ∀ s w steps, CpsStep setting.ctx t s w (SoundExit setting.ctx t s w steps) :=
  fun hok s w steps => Exp.den_hoare (soundDenAlg setting) t hok s w steps trivial

/-! ## Width-fitting instantiation `fitsDenAlg` and `Exp.den_fits` -/

/-- Evaluation context, callee fits agreement, and context fits invariant for width-fitting
preservation. This is a mix: `ctx` is data and `agreeFits`, `ctxFits` are evidence. -/
private structure FitsSetting (callees : List Callee) where
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- every callee agrees with its normal form and preserves `ValFits` and `StoreFits` -/
  agreeFits : CalleesAgreeFits ctx.width ctx.env callees
  /-- every context call preserves type admission -/
  ctxFits : CtxFits ctx

/-- Whether the return value carried by an `AbruptExit` fits `width`. -/
private def AbruptExit.Fits (width : Width) {result : Code} : AbruptExit result → Prop
  | .ret x => ValFits width result x
  | .brk | .cont => True

/-- Whether the value carried by a `TypedExit` fits `width`. -/
private def TypedExit.Fits (width : Width) {result c : Code} : TypedExit result c → Prop
  | .normal x => ValFits width c x
  | .abrupt ab => ab.Fits width

/-- A span whose length is `hi.den s - lo` fits at `width` whenever `s` fits at `width`. -/
private theorem valFits_span_sub {width : Width} {scope : List Code} {spec : SpanSpec}
    {s : Store scope} (hs : StoreFits width s) :
    ∀ (start lo : Nat) (hi : Atom scope (Core.Scalar.code .usize)),
      ValFits width spec.code ({ start := start, len := hi.den s - lo : Span }) :=
  fun _ _ hi => Nat.lt_of_le_of_lt (Nat.sub_le _ _) (valFits_scalar.mp (hi.den_fits width hs))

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
  | 0, _, _, _, _, _, hinv, h => by
    cases h
    exact ⟨hinv, nofun⟩
  | count + 1, lo, s, _, _, hstep, hinv, h => by
    simp only [Loop.iterate] at h
    cases hb : body (Counter.ofNat lo) s with
    | none => simp [hb] at h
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

/-- Closes a pure value-producing leaf step in `fitsDenAlg` from a `CpsWP` witness. -/
private theorem fits_leaf_wp {width : Width} {result c : Code} {scope : List Code} :
    ∀ {A : Type} {s : Store scope} {w : World} {k : Kont result scope c A} {a : A} {Q : Prop}
      {m : (c.lean → Option A) → Option A},
      StoreFits width s →
        (∀ s' w' exit, k.accepts s' w' exit a → StoreFits width s' ∧ exit.Fits width → Q) →
        CpsWP m (ValFits width c) → m (k.next s w) = some a → Q :=
  fun hs hk hwp hm => hwp (fun _ => _) _ _ (fun x hx hkx => hk _ _ (.normal x) hkx ⟨hs, hx⟩) hm

/-- Width-fitting discharge for an effectful call `Exp.callFx` in `fits_leaf`. -/
private theorem fits_leaf_callFx {callees : List Callee} {result : Code}
    (setting : FitsSetting callees) {scope : List Code} :
    ∀ (g : FxCallee) (args : Args scope g.params) (s : Store scope) (w : World),
      (Exp.callFx (callees := callees) (result := result) g args).fitsOk = true →
        StoreFits setting.ctx.width s →
        CpsStep setting.ctx (.callFx (callees := callees) (result := result) g args) s w
          (fun s' _ exit => StoreFits setting.ctx.width s' ∧ exit.Fits setting.ctx.width) :=
  fun g args s w hf hs {_A _Q} k a h hk => by
  simp only [Exp.fitsOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hf
  have hnr := args.params_okForCall g.paramsWf hf.2
  refine
    Args.runCall (Args.fitsArgsAlg setting.ctx.width _) args
      ⟨_, _, s, k, a, fun xs =>
        Effect.call setting.ctx g.callee g.sig xs.cells w fun (b : Out g.result g.params) =>
          (g.result.val b.result, b.finals.cells),
        fun r => r.1.result, fun r => r.1.finals, Prod.snd⟩
      ⟨hf.2, hs⟩ h fun _ xs r hxs hr => ?_
  have hadm :=
    setting.ctxFits g.callee g.sig xs.cells _ _
      (by
        simpa [Core.Sig.admitsArgs, g.sigParams] using
          Args.admitsArgList_of_storeFits setting.ctx.width xs hnr hxs)
      (Effect.call_some hr)
  simp only [Core.Sig.admitsResult, Bool.and_eq_true, g.sigParams, hf.1.1] at hadm
  exact
    ⟨⟨hf.2, hs, Args.finals_fits_of_admitsFinalList setting.ctx.width xs r.1.finals hnr hadm.2⟩,
      fun s' hs' hka =>
      hk s' r.2 (.normal r.1.result) hka ⟨hs', (valFits_of_not_byRef hf.1.2).mpr hadm.1⟩⟩

/-- Width-fitting discharge for all non-recursive leaves of `Exp`. -/
private theorem fits_leaf {callees : List Callee} {result : Code} (setting : FitsSetting callees) :
    ∀ {scope : List Code} {c : Code} (t : Exp callees result scope c),
      t.isLeaf = true →
        t.fitsOk = true →
        ∀ s w,
          StoreFits setting.ctx.width s →
            CpsStep setting.ctx t s w
              (fun s' _ exit => StoreFits setting.ctx.width s' ∧ exit.Fits setting.ctx.width) := by
  intro _ _ t hl hf s w hs
  cases t with
  | atom a1 => exact fun k a h hk => hk s w (.normal (a1.den s)) h ⟨hs, a1.den_fits _ hs⟩
  | bin op sc a1 b1 =>
    exact fun k a h hk =>
      fits_leaf_wp hs hk (binK_fits_wp op sc (a1.den_fits _ hs) (b1.den_fits _ hs)) h
  | checked op sc a1 _ =>
    exact fun k a h hk => fits_leaf_wp hs hk (checkedK_fits_wp op sc (a1.den_fits _ hs)) h
  | un op sc a1 => exact fun k a h hk => fits_leaf_wp hs hk (unK_fits_wp op sc (a1.den _)) h
  | read p =>
    exact fun k a h hk =>
      fits_leaf_wp hs hk (((p.fitsLens setting.ctx.width hf).getWP s).weaken fun _ hx => hx hs) h
  | sliceOf _ base _ lo hi =>
    exact fun k a h hk => by
      obtain ⟨_, _, hka⟩ := ((base.fitsLens setting.ctx.width hf).getWP s).elim h
      simp only [Op.span] at hka
      exact
        fits_leaf_wp hs hk
          (CpsWP.guard fun _ => valFits_span_sub (spec := ⟨_, _, _⟩) hs (lo.den s) (lo.den s) hi)
          hka
  | subspan _ sv lo hi =>
    exact fun k a h hk => by
      simp only [Exp.den, Op.subspan] at h
      exact
        fits_leaf_wp hs hk
          (CpsWP.guard fun _ =>
            valFits_span_sub (spec := ⟨_, _, _⟩) hs ((sv.get s).start + lo.den s) (lo.den s) hi)
          h
  | lenOf sv =>
    exact fun k a h hk =>
      hk s w (.normal (sv.get s).len) h ⟨hs, valFits_scalar (s := .usize) |>.mpr (sv.get_fits hs)⟩
  | mk shape args =>
    exact fun k a h hk => fits_leaf_wp hs hk (shape.buildK_wp hf (Atoms.store_fits _ args hs)) h
  | ctor con a1 =>
    exact fun k a h hk =>
      hk s w (.normal (con.build (a1.den s))) h
        ⟨hs, (con.fits_iff hf (con.build_val _)).mpr (a1.den_fits _ hs)⟩
  | call g mem args =>
    exact fun k a h hk =>
      Args.runCall (Args.fitsArgsAlg setting.ctx.width _) args
        ⟨_, _, s, k, a, Fun.apply g.fn, Out.result, Out.finals, fun _ => w⟩ ⟨hf, hs⟩ h
        fun _ xs r hxs hr =>
        let hout := (Fun.apply_agreeFits xs hxs (setting.agreeFits.of_mem mem) hr w).2
        ⟨⟨hf, hs, hout.2⟩, fun s' hs' hka => hk s' w (.normal r.result) hka ⟨hs', hout.1⟩⟩
  | callFx g args => exact fits_leaf_callFx setting g args s w hf hs
  | ret a1 => exact fun k a h hk => hk s w (.abrupt (.ret (a1.den s))) h ⟨hs, a1.den_fits _ hs⟩
  | brk => exact fun k a h hk => hk s w (.abrupt .brk) h ⟨hs, trivial⟩
  | cont => exact fun k a h hk => hk s w (.abrupt .cont) h ⟨hs, trivial⟩
  | _ => cases hl

/-- Fixed loop context for `fits_loop`, mirroring `LoopSoundCtx`. This is a mix: `ctx`, `head`,
`vars`, `body`, `store`, and `startWorld` are data and the remaining fields are evidence. -/
private structure LoopFitsCtx {callees : List Callee} {result : Code} (sc cs : List Code)
    (d : Code) where
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- the loop header -/
  head : LoopHead sc
  /-- the variables carried across iterations -/
  vars : Vars sc cs
  /-- the loop body expression -/
  body : Exp callees result (head.ty.code :: sc) d
  /-- width-fitting inductive hypothesis for the loop body -/
  bodyHoare :
    body.fitsOk = true →
      ∀ sb wb (_psb : Unit),
        StoreFits ctx.width sb →
          CpsStep ctx body sb wb (fun s' _ exit => StoreFits ctx.width s' ∧ exit.Fits ctx.width)
  /-- the store before the loop -/
  store : Store sc
  /-- the world before the loop -/
  startWorld : World
  /-- the loop expression satisfies `Exp.fitsOk` -/
  loopFits : (Exp.loop head vars body).fitsOk = true
  /-- the store before the loop fits at `ctx.width` -/
  storeFits : StoreFits ctx.width store

/-- Width-fitting discharge for `Exp.loop` in `fitsDenAlg`. -/
private theorem fits_loop {callees : List Callee} {result : Code} {sc cs : List Code} {d : Code}
    (lc : LoopFitsCtx (callees := callees) (result := result) sc cs d) :
    ∀ {ret? : Option (retCode lc.head.returns result).lean} {p : Carried lc.head.world (Tuple cs)},
      @Loop.run _ _ _ lc.head.ty.counter ⟨lc.head.lo.den lc.store, lc.head.hi.den lc.store⟩
            lc.head.limit (Carried.mk lc.startWorld (Tuple.ofStore (lc.vars.pick lc.store)))
            (loopStepFn lc.ctx lc.head lc.vars lc.body lc.store lc.startWorld) =
          some (ret?, p) →
        match ret? with
        | none =>
          StoreFits lc.ctx.width (lc.vars.restore (Tuple.toStore p.val) lc.store) ∧
            (TypedExit.normal (result := result) (c := Code.unit) ()).Fits lc.ctx.width
        | some v =>
          ∀ hret : lc.head.returns = true,
            StoreFits lc.ctx.width (lc.vars.restore (Tuple.toStore p.val) lc.store) ∧
              (TypedExit.abrupt (c := Code.unit)
                    (.ret
                      (cast
                        (by simp [retCode, hret] :
                          (retCode lc.head.returns result).lean = result.lean)
                        v))).Fits
                lc.ctx.width :=
  fun {ret? p} hrun => by
  dsimp only [Loop.run] at hrun
  split at hrun <;> try cases hrun
  letI := lc.head.ty.counter
  let Inv := fun q : Carried lc.head.world (Tuple cs) =>
    StoreFits lc.ctx.width (Tuple.toStore q.val)
  let RetFits := fun v : (retCode lc.head.returns result).lean =>
    ∀ hret : lc.head.returns = true, ValFits lc.ctx.width result (cast (by simp [retCode, hret]) v)
  have ⟨hpfit, hretfit⟩ :=
    iterate_fits (Inv := Inv) (RetFits := RetFits)
      (loopStepFn lc.ctx lc.head lc.vars lc.body lc.store lc.startWorld) _ _ _
      (fun i q _ hhi_lt hq step hstep => by
        simp only [loopStepFn, named, Vars.unpick_eq] at hstep
        have hcnt :=
          counter_ofNat_fits lc.ctx.width lc.head.ty (lc.head.hi.den_fits _ lc.storeFits) i
            (lt_of_lt_of_eq (Nat.lt_of_lt_of_le hhi_lt (by omega)) (counter_toNat _ _))
        refine
          lc.bodyHoare lc.loopFits (Counter.ofNat i, lc.vars.restore (Tuple.toStore q.val) lc.store)
            (q.world lc.startWorld) () ⟨hcnt, lc.vars.restore_fits hq lc.storeFits⟩
            (Kont.loop lc.vars lc.head.returns lc.head.world) step hstep fun s2 w2 exit hacc hrel =>
            ?_
        have hpick : Inv (Carried.mk w2 (Tuple.ofStore (lc.vars.pick s2.2))) := by
          simpa [Inv, Tuple.toStore_ofStore] using lc.vars.pick_fits hrel.1.2
        have hls := Kont.loop_step lc.vars lc.head.returns lc.head.world hacc
        rcases exit with _ | (_ | _ | _)
        case ret =>
          obtain ⟨_, _, rOut⟩ := hls
          rw [rOut.stepEq]
          exact
            ⟨fun _ => by
              rw [rOut.castEq]
              exact hrel.2, hpick⟩
        all_goals
          rw [hls]
          exact hpick)
      (by simpa [Inv, Tuple.toStore_ofStore] using lc.vars.pick_fits lc.storeFits) hrun
  cases ret? with
  | none => exact ⟨lc.vars.restore_fits hpfit lc.storeFits, rfl⟩
  | some v => exact fun hret => ⟨lc.vars.restore_fits hpfit lc.storeFits, hretfit v rfl hret⟩

/-- Width-fitting instantiation of `DenAlg`, completely orthogonal to Core soundness. -/
private def fitsDenAlg {callees : List Callee} {result : Code} (setting : FitsSetting callees) :
    DenAlg callees result
    where
  ctx := setting.ctx
  PreState := Unit
  tick := id
  TermOk t := t.fitsOk = true
  StoreInv s := StoreFits setting.ctx.width s
  Rel _t _s _w _ps s' _w' exit := StoreFits setting.ctx.width s' ∧ exit.Fits setting.ctx.width
  onLeaf t hl hf s w _ hs := fits_leaf setting t hl hf s w hs
  letInOk := and_true_pair
  letInAbrupt _ := id
  letInNormal _ hrel := ⟨(), ⟨hrel.2, hrel.1⟩, fun _ _ _ h2 => ⟨h2.1.2, h2.2⟩⟩
  assignOk hok := (and_true_pair hok).2
  assignAbrupt _ := id
  assignNormal hok hrel :=
    ((Place.fitsLens setting.ctx.width _ (and_true_pair hok).1).setWP _ _).weaken fun _ hs2 =>
      ⟨hs2 hrel.1 hrel.2, rfl⟩
  seqOk := and_true_pair
  seqAbrupt _ := id
  seqNormal _ hrel := ⟨(), hrel.1, fun _ _ _ h2 => h2⟩
  iteOk := and_true_pair
  iteLift _ _ _ hrel := hrel
  armsOk hok := ⟨(and_true_pair (and_true_pair hok).1).2, (and_true_pair hok).2⟩
  armsMatch hok hs hx :=
    ⟨⟨(Ctor.fits_iff _ (and_true_pair (and_true_pair hok).1).1 hx).mp (Var.get_fits _ hs), hs⟩,
      fun _ _ _ hrel => ⟨hrel.1.2, hrel.2⟩⟩
  armsMiss _ _ _ hrel := hrel
  onJoin vars _returns _leaves _world _body h :=
    ⟨h, fun hs hrel => ⟨vars.restore_fits (vars.pick_fits hrel.1) hs, hrel.2⟩⟩
  onGuard h := ⟨h, id⟩
  onLoop head vars body s w _ ret? _ ih hf hs hrun := by
    have h := fits_loop ⟨setting.ctx, head, vars, body, ih, s, w, hf, hs⟩ hrun
    cases ret? <;> exact h

/-- Width-fitting preservation for `Exp.den`, instantiated from `Exp.den_hoare`. -/
private theorem Exp.den_fits {callees : List Callee} {result : Code} (setting : FitsSetting callees)
    {scope : List Code} {c : Code} (t : Exp callees result scope c) :
    t.fitsOk = true →
      ∀ s w,
        StoreFits setting.ctx.width s →
          CpsStep setting.ctx t s w
            (fun s' _ exit => StoreFits setting.ctx.width s' ∧ exit.Fits setting.ctx.width) :=
  fun hf s w hs => Exp.den_hoare (fitsDenAlg setting) t hf s w () hs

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

/-- `Core.entryCells` builds the exact parameter and target cells produced by `Param.cellsOf` and
`Param.targetsOf`. -/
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
    rw [Param.cells_codes xs, List.map_cons, Param.ty]
    cases hty : c.ty <;> rw [hty] at wf
    all_goals
      first
      | ( simp only [Core.entryCells, entryCells_params ps xs.2 next wf.2 enters, Param.cellsOf,
            Param.targetsOf, Param.code, Option.map_some]
          rfl)
      | cases wf.1
  | .ref .. :: ps, xs, next, wf, enters => by
    have wf2 : Param.wf ps = true := (and_true_pair (by simpa [Param.wf] using wf)).2
    rw [Param.cells_codes xs]
    simp only [List.map_cons, Param.ty, Core.entryCells,
      entryCells_params ps xs.2 (next + 1) wf2 enters.2, Param.cellsOf, Param.targetsOf,
      Store.cells, enters.1, Code.ref, Param.code, Param.cellCodes, Param.targetCodes, Code.val,
      Option.map_some]
    rfl
  | .slice _ elem _ _ :: ps, xs, next, wf, enters => by
    have wf2 : Param.wf ps = true := (and_true_pair (by simpa [Param.wf] using wf)).2
    have hcells :
      xs.cells = .agg (xs.1.toList.map elem.val) :: Store.cells (codes := Param.codes ps) xs.2 :=
      rfl
    have ht :
      (Param.targetsOf (.slice _ elem _ _ :: ps) xs).cells =
        .agg (xs.1.toList.map elem.val) :: (Param.targetsOf ps xs.2).cells :=
      congrArg (· :: _) enters.1
    rw [hcells, ht]
    simp only [List.map_cons, Param.ty, Core.entryCells,
      entryCells_params ps xs.2 (next + 1) wf2 enters.2, Param.cellsOf, Store.cells, Code.span,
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
    have wf2 : Param.wf ps = true := (and_true_pair (by simpa [Param.wf] using wf)).2
    have hcells : t.cells = inner.val t.1 :: Store.cells (codes := Param.targetCodes ps) t.2 := rfl
    rw [hcells] at ht
    have later :=
      finalValues_params st ps (next + 1) t.2 wf2 fun j hj => by
        rw [show next + 1 + j = next + (j + 1) by omega]
        exact ht (j + 1) (by simpa using Nat.succ_lt_succ hj)
    have h0 := ht 0 (by simp)
    cases e <;>
      simp [Param.ty, Core.finalValues, Core.Ty.isByRef, Core.Ty.isExclusive, later,
        show st.cellAt next = some (inner.val t.1) by simpa using h0]
    all_goals rfl

/-- Bottom-up cell lookup on `P.reverseAux (T.reverseAux [])` reads `T[j]?`. -/
private theorem cellAt_targets {st : State} {P T : List Val}
    (h : st.cells = P.reverseAux (T.reverseAux [])) : ∀ j, j < T.length → st.cellAt j = T[j]? := by
  intro j hj
  have hTr : T.reverse.length = T.length := List.length_reverse
  simp only [State.cellAt, h, List.reverseAux_eq, List.append_nil, List.length_append, hTr]
  rw [ite_eq_left (by omega), List.getElem?_append_right (by omega),
    List.getElem?_reverse (by omega)]
  congr 1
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

/-- Unpacks acceptance by `Kont.body` wrapped around `exitK` into its parameter/target store split,
normal-or-return result value, and `finish` equation. -/
private theorem Kont.body_elim {result : Code} {params : List Param} {T : Type} {Q : Prop} :
    ∀ {finish : result.lean → Store (Param.finals params) → World → T}
      {s' : Store (entryScope params)} {w' : World} {exit : TypedExit result result} {answer : T},
      (Kont.body result _ fun x s w => exitK params s fun fs => finish x fs w).accepts s' w' exit
          answer →
        (∀ (P : Store (Param.cellCodes params 0)) (Tg : Store (Param.targetCodes params))
          (w0 : Store []) (x : result.lean),
          s' = P.revOnto (Tg.revOnto w0) →
            exit.toSignal.result = some (result.val x) →
            finish x (Param.finalsOf params Tg) w' = answer →
            (∀ width, exit.Fits width → ValFits width result x) → Q) →
        Q := by
  intro finish s' w' exit answer hacc k
  obtain ⟨P, R, hP⟩ := Store.revOnto_surj _ s'
  obtain ⟨Tg, w0, hTg⟩ := Store.revOnto_surj _ R
  have hs' : s' = P.revOnto (Tg.revOnto w0) := by rw [hP, hTg]
  rcases exit with x | (x | _ | _)
  case brk | cont => cases hacc
  all_goals
    simp only [Kont.accepts, Kont.body, exitK, hs', Store.unrevK_revOnto, pure] at hacc
    exact k P Tg w0 x hs' rfl (Option.some.inj hacc) (fun _ h => h)

/-- Evaluating a function body's denotation soundly relates it to `Core.Fn.meaning`. -/
private theorem Exp.call_body (call : FnBodyCall) (erases : Erases call.fn call.params call.body)
    (enters : Param.Enters call.params call.args) :
    ∀ {T : Type} {Q : Prop}
      (finish : call.result.lean → Store (Param.finals call.params) → World → T) {answer : T},
      call.body.den call.setting.ctx (entryStore call.params call.args) call.world
            (Kont.body call.result _ fun x s w => exitK call.params s fun fs => finish x fs w) =
          some answer →
        (∀ val finals w',
          Core.Fn.meaning call.setting.ctx call.fn call.args.cells call.world =
              some ⟨call.result.val val, finals.cells, w'⟩ →
            (call.body.fx = false → w' = call.world) → finish val finals w' = answer → Q) →
        Q := by
  intro _ _ finish answer h cont
  have hstart :
    (entryStore call.params call.args).cells =
      (Param.cellsOf call.params 0 call.args).cells.reverse ++
        (Param.targetsOf call.params call.args).cells.reverse := by
    have h2 := Store.revOnto_cells (bs := []) (Param.targetsOf call.params call.args) ()
    refine (Store.revOnto_cells _ _).trans ?_
    rw [h2]
    simp [List.reverseAux_eq, Store.cells]
  refine
    call.body.sound call.setting erases.joins (entryStore call.params call.args) call.world 0 _
      answer h fun s' w' exit hacc ev => Kont.body_elim hacc fun P Tg w0 x hs' hsig hfin _ => ?_
  obtain ⟨steps', hev⟩ := ev.evalEq
  rw [hstart] at hev
  have hvals :
    Core.finalValues ⟨s'.cells, w', steps'⟩ (call.params.map Param.ty) 0 =
      some (Param.finalsOf call.params Tg).cells :=
    finalValues_params ⟨s'.cells, w', steps'⟩ call.params 0 Tg erases.wf fun j hj => by
      rw [Nat.zero_add]
      refine cellAt_targets (P := P.cells) ?_ j hj
      rw [hs']
      refine (Store.revOnto_cells P (Tg.revOnto w0)).trans ?_
      rw [Store.revOnto_cells Tg w0]
      rfl
  refine cont x (Param.finalsOf call.params Tg) w' ?_ ev.worldEq hfin
  simp only [Core.Fn.meaning, erases.sig,
    entryCells_params call.params call.args 0 erases.wf enters, erases.erasure, hev, hsig, hvals]

/-- Running a well-typed function body on fitting arguments establishes `post` for its answer. -/
private theorem Exp.call_body_fits (call : FnBodyCall) (pre : BodyFitsPre call) :
    ∀ {T : Type} (post : T → Prop)
      (finish : call.result.lean → Store (Param.finals call.params) → World → T),
      (∀ x fs w,
          ValFits call.setting.ctx.width call.result x →
            StoreFits call.setting.ctx.width fs → post (finish x fs w)) →
        ∀ {answer : T},
          call.body.den call.setting.ctx (entryStore call.params call.args) call.world
                (Kont.body call.result _ fun x s w => exitK call.params s fun fs => finish x fs w) =
              some answer →
            post answer := by
  intro _ post finish preserves answer h
  have hentry : StoreFits call.setting.ctx.width (entryStore call.params call.args) :=
    Store.revOnto_fits (Param.cellsOf_fits _ _ 0 _ pre.argsFits)
      (Store.revOnto_fits (Param.targetsOf_fits _ _ _ pre.targetsFit) trivial)
  refine
    call.body.den_fits ⟨call.setting.ctx, pre.agreeFits, pre.ctxFits⟩ pre.bodyFits
      (entryStore call.params call.args) call.world hentry _ answer h fun s' w' exit hacc hrel =>
      Kont.body_elim hacc fun _ Tg _ x hs' _ hfin hxf => ?_
  rw [← hfin]
  rw [hs'] at hrel
  exact
    preserves x _ w' (hxf _ hrel.2)
      (Param.finalsOf_fits call.params Tg
        (Store.fits_of_revOnto (Store.fits_of_revOnto hrel.1).2).1)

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
  refine
    Exp.call_body ⟨callees, result, params, fn, body, setting, xs, world⟩ erases enters
      (fun x fs _ => Tuple.ofStore (cs := result :: Param.finals params) (x, fs)) hans
      fun val finals w' hmean hwf hfin => ?_
  rw [hans, hmean, hwf pure, ← hfin]
  simp [outRead, Out.result, Out.finals,
    Tuple.toStore_ofStore (cs := result :: Param.finals params) (val, finals)]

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
  refine
    Exp.call_body ⟨callees, result, params, fn, body, setting, xs, world⟩ erases enters
      (fun x fs w => OutFx.mk (cs := result :: Param.finals params) (x, fs) w) hans
      fun val finals w' hmean _ hfin => ?_
  rw [hans, hmean, ← hfin]
  simp [fxRead, OutFx.store_mk (cs := result :: Param.finals params) (val, finals) w',
    OutFx.world_mk (cs := result :: Param.finals params) (val, finals) w']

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
    Exp.call_body_fits call pre
      (fun o : Out call.result call.params =>
        ValFits call.setting.ctx.width call.result o.result ∧
          StoreFits call.setting.ctx.width o.finals)
      (fun x fs _ => Tuple.ofStore (cs := call.result :: Param.finals call.params) (x, fs))
      (fun x fs _ hx hfs => by
        simpa [Out.result, Out.finals,
          Tuple.toStore_ofStore (cs := call.result :: Param.finals call.params) (x, fs)] using
          And.intro hx hfs)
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
    Exp.call_body_fits call pre
      (fun o : OutFx (call.result :: Param.finals call.params) =>
        ValFits call.setting.ctx.width call.result (OutFx.store o).1 ∧
          StoreFits call.setting.ctx.width (OutFx.store o).2)
      (fun x fs w => OutFx.mk (cs := call.result :: Param.finals call.params) (x, fs) w)
      (fun x fs w hx hfs => by
        simpa [OutFx.store_mk (cs := call.result :: Param.finals call.params) (x, fs) w] using
          And.intro hx hfs)
      ho⟩

end Millipede.Typed
