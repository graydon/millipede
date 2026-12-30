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

- `CpsWP`, `CpsLens`, and `FitsLens` provide a CPS weakest-precondition and optic algebra shared
  between soundness and width-fitting proofs.
- `binK_wp`, `checkedK_wp`, and `unK_wp` relate scalar operations to Core, delegating signed and
  conversion cases to `Millipede.Translate.SoundScalar`.
- `Place.soundLens` and `Place.lensWP` unify place reads and writes across all five place
  constructors for soundness and width-fitting respectively.
- `Args.eval_erase_wp`, `Args.storeK_wp`, and `Args.writeK_wp` relate call argument evaluation,
  borrows, and exclusive write-back to Core and width-fitting.
- `SimStep` combinators factor simulation steps, sequencing, and calls across `Exp.sound`, while
  `FitsRun` combinators mirror them for `Exp.den_fits`.
- `Setting`, `Erases`, `FnBodyCall`, and `BodyFitsPre` package function-body obligations for the
  public theorems `Exp.agrees`, `Exp.agreesFx`, `Exp.agrees_fits`, `Exp.agreesFx_fits`, and
  `Fun.via_agree` invoked by `mp def` and the test suite.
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

/-! ## CPS weakest preconditions and optics -/

/-- A guarded `pure` that returns `some a` guarantees its guard holds and `v = a`. -/
private theorem ite_throw_eq_some {α : Type} {P : Prop} [Decidable P] {v a : α}
    (h : (if P then (pure v : Option α) else throw ()) = some a) : P ∧ v = a := by
  split at h <;> simp_all [pure, throw, throwThe, MonadExceptOf.throw]

/-- A dependent guarded `pure` that returns `some a` guarantees its guard holds and `v hp = a`. -/
private theorem dite_throw_eq_some {α : Type} {P : Prop} [Decidable P] {v : P → α} {a : α}
    (h : (if h : P then (pure (v h) : Option α) else throw ()) = some a) : ∃ hp : P, v hp = a := by
  split at h <;> simp_all [pure, throw, throwThe, MonadExceptOf.throw]

/-- Weakest-precondition specification for a CPS computation `m`: whenever a continuation `k`
establishes `post a` on every input satisfying `P`, any `some a` result of `m k` satisfies
`post a`. -/
private def CpsWP {α A : Type} (m : (α → Option A) → Option A) (P : α → Prop) : Prop :=
  ∀ (post : A → Prop) (k : α → Option A) (a : A),
    (∀ x, P x → k x = some a → post a) → m k = some a → post a

/-- Extracts an existential witness `x` satisfying `P` and `k x = some a` from a `CpsWP`
derivation. -/
private theorem CpsWP.elim {α A : Type} {m : (α → Option A) → Option A} {P : α → Prop}
    (h : CpsWP m P) : ∀ {k : α → Option A} {a : A}, m k = some a → ∃ x, P x ∧ k x = some a := by
  intro k a hm
  exact h (fun a' => ∃ x, P x ∧ k x = some a') k a (fun x hx hkx => ⟨x, hx, hkx⟩) hm

/-- Builds a `CpsWP` specification from an existential witness lemma for `m`. -/
private theorem CpsWP.of_elim {α A : Type} {m : (α → Option A) → Option A} {P : α → Prop}
    (h : ∀ (k : α → Option A) {a : A}, m k = some a → ∃ x, P x ∧ k x = some a) : CpsWP m P := by
  intro _ k _ hk hm
  obtain ⟨x, hx, hkx⟩ := h k hm
  exact hk x hx hkx

/-- Extracts `P x` from a `CpsWP` specification of the pure continuation `fun k => k x`. -/
private theorem CpsWP.extract_pure {α : Type} {P : α → Prop} {x : α}
    (h : CpsWP (A := α) (fun k => k x) P) : P x :=
  h P some x
    (fun _ hy heq => by
      cases heq
      exact hy)
    rfl

/-- Runs a `CpsWP` specification on a concrete continuation call to prove `post a`. -/
private theorem CpsWP.run {α A : Type} {m : (α → Option A) → Option A} {P : α → Prop}
    (hm : CpsWP m P) :
    ∀ {post : A → Prop} {k : α → Option A} {a : A},
      m k = some a → (∀ x, P x → k x = some a → post a) → post a :=
  fun h hk => hm _ _ _ hk h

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

/-- Binding a guarded `pure` satisfies `CpsWP` when the guard implies `P v`. -/
private theorem CpsWP.guard {α A : Type} {G : Prop} [Decidable G] {P : α → Prop} {v : α}
    (hv : G → P v) :
    CpsWP (A := A) (fun k => bind (if G then (Pure.pure v : Option α) else throw ()) k) P :=
  CpsWP.bind_opt fun _ hx => by
    obtain ⟨hg, rfl⟩ := ite_throw_eq_some hx
    exact hv hg

/-- Binding a dependent guarded `pure` satisfies `CpsWP` when the guard implies `P (v hg)`. -/
private theorem CpsWP.dguard {α A : Type} {G : Prop} [Decidable G] {P : α → Prop} {v : G → α}
    (hv : ∀ hg : G, P (v hg)) :
    CpsWP (A := A) (fun k => bind (if h : G then (Pure.pure (v h) : Option α) else throw ()) k) P :=
  CpsWP.bind_opt fun _ hx => by
    obtain ⟨hg, rfl⟩ := dite_throw_eq_some hx
    exact hv hg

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
  fun hg post _ a hk => hm post _ a fun x hx => hk _ (hg x hx)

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
        (∀ s m t, OGet s m → IGet s m t → GetP s t) →
        (∀ s m m' y s', OGet s m → ISet s m y m' → OSet s m' s' → SetP s y s') →
        CpsLens (fun s k => oGet s fun m => iGet s m k)
          (fun s y k => oGet s fun m => iSet s m y fun m' => oSet s m' k) GetP SetP :=
  fun hi hGet hSet =>
  ⟨fun s => (ho.getWP s).comp fun m hm => ((hi s).getWP m).weaken fun t ht => hGet s m t hm ht,
    fun s y =>
    (ho.getWP s).comp fun m hm =>
      ((hi s).setWP m y).comp fun m' hm' =>
        (ho.setWP s m').weaken fun s' hs' => hSet s m m' y s' hm hm' hs'⟩

/-- Invariant-preserving specialization of `CpsLens` where reading preserves `PS → PT` and
writing preserves `PS → PT → PS`. -/
private abbrev FitsLens {S T : Type} (PS : S → Prop) (PT : T → Prop)
    (getK : {A : Type} → S → (T → Option A) → Option A)
    (setK : {A : Type} → S → T → (S → Option A) → Option A) : Prop :=
  CpsLens getK setK (fun s t => PS s → PT t) (fun s y s' => PS s → PT y → PS s')

/-- Specializes a `FitsLens` read specification to a container `s` satisfying `PS s`. -/
private theorem FitsLens.getFits {S T : Type} {PS : S → Prop} {PT : T → Prop}
    {getK : {A : Type} → S → (T → Option A) → Option A}
    {setK : {A : Type} → S → T → (S → Option A) → Option A} (hl : FitsLens PS PT getK setK) :
    ∀ {A : Type} {s : S}, PS s → CpsWP (A := A) (getK s) PT := fun hs =>
  (hl.getWP _).weaken fun _ h => h hs

/-- Specializes a `FitsLens` write specification to a fitting container `s` and focus `y`. -/
private theorem FitsLens.setFits {S T : Type} {PS : S → Prop} {PT : T → Prop}
    {getK : {A : Type} → S → (T → Option A) → Option A}
    {setK : {A : Type} → S → T → (S → Option A) → Option A} (hl : FitsLens PS PT getK setK) :
    ∀ {A : Type} {s : S} {y : T}, PS s → PT y → CpsWP (A := A) (setK s y) PS := fun hs hy =>
  (hl.setWP _ _).weaken fun _ h => h hs hy

/-- Builds a `FitsLens` from total `get` and `set` functions that preserve `PS` and `PT`. -/
private theorem FitsLens.ofTotal {S T : Type} {PS : S → Prop} {PT : T → Prop} (get : S → T)
    (set : S → T → S) :
    (∀ s, PS s → PT (get s)) →
      (∀ s y, PS s → PT y → PS (set s y)) →
      FitsLens PS PT (fun s k => k (get s)) (fun s y k => k (set s y)) :=
  fun hget hset => ⟨fun s => CpsWP.pure (hget s), fun s y => CpsWP.pure (hset s y)⟩

/-- Composes an outer `FitsLens` with a state-dependent inner `FitsLens`. -/
private theorem FitsLens.compDep {S M T : Type} {PS : S → Prop} {PM : M → Prop}
    {oGet : {A : Type} → S → (M → Option A) → Option A}
    {oSet : {A : Type} → S → M → (S → Option A) → Option A} (ho : FitsLens PS PM oGet oSet) :
    ∀ {PT : T → Prop} {iGet : {A : Type} → S → M → (T → Option A) → Option A}
      {iSet : {A : Type} → S → M → T → (M → Option A) → Option A},
      (∀ s, FitsLens PM PT (iGet s) (iSet s)) →
        FitsLens PS PT (fun s k => oGet s fun m => iGet s m k)
          (fun s y k => oGet s fun m => iSet s m y fun m' => oSet s m' k) :=
  fun hi =>
  CpsLens.compDep ho hi (fun _ _ _ hm ht hs => ht (hm hs)) fun _ _ _ _y _s' hm hm' hs' hs hy =>
    hs' hs (hm' (hm hs) hy)

/-- Composes two state-independent `FitsLens` optics. -/
private theorem FitsLens.comp {S M T : Type} {PS : S → Prop} {PM : M → Prop}
    {oGet : {A : Type} → S → (M → Option A) → Option A}
    {oSet : {A : Type} → S → M → (S → Option A) → Option A} (ho : FitsLens PS PM oGet oSet) :
    ∀ {PT : T → Prop} {iGet : {A : Type} → M → (T → Option A) → Option A}
      {iSet : {A : Type} → M → T → (M → Option A) → Option A},
      FitsLens PM PT iGet iSet →
        FitsLens PS PT (fun s k => oGet s fun m => iGet m k)
          (fun s y k => oGet s fun m => iSet m y fun m' => oSet s m' k) :=
  fun hi => FitsLens.compDep ho fun _ => hi

/-! ## Operations -/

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
private theorem resolve_deref {width : Width} {scope : List Code} {c : Code} {exclusive : Bool}
    {level : Nat} :
    ∀ (ref : Var scope (Code.ref exclusive level c)) (target : Var scope c),
      (target.idx + level + 1 == scope.length) = true →
        ∀ (ss : StoreState scope),
          (Core.Place.deref (.var ref.idx)).resolve width ss.state =
            some ⟨scope.length - 1 - target.idx, []⟩ := by
  intro ref target located ss
  obtain ⟨hlt, hget⟩ := var_at_cells ref ss
  have hvar := resolve_var width ss.state hlt
  have hloc := beq_iff_eq.mp located
  simp only [Core.Place.resolve] at hvar ⊢
  simp only [hvar]
  rw [hget]
  show some (⟨level, []⟩ : Core.Path) = _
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

/-- Updating a field chain via `Fields.setK` satisfies `CpsWP` for matching Core's `State.set`
at `path.sel ++ fs.sel`. -/
private theorem Fields.setK_wp {c d : Code} (fs : Fields c d) (x : c.lean) :
    ∀ {A : Type} (y : d.lean),
      CpsWP (A := A) (fs.setK x y) fun z =>
        ∀ (st : State) (path : Core.Path),
          st.get path = some (c.val x) →
            st.set { path with sel := path.sel ++ fs.sel } (d.val y) = st.set path (c.val z) := by
  induction fs with
  | nil => exact fun _ => CpsWP.pure fun _ _ _ => by simp [sel]
  | cons base f ih =>
    intro _ y
    exact
      (CpsWP.of_elim (f.setK_val (base.get x) y)).comp fun w hw =>
        (ih w).weaken fun z hz st path hg => by
          rw [sel, ← List.append_assoc,
            State.set_snoc st { path with sel := path.sel ++ base.sel } f.idx, base.get_val x hg]
          simp only [Option.bind_some, hw, hz st path hg]

/-- A `LocatedFields`'s Core path equals its root variable's bottom-up level and its field
selector chain. -/
private theorem LocatedFields.path_eq {scope : List Code} {d : Code} (loc : LocatedFields scope d) :
    loc.path = ⟨scope.length - 1 - loc.base.idx, loc.fields.sel⟩ := by
  have hloc := loc.located
  simp only [Bool.and_eq_true, beq_iff_eq] at hloc
  have hlt := loc.base.idx_lt
  cases hp : loc.path
  simp only [hp] at hloc
  congr 1
  · omega
  · exact hloc.2.symm

/-- A chain of fields below a cell variable reads that cell's part at `loc.path`. -/
private theorem Fields.span_at {scope : List Code} {d : Code} (loc : LocatedFields scope d)
    (ss : StoreState scope) :
    ss.state.get loc.path = some (d.val (loc.fields.get (loc.base.get ss.store))) := by
  obtain ⟨hlt, hbase⟩ := var_at_cells loc.base ss
  have hlen : ss.state.cells.length = scope.length := by rw [ss.cellsEq, Store.length_cells]
  rw [hlen] at hbase
  rw [loc.path_eq]
  simpa using loc.fields.get_val (loc.base.get ss.store) hbase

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

/-- Updating a located field chain via `Fields.setK` satisfies `CpsWP` for updating the root
variable in any Core state matching `s`. -/
private theorem Fields.setK_span_wp {scope : List Code} {d : Code} (loc : LocatedFields scope d)
    (s : Store scope) :
    ∀ {A : Type} (y : d.lean),
      CpsWP (A := A) (loc.fields.setK (loc.base.get s) y) fun z =>
        ∀ st : State,
          st.cells = s.cells →
            st.set loc.path (d.val y) = some { st with cells := (loc.base.set s z).cells } := by
  intro _ y
  refine (loc.fields.setK_wp (loc.base.get s) y).weaken fun z hz st hc => ?_
  obtain ⟨_, hbase⟩ := var_at_cells loc.base ⟨s, st, hc⟩
  have hlen : st.cells.length = scope.length := by rw [hc, Store.length_cells]
  rw [hlen] at hbase
  rw [loc.path_eq]
  simpa [set_var_at loc.base ⟨s, st, hc⟩ z] using hz st ⟨scope.length - 1 - loc.base.idx, []⟩ hbase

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

/-- Resolving and reading an in-bounds array element extends `path` by `idx` and returns the
encoded element. -/
private theorem resolve_elem_at {width : Width} {scope : List Code} {c : Code} {n : Nat}
    (ss : StoreState scope) :
    ∀ {base : Core.Place} {i : Atom scope (Core.Scalar.code .usize)} {path : Core.Path}
      {arr : Arr c.lean n} {idx : Nat},
      base.resolve width ss.state = some path →
        ss.state.get path = some ((Code.arr c n).val arr) →
        i.den ss.store = idx →
        (hin : idx < n) →
          (Core.Place.index base i.erase).resolve width ss.state =
              some { path with sel := path.sel ++ [idx] } ∧
            ss.state.get { path with sel := path.sel ++ [idx] } = some (c.val (arr[idx]'hin)) := by
  intro base i path arr idx hres hgot hidx hin
  have hie : i.erase.evalScalar width ss.state.cells .usize = some idx := by
    rw [ss.cellsEq]
    simpa [hidx, Core.Scalar.nat] using i.evalScalar_erase width ss.store
  have hlen : arr.toList.length = n := Vector.length_toList
  have hg' : ss.state.get path = some (.agg (arr.toList.map c.val)) :=
    hgot.trans (congrArg some (arr_val arr))
  refine ⟨?_, ?_⟩
  · simp [Core.Place.resolve, hres, hie, hg', hlen, hin]
  · simp [State.get_snoc, hg', Core.Val.get, arr_getElem? arr idx hin]

/-- Resolving an in-bounds slice index extends the backing array path by `span.start + idx`. -/
private theorem resolve_span_idx {width : Width} {scope : List Code} {spec : SpanSpec}
    (sv : Var scope spec.code) (i : Atom scope (Core.Scalar.code .usize)) (ss : StoreState scope) :
    i.den ss.store < (sv.get ss.store).len →
      (Core.Place.index (.var sv.idx) i.erase).resolve width ss.state =
        some
          { spec.path with
            sel := spec.path.sel ++ [(sv.get ss.store).start + i.den ss.store] } := by
  intro hi
  obtain ⟨hr, hg⟩ := resolve_var_at width sv ss
  have hg' := hg.trans (congrArg some (span_val (sv.get ss.store)))
  have hie : i.erase.evalScalar width ss.state.cells .usize = some (i.den ss.store) := by
    rw [ss.cellsEq]
    simpa [Core.Scalar.nat] using i.evalScalar_erase width ss.store
  rw [Core.Place.resolve, hr, hie]
  simp [hg', hi]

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

/-- Core read specification for `Place.soundLens`: resolving and reading `p` in any Core state
matching `s` yields `p.path s`, `c.val val`, and `p.InBounds s`. This is proof-only evidence. -/
private structure PlaceGetSpec (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    (s : Store scope) (val : c.lean) : Prop where
  /-- Core resolves the erased place to `p.path s` -/
  resolved : ∀ st : State, st.cells = s.cells → p.erase.resolve width st = some (p.path s)
  /-- the Core state holds `c.val val` at `p.path s` -/
  got : ∀ st : State, st.cells = s.cells → st.get (p.path s) = some (c.val val)
  /-- every dynamic array or slice index in `p` is in bounds in `s` -/
  inBounds : p.InBounds s

/-- Core write specification for `Place.soundLens`: resolving and updating `p` in any Core state
matching `s` writes `s'.cells` and preserves every other cell. This is proof-only evidence. -/
private structure PlaceSetSpec (width : Width) {scope : List Code} {c : Code} (p : Place scope c)
    (s : Store scope) (y : c.lean) (s' : Store scope) : Prop where
  /-- Core resolves the erased place to `p.path s` -/
  resolved : ∀ st : State, st.cells = s.cells → p.erase.resolve width st = some (p.path s)
  /-- Core's update at `p.path s` yields `s'.cells` -/
  updated :
    ∀ st : State,
      st.cells = s.cells → st.set (p.path s) (c.val y) = some { st with cells := s'.cells }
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
        ∃ (_ : idx < sp.len) (hin : sp.start + idx < n), a' = a.set (sp.start + idx) y hin) := by
  refine ⟨fun a => ?_, fun a y => ?_⟩
  · simp only [Op.spanIdx]
    split
    · exact ((Elem.soundLens (sp.start + idx)).getWP a).weaken fun _ h => ⟨‹_›, h⟩
    · exact CpsWP.none
  · simp only [Op.spanSet]
    split
    · exact ((Elem.soundLens (sp.start + idx)).setWP a y).weaken fun _ h => ⟨‹_›, h⟩
    · exact CpsWP.none

/-- A located field chain forms a `CpsLens` from `Store scope` to its target value in Core. -/
private theorem LocatedFields.soundLens {scope : List Code} {d : Code}
    (loc : LocatedFields scope d) :
    CpsLens (fun s k => k (loc.fields.get (loc.base.get s)))
      (fun s y k => loc.fields.setK (loc.base.get s) y fun r => k (loc.base.set s r))
      (fun s a => a = loc.fields.get (loc.base.get s))
      (fun s y s' =>
        (∀ st : State,
            st.cells = s.cells → st.set loc.path (d.val y) = some { st with cells := s'.cells }) ∧
          ∀ j, j ≠ loc.base.idx → s'.cells[j]? = s.cells[j]?) :=
  ⟨fun _ => CpsWP.pure rfl, fun s y =>
    (Fields.setK_span_wp loc s y).map fun z hz => ⟨hz, fun _ hj => Var.set_frame loc.base s z hj⟩⟩

/-- Builds a `CpsLens` for a root-cell place (`Place.var` or `Place.deref`) targeting `target`. -/
private theorem Place.soundLens_root {width : Width} {scope : List Code} {c : Code}
    (p : Place scope c) (target : Var scope c) :
    (∀ s, p.path s = ⟨scope.length - 1 - target.idx, []⟩) →
      p.root = target.idx →
      (∀ s, p.InBounds s) →
      (∀ (s : Store scope) (st : State),
        st.cells = s.cells → p.erase.resolve width st = some (p.path s)) →
      CpsLens (fun s k => k (target.get s)) (fun s y k => k (target.set s y)) (PlaceGetSpec width p)
        (PlaceSetSpec width p) := by
  intro hpath hroot hib hres
  refine
    ⟨fun s =>
      CpsWP.pure
        ⟨hres s, fun st hc => by
          rw [hpath s]
          exact (resolve_var_at width target ⟨s, st, hc⟩).2, hib s⟩,
      fun s y =>
      CpsWP.pure
        ⟨hres s, fun st hc => by
          rw [hpath s]
          exact set_var_at target ⟨s, st, hc⟩ y, fun _ hi => by
          rw [hroot] at hi
          exact Var.set_frame target s y hi⟩⟩

/-- Every `Place` forms a `CpsLens` unifying `Place.getK` and `Place.setK` soundness across all
five place constructors. -/
private theorem Place.soundLens (width : Width) {scope : List Code} {c : Code} (p : Place scope c) :
    CpsLens p.getK p.setK (PlaceGetSpec width p) (PlaceSetSpec width p) := by
  induction p with
  | var _ v =>
    exact
      Place.soundLens_root _ v (fun _ => rfl) rfl (fun _ => trivial) fun s st hc =>
        (resolve_var_at width v ⟨s, st, hc⟩).1
  | deref _ ref target located =>
    exact
      Place.soundLens_root _ target (fun _ => rfl) rfl (fun _ => trivial) fun s st hc =>
        resolve_deref ref target located ⟨s, st, hc⟩
  | field base f
    ih =>
    refine
      ih.compDep (fun _ => f.soundLens) (fun s m t hm ht => ?_) fun s m m' y s' hm hm' hs' => ?_
    · subst ht
      exact
        ⟨fun st hc => by simp [Place.erase, Place.path, Core.Place.resolve, hm.resolved st hc],
          fun st hc => by simp [Place.path, State.get_snoc, hm.got st hc, f.get_val], hm.inBounds⟩
    · exact
        ⟨fun st hc => by simp [Place.erase, Place.path, Core.Place.resolve, hm.resolved st hc],
          fun st hc => by simp [Place.path, State.set_snoc, hm.got st hc, hm', hs'.updated st hc],
          hs'.frame⟩
  | elem base i
    ih =>
    refine
      ih.compDep (fun s => Elem.soundLens (i.den s)) (fun s arr v hm hv => ?_)
        fun s arr a' y s' hm ha' hs' => ?_
    · obtain ⟨hlt, rfl⟩ := hv
      refine
        ⟨fun st hc => (resolve_elem_at ⟨s, st, hc⟩ (hm.resolved st hc) (hm.got st hc) rfl hlt).1,
          fun st hc => (resolve_elem_at ⟨s, st, hc⟩ (hm.resolved st hc) (hm.got st hc) rfl hlt).2,
          ⟨hm.inBounds, hlt⟩⟩
    · obtain ⟨hlt, rfl⟩ := ha'
      refine
        ⟨fun st hc => (resolve_elem_at ⟨s, st, hc⟩ (hm.resolved st hc) (hm.got st hc) rfl hlt).1,
          fun st hc => by
          rw [Place.path, State.set_snoc, hm.got st hc, Option.bind_some, arr_val_set arr _ y hlt,
            Option.bind_some]
          exact hs'.updated st hc, hs'.frame⟩
  | span _ sv base fs located
    i =>
    let loc : LocatedFields scope (Code.arr _ _) := ⟨_, base, fs, _, located⟩
    refine
      loc.soundLens.compDep (fun s => Span.soundLens (sv.get s) (i.den s)) (fun s arr v hm hv => ?_)
        fun s arr a' y s' hm ha' hs' => ?_
    · subst hm
      obtain ⟨hi, hin, rfl⟩ := hv
      exact
        ⟨fun st hc => resolve_span_idx (spec := ⟨_, _, _⟩) sv i ⟨s, st, hc⟩ hi, fun st hc =>
          get_span_at loc ⟨s, st, hc⟩ ⟨_, hin⟩, ⟨hi, hin⟩⟩
    · subst hm
      obtain ⟨hi, hin, rfl⟩ := ha'
      have hsetarr :=
        arr_val_set (loc.fields.get (loc.base.get s)) ((sv.get s : Span).start + i.den s) y hin
      refine
        ⟨fun st hc => resolve_span_idx (spec := ⟨_, _, _⟩) sv i ⟨s, st, hc⟩ hi, fun st hc => by
          rw [Place.path, State.set_snoc, Fields.span_at loc ⟨s, st, hc⟩, Option.bind_some, hsetarr,
            Option.bind_some]
          exact hs'.1 st hc, hs'.2⟩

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
  simp only [span_val, Core.Val.slice.injEq] at heq
  cases h1 : sv.get upd.after
  cases h0 : sv.get upd.before
  rw [h1, h0] at heq
  cases heq.2.1
  cases heq.2.2
  rfl

/-- A place whose dynamic indices are in bounds in `upd.before` and whose index variables are
untouched by `upd` still resolves to `p.path upd.before` in any state matching `upd.after`. -/
private theorem Place.resolve_of_frame {width : Width} {scope : List Code} {c : Code}
    (p : Place scope c) (upd : SingleCellUpdate scope) :
    ∀ {st : State},
      st.cells = upd.after.cells →
        p.InBounds upd.before →
        (∀ j ∈ p.indexVars, j ≠ upd.root) →
        ∃ x1 : c.lean,
          p.erase.resolve width st = some (p.path upd.before) ∧
            st.get (p.path upd.before) = some (c.val x1) := by
  induction p with
  | var _ v =>
    intro st hc _ _
    exact ⟨v.get upd.after, resolve_var_at width v ⟨upd.after, st, hc⟩⟩
  | deref _ ref target located =>
    intro st hc _ _
    exact
      ⟨target.get upd.after, resolve_deref ref target located ⟨upd.after, st, hc⟩,
        (resolve_var_at width target ⟨upd.after, st, hc⟩).2⟩
  | field _ f ih =>
    intro st hc hb hdisj
    obtain ⟨x1, hr1, hg1⟩ := ih hc hb hdisj
    refine ⟨f.get x1, ?_, ?_⟩
    · simp [Place.erase, Place.path, Core.Place.resolve, hr1]
    · simp [Place.path, State.get_snoc, hg1, f.get_val]
  | elem _ i ih =>
    intro st hc hb hdisj
    simp only [Place.indexVars, List.mem_append, Option.mem_toList] at hdisj
    obtain ⟨_, hr1, hg1⟩ := ih hc hb.1 fun j hj => hdisj j (.inr hj)
    exact
      ⟨_,
        resolve_elem_at ⟨upd.after, st, hc⟩ hr1 hg1
          (atom_usize_eq_of_frame i upd fun v hv => hdisj v (.inl hv)) hb.2⟩
  | span _ sv base fs located i =>
    intro st hc hb hdisj
    simp only [Place.indexVars, List.mem_cons, Option.mem_toList] at hdisj
    have hsv := span_var_eq_of_frame (spec := ⟨_, _, _⟩) sv upd (hdisj sv.idx (.inl rfl))
    have hi := atom_usize_eq_of_frame i upd fun v hv => hdisj v (.inr hv)
    refine ⟨_, ?_, get_span_at ⟨_, base, fs, _, located⟩ ⟨upd.after, st, hc⟩ ⟨_, hb.2⟩⟩
    have hlt : i.den upd.after < (sv.get upd.after).len := by
      rw [hsv, hi]
      exact hb.1
    have hres := resolve_span_idx (width := width) (spec := ⟨_, _, _⟩) sv i ⟨upd.after, st, hc⟩ hlt
    simpa [Place.erase, Place.path, hsv, hi] using hres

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

/-- A `basicOk` argument list starting with a reference argument has a `basicOk` and static tail. -/
private theorem ok_ref {scope : List Code} {ps : List Param} {exclusive : Bool} {c : Code}
    {p : Place scope c} {rest : Args scope ps} :
    argsBasicOk (Args.ref exclusive p rest) = true → argsBasicOk rest = true ∧ rest.static = true :=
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
  · exact fun h =>
      let ⟨h1, h2⟩ := ok_tail_of_succ h
      ⟨h1, fun _ => h2⟩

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
    have e := p.resolve_static width hok.1 (pre := []) (by simpa using ss.cellsEq)
    have e' := p.resolve_static width hok.1 (pre := []) (by simpa using ss'.cellsEq)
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
    obtain ⟨_, hrq, _⟩ := q.resolve_of_frame upd hst1 hres.1.2 hidx
    exact
      ⟨⟨hrq, hres.1.2⟩,
        Resolves.move ⟨upd.before, st, hst⟩ ⟨upd.after, st1, hst1⟩ (static_of_lent hl0) hres.2⟩

/-- Reading call arguments via `Args.storeK` satisfies `CpsWP` for `Args.Pass` and `Args.Resolves`. -/
private theorem storeK_sound_wp (width : Width) {scope : List Code} {ps : List Param}
    (args : Args scope ps) (ss : StoreState scope) :
    ∀ {A : Type},
      CpsWP (A := A) (args.storeK ss.store) fun xs =>
        args.Pass ss.state ss.store xs ∧ args.Resolves width ss.state ss.store := by
  intro _
  induction args with
  | nil => exact CpsWP.pure ⟨trivial, trivial⟩
  | val _ _ ih => exact ih.map fun _ h => ⟨⟨rfl, h.1⟩, h.2⟩
  | ref _ p _ ih =>
    exact
      ((p.soundLens width).getWP ss.store).comp fun _ gOut =>
        ih.map fun _ sOut =>
          ⟨⟨gOut.got ss.state ss.cellsEq, sOut.1⟩,
            ⟨⟨gOut.resolved ss.state ss.cellsEq, gOut.inBounds⟩, sOut.2⟩⟩
  | span _ sv base fs located _
    ih =>
    have harr := Fields.span_at ⟨_, base, fs, _, located⟩ ss
    refine
      (CpsWP.bind_opt (P := fun x =>
            ∃ elems,
              ss.state.get _ = some (.agg elems) ∧
                (Code.slice _).val x =
                  .agg ((elems.drop (sv.get ss.store).start).take (sv.get ss.store).len))
            fun _ hx => ?_).comp
        fun _ hx => ih.map fun _ sOut => ⟨⟨hx, sOut.1⟩, sOut.2⟩
    obtain ⟨-, rfl⟩ := Op.sliceArr_eq_some.mp hx
    exact ⟨_, by rwa [arr_val] at harr, congrArg Val.agg (by simp [List.map_take, List.map_drop])⟩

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

/-- Core's `passArgs` on `args.coreVals` yields `xs.cells` whenever `st'` agrees with `st` on
reads. -/
private theorem passArgs {scope : List Code} {ps : List Param} (args : Args scope ps)
    (wf : Param.wf ps = true) :
    ∀ {st st' : State} {s : Store scope} {xs : Store (Param.codes ps)},
      args.Pass st s xs →
        (∀ path v, st.get path = some v → st'.get path = some v) →
        st'.passArgs (ps.map Param.ty) (args.coreVals s) = some xs.cells := by
  induction args with
  | nil => exact fun _ _ => rfl
  | val _ _ ih =>
    intro st st' s xs hpass hpres
    simp only [Param.wf, List.all_cons, Bool.and_eq_true, Param.byValueOk, Bool.not_eq_eq_eq_not,
      Bool.not_true] at wf
    simp [State.passArgs, State.passArg, Param.ty, coreVals, wf.1, ih wf.2 hpass.2 hpres, hpass.1,
      Param.cells_codes, Param.code]
  | ref _ _ _ ih =>
    intro st st' s xs hpass hpres
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    simp only [List.map_cons, State.passArgs, State.passArg, Param.ty, Core.Ty.isByRef, coreVals,
      hpres _ _ hpass.1, ih wf.2 hpass.2 hpres]
    rfl
  | span _excl _sv _base _fs _loc _rest
    ih =>
    intro st st' s xs hpass hpres
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    obtain ⟨_, hg, hval⟩ := hpass.1
    simp only [List.map_cons, State.passArgs, State.passArg, Param.ty, Core.Ty.isByRef, coreVals,
      span_val, hpres _ _ hg, ih wf.2 hpass.2 hpres, Param.cells_codes, Param.code, hval]

/-- Postcondition of `Args.writeK_sound_wp` for an updated caller store `s'`: every kept variable
retains its value and Core's `writeBack` under any cell prefix writes `s'.cells`. This is
proof-only evidence. -/
private structure WriteBackSpec {scope : List Code} {ps : List Param} (args : Args scope ps)
    (s0 s : Store scope) (st : State) (fs : Store (Param.finals ps)) (s' : Store scope) : Prop where
  /-- every variable kept by `args` retains its value -/
  frame : ∀ i, args.keeps i = true → s'.cells[i]? = s.cells[i]?
  /-- Core's `writeBack` under any prefix of cells writes `s'.cells` -/
  writeBack :
    ∀ (st' : State) (pre : List Val),
      st'.cells = pre ++ st.cells →
        st'.writeBack (ps.map Param.ty) (args.coreVals s0) fs.cells =
          some { st' with cells := pre ++ s'.cells }

/-- Skipping a non-exclusive head argument lifts `WriteBackSpec` from the tail to the full list. -/
private theorem writeBack_skip {scope : List Code} {p : Param} {ps : List Param}
    {args : Args scope (p :: ps)} {rest : Args scope ps} :
    ∀ {coreVal : Val} {s0 s s' : Store scope} {st : State} {fs : Store (Param.finals ps)}
      {fs' : Store (Param.finals (p :: ps))},
      args.coreVals s0 = coreVal :: rest.coreVals s0 →
        args.keeps = rest.keeps →
        fs'.cells = fs.cells →
        p.ty.isExclusive = false →
        WriteBackSpec rest s0 s st fs s' → WriteBackSpec args s0 s st fs' s' := by
  intro _cv _s0 _s _s' _st _fs _fs' hcv hk hf hne wb
  refine ⟨fun i hi => ?_, fun st' pre hst' => ?_⟩
  · rw [hk] at hi
    exact wb.frame i hi
  · simp only [hcv, List.map_cons, State.writeBack, hne, hf]
    exact wb.writeBack st' pre hst'

/-- A by-value parameter accepted by `Param.byValueOk` is not exclusive. -/
private theorem isExclusive_false_of_byValueOk {c : Code} (h : Param.byValueOk (.val c) = true) :
    c.ty.isExclusive = false := by
  cases hty : c.ty <;> simp_all [Param.byValueOk, Core.Ty.isByRef, Core.Ty.isExclusive]

/-- Advancing write-back past an exclusive reference argument leaves the tail `ok`, non-`borrow2`,
and resolving in the updated state. -/
private theorem writeK_ref_next (width : Width) {scope : List Code} {c : Code} {ps : List Param}
    (p : Place scope c) (rest : Args scope ps) :
    ∀ {s0 s1 : Store scope} {ss : StoreState scope},
      (Args.ref true p rest).ok = true →
        rest.Resolves width ss.state s0 →
        ((Args.ref true p rest).isBorrow2 = true → ss.store = s0) →
        (∀ i, i ≠ p.root → s1.cells[i]? = ss.store.cells[i]?) →
        rest.ok = true ∧
          rest.isBorrow2 = false ∧ rest.Resolves width { ss.state with cells := s1.cells } s0 := by
  intro s0 s1 ss hok hres hinit hframe
  by_cases hb : (Args.ref true p rest).isBorrow2 = true
  · have hb' := hb
    rw [isBorrow2_eq] at hb'
    have hc1 : rest.countExcl2 true false = true := (and_true_pair hb').2
    have hl1 : rest.lent = 1 :=
      (countExcl2_props (width := width) (s := s0) (st := ss.state) rest hc1).lentEq
    have hchk : rest.borrow2Check (some p.root) = true := by
      have hnb : argsBasicOk (Args.ref true p rest) = false := by
        rw [isBorrow2_eq, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hb
        simp [argsBasicOk, hb.1, lent, hl1]
      simp only [Args.ok] at hok
      change
        (argsBasicOk _ || ((Args.ref true p rest).isBorrow2 && rest.borrow2Check (some p.root))) =
          true at hok
      simp_all
    have hnb2 : rest.isBorrow2 = false :=
      Bool.eq_false_iff.mpr fun hb2 => by
        have hb2' := hb2
        rw [isBorrow2_eq] at hb2'
        have hl2 : rest.lent = 2 :=
          (countExcl2_props (width := width) (s := s0) (st := ss.state) (c1 := false) (c2 := false)
              rest (and_true_pair hb2').2).lentEq
        omega
    have hEq := hinit hb
    let upd : SingleCellUpdate scope :=
      ⟨p.root, s0, s1, fun j hj => by
        rw [← hEq]
        exact hframe j hj⟩
    have hst : ss.state.cells = upd.before.cells := by
      dsimp only [upd]
      rw [← hEq]
      exact ss.cellsEq
    exact ⟨by simp [Args.ok, hl1], hnb2, Resolves.move_after_setK upd hst rfl hc1 hchk hres⟩
  · have ⟨hr, hs⟩ := ok_ref (basicOk_of_ok_not_borrow2 _ hok (Bool.eq_false_iff.mpr hb))
    exact
      ⟨ok_of_basic hr, by simp [isBorrow2_eq, hs],
        Resolves.move ss ⟨s1, { ss.state with cells := s1.cells }, rfl⟩ hs hres⟩

/-- Combines an exclusive slice splice and root-variable write-back with the tail `WriteBackSpec`. -/
private theorem writeBack_span_cons {scope : List Code} {c root : Code} {ps : List Param} {e : Bool}
    {path : Core.Path} :
    ∀ {n : Nat} {sv : Var scope (Code.span e path c)} {base : Var scope root}
      {fs : Fields root (Code.arr c n)}
      {loc : ((base.idx + path.root + 1 == scope.length) && (fs.sel == path.sel)) = true}
      {rest : Args scope ps} {s0 s' : Store scope} {ss : StoreState scope}
      {ys : Store (Param.finals (Param.bySlice true c :: ps))} {a' : Arr c.lean n} {z : root.lean},
      Op.spanWrite (fs.get (base.get ss.store)) (sv.get s0) ys.1 = some a' →
        ss.state.set path ((Code.arr c n).val a') =
          some { ss.state with cells := (base.set ss.store z).cells } →
        WriteBackSpec rest s0 (base.set ss.store z)
          { ss.state with cells := (base.set ss.store z).cells } ys.2 s' →
        WriteBackSpec (Args.span true sv base fs loc rest) s0 ss.store ss.state ys s' := by
  intro n sv base fs loc rest s0 s' ss ys a' z ha' hz' wb
  have harr : ss.state.get path = some ((Code.arr c n).val (fs.get (base.get ss.store))) :=
    Fields.span_at ⟨root, base, fs, path, loc⟩ ss
  obtain ⟨hbounds, ha''⟩ := Op.splice_eq_some.mp ha'
  have h3 := hbounds.2.2
  refine ⟨fun i hi => ?_, fun st' pre hst' => ?_⟩
  · simp only [keeps, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
    exact (wb.frame i hi.2).trans (Var.set_frame base ss.store z (Ne.symm hi.1))
  · rw [show ys.cells = (Code.slice c).val ys.1 :: Store.cells (codes := Param.finals ps) ys.2 from
        rfl]
    have hlen : (ys.1.toList.map c.val).length = (sv.get s0).len := by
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
          (List.take (sv.get s0).start (List.map c.val (fs.get (base.get ss.store)).toList) ++
            List.map c.val ys.1.toList ++
            List.drop ((sv.get s0).start + (sv.get s0).len)
              (List.map c.val (fs.get (base.get ss.store)).toList)) =
        (Code.arr c n).val a' := by
      refine Eq.trans ?_ (congrArg (Code.arr c n).val ha'')
      change Val.agg _ = Val.agg (List.map c.val _)
      simp [List.map_take, List.map_drop]
      rfl
    rw [hagg, hz']
    simp only [Option.map_some]
    exact wb.writeBack { st' with cells := pre ++ (base.set ss.store z).cells } pre rfl

/-- Writing back exclusive call outputs via `Args.writeK` satisfies `CpsWP` for `WriteBackSpec`.
Handles single-borrow, static-place, and `borrow2` calls uniformly. -/
private theorem writeK_sound_wp {scope : List Code} (width : Width) {s0 : Store scope} :
    ∀ {ps : List Param} (args : Args scope ps),
      Param.wf ps = true →
        args.ok = true →
        ∀ (ss : StoreState scope),
          args.Resolves width ss.state s0 →
            (args.isBorrow2 = true → ss.store = s0) →
            ∀ {A : Type} (fs : Store (Param.finals ps)),
              CpsWP (A := A) (args.writeK s0 ss.store fs)
                (WriteBackSpec args s0 ss.store ss.state fs)
  | _, .nil, _, _, ss, _, _, _, _ =>
    CpsWP.pure
      ⟨fun _ _ => rfl, fun st' pre hst' => by
        show some st' = some { st' with cells := pre ++ ss.store.cells }
        rw [← ss.cellsEq, ← hst']⟩
  | _, .val a rest, wf, hok, ss, hres, hinit, _, fs => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    exact
      (writeK_sound_wp width rest wf.2 hok ss hres hinit fs).weaken fun _ =>
        writeBack_skip rfl rfl rfl (isExclusive_false_of_byValueOk wf.1)
  | _, .span false sv base fs loc rest, wf, hok, ss, hres, hinit, _, ys => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    exact
      (writeK_sound_wp width rest wf.2 hok ss hres hinit ys).weaken fun _ =>
        writeBack_skip rfl rfl rfl rfl
  | _, .span true sv base fs loc rest, wf, hok, ss, hres, _, _, ys => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    have hnb : (Args.span true sv base fs loc rest).isBorrow2 = false := by
      simp [isBorrow2_eq, countExcl2]
    have ⟨hr, hs⟩ := ok_span (basicOk_of_ok_not_borrow2 _ hok hnb)
    refine
      (CpsWP.bind_opt (P := fun a' =>
            Op.spanWrite (fs.get (base.get ss.store)) (sv.get s0) ys.1 = some a') fun _ h => h).comp
        fun a' ha' =>
        (Fields.setK_span_wp ⟨_, base, fs, _, loc⟩ ss.store a').comp fun z hz' =>
          (writeK_sound_wp width rest wf.2 (ok_of_basic hr)
                ⟨base.set ss.store z, { ss.state with cells := (base.set ss.store z).cells }, rfl⟩
                (Resolves.move ss
                  ⟨base.set ss.store z, { ss.state with cells := (base.set ss.store z).cells }, rfl⟩
                  (hs rfl) hres)
                (fun hb => by simp [isBorrow2_eq, hs rfl] at hb) ys.2).weaken
            fun _ wb => writeBack_span_cons ha' (hz' ss.state ss.cellsEq) wb
  | _, .ref false p rest, wf, hok, ss, hres, _, _, ys => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    have ⟨hr, hs⟩ := ok_ref (basicOk_of_ok_not_borrow2 _ hok (by simp [isBorrow2_eq, countExcl2]))
    exact
      (writeK_sound_wp width rest wf.2 (ok_of_basic hr) ss hres.2
            (fun hb => by simp [isBorrow2_eq, hs] at hb) ys).weaken
        fun _ => writeBack_skip rfl rfl rfl rfl
  | _, .ref (c := c) (ps := ps) true p rest, wf, hok, ss, hres, hinit, _, fs => by
    simp only [Param.wf, List.all_cons, Bool.and_eq_true] at wf
    refine ((p.soundLens width).setWP ss.store fs.1).comp fun s1 sOut => ?_
    obtain ⟨hok', hnb2, hres''⟩ := writeK_ref_next width p rest hok hres.2 hinit sOut.frame
    have hset := sOut.updated ss.state ss.cellsEq
    rw [Option.some.inj ((sOut.resolved ss.state ss.cellsEq).symm.trans hres.1.1)] at hset
    refine
      (writeK_sound_wp width rest wf.2 hok' ⟨s1, { ss.state with cells := s1.cells }, rfl⟩ hres''
            (fun hb => by
              rw [hnb2] at hb
              cases hb)
            fs.2).weaken
        fun s' wb => ⟨fun i hi => ?_, fun st' pre hst' => ?_⟩
    · simp only [keeps, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
      rw [wb.frame i hi.2, sOut.frame i (Ne.symm hi.1)]
    · rw [show fs.cells = c.val fs.1 :: Store.cells (codes := Param.finals ps) fs.2 from rfl]
      simp only [List.map_cons, Param.ty, coreVals, State.writeBack, Core.Ty.isExclusive, ite_true,
        State.writeArg, State.set_pre hst' (State.root_lt_of_set hset), hset, Option.map_some]
      exact wb.writeBack { st' with cells := pre ++ s1.cells } pre rfl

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
  | _, .span _excl _sv _base _fs _loc rest, n, hok, h =>
    Resolves.borrows ss (args := rest) n
      (hok.elim (fun h => .inl ⟨h.1, (ok_span h.2).1⟩) fun h => .inr (by simpa [static] using h)) h
  | _, .ref _ p rest, n, hok, hres => by
    refine
      .cons (fun st' more hn hc => ?_)
        (Resolves.borrows ss (n + 1)
          (hok.elim (fun h => .inr (ok_ref h.2).2) fun h => .inr (by simp_all [static_ref])) hres.2)
    by_cases hp : p.static = true
    · have e := p.resolve_static width hp (pre := []) (by simpa using ss.cellsEq)
      rw [List.length_nil, shiftPlace_zero] at e
      rw [← hn, p.resolve_static width hp hc, ← e, hres.1.1]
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

/-- Evaluating `borrow2Lets` borrows both disjoint places as a pair, unpacks both references, runs
`body`, and pops all three temporary cells. -/
private theorem eval_borrow2Lets (ctx : Ctx) (spec : Borrow2Spec) {st : State} {cells : List Val} :
    st.cells = cells →
      spec.p1.resolve ctx.width st = some spec.path1 →
      spec.p2.resolve ctx.width st = some spec.path2 →
      spec.path1.disjoint spec.path2 = true →
      ∀ {body : Core.Exp} {cells' : List Val} {val : Val} {world : World},
        (∀ st' : State,
            st'.cells =
                [.ref spec.path2, .ref spec.path1, .agg [.ref spec.path1, .ref spec.path2]] ++
                  cells →
              st'.world = st.world →
              body.eval ctx st' =
                some
                  ⟨.normal val,
                    ⟨[.ref spec.path2, .ref spec.path1, .agg [.ref spec.path1, .ref spec.path2]] ++
                        cells',
                      world, st'.steps + 1⟩⟩) →
          ∃ steps,
            (borrow2Lets [(true, spec.ty1, spec.p1), (true, spec.ty2, spec.p2)] body).eval ctx st =
              some ⟨.normal val, ⟨cells', world, steps⟩⟩ := by
  intro hcells hres1 hres2 hdisj body cells' val world heval
  let st1 := st.tick.tick.push (.agg [.ref spec.path1, .ref spec.path2])
  let st2 := st1.tick.tick.push (.ref spec.path1)
  let st3 := st2.tick.tick.push (.ref spec.path2)
  have hb := heval st3 (by simp [st3, st2, st1, State.push, State.tick, hcells]) rfl
  have hr1' :=
    (resolve_cells ctx.width (show st.tick.cells = st.cells from rfl) spec.p1).trans hres1
  have hr2' :=
    (resolve_cells ctx.width (show st.tick.cells = st.cells from rfl) spec.p2).trans hres2
  have h1 :
    Core.Place.resolve ctx.width st1.tick (.field (.var 0) 0) = some ⟨cells.length, [0]⟩ ∧
      st1.tick.get ⟨cells.length, [0]⟩ = some (.ref spec.path1) := by
    simp [Core.Place.resolve, State.get, State.cellAt, st1, State.push, State.tick, hcells,
      Core.Val.get]
  have h2 :
    Core.Place.resolve ctx.width st2.tick (.field (.var 1) 1) = some ⟨cells.length, [1]⟩ ∧
      st2.tick.get ⟨cells.length, [1]⟩ = some (.ref spec.path2) := by
    simp [Core.Place.resolve, State.get, State.cellAt, st2, st1, State.push, State.tick, hcells,
      show cells.length < cells.length + 1 + 1 by omega, Core.Val.get]
  refine ⟨st3.steps + 1, ?_⟩
  simp only [borrow2Lets, Core.Exp.eval, hr1', hr2', hdisj, ite_true, Outcome.value]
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

/-- Erased call evaluation for the `borrow2` case. -/
private theorem eval_erase_borrow2 {scope : List Code} {ps : List Param} (target : CallTarget ps)
    (args : Args scope ps) (inner : InnerCallEval target args) :
    args.isBorrow2 = true →
      args.disjointOk inner.ss.store = true →
      args.Resolves target.ctx.width inner.ss.state inner.ss.store →
      ∃ steps,
        (args.erase (.call target.callee target.sig)).eval target.ctx inner.ss.state =
          some ⟨.normal inner.result.result, ⟨inner.store'.cells, inner.result.world, steps⟩⟩ := by
  intro hisB2 hdisj hres
  have hb' := hisB2
  rw [isBorrow2_eq] at hb'
  have hc2 : args.countExcl2 false false = true := (and_true_pair hb').2
  have cOut :=
    countExcl2_props (width := target.ctx.width) (s := inner.ss.store) (st := inner.ss.state) args
      hc2
  have hlen2 : (args.refPaths inner.ss.store).length = 2 :=
    (refPaths_length args inner.ss.store).trans cOut.refsEq
  have hfor' := cOut.borrowsResolve hres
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
    eval_borrow2Lets target.ctx ⟨ty1, ty2, p1, p2, path1, path2⟩ inner.ss.cellsEq hr1 hr2
      (by simpa [disjointOk, hbp] using hdisj) fun st' hc hw' => inner.stepEq _ _ st' hat hc hw'
  refine ⟨steps, ?_⟩
  simp only [erase, hisB2, ite_true, hbor]
  exact he

/-- Erased call evaluation for the non-`borrow2` case. -/
private theorem eval_erase_borrows {scope : List Code} {ps : List Param} (target : CallTarget ps)
    (args : Args scope ps) (inner : InnerCallEval target args) :
    args.ok = true →
      args.isBorrow2 = false →
      args.Resolves target.ctx.width inner.ss.state inner.ss.store →
      ∃ steps,
        (args.erase (.call target.callee target.sig)).eval target.ctx inner.ss.state =
          some ⟨.normal inner.result.result, ⟨inner.store'.cells, inner.result.world, steps⟩⟩ := by
  intro hok hnb hres
  have hat :=
    atoms_eval target.ctx.width inner.ss.store ((args.refPaths inner.ss.store).map Val.ref).reverse
      args fun i h => by
      rw [List.getElem?_reverse
          (by
            simp only [List.length_map]
            omega)]
      simp only [List.length_map, List.getElem?_map,
        show
            (args.refPaths inner.ss.store).length - 1 -
                ((args.refPaths inner.ss.store).length - 1 - i) =
              i
            by omega,
        List.getElem?_eq_getElem h]
      rfl
  simp only [List.length_reverse, List.length_map, refPaths_length] at hat
  obtain ⟨steps, he⟩ :=
    eval_borrowLets target.ctx args.borrows (args.refPaths inner.ss.store) [] inner.ss.state
      (Resolves.borrows inner.ss 0 (.inl ⟨rfl, basicOk_of_ok_not_borrow2 args hok hnb⟩) hres)
      (by simp [inner.ss.cellsEq]) fun st' hc hw' => by
      simp only [List.append_nil] at hc ⊢
      exact
        inner.stepEq ((args.refPaths inner.ss.store).map Val.ref).reverse args.refs st' hat hc hw'
  exact ⟨steps, by simpa [erase, hnb] using he⟩

/-- Reading call arguments via `Args.storeK` satisfies `CpsWP`, yielding a `CpsWP` for `Args.writeK`
that evaluates the erased call expression to the Core call result and updated caller store. -/
private theorem eval_erase_wp {scope : List Code} {ps : List Param} (target : CallTarget ps)
    (args : Args scope ps) (ss : StoreState scope) :
    args.ok = true →
      (args.isBorrow2 = true → args.disjointOk ss.store = true) →
      ∀ {A : Type},
        CpsWP (A := A) (args.storeK ss.store) fun xs =>
          ∀ (r : Core.CallResult) (fs : Store (Param.finals ps)),
            target.ctx.call target.callee target.sig xs.cells ss.state.world = some r →
              r.finals = fs.cells →
              ∀ {B : Type},
                CpsWP (A := B) (args.writeK ss.store ss.store fs) fun s' =>
                  (∀ i, args.keeps i = true → s'.cells[i]? = ss.store.cells[i]?) ∧
                    ∃ steps,
                      (args.erase (.call target.callee target.sig)).eval target.ctx ss.state =
                        some ⟨.normal r.result, ⟨s'.cells, r.world, steps⟩⟩ := by
  intro hok hdisj _
  refine (storeK_sound_wp target.ctx.width args ss).weaken fun xs ⟨hpass, hres⟩ => ?_
  intro r fs hr hfs _
  refine
    (writeK_sound_wp target.ctx.width args target.paramsWf hok ss hres (fun _ => rfl) fs).weaken
      fun s' wb => ⟨wb.frame, ?_⟩
  let inner : InnerCallEval target args :=
    ⟨ss, r, s', fun preCells _ st' hat hc hw' => by
      have hc' : st'.cells = preCells ++ ss.state.cells := by rw [hc, ss.cellsEq]
      have hp :=
        passArgs args target.paramsWf hpass fun _ _ hv =>
          (State.get_pre hc' (State.root_lt_of_get hv)).trans hv
      simp only [Core.Exp.eval, hc, hat, target.sigParams, hp, hw', hr, hfs, wb.writeBack st' _ hc',
        Option.map_some, Core.Outcome.value]⟩
  by_cases hb : args.isBorrow2 = true
  · exact eval_erase_borrow2 target args inner hb (hdisj hb) hres
  · exact eval_erase_borrows target args inner hok (Bool.eq_false_iff.mpr hb) hres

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

/-- `afterLoop` on `none` invokes `next`. -/
private theorem afterLoop_none {result : Code} {A : Type} (returns : Bool)
    (ret : result.lean → Option A) (next : Option A) : afterLoop returns none ret next = next := by
  cases returns <;> rfl

/-- `afterLoop` on `some v` with `returns = true` invokes `ret` on the cast return value. -/
private theorem afterLoop_true {result : Code} {A : Type} {returns : Bool} (hret : returns = true)
    (v : (retCode returns result).lean) :
    ∀ (ret : result.lean → Option A) (next : Option A),
      afterLoop returns (some v) ret next = ret (cast (by simp [retCode, hret]) v) := by
  subst hret
  intro _ _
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

/-- Replaces the store of a `Ran` while keeping its continuations and answer. -/
private abbrev Ran.withStore (run : Ran) (s : Store run.scope) : Ran :=
  { run with store := s }

/-- Replaces the `next` continuation of a `Ran` while preserving its abrupt branches. -/
private abbrev Ran.withNext (run : Ran) {d : Code}
    (next : Store run.scope → World → d.lean → Option run.answerTy) : Ran :=
  ⟨run.result, run.scope, d, run.answerTy, run.store, run.kont.withNext next, run.answer⟩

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

/-- An abrupt outcome reaching `run.withNext next` reaches `run` directly because `ret`, `brk`, and
`cont` are unchanged by `withNext`. -/
private theorem Ran.Reaches.abrupt {run : Ran} {d : Code}
    {next : Store run.scope → World → d.lean → Option run.answerTy} {keeps : Nat → Bool}
    {out : Outcome} :
    (run.withNext next).Reaches keeps out →
      (∀ v, out.signal ≠ .normal v) → run.Reaches keeps out := by
  intro reach abrupt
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

/-- Builds the ticked `SoundRun` with a replacement normal continuation `next`. -/
private abbrev SoundRun.stepNext {env : SoundEnv} {c d : Code} (sr : SoundRun env d)
    (next : Store env.scope → World → c.lean → Option sr.answerTy) : SoundRun env c :=
  ⟨sr.answerTy, sr.store, sr.kont.withNext next, sr.answer, sr.state.tick, sr.cellsEq⟩

/-- Soundness statement for a typed term `t` in `env`. -/
private def SoundAt (env : SoundEnv) {c : Code} (t : Exp env.callees env.result env.scope c) :
    Prop :=
  t.ok = true →
    ∀ (run : SoundRun env c),
      t.den env.setting.ctx run.store run.state.world run.kont = some run.answer →
        ∃ out, EvalSoundOut env.setting.ctx t.erase t.fx t.keeps run.toRan run.state out

/-- Closes a pure value-producing simulation step from a `CpsWP` witness showing that every
produced value evaluates to `.value (c.val x) run.state.tick` in Core. -/
private theorem SimStep.ofWP {env : SoundEnv} {c : Code} {ce : Core.Exp} (run : SoundRun env c) :
    ∀ {m : (c.lean → Option run.answerTy) → Option run.answerTy},
      CpsWP m
          (fun x => ce.eval env.setting.ctx run.state = some (.value (c.val x) run.state.tick)) →
        m (run.kont.next run.store run.state.world) = some run.answer →
        ∃ out, EvalSoundOut env.setting.ctx ce false (fun _ => true) run.toRan run.state out := by
  intro _ hwp hm
  obtain ⟨x, hev, hk⟩ := hwp.elim hm
  exact ⟨_, hev, fun _ => rfl, run.store, run.cellsEq, fun _ _ => rfl, x, rfl, hk⟩

/-- Closes a pure value-producing simulation step from a `CpsWP` witness whose postcondition
equates an `Option Core.Val` step to `some (c.val x)`. -/
private theorem SimStep.ofMapWP {env : SoundEnv} {c : Code} {ce : Core.Exp} (run : SoundRun env c) :
    ∀ {m : (c.lean → Option run.answerTy) → Option run.answerTy} {r : Option Core.Val},
      CpsWP m (fun x => r = some (c.val x)) →
        ce.eval env.setting.ctx run.state = r.map (fun v => Outcome.value v run.state.tick) →
        m (run.kont.next run.store run.state.world) = some run.answer →
        ∃ out, EvalSoundOut env.setting.ctx ce false (fun _ => true) run.toRan run.state out := by
  intro _ _ hwp heval hm
  refine SimStep.ofWP run (hwp.weaken fun x hx => ?_) hm
  rw [heval, hx]
  rfl

/-- Closes a single pure value step from a Core evaluation equality and continuation match. -/
private theorem SimStep.pureVal {env : SoundEnv} {c : Code} {ce : Core.Exp} (run : SoundRun env c)
    (val : c.lean) :
    ce.eval env.setting.ctx run.state = some (.value (c.val val) run.state.tick) →
      run.kont.next run.store run.state.world val = some run.answer →
      ∃ out, EvalSoundOut env.setting.ctx ce false (fun _ => true) run.toRan run.state out :=
  fun hev hk => SimStep.ofWP run (CpsWP.pure hev) hk

/-- Normal-completion state reached after evaluating a first subexpression `e1` in `SimStep.seq`.
This is a mix: `store`, `state`, and `val` are data and the remaining fields are evidence. -/
private structure NormalStage {env : SoundEnv} {c d : Code}
    (e1 : Exp env.callees env.result env.scope c) (run : SoundRun env d)
    (next : Store env.scope → World → c.lean → Option run.answerTy) where
  /-- the typed store after `e1` -/
  store : Store env.scope
  /-- the Core state after `e1` -/
  state : State
  /-- the Lean value produced by `e1` -/
  val : c.lean
  /-- `state` holds `store.cells` -/
  cellsEq : state.cells = store.cells
  /-- variables kept by `e1` are unchanged from `run.store` -/
  frame : ∀ i, e1.keeps i = true → store.cells[i]? = run.store.cells[i]?
  /-- Core evaluation of `e1.erase` yielded `val` and `state` -/
  evalEq : e1.erase.eval env.setting.ctx run.state.tick = some ⟨.normal (c.val val), state⟩
  /-- pure `e1` preserves the world -/
  worldEq : e1.fx = false → state.world = run.state.world
  /-- the continuation succeeds on `(store, state.world, val)` -/
  kontEq : next store state.world val = some run.answer

/-- Sequences a first subexpression `e1` under `next` on `run.state.tick`, closing all abrupt
outcomes uniformly and delegating normal completion to `onNormal`. -/
private theorem SimStep.seq {env : SoundEnv} {c d : Code}
    {e1 : Exp env.callees env.result env.scope c} {ce : Core.Exp} {hasFx : Bool}
    {keeps : Nat → Bool} :
    ∀ (run : SoundRun env d) (next : Store env.scope → World → c.lean → Option run.answerTy),
      (∃ out1,
          EvalSoundOut env.setting.ctx e1.erase e1.fx e1.keeps (run.toRan.withNext next)
            run.state.tick out1) →
        (∀ (sig : Signal) (st1 : State),
          (∀ v, sig ≠ .normal v) →
            e1.erase.eval env.setting.ctx run.state.tick = some ⟨sig, st1⟩ →
            ce.eval env.setting.ctx run.state = some ⟨sig, st1⟩) →
        (hasFx = false → e1.fx = false) →
        (∀ i, keeps i = true → e1.keeps i = true) →
        (NormalStage e1 run next →
          ∃ out, EvalSoundOut env.setting.ctx ce hasFx keeps run.toRan run.state out) →
        ∃ out, EvalSoundOut env.setting.ctx ce hasFx keeps run.toRan run.state out := by
  intro run next ⟨out1, ev1⟩ hAbrupt hFx hKeeps onNormal
  rcases out1 with ⟨sig, st1⟩
  cases sig with
  | normal _ =>
    obtain ⟨s1, r1⟩ := ev1.reaches
    obtain ⟨x, rfl, hk⟩ := r1.takes
    exact onNormal ⟨s1, st1, x, r1.cellsEq, r1.frame, ev1.evalEq, ev1.worldEq, hk⟩
  | ret _
  | brk
  | cont =>
    exact
      ⟨_, hAbrupt _ st1 (by simp) ev1.evalEq, fun hf => ev1.worldEq (hFx hf),
        (ev1.reaches.abrupt (next := next) (by simp)).mono hKeeps⟩

/-- Unifies call soundness across pure (`Exp.call`) and effectful (`Exp.callFx`) calls via
`Args.eval_erase_wp`. -/
private theorem SimStep.call {env : SoundEnv} {ps : List Param} {c : Code}
    (target : Args.CallTarget ps) (args : Args env.scope ps) (run : SoundRun env c) :
    ∀ {hasFx : Bool} {callTy : Type} {callOpt : Store (Param.codes ps) → Option callTy}
      {toResult : callTy → c.lean} {toFinals : callTy → Store (Param.finals ps)}
      {toWorld : callTy → World},
      target.ctx = env.setting.ctx →
        args.ok = true →
        (args.isBorrow2 = true → args.disjointOk run.store = true) →
        (∀ xs r,
          callOpt xs = some r →
            target.ctx.call target.callee target.sig xs.cells run.state.world =
                some ⟨c.val (toResult r), (toFinals r).cells, toWorld r⟩ ∧
              (hasFx = false → toWorld r = run.state.world)) →
        args.storeK run.store
            (fun xs =>
              bind (callOpt xs) fun r =>
                args.writeK run.store run.store (toFinals r) fun s' =>
                  run.kont.next s' (toWorld r) (toResult r)) =
          some run.answer →
        ∃ out,
          EvalSoundOut env.setting.ctx (args.erase (.call target.callee target.sig)) hasFx
            args.keeps run.toRan run.state out := by
  intro hasFx _ callOpt toResult toFinals toWorld hctx hok hdisj hcall h
  obtain ⟨xs, hafter, hk1⟩ := (args.eval_erase_wp target run.ss hok hdisj).elim h
  obtain ⟨r, hr, hw⟩ := Option.bind_eq_some_iff.mp hk1
  obtain ⟨hm, hworld⟩ := hcall xs r hr
  obtain ⟨s', hres, hk2⟩ := (hafter _ (toFinals r) hm rfl).elim hw
  obtain ⟨steps, heval⟩ := hres.2
  rw [hctx] at heval
  exact ⟨_, heval, hworld, s', rfl, hres.1, toResult r, rfl, hk2⟩

/-- Soundness of `Exp.sliceOf`. -/
private theorem sound_sliceOf (env : SoundEnv) {elem : Code} {len : Nat} {path : Core.Path}
    (exclusive : Bool) (base : Place env.scope (Code.arr elem len)) :
    ∀ (located : (base.static && base.staticPath == path) = true)
      (lo hi : Atom env.scope (Core.Scalar.code .usize)),
      SoundAt env (.sliceOf exclusive base located lo hi) := by
  intro located lo hi _ run h
  obtain ⟨x, gOut, hspan⟩ := ((base.soundLens env.setting.ctx.width).getWP run.store).elim h
  obtain ⟨hs1, hs2⟩ := and_true_pair located
  have hs := base.resolve_static env.setting.ctx.width hs1 (pre := []) (by simpa using run.cellsEq)
  simp only [List.length_nil, shiftPlace_zero, beq_iff_eq.mp hs2] at hs
  have hr := gOut.resolved run.state run.cellsEq
  have hg := gOut.got run.state run.cellsEq
  have hpath : base.path run.store = path := Option.some.inj (hr.symm.trans hs)
  rw [hpath] at hr hg
  rw [arr_val] at hg
  have hlen : (Vector.toList x).length = len := Vector.length_toList
  simp only [Op.span] at hspan
  exact
    SimStep.ofWP run
      (CpsWP.guard fun hle => by
        simp only [Exp.erase, Core.Exp.eval, hr, run.cellsEq, Atom.evalScalar_erase, hg,
          Core.Scalar.nat, List.length_map, hlen, hle, and_self, ite_true]
        rfl)
      hspan

/-- Soundness of `Exp.subspan`. -/
private theorem sound_subspan (env : SoundEnv) {spec : SpanSpec} (exclusive : Bool)
    (sv : Var env.scope spec.code) (lo hi : Atom env.scope (Core.Scalar.code .usize)) :
    SoundAt env (.subspan exclusive sv lo hi) := by
  intro _ run h
  obtain ⟨hlt, hg⟩ := var_at_cells sv run.ss
  dsimp only [SoundRun.ss] at hg
  rw [span_val, run.cellsEq] at hg
  simp only [Exp.den, Op.subspan] at h
  exact
    SimStep.ofWP run
      (CpsWP.guard fun hle => by
        simp only [Exp.erase, Core.Exp.eval, resolve_var _ run.state hlt, run.cellsEq,
          Atom.evalScalar_erase, hg, Core.Scalar.nat, hle, and_self, ite_true]
        rfl)
      h

/-- Soundness of `Exp.call`. -/
private theorem sound_call (env : SoundEnv) (g : Callee) (mem : g ∈ env.callees)
    (args : Args env.scope g.params) : SoundAt env (.call g mem args) := by
  intro hok run h
  unfold Exp.den Args.withDisjoint at h
  obtain ⟨hdisj, h⟩ := bool_guard_some h
  exact
    SimStep.call ⟨env.setting.ctx, .fn g.sym, g.sig, rfl, g.paramsWf⟩ args run rfl hok hdisj
      (fun xs out hout =>
        ⟨by
          simpa [Core.Ctx.call, outRead, List.nil_append] using
            Fun.apply_agree xs (env.setting.agree.of_mem mem) hout run.state.world,
          fun _ => rfl⟩)
      h

/-- Soundness of `Exp.callFx`. -/
private theorem sound_callFx (env : SoundEnv) (g : FxCallee) (args : Args env.scope g.params) :
    SoundAt env (.callFx g args) := by
  intro hok run h
  unfold Exp.den Args.withDisjoint at h
  obtain ⟨hdisj, h⟩ := bool_guard_some h
  exact
    SimStep.call ⟨env.setting.ctx, g.callee, g.sig, g.sigParams, g.paramsWf⟩ args run rfl hok hdisj
      (fun _ _ hr => ⟨Effect.call_some hr, nofun⟩) h

/-- Soundness of `Exp.letIn`. -/
private theorem sound_letIn (env : SoundEnv) {c d : Code} (name : Option String) :
    ∀ {bound : Exp env.callees env.result env.scope c}
      {body : Exp env.callees env.result (c :: env.scope) d},
      SoundAt env bound →
        SoundAt { env with scope := c :: env.scope } body →
        SoundAt env (.letIn name bound body) := by
  intro bound body hbound hbody hok run h
  obtain ⟨hok1, hok2⟩ := and_true_pair hok
  refine
    SimStep.seq run
      (fun s' w' x => bindName name x fun v => body.den env.setting.ctx (v, s') w' run.kont.under)
      (hbound hok1 (run.stepNext _) h)
      (fun sig _ hab he => by
        cases sig <;>
          first
          | exact absurd rfl (hab _)
          | simp only [Exp.erase, Core.Exp.eval, he])
      (fun hf => (or_false_pair hf).1) (fun _ hi => (and_true_pair hi).1) fun stg => ?_
  have hk := stg.kontEq
  rw [bindName_eq] at hk
  obtain ⟨out2, ev2⟩ :=
    hbody hok2
      ⟨run.answerTy, (stg.val, stg.store), run.kont.under, run.answer,
        stg.state.push (c.val stg.val), by simp only [State.push, stg.cellsEq, Store.cells]⟩
      hk
  refine
    ⟨out2.pop, by simp only [Exp.erase, Core.Exp.eval, stg.evalEq, ev2.evalEq, Option.map_some],
      fun hf => (ev2.worldEq (or_false_pair hf).2).trans (stg.worldEq (or_false_pair hf).1),
      (ev2.reaches.pop (run := run.toRan.withStore stg.store) (x := stg.val)).from stg.frame⟩

/-- Soundness of `Exp.assign`. -/
private theorem sound_assign (env : SoundEnv) {c : Code} (p : Place env.scope c) :
    ∀ {rhs : Exp env.callees env.result env.scope c},
      SoundAt env rhs → SoundAt env (.assign p rhs) := by
  intro rhs hrhs hok run h
  refine
    SimStep.seq run (fun s' w' x => p.setK s' x fun s'' => run.kont.next s'' w' ())
      (hrhs hok (run.stepNext _) h)
      (fun sig _ hab he => by
        cases sig <;>
          first
          | exact absurd rfl (hab _)
          | simp only [Exp.erase, Core.Exp.eval, he])
      id (fun _ hi => (and_true_pair hi).2) fun stg => ?_
  obtain ⟨s2, sOut, hk2⟩ :=
    ((p.soundLens env.setting.ctx.width).setWP stg.store stg.val).elim stg.kontEq
  refine
    ⟨.value .unit { stg.state with cells := s2.cells }, by
      simp only [Exp.erase, Core.Exp.eval, stg.evalEq, sOut.resolved stg.state stg.cellsEq,
        sOut.updated stg.state stg.cellsEq, Option.map_some, Outcome.value],
      stg.worldEq, s2, rfl, fun i hi => ?_, (), rfl, hk2⟩
  obtain ⟨hpi, hri⟩ := and_true_pair hi
  rw [sOut.frame i (Ne.symm (bne_iff_ne.mp hpi)), stg.frame i hri]

/-- Soundness of `Exp.seq`. -/
private theorem sound_seq (env : SoundEnv) {c d : Code} :
    ∀ {first : Exp env.callees env.result env.scope c}
      {second : Exp env.callees env.result env.scope d},
      SoundAt env first → SoundAt env second → SoundAt env (.seq first second) := by
  intro first second hfirst hsecond hok run h
  obtain ⟨hok1, hok2⟩ := and_true_pair hok
  refine
    SimStep.seq run (fun s' w' _ => second.den env.setting.ctx s' w' run.kont)
      (hfirst hok1 (run.stepNext _) h)
      (fun sig _ hab he => by
        cases sig <;>
          first
          | exact absurd rfl (hab _)
          | simp only [Exp.erase, Core.Exp.eval, he])
      (fun hf => (or_false_pair hf).1) (fun _ hi => (and_true_pair hi).1) fun stg => ?_
  obtain ⟨out2, ev2⟩ :=
    hsecond hok2 ⟨run.answerTy, stg.store, run.kont, run.answer, stg.state, stg.cellsEq⟩ stg.kontEq
  exact
    ⟨out2, by simp only [Exp.erase, Core.Exp.eval, stg.evalEq, ev2.evalEq], fun hf =>
      (ev2.worldEq (or_false_pair hf).2).trans (stg.worldEq (or_false_pair hf).1),
      ev2.reaches.from (run := run.toRan) stg.frame⟩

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
    (mode : JoinMode) :
    ∀ {body : Exp env.callees env.result env.scope c},
      SoundAt env body → SoundAt env (.join vars mode.returns mode.leaves mode.world body) := by
  cases mode with
  | mk returns leaves world =>
    intro body hbody hok run h
    obtain ⟨hkbc, hworld⟩ := and_true_pair hok
    obtain ⟨hokb, hcov⟩ := and_true_pair hkbc
    have hworld : world = body.fx := beq_iff_eq.mp hworld
    rw [Exp.den, joinThen_eq] at h
    obtain ⟨p, hp, hrest⟩ := Option.bind_eq_some_iff.mp h
    rw [Vars.unpick_eq] at hrest
    obtain ⟨out, ev⟩ :=
      hbody hokb ⟨_, run.store, Kont.join vars returns leaves world, p, run.state, run.cellsEq⟩ hp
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
      simp only [Carried.val_mk, Carried.world_mk _ hwo] at hrest
      rw [afterJoin_next returns leaves x] at hrest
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
`vars`, `body`, `store`, and `startWorld` are data and `bodySound`, `bodyOk`, `covers`, `worldEq`
are evidence. -/
private structure LoopSoundCtx (env : SoundEnv) (cs : List Code) (d : Code) where
  /-- the loop header -/
  head : LoopHead env.scope
  /-- the variables carried across iterations -/
  vars : Vars env.scope cs
  /-- the loop body expression -/
  body : Exp env.callees env.result (head.ty.code :: env.scope) d
  /-- soundness of the loop body -/
  bodySound : SoundAt { env with scope := head.ty.code :: env.scope } body
  /-- the store before the loop -/
  store : Store env.scope
  /-- the world before the loop -/
  startWorld : World
  /-- the loop body satisfies `Exp.ok` -/
  bodyOk : body.ok = true
  /-- `vars` covers all variables mutated by the loop body -/
  covers : vars.covers (fun i => body.keeps (i + 1)) = true
  /-- `head.world` matches whether the body calls the world -/
  worldEq : head.world = body.fx

/-- One iteration of a typed loop body agrees with its Core loop body under `vars.frame`. -/
private theorem sound_loop_step (env : SoundEnv) {cs : List Code} {d : Code}
    (lc : LoopSoundCtx env cs d) :
    ∀ (counter : lc.head.ty.code.lean) (carried : Carried lc.head.world (Tuple cs)) (state : State)
      (step :
        Loop.Step (retCode lc.head.returns env.result).lean (Carried lc.head.world (Tuple cs))),
      (lc.vars.frame lc.head.world lc.store lc.startWorld).Holds carried state →
        (named lc.head.name fun i q =>
              lc.vars.unpick (Tuple.toStore q.val) lc.store fun s' =>
                lc.body.den env.setting.ctx (i, s') (q.world lc.startWorld)
                  (Kont.loop lc.vars lc.head.returns lc.head.world))
            counter carried =
          some step →
        @Loop.StepAgrees _ _ (retCode lc.head.returns env.result).data
          (lc.vars.frame lc.head.world lc.store lc.startWorld) step
          ((lc.body.erase.eval env.setting.ctx
                (state.push
                  (.scalar lc.head.ty (@Scalar.toNat _ lc.head.ty.counter.toScalar counter)))).map
            Outcome.pop) := by
  intro counter carried state step holds hstep
  have hw' : carried.world lc.startWorld = state.world := holds.2.symm
  simp only [named, Vars.unpick_eq, hw'] at hstep
  obtain ⟨out, ev⟩ :=
    lc.bodySound lc.bodyOk
      ⟨_, (counter, _), Kont.loop lc.vars lc.head.returns lc.head.world, step,
        state.push (.scalar lc.head.ty (@Scalar.toNat _ lc.head.ty.counter.toScalar counter)), by
        simp only [State.push, Store.cells, Vars.frame, holds.1, scalar_val, counter_toNat]⟩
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
    (lc.vars.frame lc.head.world lc.store lc.startWorld).Holds
      (Carried.mk out.state.world (Tuple.ofStore (lc.vars.pick s2.2))) out.state.pop := by
    refine
      ⟨by
        simp only [Vars.frame, Carried.val_mk, State.pop, r2.cellsEq, Store.cells, List.tail_cons,
          hcells],
        (Carried.world_mk _ ?_).symm⟩
    rcases Bool.eq_false_or_eq_true lc.head.world with hwd | hwd
    · exact .inl hwd
    · exact
        .inr
          ((ev.worldEq (lc.worldEq.symm.trans hwd)).trans
            (hw'.symm.trans (Carried.world_of_false hwd carried lc.startWorld)))
  rw [ev.evalEq, Option.map_some]
  have ht := r2.takes
  clear ev r2
  rcases out with ⟨sig, stO⟩
  cases sig <;> simp only [Kont.Takes, Kont.loop] at ht
  case normal =>
    obtain ⟨_, _, hk⟩ := ht
    rw [← Option.some.inj hk]
    exact hpop
  case brk | cont =>
    rw [← Option.some.inj ht]
    exact hpop
  case ret =>
    obtain ⟨v, hv, hk⟩ := ht
    obtain ⟨_, y, rOut⟩ := retStep_some_eq hk
    rw [rOut.stepEq]
    exact ⟨(rOut.valEq.trans hv.symm).symm, hpop⟩

/-- Assembles the `Loop.Agrees` witness connecting a typed `Exp.loop` to its erased Core loop. -/
private theorem sound_loop_agrees (env : SoundEnv) {cs : List Code} {d : Code}
    (lc : LoopSoundCtx env cs d) (st : State)
    (hmatch : st.cells = lc.store.cells ∧ st.world = lc.startWorld) :
    @Loop.Agrees _ _ _ lc.head.ty.counter (retCode lc.head.returns env.result).data
      ⟨env.setting.ctx, lc.head.ty, lc.head.lo.erase, lc.head.hi.erase, lc.body.erase⟩ st
      (lc.vars.frame lc.head.world lc.store lc.startWorld)
      ⟨⟨lc.head.lo.den lc.store, lc.head.hi.den lc.store⟩, lc.head.limit,
        Carried.mk lc.startWorld (Tuple.ofStore (lc.vars.pick lc.store)),
        named lc.head.name fun i q =>
          lc.vars.unpick (Tuple.toStore q.val) lc.store fun s' =>
            lc.body.den env.setting.ctx (i, s') (q.world lc.startWorld)
              (Kont.loop lc.vars lc.head.returns lc.head.world)⟩ := by
  letI := lc.head.ty.counter
  letI := (retCode lc.head.returns env.result).data
  exact
    ⟨by simp only [hmatch.1, Atom.evalScalar_erase, counter_toNat], by
      simp only [hmatch.1, Atom.evalScalar_erase, counter_toNat], fun x q st' _ _ hold step hstep =>
      sound_loop_step env lc x q st' step hold hstep,
      ⟨by
        simp only [Vars.frame, Carried.val_mk, Tuple.toStore_ofStore,
          lc.vars.restore_pick lc.store fun _ _ => rfl, hmatch.1],
        hmatch.2.trans (Carried.world_mk _ (.inr rfl)).symm⟩⟩

/-- Soundness of `Exp.loop`. -/
private theorem sound_loop (env : SoundEnv) {cs : List Code} {d : Code} (head : LoopHead env.scope)
    (vars : Vars env.scope cs) :
    ∀ {body : Exp env.callees env.result (head.ty.code :: env.scope) d},
      SoundAt { env with scope := head.ty.code :: env.scope } body →
        SoundAt env (.loop head vars body) := by
  intro body hbody hok run h
  obtain ⟨hkbv, hworld⟩ := and_true_pair hok
  obtain ⟨hokb, hcov⟩ := and_true_pair hkbv
  have hworld : head.world = body.fx := beq_iff_eq.mp hworld
  obtain ⟨res, hrun, hafter⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ret?, p⟩ := res
  rw [Vars.unpick_eq] at hafter
  let lc : LoopSoundCtx env cs d :=
    ⟨head, vars, body, hbody, run.store, run.state.world, hokb, hcov, hworld⟩
  letI := head.ty.counter
  letI := (retCode head.returns env.result).data
  have exit := Loop.eval_agrees (sound_loop_agrees env lc run.state ⟨run.cellsEq, rfl⟩) hrun
  let sAfter := vars.restore (Tuple.toStore p.val) run.store
  have frameAfter :
    ∀ i,
      (body.keeps (i + 1) && !vars.idxs.contains i) = true →
        sAfter.cells[i]? = run.store.cells[i]? :=
    fun _ hi => vars.restore_other (by simpa using (and_true_pair hi).2) _ _
  have worldAfter :
    ∀ {stE : State},
      p.world run.state.world = stE.world → body.fx = false → stE.world = run.state.world :=
    fun hwE hfx => hwE.symm.trans (Carried.world_of_false (hworld.trans hfx) p run.state.world)
  cases ret? with
  | none =>
    obtain ⟨stE, he, hold⟩ := exit
    have hwE : p.world run.state.world = stE.world := hold.2.symm
    rw [hwE, afterLoop_none head.returns] at hafter
    exact ⟨_, he, worldAfter hwE, sAfter, hold.1, frameAfter, (), rfl, hafter⟩
  | some v =>
    obtain ⟨stE, he, hold⟩ := exit
    have hwE : p.world run.state.world = stE.world := hold.2.symm
    rw [hwE] at hafter
    by_cases hret : head.returns = true
    · rw [afterLoop_true hret v] at hafter
      exact
        ⟨_, he, worldAfter hwE, sAfter, hold.1, frameAfter, cast (by simp [retCode, hret]) v, by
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
    (cond : Atom env.scope (Core.Scalar.code .bool)) :
    ∀ {thenB elseB : Exp env.callees env.result env.scope c},
      SoundAt env thenB → SoundAt env elseB → SoundAt env (.ite cond thenB elseB) := by
  intro thenB elseB hthen helse hok run h
  obtain ⟨hok1, hok2⟩ := and_true_pair hok
  have hcond :
    cond.erase.evalScalar env.setting.ctx.width run.state.cells .bool =
      some (Core.Scalar.nat .bool (cond.den run.store)) := by
    rw [run.cellsEq]
    exact cond.evalScalar_erase env.setting.ctx.width run.store
  cases hb : cond.den run.store <;>
    simp only [Exp.den, hb, Bool.false_eq_true, ite_false, ite_true] at h
  · obtain ⟨out, ev⟩ := helse hok2 { run with state := run.state.tick } h
    exact
      ⟨out, by
        simp only [Exp.erase, Core.Exp.eval, hcond, hb, Core.Scalar.nat, Bool.false_eq_true,
          ite_false, ev.evalEq],
        fun hf => ev.worldEq (or_false_pair hf).2, ev.reaches.mono fun _ hi => (and_true_pair hi).2⟩
  · obtain ⟨out, ev⟩ := hthen hok1 { run with state := run.state.tick } h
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

/-- Soundness of `Exp.armsCons`. -/
private theorem sound_armsCons (env : SoundEnv) {e c d : Code} (v : Var env.scope e)
    (con : Ctor e d) :
    ∀ {first : Exp env.callees env.result (d :: env.scope) c}
      {rest : Exp env.callees env.result env.scope c},
      SoundAt { env with scope := d :: env.scope } first →
        SoundAt env rest → SoundAt env (.armsCons v con first rest) := by
  intro first rest hfirst hrest hok run h
  obtain ⟨hkfr, hat⟩ := and_true_pair hok
  obtain ⟨hokf, hokr⟩ := and_true_pair hkfr
  obtain ⟨hlt, hval⟩ := var_at_cells v run.ss
  rcases
    con.split (v.get run.store)
      (fun p => first.den env.setting.ctx (p, run.store) run.state.world run.kont.under)
      (fun x => rest.den env.setting.ctx (v.set run.store x) run.state.world run.kont) with
    ⟨p, hx, hcase⟩ | ⟨t, _, hne, hx, hcase⟩
  · simp only [Exp.den, hcase] at h
    obtain ⟨out, ev⟩ :=
      hfirst hokf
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
    obtain ⟨out, ev⟩ := hrest hokr run h
    refine
      ⟨out, ?_, fun hf => ev.worldEq (or_false_pair hf).2,
        ev.reaches.mono fun _ hi => (and_true_pair hi).2⟩
    have he := ev.evalEq
    cases hrestE : rest with
    | armsCons v' con' first' rest' =>
      rw [hrestE] at hat he
      obtain ⟨h1, h2⟩ := and_true_pair hat
      simp only [Exp.erase, armsAfter] at he ⊢
      rw [beq_iff_eq.mp h1] at he
      rw [beq_iff_eq.mp h2] at he ⊢
      rw [dropArms_pad]
      rw [eval_matchEnum_var env.setting.ctx _ ⟨hlt, hval.trans (congrArg some hx)⟩] at he ⊢
      rwa [evalArm_pad_ne env.setting.ctx first.erase _ (run.state.tick.push _) con.tag hne]
    | armsNil _ =>
      rw [hrestE] at h
      cases h
    | _ =>
      rw [hrestE] at hat
      cases hat

/-- Soundness of `Exp.lenOf`. -/
private theorem sound_lenOf (env : SoundEnv) {spec : SpanSpec} (sv : Var env.scope spec.code) :
    SoundAt env (.lenOf sv) := by
  intro _ run h
  obtain ⟨hlt, hg⟩ := var_at_cells sv run.ss
  rw [span_val] at hg
  refine SimStep.pureVal run (sv.get run.store).len ?_ h
  simp only [Exp.erase, Core.Exp.eval, resolve_var _ run.state hlt, hg, Outcome.value]
  rfl

/-- Soundness of `Exp.read`. -/
private theorem sound_read (env : SoundEnv) {c : Code} (p : Place env.scope c) :
    SoundAt env (.read p) := fun _ run h =>
  SimStep.ofWP run
    (((p.soundLens env.setting.ctx.width).getWP run.store).weaken fun _ g => by
      simp [Exp.erase, Core.Exp.eval, g.resolved run.state run.cellsEq, g.got run.state run.cellsEq,
        Outcome.value])
    h

/-- Where the denotation of a typed term gives an answer, run on a store and the world of a Core
state that holds its cells, the Core meaning of its erasure gives an outcome that reaches the
answer, and that leaves the world as it was when the term does not call it. -/
private theorem Exp.sound {callees : List Callee} {result : Code} (setting : Setting callees)
    {scope : List Code} {c : Code} (t : Exp callees result scope c) :
    SoundAt ⟨callees, result, scope, setting⟩ t := by
  induction t with
  | atom a =>
    exact fun _ run h =>
      SimStep.pureVal run (a.den run.store)
        (by simp [Exp.erase, Core.Exp.eval, run.cellsEq, Atom.eval_erase, Outcome.value]) h
  | bin op s a b =>
    exact fun _ run h =>
      SimStep.ofMapWP run (binK_wp setting.ctx.width op s _ _)
        (by simp [Exp.erase, Core.Exp.eval, run.cellsEq, Atom.evalScalar_erase, Outcome.value]) h
  | checked op s a b =>
    exact fun _ run h =>
      SimStep.ofMapWP run (checkedK_wp setting.ctx.width op s _ _)
        (by simp [Exp.erase, Core.Exp.eval, run.cellsEq, Atom.evalScalar_erase, Outcome.value]) h
  | un op s a =>
    exact fun _ run h =>
      SimStep.ofMapWP run (unK_wp setting.ctx.width op s _)
        (by simp [Exp.erase, Core.Exp.eval, run.cellsEq, Atom.evalScalar_erase, Outcome.value]) h
  | read p => exact sound_read ⟨_, _, _, setting⟩ p
  | sliceOf excl base loc lo hi => exact sound_sliceOf ⟨_, _, _, setting⟩ excl base loc lo hi
  | subspan excl sv lo hi =>
    exact sound_subspan ⟨_, _, _, setting⟩ (spec := ⟨_, _, _⟩) excl sv lo hi
  | lenOf sv => exact sound_lenOf ⟨_, _, _, setting⟩ (spec := ⟨_, _, _⟩) sv
  | mk shape args =>
    exact fun _ run h =>
      SimStep.ofWP run
        ((CpsWP.of_elim (shape.buildK_val (args.store run.store))).weaken fun _ hz => by
          simp [Exp.erase, Core.Exp.eval, run.cellsEq, Atoms.mapM_eval, hz, Outcome.value])
        h
  | call g mem args => exact sound_call ⟨_, _, _, setting⟩ g mem args
  | callFx g args => exact sound_callFx ⟨_, _, _, setting⟩ g args
  | letIn name _ _ ihb ihbody => exact sound_letIn ⟨_, _, _, setting⟩ name ihb ihbody
  | assign p _ ih => exact sound_assign ⟨_, _, _, setting⟩ p ih
  | seq _ _ ihf ihs => exact sound_seq ⟨_, _, _, setting⟩ ihf ihs
  | ite cond _ _ iht ihe => exact sound_ite ⟨_, _, _, setting⟩ cond iht ihe
  | armsCons v con _ _ ihf ihr => exact sound_armsCons ⟨_, _, _, setting⟩ v con ihf ihr
  | armsNil _ => exact fun _ _ h => by cases h
  | ctor con a =>
    exact fun _ run h =>
      SimStep.pureVal run (con.build (a.den run.store))
        (by simp [Exp.erase, Core.Exp.eval, run.cellsEq, Atom.eval_erase, con.build_val]) h
  | join vars returns leaves world _ ih =>
    exact sound_join ⟨_, _, _, setting⟩ vars ⟨returns, leaves, world⟩ ih
  | ret a =>
    exact fun _ run h =>
      ⟨⟨.ret (Code.val _ (a.den run.store)), run.state.tick⟩, by
        simp [Exp.erase, Core.Exp.eval, run.cellsEq, Atom.eval_erase], fun _ => rfl, run.store,
        run.cellsEq, fun _ _ => rfl, _, rfl, h⟩
  | brk
  | cont =>
    exact fun _ run h =>
      ⟨⟨_, run.state.tick⟩, rfl, fun _ => rfl, run.store, run.cellsEq, fun _ _ => rfl, h⟩
  | guard _ _ _ ih =>
    exact fun hok run h => by
      simp [Exp.den] at h
      exact ih hok run h.2
  | loop head vars _ ih => exact sound_loop ⟨_, _, _, setting⟩ head vars ih

/-! ## Width-fitting preservation -/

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

/-- Reading a well-typed field from a fitting structure yields a fitting field value. -/
private theorem Field.get_fits {width : Width} {c d : Code} (f : Field c d)
    (hty : c.ty.fieldTy f.idx = some d.ty ∧ d.ty.isByRef = false) {x : c.lean}
    (hx : ValFits width c x) : ValFits width d (f.get x) := by
  cases hcty : c.ty with
  | struct fields
    linear =>
    have hfield : fields.get? f.idx = some d.ty := by simpa [hcty, Core.Ty.fieldTy] using hty.1
    rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty] at hx
    have hval := f.get_val x
    cases hcv : c.val x <;> rw [hcv] at hx hval
    all_goals try cases hval
    rename_i elems
    simp only [Core.Val.get] at hval
    cases hge : elems[f.idx]? <;> rw [hge] at hval
    · cases hval
    · cases hval
      exact (valFits_of_not_byRef hty.2).mpr (tyList_admitsAll_get? hx hfield hge)
  | _ =>
    have h := hty.1
    simp [hcty, Core.Ty.fieldTy] at h

/-- Updating a well-typed field of a fitting structure with a fitting value yields a fitting
structure. -/
private theorem valFits_of_set_field {width : Width} {c d : Code} {idx : Nat}
    (hty : c.ty.fieldTy idx = some d.ty ∧ d.ty.isByRef = false) :
    ∀ {x z : c.lean} {y : d.lean},
      ValFits width c x →
        ValFits width d y → (c.val x).set [idx] (d.val y) = some (c.val z) → ValFits width c z := by
  intro x z y hx hy hz
  cases hcty : c.ty with
  | struct fields
    linear =>
    have hfield : fields.get? idx = some d.ty := by simpa [hcty, Core.Ty.fieldTy] using hty.1
    rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty] at hx ⊢
    rw [valFits_of_not_byRef hty.2] at hy
    cases hcv : c.val x <;> rw [hcv] at hx hz
    all_goals try cases hz
    simp only [Core.Val.set] at hz
    split at hz <;> simp only [Option.some.injEq, reduceCtorEq] at hz
    rw [← hz]
    exact tyList_admitsAll_set hx hfield hy
  | _ =>
    have h := hty.1
    simp [hcty, Core.Ty.fieldTy] at h

/-- Reading an in-bounds element of a fitting array yields a fitting element. -/
private theorem arr_get_fits {width : Width} {c : Code} {n : Nat} (hnr : c.ty.isByRef = false)
    {a : Arr c.lean n} (ha : ValFits width (Code.arr c n) a) : ∀ i : Fin n, ValFits width c a[i] :=
  fun i =>
  (valFits_of_not_byRef hnr).mpr
    (valFits_arr_iff.mp ha _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem i.isLt)))

/-- Updating an in-bounds element of a fitting array with a fitting value yields a fitting array. -/
private theorem arr_set_fits {width : Width} {c : Code} {n : Nat} (hnr : c.ty.isByRef = false) :
    ∀ {a : Arr c.lean n} (i : Fin n) {y : c.lean},
      ValFits width (Code.arr c n) a →
        ValFits width c y → ValFits width (Code.arr c n) (a.set i.val y i.isLt) := by
  intro a i y ha hy
  refine valFits_arr_iff.mpr fun e he => ?_
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  rw [Vector.getElem_toList, Vector.getElem_set]
  split
  · exact (valFits_of_not_byRef hnr).mp hy
  · exact valFits_arr_iff.mp ha _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem _))

/-- Splicing a fitting slice into a fitting array yields a fitting array. -/
private theorem arr_splice_fits {width : Width} {c : Code} {n : Nat} {a a' : Arr c.lean n}
    {sl : Slice c.lean} {sp : Span} :
    a'.toList = a.toList.take sp.start ++ sl.toList ++ a.toList.drop (sp.start + sp.len) →
      ValFits width (Code.arr c n) a →
      ValFits width (Code.slice c) sl → ValFits width (Code.arr c n) a' := by
  intro hlist ha hy
  refine valFits_arr_iff.mpr fun e he => ?_
  rw [hlist] at he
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

/-- Building a value with a well-typed `Shape` from a fitting store satisfies `CpsWP`. -/
private theorem Shape.buildK_wp {width : Width} {cs : List Code} {c : Code} (shape : Shape cs c)
    (hty : Shape.tyOk cs c = true) :
    ∀ {A : Type} {parts : Store cs},
      StoreFits width parts → CpsWP (A := A) (shape.buildK parts) (ValFits width c) := by
  intro _ parts hparts
  refine (CpsWP.of_elim (shape.buildK_val parts)).weaken fun z hz => ?_
  obtain ⟨hshape, hby⟩ := and_true_pair hty
  cases hcty : c.ty with
  | struct fields linear =>
    rw [hcty] at hshape
    simp only [beq_iff_eq] at hshape
    rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, hz, Core.Ty.admits,
      show fields = Core.TyList.ofList (cs.map Code.ty) from by rw [← hshape, tyList_ofList_toList]]
    exact tyList_admitsAll_ofList parts hby hparts
  | arr elem n =>
    rw [hcty] at hshape
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hshape
    rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, hz, Core.Ty.admits]
    simp [Store.length_cells, hshape.1, all_admits_of_arr parts hby hshape.2 hparts]
  | _ =>
    rw [hcty] at hshape
    cases hshape

/-- Constructing an enum value with a well-typed `Ctor` from a fitting payload yields a fitting
enum value. -/
private theorem Ctor.build_fits {width : Width} {c d : Code} (con : Ctor c d)
    (hty : Ctor.tyOk c d con.tag = true) {p : d.lean} (hp : ValFits width d p) :
    ValFits width c (con.build p) := by
  simp only [Ctor.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
  cases hcty : c.ty <;> rw [hcty] at hty
  all_goals try cases hty.1
  rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, con.build_val, Core.Ty.admits]
  exact tyList_admitsAt_of_get? (beq_iff_eq.mp hty.1) ((valFits_of_not_byRef hty.2).mp hp)

/-- Matching a fitting enum value with a well-typed `Ctor` yields a fitting payload. -/
private theorem Ctor.split_fits {width : Width} {c d : Code} (con : Ctor c d)
    (hty : Ctor.tyOk c d con.tag = true) :
    ∀ {x : c.lean} {p : d.lean},
      ValFits width c x → c.val x = .enum con.tag (d.val p) → ValFits width d p := by
  intro x p hx henc
  simp only [Ctor.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
  cases hcty : c.ty <;> rw [hcty] at hty
  all_goals try cases hty.1
  rw [valFits_of_not_byRef (by simp [hcty, Core.Ty.isByRef]), hcty, henc, Core.Ty.admits] at hx
  exact (valFits_of_not_byRef hty.2).mpr (tyList_admitsAt_get? hx (beq_iff_eq.mp hty.1))

/-- A variable forms a `FitsLens` between `StoreFits` and `ValFits`. -/
private theorem FitsLens.var {width : Width} {scope : List Code} {c : Code} (v : Var scope c) :
    FitsLens (StoreFits width) (ValFits width c) (fun s k => k (v.get s))
      (fun s y k => k (v.set s y)) :=
  FitsLens.ofTotal v.get v.set (fun _ hs => v.get_fits hs) (fun _ _ hs hx => v.set_fits hs hx)

/-- A well-typed structure field forms a `FitsLens` between container and field `ValFits`. -/
private theorem FitsLens.field {width : Width} {c d : Code} (f : Field c d)
    (hty : c.ty.fieldTy f.idx = some d.ty ∧ d.ty.isByRef = false) :
    FitsLens (ValFits width c) (ValFits width d) (fun x k => k (f.get x)) f.setK :=
  f.soundLens.weaken
    (fun _ _ hz hx => by
      subst hz
      exact f.get_fits hty hx)
    (fun _ _ _ hz hx hy => valFits_of_set_field hty hx hy hz)

/-- An array element index forms a `FitsLens` between array and element `ValFits`. -/
private theorem FitsLens.elem {width : Width} {c : Code} {n : Nat} (idx : usize)
    (hnr : c.ty.isByRef = false) :
    FitsLens (ValFits width (Code.arr c n)) (ValFits width c) (fun a k => bind (Op.idx a idx) k)
      (fun a y k => bind (Op.set a idx y) k) :=
  (Elem.soundLens idx).weaken
    (fun _ _ ⟨hlt, hv⟩ ha => by
      subst hv
      exact arr_get_fits hnr ha ⟨_, hlt⟩)
    (fun _ _ _ ⟨hlt, ha'⟩ ha hy => by
      subst ha'
      exact arr_set_fits hnr ⟨_, hlt⟩ ha hy)

/-- A span element access forms a `FitsLens` between backing array and element `ValFits`. -/
private theorem FitsLens.spanElem {width : Width} {c : Code} {n : Nat} (sp : Span) (idx : usize)
    (hnr : c.ty.isByRef = false) :
    FitsLens (ValFits width (Code.arr c n)) (ValFits width c)
      (fun a k => bind (Op.spanIdx a sp idx) k) (fun a y k => bind (Op.spanSet a sp idx y) k) :=
  (Span.soundLens sp idx).weaken
    (fun _ _ ⟨_, hin, hv⟩ ha => by
      subst hv
      exact arr_get_fits hnr ha ⟨_, hin⟩)
    (fun _ _ _ ⟨_, hin, ha'⟩ ha hy => by
      subst ha'
      exact arr_set_fits hnr ⟨_, hin⟩ ha hy)

/-- Every well-typed `Fields` chain forms a `FitsLens` preserving `ValFits` on reads and writes. -/
private theorem Fields.lensWP {width : Width} {c d : Code} (fs : Fields c d)
    (hty : fs.tyOk = true) :
    FitsLens (ValFits width c) (ValFits width d) (fun x k => k (fs.get x)) fs.setK := by
  induction fs with
  | nil => exact FitsLens.ofTotal id (fun _ y => y) (fun _ h => h) (fun _ _ _ h => h)
  | cons _ f
    ih =>
    simp only [Fields.tyOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hty
    exact (ih hty.1.1).comp (FitsLens.field f ⟨hty.1.2, hty.2⟩)

/-- Reading a well-typed field chain from a fitting root value yields a fitting value. -/
private theorem Fields.get_fits {width : Width} {c d : Code} (fs : Fields c d)
    (hty : fs.tyOk = true) {x : c.lean} (hx : ValFits width c x) : ValFits width d (fs.get x) :=
  ((fs.lensWP hty).getFits hx).extract_pure

/-- Every well-typed `Place` forms a `FitsLens` unifying `Place.getK` and `Place.setK`
width-fitting preservation across all five place constructors. -/
private theorem Place.lensWP {width : Width} {scope : List Code} {c : Code} (p : Place scope c)
    (hty : p.tyOk = true) : FitsLens (StoreFits width) (ValFits width c) p.getK p.setK := by
  induction p with
  | var _ v => exact FitsLens.var v
  | deref _ _ target _ => exact FitsLens.var target
  | field _ f
    ih =>
    simp only [Place.tyOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not,
      Bool.not_true] at hty
    exact (ih hty.1.1).comp (FitsLens.field f ⟨hty.1.2, hty.2⟩)
  | elem _ i
    ih =>
    simp only [Place.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    exact (ih hty.1).compDep fun s => FitsLens.elem (i.den s) hty.2
  | span _ sv base flds _
    i =>
    simp only [Place.tyOk, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hty
    exact
      ((FitsLens.var base).comp (flds.lensWP hty.1)).compDep fun s =>
        FitsLens.spanElem (sv.get s) (i.den s) hty.2

/-- A `binK` call on fitting operands satisfies `CpsWP` for `ValFits` of its result. -/
private theorem binK_fits_wp {width : Width} (op : Core.BinOp) (s : Core.Scalar)
    {lhs rhs : s.code.lean} (hl : ValFits width s.code lhs) (hr : ValFits width s.code rhs) :
    ∀ {A : Type}, CpsWP (A := A) (binK op s lhs rhs) (ValFits width (binResult op s).code) := by
  intro _
  by_cases hres : binResult op s = .usize
  · have hs : s = .usize := by cases op <;> simp_all [binResult]
    subst hs
    have ha := valFits_scalar.mp hl
    have hb := valFits_scalar.mp hr
    cases op with
    | add
    | sub
    | mul
    | div
    | mod =>
      refine CpsWP.guard fun hc => valFits_scalar.mpr ?_
      simp only [Core.Scalar.nat, Core.Scalar.size] at ha hb ⊢
      first
      | exact usize_lt_pow_bits hc
      | omega
      | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ha
      | exact Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_ne_zero hc)) hb
    | eq
    | ne
    | lt
    | le => simp [binResult] at hres
    | _ => exact CpsWP.none
  · exact (binK_wp width op s lhs rhs).weaken fun x _ => valFits_nonUsize hres x

/-- An `.ok n` checked `usize` result fits when `n < 2 ^ width.bits`. -/
private theorem valFits_checked_usize_ok {width : Width} {n : usize} (h : n < 2 ^ width.bits) :
    ValFits width (checkedResult .usize) (.ok n) := by
  simp [ValFits, Code.ty, Code.val, Data.ty, Data.toVal, Core.Ty.admits, Core.TyList.admitsAt,
    Core.Scalar.size, h]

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

/-- A `checkedK` call with fitting left operand satisfies `CpsWP` for `ValFits` of its result. -/
private theorem checkedK_fits_wp {width : Width} (op : Core.CheckedOp) (s : Core.Scalar)
    {lhs rhs : s.code.lean} (hl : ValFits width s.code lhs) :
    ∀ {A : Type}, CpsWP (A := A) (checkedK op s lhs rhs) (ValFits width (checkedResult s)) := by
  intro _
  by_cases hs : s = .usize
  · subst hs
    have ha := valFits_scalar.mp hl
    cases op with
    | add
    | mul =>
      exact
        (CpsWP.guard (P := fun n : usize => n < 2 ^ width.bits) fun hc => usize_lt_pow_bits hc).map
          fun _ hlt => valFits_checked_usize_ok hlt
    | sub =>
      exact
        CpsWP.pure
          (by
            split
            · exact valFits_checked_usize_ok (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha)
            · rfl)
  · exact (checkedK_wp width op s lhs rhs).weaken fun x _ => valFits_checked_nonUsize hs x

/-- A `unK` call satisfies `CpsWP` for `ValFits` of its result. -/
private theorem unK_fits_wp {width : Width} (op : Core.UnOp) (s : Core.Scalar) (arg : s.code.lean) :
    ∀ {A : Type}, CpsWP (A := A) (unK op s arg) (ValFits width (unResult op s).code) := by
  intro _
  have h32 := pow32_le width
  by_cases hres : unResult op s = .usize
  · cases op with
    | toUsize =>
      cases s with
      | u64 =>
        refine CpsWP.guard fun hc => valFits_scalar.mpr ?_
        simp only [Core.Scalar.nat, Core.Scalar.size, sizeMax] at hc ⊢
        omega
      | u8 =>
        have : arg.toNat < 256 := arg.toNat_lt_size
        refine CpsWP.pure (valFits_scalar.mpr ?_)
        simp only [Core.Scalar.nat, Core.Scalar.size]
        omega
      | _ => exact CpsWP.none
    | conv t =>
      cases show t = .usize by simpa [unResult] using hres
      cases s with
      | i64
      | i32 =>
        refine CpsWP.guard fun hc => valFits_scalar.mpr ?_
        try have := Int32.toInt_lt arg
        simp only [Core.Scalar.nat, Core.Scalar.size, sizeMax] at hc ⊢
        omega
      | u32 =>
        have : arg.toNat < 4294967296 := arg.toNat_lt_size
        refine CpsWP.pure (valFits_scalar.mpr ?_)
        simp only [Core.Scalar.nat, Core.Scalar.size]
        omega
      | _ => exact CpsWP.none
    | convW t =>
      cases show t = .usize by simpa [unResult] using hres
      cases s <;> exact CpsWP.none
    | not =>
      cases s with
      | usize => exact CpsWP.none
      | _ => simp [unResult] at hres
    | toU64
    | toU8
    | toU8W => simp [unResult] at hres
  · exact (unK_wp width op s arg).weaken fun x _ => valFits_nonUsize hres x

/-- Reading well-typed call arguments from a fitting store via `Args.storeK` satisfies `CpsWP`. -/
private theorem Args.storeK_wp {width : Width} {scope : List Code} :
    ∀ {ps : List Param} (args : Args scope ps),
      args.tyOk = true →
        ∀ {A : Type} {s : Store scope},
          StoreFits width s → CpsWP (A := A) (args.storeK s) (StoreFits width)
  | _, .nil, _, _, _, _ => CpsWP.pure trivial
  | _, .val a rest, hty, _, _, hs =>
    (rest.storeK_wp hty hs).map fun _ hxs => ⟨a.den_fits width hs, hxs⟩
  | _, .ref _ p rest, hty, _, _, hs =>
    let ⟨hp, hr⟩ := and_true_pair hty
    ((p.lensWP (and_true_pair hp).1).getFits hs).comp fun _ hx =>
      (rest.storeK_wp hr hs).map fun _ hxs => ⟨hx, hxs⟩
  | _, .span _ _ base fs _ rest, hty, _, _, hs =>
    let ⟨hp, hr⟩ := and_true_pair hty
    (CpsWP.bind_opt fun _ hx => by
          obtain ⟨-, rfl⟩ := Op.sliceArr_eq_some.mp hx
          exact
            valFits_slice_iff.mpr fun e he =>
              valFits_arr_iff.mp (fs.get_fits (and_true_pair hp).1 (base.get_fits hs)) e
                (List.mem_of_mem_drop (List.mem_of_mem_take he))).comp
      fun _ hxf => (rest.storeK_wp hr hs).map fun _ hxs => ⟨hxf, hxs⟩

/-- Writing back fitting final values for well-typed arguments via `Args.writeK` satisfies
`CpsWP`. -/
private theorem Args.writeK_wp {width : Width} {scope : List Code} {s0 : Store scope} :
    ∀ {ps : List Param} (args : Args scope ps),
      args.tyOk = true →
        ∀ {A : Type} {s : Store scope} {ys : Store (Param.finals ps)},
          StoreFits width s →
            StoreFits width ys → CpsWP (A := A) (args.writeK s0 s ys) (StoreFits width)
  | _, .nil, _, _, _, _, hs, _ => CpsWP.pure hs
  | _, .val _ rest, hty, _, _, _, hs, hys => rest.writeK_wp hty hs hys
  | _, .ref false _ rest, hty, _, _, _, hs, hys | _, .span false _ base flds loc rest, hty, _, _, _,
    hs, hys => rest.writeK_wp (and_true_pair hty).2 hs hys
  | _, .ref true p rest, hty, _, _, _, hs, hys =>
    let ⟨hp, hr⟩ := and_true_pair hty
    ((p.lensWP (and_true_pair hp).1).setFits hs hys.1).comp fun _ hs1 => rest.writeK_wp hr hs1 hys.2
  | _, .span true sv base flds _ rest, hty, _, _, _, hs, hys =>
    let ⟨hp, hr⟩ := and_true_pair hty
    (CpsWP.bind_opt fun _ ha' => by
          obtain ⟨_, ha''⟩ := Op.splice_eq_some.mp ha'
          refine
            arr_splice_fits (sp := sv.get s0) ?_
              (flds.get_fits (and_true_pair hp).1 (base.get_fits hs)) hys.1
          rw [← ha'']
          rfl).comp
      fun _ haFit =>
      ((flds.lensWP (and_true_pair hp).1).setFits (base.get_fits hs) haFit).comp fun _ hz =>
        rest.writeK_wp hr (base.set_fits hs hz) hys.2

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

/-- Callees, return code, scope, and width-fitting setting for `Exp.den_fits`. This is a mix:
`callees`, `result`, `scope`, and `setting.ctx` are data and `setting.agreeFits`,
`setting.ctxFits` are evidence. -/
private structure FitsEnv where
  /-- the functions the body may call -/
  callees : List Callee
  /-- the function's return code -/
  result : Code
  /-- the current variable scope -/
  scope : List Code
  /-- the evaluation context and fits invariants -/
  setting : FitsSetting callees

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
    (run : FitsRun width result scope c) {x : d.lean} (hx : ValFits width d x) :
    FitsRun width result (d :: scope) c :=
  ⟨run.answerTy, run.post, (x, run.store), run.world, run.kont.under, run.answer,
    ⟨hx, run.storeFits⟩,
    ⟨fun hs hx' => run.kontFits.ret hs.2 hx', fun hs => run.kontFits.brk hs.2, fun hs =>
      run.kontFits.cont hs.2, fun hs hx' => run.kontFits.next hs.2 hx'⟩⟩

/-- Discharges `run.post run.answer` from a `CpsWP` specification of the expression's value
computation feeding `run.kont.next run.store run.world`. -/
private theorem FitsRun.ofWP {width : Width} {result c : Code} {scope : List Code}
    (run : FitsRun width result scope c) :
    ∀ {m : (c.lean → Option run.answerTy) → Option run.answerTy},
      CpsWP m (ValFits width c) →
        m (run.kont.next run.store run.world) = some run.answer → run.post run.answer :=
  fun hwp hm => hwp run.post _ run.answer (fun _ hx => run.kontFits.next run.storeFits hx) hm

/-- Discharges `run.post run.answer` for a call (`Exp.call` or `Exp.callFx`) via `Args.storeK_wp`,
`CpsWP.bind_opt`, and `Args.writeK_wp`. -/
private theorem FitsRun.call {width : Width} {result c : Code} {scope : List Code} {ps : List Param}
    (args : Args scope ps) (run : FitsRun width result scope c) :
    ∀ {callTy : Type} {callOpt : Store (Param.codes ps) → Option callTy}
      {toResult : callTy → c.lean} {toFinals : callTy → Store (Param.finals ps)}
      {toWorld : callTy → World},
      args.tyOk = true →
        (∀ xs r,
          StoreFits width xs →
            callOpt xs = some r → ValFits width c (toResult r) ∧ StoreFits width (toFinals r)) →
        args.storeK run.store
            (fun xs =>
              bind (callOpt xs) fun r =>
                args.writeK run.store run.store (toFinals r) fun s' =>
                  run.kont.next s' (toWorld r) (toResult r)) =
          some run.answer →
        run.post run.answer := by
  intro callTy callOpt toResult toFinals toWorld hty hcall h
  refine (args.storeK_wp hty run.storeFits).run h fun xs hxs hkx => ?_
  refine (CpsWP.bind_opt fun r hr => hcall xs r hxs hr).run hkx fun r hr hw => ?_
  exact (args.writeK_wp hty run.storeFits hr.2).run hw fun _ hs' => run.kontFits.next hs' hr.1

/-- Whether a joined branch's carried value fits `width`. -/
private def JoinValFits (width : Width) {result c : Code} :
    (returns leaves : Bool) → joinVal returns leaves result c → Prop
  | _, true, .inl (.ret x) | true, false, .inl x => ValFits width result x
  | _, true, .inl .brk | _, true, .inl .cont => True
  | _, true, .inr x | true, false, .inr x | false, false, x => ValFits width c x

/-- Dispatching a fitting carried join value through `afterJoin` preserves `run.post`. -/
private theorem join_fits_post {width : Width} {result c : Code} {scope cs : List Code}
    {mode : JoinMode} (run : FitsRun width result scope c) (vars : Vars scope cs) :
    ∀ (p : Carried mode.world (joinVal mode.returns mode.leaves result c × Tuple cs)),
      StoreFits width (Tuple.toStore p.val.2) →
        JoinValFits width mode.returns mode.leaves p.val.1 →
        afterJoin mode.returns mode.leaves p.val.1
            (run.kont.ret (vars.restore (Tuple.toStore p.val.2) run.store) (p.world run.world))
            (run.kont.brk (vars.restore (Tuple.toStore p.val.2) run.store) (p.world run.world))
            (run.kont.cont (vars.restore (Tuple.toStore p.val.2) run.store) (p.world run.world))
            (run.kont.next (vars.restore (Tuple.toStore p.val.2) run.store) (p.world run.world)) =
          some run.answer →
        run.post run.answer := by
  cases mode with
  | mk returns leaves world =>
    intro p htuple hp1 hrest
    have hs' := vars.restore_fits htuple run.storeFits
    cases leaves <;> cases returns
    · exact run.kontFits.next hs' hp1 hrest
    · rcases h : p.val.1 with _ | _ <;> rw [h] at hp1 hrest
      · exact run.kontFits.ret hs' hp1 hrest
      · exact run.kontFits.next hs' hp1 hrest
    all_goals
      rcases h : p.val.1 with (_ | _ | _) | _ <;> rw [h] at hp1 hrest
      · exact run.kontFits.ret hs' hp1 hrest
      · exact run.kontFits.brk hs' hrest
      · exact run.kontFits.cont hs' hrest
      · exact run.kontFits.next hs' hp1 hrest

/-- Width-fitting preservation statement for a typed expression `t` in `env`. -/
private def FitsAt (env : FitsEnv) {c : Code} (t : Exp env.callees env.result env.scope c) : Prop :=
  t.fitsOk = true →
    ∀ (run : FitsRun env.setting.ctx.width env.result env.scope c),
      t.den env.setting.ctx run.store run.world run.kont = some run.answer → run.post run.answer

/-- Width-fitting preservation for `Exp.join`. -/
private theorem den_fits_join (env : FitsEnv) {cs : List Code} {c : Code} (vars : Vars env.scope cs)
    (mode : JoinMode) :
    ∀ {body : Exp env.callees env.result env.scope c},
      FitsAt env body → FitsAt env (.join vars mode.returns mode.leaves mode.world body) := by
  cases mode with
  | mk returns leaves world =>
    intro body hbody hf run h
    rw [Exp.den, joinThen_eq] at h
    obtain ⟨p, hp, hrest⟩ := Option.bind_eq_some_iff.mp h
    rw [Vars.unpick_eq] at hrest
    have hpick :
      ∀ {s' : Store env.scope},
        StoreFits env.setting.ctx.width s' →
          StoreFits env.setting.ctx.width (Tuple.toStore (Tuple.ofStore (vars.pick s'))) :=
      fun hs' => by simpa [Tuple.toStore_ofStore] using vars.pick_fits hs'
    let JoinP : Carried world (joinVal returns leaves env.result c × Tuple cs) → Prop := fun q =>
      StoreFits env.setting.ctx.width (Tuple.toStore q.val.2) ∧
        JoinValFits env.setting.ctx.width returns leaves q.val.1
    have hjk : (Kont.join vars returns leaves world).PreservesFits env.setting.ctx.width JoinP := by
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
      hbody hf
        ⟨_, JoinP, run.store, run.world, Kont.join vars returns leaves world, p, run.storeFits, hjk⟩
        hp
    exact join_fits_post (mode := ⟨returns, leaves, world⟩) run vars p hpfit.1 hpfit.2 hrest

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
    (head : LoopHead env.scope) (vars : Vars env.scope cs) :
    ∀ {body : Exp env.callees env.result (head.ty.code :: env.scope) d},
      FitsAt { env with scope := head.ty.code :: env.scope } body →
        FitsAt env (.loop head vars body) := by
  intro body hbody hf run h
  obtain ⟨res, hrun, hafter⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ret?, p⟩ := res
  rw [Vars.unpick_eq] at hafter
  simp only [Loop.run] at hrun
  split at hrun
  case isFalse => cases hrun
  case isTrue =>
    letI := head.ty.counter
    let Inv := fun q : Carried head.world (Tuple cs) =>
      StoreFits env.setting.ctx.width (Tuple.toStore q.val)
    let RetFits := fun v : (retCode head.returns env.result).lean =>
      ∀ hret : head.returns = true,
        ValFits env.setting.ctx.width env.result (cast (by simp [retCode, hret]) v)
    have hkp :=
      kont_loop_preservesFits (width := env.setting.ctx.width) (result := env.result) (d :=
        head.ty.code) (e := d) vars head.returns head.world
    have ⟨hpfit, hretfit⟩ :=
      iterate_fits (Inv := Inv) (RetFits := RetFits)
        (named head.name fun i q =>
          vars.unpick (Tuple.toStore q.val) run.store fun s' =>
            body.den env.setting.ctx (i, s') (q.world run.world)
              (Kont.loop vars head.returns head.world))
        _ _ _
        (fun i q _ hhi_lt hq step hstep => by
          simp only [named, Vars.unpick_eq] at hstep
          have hcnt :=
            counter_ofNat_fits env.setting.ctx.width head.ty (head.hi.den_fits _ run.storeFits) i
              (lt_of_lt_of_eq (Nat.lt_of_lt_of_le hhi_lt (by omega)) (counter_toNat _ _))
          have hres :=
            hbody hf
              ⟨_, LoopStepFits env.setting.ctx.width env.result head.returns head.world cs,
                (Counter.ofNat i, vars.restore (Tuple.toStore q.val) run.store), q.world run.world,
                Kont.loop vars head.returns head.world, step,
                ⟨hcnt, vars.restore_fits hq run.storeFits⟩, hkp⟩
              hstep
          cases step <;> exact hres)
        (by simpa [Inv, Carried.val_mk, Tuple.toStore_ofStore] using vars.pick_fits run.storeFits)
        hrun
    have hs' := vars.restore_fits hpfit run.storeFits
    cases ret? with
    | none =>
      rw [afterLoop_none head.returns] at hafter
      exact run.kontFits.next hs' rfl hafter
    | some v =>
      by_cases hret : head.returns = true
      · rw [afterLoop_true hret v] at hafter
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
  exact
    run.call args hf
      (fun xs _ hxs hout =>
        (Fun.apply_agreeFits xs hxs (env.setting.agreeFits.of_mem mem) hout run.world).2)
      (bool_guard_some h).2

/-- Width-fitting preservation for `Exp.callFx`. -/
private theorem den_fits_callFx (env : FitsEnv) (g : FxCallee) (args : Args env.scope g.params) :
    FitsAt env (.callFx g args) := by
  intro hf run h
  unfold Exp.den Args.withDisjoint at h
  simp only [Exp.fitsOk, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_eq_eq_not, Bool.not_true] at hf
  have hnr := args.params_okForCall g.paramsWf hf.2
  refine run.call args hf.2 (fun xs r hxs hr => ?_) (bool_guard_some h).2
  have hadm :=
    env.setting.ctxFits g.callee g.sig xs.cells _ _
      (by
        simpa [Core.Sig.admitsArgs, g.sigParams] using
          admitsArgList_of_storeFits env.setting.ctx.width xs hnr hxs)
      (Effect.call_some hr)
  simp only [Core.Sig.admitsResult, Bool.and_eq_true, g.sigParams, hf.1.1] at hadm
  exact
    ⟨(valFits_of_not_byRef hf.1.2).mpr hadm.1,
      finals_fits_of_admitsFinalList env.setting.ctx.width xs r.1.finals hnr hadm.2⟩

/-- Width-fitting preservation for `Exp.armsCons`. -/
private theorem den_fits_armsCons (env : FitsEnv) {e c d : Code} (v : Var env.scope e)
    (con : Ctor e d) :
    ∀ {first : Exp env.callees env.result (d :: env.scope) c}
      {rest : Exp env.callees env.result env.scope c},
      FitsAt { env with scope := d :: env.scope } first →
        FitsAt env rest → FitsAt env (.armsCons v con first rest) := by
  intro first rest hfirst hrest hf run h
  obtain ⟨hfc, hfr⟩ := and_true_pair hf
  obtain ⟨hfcon, hff⟩ := and_true_pair hfc
  rcases
    con.split (v.get run.store)
      (fun p => first.den env.setting.ctx (p, run.store) run.world run.kont.under)
      (fun x => rest.den env.setting.ctx (v.set run.store x) run.world run.kont) with
    ⟨p, hx, hcase⟩ | ⟨_, _, _, _, hcase⟩
  · simp only [Exp.den, hcase] at h
    exact hfirst hff (run.under (con.split_fits hfcon (v.get_fits run.storeFits) hx)) h
  · simp only [Exp.den, hcase, Var.set_get] at h
    exact hrest hfr run h

/-- Width-fitting preservation for `Exp.sliceOf`. -/
private theorem den_fits_sliceOf (env : FitsEnv) {elem : Code} {len : Nat} {path : Core.Path}
    (exclusive : Bool) (base : Place env.scope (Code.arr elem len)) :
    ∀ (located : (base.static && base.staticPath == path) = true)
      (lo hi : Atom env.scope (Core.Scalar.code .usize)),
      FitsAt env (.sliceOf exclusive base located lo hi) := by
  intro located lo hi hf run h
  refine ((base.lensWP hf).getFits run.storeFits).run h fun _ _ hka => ?_
  simp only [Op.span] at hka
  exact
    run.ofWP
      (CpsWP.guard fun _ =>
        valFits_span_sub (spec := ⟨_, _, _⟩) run.storeFits (lo.den run.store) (lo.den run.store) hi)
      hka

/-- Width-fitting preservation for `Exp.subspan`. -/
private theorem den_fits_subspan (env : FitsEnv) {spec : SpanSpec} (exclusive : Bool)
    (sv : Var env.scope spec.code) (lo hi : Atom env.scope (Core.Scalar.code .usize)) :
    FitsAt env (.subspan exclusive sv lo hi) := by
  intro _ run h
  simp only [Exp.den, Op.subspan] at h
  exact
    run.ofWP
      (CpsWP.guard fun _ =>
        valFits_span_sub (spec := ⟨_, _, _⟩) run.storeFits
          ((sv.get run.store).start + lo.den run.store) (lo.den run.store) hi)
      h

/-- Width-fitting preservation for `Exp.letIn`. -/
private theorem den_fits_letIn (env : FitsEnv) {c d : Code} (name : Option String) :
    ∀ {bound : Exp env.callees env.result env.scope c}
      {body : Exp env.callees env.result (c :: env.scope) d},
      FitsAt env bound →
        FitsAt { env with scope := c :: env.scope } body → FitsAt env (.letIn name bound body) :=
  fun hb hbody hf run h =>
  hb (and_true_pair hf).1
    (run.withNext _ fun {s' w' x a} hs' hx hkx => by
      rw [bindName_eq] at hkx
      exact
        hbody (and_true_pair hf).2
          ({ run with
                store := s', world := w', answer := a, storeFits := hs' }.under
            hx)
          hkx)
    h

/-- Running a well-typed term on a fitting store with fitting callees and context preserves any
postcondition satisfied by its continuations on fitting inputs. -/
private theorem Exp.den_fits {callees : List Callee} {result : Code} (setting : FitsSetting callees)
    {scope : List Code} {c : Code} (t : Exp callees result scope c) :
    FitsAt ⟨callees, result, scope, setting⟩ t := by
  induction t with
  | atom a => exact fun _ run h => run.kontFits.next run.storeFits (a.den_fits _ run.storeFits) h
  | bin op s a b =>
    exact fun _ run h =>
      run.ofWP (binK_fits_wp op s (a.den_fits _ run.storeFits) (b.den_fits _ run.storeFits)) h
  | checked op s a b =>
    exact fun _ run h => run.ofWP (checkedK_fits_wp op s (a.den_fits _ run.storeFits)) h
  | un op s a => exact fun _ run h => run.ofWP (unK_fits_wp op s (a.den run.store)) h
  | read p => exact fun hf run h => run.ofWP ((p.lensWP hf).getFits run.storeFits) h
  | sliceOf excl base loc lo hi => exact den_fits_sliceOf ⟨_, _, _, setting⟩ excl base loc lo hi
  | subspan excl sv lo hi =>
    exact den_fits_subspan ⟨_, _, _, setting⟩ (spec := ⟨_, _, _⟩) excl sv lo hi
  | lenOf sv =>
    exact fun _ run h =>
      run.kontFits.next run.storeFits (valFits_scalar.mpr (sv.get_fits run.storeFits)) h
  | mk shape args =>
    exact fun hf run h => run.ofWP (shape.buildK_wp hf (Atoms.store_fits _ args run.storeFits)) h
  | call g mem args => exact den_fits_call ⟨_, _, _, setting⟩ g mem args
  | callFx g args => exact den_fits_callFx ⟨_, _, _, setting⟩ g args
  | letIn name _ _ ihb ihbody => exact den_fits_letIn ⟨_, _, _, setting⟩ name ihb ihbody
  | assign p _ ih =>
    exact fun hf run h =>
      ih (and_true_pair hf).2
        (run.withNext _ fun hs' hx hset =>
          ((p.lensWP (and_true_pair hf).1).setFits hs' hx).run hset fun _ hs'' =>
            run.kontFits.next hs'' rfl)
        h
  | seq _ _ ihf ihs =>
    exact fun hf run h =>
      ihf (and_true_pair hf).1
        (run.withNext _ fun {s' w' _ a} hs' _ =>
          ihs (and_true_pair hf).2
            { run with
              store := s', world := w', answer := a, storeFits := hs' })
        h
  | ite _ _ _ iht ihe =>
    exact fun hf run h => by
      simp only [Exp.den] at h
      split at h
      · exact iht (and_true_pair hf).1 run h
      · exact ihe (and_true_pair hf).2 run h
  | armsCons v con _ _ ihf ihr => exact den_fits_armsCons ⟨_, _, _, setting⟩ v con ihf ihr
  | armsNil _ => exact fun _ _ h => by cases h
  | ctor con a =>
    exact fun hf run h =>
      run.kontFits.next run.storeFits (con.build_fits hf (a.den_fits _ run.storeFits)) h
  | join vars returns leaves world _ ih =>
    exact den_fits_join ⟨_, _, _, setting⟩ vars ⟨returns, leaves, world⟩ ih
  | ret a => exact fun _ run h => run.kontFits.ret run.storeFits (a.den_fits _ run.storeFits) h
  | brk => exact fun _ run h => run.kontFits.brk run.storeFits h
  | cont => exact fun _ run h => run.kontFits.cont run.storeFits h
  | guard _ _ _ ih =>
    exact fun hf run h => by
      simp [Exp.den] at h
      exact ih hf run h.2
  | loop head vars _ ih => exact den_fits_loop ⟨_, _, _, setting⟩ head vars ih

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
private structure BodyCallOut (call : FnBodyCall) {T : Type}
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
private theorem Exp.call_body (call : FnBodyCall) (erases : Erases call.fn call.params call.body)
    (enters : Param.Enters call.params call.args) :
    ∀ {T : Type} (finish : call.result.lean → Store (Param.finals call.params) → World → T)
      {answer : T},
      call.body.den call.setting.ctx (entryStore call.params call.args) call.world
            (Kont.body call.result _ fun x s w => exitK call.params s fun fs => finish x fs w) =
          some answer →
        ∃ res : BodyResult call.result call.params, BodyCallOut call finish answer res := by
  intro _ finish answer h
  have hstart :
    (entryStore call.params call.args).cells =
      (Param.cellsOf call.params 0 call.args).cells.reverse ++
        (Param.targetsOf call.params call.args).cells.reverse := by
    have h2 := Store.revOnto_cells (bs := []) (Param.targetsOf call.params call.args) ()
    refine (Store.revOnto_cells _ _).trans ?_
    rw [h2]
    simp [List.reverseAux_eq, Store.cells]
  obtain ⟨out, ev⟩ :=
    call.body.sound call.setting erases.joins
      ⟨_, entryStore call.params call.args, _, answer, ⟨_, call.world, 0⟩, hstart.symm⟩ h
  rcases out with ⟨sig, stO⟩
  obtain ⟨s', reach⟩ := ev.reaches
  obtain ⟨P, R, rfl⟩ := Store.revOnto_surj _ s'
  obtain ⟨Tg, _, rfl⟩ := Store.revOnto_surj _ R
  have hfin :=
    finalValues_params stO call.params 0 Tg erases.wf fun j hj => by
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
        simp only [Core.Fn.meaning, erases.sig,
          entryCells_params call.params call.args 0 erases.wf enters, erases.erasure, ev.evalEq,
          hfin, Core.Signal.result])
    | cases ht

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
  intro T post finish preserves answer h
  have hentry : StoreFits call.setting.ctx.width (entryStore call.params call.args) :=
    Store.revOnto_fits
      (Param.cellsOf_fits call.setting.ctx.width call.params 0 call.args pre.argsFits)
      (Store.revOnto_fits
        (Param.targetsOf_fits call.setting.ctx.width call.params call.args pre.targetsFit) trivial)
  have hbranch :
    ∀ {s : Store (entryScope call.params)} {w : World} {x : call.result.lean} {a : T},
      StoreFits call.setting.ctx.width s →
        ValFits call.setting.ctx.width call.result x →
        pure (exitK call.params s fun fs => finish x fs w) = some a → post a := by
    intro s w x a hs hx ha
    obtain ⟨_, R, rfl⟩ := Store.revOnto_surj _ s
    obtain ⟨Tg, _, rfl⟩ := Store.revOnto_surj _ R
    simp only [exitK, Store.unrevK_revOnto, pure, Option.some.injEq] at ha
    rw [← ha]
    exact
      preserves x _ w hx
        (Param.finalsOf_fits call.params Tg (Store.fits_of_revOnto (Store.fits_of_revOnto hs).2).1)
  exact
    call.body.den_fits ⟨call.setting.ctx, pre.agreeFits, pre.ctxFits⟩ pre.bodyFits
      ⟨T, post, entryStore call.params call.args, call.world, _, answer, hentry,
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
    Exp.call_body ⟨callees, result, params, fn, body, setting, xs, world⟩ erases enters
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
    Exp.call_body ⟨callees, result, params, fn, body, setting, xs, world⟩ erases enters
      (fun x fs w => OutFx.mk (cs := result :: Param.finals params) (x, fs) w) hans
  rw [hans, out.meaningEq, ← out.finishEq]
  simp [fxRead,
    OutFx.store_mk (cs := result :: Param.finals params) (res.val, res.finals) res.world,
    OutFx.world_mk (cs := result :: Param.finals params) (res.val, res.finals) res.world]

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
