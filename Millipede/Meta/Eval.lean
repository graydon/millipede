module

public import Millipede.Meta.Loop

/-!
# Lemmas that evaluate Core terms symbolically

The proof of `f.denote_eq` evaluates `f.core` next to the normal form `f` with `simp`. The lemmas of
this file rewrite each Core construct one step, in a form that `simp` can go on from when values
are not known. An `if` on a `Bool` atom becomes `Core.branch`, which a proof splits on the
condition, and a loop is left alone, because `Loop.eval_agrees` proves it.
-/

@[expose] public section

namespace Millipede.Eval

open Millipede.Core

/-- The branch an `if` takes on the number of its condition: the first for 1, the second for 0,
and none for any other value. -/
def branch {α : Type} (cond : Option Nat) (yes no : Option α) : Option α :=
  match cond with
  | some 1 => yes
  | some 0 => no
  | _ => none

/-- An `if` on a `Bool` atom runs the branch its condition's number picks. -/
theorem eval_ite (ctx : Ctx) (cond : Atom) (yes no : Exp) (st : State) :
    Exp.eval ctx (.ite cond yes no) st =
      branch (cond.evalScalar ctx.width st.cells .bool) (yes.eval ctx st.tick)
        (no.eval ctx st.tick) := by
  rw [Exp.eval.eq_16]
  rfl

/-- `simp` rewrites only the condition of a branch, so that it evaluates neither side before the
condition is known and the case split takes the one it picks. -/
@[congr] theorem branch_congr {α : Type} {cond cond' : Option Nat} (h : cond = cond')
    (yes no : Option α) : branch cond yes no = branch cond' yes no := h ▸ rfl

@[simp] theorem branch_one {α : Type} (yes no : Option α) : branch (some 1) yes no = yes := rfl
@[simp] theorem branch_zero {α : Type} (yes no : Option α) : branch (some 0) yes no = no := rfl

/-- `Lit n k`: the variable `k` stands for the numeral `n` of a Core term, which `mp_eval` replaces
by a variable while it evaluates the term, and stated so that no `subst` or `simp` uses it before
`mp_eval` puts the numeral back. -/
def Lit (n k : Nat) : Prop := n = k

/-- What holds of every variable that stands for `n` holds of `n`. -/
theorem Lit.intro {P : Nat → Prop} (n : Nat) (h : ∀ k, Lit n k → P k) : P n := h n rfl

/-- A number below `2^32` is below the size of a word of every target, so a size of the normal
form, which the obligations keep below `2^32`, is a size of the Core term too. -/
theorem lt_pow_bits (width : Width) {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ width.bits := by
  rcases width.valid with hw | hw <;> rw [hw] <;> omega

/-- A number at most `2^32 - 1` is at most the largest size of every target. -/
theorem le_width_max (width : Width) {n : Nat} (h : n ≤ 2 ^ 32 - 1) : n ≤ width.max := by
  unfold Width.max
  rcases width.valid with hw | hw <;> rw [hw] <;> omega

/-- A byte is at most the largest size of every target, so its conversion to a size is defined. -/
theorem u8_le_width_max (width : Width) (x : UInt8) : (x.toNat ≤ width.max) = True :=
  eq_true (le_width_max width (by have := x.toNat_lt; omega))

/-! Whether a type is passed by reference, one equation for each form of type, so that `simp`
leaves `Ty.isByRef` of a type parameter alone, which a hypothesis of a generic function's
statements decides. -/

theorem isByRef_ref (exclusive : Bool) (target : Ty) : (Ty.ref exclusive target).isByRef = true := by
  simp [Ty.isByRef]
theorem isByRef_slice (exclusive : Bool) (elem : Ty) : (Ty.slice exclusive elem).isByRef = true := by
  simp [Ty.isByRef]
theorem isByRef_unit : Ty.unit.isByRef = false := by
  simp [Ty.isByRef]
theorem isByRef_scalar (s : Core.Scalar) : (Ty.scalar s).isByRef = false := by
  simp [Ty.isByRef]
theorem isByRef_arr (elem : Ty) (len : Nat) : (Ty.arr elem len).isByRef = false := by
  simp [Ty.isByRef]
theorem isByRef_struct (fields : TyList) (linear : Bool) :
    (Ty.struct fields linear).isByRef = false := by
  simp [Ty.isByRef]
theorem isByRef_enum (payloads : TyList) (linear : Bool) :
    (Ty.enum payloads linear).isByRef = false := by
  simp [Ty.isByRef]
theorem isByRef_slots (elem : Ty) (len : Nat) : (Ty.slots elem len).isByRef = false := by
  simp [Ty.isByRef]

/-! The cells a function's body starts with, one equation for each way a parameter is passed,
which `simp` uses in place of the equations of `entryCells`, so that a parameter of a type
parameter is passed by value when a hypothesis says it is. -/

theorem entryCells_nil (next : Nat) : entryCells [] [] next = some ⟨[], []⟩ := rfl

theorem entryCells_ref (exclusive : Bool) (target : Ty) (tys : List Ty) (v : Val)
    (vs : List Val) (next : Nat) :
    entryCells (.ref exclusive target :: tys) (v :: vs) next =
      (entryCells tys vs (next + 1)).map fun later =>
        ⟨.ref ⟨next, []⟩ :: later.params, v :: later.targets⟩ := rfl

theorem entryCells_slice (exclusive : Bool) (elem : Ty) (tys : List Ty) (elems : List Val)
    (vs : List Val) (next : Nat) :
    entryCells (.slice exclusive elem :: tys) (.agg elems :: vs) next =
      (entryCells tys vs (next + 1)).map fun later =>
        ⟨.slice ⟨next, []⟩ 0 elems.length :: later.params, .agg elems :: later.targets⟩ := rfl

/-- A parameter whose type is not passed by reference starts as its argument, whatever its type,
which is how the Core term of a generic function takes a value of a type parameter. -/
theorem entryCells_byValue {ty : Ty} {tys : List Ty} {v : Val} {vs : List Val} {next : Nat}
    (byValue : ty.isByRef = false) :
    entryCells (ty :: tys) (v :: vs) next =
      (entryCells tys vs next).map fun later => ⟨v :: later.params, later.targets⟩ := by
  cases ty <;> simp_all [entryCells, Ty.isByRef]

end Millipede.Eval

namespace Millipede.Op

/-! The checked operations as equations, which the proof of `f.denote_eq` reads the normal form's
operations with: an operation gives a value exactly when its obligation holds, and the value is
the plain operation's. -/

theorem add_eq_some {α : Type} [Scalar α] [Add α] {a b c : α} :
    add a b = some c ↔ Scalar.toNat a + Scalar.toNat b < Scalar.bound α ∧ a + b = c := by
  unfold add; split <;> simp_all [throw, throwThe, MonadExceptOf.throw] <;> intro h <;> first | omega | exact absurd h ‹_› | exact absurd h (Nat.not_lt.mpr ‹_›)

theorem sub_eq_some {α : Type} [Scalar α] [Sub α] {a b c : α} :
    sub a b = some c ↔ Scalar.toNat b ≤ Scalar.toNat a ∧ a - b = c := by
  unfold sub; split <;> simp_all [throw, throwThe, MonadExceptOf.throw] <;> intro h <;> first | omega | exact absurd h ‹_› | exact absurd h (Nat.not_lt.mpr ‹_›)

theorem mul_eq_some {α : Type} [Scalar α] [Mul α] {a b c : α} :
    mul a b = some c ↔ Scalar.toNat a * Scalar.toNat b < Scalar.bound α ∧ a * b = c := by
  unfold mul; split <;> simp_all [throw, throwThe, MonadExceptOf.throw] <;> intro h <;> first | omega | exact absurd h ‹_› | exact absurd h (Nat.not_lt.mpr ‹_›)

theorem div_eq_some {α : Type} [Scalar α] [Div α] {a b c : α} :
    div a b = some c ↔ Scalar.toNat b ≠ 0 ∧ a / b = c := by
  unfold div; split <;> simp_all [throw, throwThe, MonadExceptOf.throw] <;> intro h <;> first | omega | exact absurd h ‹_› | exact absurd h (Nat.not_lt.mpr ‹_›)

theorem mod_eq_some {α : Type} [Scalar α] [Mod α] {a b c : α} :
    mod a b = some c ↔ Scalar.toNat b ≠ 0 ∧ a % b = c := by
  unfold mod; split <;> simp_all [throw, throwThe, MonadExceptOf.throw] <;> intro h <;> first | omega | exact absurd h ‹_› | exact absurd h (Nat.not_lt.mpr ‹_›)

theorem shl_eq_some {α : Type} [Scalar α] [HShiftLeft α α α] {width : Nat} {a b c : α} :
    shl width a b = some c ↔ Scalar.toNat b < width ∧ a <<< b = c := by
  unfold shl; split <;> simp_all [throw, throwThe, MonadExceptOf.throw] <;> intro h <;> first | omega | exact absurd h ‹_› | exact absurd h (Nat.not_lt.mpr ‹_›)

theorem shr_eq_some {α : Type} [Scalar α] [HShiftRight α α α] {width : Nat} {a b c : α} :
    shr width a b = some c ↔ Scalar.toNat b < width ∧ a >>> b = c := by
  unfold shr; split <;> simp_all [throw, throwThe, MonadExceptOf.throw] <;> intro h <;> first | omega | exact absurd h ‹_› | exact absurd h (Nat.not_lt.mpr ‹_›)

theorem wordToUsize_eq_some {x : UInt64} {c : usize} :
    wordToUsize x = some c ↔ x.toNat ≤ sizeMax ∧ x.toNat = c := by
  unfold wordToUsize; split <;> simp_all [throw, throwThe, MonadExceptOf.throw] <;> intro h <;> first | omega | exact absurd h ‹_› | exact absurd h (Nat.not_lt.mpr ‹_›)

theorem wordToU8_eq_some {x : UInt64} {c : UInt8} :
    wordToU8 x = some c ↔ x.toNat < 256 ∧ x.toUInt8 = c := by
  unfold wordToU8; split <;> simp_all [throw, throwThe, MonadExceptOf.throw] <;> intro h <;> first | omega | exact absurd h ‹_› | exact absurd h (Nat.not_lt.mpr ‹_›)

theorem usizeToU8_eq_some {x : usize} {c : UInt8} :
    usizeToU8 x = some c ↔ x < 256 ∧ x.toUInt8 = c := by
  unfold usizeToU8; split <;> simp_all [throw, throwThe, MonadExceptOf.throw] <;> intro h <;> first | omega | exact absurd h ‹_› | exact absurd h (Nat.not_lt.mpr ‹_›)

theorem idx_eq_some {α : Type} {n : Nat} {a : Arr α n} {i : usize} {c : α} :
    idx a i = some c ↔ ∃ h : i < n, a[i] = c := by
  unfold idx; split <;> simp_all [throw, throwThe, MonadExceptOf.throw] <;> intro h <;> first | omega | exact absurd h ‹_› | exact absurd h (Nat.not_lt.mpr ‹_›)

theorem set_eq_some {α : Type} {n : Nat} {a : Arr α n} {i : usize} {v : α} {c : Arr α n} :
    set a i v = some c ↔ ∃ h : i < n, a.set i v = c := by
  unfold set; split <;> simp_all [throw, throwThe, MonadExceptOf.throw] <;> intro h <;> first | omega | exact absurd h ‹_› | exact absurd h (Nat.not_lt.mpr ‹_›)

end Millipede.Op
