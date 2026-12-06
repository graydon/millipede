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

@[simp] theorem branch_decide {α : Type} (p : Prop) [Decidable p] (yes no : Option α) :
    branch (some (if p then 1 else 0)) yes no = if p then yes else no := by
  by_cases h : p <;> simp [branch, h]

@[simp] theorem branch_one {α : Type} (yes no : Option α) : branch (some 1) yes no = yes := rfl
@[simp] theorem branch_zero {α : Type} (yes no : Option α) : branch (some 0) yes no = no := rfl

/-- A number below `2^32` is below the size of a word of every target, so a size of the normal
form, which the obligations keep below `2^32`, is a size of the Core term too. -/
theorem lt_pow_bits (width : Width) {n : Nat} (h : n < 2 ^ 32) : n < 2 ^ width.bits := by
  rcases width.valid with hw | hw <;> rw [hw] <;> omega

/-- A number at most `2^32 - 1` is at most the largest size of every target. -/
theorem le_width_max (width : Width) {n : Nat} (h : n ≤ 2 ^ 32 - 1) : n ≤ width.max := by
  unfold Width.max
  rcases width.valid with hw | hw <;> rw [hw] <;> omega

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
