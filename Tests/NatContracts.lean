module

public import Millipede.Meta.MpDef
meta import Millipede.Meta.MpDef

@[expose] public section

/-!
# Tests of words read as naturals in contracts

In a contract a machine word reads as the natural number it stands for. These tests check the
statements that contracts elaborate to, a contract about a sum that is proved without `toNat`, the
explicit modular form `wrap` and the wrapping operators, a predicate written with `contract%`,
and the warning for a subtraction that nothing bounds.

The statement checks catch a seeded bug in the elaborator. Under `mp.contract.seedBug`, `+` of
words is not carried over to naturals, so `x + y` becomes `↑(x + y)` instead of `↑x + ↑y`; the last
section shows that the checks then fail.
-/

namespace Millipede.Tests.NatContracts

open Millipede Std.WP

set_option experimental.vcgen true

/-! ## The statements that contracts elaborate to -/

variable (x y : UInt64) (n : Nat) (b : UInt8) in
section
/-- info: ↑x + ↑y ≤ n : Prop -/
#guard_msgs in #check contract% x + y ≤ n
/-- info: ↑x + ↑y < 2 ^ 64 : Prop -/
#guard_msgs in #check contract% x + y < 2 ^ 64
/-- info: ↑x = ↑y + 1 : Prop -/
#guard_msgs in #check contract% x = y + 1
/-- info: x = y : Prop -/
#guard_msgs in #check contract% x = y
/-- info: ↑b * 2 ≤ 300 : Prop -/
#guard_msgs in #check contract% b * 2 ≤ 300
/-- info: x + 1 = y : Prop -/
#guard_msgs in #check contract% x +% 1 = y
/-- info: ↑(x + 1) ≤ ↑y : Prop -/
#guard_msgs in #check contract% wrap (x + 1) ≤ y
/-- info: ∀ (k : UInt64), ↑k < ↑x → ↑k + 1 ≤ ↑x : Prop -/
#guard_msgs in #check contract% ∀ k : UInt64, k < x → k + 1 ≤ x
/-- info: (if ↑x < ↑y then ↑y - ↑x else 0) ≤ 4 : Prop -/
#guard_msgs in #check contract% (if x < y then (y - x : Nat) else 0) ≤ 4
end

/-! ## A contract about a sum

The `requires` bounds the natural sum, so the plain `+` of the body cannot overflow, and the
`ensures` states the natural sum. Read modulo `2^64`, the `requires` would say `x + y < 0`. -/

mp def sum2 (x y : UInt64) requires x + y < 2 ^ 64 ensures result = x + y : UInt64 := x + y

example : ∀ x y : UInt64, ⦃x.toNat + y.toNat < 2 ^ 64⦄ sum2 x y
    ⦃fun r => r.1.toNat = x.toNat + y.toNat⦄ := sum2.spec

/-- A caller uses the natural statement: the result is at least `x`. -/
mp def sum3 (x : UInt64) requires x ≤ 1000 ensures x ≤ result ∧ result ≤ x + 7 : UInt64 :=
  sum2 x 7

/-! ## The explicit modular form -/

/-- `+%` in a contract is the wrapping sum, which the largest word takes to 0, and the equation
is one of words. -/
mp def nextW (n : UInt64) ensures result = n +% 1 : UInt64 := n +% 1

example : ∀ n : UInt64, ⦃True⦄ nextW n ⦃fun r => r = n + 1⦄ := nextW.spec

example : (nextW 18446744073709551615).run = 0 := by decide

/-! ## A predicate -/

/-- A predicate whose body reads words as naturals. -/
def Twice (k r : UInt64) : Prop := contract% r = k + k ∧ k ≤ 3

example (k r : UInt64) : Twice k r ↔ r.toNat = k.toNat + k.toNat ∧ k.toNat ≤ 3 := Iff.rfl

mp def double (k : UInt64) requires k ≤ 3 ensures Twice k result : UInt64 := k + k

/-! ## A subtraction that nothing bounds -/

/-- warning: the subtraction `↑x - ↑y` in this contract is of naturals, which is 0 when `↑y` exceeds `↑x`, and nothing in the contract bounds it; state `↑y ≤ ↑x`, or write `wrap` around a subtraction of words that is meant to wrap -/
#guard_msgs(warning, drop info) in
mp def gap (x y : UInt64) ensures result ≤ x - y : UInt64 := 0

-- With the bound in the `requires` there is no warning, and the plain `-` is safe.
#guard_msgs(warning, drop info) in
mp def gap2 (x y : UInt64) requires y ≤ x ensures result = x - y : UInt64 := x - y

-- `0 < x` bounds `x - 1`, and an `if` condition bounds the subtraction in its branch.
#guard_msgs(warning, drop info) in
mp def pred1 (x : UInt64) requires 0 < x ensures result + 1 = x ∧ result = x - 1 : UInt64 := x - 1

#guard_msgs(warning, drop info) in
mp def back (x k : UInt64) ensures k < x → result = x - 1 - k : UInt64 :=
  if k < x then x - 1 - k else 0

/-! ## The seeded bug -/

section
set_option mp.contract.seedBug true

/-- info: fun x y => ↑(x + y) ≤ 10 : UInt64 → UInt64 → Prop -/
#guard_msgs in #check fun (x y : UInt64) => contract% x + y ≤ 10

-- The statement of `sum2.spec` is not proved for the buggy elaboration of its contract.
#guard_msgs (drop info) in
mp def sum2b (x y : UInt64) requires x + y < 2 ^ 64 ensures result = x + y : UInt64 := x + y

/--
error: Type mismatch
  sum2b.spec
has type
  ∀ (x y : UInt64), ⦃ ↑(x + y) < 2 ^ 64 ⦄ sum2b x y ⦃ fun r => ↑r.fst = ↑(x + y) ⦄
but is expected to have type
  ∀ (x y : UInt64), ⦃ ↑x + ↑y < 2 ^ 64 ⦄ sum2b x y ⦃ fun r => ↑r.fst = ↑x + ↑y ⦄
-/
#guard_msgs in
example : ∀ x y : UInt64, ⦃x.toNat + y.toNat < 2 ^ 64⦄ sum2b x y
    ⦃fun r => r.1.toNat = x.toNat + y.toNat⦄ := sum2b.spec
end

end Millipede.Tests.NatContracts
