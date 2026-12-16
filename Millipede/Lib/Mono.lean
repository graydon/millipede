module

public import Millipede.Meta

/-!
# Monotone counters and budgets

A `Mono` is a counter that only rises, which gives fresh identifiers, epochs and high-water marks.
It changes only through `Mono.incr`, which adds one with the obligation that the sum fits, and
`Mono.raise`, which keeps the larger of the counter and a value, so every function lent one
publishes in `f.keeps` that the counter after the call is at least the counter before it. An
identifier taken from the counter before an increment is therefore below every later value of the
counter, and no invariant has to say so.

A `Budget` only falls, as a per-step work limit or a rate limiter's tokens do. It changes only
through `Budget.spend`, which takes away at most what is left, so a function lent a budget
publishes that it spent some of it and never refilled it, and a caller that hands one budget to
several callees in turn knows by transitivity that together they spent at most what it held.
-/

set_option experimental.vcgen true

namespace Millipede

/-- A counter that only rises. This is data, one word. -/
public structure Mono where
  /-- the count -/
  val : UInt64
  deriving Data

-- add one to the counter, which must be below the largest word
public mp def Mono.incr (m : &mut Mono) requires m.val < 18446744073709551615
    ensures m'.val.toNat = m.val.toNat + 1 : Unit := do
  m.val := m.val + 1

-- raise the counter to `v` when it is below `v`
public mp def Mono.raise (m : &mut Mono) (v : UInt64)
    ensures m.val.toNat ≤ m'.val.toNat ∧ v ≤ m'.val.toNat :
    Unit := do
  if m.val < v then
    m.val := v

mp guard Mono ops [Mono.incr, Mono.raise] rel fun a b => a.val.toNat ≤ b.val.toNat

/-- A budget that only falls. This is data, one word. -/
public structure Budget where
  /-- what is left to spend -/
  left : UInt64
  deriving Data

-- spend `k` of the budget, which must hold at least `k`
public mp def Budget.spend (b : &mut Budget) (k : UInt64) requires k ≤ b.left.toNat
    ensures b'.left.toNat + k = b.left.toNat : Unit := do
  b.left := b.left - k

mp guard Budget ops [Budget.spend] rel fun a b => b.left.toNat ≤ a.left.toNat

end Millipede

mp unit
