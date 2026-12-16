module

public import Millipede.Meta

/-!
# Loop invariants written at the loop

Each loop here states its invariant in an `invariant` clause, and each proof addresses the goals
that `mp_vcgen` leaves by where they come from, `loop_step`, `loop_exit` and so on, rather than by
the number `vcgen` gives them.

`Before.total` and `After.total` are one function before and after an edit that adds a call and
a subtraction ahead of the loop, and the two proofs are the same text. `vcgen` numbers the goals
in the order it meets them, and the edit adds two goals ahead of the loop's, so the goal that is
`vc4` before the edit, an iteration's, is `vc5` after it, and a proof that named it `vc4` would
address another goal.

`firstAtLeast` leaves its loop by `return`, so its invariant states the result, and `count`
carries two variables and calls a function whose precondition is a goal of its own, named
`pre.Millipede.TestInvariant.bump`.

The suite catches seeded bugs: an invariant that an iteration does not keep leaves `wrong.spec`
unproved, `mp_case` with a name that no goal has fails, and a `decreasing` clause is refused.
-/

set_option experimental.vcgen true

namespace Millipede.TestInvariant

open Millipede

-- a step that the caller keeps below its bound
mp def bump (c : UInt64) requires c < 1000 ensures result = c + 1 : UInt64 := c + 1

-- `total` as first written
namespace Before

set_option mp.autoProve false in
mp def total (n : usize) ensures result = 3 * min n 1000 : UInt64 := do
  let mut s : UInt64 := 0
  for i in 0...<min n 1000 invariant pref _ => s'.toNat = 3 * min pref.length n do
    s := s + 3
  s

mp prove total by
  mp_vcgen
  mp_case loop_step obligation.loop_step =>
    have := Range.split_usize hsplit
    simp_all [Range.toList] <;> omega
  mp_case loop_exit => simp_all [Range.toList, total.Post]
  all_goals grind [bump.Pre, bump.Post]

end Before

-- `total` after an edit that adds a call and a subtraction before the loop, each with a goal
namespace After

set_option mp.autoProve false in
mp def total (n : usize) ensures result = 3 * min n 1000 : UInt64 := do
  let t := bump 5
  let mut s : UInt64 := t - 6
  for i in 0...<min n 1000 invariant pref _ => s'.toNat = 3 * min pref.length n do
    s := s + 3
  s

mp prove total by
  mp_vcgen
  mp_case loop_step obligation.loop_step =>
    have := Range.split_usize hsplit
    simp_all [Range.toList] <;> omega
  mp_case loop_exit => simp_all [Range.toList, total.Post]
  all_goals grind [bump.Pre, bump.Post]

end After

set_option mp.autoProve false in
mp def firstAtLeast (xs : &(Arr UInt64 16)) (k : UInt64)
    ensures (∀ i, result = ok i → i < 16 ∧ k ≤ xs[i]!.toNat) ∧
      (result = err () → ∀ x ∈ xs.toList, x.toNat < k) : Result Unit usize := do
  -- the elements before the current one are below `k`, until one is found
  for i in 0...<16 invariant pref _ =>
      (result = none → ∀ j < pref.length, xs[j]!.toNat < k.toNat) ∧
      ∀ r, result = some r → ∃ i, r = ok i ∧ i < 16 ∧ k.toNat ≤ xs[i]!.toNat do
    if k ≤ xs[i] then
      return ok i
  return err ()

mp prove firstAtLeast by
  mp_vcgen
  mp_case loop_step obligation.loop_step =>
    have := Range.split_usize hsplit
    simp_all
    grind
  mp_case loop_exit =>
    simp_all [Range.toList, firstAtLeast.Post]
    grind [Vector.mem_iff_getElem]
  all_goals grind

set_option mp.autoProve false in
mp def count (n : usize) (k : UInt64) ensures result ≤ min n 100 : UInt64 := do
  let mut below : UInt64 := 0
  let mut seen : UInt64 := 0
  for i in 0...<min n 100 invariant pref _ =>
      below'.toNat ≤ seen'.toNat ∧ seen'.toNat = min pref.length n do
    seen := bump seen
    if i.toUInt64 < k then
      below := bump below
  below

mp prove count by
  mp_vcgen
  mp_case pre.Millipede.TestInvariant.bump =>
    have := Range.split_usize hsplit
    simp_all [bump.Pre, sizeMax]
    omega
  mp_case loop_step obligation.loop_step =>
    have := Range.split_usize hsplit
    simp_all [bump.Post, Range.toList, sizeMax]
    omega
  mp_case loop_exit => simp_all [Range.toList, count.Post]; omega
  all_goals grind

/-! The seeded bugs. -/

-- an iteration adds 3 and the invariant says 2, so `loop_step` is false and the proof of `total`
-- fails
set_option mp.autoProve false in
public mp def wrong (n : usize) ensures result = 3 * min n 1000 : UInt64 := do
  let mut s : UInt64 := 0
  for i in 0...<min n 1000 invariant pref _ => s'.toNat = 2 * min pref.length n do
    s := s + 3
  s

#guard_msgs (drop error) in
mp prove wrong by
  mp_vcgen
  mp_case loop_step obligation.loop_step =>
    have := Range.split_usize hsplit
    simp_all [Range.toList] <;> omega
  mp_case loop_exit => simp_all [Range.toList, wrong.Post]
  all_goals grind

-- the specification of `wrong` is not proved, so it is not declared
/-- error: Unknown constant `Millipede.TestInvariant.wrong.spec` -/
#guard_msgs in
#check wrong.spec

-- no goal is named `loop_body`, so `mp_case` refuses the name
set_option mp.autoProve false in
public mp def totalAgain (n : usize) ensures result = 3 * min n 1000 : UInt64 := do
  let mut s : UInt64 := 0
  for i in 0...<min n 1000 invariant pref _ => s'.toNat = 3 * min pref.length n do
    s := s + 3
  s

/--
error: `Millipede.TestInvariant.totalAgain.spec` is not proved: no goal is named [loop_body]; the goals are named [loop_entry.i,
 loop_step.i.then,
 loop_step.i.else,
 obligation.loop_step.i.else,
 loop_exit.i]
-/
#guard_msgs in
mp prove totalAgain by
  mp_vcgen
  mp_case loop_body => grind
  all_goals grind

/-- error: a Millipede loop takes no `decreasing` clause, because its bound ends it -/
#guard_msgs in
mp def ends (n : usize) : UInt64 := do
  let mut s : UInt64 := 0
  for i in 0...<n decreasing n - i do
    s := s +% 1
  s

end Millipede.TestInvariant
