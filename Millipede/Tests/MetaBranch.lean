module

public import Millipede.Meta

/-!
# Goals named by the branches they take

`mp_vcgen` names each goal by the branches of `match` and `if` that its path takes after the part
of the proof it falls in, so `post.half_ok.then` is the postcondition reached through the arm `ok`
of a `match` on a call of `half` and then the branch `then` of an `if`. A proof that addresses
goals by these names keeps working when an edit adds a statement ahead of the branches or a branch
inside another arm.

`Before.classify` and `After.classify` are one function before and after an edit that adds a call
ahead of the `match` and an `if` inside its arm `err`, and the two proofs are the same text.
`vcgen` numbers the goals in the order it meets them, and the call adds a goal ahead of the
`match`, so the edit gives every goal of the arm `ok` a new number while its name stays. The
proofs use the hypotheses' names, `h_half` for the postcondition of `half`, `h_half_ok` for the
equation of the arm and `h_then` and `h_else` for the test of the `if`, which the edit leaves as they were.
`quarter` calls `half` twice on one path, whose postconditions are `h_half` and `h_half_2`.

The suite catches seeded bugs: a branch that gives the wrong value leaves `wrong.spec` unproved,
`mp_case` with a path that no goal takes fails and lists the names the goals have, and a proof
that names a hypothesis the path does not have fails.
-/

set_option experimental.vcgen true

namespace Millipede.TestBranch

open Millipede

-- half of an even word, or `err` for an odd one
public mp def half (x : UInt64)
    ensures (∀ h, result = ok h → x = 2 * h.toNat) ∧ (result = err () → x % 2 = 1) :
    Result Unit UInt64 := do
  if x % 2 == 0 then return ok (x / 2)
  return err ()

-- a step that the caller keeps below its bound
mp def bump (c : UInt64) requires c < 1000 ensures result = c + 1 : UInt64 := c + 1

-- `classify` as first written
namespace Before

set_option mp.autoProve false in
mp def classify (x : UInt64) (big : Bool)
    ensures (x % 2 = 1 → 2 ≤ result) ∧ (x % 2 = 0 → (result = 0 ↔ x < 20)) :
    UInt64 := do
  match half x with
  | err _ => return 2
  | ok h =>
    if h < 10 then return 0
    return 1

mp prove classify by
  mp_vcgen
  -- an odd word
  mp_case post.half_err => simp_all [classify.Post, half.Post]
  -- an even word whose half is below 10, and one whose half is not
  case post.half_ok.then =>
    have := h_half.1 _ h_half_ok
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h_then
    simp_all [classify.Post]; omega
  case post.half_ok.else =>
    have := h_half.1 _ h_half_ok
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h_else
    simp_all [classify.Post]; omega
  all_goals grind [half.Pre, bump.Pre]

end Before

-- `classify` after an edit that adds a call before the `match` and an `if` in the arm `err`
namespace After

set_option mp.autoProve false in
mp def classify (x : UInt64) (big : Bool)
    ensures (x % 2 = 1 → 2 ≤ result) ∧ (x % 2 = 0 → (result = 0 ↔ x < 20)) :
    UInt64 := do
  let _ := bump 7
  match half x with
  | err _ =>
    if big then return 3
    return 2
  | ok h =>
    if h < 10 then return 0
    return 1

mp prove classify by
  mp_vcgen
  -- an odd word
  mp_case post.half_err => simp_all [classify.Post, half.Post]
  -- an even word whose half is below 10, and one whose half is not
  case post.half_ok.then =>
    have := h_half.1 _ h_half_ok
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h_then
    simp_all [classify.Post]; omega
  case post.half_ok.else =>
    have := h_half.1 _ h_half_ok
    simp only [decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at h_else
    simp_all [classify.Post]; omega
  all_goals grind [half.Pre, bump.Pre]

end After

-- a quarter of a word divisible by four, which calls `half` twice on the path of `ok`
set_option mp.autoProve false in
mp def quarter (x : UInt64) ensures ∀ q, result = ok q → x = 4 * q.toNat : Result Unit UInt64 := do
  match half x with
  | err e => return err e
  | ok h =>
    match half h with
    | err e => return err e
    | ok q => return ok q

mp prove quarter by
  mp_vcgen
  case post.half_ok.half_ok =>
    have := h_half.1 _ h_half_ok
    have := h_half_2.1 _ h_half_ok_2
    simp_all [quarter.Post]
    omega
  all_goals simp_all [quarter.Post, half.Pre]

/-! The seeded bugs. -/

-- the arm `ok` answers 1 for a small half, so `post.half_ok.then` is false
set_option mp.autoProve false in
public mp def wrong (x : UInt64) (big : Bool)
    ensures (x % 2 = 1 → 2 ≤ result) ∧ (x % 2 = 0 → (result = 0 ↔ x < 20)) :
    UInt64 := do
  match half x with
  | err _ => return 2
  | ok h =>
    if h < 10 then return 1
    return 1

#guard_msgs (drop error) in
mp prove wrong by
  mp_vcgen
  mp_case post => obtain ⟨hok, herr⟩ := ‹half.Post _ _›
  mp_case post.half_err => simp_all [wrong.Post]
  case post.half_ok.then =>
    have := hok _ ‹_›
    simp_all [wrong.Post, UInt64.lt_iff_toNat_lt] <;> omega
  case post.half_ok.else =>
    have := hok _ ‹_›
    simp_all [wrong.Post, UInt64.lt_iff_toNat_lt] <;> omega
  all_goals simp_all [half.Pre]

/-- error: Unknown constant `Millipede.TestBranch.wrong.spec` -/
#guard_msgs in
#check wrong.spec

-- a single call of `half` on the path names no second postcondition
set_option mp.autoProve false in
public mp def once (x : UInt64) ensures ∀ q, result = ok q → x = 2 * q.toNat : Result Unit UInt64 := do
  match half x with
  | err e => return err e
  | ok h => return ok h

#guard_msgs (drop error) in
mp prove once by
  mp_vcgen
  case post.half_ok => exact fun _ hq => by cases hq; exact h_half_2.1 _ h_half_ok
  all_goals simp_all [once.Post, half.Pre]

/-- error: Unknown constant `Millipede.TestBranch.once.spec` -/
#guard_msgs in
#check once.spec

-- no path takes the arm `none`, so `mp_case` refuses the name and lists those that the goals have
set_option mp.autoProve false in
public mp def again (x : UInt64) (big : Bool)
    ensures (x % 2 = 1 → 2 ≤ result) ∧ (x % 2 = 0 → (result = 0 ↔ x < 20)) :
    UInt64 := do
  match half x with
  | err _ => return 2
  | ok h =>
    if h < 10 then return 0
    return 1

/--
error: `Millipede.TestBranch.again.spec` is not proved: no goal is named [half_none]; the goals are named [pre.Millipede.TestBranch.half,
 post.half_ok.then,
 post.half_ok.else,
 post.half_err]
-/
#guard_msgs in
mp prove again by
  mp_vcgen
  mp_case half_none => simp_all
  all_goals simp_all

-- the names are erased: the normal form is the denotation and the core term is unchanged
#check (Before.classify.denote_eq : Before.classify.DenoteEq)
#check (After.classify.denote_eq : After.classify.DenoteEq)

end Millipede.TestBranch

/-! ### MetaInvariant -/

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

/-! ### MetaJoin -/

/-!
# Specifications of `if`s in sequence

`mp def` proves the specification of each function here, which the `#check`s confirm. A statement
after an `if` is verified once, from the `if`'s result: `clamp` has an `if` whose result the
postcondition bounds, `useInBranch` calls `clamp` in a branch and adds to its result after the
`if`, and `twelve` has twelve `if`s in sequence, which verified once per path would be 4096 paths.
In `leaveLoop` a branch of a joined `if` inside a loop may `break` or `continue`, and its
`denote_eq` and `safe` come from the translation as well. A `match` joins as an `if` does, and
`step`'s trace shows its normal form, one Lean `match` whose arms reach a single join.

The suite catches a seeded bug: without the join rule `Spec.bind_ite`, the proof of
`twelve.spec` runs out of heartbeats and its `#check` fails, and when `grind` put its proofs in
auxiliary theorems, `checkSealed` refused `useInBranch.spec`, whose statements named `clamp`.
When `Meta/Translate.lean` copied what follows a `match` of three arms that fall through into each
arm, `step`'s trace gave three copies of `ok (y + 1)` and its `#guard_msgs` failed.
-/


namespace Millipede.TestJoin

mp def clamp (x : UInt64) (y : UInt64) ensures result ≤ 202 : UInt64 := do
  let mut a := x
  let mut b := y
  if a < 100 then
    a := a +% 1
  else
    a := 100
  if b < 100 then
    b := b +% 1
  else
    b := 100
  a + b

mp def useInBranch (x : UInt64) ensures result ≤ 405 : UInt64 := do
  let mut a : UInt64 := 0
  if x < 50 then
    a := clamp x 3
  else
    a := 7
  a + clamp x x

mp def twelve (x : UInt64) (y : UInt64) : UInt64 := do
  let mut a := x
  let mut b := y
  if a < 100 then
    a := a +% b
  else
    b := b ^^^ 100
  if a < 137 then
    a := a +% b
  else
    b := b ^^^ 137
  if a < 174 then
    a := a +% b
  else
    b := b ^^^ 174
  if a < 211 then
    a := a +% b
  else
    b := b ^^^ 211
  if a < 248 then
    a := a +% b
  else
    b := b ^^^ 248
  if a < 285 then
    a := a +% b
  else
    b := b ^^^ 285
  if a < 322 then
    a := a +% b
  else
    b := b ^^^ 322
  if a < 359 then
    a := a +% b
  else
    b := b ^^^ 359
  if a < 396 then
    a := a +% b
  else
    b := b ^^^ 396
  if a < 433 then
    a := a +% b
  else
    b := b ^^^ 433
  if a < 470 then
    a := a +% b
  else
    b := b ^^^ 470
  if a < 507 then
    a := a +% b
  else
    b := b ^^^ 507
  a +% b

mp def leaveLoop (n : UInt64) : UInt64 := do
  let mut c : UInt64 := 0
  let mut d : UInt64 := 0
  for j in (0 : UInt64)...<8 do
    if j < n then
      c := c +% 1
      if c == 5 then break
      if j == 2 then continue
    else
      c := c +% 2
    d := d +% c
  c +% d

/-- A token kind, an enum with a payload in one constructor. This is data. -/
public inductive Kind where
  | paren
  | digit (d : UInt64)
  | other
  deriving Data

-- a `match` whose arms fall through joins like an `if`, and an arm that returns leaves the join
/--
trace: [mp.translate] Millipede.TestJoin.step: the normal form fun k x =>
      have y := x;
      do
      let p ←
        match k with
          | Kind.paren =>
            Branch.arm "paren"
              (have y := y + 1;
              pure (Sum.inr (), y))
          | Kind.digit y0 =>
            Branch.arm "digit"
              (have y := y + y0;
              pure (Sum.inr (), y))
          | Kind.other => Branch.arm "other" (pure (Sum.inl (err ()), y))
      have y : UInt64 := p.snd
      Loop.afterIf p.fst (fun x => pure x) fun x => pure (ok (y + 1))
-/
#guard_msgs in
set_option trace.mp.translate true in
public mp def step (k : Kind) (x : UInt64) ensures result ≠ err () → k ≠ .other :
    Result Unit UInt64 := do
  let mut y := x
  match k with
  | .paren => y := y +% 1
  | .digit d => y := y +% d
  | .other => return err ()
  ok (y +% 1)

#check clamp.spec
#check useInBranch.spec
#check twelve.spec
#check leaveLoop.spec
#check (step.denote_eq : step.DenoteEq)
#check (leaveLoop.denote_eq : leaveLoop.DenoteEq)
#check (leaveLoop.safe : leaveLoop.SafeGoal)

end Millipede.TestJoin
