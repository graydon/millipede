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
