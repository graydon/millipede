module

public import Millipede.Meta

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

set_option experimental.vcgen true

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
          | Kind.digit d =>
            Branch.arm "digit"
              (have y := y + d;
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
