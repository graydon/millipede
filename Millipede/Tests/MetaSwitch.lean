module

public import Millipede.Meta

/-!
# `match` on a scalar

A `match` on a scalar compares the value with the numerals and characters of each arm in turn and
runs the first arm that matches, or the last arm `_`. It is a chain of `if`s, one for each arm,
whose test is an `||` of comparisons, so its translation and proofs are those of `if`.

`sw` is the example of the reference manual, `isBlank` has an arm of three characters, `tailVal`
gives the value of a `match` in tail position and `termVal` is a `match` written as a term.
`assigns` assigns a `let mut` variable in each arm and reads it after the `match`, `firstDigit`
leaves a loop by `return`, `continue` or `break` from the arms of a `match`, `count` assigns a
variable of the loop in its arms, and `ofCall` takes apart the result of a call, which is read
once. The `example`s evaluate each normal form, and the contracts are proved by `mp def`.

The suite catches a seeded bug: `wrong` claims that the arm `'b'` gives 2, where it gives 1, so its
specification is not proved and not declared, and the normal form of `sw` does not give 2 for `'b'`
either. The `#check`s fail when a theorem is not proved.
-/

set_option experimental.vcgen true

namespace Millipede.TestSwitch

mp def sw (c : UInt64) : UInt64 := do
  match c with
  | 'a' | 'b' => return 1
  | 200 => return 2
  | _ => return 3

example : sw 97 = some 1 := by with_unfolding_all decide
example : sw 98 = some 1 := by with_unfolding_all decide
example : sw 200 = some 2 := by with_unfolding_all decide
example : sw 99 = some 3 := by with_unfolding_all decide

example : sw 98 ≠ some 2 := by with_unfolding_all decide

mp def isBlank (c : UInt8) ensures result = (c == 32 || c == 9 || c == 13) : Bool := do
  match c with
  | ' ' | '\t' | '\r' => return true
  | _ => return false

example : isBlank 32 = some true := by with_unfolding_all decide
example : isBlank 9 = some true := by with_unfolding_all decide
example : isBlank 65 = some false := by with_unfolding_all decide

mp def tailVal (c : UInt8) : UInt64 := do
  match c with
  | 1 => 10
  | 2 | 3 => 30
  | _ => 20

example : tailVal 1 = some 10 := by with_unfolding_all decide
example : tailVal 3 = some 30 := by with_unfolding_all decide
example : tailVal 4 = some 20 := by with_unfolding_all decide

mp def termVal (c : UInt8) : UInt64 :=
  match c with
  | 1 => 10
  | _ => 20

example : termVal 1 = some 10 := by with_unfolding_all decide
example : termVal 0 = some 20 := by with_unfolding_all decide

mp def assigns (c : UInt8) ensures result ≤ 31 : UInt64 := do
  let mut r : UInt64 := 0
  match c with
  | 1 => r := 10
  | 'x' => r := 30
  | _ => r := 20
  r +% 1

example : assigns 1 = some 11 := by with_unfolding_all decide
example : assigns 120 = some 31 := by with_unfolding_all decide
example : assigns 7 = some 21 := by with_unfolding_all decide

mp def firstDigit (a : Arr UInt8 4) : UInt64 := do
  for i in 0...<4 do
    match a[i] with
    | '0' | '1' | '2' => return 1
    | ' ' => continue
    | _ => break
  return 0

example : firstDigit (.ofFn fun i => #[32, 32, 49, 32][i]!) = some 1 := by with_unfolding_all decide
example : firstDigit (.ofFn fun i => #[32, 65, 49, 32][i]!) = some 0 := by with_unfolding_all decide

mp def count (a : Arr UInt8 4) : UInt64 := do
  let mut n : UInt64 := 0
  for i in 0...<4 do
    match a[i] with
    | ' ' | '\t' => n := n +% 1
    | 'x' => n := n +% 10
    | _ => n := n +% 0
  n

example : count (.ofFn fun i => #[32, 120, 9, 65][i]!) = some 12 := by with_unfolding_all decide

mp def ofCall (c : UInt8) : UInt64 := do
  match tailVal c with
  | 10 => return 1
  | 30 => return 3
  | _ => return 2

example : ofCall 2 = some 3 := by with_unfolding_all decide
example : ofCall 9 = some 2 := by with_unfolding_all decide

#guard_msgs (drop warning) in
public mp def wrong (c : UInt64) ensures c = 98 → result = 2 : UInt64 := do
  match c with
  | 'a' | 'b' => return 1
  | 200 => return 2
  | _ => return 3

-- the specification of `wrong` is not proved, so it is not declared
/-- error: Unknown constant `Millipede.TestSwitch.wrong.spec` -/
#guard_msgs in
#check wrong.spec

/-- error: a `match` on a scalar ends with an arm `_` -/
#guard_msgs in
mp def noWild (c : UInt8) : UInt64 := do
  match c with
  | 0 => return 1
  | 1 => return 2

/-- error: a `match` on a scalar needs an arm besides `_` -/
#guard_msgs in
mp def onlyWild (c : UInt8) : UInt64 := do
  match c with
  | _ => return 1

#check isBlank.spec
#check assigns.spec
#check firstDigit.denote_eq
#check count.denote_eq
#check ofCall.denote_eq

end Millipede.TestSwitch
