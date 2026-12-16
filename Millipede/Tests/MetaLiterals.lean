module

public import Millipede.Meta

open Millipede

/-!
# Tests of literals

A numeral may be written in hex, binary or octal, with `_` between its digits. A string literal in
a body is the array of its bytes: `"text"` is UTF-8, `#b"…"` is raw bytes and `#x"…"` is hex. A
fill `.replicate n x` is `n` copies of the numeral `x`, and `++` joins literals. Each
function below has a twin, named with `Plain`, that writes the same numerals or the same array as
`#v[…]`, and the examples after them check that each pair has the same Core body. `greeting` also
states its bytes as its contract, which its proof must meet. Outside a body, as in that contract,
`#b"…"` and `#x"…"` are vectors of bytes. The malformed literals are refused, with the error at
the literal.

The suite catches seeded bugs. When `"text"` is expanded to the code point of each character
rather than to its UTF-8 bytes, `greeting` is five bytes long and its type refuses it. When `#x"…"`
reads each pair of digits low digit first, `hex` and its twin differ. When `.replicate _ x` fills
one element fewer than the type leaves, `padded` is seven bytes long and its type refuses it.
-/

set_option experimental.vcgen true

namespace MetaLiterals

#guard_msgs in
mp def greeting (u : Unit) ensures result = #x"68 c3a9 6c6c 6f" : Arr UInt8 6 :=
  "héllo"
mp def greetingPlain (u : Unit) : Arr UInt8 6 := #v[104, 195, 169, 108, 108, 111]

mp def escapes (u : Unit) : Arr UInt8 5 := "a\n\t\"\\"
mp def escapesPlain (u : Unit) : Arr UInt8 5 := #v['a', '\n', '\t', '"', '\\']

mp def raw (u : Unit) : Arr UInt8 4 := #b"\x00\xffA\n"
mp def rawPlain (u : Unit) : Arr UInt8 4 := #v[0, 255, 65, 10]

mp def hex (u : Unit) : Arr UInt8 4 := #x"de ad
  BE ef"
mp def hexPlain (u : Unit) : Arr UInt8 4 := #v[0xde, 0xad, 0xbe, 0xef]

-- with no type written, a literal is an array of `UInt8`
mp def second (u : Unit) : UInt8 := do
  let s := "hi"
  return s[1]
mp def secondPlain (u : Unit) : UInt8 := do
  let s := #v[(104 : UInt8), 105]
  return s[1]

-- a borrowed literal is a slice of a temporary array
mp def size (s : &[UInt8]) : usize := s.len
mp def sizeOf (u : Unit) : usize := size (&"abc")
mp def sizeOfPlain (u : Unit) : usize := do
  let literal := #v[(97 : UInt8), 98, 99]
  size (&literal)

-- a fill copies one numeral, as often as its count or the type expected says
mp def zeros (u : Unit) : Arr UInt64 6 := .replicate 6 0
mp def zerosPlain (u : Unit) : Arr UInt64 6 := #v[0, 0, 0, 0, 0, 0]
mp def padded (u : Unit) : Arr UInt8 8 := #b"ab\x00" ++ #v[7, 'c'] ++ .replicate _ 0xff
mp def paddedPlain (u : Unit) : Arr UInt8 8 := #v[97, 98, 0, 7, 99, 255, 255, 255]
mp def filled (u : Unit) : UInt8 := do
  let s := Vector.replicate 3 'x' ++ "y"
  return s[3]
mp def filledPlain (u : Unit) : UInt8 := do
  let s := #v[(120 : UInt8), 120, 120, 121]
  return s[3]

-- numerals in hex, binary and octal, with `_` between digits
mp def numerals (u : Unit) : UInt64 := 0xffff_ffff +% 0b1010 +% 0o17 +% 1_000_000
mp def numeralsPlain (u : Unit) : UInt64 := 4294967295 +% 10 +% 15 +% 1000000

example : numerals.core.body = numeralsPlain.core.body := by with_unfolding_all rfl
example : greeting.core.body = greetingPlain.core.body := by with_unfolding_all rfl
example : escapes.core.body = escapesPlain.core.body := by with_unfolding_all rfl
example : raw.core.body = rawPlain.core.body := by with_unfolding_all rfl
example : hex.core.body = hexPlain.core.body := by with_unfolding_all rfl
example : second.core.body = secondPlain.core.body := by with_unfolding_all rfl
example : sizeOf.core.body = sizeOfPlain.core.body := by with_unfolding_all rfl
example : zeros.core.body = zerosPlain.core.body := by with_unfolding_all rfl
example : padded.core.body = paddedPlain.core.body := by with_unfolding_all rfl
example : filled.core.body = filledPlain.core.body := by with_unfolding_all rfl

-- outside a body, `#b"…"` and `#x"…"` are vectors of bytes, and a fill is Lean's own
example : #b"A\x01" = (#v[65, 1] : Vector UInt8 2) := rfl
example : #b"ab\x00" ++ (#v[7, 99] : Vector UInt8 2) ++ Vector.replicate 3 (0xff : UInt8) =
    #v[97, 98, 0, 7, 99, 255, 255, 255] := rfl
example : #x"4101" = #b"A\x01" := rfl

/-- error: this literal has 3 bytes, but Arr UInt8 4 has 4 -/
#guard_msgs in
mp def short (u : Unit) : Arr UInt8 4 := "abc"

/-- error: a string literal is an array of bytes, but Arr UInt64 3 is expected -/
#guard_msgs in
mp def words (u : Unit) : Arr UInt64 3 := "abc"

/-- error: a string literal needs at least one byte -/
#guard_msgs in
mp def empty (u : Unit) : Arr UInt8 1 := ""

/-- error: `.replicate _ x` takes its count from the array type expected -/
#guard_msgs in
mp def unsized (u : Unit) : UInt8 := do
  let s := .replicate _ 1
  return s[0]

/-- error: `replicate` copies a numeral or a character -/
#guard_msgs in
mp def copies (u : Unit) (b : UInt8) : Arr UInt8 2 := .replicate 2 b

/-- error: `++` joins string literals, `#v[…]` and `.replicate n x` -/
#guard_msgs in
mp def joins (a : Arr UInt8 2) : Arr UInt8 4 := a ++ "xy"

/-- error: `g` is not a hex digit -/
#guard_msgs in
mp def notHex (u : Unit) : Arr UInt8 1 := #x"0g"

/-- error: a hex string has an even number of digits, but this one has 3 -/
#guard_msgs in
mp def odd (u : Unit) : Arr UInt8 2 := #x"abc"

/-- error: a byte string holds only ASCII characters; write any other byte as `\xNN` -/
#guard_msgs in
mp def notAscii (u : Unit) : Arr UInt8 2 := #b"é"

/-- error: a byte string holds no character above `\xff`, which is not a byte -/
#guard_msgs in
mp def wide (u : Unit) : Arr UInt8 1 := #b"\u0100"

end MetaLiterals

/-! ### MetaSwitch -/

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
