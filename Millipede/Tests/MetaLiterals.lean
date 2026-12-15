module

public import Millipede.Meta
open Millipede

/-!
# Tests of literals

A numeral may be written in hex, binary or octal, with `_` between its digits. A string literal in
a body is the array of its bytes: `"text"` is UTF-8, `#b"…"` is raw bytes and `#x"…"` is hex. Each
function below has a twin, named with `Plain`, that writes the same numerals or the same array as
`#v[…]`, and the examples after them check that each pair has the same Core body. `greeting` also
states its bytes as its contract, which its proof must meet. Outside a body, as in that contract,
`#b"…"` and `#x"…"` are vectors of bytes. The malformed literals are refused, with the error at
the literal.

The suite catches seeded bugs. When `"text"` is expanded to the code point of each character
rather than to its UTF-8 bytes, `greeting` is five bytes long and its type refuses it. When `#x"…"`
reads each pair of digits low digit first, `hex` and its twin differ.
-/

set_option experimental.vcgen true

@[expose] public section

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

-- outside a body, `#b"…"` and `#x"…"` are vectors of bytes
example : #b"A\x01" = (#v[65, 1] : Vector UInt8 2) := rfl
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
