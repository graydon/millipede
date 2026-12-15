module

public import Millipede.Examples.WgNoise
public import Millipede.Examples.WgRoute

/-!
# Spans and values of the WireGuard peer's configuration

The parser of `Examples/WgConfig.lean` reads its file as a buffer of `textSize` bytes and works on
spans of it, the bytes from a position `a` up to a position `b`. This module holds the functions
that find bytes in a span, trim it and compare it with a name, and those that read a value from a
span: a key of 44 characters of base64, a decimal number, an IPv4 address, an IPv6 address, and an
endpoint, an IPv4 address and a port.

Every function is safe on every input: each reads only inside the bounds it is given, which a
precondition keeps inside the buffer. A function that reads a value gives a number that no value
has, or false, when the span is not one.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib

/-- The size of the buffer the configuration is read into, room for an interface and 16 peers. -/
public abbrev textSize : Nat := 8192

/-- What a parser of a number gives for text that is not one. -/
public abbrev notNumber : Nat := 0xFFFFFFFFFFFFFFFF

/-! ## Spans of text -/

-- Whether `c` is a space, a tab or a carriage return.
mp def isBlank (c : UInt8) : Bool := c == 32 || c == 9 || c == 13

-- The position of the first byte `ch` in bytes `a` to `b` of `t`, or `b`.
mp def findByte (t : &Arr UInt8 textSize) (a : usize) (b : usize) (ch : UInt8)
    requires a ≤ b ∧ b ≤ textSize ensures a ≤ result ∧ result ≤ b : usize := do
  for k in 0...<min (b - a) textSize invariant _ _ => ∀ r, result = some r → a ≤ r ∧ r ≤ b do
    if t[a + k] == ch then
      return a + k
  return b

-- The position of the first byte in bytes `a` to `b` of `t` that is not blank, or `b`.
mp def skipBlank (t : &Arr UInt8 textSize) (a : usize) (b : usize)
    requires a ≤ b ∧ b ≤ textSize ensures a ≤ result ∧ result ≤ b : usize := do
  for k in 0...<min (b - a) textSize invariant _ _ => ∀ r, result = some r → a ≤ r ∧ r ≤ b do
    if !isBlank t[a + k] then
      return a + k
  return b

-- The end of bytes `a` to `b` of `t` without the blanks that end them.
mp def trimEnd (t : &Arr UInt8 textSize) (a : usize) (b : usize)
    requires a ≤ b ∧ b ≤ textSize ensures a ≤ result ∧ result ≤ b : usize := do
  let mut stop := b
  let mut done := false
  for _ in 0...<min (b - a) textSize invariant _ _ => a ≤ stop' ∧ stop' ≤ b do
    if !done && stop > a then
      if isBlank t[stop - 1] then
        stop := stop - 1
      else
        done := true
  return stop

-- The ASCII letter `c` in lower case, and any other byte as it is.
mp def lower (c : UInt8) : UInt8 := if c ≥ 65 && c ≤ 90 then c + 32 else c

-- Whether bytes `a` to `b` of `t` are `name`, which is in lower case, in any case.
mp def spanIs (t : &Arr UInt8 textSize) (a : usize) (b : usize) (name : &[UInt8])
    requires a ≤ b ∧ b ≤ textSize : Bool := do
  if b - a != name.len then
    return false
  let mut same := true
  for i in 0...<min name.len textSize do
    if a + i < b && lower t[a + i] != name[i] then
      same := false
  return same

/-! ## Keys and numbers -/

-- The value of the base64 digit `c`, or 64 when it is not one.
mp def b64Val (c : UInt8) ensures result ≤ 64 : UInt64 := do
  if c ≥ 65 && c ≤ 90 then return c.toUInt64 - 65
  if c ≥ 97 && c ≤ 122 then return c.toUInt64 - 71
  if c ≥ 48 && c ≤ 57 then return c.toUInt64 + 4
  if c == 43 then return 62
  if c == 47 then return 63
  return 64

-- The 24 bits of the four base64 digits at `pos` of `t`, or a number of at least `2^24` when one
-- of them is not a digit.
mp def b64Quad (t : &Arr UInt8 textSize) (pos : usize) requires pos + 4 ≤ textSize : UInt64 := do
  let v0 := b64Val t[pos]
  let v1 := b64Val t[pos + 1]
  let v2 := b64Val t[pos + 2]
  let v3 := b64Val t[pos + 3]
  if v0 == 64 || v1 == 64 || v2 == 64 || v3 == 64 then
    return 0x1000000
  return (v0 <<< 18) ||| (v1 <<< 12) ||| (v2 <<< 6) ||| v3

-- Decode the key of 44 base64 characters, the last `=`, in bytes `a` to `b` of `t` into `out`:
-- false when they are not one.
mp def parseKey (t : &Arr UInt8 textSize) (a : usize) (b : usize) (out : &mut Arr UInt8 32)
    requires a ≤ b ∧ b ≤ textSize : Bool := do
  if b - a != 44 then
    return false
  if t[a + 43] != 61 then
    return false
  let mut ok := true
  for g in 0...<10 do
    let w := b64Quad (&t) (a + 4 * g)
    if w ≥ 0x1000000 then
      ok := false
    out[3 * g] := lowByte (w >>> 16)
    out[3 * g + 1] := lowByte (w >>> 8)
    out[3 * g + 2] := lowByte w
  let v0 := b64Val t[a + 40]
  let v1 := b64Val t[a + 41]
  let v2 := b64Val t[a + 42]
  if v0 == 64 || v1 == 64 || v2 == 64 || v2 % 4 != 0 then
    return false
  let w := (v0 <<< 12) ||| (v1 <<< 6) ||| v2
  out[30] := lowByte (w >>> 10)
  out[31] := lowByte (w >>> 2)
  return ok

-- The decimal number in bytes `a` to `b` of `t` when it is at most `max`, below `2^60`, and
-- `notNumber` otherwise.
mp def parseNum (t : &Arr UInt8 textSize) (a : usize) (b : usize) (max : UInt64)
    requires a ≤ b ∧ b ≤ textSize ∧ max < 2 ^ 60 : UInt64 := do
  let mut v : UInt64 := 0
  let mut ok := a < b
  for k in 0...<min (b - a) textSize do
    let c := t[a + k]
    if c < 48 || c > 57 || v > max then
      ok := false
    else
      v := v * 10 + (c - 48).toUInt64
  if !ok || v > max then
    return 0xFFFFFFFFFFFFFFFF
  return v

/-! ## Addresses -/

-- The IPv4 address written as four decimal numbers joined by dots in bytes `a` to `b` of `t`, or
-- `notNumber`.
mp def parseIp (t : &Arr UInt8 textSize) (a : usize) (b : usize)
    requires a ≤ b ∧ b ≤ textSize : UInt64 := do
  let mut v : UInt64 := 0
  let mut octet : UInt64 := 0
  let mut digits : UInt64 := 0
  let mut dots : UInt64 := 0
  let mut ok := true
  for k in 0...<min (b - a) textSize do
    let c := t[a + k]
    if c == 46 then
      if digits == 0 || dots ≥ 3 || octet > 255 then
        ok := false
      v := (v *% 256) +% octet
      octet := 0
      digits := 0
      dots := dots +% 1
    else if c ≥ 48 && c ≤ 57 && digits < 3 then
      octet := octet *% 10 +% (c - 48).toUInt64
      digits := digits + 1
    else
      ok := false
  if !ok || digits == 0 || dots != 3 || octet > 255 then
    return 0xFFFFFFFFFFFFFFFF
  return (v *% 256) +% octet

-- The value of the hexadecimal digit `c`, in either case, or 16 when it is not one.
mp def hexVal (c : UInt8) ensures result ≤ 16 : UInt64 := do
  if c ≥ 48 && c ≤ 57 then return c.toUInt64 - 48
  if c ≥ 97 && c ≤ 102 then return c.toUInt64 - 87
  if c ≥ 65 && c ≤ 70 then return c.toUInt64 - 55
  return 16

/-- The state of reading the groups of an IPv6 address, one character at a time. This is data. -/
public structure GroupRead where
  /-- the number of groups read -/
  n : UInt64
  /-- the value of the group being read -/
  cur : UInt64
  /-- the number of its digits -/
  count : UInt64
  /-- the number of colons just read -/
  run : UInt64
  /-- the number of groups before the `::` that stands for zero groups, or 8 when there is none -/
  gap : UInt64
  /-- whether the characters read so far may begin an address -/
  ok : Bool
  deriving Data

-- Close the group being read into `groups`, or note that there is no room for it.
mp def closeGroup (s : &mut GroupRead) (groups : &mut Arr UInt64 8) : Unit := do
  if s.n < 8 then
    groups[s.n.toUsize] := s.cur
    s.n := s.n + 1
  else
    s.ok := false

-- Read a colon: it closes the group before it, or makes the `::` with the colon before it, and a
-- third colon in a row or a second `::` is not an address.
mp def takeColon (s : &mut GroupRead) (groups : &mut Arr UInt64 8) : Unit := do
  if s.run == 0 then
    closeGroup (&mut s) (&mut groups)
  else if s.run == 1 && s.gap == 8 && s.n < 8 then
    s.gap := s.n
  else
    s.ok := false
  s.cur := 0
  s.count := 0
  s.run := s.run +% 1

-- Read a character of value `v`, which `hexVal` gave: a hexadecimal digit adds to the group, of
-- at most four digits.
mp def takeDigit (s : &mut GroupRead) (v : UInt64) : Unit := do
  if v == 16 || s.count ≥ 4 then
    s.ok := false
  s.cur := (s.cur *% 16) +% v
  s.count := s.count +% 1
  s.run := 0

-- Read the groups of the IPv6 address in bytes `a` to `b` of `t`, up to eight groups of one to
-- four hexadecimal digits joined by colons, into `groups`, and the count of groups and the place
-- of the `::` into `s`, whose `ok` says whether the span is such a list. A leading `::` is taken
-- before the loop, so inside it a colon always follows a group or another colon.
mp def readGroups (t : &Arr UInt8 textSize) (a : usize) (b : usize) (groups : &mut Arr UInt64 8)
    (s : &mut GroupRead) requires a ≤ b ∧ b ≤ textSize : Unit := do
  s := ⟨0, 0, 0, 0, 8, true⟩
  if b - a < 2 then
    s.ok := false
    return
  let mut first := a
  if t[a] == 58 then
    if t[a + 1] != 58 then
      s.ok := false
      return
    first := a + 2
    s.run := 2
    s.gap := 0
  for k in 0...<min (b - first) textSize do
    let c := t[first + k]
    if c == 58 then
      takeColon (&mut s) (&mut groups)
    else
      let v := hexVal c
      takeDigit (&mut s) v
  if s.count != 0 then
    closeGroup (&mut s) (&mut groups)
  if s.run == 1 then
    s.ok := false

-- Read the IPv6 address in bytes `a` to `b` of `t` into `k`, its first 64 bits in `hi` and the
-- rest in `lo`: false when the span is not an address.
mp def parseIp6 (t : &Arr UInt8 textSize) (a : usize) (b : usize) (k : &mut Key)
    requires a ≤ b ∧ b ≤ textSize : Bool := do
  let mut groups : Arr UInt64 8 := #v[0, 0, 0, 0, 0, 0, 0, 0]
  let mut s : GroupRead := ⟨0, 0, 0, 0, 8, false⟩
  readGroups (&t) a b (&mut groups) (&mut s)
  if !s.ok || s.n > 8 || s.gap > 8 then
    return false
  let n := s.n.toUsize
  let gap := s.gap.toUsize
  if gap == 8 && n != 8 || gap != 8 && (n > 7 || gap > n) then
    return false
  let mut hi : UInt64 := 0
  let mut lo : UInt64 := 0
  for j in 0...<8 do
    let mut v : UInt64 := 0
    if j < gap then
      v := groups[j]
    else if j + n ≥ 8 + gap then
      v := groups[j + n - 8]
    if j < 4 then
      hi := (hi <<< 16) ||| v
    else
      lo := (lo <<< 16) ||| v
  k.v6 := true
  k.hi := hi
  k.lo := lo
  return true

-- The `sockaddr_in` of the address and port `a.b.c.d:port` in bytes `a` to `b` of `t` into `out`:
-- false when they are not one.
mp def parseEndpoint (t : &Arr UInt8 textSize) (a : usize) (b : usize) (out : &mut Arr UInt8 16)
    requires a ≤ b ∧ b ≤ textSize : Bool := do
  let colon := findByte (&t) a b 58
  if colon == b then
    return false
  let ip := parseIp (&t) a colon
  let port := parseNum (&t) (colon + 1) b 65535
  if ip > 0xFFFFFFFF || port == 0 || port > 65535 then
    return false
  out := #v[2, 0, lowByte (port >>> 8), lowByte port, lowByte (ip >>> 24), lowByte (ip >>> 16),
    lowByte (ip >>> 8), lowByte ip, 0, 0, 0, 0, 0, 0, 0, 0]
  return true

end Millipede.Examples.Wg

mp unit
