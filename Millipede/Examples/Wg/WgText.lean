module

public import Millipede.Examples.Wg.WgNoise
public import Millipede.Examples.Wg.WgRoute

/-!
# Spans and values of the WireGuard peer's configuration

The parser of `Examples/Wg/WgConfig.lean` reads its file as a buffer of `textSize` bytes and works on
slices of it and on cursors over them. This module holds the functions that narrow a cursor, past
blanks or up to a byte, and compare a slice with a name, and those that read a value from a slice:
a key of 44 characters of base64, a decimal number, an IPv4 address, an IPv6 address, and an
endpoint, an IPv4 address and a port.

The functions that `WgConfig` calls are public, and the helpers that only this module's functions
call are private, so their declarations and contracts are no part of this module's interface, and an
edit of one rebuilds no importer.

Every function is safe on every input, because a slice and a cursor carry their own bounds. A
function that reads a value gives `err ()` when the slice is not one, and one that writes the value
into its caller's place is atomic, so it leaves that place as it was when it fails.
-/

set_option experimental.vcgen true
set_option mp.constantTime true

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib

/-- The size of the buffer the configuration is read into, room for an interface and 16 peers. -/
public abbrev textSize : Nat := 8192

/-- The groups of four base64 digits, three bytes each, that hold the first 30 bytes of a key. -/
public abbrev keyGroups : Nat := 10

/-- The base64 digits of a group. -/
public abbrev groupDigits64 : Nat := 4

/-- The bytes of a group of base64 digits. -/
public abbrev groupBytes : Nat := 3

/-- The base64 digits after the groups, which hold the last two bytes of a key. -/
public abbrev keyTailDigits : Nat := 3

/-- The bits of a base64 digit. -/
public abbrev digitBits : UInt64 := 6

/-- The bits of a byte. -/
public abbrev byteBits : UInt64 := 8

/-- The value of the base64 digit `a`, after the 26 capital letters. -/
public abbrev b64Lower : UInt64 := 26

/-- The value of the base64 digit `0`, after the 52 letters. -/
public abbrev b64Decimal : UInt64 := 52

/-- The value of the base64 digit `+`. -/
public abbrev b64Plus : UInt64 := 62

/-- The value of the base64 digit `/`. -/
public abbrev b64Slash : UInt64 := 63

/-- The bits of the last three digits of a key that are padding below its last byte, which must be
zero. -/
public abbrev keyPadBits : UInt64 := 2

/-- The base of a decimal number. -/
public abbrev decimalBase : UInt64 := 10

/-- The base of a hexadecimal number. -/
public abbrev hexBase : UInt64 := 16

/-- The value of the hexadecimal digit `a`. -/
public abbrev hexLetter : UInt64 := 10

/-- The largest number `parseNum` reads, so that one more digit cannot overflow a word. -/
public abbrev numberMax : UInt64 := 0x0FFFFFFFFFFFFFFF

/-- The largest port of UDP. -/
public abbrev portMax : UInt64 := 65535

/-- The largest octet of an IPv4 address. -/
public abbrev octetMax : UInt64 := 255

/-- The most decimal digits of an octet. -/
public abbrev octetDigits : UInt64 := 3

/-- The dots between the four octets of an IPv4 address. -/
public abbrev ip4Dots : UInt64 := 3

/-- The groups of 16 bits of an IPv6 address. -/
public abbrev ip6Groups : Nat := 8

/-- The groups of an IPv6 address in each of its two words. -/
public abbrev wordGroups : Nat := 4

/-- The bits of a group of an IPv6 address. -/
public abbrev groupBits : UInt64 := 16

/-- The most hexadecimal digits of a group. -/
public abbrev groupDigits : UInt64 := 4

/-- The address family of IPv4, the first byte of a `sockaddr_in`. -/
public abbrev afInet : UInt8 := 2

/-! ## Spans of text -/

-- Whether `c` is a space, a tab or a carriage return. It compares with `||` rather than a `match`
-- on the byte, because the typed term that gives a function its normal form does not cover a
-- `match` on a scalar, so `mp def` refuses one.
private mp def isBlank (c : UInt8) : Bool := c == ' ' || c == '\t' || c == '\r'

-- Consume the blanks at the front of `c`.
public mp def skipBlank (c : &mut Cursor UInt8) : Unit := do
  for _ in 0...<min c.len textSize do
    if c.len != 0 && isBlank c.peek then
      c.advance 1
    else
      break

-- Drop the blanks at the back of `c`.
public mp def trimBack (c : &mut Cursor UInt8) : Unit := do
  for _ in 0...<min c.len textSize do
    if c.len != 0 && isBlank c[c.len - 1] then
      c.dropBack 1
    else
      break

-- Consume the blanks at both ends of `c`.
public mp def trim (c : &mut Cursor UInt8) : Unit := do
  skipBlank (&mut c)
  trimBack (&mut c)

-- Consume the bytes of `c` before the first `ch`, which is left at its front, or all of them.
public mp def skipTo (c : &mut Cursor UInt8) (ch : UInt8) : Unit := do
  for _ in 0...<min c.len textSize do
    if c.len != 0 && c.peek != ch then
      c.advance 1
    else
      break

-- The ASCII letter `c` in lower case, and any other byte as it is.
private mp def lower (c : UInt8) : UInt8 := if 'A' ≤ c && c ≤ 'Z' then c - 'A' + 'a' else c

-- Whether `s` is `name`, which is in lower case, in any case.
public mp def spanIs (s : &[UInt8]) (name : &[UInt8]) : Bool := do
  if s.len != name.len then
    return false
  let mut same := true
  for i in 0...<min name.len textSize do
    if i < s.len && lower s[i] != name[i] then
      same := false
  return same

/-! ## Keys and numbers -/

-- The value of the base64 digit `c`.
private mp def b64Val (c : UInt8) : Result Unit UInt64 := do
  if 'A' ≤ c && c ≤ 'Z' then return ok (c - 'A').toUInt64
  if 'a' ≤ c && c ≤ 'z' then return ok ((c - 'a').toUInt64 + b64Lower)
  if '0' ≤ c && c ≤ '9' then return ok ((c - '0').toUInt64 + b64Decimal)
  if c == '+' then return ok b64Plus
  if c == '/' then return ok b64Slash
  return err ()

-- The bits of the next `n` base64 digits of `c`, at most a group's, which it consumes.
private mp def b64Bits (c : &mut Cursor UInt8) (n : usize) : Result Unit UInt64 := do
  let mut w : UInt64 := 0
  for _ in 0...<min n groupDigits64 do
    if c.len == 0 then
      return err ()
    match b64Val c.peek with
    | ok v => w := (w <<< digitBits) ||| v
    | err _ => return err ()
    c.advance 1
  return ok w

-- The last two bytes of a key, from its last three base64 digits, and the `=` after them, the
-- rest of `c`.
private mp def b64Tail (c : &mut Cursor UInt8) : Result Unit UInt64 := do
  match b64Bits (&mut c) keyTailDigits with
  | ok w =>
    if w % (1 <<< keyPadBits) != 0 || c.len != 1 || c.peek != '=' then
      return err ()
    return ok (w >>> keyPadBits)
  | err _ => return err ()

-- Decode the key of 44 base64 characters, the last `=`, in `s` into `key`.
private mp def decodeKey (s : &[UInt8]) (key : &mut Arr UInt8 32) : Result Unit Unit := do
  let mut c := s.cursor
  for g in 0...<keyGroups do
    match b64Bits (&mut c) groupDigits64 with
    | ok w =>
      key[groupBytes * g] := lowByte (w >>> (2 * byteBits))
      key[groupBytes * g + 1] := lowByte (w >>> byteBits)
      key[groupBytes * g + 2] := lowByte w
    | err _ => return err ()
  match b64Tail (&mut c) with
  | ok w =>
    key[groupBytes * keyGroups] := lowByte (w >>> byteBits)
    key[groupBytes * keyGroups + 1] := lowByte w
    return ok ()
  | err _ => return err ()

-- Decode the key of 44 base64 characters, the last `=`, in `s` into `out`.
public mp def atomic parseKey (s : &[UInt8]) (out : &mut Arr UInt8 32) : Result Unit Unit := do
  let mut key : Arr UInt8 32 := .replicate _ 0
  match decodeKey s (&mut key) with
  | ok _ =>
    out := key
    return ok ()
  | err _ => return err ()

-- The decimal number in `s` when it is at most `max`, which is at most `numberMax`. This loop and
-- those of `parseIp` and `readGroups` index the slice up to `textSize` rather than run over its
-- elements, because a loop over a slice's elements is costed at `sizeMax` iterations, which made
-- the cost bound of `parseConf` 2^26 times larger.
public mp def parseNum (s : &[UInt8]) (max : UInt64) requires max < 2 ^ 60
    ensures ∀ v, result = ok v → v.toNat ≤ max : Result Unit UInt64 := do
  if s.len == 0 || s.len > textSize then
    return err ()
  let mut v : UInt64 := 0
  let mut digits := true
  for i in 0...<min s.len textSize do
    let x := s[i]
    if x < '0' || x > '9' || v > max then
      digits := false
    else
      v := v * decimalBase + (x - '0').toUInt64
  if !digits || v > max then
    return err ()
  return ok v

/-! ## Addresses -/

-- The IPv4 address written as four decimal numbers joined by dots in `s`.
public mp def parseIp (s : &[UInt8]) : Result Unit UInt64 := do
  let mut v : UInt64 := 0
  let mut octet : UInt64 := 0
  let mut digits : UInt64 := 0
  let mut dots : UInt64 := 0
  let mut good := true
  for i in 0...<min s.len textSize do
    let x := s[i]
    if x == '.' then
      if digits == 0 || dots ≥ ip4Dots || octet > octetMax then
        good := false
      v := (v <<< byteBits) +% octet
      octet := 0
      digits := 0
      dots := dots +% 1
    else if '0' ≤ x && x ≤ '9' && digits < octetDigits then
      octet := octet *% decimalBase +% (x - '0').toUInt64
      digits := digits + 1
    else
      good := false
  if !good || digits == 0 || dots != ip4Dots || octet > octetMax then
    return err ()
  return ok ((v <<< byteBits) +% octet)

-- The value of the hexadecimal digit `c`, in either case.
private mp def hexVal (c : UInt8) : Result Unit UInt64 := do
  if '0' ≤ c && c ≤ '9' then return ok (c - '0').toUInt64
  if 'a' ≤ c && c ≤ 'f' then return ok ((c - 'a').toUInt64 + hexLetter)
  if 'A' ≤ c && c ≤ 'F' then return ok ((c - 'A').toUInt64 + hexLetter)
  return err ()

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
  /-- the number of groups before the `::` that stands for zero groups, or `ip6Groups` when there
  is none -/
  gap : UInt64
  /-- whether the characters read so far may begin an address -/
  ok : Bool
  deriving Data

-- Close the group being read into `groups`, or note that there is no room for it.
private mp def closeGroup (s : &mut GroupRead) (groups : &mut Arr UInt64 8) : Unit := do
  if s.n < ip6Groups then
    groups[s.n.toUsize] := s.cur
    s.n := s.n + 1
  else
    s.ok := false

-- Read a colon: it closes the group before it, or makes the `::` with the colon before it, and a
-- third colon in a row or a second `::` is not an address.
private mp def takeColon (s : &mut GroupRead) (groups : &mut Arr UInt64 8) : Unit := do
  if s.run == 0 then
    closeGroup (&mut s) (&mut groups)
  else if s.run == 1 && s.gap == ip6Groups && s.n < ip6Groups then
    s.gap := s.n
  else
    s.ok := false
  s.cur := 0
  s.count := 0
  s.run := s.run +% 1

-- Read the character `c`, not a colon: a hexadecimal digit adds to the group, of at most four
-- digits.
private mp def takeDigit (s : &mut GroupRead) (c : UInt8) : Unit := do
  match hexVal c with
  | ok v =>
    if s.count ≥ groupDigits then
      s.ok := false
    s.cur := (s.cur *% hexBase) +% v
  | err _ => s.ok := false
  s.count := s.count +% 1
  s.run := 0

-- Read the groups of the IPv6 address in `t`, up to eight groups of one to four hexadecimal digits
-- joined by colons, into `groups`, and the count of groups and the place of the `::` into `s`,
-- whose `ok` says whether `t` is such a list. A leading `::` is taken before the loop, so inside it
-- a colon always follows a group or another colon.
private mp def readGroups (t : &[UInt8]) (groups : &mut Arr UInt64 8) (s : &mut GroupRead) : Unit := do
  s := ⟨0, 0, 0, 0, ip6Groups, true⟩
  let mut c := t.cursor
  if c.len < 2 then
    s.ok := false
    return
  if c.peek == ':' then
    if c[1] != ':' then
      s.ok := false
      return
    c.advance 2
    s.run := 2
    s.gap := 0
  for i in 0...<min c.len textSize do
    let x := c[i]
    if x == ':' then
      takeColon (&mut s) (&mut groups)
    else
      takeDigit (&mut s) x
  if s.count != 0 then
    closeGroup (&mut s) (&mut groups)
  if s.run == 1 then
    s.ok := false

-- Read the IPv6 address in `t` into `k`, its first 64 bits in `hi` and the rest in `lo`.
public mp def atomic parseIp6 (t : &[UInt8]) (k : &mut Key) : Result Unit Unit := do
  let mut groups : Arr UInt64 8 := .replicate _ 0
  let mut s : GroupRead := ⟨0, 0, 0, 0, ip6Groups, false⟩
  readGroups t (&mut groups) (&mut s)
  if !s.ok || s.n > ip6Groups || s.gap > ip6Groups then
    return err ()
  let n := s.n.toUsize
  let gap := s.gap.toUsize
  if gap == ip6Groups && n != ip6Groups || gap != ip6Groups && (n ≥ ip6Groups || gap > n) then
    return err ()
  let mut hi : UInt64 := 0
  let mut lo : UInt64 := 0
  for j in 0...<ip6Groups do
    let mut v : UInt64 := 0
    if j < gap then
      v := groups[j]
    else if j + n ≥ ip6Groups + gap then
      v := groups[j + n - ip6Groups]
    if j < wordGroups then
      hi := (hi <<< groupBits) ||| v
    else
      lo := (lo <<< groupBits) ||| v
  k := ⟨true, hi, lo⟩
  return ok ()

-- The UDP port in `s`, a decimal number from 1 to `portMax`.
private mp def parsePort (s : &[UInt8]) : Result Unit UInt64 := do
  match parseNum s portMax with
  | ok p =>
    if p == 0 then
      return err ()
    return ok p
  | err _ => return err ()

-- The `sockaddr_in` of the IPv4 address `ip` and the port `port` into `out`.
private mp def sockaddrIn (ip : UInt64) (port : UInt64) (out : &mut Arr UInt8 16) : Unit := do
  out := #v[afInet, 0, lowByte (port >>> byteBits), lowByte port, lowByte (ip >>> (3 * byteBits)),
    lowByte (ip >>> (2 * byteBits)), lowByte (ip >>> byteBits), lowByte ip, 0, 0, 0, 0, 0, 0, 0, 0]

-- The `sockaddr_in` of the address and port `a.b.c.d:port` in `s` into `out`.
public mp def atomic parseEndpoint (s : &[UInt8]) (out : &mut Arr UInt8 16) : Result Unit Unit := do
  let mut port := s.cursor
  skipTo (&mut port) ':'
  if port.len == 0 then
    return err ()
  let mut addr := s.cursor
  addr.dropBack port.len
  port.advance 1
  match parseIp addr.rest with
  | ok ip =>
    match parsePort port.rest with
    | ok p =>
      sockaddrIn ip p (&mut out)
      return ok ()
    | err _ => return err ()
  | err _ => return err ()

end Millipede.Examples.Wg

mp unit
