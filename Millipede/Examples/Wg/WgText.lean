module

public import Millipede.Examples.Wg.WgNoise
public import Millipede.Examples.Wg.WgRoute

/-!
# Spans and values of the WireGuard peer's configuration

The parser of `Examples/Wg/WgConfig.lean` reads its file as a buffer of `textSize` bytes and
works on slices of it. This module holds the helpers that locate a byte in a slice, find
non-blank bounds of a slice, and compare a slice with a name, and those that read a value from a
slice: a key of 44 characters of base64, a decimal number, an IPv4 address, an IPv6 address, and
an endpoint, an IPv4 address and a port.

The functions that `WgConfig` calls are public, and the helpers that only this module's functions
call are private, so their declarations and contracts are no part of this module's interface, and
an edit of one rebuilds no importer.

Every function is safe on every input, because slices carry their own bounds. A function that
reads a value gives `err ()` when the slice is not one, and one that writes the value into its
caller's place is atomic, so it leaves that place as it was when it fails.
-/

set_option experimental.vcgen true
set_option mp.constantTime true
set_option mp.autoProve false

namespace Millipede.Examples.Wg

open Millipede Millipede.Lib

/-- The size of the buffer the configuration is read into, room for an interface and 16 peers. -/
public abbrev textSize : Nat :=
  8192

/-- The groups of four base64 digits, three bytes each, that hold the first 30 bytes of a key. -/
public abbrev keyGroups : Nat :=
  10

/-- The base64 digits of a group. -/
public abbrev groupDigits64 : Nat :=
  4

/-- The bytes of a group of base64 digits. -/
public abbrev groupBytes : Nat :=
  3

/-- The base64 digits after the groups, which hold the last two bytes of a key. -/
public abbrev keyTailDigits : Nat :=
  3

/-- The bits of a base64 digit. -/
public abbrev digitBits : UInt64 :=
  6

/-- The bits of a byte. -/
public abbrev byteBits : UInt64 :=
  8

/-- The value of the base64 digit `a`, after the 26 capital letters. -/
public abbrev b64Lower : UInt64 :=
  26

/-- The value of the base64 digit `0`, after the 52 letters. -/
public abbrev b64Decimal : UInt64 :=
  52

/-- The value of the base64 digit `+`. -/
public abbrev b64Plus : UInt64 :=
  62

/-- The value of the base64 digit `/`. -/
public abbrev b64Slash : UInt64 :=
  63

/-- The bits of the last three digits of a key that are padding below its last byte, which must
be zero. -/
public abbrev keyPadBits : UInt64 :=
  2

/-- The base of a decimal number. -/
public abbrev decimalBase : UInt64 :=
  10

/-- The base of a hexadecimal number. -/
public abbrev hexBase : UInt64 :=
  16

/-- The value of the hexadecimal digit `a`. -/
public abbrev hexLetter : UInt64 :=
  10

/-- The largest number `parseNum` reads, so that one more digit cannot overflow a word. -/
public abbrev numberMax : UInt64 :=
  0x0FFFFFFFFFFFFFFF

/-- The largest port of UDP. -/
public abbrev portMax : UInt64 :=
  65535

/-- The largest octet of an IPv4 address. -/
public abbrev octetMax : UInt64 :=
  255

/-- The most decimal digits of an octet. -/
public abbrev octetDigits : UInt64 :=
  3

/-- The dots between the four octets of an IPv4 address. -/
public abbrev ip4Dots : UInt64 :=
  3

/-- The groups of 16 bits of an IPv6 address. -/
public abbrev ip6Groups : Nat :=
  8

/-- The groups of an IPv6 address in each of its two words. -/
public abbrev wordGroups : Nat :=
  4

/-- The bits of a group of an IPv6 address. -/
public abbrev groupBits : UInt64 :=
  16

/-- The most hexadecimal digits of a group. -/
public abbrev groupDigits : UInt64 :=
  4

/-- The address family of IPv4, the first byte of a `sockaddr_in`. -/
public abbrev afInet : UInt8 :=
  2

/-! ## Spans of text -/

-- Whether `c` is a space, a tab or a carriage return.
set_option mp.autoProve true in
private mp def isBlank (c : UInt8) : Bool := c == ' ' || c == '\t' || c == '\r'

-- The index of the first `ch` in `s`, or `s.len` when absent.
public mp def findByte (s : &[UInt8]) (ch : UInt8) ensures result ≤ s.len : usize := do
  let mut res := s.len
  for i in 0...<min s.len textSize
      invariant pref _ => res' ≤ s.len do
    if res == s.len then
      if s[i] == ch then
        res := i
  return res

mp prove findByte by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try have := s.bounded
  all_goals
    (try
        simp only [findByte.Pre, findByte.Post, Slice.len, decide_eq_true_eq, beq_iff_eq,
          Nat.not_le, sizeMax] at *)
    first
    | done
    | exact True.intro
    | omega

/-- A half-open slice range `[lo, hi)`. This is data. -/
public structure Span where
  /-- inclusive start offset -/
  lo : usize
  /-- exclusive end offset -/
  hi : usize
  deriving Data

-- The trimmed range `[lo, hi)` of `s` after dropping leading and trailing blanks.
public mp def trimSpan (s : &[UInt8]) ensures result.lo ≤ result.hi ∧ result.hi ≤ s.len : Span := do
  let n := s.len
  let mut a : usize := 0
  let mut lead := true
  for i in 0...<min n textSize
      invariant pref _ => a' ≤ n do
    if lead then
      if isBlank s[i] then
        a := i + 1
      else
        lead := false
  let mut b : usize := a
  for i in 0...<min n textSize
      invariant pref _ => a ≤ b' ∧ b' ≤ n do
    if i ≥ a then
      if !isBlank s[i] then
        b := i + 1
  return ⟨a, b⟩

mp prove trimSpan by
  mp_vcgen
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try have := s.bounded
  all_goals
    (try
        simp only [trimSpan.Pre, trimSpan.Post, isBlank.Pre, Slice.len, decide_eq_true_eq,
          Nat.not_le, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
    first
    | done
    | exact True.intro
    | contradiction
    | omega

-- Whether `s` is `name`, which is in lower case, in any case.
public mp def spanIs (s : &[UInt8]) (name : &[UInt8]) : Bool := do
  if s.len != name.len then
    return false
  let mut same := true
  for i in 0...<min name.len textSize do
    if i < s.len then
      let c := s[i]
      let mut lc := c
      if 'A' ≤ c then
        if c ≤ 'Z' then
          lc := c - 'A' + 'a'
      if lc != name[i] then
        same := false
  return same

mp prove spanIs by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try have := s.bounded
  all_goals try have := name.bounded
  all_goals
    (try
        simp only [spanIs.Pre, spanIs.Post, decide_eq_true_eq, UInt8.toNat_sub,
          UInt8.le_iff_toNat_le, Nat.not_le, Scalar.toNat_usize, Scalar.toNat_u8, Scalar.bound_u8,
          UInt8.reduceToNat, sizeMax] at *)
    first
    | done
    | exact True.intro
    | omega

/-! ## Keys and numbers -/

-- The value of one base64 digit `c`.
private mp def b64Val (c : UInt8) : Result Unit UInt64 := do
  if 'A' ≤ c then
    if c ≤ 'Z' then
      return ok (c - 'A').toUInt64
  if 'a' ≤ c then
    if c ≤ 'z' then
      return ok ((c - 'a').toUInt64 + b64Lower)
  if '0' ≤ c then
    if c ≤ '9' then
      return ok ((c - '0').toUInt64 + b64Decimal)
  if c == '+' then
    return ok b64Plus
  if c == '/' then
    return ok b64Slash
  return err ()

mp prove b64Val by
  mp_vcgen
  all_goals
    (try
        simp only [b64Val.Pre, b64Val.Post, decide_eq_true_eq, UInt8.toNat_sub,
          UInt8.le_iff_toNat_le, UInt8.toNat_toUInt64, Scalar.toNat_u8, UInt8.reduceToNat,
          Scalar.toNat_u64, Scalar.bound_u64, UInt64.reduceToNat] at *)
    first
    | done
    | exact True.intro
    | omega

-- The value of `n` base64 digits of `s` starting at `off`.
private mp def b64Group (s : &[UInt8]) (off n : usize) requires
  off + n ≤ s.len ∧ n ≤ groupDigits64 : Result Unit UInt64 := do
  let mut w : UInt64 := 0
  for j in 0...<groupDigits64 do
    if j < n then
      let v :=
        try
          b64Val s[off + j]
      w := (w <<< digitBits) ||| v
  return ok w

mp prove b64Group by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try have := s.bounded
  all_goals
    (try
        simp only [b64Group.Pre, b64Group.Post, b64Val.Pre, Slice.len, sizeMax, decide_eq_true_eq,
          Nat.not_le, Scalar.toNat_usize, Scalar.bound_usize, Scalar.toNat_u64,
          UInt64.reduceToNat] at *)
    first
    | done
    | exact True.intro
    | omega

-- A 32-byte key from 44 characters of base64 in `s`.
public mp def atomic parseKey (s : &[UInt8]) (out : &mut Arr UInt8 32) : Result Unit Unit := do
  if s.len != 44 then
    return err ()
  if s[43] != '=' then
    return err ()
  let mut key : Arr UInt8 32 := .replicate _ 0
  for g in 0...<keyGroups do
    let w :=
      try
        b64Group s (groupDigits64 * g) groupDigits64
    key[groupBytes * g] := lowByte (w >>> (2 * byteBits))
    key[groupBytes * g + 1] := lowByte (w >>> byteBits)
    key[groupBytes * g + 2] := lowByte w
  let w :=
    try
      b64Group s 40 keyTailDigits
  if w % (1 <<< keyPadBits) != 0 then
    return err ()
  let t := w >>> keyPadBits
  key[groupBytes * keyGroups] := lowByte (t >>> byteBits)
  key[groupBytes * keyGroups + 1] := lowByte t
  out := key
  return ok ()

mp prove parseKey by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try have := s.bounded
  all_goals
    (try
        simp only [parseKey.Pre, b64Group.Pre, lowByte.Pre, Slice.len, Slice.toList_toVector,
          ite_true, and_self, bne_iff_ne, ne_eq, Decidable.not_not, Scalar.toNat_u64,
          UInt64.reduceToNat, Nat.not_le, Scalar.toNat_usize, Scalar.bound_usize, sizeMax] at *)
    first
    | done
    | exact True.intro
    | omega
    |
      (simp_all only [true_and];
       first
       | done
       | omega)

-- A decimal number at most `max` in `s`.
public mp def parseNum (s : &[UInt8]) (max : UInt64) requires max < 2 ^ 60 ensures
  ∀ v, result = ok v → v.toNat ≤ max : Result Unit UInt64 := do
  if s.len == 0 then
    return err ()
  if s.len > textSize then
    return err ()
  let mut v : UInt64 := 0
  let mut digits := true
  for i in 0...<min s.len textSize do
    let x := s[i]
    if x < '0' then
      digits := false
    else if x > '9' then
      digits := false
    else if v > max then
      digits := false
    else
      v := v * decimalBase + (x - '0').toUInt64
  if !digits then
    return err ()
  if v > max then
    return err ()
  return ok v

mp prove parseNum by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try have := s.bounded
  all_goals
    (try dsimp at *)
    (try
        simp only [parseNum.Pre, parseNum.Post, Result.ok.injEq, reduceCtorEq, forall_eq',
          decide_eq_true_eq, UInt8.lt_iff_toNat_lt, UInt8.toNat_sub, UInt8.toNat_toUInt64,
          UInt64.lt_iff_toNat_lt, UInt64.toNat_mul, Nat.not_le, Scalar.toNat_usize, Scalar.toNat_u8,
          UInt8.reduceToNat, Scalar.toNat_u64, Scalar.bound_u64, UInt64.reduceToNat, sizeMax] at *)
    first
    | done
    | exact True.intro
    | omega
    | grind only [UInt64.toNat_mul, Scalar.toNat_u64, Scalar.bound_u64]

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
    else if '0' ≤ x then
      if x ≤ '9' then
        if digits < octetDigits then
          octet := octet *% decimalBase +% (x - '0').toUInt64
          digits := digits + 1
        else
          good := false
      else
        good := false
    else
      good := false
  if !good || digits == 0 || dots != ip4Dots || octet > octetMax then
    return err ()
  return ok ((v <<< byteBits) +% octet)

mp prove parseIp by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try have := s.bounded
  all_goals
    (try
        simp only [parseIp.Pre, parseIp.Post, decide_eq_true_eq, UInt8.le_iff_toNat_le,
          UInt64.lt_iff_toNat_lt, Nat.not_le, Scalar.toNat_usize, Scalar.toNat_u8,
          UInt8.reduceToNat, Scalar.toNat_u64, Scalar.bound_u64, UInt64.reduceToNat] at *)
    first
    | done
    | exact True.intro
    | omega

-- The value of the hexadecimal digit `c`, in either case.
private mp def hexVal (c : UInt8) : Result Unit UInt64 := do
  if '0' ≤ c then
    if c ≤ '9' then
      return ok (c - '0').toUInt64
  if 'a' ≤ c then
    if c ≤ 'f' then
      return ok ((c - 'a').toUInt64 + hexLetter)
  if 'A' ≤ c then
    if c ≤ 'F' then
      return ok ((c - 'A').toUInt64 + hexLetter)
  return err ()

mp prove hexVal by
  mp_vcgen
  all_goals
    (try
        simp only [hexVal.Pre, hexVal.Post, decide_eq_true_eq, UInt8.toNat_sub,
          UInt8.le_iff_toNat_le, UInt8.toNat_toUInt64, Scalar.toNat_u8, UInt8.reduceToNat,
          Scalar.toNat_u64, Scalar.bound_u64, UInt64.reduceToNat] at *)
    first
    | done
    | exact True.intro
    | omega

/-- The state of reading the groups of an IPv6 address, one character at a time. This is data. -/
public structure GroupRead where
  /-- the groups written into the array so far -/
  n : UInt64
  /-- the group being accumulated -/
  cur : UInt64
  /-- the hexadecimal digits read into `cur` -/
  count : UInt64
  /-- consecutive colons seen right before the current position -/
  run : UInt64
  /-- the index at which `::` was seen, or `ip6Groups` when none was seen yet -/
  gap : UInt64
  /-- whether the syntax so far is valid -/
  ok : Bool
  deriving Data

-- Record the current group in `groups`, or fail if more than `ip6Groups` are present.
private mp def closeGroup (s : &mut GroupRead) (groups : &mut Arr UInt64 8) : Unit := do
  if s.n < ip6Groups then
    groups[s.n.toUsize] := s.cur
    s.n := s.n + 1
  else
    s.ok := false

mp prove closeGroup by
  mp_vcgen
  all_goals
    (try
        simp only [closeGroup.Pre, closeGroup.Post, decide_eq_true_eq, UInt64.lt_iff_toNat_lt,
          UInt64.reduceToNat, Scalar.toNat_u64, Scalar.bound_u64, sizeMax] at *)
    first
    | done
    | exact True.intro
    | omega

-- Consume one character of an IPv6 address into `s` and `groups`.
private mp def readGroupByte (x : UInt8) (s : &mut GroupRead) (groups : &mut Arr UInt64 8) : Unit :=
  do
  if x == ':' then
    if s.run == 0 then
      closeGroup (&mut s) (&mut groups)
    else if s.run == 1 then
      if s.gap == ip6Groups then
        if s.n < ip6Groups then
          s.gap := s.n
        else
          s.ok := false
      else
        s.ok := false
    else
      s.ok := false
    s.cur := 0
    s.count := 0
    s.run := s.run +% 1
  else
    match hexVal x with
    | ok v =>
      if s.count ≥ groupDigits then
        s.ok := false
      s.cur := (s.cur *% hexBase) +% v
    | err _ =>
      s.ok := false
    s.count := s.count +% 1
    s.run := 0

mp prove readGroupByte by
  mp_vcgen
  all_goals
    (try simp only [readGroupByte.Pre, readGroupByte.Post, closeGroup.Pre, hexVal.Pre] at *)
    first
    | done
    | exact True.intro
    | omega

-- Read all groups of an IPv6 address from `t` starting at `start`.
private mp def readGroups (t : &[UInt8]) (start : usize) (s : &mut GroupRead)
  (groups : &mut Arr UInt64 8) : Unit := do
  for i in 0...<min t.len textSize do
    if i ≥ start then
      readGroupByte t[i] (&mut s) (&mut groups)
  if s.count != 0 then
    closeGroup (&mut s) (&mut groups)
  if s.run == 1 then
    s.ok := false

mp prove readGroups by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals try have := t.bounded
  all_goals
    (try
        simp only [readGroups.Pre, readGroups.Post, readGroupByte.Pre, closeGroup.Pre,
          decide_eq_true_eq, Scalar.toNat_usize, sizeMax] at *)
    first
    | done
    | exact True.intro
    | omega

-- Pack `ng` groups with an optional `::` gap at `gpos` into a 128-bit `Key`.
private mp def packIp6 (groups : &Arr UInt64 8) (ng gpos : usize) requires
  ng ≤ ip6Groups ∧ gpos ≤ ng ∧ (gpos < ip6Groups → ng < ip6Groups) : Key := do
  let mut hi : UInt64 := 0
  let mut lo : UInt64 := 0
  for j in 0...<ip6Groups do
    let mut v : UInt64 := 0
    if j < gpos then
      v := groups[j]
    else if j + ng ≥ ip6Groups + gpos then
      v := groups[j + ng - ip6Groups]
    if j < wordGroups then
      hi := (hi <<< groupBits) ||| v
    else
      lo := (lo <<< groupBits) ||| v
  return ⟨true, hi, lo⟩

mp prove packIp6 by
  mp_vcgen
  all_goals try exact fun _ _ _ => True
  all_goals try have := Range.split_usize ‹_ = _ ++ _ :: _›
  all_goals
    (try
        simp only [packIp6.Pre, packIp6.Post, decide_eq_true_eq, sizeMax, Nat.not_le,
          Scalar.toNat_usize, Scalar.bound_usize, Scalar.toNat_u64, UInt64.reduceToNat] at *)
    first
    | done
    | exact True.intro
    | omega

-- The IPv6 address written in `t`.
public mp def atomic parseIp6 (t : &[UInt8]) (k : &mut Key) : Result Unit Unit := do
  if t.len < 2 then
    return err ()
  let mut s : GroupRead := ⟨0, 0, 0, 0, ip6Groups, true⟩
  let mut start : usize := 0
  if t[0] == ':' then
    if t[1] != ':' then
      return err ()
    s.run := 2
    s.gap := 0
    start := 2
  let mut groups : Arr UInt64 8 := .replicate _ 0
  readGroups t start (&mut s) (&mut groups)
  if !s.ok then
    return err ()
  if s.n > ip6Groups then
    return err ()
  if s.gap > ip6Groups then
    return err ()
  let n := s.n.toUsize
  let gap := s.gap.toUsize
  if gap == ip6Groups then
    if n != ip6Groups then
      return err ()
  else
    if n ≥ ip6Groups then
      return err ()
    if gap > n then
      return err ()
  k := packIp6 (&groups) n gap
  return ok ()

mp prove parseIp6 by
  mp_vcgen
  all_goals try have := t.bounded
  all_goals
    (try
        simp only [parseIp6.Pre, readGroups.Pre, packIp6.Pre, bne_iff_ne, beq_iff_eq,
          decide_eq_true_eq, Nat.not_le, UInt64.lt_iff_toNat_lt, UInt64.reduceToNat, sizeMax] at *)
    first
    | done
    | exact True.intro
    | omega

-- An IPv4 endpoint `ip:port`, written as a `sockaddr_in` into `out`.
public mp def atomic parseEndpoint (s : &[UInt8]) (out : &mut Arr UInt8 16) : Result Unit Unit := do
  let colon := findByte s ':'
  if colon == s.len then
    return err ()
  let ip :=
    try
      parseIp (&s[0...<colon])
  let p :=
    try
      parseNum (&s[colon + 1...<s.len]) portMax
  if p == 0 then
    return err ()
  out :=
    #v[afInet, 0, lowByte (p >>> byteBits), lowByte p, lowByte (ip >>> (3 * byteBits)),
      lowByte (ip >>> (2 * byteBits)), lowByte (ip >>> byteBits), lowByte ip, 0, 0, 0, 0, 0, 0, 0,
      0]
  return ok ()

mp prove parseEndpoint by
  mp_vcgen
  all_goals try have := s.bounded
  all_goals
    (try
        simp only [parseEndpoint.Pre, findByte.Pre, findByte.Post, parseIp.Pre, parseNum.Pre,
          lowByte.Pre, Slice.toList_toVector, Slice.len, beq_iff_eq, ite_true, true_and, and_self,
          Nat.zero_le, Scalar.toNat_usize, Scalar.bound_usize, Scalar.toNat_u64, UInt64.reduceToNat,
          sizeMax] at *)
    first
    | done
    | exact True.intro
    | omega
    |
      (simp_all only [];
       first
       | done
       | omega)

end Millipede.Examples.Wg

mp unit
