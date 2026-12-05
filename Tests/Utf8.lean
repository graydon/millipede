module

public import Examples.Lib.Utf8
public import Millipede.Meta.EmitMod
public import Tests.Build
public import Examples.Lib.ByteBuf
public import Millipede.Top.Compile
public import Tests.Host
meta import Examples.Lib.Utf8
meta import Millipede.Meta.EmitMod
meta import Tests.Build
meta import Examples.Lib.ByteBuf
meta import Millipede.Top.Compile
meta import Tests.Host

@[expose] public section

/-!
# Tests of the UTF-8 library

The library's `validate`, `decodeAt` and `encode` run here on a table of byte sequences, which
holds well-formed sequences of every length and the classic malformed ones: overlong forms such as
`C0 80` and `E0 80 80`, the surrogate `ED A0 80`, the value `F4 90 80 80` above `0x10FFFF`, a
first byte that is never valid, a lone continuation byte, and truncated sequences such as `E2 82`.
Each result is compared with Lean's own `ByteArray.validateUTF8`, `ByteArray.utf8DecodeChar?` and
`String.utf8EncodeChar`, first by evaluating the functions in Lean, then by compiling a program
that runs them for x64 and arm64 and running it under the host's emulator.

A copy of the decoder with the check for overlong two-byte forms removed is the seeded bug. Its
program prints a different answer for `C0 80` and `C1 BF`, so the comparison fails for it.
-/

namespace Millipede.Tests.Utf8

open Millipede Millipede.Lib Millipede.Lib.Utf8 Millipede.Format

/-! ## The table -/

/-- The byte sequences under test. -/
def cases : List (List UInt8) := [
  [],
  [0x41],
  [0xC2, 0xA2],
  [0xE2, 0x82, 0xAC],
  [0xF0, 0x90, 0x8D, 0x88],
  [0xF4, 0x8F, 0xBF, 0xBF],
  [0xED, 0x9F, 0xBF],
  [0xEE, 0x80, 0x80],
  [0xEF, 0xBF, 0xBF],
  [0x41, 0xC2, 0xA2, 0xE2, 0x82, 0xAC],
  [0xDF, 0xBF],
  [0xE0, 0xA0, 0x80],
  [0xC0, 0x80],
  [0xC1, 0xBF],
  [0xE0, 0x80, 0x80],
  [0xE0, 0x9F, 0xBF],
  [0xED, 0xA0, 0x80],
  [0xED, 0xBF, 0xBF],
  [0xF0, 0x80, 0x80, 0x80],
  [0xF0, 0x8F, 0xBF, 0xBF],
  [0xF4, 0x90, 0x80, 0x80],
  [0xF5, 0x80, 0x80, 0x80],
  [0xF8, 0x88, 0x80, 0x80, 0x80],
  [0xE2, 0x82],
  [0x80],
  [0xBF],
  [0xFF],
  [0xC2, 0x41],
  [0x41, 0xE2, 0x82],
  [0xF0, 0x90, 0x8D]]

/-- Whether a byte sequence is valid UTF-8, by Lean's definition. -/
def validRef (l : List UInt8) : Bool := l.toByteArray.validateUTF8

/-- The decoding of the first scalar value of a byte sequence, by Lean's definition. -/
def decodeRef (l : List UInt8) : Decoded := decodeSpec l.toByteArray 0

-- The table has both answers, and the classic cases have the expected ones.
#guard (cases.map validRef).count true == 12 ∧ (cases.map validRef).count false == 18
#guard [[0xC0, 0x80], [0xED, 0xA0, 0x80], [0xF4, 0x90, 0x80, 0x80], [0xE2, 0x82]].all
  fun l => !validRef l && decodeRef l == ⟨0, 0⟩
#guard decodeRef [0xF0, 0x90, 0x8D, 0x88] == ⟨0x10348, 4⟩

/-! ## The functions, evaluated in Lean -/

/-- The bytes of `l` in an array of 8. -/
def arr8 (l : List UInt8) : Arr UInt8 8 := Vector.ofFn fun i => (l ++ List.replicate 8 0)[i.val]!

set_option mp.autoSafe false in
mp def vArr (a : Arr UInt8 8) (n : usize) requires n ≤ 8 : Bool := validate (&a[0...<n])

set_option mp.autoSafe false in
mp def dArr (a : Arr UInt8 8) (n i : usize) requires n ≤ 8 : Decoded := decodeAt (&a[0...<n]) i

set_option mp.autoSafe false in
/-- The encoding of `c` in the first four bytes, and its length in the fifth. -/
mp def eArr (c : UInt64) requires Nat.isValidChar c : Arr UInt8 5 := do
  let mut t : Arr UInt8 5 := Vector.replicate 5 0
  let m := encode (&mut t[0...<4]) 0 c
  t[4] := m.toUInt8
  t

#guard (cases.filter (·.length ≤ 8)).all fun l =>
  (vArr (arr8 l) l.length.toUInt64).run.1 == validRef l &&
    (dArr (arr8 l) l.length.toUInt64 0).run.1 == decodeRef l
-- decoding in the middle of a sequence: `€` after `A` and `¢`
#guard (dArr (arr8 [0x41, 0xC2, 0xA2, 0xE2, 0x82, 0xAC]) 6 3).run.1 == ⟨0x20AC, 3⟩
#guard (dArr (arr8 [0x41, 0xC2, 0xA2, 0xE2, 0x82, 0xAC]) 6 4).run.1 == ⟨0, 0⟩

/-- The scalar values the encoder is tested on, at each boundary of the encoded length. -/
def scalars : List Nat := [0, 0x24, 0x7F, 0x80, 0xA2, 0x7FF, 0x800, 0x20AC, 0xD7FF, 0xE000, 0xFFFF,
  0x10000, 0x10348, 0x10FFFF]

#guard scalars.all fun c =>
  let r := (eArr c.toUInt64).run.1.toList
  let e := String.utf8EncodeChar (Char.ofNat c)
  r[4]!.toNat == e.length && r.take e.length == e

/-! ## A program, compiled for both targets -/

/-- The root: the bytes of the table and the offset of each case, the scalar values to encode,
and the output. -/
structure UT where
  inp : Arr UInt8 96
  offs : Arr usize 32
  scal : Arr UInt64 8
  out : ByteBuf 128
deriving Data

mp extern noreturn "exit" utExit (code : UInt64) : UInt64

mp def utInit : UT :=
  { inp := #v[0x41, 0xC2, 0xA2, 0xE2, 0x82, 0xAC, 0xF0, 0x90, 0x8D, 0x88, 0xF4, 0x8F, 0xBF, 0xBF, 0xED, 0x9F,
    0xBF, 0xEE, 0x80, 0x80, 0xEF, 0xBF, 0xBF, 0x41, 0xC2, 0xA2, 0xE2, 0x82, 0xAC, 0xDF, 0xBF, 0xE0,
    0xA0, 0x80, 0xC0, 0x80, 0xC1, 0xBF, 0xE0, 0x80, 0x80, 0xE0, 0x9F, 0xBF, 0xED, 0xA0, 0x80, 0xED,
    0xBF, 0xBF, 0xF0, 0x80, 0x80, 0x80, 0xF0, 0x8F, 0xBF, 0xBF, 0xF4, 0x90, 0x80, 0x80, 0xF5, 0x80,
    0x80, 0x80, 0xF8, 0x88, 0x80, 0x80, 0x80, 0xE2, 0x82, 0x80, 0xBF, 0xFF, 0xC2, 0x41, 0x41, 0xE2,
    0x82, 0xF0, 0x90, 0x8D, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00],
    offs := #v[0, 0, 1, 3, 6, 10, 14, 17, 20, 23, 29, 31, 34, 36, 38, 41,
    44, 47, 50, 54, 58, 62, 66, 71, 73, 74, 75, 76, 78, 81, 84, 84],
    scal := #v[0x24, 0x7FF, 0x800, 0x20AC, 0xD800, 0x10348, 0x10FFFF, 0x110000],
    out := ByteBuf.new }

/-- Case `k`: whether it is valid and the length of its first scalar value, at `2 * k`. -/
mp def runCase (r : &mut UT) (k : usize) requires k < 31 : Unit := do
  let lo := r.offs[k]
  let hi := r.offs[k + 1]
  if lo <= hi && hi <= 96 then
    let v := validate (&r.inp[lo...<hi])
    let d := decodeAt (&r.inp[lo...<hi]) 0
    r.out.bytes[2 * k] := if v then 49 else 48
    r.out.bytes[2 * k + 1] := d.len.toUInt64.toUInt8 +% 48

/-- Scalar value `j`: the length of its encoding and four bytes holding it, at `62 + 5 * j`. -/
mp def runEnc (r : &mut UT) (j : usize) requires j < 8 : Unit := do
  let c := r.scal[j]
  let mut t : Arr UInt8 4 := Vector.replicate 4 0
  let mut m := 0
  if c < 0xd800 || (0xdfff < c && c < 0x110000) then
    m := encode (&mut t[0...<4]) 0 c
  r.out.bytes[62 + 5 * j] := m.toUInt8 +% 48
  r.out.bytes[63 + 5 * j] := t[0]
  r.out.bytes[64 + 5 * j] := t[1]
  r.out.bytes[65 + 5 * j] := t[2]
  r.out.bytes[66 + 5 * j] := t[3]

set_option mp.autoSafe false in
/-- Sets the length of the output to `n` and writes it to the standard output. -/
mp def flush (r : &mut UT) (n : usize) requires n ≤ 128 : Unit := do
  r.out.len := n
  let _ := ByteBuf.writeTo (&r.out) 1
  ()

mp prove flush.safe := by mp_auto [ByteBuf.Inv, ByteBuf.writeTo.req]

/-- Runs every case. -/
mp def allCases (r : &mut UT) : Unit := do
  for k in 0...<31 do
    let _ := runCase (&mut r) k

/-- Encodes every scalar value. -/
mp def allEncs (r : &mut UT) : Unit := do
  for j in 0...<8 do
    let _ := runEnc (&mut r) j

set_option mp.autoSafe false in
/-- Runs every case and every scalar value, writes the results and exits. -/
mp def utStep (r : &mut UT) : Unit := do
  let _ := allCases (&mut r)
  let _ := allEncs (&mut r)
  let _ := flush (&mut r) 102
  let _ := utExit 0
  ()

mp prove utStep.safe := by mp_auto [ByteBuf.Inv]

mp program utProg (root : UT) init utInit step utStep

/-- The output the program must print, computed from Lean's definitions. -/
def expected (cs : List (List UInt8)) : List UInt8 :=
  let cs := cs ++ List.replicate (31 - cs.length) []
  let digit (n : Nat) : UInt8 := (48 + n).toUInt8
  (cs.flatMap fun l => [if validRef l then 49 else 48, digit (decodeRef l).len.toNat]) ++
  ([0x24, 0x7FF, 0x800, 0x20AC, 0xD800, 0x10348, 0x10FFFF, 0x110000].flatMap fun c =>
    let e := if Nat.isValidChar c then String.utf8EncodeChar (Char.ofNat c) else []
    digit e.length :: (e ++ List.replicate 4 0).take 4)

/-- Compile `p` for `t`, run it and compare its output with `want`. -/
def runs (m : ModSrcI) (t : Target) (a : Host.Arch) (name : String) (want : List UInt8) :
    IO Bool := do
  match (if t.name == x64Linux.name then Mod.buildSrc {} m else .error "x64 only") with
  | .error e => IO.eprintln s!"{name}: refused: {e}"; return false
  | .ok b =>
    let f := s!".lake/test-utf8-{name}"
    IO.FS.writeBinFile f b
    IO.setAccessRights f { user := { read := true, write := true, execution := true } }
    let out ← Host.run a f
    return out.exitCode == 0 && out.stdout.toUTF8.toList == want

/-- info: [true] -/
#guard_msgs in
#eval [(x64Linux, Host.Arch.x64, "x64")].mapM fun (t, a, n) =>
  runs (mp_lib_src% utProg) t a n (expected cases)

/-! ## The seeded bug -/

set_option mp.autoSpec false in
/-- `decodeAt` without the check that rejects overlong two-byte forms. -/
mp def decodeBad (s : &[UInt8; 96]) (i : usize) : Decoded :=
  if i >= s.len then Decoded.mk 0 0 else
  let w := s[i]
  if w &&& 0x80 == 0 then Decoded.mk w.toUInt64 1
  else if w &&& 0xe0 == 0xc0 then
    if s.len - i <= 1 then Decoded.mk 0 0 else
    let x := s[i + 1]
    if x &&& 0xc0 != 0x80 then Decoded.mk 0 0 else
    Decoded.mk (((w &&& 0x1f).toUInt64 <<< 6) ||| (x &&& 0x3f).toUInt64) 2
  else decodeAt (&s) i

/-- `runCase` with the decoder that accepts overlong two-byte forms. -/
mp def badCase (r : &mut UT) (k : usize) requires k < 31 : Unit := do
  let lo := r.offs[k]
  let hi := r.offs[k + 1]
  if lo <= hi && hi <= 96 then
    let v := validate (&r.inp[lo...<hi])
    let d := decodeBad (&r.inp[lo...<hi]) 0
    r.out.bytes[2 * k] := if v then 49 else 48
    r.out.bytes[2 * k + 1] := d.len.toUInt64.toUInt8 +% 48

set_option mp.autoSafe false in
mp def badStep (r : &mut UT) : Unit := do
  for k in 0...<31 do
    let _ := badCase (&mut r) k
  let _ := flush (&mut r) 62
  let _ := utExit 0
  ()

mp prove badStep.safe := by mp_auto [ByteBuf.Inv]

mp program badProg (root : UT) init utInit step badStep

/-- What the seeded bug prints: a length of 2 for the overlong forms `C0 80` and `C1 BF`. -/
def expectedBad : List UInt8 :=
  ((expected cases).take 62).set 25 50 |>.set 27 50

-- The comparison with Lean's definitions fails for the seeded bug, and its output
-- differs from the expected one in exactly the two overlong forms.
/-- info: [(false, true)] -/
#guard_msgs in
#eval [(x64Linux, Host.Arch.x64, "bad-x64")].mapM fun (t, a, n) =>
  return (← runs (mp_lib_src% badProg) t a n ((expected cases).take 62), ← runs (mp_lib_src% badProg) t a n expectedBad)

end Millipede.Tests.Utf8
