module

public import Millipede.Meta.EmitUnit
meta import Millipede.Meta.EmitUnit

@[expose] public section

/-!
# The functions of the calling-convention check

scripts/check/abi-check.sh links this module's object with the C harness Tests/abicheck/harness.c and
calls each export from C through a trampoline that checks the System V AMD64 invariants. The
exports take one to six word arguments, references and slices, and return one word, two words or a
result through memory. Each `call…` export calls a C function of the harness, which checks its own
arguments and the stack alignment at its entry and overwrites every caller-saved register, and then
uses its parameters again, so a value kept in a caller-saved register across the call is caught.
-/

namespace Millipede.Tests.Abi.Lib

open Millipede

set_option mp.autoSafe false

/-- Two words, which C passes by value in two registers. -/
structure Pair where
  a : UInt64
  b : UInt64
deriving Data

/-- A function of one word. -/
mp def w1 (a : UInt64) : UInt64 := a +% 1

/-- A function of two words, weighted so that a swap shows. -/
mp def w2 (a b : UInt64) : UInt64 := a +% b *% 2

/-- A function of three words, weighted so that a swap shows. -/
mp def w3 (a b c : UInt64) : UInt64 := a +% b *% 2 +% c *% 3

/-- A function of four words, weighted so that a swap shows. -/
mp def w4 (a b c d : UInt64) : UInt64 := a +% b *% 2 +% c *% 3 +% d *% 4

/-- A function of five words, weighted so that a swap shows. -/
mp def w5 (a b c d e : UInt64) : UInt64 := a +% b *% 2 +% c *% 3 +% d *% 4 +% e *% 5

/-- A function of six words, weighted so that a swap shows. -/
mp def w6 (a b c d e f : UInt64) : UInt64 := a +% b *% 2 +% c *% 3 +% d *% 4 +% e *% 5 +% f *% 6

/-- Adds `x` to the word that `r` refers to. -/
mp def addTo (r : &mut UInt64) (x : UInt64) : Unit := do
  r := r +% x

/-- The word that `p` refers to, plus three times `x`. -/
mp def readRef (p : &UInt64) (x : UInt64) : UInt64 := p +% x *% 3

/-- The first cell of a slice plus twice the second, plus `x`. -/
mp def sliceSum (s : &[UInt64; 4]) (x : UInt64) requires 2 ≤ s.len.toNat : UInt64 :=
  s[0] +% s[1] *% 2 +% x

/-- Two words, which C returns in `rax` and `rdx`. -/
mp def pairRet (a b : UInt64) : UInt64 × UInt64 := ⟨a +% 1, b +% 2⟩

/-- Three words, which C returns through memory. -/
mp def triRet (a b c : UInt64) : UInt64 × UInt64 × UInt64 := ⟨a +% 1, ⟨b +% 2, c +% 3⟩⟩

/-- A struct of two words by value. -/
mp def pairArg (p : Pair) (x : UInt64) : UInt64 := p.a +% p.b *% 2 +% x *% 3

/-- Three words, which C passes by value in memory. -/
structure Tri where
  a : UInt64
  b : UInt64
  c : UInt64
deriving Data

/-- A struct of three words by value. -/
mp def triArg (t : Tri) (x : UInt64) : UInt64 := t.a +% t.b *% 2 +% t.c *% 3 +% x *% 4

/-- A struct of two words as the result. -/
mp def mkPair (a b : UInt64) : Pair := { a := a +% 1, b := b +% 2 }

/-- A byte widened and added to a word; C leaves the bits of a register above a narrow argument
unspecified. -/
mp def narrow (b : UInt8) (x : UInt64) : UInt64 := b.toUInt64 +% x

/-- A byte result. -/
mp def byteRet (x : UInt64) : UInt8 := x.toUInt8 +% 1

/-- Sets the first two cells of a mutable slice. -/
mp def fillSlice (s : &mut [UInt64; 4]) (x : UInt64) requires 2 ≤ s.len.toNat : Unit := do
  s[0] := x
  s[1] := x +% 1

/-- A C function of one word. -/
mp extern c "c_w1" cW1 (a : UInt64) : UInt64
  cost 100
  stack 256

/-- A C function of six words. -/
mp extern c "c_w6" cW6 (a b c d e f : UInt64) : UInt64
  cost 100
  stack 256

/-- A C function of a byte slice and a word. -/
mp extern c "c_bytes" cBytes (s : &[U8]) (x : UInt64) : UInt64
  cost 100 + s.len
  stack 256

/-- A C function that returns two words. -/
mp extern c "c_pair" cPair (a : UInt64) (hi : &mut UInt64) : UInt64
  cost 100
  stack 256

/-- Calls `c_w1` and uses its parameters after the call. -/
mp def callW1 (a b c d e f : UInt64) : UInt64 :=
  let v := cW1 a
  v +% a +% b *% 2 +% c *% 3 +% d *% 4 +% e *% 5 +% f *% 6

/-- Calls `c_w6` and uses its parameters after the call. -/
mp def callW6 (a b c d e f : UInt64) : UInt64 :=
  let v := cW6 a b c d e f
  v *% 7 +% a +% b *% 2 +% c *% 3 +% d *% 4 +% e *% 5 +% f *% 6

/-- Calls `c_bytes` on the bytes `[3, 1, 4, 1, 5]` and adds `x` after the call. -/
mp def callBytes (x : UInt64) : UInt64 := do
  let buf : Arr UInt8 5 := #v[3, 1, 4, 1, 5]
  let v := cBytes (&buf[0...<5]) x
  v +% x

/-- Calls `c_pair` and combines its two words. -/
mp def callPair (a : UInt64) : UInt64 := do
  let mut hi : UInt64 := 0
  let lo := cPair a (&mut hi)
  lo *% 3 +% hi +% a

end Millipede.Tests.Abi.Lib
