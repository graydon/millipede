module

public import Millipede.Meta
public import Millipede.Lib.Writer
open Millipede

set_option experimental.vcgen true

/-!
# Proof-shaped ergonomics tests

Tests for ergonomic extensions over `Millipede/Meta/`:

1. `Writer` and `StickyWriter` over struct array fields (single-level, nested, generic structs,
   local structs, passing `&mut w` to helpers, and refusal on shared borrows, read-only aliases,
   and indexed fields).
2. `atomic` functions taking `&mut Reader`, `&mut Writer`, or `&mut StickyWriter` parameters (direct
   validation, loops with invariants, `c.takeSlice` / `c.dropBack`, caller-to-callee
   `Window.recastK` composition via `return` and `match`, mixed `Reader` + struct parameters,
   struct-field writers/readers inside `atomic` callers, generic `atomic` readers/writers, and
   refusals on post-write `err`).
3. Slicing struct array fields and mixed generic + concrete `mp def` definitions in a single
   compiled `mp unit`.
-/

namespace Millipede.TestErgonomics

public structure Inner where
  arr : Arr UInt8 8
  deriving Data

public structure Pkt where
  tag : UInt64
  buf : Arr UInt8 16
  inner : Inner
  deriving Data

public structure Outer where
  pkt : Pkt
  deriving Data

public structure GhostLen where
  len : UInt64
  buf : Arr UInt8 16
  bound : len.toNat ≤ 16
  deriving Data

public structure Boxed (T : Type) (n : Nat) where
  count : UInt64
  data : Arr T n
  deriving Data

-- =========================================================================
-- 1. Slicing struct array fields
-- =========================================================================

public mp def sumSlice (s : &[UInt8]) : UInt8 := do
  let mut acc : UInt8 := 0
  for i in 0...<min s.len 64 do
    acc := acc +% s[i]
  return acc

public mp def atomic fillSlice (s : &mut [UInt8]) (v : UInt8) : Result Unit Unit := do
  if s.len == 0 then return err ()
  for i in 0...<min s.len 64 do
    s[i] := v
  return ok ()

public mp def atomic fillPktField (p : &mut Pkt) (lo hi : usize) (v : UInt8) :
    Result Unit Unit := do
  if hi < lo || 16 < hi then return err ()
  return fillSlice (&mut p.buf[lo...<hi]) v

public mp def atomic fillInnerField (p : &mut Pkt) (lo hi : usize) (v : UInt8) :
    Result Unit Unit := do
  if hi < lo || 8 < hi then return err ()
  return fillSlice (&mut p.inner.arr[lo...<hi]) v

public mp def readOuterSlice (o : &Outer) (lo hi : usize) requires lo ≤ hi ∧ hi ≤ 8 : UInt8 :=
  sumSlice (&o.pkt.inner.arr[lo...<hi])

public mp def sumPktFieldFor (p : &Pkt) : UInt8 := do
  let mut acc : UInt8 := 0
  for b in p.buf do
    acc := acc +% b
  return acc

public mp def atomic fillGhostLenField (p : &mut GhostLen) (lo hi : usize) (v : UInt8) :
    Result Unit Unit := do
  if hi < lo || 16 < hi then return err ()
  return fillSlice (&mut p.buf[lo...<hi]) v

section
variable {T : Type} {n : Nat}
public mp def writeSliceElem (s : &mut [T]) (i : usize) (x : T) requires i < s.len : Unit := do
  s[i] := x

public mp def writeBoxedField (b : &mut Boxed T n) (i : usize) (x : T)
    requires i < n ∧ n ≤ sizeMax : Unit :=
  writeSliceElem (&mut b.data[0...<n]) i x

public mp def writeWholeBoxedField (b : &mut Boxed T n) (i : usize) (x : T)
    requires i < n ∧ n ≤ sizeMax : Unit :=
  writeSliceElem (&mut b.data) i x
end

-- =========================================================================
-- 2. Writer & StickyWriter over struct fields (positive + helpers + negative)
-- =========================================================================

public mp def writePktField (p : &mut Pkt) : Unit := do
  let mut w := p.buf.writer
  w.put 7

public mp def writeInnerField (p : &mut Pkt) : Unit := do
  let mut w := p.inner.arr.writer
  w.put 9

public mp def writeOuterField (o : &mut Outer) : Unit := do
  let mut w := o.pkt.inner.arr.writer
  w.put 3

public mp def stickyPktField (p : &mut Pkt) : Bool := do
  let mut w := p.buf.stickyWriter
  w.put 7
  w.ok

public mp def stickyInnerField (p : &mut Pkt) : Bool := do
  let mut w := p.inner.arr.stickyWriter
  w.put 9
  w.ok

public mp def stickyFinishField (p : &mut Pkt) : Result Unit usize := do
  let mut w := p.buf.stickyWriter
  w.put 1
  w.put 2
  return w.finish

public mp def writeTwoHelper (w : &mut Writer UInt8) requires 2 ≤ w.len : Unit := do
  w.put 11
  w.put 22

public mp def writePktViaHelper (p : &mut Pkt) : Unit := do
  let mut w := p.buf.writer
  writeTwoHelper (&mut w)

public mp def writeInnerViaHelper (p : &mut Pkt) : Unit := do
  let mut w := p.inner.arr.writer
  writeTwoHelper (&mut w)

public mp def stickyHelper (w : &mut StickyWriter UInt8) : Bool := do
  w.put 5
  w.ok

public mp def stickyPktViaHelper (p : &mut Pkt) : Bool := do
  let mut w := p.buf.stickyWriter
  stickyHelper (&mut w)

public mp def writeLocalStructField (x : UInt8) : UInt8 := do
  let mut b : Arr UInt8 16 := .replicate _ 0
  let mut a : Arr UInt8 8 := .replicate _ 0
  let mut p : Pkt := Pkt.mk 0 b (Inner.mk a)
  let mut w := p.buf.writer
  w.put x
  w.put 1
  writeTwoHelper (&mut w)
  p.buf[0]

public mp def writeFieldLoop (p : &mut Pkt) : Unit := do
  let mut w := p.buf.writer
  for _ in 0...<4 invariant pref _ => w'.end = 16 ∧ w'.pos = pref.length do
    w.put 1

public mp def writeTwoPktFields (p : &mut Pkt) : Unit := do
  p.tag := 1
  let mut w1 := p.buf.writer
  w1.put 10
  let mut w2 := p.inner.arr.writer
  w2.put 20

public mp def writeGhostLenField (p : &mut GhostLen) : Unit := do
  let mut w := p.buf.writer
  w.put 1

section
variable {T : Type} {n : Nat}
public mp def writeBoxedFieldWriter (b : &mut Boxed UInt8 n) requires 1 ≤ n ∧ n ≤ sizeMax : Unit := do
  let mut w := b.data.writer
  w.put 1
end

public mp def readOuterReader (o : &Outer) : UInt8 := do
  let mut c := o.pkt.inner.arr.reader
  if 0 < c.len then return c.peek
  return 0

/-- error: `p` is not mutable; declare it with `let mut` -/
#guard_msgs in
public mp def badSharedFieldWriter (p : &Pkt) : Unit := do
  let mut w := p.buf.writer
  w.put 1

/-- error: a writer writes an exclusive slice parameter or an array variable, but this is not one -/
#guard_msgs in
public mp def badIndexedFieldWriter (a : &mut Arr Pkt 2) (i : usize) requires i < 2 : Unit := do
  let mut w := a[i].buf.writer
  w.put 1

/--
error: `r` names a place through a shared borrow, through which nothing is written; borrow it with `&mut` to write it
-/
#guard_msgs in
public mp def badAliasFieldWriterCheck (p : &mut Pkt) : Unit := do
  let r := &p.buf
  let mut w := r.writer
  w.put 1

/-- error: a writer advances, so it is bound by `let mut` -/
#guard_msgs in
public mp def badImmutableFieldWriter (p : &mut Pkt) : Unit := do
  let w := p.buf.writer
  w.put 1

-- =========================================================================
-- 3. atomic combined with Reader / Writer / StickyWriter
-- =========================================================================

public mp def atomic atomicReaderPeek (c : &mut Reader UInt8) : Result Unit UInt8 := do
  if c.len == 0 then return err ()
  let v := c.peek
  c.advance 1
  return ok v

public mp def atomic atomicReaderLoop (c : &mut Reader UInt8) : Result Unit Unit := do
  if c.len < 4 then return err ()
  for _ in 0...<4 invariant pref _ => c'.lo = c.lo + pref.length ∧ c'.hi = c.hi do
    c.advance 1
  return ok ()

public mp def atomic atomicWriterTwo (w : &mut Writer UInt8)
    ensures result = ok () → w'.pos = w.pos + 2 : Result Unit Unit := do
  if w.len < 2 then return err ()
  w.put 1
  w.put 2
  return ok ()

public mp def atomic atomicStickyTwo (w : &mut StickyWriter UInt8) : Result Unit Bool := do
  if w.len < 2 then return err ()
  w.put 1
  w.put 2
  return ok w.ok

public mp def atomic atomicWriterLoop (w : &mut Writer UInt8) : Result Unit Unit := do
  if w.len < 4 then return err ()
  for _ in 0...<4 invariant pref _ => w'.pos = w.pos + pref.length ∧ w'.end = w.end do
    w.put 1
  return ok ()

public mp def atomic atomicReaderCaller (c : &mut Reader UInt8) : Result Unit UInt8 := do
  if c.len < 2 then return err ()
  return atomicReaderPeek (&mut c)

public mp def atomic atomicPktDirectWriter (p : &mut Pkt) : Result Unit Unit := do
  if p.tag == 0 then return err ()
  let mut w := p.buf.writer
  w.put 1
  w.put 2
  return ok ()

public mp def atomic atomicPktWriterCaller (p : &mut Pkt) : Result Unit Unit := do
  if p.tag == 0 then return err ()
  let mut w := p.buf.writer
  return atomicWriterTwo (&mut w)

public mp def atomic atomicPktReaderCaller (p : &mut Pkt) : Result Unit UInt8 := do
  if p.tag == 0 then return err ()
  let mut c := p.buf.reader
  return atomicReaderPeek (&mut c)

public mp def atomic atomicStickyCaller (w : &mut StickyWriter UInt8) : Result Unit Bool := do
  if w.len < 2 then return err ()
  return atomicStickyTwo (&mut w)

public mp def atomic atomicReaderTakeAndDrop (c : &mut Reader UInt8) : Result Unit UInt8 := do
  if c.len < 3 then return err ()
  let head := c.takeSlice 2
  c.dropBack 1
  return ok head[0]

public mp def atomic atomicMatchWriterCaller (w : &mut Writer UInt8) : Result Unit Unit := do
  if w.len < 3 then return err ()
  match atomicWriterTwo (&mut w) with
  | err _ => return err ()
  | ok _ =>
    w.put 3
    return ok ()

public mp def atomic atomicMatchWriterUnchecked (w : &mut Writer UInt8) : Result Unit Unit := do
  match atomicWriterTwo (&mut w) with
  | err _ => return err ()
  | ok _ => return ok ()

public mp def atomic atomicReaderAndPkt (c : &mut Reader UInt8) (p : &mut Pkt) :
    Result Unit UInt8 := do
  if c.len == 0 then return err ()
  let v := c.peek
  c.advance 1
  p.tag := v.toUInt64
  return ok v

/--
error: `Millipede.TestErgonomics.badAtomicPktWriter` is marked `atomic`, but `return err ()`, which may give `err`, can follow the assignment to `p.buf[…]`; validate before the first write, and call an atomic function last or `match` on its result
-/
#guard_msgs in
public mp def atomic badAtomicPktWriter (p : &mut Pkt) : Result Unit Unit := do
  let mut w := p.buf.writer
  w.put 1
  if p.tag == 0 then return err ()
  return ok ()

/--
error: `Millipede.TestErgonomics.badAtomicTakeBeforeErr` is marked `atomic`, but `return err ()`, which may give `err`, can follow the assignment to `c`; validate before the first write, and call an atomic function last or `match` on its result
-/
#guard_msgs in
public mp def atomic badAtomicTakeBeforeErr (c : &mut Reader UInt8) : Result Unit Unit := do
  if c.len < 2 then return err ()
  let head := c.takeSlice 1
  if c.len == 0 || head[0] == 0 then return err ()
  return ok ()

-- =========================================================================
-- 4. Mixed generic + concrete functions in one module + mp unit
-- =========================================================================

section
variable {T : Type}
private mp def genPrivId (x : T) : T := x
public mp def genIdentity (x : T) : T := genPrivId x

public mp def atomic genAtomicReaderPeek (c : &mut Reader T) : Result Unit T := do
  if c.len == 0 then return err ()
  let v := c.peek
  c.advance 1
  return ok v

public mp def atomic genAtomicWriterPut (w : &mut Writer T) (v : T) : Result Unit Unit := do
  if w.len == 0 then return err ()
  w.put v
  return ok ()
end

section
variable {T : Type} {n : Nat}
public mp def atomic atomicGenericBoxedWriter (b : &mut Boxed T n) (v : T)
    requires n ≤ sizeMax : Result Unit Unit := do
  if n == 0 then return err ()
  let mut w := b.data.writer
  return genAtomicWriterPut (&mut w) v
end

public mp def concreteFirst (x : UInt64) : UInt64 := x +% 1

section
variable {T : Type}
public mp def genAfterConcrete (x : T) (y : UInt64) : UInt64 := concreteFirst y
end

public mp def atomic callGenReaderAndWriter (p : &mut Pkt) : Result Unit UInt8 := do
  if p.tag == 0 then return err ()
  let mut c := p.inner.arr.reader
  match genAtomicReaderPeek (&mut c) with
  | err _ => return err ()
  | ok v =>
    let mut w := p.buf.writer
    match genAtomicWriterPut (&mut w) v with
    | err _ => return err ()
    | ok _ => return ok v

public mp def concreteCallsGeneric (x : UInt64) (y : UInt8) (p : &mut Pkt) : Result Unit UInt8 := do
  let t := genIdentity x
  let b := genIdentity y
  p.tag := concreteFirst t +% b.toUInt64
  return callGenReaderAndWriter (&mut p)

-- =========================================================================
-- 5. mp_norm VC normalization for Reader / Writer / Slice / Range
-- =========================================================================

set_option mp.autoProve false in
public mp def normReaderRead (c : &mut Reader UInt8)
    ensures c'.hi = c.hi : Result Unit UInt8 := do
  if c.len < 2 then return err ()
  let v := c.peek
  c.advance 2
  return ok v

mp prove normReaderRead by
  mp_vcgen
  all_goals mp_norm
  all_goals try (first | trivial | omega | grind)

set_option mp.autoProve false in
public mp def normWriterLoop (w : &mut Writer UInt8) : Result Unit Unit := do
  if w.len < 4 then return err ()
  for _ in 0...<4 invariant pref _ => w'.pos = w.pos + pref.length ∧ w'.end = w.end do
    w.put 1
  return ok ()

mp prove normWriterLoop by
  mp_vcgen
  all_goals mp_norm [List.length_append, List.length_singleton]
  all_goals try (first | trivial | omega | grind)

set_option mp.autoProve false in
public mp def normSliceExtra (s : &mut [UInt8]) (x : UInt8)
    requires x < 10 : Result Unit UInt8 := do
  if s.len < 1 then return err ()
  s[0] := x
  return ok s[0]

mp prove normSliceExtra by
  mp_vcgen
  all_goals mp_norm [Nat.add_zero]
  all_goals mp_norm
  all_goals (first | trivial | omega)

-- =========================================================================
-- 6. Prefix `try?` for `Result` propagation
-- =========================================================================

private mp def tryHelper (x : UInt32) : Result UInt8 UInt32 := do
  if x == 0 then return err 1
  return ok (x +% 10)

private mp def tryUnitHelper (x : UInt32) : Result UInt8 Unit := do
  if x == 0 then return err 2
  return ok ()

public mp def tryChain (a b : UInt32) : Result UInt8 UInt32 := do
  let x := try? tryHelper a
  let mut y : UInt32 := try? tryHelper b
  try? tryUnitHelper x
  let _ := try? tryHelper y
  y := y +% x
  return ok y

public mp def tryInBranch (flag : Bool) (a : UInt32) : Result UInt8 UInt32 := do
  let mut acc : UInt32 := 1
  if flag then
    try? tryUnitHelper a
    acc := acc +% 2
  return ok acc

set_option mp.autoProve false in
public mp def tryWithReader (c : &mut Reader UInt8) : Result Unit UInt8 := do
  let x := try? atomicReaderPeek (&mut c)
  return ok x

mp prove tryWithReader by
  mp_vcgen
  all_goals mp_norm
  all_goals try (first | trivial | omega | grind)

mp unit

/--
error: `try?` can only be used in a function returning `Result`, but UInt64 is returned
-/
#guard_msgs in
mp def tryNonResultFn (x : UInt32) : UInt64 := do
  let y := try? tryHelper x
  return y.toUInt64

/--
error: `try?` expects a `Result`, but this expression has type UInt32
-/
#guard_msgs in
mp def tryNonResultExpr (x : UInt32) : Result UInt8 UInt32 := do
  let y := try? (x +% 1)
  return ok y

/--
error: `try?` expects error type Unit, but this expression has error type UInt8
-/
#guard_msgs in
mp def tryErrMismatch (x : UInt32) : Result Unit UInt32 := do
  let y := try? tryHelper x
  return ok y

/--
error: the block ends here without a value of type Result UInt8 UInt32
-/
#guard_msgs in
mp def tryEndsBlock (x : UInt32) : Result UInt8 UInt32 := do
  let y := try? tryHelper x

/--
error: this expression is not part of Millipede
-/
#guard_msgs in
mp def tryBareRefused (x : UInt32) : Result UInt8 UInt32 := do
  let y := try tryHelper x
  return ok y

/--
error: `try` is not part of Millipede, which has no exceptions; a function that can fail returns a `Result`
-/
#guard_msgs in
mp def tryCatchRefused (x : UInt32) : Result UInt8 UInt32 := do
  try
    return ok x
  catch _ =>
    return err 0

end Millipede.TestErgonomics

#guard (Millipede.Tests.MetaErgonomics.interface.exports.map (·.name)).contains
  "Millipede.TestErgonomics.concreteCallsGeneric"
#guard !(Millipede.Tests.MetaErgonomics.interface.exports.map (·.name)).contains
  "Millipede.TestErgonomics.genPrivId"
