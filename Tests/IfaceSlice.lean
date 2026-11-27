module

public import Millipede.Lib.Slice
public import Millipede.Lib.SliceView
public import Millipede.Lib.ByteBuf
public import Tests.Top
public import Tests.RevChunks
-- A caller at an implementation checks the Core terms of the operations and of the generic
-- callees, which these modules keep to themselves.
import all Millipede.Lib.Slice
import all Millipede.Lib.ByteBuf
meta import Millipede.Lib.Slice
meta import Millipede.Lib.SliceView
meta import Millipede.Lib.ByteBuf
meta import Tests.Top
meta import Tests.RevChunks

@[expose] public section

/-!
# Tests for slice parameters of interface operations

An operation of `mp interface` may take a slice `&[T; n]` or `&mut [T; n]`, and an implementation
gives it by an `mp def` with the same slice parameter. This suite declares an interface `Weigh`
whose operations weigh and fill a byte slice, two implementations of it, and generic clients
that pass whole slices and sub-slices to the operations. Their contracts are proved once from the
interface's contracts, and the contracts of closed callers at each implementation are proved
automatically from the generic client's contract at that implementation. The same holds for a
generic client whose result has the implementation's own type, which is a struct.

A reactor at each implementation is compiled for x64 and arm64 Linux and run on the machine
models, and the two give the exit codes that the implementations' models predict. A wrong
contract at an implementation is not proved, and misuses of slice parameters are rejected with
messages.
-/

namespace Millipede.Tests.IfaceSlice

open Millipede Millipede.Format Millipede.Lib Std.WP
open Millipede.Tests.RevChunks (chunks exited)

set_option experimental.vcgen true

/-! ## An interface with slice parameters -/

/-- A weight of a byte slice, with an operation that fills a slice. -/
mp interface Weigh (n : Nat) where
  w : List UInt8 → UInt64
  op weigh (s : &[UInt8; n]) ensures result = w (Slots.bytes s s.len) : UInt64
  op fill (s : &mut [UInt8; n]) (v : UInt8)
    ensures ∀ k < n, s'.cell k = if k < s.len then some v else s.cell k : Unit

/-- The operation's `requires` includes what every caller guarantees of a slice argument, so an
implementation's own `requires` follows from it. -/
example : ∀ (n : Nat) (A : Weigh n) (s : Slots UInt8 n) (l : UInt64),
    l.toNat ≤ n ∧ (∀ k, k < l.toNat → s.isFull k = true) → (A.weigh s l).run.1 =
      A.w (Slots.bytes s l.toNat) :=
  @Weigh.weigh.post

section
variable (n : Nat) (hn : n < 2 ^ 32)

set_option mp.autoSpec false in
/-- The length of a slice. -/
mp def lenW (s : &[UInt8; n]) ensures result = (Slots.bytes s s.len).length.toUInt64 : UInt64 :=
  s.len.toUInt64

set_option mp.autoSpec false in
/-- The first byte of a slice, or 0. -/
mp def firstW (s : &[UInt8; n]) ensures result = ((Slots.bytes s s.len).headD 0).toUInt64 :
    UInt64 :=
  if s.len == 0 then 0 else s[0].toUInt64

mp prove lenW.spec := by
  intro s sl; vcgen [lenW]; simp_all [Slots.bytes]

mp prove firstW.spec := by
  intro s sl; vcgen [firstW]
  all_goals simp_all [List.headD_eq_head?_getD, Slots.bytes_head?, Nat.pos_iff_ne_zero,
    ← UInt64.toNat_inj]
  all_goals rfl

include hn

/-- The weight is the length. -/
mp implementation Len.impl : Weigh n where
  w l := l.length.toUInt64
  op weigh := lenW n
  op fill := Slice.fill UInt8 n hn

/-- The weight is the first byte. -/
mp implementation First.impl : Weigh n where
  w l := (l.headD 0).toUInt64
  op weigh := firstW n
  op fill := Slice.fill UInt8 n hn
end

/-! ## Generic clients -/

section
variable (n : Nat) (A : Weigh n)

/-- Weighs the slice in two parts, before and after `k`. -/
mp def twoParts (s : &[UInt8; n]) (k : usize) requires k ≤ s.len
    ensures result = A.w (Slots.bytes s k) +% A.w ((Slots.bytes s s.len).drop k) : UInt64 :=
  let a := A.weigh (&s[0...<k])
  let b := A.weigh (&s[k...<s.len])
  a +% b

set_option mp.autoSpec false in
/-- Fills the first `k` cells with `v` and weighs the whole slice. -/
mp def fillWeigh (s : &mut [UInt8; n]) (k : usize) (v : UInt8) requires k ≤ s.len
    ensures result = A.w (Slots.bytes s' s.len) : UInt64 := do
  let _ := A.fill (&mut s[0...<k]) v
  A.weigh (&s)

mp prove fillWeigh.spec := by
  intro s sl k v
  vcgen [fillWeigh]
  case vc1 h => exact sview_pre_zero h.2.2 h.1 h.2.1
  case vc2 h _ _ _ _ => exact ⟨h.2.1, fun j hj => by simp [h.2.2 j hj]⟩
  all_goals simp_all
end

/-! ## Contracts at an implementation -/

/-- The contract of `twoParts` at `Len.impl`, cited without a proof. -/
mp def lenParts (s : &[UInt8; 16]) requires 3 ≤ s.len
    ensures result = (Slots.bytes s 3).length.toUInt64 +%
      ((Slots.bytes s s.len).drop 3).length.toUInt64 : UInt64 :=
  twoParts (A := Len.impl 16 (by decide)) (&s) 3

/-- The contract of `twoParts` at `First.impl`. -/
mp def firstParts (s : &[UInt8; 16]) requires 3 ≤ s.len
    ensures result = ((Slots.bytes s 3).headD 0).toUInt64 +%
      (((Slots.bytes s s.len).drop 3).headD 0).toUInt64 : UInt64 :=
  twoParts (A := First.impl 16 (by decide)) (&s) 3

/-! ## A result of the implementation's type

`Fold` is an interface whose abstract type is the state of a fold over byte slices. A generic
client returns a value of that type, which at an implementation is a struct. -/

/-- A fold over byte slices. -/
mp interface Fold (n : Nat) where
  S : Type
  f : S → List UInt8 → S
  op step (a : S) (x : &[UInt8; n]) ensures result = f a (Slots.bytes x x.len) : S

section
variable (n : Nat) (F : Fold n)

/-- Folds the two parts of a slice at `k`. -/
mp def foldTwo (a : F.S) (s : &[UInt8; n]) (k : usize) requires k ≤ s.len
    ensures result = F.f (F.f a (Slots.bytes s k)) ((Slots.bytes s s.len).drop k) : F.S :=
  let b := F.step a (&s[0...<k])
  F.step b (&s[k...<s.len])
end

/-- A count of slices and of their bytes. -/
structure Tally where
  parts : UInt64
  bytes : UInt64
deriving Data

/-- One slice more, and its bytes. -/
def tallyF (t : Tally) (l : List UInt8) : Tally :=
  { parts := t.parts + 1, bytes := t.bytes + l.length.toUInt64 }

set_option mp.autoSpec false in
mp def tallyStep (t : Tally) (x : &[UInt8; 16]) ensures result = tallyF t (Slots.bytes x x.len) :
    Tally :=
  { parts := t.parts +% 1, bytes := t.bytes +% x.len.toUInt64 }

mp prove tallyStep.spec := by
  intro t x xl; vcgen [tallyStep]; simp_all [tallyF, Slots.bytes]

mp implementation Tally.impl : Fold 16 where
  S := Tally
  f := tallyF
  op step := tallyStep

/-- The contract of `foldTwo` at `Tally.impl`, whose result type is the struct `Tally`, is cited
without a proof. -/
mp def tallyTwo (s : &[UInt8; 16]) requires 2 ≤ s.len
    ensures result = tallyF (tallyF { parts := 0, bytes := 0 } (Slots.bytes s 2))
      ((Slots.bytes s s.len).drop 2) : Tally :=
  foldTwo (F := Tally.impl) { parts := 0, bytes := 0 } (&s) 2

-- The callers call the generic clients at the implementations through the functions
-- `lenParts.twoParts_at` and `tallyTwo.foldTwo_at`, whose contracts are the clients' contracts
-- with the implementations' types and models, and their own contracts were proved from them.
run_cmd do
  for n in [`lenParts.spec, `firstParts.spec, `tallyTwo.spec, `lenParts.twoParts_at.spec,
      `tallyTwo.foldTwo_at.spec] do
    unless (← Lean.getEnv).contains (`Millipede.Tests.IfaceSlice ++ n) do
      throwError "{n} should exist"

/-! ## A reactor at each implementation -/

mp extern noreturn "exit" wExit (code : UInt64) : UInt64

section
variable (A : Weigh 16)

set_option mp.autoSafe false in
/-- Reads up to 16 bytes and exits with `a + 16 * c` modulo 256, where `a` weighs the bytes in
two parts at 1 and `c` weighs them after the first is set to 5. It exits with 0 at the end of
input and with 1 when fewer than two bytes arrive. -/
mp def wStep (b : &mut ByteBuf 16) : Unit := do
  b.len := 0
  let r := ByteBuf.readFrom (&mut b) 0
  if r == 0 then
    let _x := wExit 0
    ()
  else if b.len ≥ 2 then
    let a := twoParts (A := A) (&b.bytes[0...<b.len]) 1
    let c := fillWeigh (A := A) (&mut b.bytes[0...<b.len]) 1 5
    let _x := wExit ((a +% c *% 16) &&& 255)
    ()
  else
    let _x := wExit 1
    ()

mp prove wStep.safe := by mp_auto [ByteBuf.Inv]
end

mp def wInit : ByteBuf 16 := ByteBuf.new

mp def lenStep (b : &mut ByteBuf 16) : Unit := wStep (A := Len.impl 16 (by decide)) (&mut b)
mp def firstStep (b : &mut ByteBuf 16) : Unit := wStep (A := First.impl 16 (by decide)) (&mut b)

mp program lenProg (root : ByteBuf 16) init wInit step lenStep
mp program firstProg (root : ByteBuf 16) init wInit step firstStep

example : lenProg.Safe := lenProg.safe
example : firstProg.Safe := firstProg.safe

/-- The exit code of `p` on the input `bs` when compiled for `t` and run on the machine model. -/
def exitOn (t : Target) (p : Program) (bs : List UInt8) : Option (List UInt64) :=
  (Tests.Top.runCompiledOn t (chunks [bs]) p 100000).bind fun r =>
    r.1.getLast?.map (·.args)

-- For the bytes 7 9 4, `Len.impl` gives 1 + 2 = 3 and 3, so 3 + 48 = 51; `First.impl` gives
-- 7 + 9 = 16 and 5, so 16 + 80 = 96.
#guard exited 51 (lenProg.events (chunks [[7, 9, 4]]) 3)
#guard exited 96 (firstProg.events (chunks [[7, 9, 4]]) 3)
#guard exitOn x64Linux lenProg [7, 9, 4] = some [51]
#guard exitOn arm64Linux lenProg [7, 9, 4] = some [51]
#guard exitOn x64Linux firstProg [7, 9, 4] = some [96]
#guard exitOn arm64Linux firstProg [7, 9, 4] = some [96]
-- The machine runs agree with the source traces and their bounds on both targets.
#guard [lenProg, firstProg].all fun p =>
  Tests.Top.agreesOn x64Linux (chunks [[7, 9, 4]]) p 100000 &&
  Tests.Top.agreesOn arm64Linux (chunks [[7, 9, 4]]) p 100000

/-! ## Negative checks -/

-- A wrong contract at an implementation is not proved: `Len.impl` weighs the length, not the
-- first byte.
/--
info: the contract of `badParts` was not proved automatically; prove it with `mp prove badParts.spec := …` (the goal is `badParts.SpecGoal`); left:
-/
#guard_msgs (substring := true) in
mp def badParts (s : &[UInt8; 16]) requires 3 ≤ s.len
    ensures result = ((Slots.bytes s 3).headD 0).toUInt64 +%
      (((Slots.bytes s s.len).drop 3).headD 0).toUInt64 : UInt64 :=
  twoParts (A := Len.impl 16 (by decide)) (&s) 3

run_cmd do
  if (← Lean.getEnv).contains `Millipede.Tests.IfaceSlice.badParts.spec then
    throwError "badParts.spec should not exist"

/-- error: a slice is passed by reference: `&[UInt8; n]` or `&mut [UInt8; n]` -/
#guard_msgs in
mp interface ByValue (n : Nat) where
  op weigh (s : [UInt8; n]) : UInt64

/--
error: the operation `fill` of `Millipede.Tests.IfaceSlice.Weigh` takes `s` as a mutable slice `&mut [T; n]`, but `lenW` takes it as a shared slice `&[T; n]`
-/
#guard_msgs in
mp implementation Wrong.impl : Weigh 16 where
  w l := l.length.toUInt64
  op weigh := lenW 16
  op fill := lenW 16

section
variable (A : Weigh 16)

/--
error: parameter `s` of `A.fill` is `&mut (Slice UInt8 16)`: pass `&mut p` for a place `p`
-/
#guard_msgs in
mp def fillShared (s : &mut [UInt8; 16]) : Unit := A.fill (&s) 3

/--
error: parameter `s` of `A.weigh` is a slice of an array of 16 elements (`[T; 16]`), but this is a slice of an array of 8 elements
-/
#guard_msgs in
mp def weighShort (a : &Arr UInt8 8) : UInt64 := A.weigh (&a[0...<4])
end

end Millipede.Tests.IfaceSlice
