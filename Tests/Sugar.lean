module

public import Millipede.Meta.MpDef
public import Millipede.Meta.EmitUnit
meta import Millipede.Meta.MpDef
meta import Millipede.Meta.EmitUnit

@[expose] public section

/-!
# Tests for character literals, Lean constants, references to temporaries, whole arrays as
slices, `match` on literals, `_` arms, equality on enums and range notation

Each of these forms is elaborated to a term that could be written by hand without it, so the
suite checks the value of each form on examples and that `f.safe` and `f.spec` are proved
automatically for a function that uses it. For each form a copy of one function is elaborated
with a seeded bug in that form's translation, and the copy fails an example that the original
passes. A program that uses a Lean constant is written as a build unit by `#mp_emit_unit`, which
evaluates the constant to a number.
-/

namespace Millipede.Tests.Sugar

open Millipede Std.WP

set_option experimental.vcgen true

/-! ## Character literals -/

/-- A character is a byte where a byte is expected. -/
mp def isDigit (c : UInt8) ensures result = true ↔ 48 ≤ c ∧ c ≤ 57 : Bool :=
  '0' <= c && c <= '9'

example := @isDigit.safe
example : (isDigit 0x30).run = true := rfl
example : (isDigit 0x3a).run = false := rfl

/-- A character is a word where a word is expected, and the usual escapes are accepted. -/
mp def escSum : UInt64 := '\n' +% '\r' +% '\t' +% '\\' +% '\'' +% '\x41' +% '"'
example : escSum.run = 10 + 13 + 9 + 92 + 39 + 65 + 34 := rfl

/-- A character literal next to a byte operand is a byte, on either side. -/
mp def isColon (c : UInt8) : Bool := ':' == c || c == ';'
example : (isColon 58).run = true := rfl
example : (isColon 59).run = true := rfl

/-- error: the character 'é' is not ASCII: a character literal in `mp def` is one byte -/
#guard_msgs in
mp def notAscii (c : UInt8) : Bool := c == 'é'

-- The seeded bug `char-off-by-one` gives each character the next code, and the copy fails the
-- example `isDigit 0x30 = true` above.
#guard_msgs in
set_option mp.selftest.doMutant "char-off-by-one" in
mp def isDigitM (c : UInt8) : Bool := '0' <= c && c <= '9'
example : (isDigitM 0x30).run = false := rfl

/-! ## Lean constants -/

/-- A Lean constant of type `UInt64`. -/
def maxT : UInt64 := 64

/-- A Lean abbreviation of type `UInt8`. -/
abbrev spB : UInt8 := 32

mp def addMax (n : UInt64) requires n < 100 ensures result = n + maxT : UInt64 := n + maxT

example := @addMax.safe
example : (addMax 3).run.1 = 67 := rfl

mp def isSp (c : UInt8) : Bool := c == spB
example : (isSp 32).run = true := rfl
example : (isSp 33).run = false := rfl

-- The seeded bug `const-zero` reads every constant as zero, and the copy fails the example
-- `addMax 3 = 67`.
#guard_msgs in
set_option mp.selftest.doMutant "const-zero" in
mp def addMaxM (n : UInt64) requires n < 100 : UInt64 := n + maxT
example : (addMaxM 3).run.1 = 3 := rfl

/-- The initial state of a program that counts its steps up to `maxT` and then exits. -/
mp def cInit : UInt64 := 0

mp extern noreturn "exit" cExit (code : UInt64) : UInt64

mp def cStep (s : UInt64) : UInt64 :=
  if s == maxT then
    let _x := cExit 0
    s
  else s +% 1

/-- A program whose step compares its state with the constant `maxT`. -/
def countProg : Program := ⟨Ty.u64, cInit.exp, cStep.exp⟩

theorem countProg.safe : countProg.Safe := Program.safe_of_total _ (by decide) (by decide)

#guard_msgs (drop info) in
#mp_emit_unit countProg ".lake/test-sugar-count"

/-- info: true -/
#guard_msgs in
#eval show IO Bool from do
  let bs ← IO.FS.readBinFile ".lake/test-sugar-count/main.mpb"
  let .ok u := ModUnitFile.read bs.data.toList | return false
  return u.prog.1 == "Millipede.Tests.Sugar.countProg"

/-! ## References to temporaries and whole arrays as slices -/

/-- The sum of the bytes of a slice of a four-byte array. -/
mp def sumS (s : &[UInt8; 4]) : UInt64 := do
  let mut t := 0
  for i in 0...<s.len do
    t := t +% s[i].toUInt64
  t

/-- A text of four bytes. -/
mp def tText : Arr UInt8 4 := #v['a', 'b', 'c', 'd']

/-- A whole array is the slice of all its elements. -/
mp def sumArr : UInt64 := do
  let a : Arr UInt8 4 := #v[1, 2, 3, 4]
  sumS (&a)

example := @sumArr.safe
example : sumArr.run = 10 := rfl

/-- A reference to a call's value, whole and sliced, without a `let`. -/
mp def sumText : UInt64 := sumS (&tText) +% sumS (&tText[1...<3])

example := @sumText.safe
example : sumText.run = (97 + 98 + 99 + 100) + (98 + 99) := rfl

/-- Zeroes the first cell of a slice. -/
mp def zero0 (s : &mut [UInt8; 4]) : Unit := do
  if 0 < s.len then s[0] := 0

/-- error: `&mut` needs a place; a call's value can only be passed by a shared reference -/
#guard_msgs in
mp def zeroText : Unit := zero0 (&mut tText)

-- The seeded bug `temp-wrong` binds a temporary to the default value, and the copy fails the
-- example of `sumText`.
#guard_msgs in
set_option mp.selftest.doMutant "temp-wrong" in
mp def sumTextM : UInt64 := sumS (&tText)
example : sumTextM.run = 0 := rfl

-- The seeded bug `whole-short` leaves out the last element of a whole array, and the copy fails
-- the example of `sumArr`.
#guard_msgs in
set_option mp.selftest.doMutant "whole-short" in
mp def sumArrM : UInt64 := do
  let a : Arr UInt8 4 := #v[1, 2, 3, 4]
  sumS (&a)
example : sumArrM.run = 6 := rfl

/-- An enum with a field, on which equality is not defined. -/
inductive Cmd where
  | stop
  | add (n : UInt64)
deriving Data

/-! ## `match` on literals, `_` arms and equality on enums -/

/-- A `match` on a word, with alternatives and a last arm `_`. -/
mp def reason (code : UInt64) ensures result ≤ 3 : UInt64 :=
  match code with
  | 200 => 0
  | 400 | 401 => 1
  | 404 => 2
  | _ => 3

example := @reason.safe
example : (reason 200).run = 0 := rfl
example : (reason 401).run = 1 := rfl
example : (reason 404).run = 2 := rfl
example : (reason 500).run = 3 := rfl

/-- The same function written as the `if` chain, which has the same normal form. -/
mp def reasonIf (code : UInt64) : UInt64 :=
  if code == 200 then 0 else if code == 400 || code == 401 then 1 else if code == 404 then 2
  else 3

example : reason.exp = reasonIf.exp := rfl

/-- A `match` statement on a byte computed by an expression, with character patterns. -/
mp def classOf (c : UInt8) : UInt64 := do
  let mut k := 0
  match c +% 0 with
  | 'a' | 'e' | 'i' | 'o' | 'u' => k := 1
  | ' ' => k := 2
  | _ => k := 3
  k *% 10

example := @classOf.safe
example : (classOf 'e'.toNat.toUInt8).run = 10 := rfl
example : (classOf 32).run = 20 := rfl
example : (classOf 'z'.toNat.toUInt8).run = 30 := rfl

/-- error: a `match` on a word or a byte needs a last arm `_ => …` -/
#guard_msgs in
mp def noDefault (c : UInt64) : UInt64 :=
  match c with
  | 0 => 1
  | 1 => 2

/-- error: `_` is the last arm of a `match` -/
#guard_msgs in
mp def earlyDefault (c : UInt64) : UInt64 :=
  match c with
  | _ => 1
  | 1 => 2
  | _ => 3

/-- An enum whose constructors have no fields. -/
inductive Meth where
  | get
  | head
  | post
  | other
deriving Data, DecidableEq

/-- A `match` on an enum whose last arm `_` stands for the constructors without an arm. -/
mp def methCode (m : Meth) ensures result ≤ 2 : UInt64 :=
  match m with
  | .get => 0
  | Meth.head => 1
  | _ => 2

example := @methCode.safe
example : (methCode .get).run = 0 := rfl
example : (methCode .head).run = 1 := rfl
example : (methCode .post).run = 2 := rfl
example : (methCode .other).run = 2 := rfl

/-- error: the arm `_` is never taken: every constructor has an arm -/
#guard_msgs in
mp def methAll (m : Meth) : UInt64 :=
  match m with
  | .get => 0
  | .head => 1
  | .post => 2
  | .other => 3
  | _ => 4

/-- Equality on an enum whose constructors have no fields. -/
mp def isRead (m : Meth) ensures result = (m == .get || m == .head) : Bool :=
  m == .get || Meth.head == m

example := @isRead.safe
example : (isRead .get).run = true := rfl
example : (isRead .head).run = true := rfl
example : (isRead .post).run = false := rfl

mp def sameMeth (a b : Meth) : Bool := a != b
example : (sameMeth .post .post).run = false := rfl
example : (sameMeth .post .other).run = true := rfl

/-- A comparison with a constructor is one test of the tag. -/
mp def isPost (m : Meth) : Bool := m == .post
example : isPost.exp = .case (.var .here) Meth.test2 (.atom (.lit true)) (.atom (.lit false)) :=
  rfl

/-- error: equality on an enum needs constructors without fields, but `Millipede.Tests.Sugar.Cmd.add` has one -/
#guard_msgs in
mp def cmdEq (a b : Cmd) : Bool := a == b

-- The seeded bug `match-lit-ne` tests each literal for inequality, and the copy fails the
-- example `reason 200 = 0`.
#guard_msgs in
set_option mp.selftest.doMutant "match-lit-ne" in
mp def reasonM (code : UInt64) : UInt64 :=
  match code with
  | 200 => 0
  | _ => 3
example : (reasonM 200).run = 3 := rfl

-- The seeded bug `enum-default-first` gives the first constructor the arm `_`, and the copy
-- fails the example `methCode .get = 0`.
#guard_msgs in
set_option mp.selftest.doMutant "enum-default-first" in
mp def methCodeM (m : Meth) : UInt64 :=
  match m with
  | .get => 0
  | _ => 2
example : (methCodeM .get).run = 2 := rfl

-- The seeded bug `enum-eq-ne` answers `true` for different constructors, and the copy fails the
-- example `isRead .post = false`.
#guard_msgs in
set_option mp.selftest.doMutant "enum-eq-ne" in
mp def isReadM (m : Meth) : Bool := m == .get
example : (isReadM .post).run = true := rfl

/-! ## Range notation -/

/-- A loop over `lo...<hi` and a slice `a[lo...<hi]`, whose contract states membership in a
range. -/
mp def sumMid (a : Arr UInt8 4) (lo hi : usize) requires lo ≤ hi ∧ hi ≤ 4 : UInt64 :=
  sumS (&a[lo...<hi])

example := @sumMid.safe
example : (sumMid #v[1, 2, 3, 4] 1 3).run.1 = 5 := rfl

/-- Sub-slices of a slice parameter in the three forms the meaning of a function names. -/
mp def sumParts (s : &[UInt8; 4]) (i : usize) requires 1 ≤ i ∧ i ≤ s.len : UInt64 :=
  sumS (&s[0...<i]) +% sumS (&s[1...<i]) +% sumS (&s[0...<s.len])

-- `s[0...<i]` is the view of the first `i` cells with the length `i`, `s[1...<i]` the view from 1
-- with the length `i - 1`, and `s[0...<s.len]` is `s` itself.
/--
info: def Millipede.Tests.Sugar.sumParts : Slots UInt8 4 → UInt64 → UInt64 → Id (UInt64 × Unit) :=
fun s s.len i => do
  let v ←
    do
      let x ← sumS (sview s 0 ↑i) i
      let x_1 ← sumS (sview s 1 ↑(i - 1)) (i - 1)
      pure (x.fst + x_1.fst)
  let x ← sumS s s.len
  pure (v + x.fst, ())
-/
#guard_msgs in
#print sumParts

example := @sumParts.safe
example : (sumParts (vview #v[1, 2, 3, 4] 0 4) 4 2).run.1 = (1 + 2) + 2 + 10 := rfl

mp def countIn (n : UInt64) : UInt64 := do
  let mut c := 0
  for i in (2 : UInt64)...<12 do
    if i ≤ n then c := c +% 1
  c

example := @countIn.safe
example : (countIn 5).run = 4 := rfl
example : (countIn 12).run = 10 := rfl

/-- A contract stated with membership in a range. -/
mp def inRange (j : UInt64) requires j ∈ 3...<10 ensures result ∈ 4...=10 : UInt64 := j + 1

example := @inRange.safe
example : (inRange 3).run.1 = 4 := rfl

/-- A contract with a bounded quantifier over a range. -/
mp def capTen (n : UInt64) ensures ∀ j ∈ 0...<result, j < 10 : UInt64 :=
  if n < 10 then n else 10

example := @capTen.spec

/-- Membership in a range unfolds by `simp` outside contracts too. -/
example (j : UInt64) (h : j ∈ (3 : UInt64)...<10) : 3 ≤ j := by simp at h; exact h.1

-- The seeded bug `rco-incl` includes the upper bound of `lo...<hi`, and the copy fails the
-- example `countIn 5 = 4`.
#guard_msgs in
set_option mp.selftest.doMutant "rco-incl" in
mp def countInM (n : UInt64) : UInt64 := do
  let mut c := 0
  for i in (2 : UInt64)...<12 do
    if i ≤ n then c := c +% 1
  c
example : (countInM 12).run = 11 := rfl

-- Slices are written `a[lo...<hi]` and loops `for i in lo...<hi`; the older spellings are errors
-- that name the new one.
/-- error: the slice `a[lo:hi]` is written `a[lo...<hi]` -/
#guard_msgs in
mp def oldSliceColon : UInt64 := sumS (&tText[1:3])

/-- error: the slice `a[lo...hi]` is written `a[lo...<hi]` -/
#guard_msgs in
mp def oldSliceRange : UInt64 := sumS (&tText[1...3])

/-- error: the loop range `lo...hi` is written `lo...<hi` -/
#guard_msgs in
mp def oldLoopRange : UInt64 := do
  let mut c := 0
  for i in 0...4 do
    c := c +% i
  c

end Millipede.Tests.Sugar
