module

public import Millipede.Tests.MetaGapsAConsts
public import Millipede.Compile.Borrow
public meta import Millipede.Compile.Borrow
open Millipede

/-!
# Tests of constant folding, conversions, checked operations, anonymous borrows and field slicing

The functions in this module exercise arithmetic and checked operations on same-module and
imported constants, scalar conversions on natural number constants, character literals in
constant declarations, shared borrows of anonymous constructors, and slicing of array fields inside
references and local structures.
-/

set_option experimental.vcgen true

namespace Millipede.Tests.MetaGapsA

open Millipede.Tests.MetaGapsAConsts
open Millipede.Core

/-- Same-module `'#'` character constant as a 64-bit unsigned word. -/
public abbrev localTagU64 : UInt64 := '#'

/-- Same-module `'#'` character constant as a natural number. -/
public abbrev localTagNat : Nat := '#'

/-- Same-module size constant used in folded arithmetic and checked subtraction. -/
public abbrev localFlush : usize := 8

/-- Same-module natural number constant for byte arithmetic. -/
public abbrev localByteNat : Nat := 100

/-- Same-module 64-bit unsigned shift count. -/
public abbrev localBigNat : Nat := 1 <<< 41

/-- A natural number constant exceeding 32 bits for testing `toUInt32` bounds checks. -/
public abbrev tooBigU32 : Nat := 4294967296

/-! ## Constant folding and scalar conversions -/

mp def localArithFold : usize := localFlush - 1 + 2
mp def localArithPlain : usize := 9

mp def importedArithFold : usize := flushEvery - 1 + blockLen.toUsize
mp def importedArithPlain : usize := 1031

mp def bitBoolFold : UInt64 :=
  if (true && false) || !(false : Bool) then ((~~~(1 : UInt8)).toUInt64) +% (1000 : UInt64)
  else 0
mp def bitBoolPlain : UInt64 := if true then (254 : UInt64) +% 1000 else 0

mp def convFold : UInt64 :=
  blockLen.toUInt64 +% bigShift.toUInt64 +% localBigNat.toUInt64 +% maxU32Nat.toUInt32.toUInt64 +%
    smallByte.toUInt8.toUInt64 +% localByteNat.toUInt8.toUInt64 +% Inner.innerLen.toUInt64 +%
    tagU64 +% localTagU64 +% tagU8.toUInt64 +% tagU32.toUInt64 +% Inner.innerTag
mp def convFoldPlain : UInt64 :=
  1024 +% 1099511627776 +% 2199023255552 +% 4294967295 +% 200 +% 100 +% 64 +%
    35 +% 35 +% 35 +% 35 +% 33

mp def signedConvFold : Int64 :=
  tagI64 +% tagI32.toInt64 +% bigShift.toInt64 +% (localByteNat.toInt32).toInt64
mp def signedConvPlain : Int64 :=
  (35 : Int64) +% 35 +% 1099511627776 +% 100

mp def checkedConstOk : Result Unit usize := flushEvery -? 1
mp def checkedConstLocal : Result Unit usize := localFlush -? 1
mp def checkedConstPlain : Result Unit usize := .ok 7

mp def checkedConstErr : Result Unit UInt8 := smallByte.toUInt8 +? localByteNat.toUInt8
mp def checkedConstErrPlain : Result Unit UInt8 := .err ()

example : localArithFold.core.body = localArithPlain.core.body := by with_unfolding_all rfl
example : importedArithFold.core.body = importedArithPlain.core.body := by with_unfolding_all rfl
example : convFold.core.body = convFoldPlain.core.body := by with_unfolding_all rfl
example : signedConvFold.core.body = signedConvPlain.core.body := by with_unfolding_all rfl
example : checkedConstOk.core.body = checkedConstPlain.core.body := by with_unfolding_all rfl
example : checkedConstLocal.core.body = checkedConstPlain.core.body := by with_unfolding_all rfl
example : checkedConstErr.core.body = checkedConstErrPlain.core.body := by with_unfolding_all rfl

mp def charSpecCheck (c : UInt64)
    requires c = localTagNat ∧ tagNat = 35
    ensures result = 35 : UInt64 :=
  c +% (localTagU64 - tagU64) +% ((flushEvery - 1).toUInt64 - 7)

-- size placeholders in generic functions stay symbolic instead of folding
section
variable {n : Nat}
mp def sizeSub (_a : &(Arr UInt64 n)) requires 1 ≤ n : usize := n - 1
end

/-! ## Checked arithmetic on variables -/

mp def checkedAddU64 (x y : UInt64)
    ensures (∀ s, result = .ok s → x + y = s.toNat) ∧ (result = .err () → 18446744073709551615 < x + y) :
    Result Unit UInt64 :=
  x +? y

mp def checkedSubU8 (x y : UInt8) : UInt8 := do
  let mut out : UInt8 := 0
  match x -? y with
  | .ok d => out := d
  | .err _ => out := 0
  out

mp def checkedMulU8 (x y : UInt8) : Result Unit UInt8 := x *? y

mp def checkedSubUsize (x y : usize) : Result Unit usize := x -? y

mp def checkedAddUsize (x y : usize) requires x + y < 4294967296 ensures result = x + y : usize := do
  let mut out : usize := 0
  match x +? y with
  | .ok s => out := s
  | .err _ => out := 0
  out

mp def checkedMulUsize (x y : usize) requires x * y < 4294967296 ensures result = x * y : usize := do
  let mut out : usize := 0
  match x *? y with
  | .ok p => out := p
  | .err _ => out := 0
  out

mp def useCrossChecked (x : UInt64) : Result Unit UInt64 := exportedCheckedStep x

/-! ## Shared borrows of anonymous constructors -/

mp def sumPt (p : &Point) : UInt64 := p.x +% p.y

mp def anonBorrowCall (a b : UInt64) : UInt64 := do
  let r : &Point := &⟨a, b⟩
  let s1 := sumPt (&⟨a, b⟩)
  let s2 := sumPt (&(⟨b, a⟩ : Point))
  s1 +% s2 +% r.x

mp def anonFold (a b : UInt64) : UInt64 := sumPt (&⟨a, b⟩)
mp def anonFoldPlain (a b : UInt64) : UInt64 := do
  let literal : Point := ⟨a, b⟩
  sumPt (&literal)

example : anonFold.core.body = anonFoldPlain.core.body := by with_unfolding_all rfl

section
variable {T : Type}
mp def genTake (v : &T) (_other : T) : UInt64 := 1
end

mp def anonBorrowGeneric (x : UInt64) (p : Point) : UInt64 :=
  genTake (&⟨x, 2⟩) p

/-! ## Slicing of array fields in references and local structures -/

mp def sumSlice (s : &[UInt64]) requires s.len ≤ 6 : UInt64 := do
  let mut acc : UInt64 := 0
  for i in 0...<min s.len 6 do
    acc := acc +% s[i]
  acc

mp def readFieldSlices (b : &Buf) (a c : usize)
    requires a + 2 ≤ c ∧ c ≤ 6 : UInt64 := do
  let part := &b.data[a...<c]
  let sub := &b.inner.arr[1...<4]
  let sub2 := &part[0...<2]
  let whole := sumSlice (&b.data)
  let partialSum := sumSlice (&b.data[a...<c])
  whole +% partialSum +% part[0] +% sub[1] +% sub2[0]

set_option mp.autoProve false in
mp def mutateNestedFieldSlice (b : &mut Buf)
    ensures b'.head = b.head ∧ b'.inner.arr[2] = 99 ∧ b'.data[1] = 99 : Unit := do
  writeSecond (&mut b.inner.arr[1...<4])
  writeSecond (&mut b.data[0...<4])

mp prove mutateNestedFieldSlice by
  mp_vcgen
  all_goals simp_all [writeSecond.Pre, writeSecond.Post, mutateNestedFieldSlice.Post,
    Millipede.Slice.len, Millipede.Slice.ofVector, ← Vector.getElem_toList]
  all_goals grind

mp def testLocalAndAliasFieldSlice : UInt64 := do
  let mut localBuf : Buf := ⟨1, #v[10, 20, 30, 40, 50, 60], ⟨#v[1, 2, 3, 4], 9⟩⟩
  writeSecond (&mut localBuf.data[1...<4])
  writeSecond (&mut localBuf.inner.arr[0...<3])
  let r := &mut localBuf
  writeSecond (&mut r.data[2...<5])
  let s := &localBuf.data[1...<4]
  let mut cur := r.inner.arr.cursor
  s[1] +% cur[0] +% sumSlice (&r.inner.arr[0...<3])

/-- info: every theorem of this module's functions is proved -/
#guard_msgs in
#mp_open

#check (checkedAddU64.denote_eq : checkedAddU64.DenoteEq)
#check (checkedAddU64.safe : checkedAddU64.SafeGoal)
#check (checkedAddU64.contract : checkedAddU64.Contract)
#check (mutateNestedFieldSlice.denote_eq : mutateNestedFieldSlice.DenoteEq)
#check (mutateNestedFieldSlice.contract : mutateNestedFieldSlice.Contract)

mp def writeLocal (s : &mut [UInt64])
    requires 2 ≤ s.len
    ensures s'.toList[1]? = some 99 : Unit := do
  s[1] := 99

set_option mp.autoProve false in
mp def mutateLocalFields (b : &mut Buf)
    ensures b'.head = b.head ∧ b'.inner.arr[2] = 99 ∧ b'.data[1] = 99 : Unit := do
  writeLocal (&mut b.inner.arr[1...<4])
  writeLocal (&mut b.data[0...<4])

mp prove mutateLocalFields by
  mp_vcgen
  all_goals simp_all [writeLocal.Pre, writeLocal.Post, mutateLocalFields.Post,
    Millipede.Slice.len, Millipede.Slice.ofVector, ← Vector.getElem_toList]
  all_goals grind

-- running the compiled Core function for nested slice write-back yields the expected updated fields
example :
    Core.Fn.meaning ⟨.w64,
      fun sym args w =>
        if sym == writeLocal.core.name then
          Core.Fn.meaning ⟨.w64, fun _ _ _ => none, fun _ _ => default⟩ writeLocal.core args w
        else none,
      fun _ _ => default⟩ mutateLocalFields.core
      [Core.Val.agg [Core.Val.scalar .u64 7,
        Core.Val.agg (List.replicate 6 (Core.Val.scalar .u64 1)),
        Core.Val.agg [Core.Val.agg (List.replicate 4 (Core.Val.scalar .u64 2)),
          Core.Val.scalar .u64 5]]] [] =
    some { result := .unit,
           finals := [Core.Val.agg [Core.Val.scalar .u64 7,
             Core.Val.agg [Core.Val.scalar .u64 1, Core.Val.scalar .u64 99,
               Core.Val.scalar .u64 1, Core.Val.scalar .u64 1, Core.Val.scalar .u64 1,
               Core.Val.scalar .u64 1],
             Core.Val.agg [Core.Val.agg [Core.Val.scalar .u64 2, Core.Val.scalar .u64 2,
               Core.Val.scalar .u64 99, Core.Val.scalar .u64 2], Core.Val.scalar .u64 5]]],
           world := [] } := by
  with_unfolding_all rfl

/-! ## Negative and seeded-bug checks -/

/-- error: checked arithmetic applies to `UInt64`, `UInt8` and `usize` -/
#guard_msgs in
mp def badCheckedU32 (x y : UInt32) : Result Unit UInt32 := x +? y

/-- error: checked arithmetic applies to unsigned types; a signed type's arithmetic has the obligation that its result fits -/
#guard_msgs in
mp def badCheckedI64 (x y : Int64) : Result Unit Int64 := x -? y

/-- warning: `Millipede.Tests.MetaGapsA.badByteConv.spec` is not proved: `grind` failed
case grind
h : badByteConv.Pre
h_1 : ¬256 < 256
h_2 : ¬Lean.Order.bot PUnit.unit
⊢ False

`Millipede.Tests.MetaGapsA.badByteConv.safe` is not proved: the interval analysis does not show it

Prove the specification with `mp prove badByteConv by …`. -/
#guard_msgs (substring := true) in
public mp def badByteConv : UInt8 := (256 : Nat).toUInt8

/-- error: the body of `Millipede.Tests.MetaGapsA.badU32Conv` is not covered by a typed term, so it has no normal form: the numeral 4294967296 does not fit on a 32-bit target -/
#guard_msgs in
public mp def badU32Conv : UInt32 := tooBigU32.toUInt32

/-- warning: `Millipede.Tests.MetaGapsA.badUsizeCheckedMul.spec` is not proved: `grind` failed
case grind.1
x y : Nat
h h_1 : badUsizeCheckedMul.Pre x y
h_2 : ¬Scalar.toNat x * Scalar.toNat y < Scalar.bound Nat
h_3 : ¬Lean.Order.bot PUnit.unit
h_4 : x = y
⊢ False

`Millipede.Tests.MetaGapsA.badUsizeCheckedMul.safe` is not proved: the interval analysis does not show it

Prove the specification with `mp prove badUsizeCheckedMul by …`. -/
#guard_msgs (substring := true) in
public mp def badUsizeCheckedMul (x y : usize) : usize := do
  let mut out : usize := 0
  match x *? y with
  | .ok p => out := p
  | .err _ => out := 0
  out

/-- warning: `Millipede.Tests.MetaGapsA.badFoldSub.spec` is not proved: `grind` failed
case grind
h : badFoldSub.Pre
h_1 : ¬Scalar.toNat 1 ≤ Scalar.toNat 0
h_2 : ¬Lean.Order.bot PUnit.unit
⊢ False

`Millipede.Tests.MetaGapsA.badFoldSub.safe` is not proved: the interval analysis does not show it

Prove the specification with `mp prove badFoldSub by …`. -/
#guard_msgs (substring := true) in
public mp def badFoldSub : UInt64 := (0 : UInt64) - 1

mp def takeMutPt (p : &mut Point) : Unit := do
  p.x := 1

/-- error: this is not a place, which is a variable or a part of one -/
#guard_msgs in
mp def badMutAnon : Unit :=
  takeMutPt (&mut ⟨1, 2⟩)

/-- error: this expression has type &Millipede.Tests.MetaGapsAConsts.Point, but &mut Millipede.Tests.MetaGapsAConsts.Point is expected -/
#guard_msgs in
mp def badSharedAnonToMut : Unit :=
  takeMutPt (&⟨1, 2⟩)

/-- error: the type of `⟨…⟩` must be a structure known from its context -/
#guard_msgs in
mp def badAnonNoContext : Unit := do
  let _r := &⟨1, 2⟩
  ()

/-- error: `b` is not mutable; declare it with `let mut` -/
#guard_msgs in
mp def badSharedFieldMutSlice (b : &Buf) : Unit :=
  writeSecond (&mut b.data[0...<3])

/-- error: an exclusive slice is passed to a call and not bound by `let` -/
#guard_msgs in
mp def badLetMutSlice (b : &mut Buf) : Unit := do
  let _s := &mut b.data[0...<3]
  ()

public mp def twoSlices (_a _b : &mut [UInt64]) : Unit := ()

mp def overlapFieldSlice (b : &mut Buf) : Unit :=
  twoSlices (&mut b.data[0...<3]) (&mut b.data[2...<5])

/-- The Core type of `Buf`. -/
def bufCoreTy : Core.Ty :=
  .struct (.cons (.scalar .u64) (.cons (.arr (.scalar .u64) 6)
    (.cons (.struct (.cons (.arr (.scalar .u64) 4) (.cons (.scalar .u64) .nil)) false) .nil))) false

/-- Core stub matching `twoSlices`. -/
def twoSlicesCore : Core.Fn where
  name := "Millipede.Tests.MetaGapsA.twoSlices"
  sig := ⟨[.slice true (.scalar .u64), .slice true (.scalar .u64)], .unit⟩
  body := .atom .unit

/-- Core term matching `overlapFieldSlice`. -/
def overlapFieldCore : Core.Fn where
  name := "Millipede.Tests.MetaGapsA.overlapFieldSlice"
  sig := ⟨[.ref true bufCoreTy], .unit⟩
  body :=
    .letIn (.slice true (.scalar .u64))
      (.slice true (.field (.deref (.var 0)) 1) (.lit .usize 0) (.lit .usize 3))
      (.letIn (.slice true (.scalar .u64))
        (.slice true (.field (.deref (.var 1)) 1) (.lit .usize 2) (.lit .usize 5))
        (.call (.fn "Millipede.Tests.MetaGapsA.twoSlices")
          ⟨[.slice true (.scalar .u64), .slice true (.scalar .u64)], .unit⟩ [.var 1, .var 0]))

example : overlapFieldSlice.core.body = overlapFieldCore.body := by with_unfolding_all rfl

-- Core's borrow check refuses two exclusive slices of the same reference array field
#guard
  match Millipede.Borrow.module .w64
      { name := "test", fns := [twoSlicesCore, overlapFieldCore], imports := [] } with
  | .error msg => (msg.splitOn "borrowed exclusively").length > 1
  | .ok () => false

end Millipede.Tests.MetaGapsA
