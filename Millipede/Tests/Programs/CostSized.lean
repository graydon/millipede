module

public import Millipede.Lib.Crc32

/-!
# Tests of the cost in the sizes of the arguments

A function whose loop runs over a slice declares, besides its cost as a number, a bound linear in
the sizes of its arguments, `Core.Decl.sizeCost`, which `Link.FnBuild.coreWithinSized` proves its
code keeps. The CRC-32 of `Lib/Crc32.lean` loops to `min s.len 65536`, so its bound grows with
the length of `s` alone and at a short slice is far below its declared cost.

The last tests seed the mistake of trusting a variable bound to a parameter that its scope then
assigns: a loop that runs to such a variable after it is raised counts the static limit, not the
parameter's size.
-/

namespace Millipede.Tests.Programs.CostSized
open Millipede Millipede.Core

/-- The declaration of the CRC-32 the unit of `Lib/Crc32.lean` publishes. -/
@[expose] public def crcDecl : Option Decl :=
  Decl.find? Millipede.Lib.Crc32.interface.exports "Millipede.Lib.crc32"

-- the bound grows with the length of the slice, the second argument, and with nothing else
example : (crcDecl.bind (·.sizeCost)).map (fun b => b.perArg.length == 2 &&
    b.perArg[0]? == some 0 && 0 < b.perArg.getD 1 0) = some true := by
  decide +kernel

-- at a slice of 1500 bytes, an Ethernet frame's payload, the bound is below a fortieth of the
-- declared cost
example : (crcDecl.bind fun d => d.sizeCost.map fun b =>
    decide (40 * b.eval [256, 1500, 0xFFFFFFFF] < d.cost.const)) = some true := by
  decide +kernel

-- a sum of the bytes of a slice, over each of its elements
mp def sumBytes (s : &[UInt8]) : UInt64 := do
  let mut t : UInt64 := 0
  for b in s do
    t := t +% b.toUInt64
  t

/-- A loop to a copy `m` of the parameter `n`, variable 0, that is raised to the static limit
first, as `let mut m := n; m := 65536; for i in 0...<m do ()`. -/
@[expose] public def raised : Exp :=
  .letIn (.scalar .usize) (.atom (.var 0))
    (.seq (.assign (.var 0) (.atom (.lit .usize 65536)))
      (.loop .usize (.lit .usize 0) (.var 0) 65536 (.atom .unit)))

-- a loop to a copy of a parameter counts the parameter's size when nothing assigns the copy
example : ((Exp.letIn (.scalar .usize) (.atom (.var 0))
    (.loop .usize (.lit .usize 0) (.var 0) 65536 (.atom .unit))).sized
      [some (.single 0 1)]).isConst = false := by
  decide +kernel

-- a loop to a raised copy counts the static limit, not the parameter's size
example : (raised.sized [some (.single 0 1)]).isConst = true := by decide +kernel

-- a loop over each element of a slice counts the slice's length
example : sumBytes.core.sized.perArg = [6] := by decide +kernel

-- a loop over a subslice with a computed bound counts the base slice's length
mp def sumSubExpr (s : &[UInt8]) requires 2 ≤ s.len : UInt64 := do
  let sub := &s[1...<(s.len - 1)]
  let mut t : UInt64 := 0
  for b in sub do
    t := t +% b.toUInt64
  t

example : sumSubExpr.core.sized.perArg = [6] := by decide +kernel

-- a loop over `restSlice` of a reader counts the underlying slice's length
mp def sumRest (s : &[UInt8]) requires 1 ≤ s.len : UInt64 := do
  let mut c := s.reader
  c.advance 1
  let body := c.restSlice
  let mut t : UInt64 := 0
  for b in body do
    t := t +% b.toUInt64
  t

example : sumRest.core.sized.perArg = [6] := by decide +kernel

-- a loop over `takeSlice` of a reader counts the underlying slice's length
mp def sumTake (s : &[UInt8]) (k : usize) requires k ≤ s.len : UInt64 := do
  let mut c := s.reader
  let body := c.takeSlice k
  let mut t : UInt64 := 0
  for b in body do
    t := t +% b.toUInt64
  t

example : sumTake.core.sized.perArg = [6] := by decide +kernel

-- a loop over `dropBack` then `restSlice` of a reader counts the underlying slice's length
mp def sumDropBack (s : &[UInt8]) (k : usize) requires k ≤ s.len : UInt64 := do
  let mut c := s.reader
  c.dropBack k
  let body := c.restSlice
  let mut t : UInt64 := 0
  for b in body do
    t := t +% b.toUInt64
  t

example : sumDropBack.core.sized.perArg = [6] := by decide +kernel

-- a loop over a dynamically sliced local array stays bounded by the array's length
mp def sumLocalArr (k : usize) requires k ≤ 8 : UInt64 := do
  let arr : Arr UInt8 8 := #v[1, 2, 3, 4, 5, 6, 7, 8]
  let sub := &arr[0...<k]
  let mut t : UInt64 := 0
  for b in sub do
    t := t +% b.toUInt64
  t

example : sumLocalArr.core.sized = { const := 59, perArg := [] } := by decide +kernel

-- a loop `for i in 0...<min dst.len 8` passing `&mut dst` to a callee keeps its snapshot bound
mp def bumpAt (dst : &mut [UInt8]) (i : usize) (v : UInt8) : Unit := do
  if i < dst.len then
    dst[i] := dst[i] +% v

mp def bumpPrefix (dst : &mut [UInt8]) : Unit := do
  for i in 0...<min dst.len 8 do
    bumpAt dst i 1

example : (bumpPrefix.core.sized.perArg.headD 0) > 0 := by decide +kernel

-- a loop over a slice held in a struct field keeps its symbolic bound
open Millipede.Core in
def sumStructFieldSlice : Exp :=
  let stTy : Ty := .struct (.cons (.scalar .u64) (.cons (.slice false (.scalar .u8)) .nil)) false
  .letIn (.slice false (.scalar .u8)) (.atom (.var 0))
    (.letIn stTy (.mk stTy [.lit .u64 0, .var 0])
      (.letIn (.slice false (.scalar .u8)) (.read (.field (.var 0) 1))
        (.letIn (.scalar .usize) (.len (.var 0))
          (.loop .usize (.lit .usize 0) (.var 0) 0 (.atom (.lit .u64 1))))))

example : (Exp.sizedField [true] [.leaf (some (SizeLin.single 0 1))] sumStructFieldSlice).perArg.headD 0 > 0 := by
  decide +kernel

end Millipede.Tests.Programs.CostSized

