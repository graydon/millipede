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

example :
    (Exp.sizedField [.safeRef] [.leaf (some (SizeLin.single 0 1))] sumStructFieldSlice).perArg.headD 0 > 0 := by
  decide +kernel

-- forwarding an `&mut` struct parameter to a callee keeps the loop's snapshot bound
public structure MutAcc where
  sum : UInt64
  count : UInt64
  deriving Data

mp def addAcc (st : &mut MutAcc) (v : UInt64) : Unit := do
  st.sum := st.sum +% v
  st.count := st.count +% 1

mp def sumWithMutRef (st : &mut MutAcc) (s : &[UInt8]) : Unit := do
  for i in 0...<min s.len 64 do
    if i < s.len then
      addAcc (&mut st) s[i].toUInt64

example : sumWithMutRef.core.sized.perArg.getD 0 0 = 0 ∧
    0 < sumWithMutRef.core.sized.perArg.getD 1 0 ∧
    sumWithMutRef.core.sized.eval [0, 4] < sumWithMutRef.core.body.stepBound .w64 := by
  decide +kernel

-- assigning directly through an `&mut` scalar parameter keeps the loop's snapshot bound
mp def accIntoRef (p : &mut UInt64) (s : &[UInt8]) : Unit := do
  for i in 0...<min s.len 64 do
    if i < s.len then
      p := p +% s[i].toUInt64

example : accIntoRef.core.sized.perArg.getD 0 0 = 0 ∧
    0 < accIntoRef.core.sized.perArg.getD 1 0 ∧
    accIntoRef.core.sized.eval [0, 4] < accIntoRef.core.body.stepBound .w64 := by
  decide +kernel

-- slicing a local array exclusively inside a loop keeps the loop's snapshot bound
mp def sumWithLocalArrMut (s : &[UInt8]) : UInt8 := do
  let mut arr : Arr UInt8 4 := #v[0, 0, 0, 0]
  for i in 0...<min s.len 64 do
    if i < s.len then
      bumpAt (&mut arr[0...<4]) 0 s[i]
  arr[0]

example : 0 < sumWithLocalArrMut.core.sized.perArg.getD 0 0 ∧
    sumWithLocalArrMut.core.sized.eval [4] < sumWithLocalArrMut.core.body.stepBound .w64 := by
  decide +kernel

-- a loop `for i in 0...<min (min s.len n) 64` calling an `&mut` helper keeps a linear bound
mp def sumMinWithMut (st : &mut MutAcc) (s : &[UInt8]) (n : usize) : Unit := do
  let lim := if s.len < n then s.len else n
  for i in 0...<min lim 64 do
    addAcc (&mut st) 1

example : sumMinWithMut.core.sized.perArg.getD 0 0 = 0 ∧
    (0 < sumMinWithMut.core.sized.perArg.getD 1 0 ∨ 0 < sumMinWithMut.core.sized.perArg.getD 2 0) ∧
    sumMinWithMut.core.sized.eval [0, 4, 4] < sumMinWithMut.core.body.stepBound .w64 := by
  decide +kernel

-- unsigned subtraction and division bounds stay linear in the base slice's length
mp def loopSubBound (s : &[UInt8]) (pos : usize) requires pos ≤ s.len : UInt64 := do
  let rem := s.len - pos
  let mut t : UInt64 := 0
  for i in 0...<min rem 64 do
    t := t +% i.toUInt64
  t

example : 0 < loopSubBound.core.sized.perArg.getD 0 0 ∧
    loopSubBound.core.sized.eval [4, 2] < loopSubBound.core.body.stepBound .w64 := by
  decide +kernel

mp def loopDivBound (s : &[UInt8]) : UInt64 := do
  let blocks := s.len / 8
  let mut t : UInt64 := 0
  for i in 0...<min blocks 64 do
    t := t +% i.toUInt64
  t

example : 0 < loopDivBound.core.sized.perArg.getD 0 0 ∧
    loopDivBound.core.sized.eval [16] < loopDivBound.core.body.stepBound .w64 := by
  decide +kernel

-- a constant-bounded outer loop over a symbolic inner loop scales by the constant bound, not 64
mp def nestedConstOuter (s : &[UInt8]) : UInt64 := do
  let k : usize := 4
  let mut t : UInt64 := 0
  for _ in 0...<min k 64 do
    for b in s do
      t := t +% b.toUInt64
  t

example : nestedConstOuter.core.sized.perArg = [30] := by decide +kernel

-- mutating one field of a struct keeps a tracked slice bound on another field
open Millipede.Core in
def sumStructMutOtherField : Exp :=
  let stTy : Ty := .struct (.cons (.scalar .u64) (.cons (.slice false (.scalar .u8)) .nil)) false
  .letIn (.slice false (.scalar .u8)) (.atom (.var 0))
    (.letIn stTy (.mk stTy [.lit .u64 0, .var 0])
      (.seq (.assign (.field (.var 0) 0) (.atom (.lit .u64 10)))
        (.letIn (.slice false (.scalar .u8)) (.read (.field (.var 0) 1))
          (.letIn (.scalar .usize) (.len (.var 0))
            (.loop .usize (.lit .usize 0) (.var 0) 64 (.atom (.lit .u64 1)))))))

example : (Exp.sizedField [.safeRef] [.leaf (some (SizeLin.single 0 1))]
    sumStructMutOtherField).perArg.headD 0 > 0 := by
  decide +kernel

-- negative soundness checks: mutating a bound variable via `&mut` drops its stale fact
mp def setU64 (p : &mut UInt64) (v : UInt64) : Unit := do
  p := v

mp def mutBoundBeforeLoop (n : UInt64) : UInt64 := do
  let mut m := n
  setU64 (&mut m) 64
  let mut acc : UInt64 := 0
  for i in 0...<min m 64 do
    acc := acc +% 1
  acc

example : mutBoundBeforeLoop.core.sized.isConst = true := by decide +kernel

mp def mutBoundInLoop (n : UInt64) : UInt64 := do
  let mut m := n
  let mut acc : UInt64 := 0
  for i in 0...<min m 64 do
    setU64 (&mut m) 64
    acc := acc +% 1
  acc

example : mutBoundInLoop.core.sized.isConst = true := by decide +kernel

end Millipede.Tests.Programs.CostSized

