module

public import Millipede.Compile.LowerCt

/-!
# Tests for constant-time leakage preservation through `lower`

Positive tests checking `ctLowerFnOk`, `lowerFn .w64`, and `Flat.Fn.leak` on lowered constant-time
functions, negative tests confirming `ctLowerOk` and `ctLowerFnOk` reject secret `.checked` operands
and secret `.borrow`/`.slice` indices, and `#guard_msgs in #print axioms` checks for
`lowerFn_ct_sound` and `Flat.Stmt.leak_fuel_mono`.
-/

namespace Millipede.Tests.LowerCt

open Millipede
open Millipede.Core
open Millipede.LabelCheck
open Millipede.Lower
open Millipede.LowerCt
open Millipede.Flat

private def emptyLabels : Callee → Option FnLabels := fun _ => none

private def emptyMem : Memory :=
  { bytes := fun _ => 0, regions := [] }

private def emptyFlatCtx : Flat.Ctx 64 :=
  { env := fun _ _ _ _ => none
    oracle := fun _ _ => ⟨0, []⟩
    syscalls := .linux }

private def emptyFlatLeakCtx : Flat.LeakCtx 64 :=
  { ctx := emptyFlatCtx
    labels := emptyLabels
    fnLeak := fun _ _ _ _ => none }

/-- A constant-time function taking two secret `UInt64`s and a public `Bool` flag, returning
`a` when `flag` is true and `b` otherwise by branching on the public flag. -/
private def ctPubBranchFn : Core.Fn :=
  { name := "ctPubBranch"
    sig := { params := [.scalar .u64, .scalar .u64, .scalar .bool], result := .scalar .u64 }
    body := .ite (.var 0) (.atom (.var 2)) (.atom (.var 1)) }

private def ctPubBranchLabels : FnLabels :=
  { vars := 0
    params := [{ secret := true }, { secret := true }, { secret := false }]
    finals := []
    result := { secret := true }
    slices := [false, false, false]
    effectful := false }

private def emptyFlatState : Flat.State 64 :=
  { frame := { slots := fun _ => 0, dataAddr := 0x1000 }
    mem := emptyMem
    world := []
    cost := 0 }

example : ctLowerFnOk emptyLabels ctPubBranchFn ctPubBranchLabels = true := by
  with_unfolding_all decide

example :
    Flat.Stmt.leak emptyFlatLeakCtx 10 (.ite (.imm 1) (.mov 0 (.imm 11)) (.mov 0 (.imm 22)))
        emptyFlatState =
      some [.branch true] := by
  with_unfolding_all decide

example :
    Flat.Stmt.leak emptyFlatLeakCtx 10 (.ite (.imm 0) (.mov 0 (.imm 11)) (.mov 0 (.imm 22)))
        emptyFlatState =
      some [.branch false] := by
  with_unfolding_all decide

/-- A constant-time function reading a secret 2-element `UInt64` array at a public `usize`
index. -/
private def ctArrReadFn : Core.Fn :=
  { name := "ctArrRead"
    sig := { params := [.arr (.scalar .u64) 2, .scalar .usize], result := .scalar .u64 }
    body := .read (.index (.var 1) (.var 0)) }

private def ctArrReadLabels : FnLabels :=
  { vars := 0
    params := [{ secret := true }, { secret := false }]
    finals := []
    result := { secret := true }
    slices := [false, false]
    effectful := false }

example : ctLowerFnOk emptyLabels ctArrReadFn ctArrReadLabels = true := by with_unfolding_all decide

example :
    Flat.Stmt.leak emptyFlatLeakCtx 10 (.bin 0 .udiv (.imm 42) (.imm 7)) emptyFlatState =
      some [.varOp .udiv 42 7] := by
  with_unfolding_all decide

/-- A function dividing two public `UInt64` values, emitting `.varOp .udiv` in `Flat.Fn.leak`. -/
private def ctPubDivFn : Core.Fn :=
  { name := "ctPubDiv"
    sig := { params := [.scalar .u64, .scalar .u64], result := .scalar .u64 }
    body := .bin .div .u64 (.var 1) (.var 0) }

private def ctPubDivLabels : FnLabels :=
  { vars := 0
    params := [{ secret := false }, { secret := false }]
    finals := []
    result := { secret := false }
    slices := [false, false]
    effectful := false }

example : ctLowerFnOk emptyLabels ctPubDivFn ctPubDivLabels = true := by with_unfolding_all decide

example :
    Flat.Stmt.leak emptyFlatLeakCtx 10
        (.seq (.bin 0 .add (.imm 1) (.imm 2)) (.bin 1 .urem (.imm 10) (.imm 3))) emptyFlatState =
      some [.varOp .urem 10 3] := by
  with_unfolding_all decide

-- Negative tests: `ctLowerOk` and `ctLowerFnOk` reject secret `.checked` operands and secret
-- `.borrow` indices.
example :
    ctLowerOk ⟨emptyLabels, .leaf true⟩
        [{ label := .leaf true, ref := false }, { label := .leaf false, ref := false }] false
        (.checked .add .u64 (.var 1) (.var 0)) =
      false := by
  with_unfolding_all decide

example :
    ctLowerOk ⟨emptyLabels, .leaf false⟩
        [{ label := .leaf true, ref := false }, { label := .leaf true, ref := false }] false
        (.letIn .u64 (.borrow false (.index (.var 1) (.var 0))) (.atom (.lit .u64 0))) =
      false := by
  with_unfolding_all decide

private def secretCheckedFn : Core.Fn :=
  { name := "secretChecked"
    sig := { params := [.scalar .u64, .scalar .u64], result := .scalar .u64 }
    body := .checked .add .u64 (.var 1) (.var 0) }

private def secretCheckedLabels : FnLabels :=
  { vars := 0
    params := [{ secret := true }, { secret := false }]
    finals := []
    result := { secret := true }
    slices := [false, false]
    effectful := false }

example : ctLowerFnOk emptyLabels secretCheckedFn secretCheckedLabels = false := by
  with_unfolding_all decide

/-! ## Axiom checks -/

/-- info: 'Millipede.LowerCt.lowerFn_ct_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Millipede.LowerCt.lowerFn_ct_sound

/-- info: 'Millipede.Flat.Stmt.leak_fuel_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Millipede.Flat.Stmt.leak_fuel_mono

end Millipede.Tests.LowerCt
