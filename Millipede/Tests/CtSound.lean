module

public import Millipede.Compile.CtSound

/-!
# Tests for Core constant-time leakage traces and soundness

Positive tests checking `ctFnOk`, `Fn.leak`, and `Exp.leak` on constant-time Core functions,
negative tests confirming `ctCheck` rejects secret branches, secret array indices, and secret
variable-latency operations, and `#guard_msgs in #print axioms` checks for `ctCheck_sound` and
its supporting theorems.
-/

namespace Millipede.Tests.CtSound

open Millipede.Core
open Millipede.Core.Leakage
open Millipede.LabelCheck
open Millipede.CtSound

private def emptyLabels : Callee → Option FnLabels := fun _ => none

private def emptyLeakCtx : LeakCtx :=
  { ctx := { width := .w64, env := fun _ _ _ => none, oracle := fun _ _ => default }
    labels := emptyLabels
    fnLeak := fun _ _ _ => none }

/-- A constant-time function taking two secret `UInt64`s and a public `Bool` flag, returning
`a` if `flag` is true and `b` otherwise (branching on the public `flag`). -/
private def ctPubBranchFn : Fn :=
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

-- `ctFnOk` accepts `ctPubBranchFn`.
example : (ctFnOk emptyLabels ctPubBranchFn ctPubBranchLabels).isOk = true := by
  with_unfolding_all decide

-- `Fn.leak` produces identical traces on two secret-equivalent inputs when `flag = true`.
example :
    ctPubBranchFn.leak emptyLeakCtx [.scalar .u64 11, .scalar .u64 22, .scalar .bool 1] [] =
      some [.branch true] := by
  with_unfolding_all decide

example :
    ctPubBranchFn.leak emptyLeakCtx [.scalar .u64 99, .scalar .u64 44, .scalar .bool 1] [] =
      ctPubBranchFn.leak emptyLeakCtx [.scalar .u64 11, .scalar .u64 22, .scalar .bool 1] [] := by
  with_unfolding_all decide

/-- A constant-time function reading a secret 2-element `UInt64` array at a public `usize`
index. -/
private def ctArrReadFn : Fn :=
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

example : (ctFnOk emptyLabels ctArrReadFn ctArrReadLabels).isOk = true := by
  with_unfolding_all decide

example :
    ctArrReadFn.leak emptyLeakCtx [.agg [.scalar .u64 7, .scalar .u64 8], .scalar .usize 1] [] =
      ctArrReadFn.leak emptyLeakCtx [.agg [.scalar .u64 100, .scalar .u64 200], .scalar .usize 1] [] := by
  with_unfolding_all decide

/-- A function dividing two public `UInt64` values (accepted by `ctCheck`). -/
private def ctPubDivFn : Fn :=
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

example : (ctFnOk emptyLabels ctPubDivFn ctPubDivLabels).isOk = true := by
  with_unfolding_all decide

example :
    ctPubDivFn.leak emptyLeakCtx [.scalar .u64 42, .scalar .u64 7] [] =
      some [.varOp .div 42 7] := by
  with_unfolding_all decide

-- Negative tests: `ctCheck` rejects secret branches, secret array indices, and secret `div`.
example :
    (ctCheck ⟨emptyLabels, .leaf true⟩ [⟨.leaf true, false⟩] false
      (.ite (.var 0) (.atom (.lit .u64 1)) (.atom (.lit .u64 0)))).isOk = false := by
  with_unfolding_all decide

example :
    (ctCheck ⟨emptyLabels, .leaf true⟩ [⟨.leaf true, false⟩, ⟨.leaf true, false⟩] false
      (.read (.index (.var 1) (.var 0)))).isOk = false := by
  with_unfolding_all decide

example :
    (ctCheck ⟨emptyLabels, .leaf true⟩ [⟨.leaf false, false⟩, ⟨.leaf true, false⟩] false
      (.bin .div .u64 (.var 1) (.var 0))).isOk = false := by
  with_unfolding_all decide

/-! ## Axiom checks -/

/-- info: 'Millipede.CtSound.ctCheck_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Millipede.CtSound.ctCheck_sound

/-- info: 'Millipede.CtSound.ctCheck_implies_check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Millipede.CtSound.ctCheck_implies_check

/-- info: 'Millipede.CtSound.ctCheck_exit_false' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Millipede.CtSound.ctCheck_exit_false

/-- info: 'Millipede.LabelCheck.ctCheck_bin_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms Millipede.LabelCheck.ctCheck_bin_sound

end Millipede.Tests.CtSound
