module

public import Millipede.Compile.LowerCt
meta import Millipede.Compile.LowerCt

/-!
# Tests for constant-time leakage preservation through `lower`

Positive tests checking `ctLowerFnOk`, executable `lowerFn .w64` lowering and `Flat.Fn.leak` on
lowered constant-time functions such as `ctPubBranchFn`, `ctArrReadFn`, and `ctPubDivFn`, and a
kernel-checked instantiation of `lowerFn_ct_sound` on `ctPubBranchFn`; negative tests confirming
`ctLowerOk`, `ctLowerFnOk`, and `CtSound.ctFnOk` reject secret `.checked` operands, secret
`.borrow` indices, and secret branches; and `#guard_msgs in #print axioms` checks for
`lowerFn_ct_sound` and `Flat.Stmt.leak_fuel_mono`.
-/

namespace Millipede.Tests.LowerCt

open Millipede
open Millipede.Core
open Millipede.Core.Noninterference
open Millipede.LabelCheck
open Millipede.CtSound
open Millipede.Lower
open Millipede.LowerCt
open Millipede.Flat

private def emptyLabels : Callee → Option FnLabels := fun _ => none

private def emptyMem : Memory :=
  { bytes := fun _ => 0, regions := [] }

private def emptyOracle : Oracle := fun _ _ => ⟨0, []⟩

private def emptyFlatCtx : Flat.Ctx 64 :=
  { env := fun _ _ _ _ => none
    oracle := emptyOracle
    syscalls := .linux }

private def emptyFlatLeakCtx : Flat.LeakCtx 64 :=
  { ctx := emptyFlatCtx
    labels := emptyLabels
    fnLeak := fun _ _ _ _ => none }

private def emptyFlatState : Flat.State 64 :=
  { frame := { slots := fun _ => 0, dataAddr := 0x1000 }
    mem := emptyMem
    world := []
    cost := 0 }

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

private def ctPubBranchConv : Convention :=
  match Convention.ofSig .w64 ctPubBranchFn.sig with
  | .ok conv => conv
  | .error _ => { params := [], result := .none }

example : ctLowerFnOk emptyLabels ctPubBranchFn ctPubBranchLabels = true := by
  with_unfolding_all decide

-- Lower `ctPubBranchFn` with `lowerFn .w64` and run `Flat.Fn.leak` on differing secret inputs.
#guard
  match lowerFn .w64 ctPubBranchFn with
  | .ok flatFn =>
    4096 % flatFn.dataAlign == 0 && 4096 + flatFn.dataBytes ≤ 2 ^ 64 &&
      Flat.Fn.leak emptyFlatLeakCtx flatFn 50 0x1000 []
          [BitVec.ofNat 64 11, BitVec.ofNat 64 22, BitVec.ofNat 64 1] emptyMem ==
        some [.branch true] &&
      Flat.Fn.leak emptyFlatLeakCtx flatFn 50 0x1000 []
          [BitVec.ofNat 64 99, BitVec.ofNat 64 77, BitVec.ofNat 64 1] emptyMem ==
        some [.branch true] &&
      Flat.Fn.leak emptyFlatLeakCtx flatFn 50 0x1000 []
          [BitVec.ofNat 64 11, BitVec.ofNat 64 22, BitVec.ofNat 64 0] emptyMem ==
        some [.branch false] &&
      Flat.Fn.leak emptyFlatLeakCtx flatFn 50 0x1000 []
          [BitVec.ofNat 64 99, BitVec.ofNat 64 77, BitVec.ofNat 64 0] emptyMem ==
        some [.branch false]
  | .error _ => false

/-- A constant-time function reading a secret 2-element `UInt64` array behind a shared reference
at a public `usize` index. -/
private def ctArrReadFn : Core.Fn :=
  { name := "ctArrRead"
    sig :=
      { params := [.ref false (.arr (.scalar .u64) 2), .scalar .usize], result := .scalar .u64 }
    body := .read (.index (.deref (.var 1)) (.var 0)) }

private def ctArrReadLabels : FnLabels :=
  { vars := 0
    params := [{ secret := true }, { secret := false }]
    finals := []
    result := { secret := true }
    slices := [false, false]
    effectful := false }

example : ctLowerFnOk emptyLabels ctArrReadFn ctArrReadLabels = true := by with_unfolding_all decide

/-- Readable 16-byte memory at address `0x2000` filled with byte `b`. -/
private def arrMem (b : UInt8) : Memory :=
  { bytes := fun a => if 0x2000 ≤ a && a < 0x2010 then b else 0
    regions := [{ base := 0x2000, size := 16, writable := false }] }

-- Lower `ctArrReadFn` with `lowerFn .w64` and confirm `Flat.Fn.leak` emits identical load traces
-- when reading differing secret arrays at the same public index.
#guard
  match lowerFn .w64 ctArrReadFn with
  | .ok flatFn =>
    let t1 :=
      Flat.Fn.leak emptyFlatLeakCtx flatFn 50 0x1000 [] [BitVec.ofNat 64 0x2000, BitVec.ofNat 64 1]
        (arrMem 0x11)
    let t2 :=
      Flat.Fn.leak emptyFlatLeakCtx flatFn 50 0x1000 [] [BitVec.ofNat 64 0x2000, BitVec.ofNat 64 1]
        (arrMem 0x99)
    t1 == some [.load 0x2008 .w8] && t2 == some [.load 0x2008 .w8]
  | .error _ => false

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

-- Lower `ctPubDivFn` with `lowerFn .w64` and confirm `Flat.Fn.leak` records the `.udiv` event.
#guard
  match lowerFn .w64 ctPubDivFn with
  | .ok flatFn =>
    Flat.Fn.leak emptyFlatLeakCtx flatFn 50 0x1000 [] [BitVec.ofNat 64 42, BitVec.ofNat 64 7]
        emptyMem ==
      some [.varOp .udiv 42 7]
  | .error _ => false

example :
    Flat.Stmt.leak emptyFlatLeakCtx 10
        (.seq (.bin 0 .add (.imm 1) (.imm 2)) (.bin 1 .urem (.imm 10) (.imm 3))) emptyFlatState =
      some [.varOp .urem 10 3] := by
  with_unfolding_all decide

/-! ## Negative tests -/

-- `ctLowerOk` rejects secret `.checked` operands and secret `.borrow` indices.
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

/-- A function with a secret checked addition that lowers to Flat yet fails `ctLowerFnOk`. -/
private def secretCheckedFn : Core.Fn :=
  { name := "secretChecked"
    sig :=
      { params := [.scalar .u64, .scalar .u64]
        result := .result .unit (.scalar .u64) }
    body := .checked .add .u64 (.var 1) (.var 0) }

private def secretCheckedLabels : FnLabels :=
  { vars := 0
    params := [{ secret := true }, { secret := false }]
    finals := []
    result := { secret := true }
    slices := [false, false]
    effectful := false }

#guard (lowerFn .w64 secretCheckedFn).isOk

example : ctLowerFnOk emptyLabels secretCheckedFn secretCheckedLabels = false := by
  with_unfolding_all decide

/-- Labels marking the branch condition of `ctPubBranchFn` as secret, rejected by
`CtSound.ctFnOk`. -/
private def secretBranchLabels : FnLabels :=
  { vars := 0
    params := [{ secret := true }, { secret := true }, { secret := true }]
    finals := []
    result := { secret := true }
    slices := [false, false, false]
    effectful := false }

example : (ctFnOk emptyLabels ctPubBranchFn secretBranchLabels).isOk = false := by
  with_unfolding_all decide

-- Confirm the lowered `ctPubBranchFn` emits distinct `Flat.Fn.leak` traces when the flag differs.
#guard
  match lowerFn .w64 ctPubBranchFn with
  | .ok flatFn =>
    Flat.Fn.leak emptyFlatLeakCtx flatFn 50 0x1000 []
        [BitVec.ofNat 64 11, BitVec.ofNat 64 22, BitVec.ofNat 64 1] emptyMem !=
      Flat.Fn.leak emptyFlatLeakCtx flatFn 50 0x1000 []
        [BitVec.ofNat 64 11, BitVec.ofNat 64 22, BitVec.ofNat 64 0] emptyMem
  | .error _ => false

/-! ## Concrete instantiation of `lowerFn_ct_sound` -/

/-- Target bundle pairing `ctPubBranchFn` with its lowered `Flat.Fn`. -/
private def ctPubBranchTarget (flatFn : Flat.Fn) : LowerCtFn :=
  { lctx₁ := emptyFlatLeakCtx
    lctx₂ := emptyFlatLeakCtx
    env := fun _ _ _ _ => none
    fnLeak := fun _ _ _ _ => none
    o₁ := emptyOracle
    o₂ := emptyOracle
    fn := ctPubBranchFn
    flatFn := flatFn
    own := ctPubBranchLabels
    dataAddr := 0x1000
    free := fun _ => true
    conv := ctPubBranchConv }

/-- Lowering and placement evidence for `ctPubBranchFn` at data address `0x1000`. This is
proof-only evidence. -/
private structure LoweredBranchAt (flatFn : Flat.Fn) : Prop where
  /-- `lowerFn .w64` produces `flatFn` -/
  lowered : lowerFn .w64 ctPubBranchFn = .ok flatFn
  /-- `0x1000` satisfies `flatFn.dataAlign` -/
  aligned : 0x1000 % flatFn.dataAlign = 0
  /-- data block at `0x1000` stays within 64-bit address space -/
  below : 0x1000 + flatFn.dataBytes ≤ 2 ^ 64

/-- `ctPubBranchTarget` satisfies all static premises of `lowerFn_ct_sound`. -/
private theorem ctPubBranchTarget_ok {flatFn : Flat.Fn} (h : LoweredBranchAt flatFn) :
    (ctPubBranchTarget flatFn).Ok := by
  have hcheck : Check.fn .w64 (Lower.callSites ctPubBranchFn.body) ctPubBranchFn = .ok () := rfl
  have hborrow : Borrow.fn .w64 ctPubBranchFn = .ok () := rfl
  have hprem :
    Lower.Premises .w64 ⟨.w64, fun _ _ _ => none, emptyOracle⟩ emptyFlatCtx ctPubBranchFn flatFn
      0x1000 (fun _ => true) :=
    { sameWidth := rfl
      sameOracle := rfl
      placed := ⟨h.aligned, fun _ _ _ => rfl, h.below⟩
      callees := fun _ _ hm => nomatch hm
      externs := fun _ _ hm => nomatch hm
      syscalls := fun _ _ hm => nomatch hm
      checked := ⟨hcheck, hborrow⟩
      calleesRefFree := fun _ hm => nomatch hm }
  exact
    { hsl := rfl
      hagree := fun w₁ w₂ c₁ c₂ _ _ _ => rfl
      lowered := h.lowered
      convOk := rfl
      ctPrem :=
        { ctOk := rfl
          checked := hcheck
          borrowed := hborrow
          envOk :=
            { keeps := fun sym own o args w r _ _ hm => nomatch hm
              refFree := fun sym o args w r _ hm => nomatch hm }
          callees := fun _ _ hm => nomatch hm
          calleesLeak := fun _ _ hm => nomatch hm
          fits := fun _ _ hm => nomatch hm }
      ctLow := rfl
      prem₁ := hprem
      prem₂ := hprem
      fcallees := ⟨fun _ _ hm => nomatch hm⟩ }

/-- Public argument agreement for two concrete calls to `ctPubBranchFn` with differing secrets. -/
private theorem ctPubBranch_pubAgree :
    PublicAgree (ctPubBranchLabels.at fun _ => false).params
      [.scalar .u64 11, .scalar .u64 22, .scalar .bool 1]
      [.scalar .u64 99, .scalar .u64 77, .scalar .bool 1] := by
  have hparams :
    (ctPubBranchLabels.at fun _ => false).params = [.leaf true, .leaf true, .leaf false] := rfl
  rw [hparams]
  refine ⟨rfl, fun k t ht v₁ v₂ h1 h2 => ?_⟩
  rcases k with _ | _ | _ | _
  · cases ht
    simp [ValAgree]
  · cases ht
    simp [ValAgree]
  · cases ht
    cases h1
    cases h2
    simp [ValAgree]
  · cases ht

/-- Slice-shape agreement for `ctPubBranchFn`, which has no slice parameters. -/
private theorem ctPubBranch_shapeAgree :
    ShapeAgree (ctPubBranchLabels.at fun _ => false).slices
      [.scalar .u64 11, .scalar .u64 22, .scalar .bool 1]
      [.scalar .u64 99, .scalar .u64 77, .scalar .bool 1] := by
  intro k _ _ hs
  cases k with
  | zero => simp [FnLabels.at, ctPubBranchLabels] at hs
  | succ k =>
    cases k with
    | zero => simp [FnLabels.at, ctPubBranchLabels] at hs
    | succ k => cases k <;> simp [FnLabels.at, ctPubBranchLabels] at hs

/-- Instantiating `lowerFn_ct_sound` on `ctPubBranchFn` proves that two runs with differing secret
inputs emit identical `Flat.Fn.leak` traces. -/
private theorem ctPubBranch_lowerFn_ct_sound {flatFn : Flat.Fn} {fuel₁ fuel₂ : Nat}
    {tr₁ tr₂ : Flat.LeakTrace} (h : LoweredBranchAt flatFn)
    (hlk₁ :
      Flat.Fn.leak emptyFlatLeakCtx flatFn fuel₁ 0x1000 [] ([11, 22, 1].map (BitVec.ofNat 64))
          emptyMem =
        some tr₁)
    (hlk₂ :
      Flat.Fn.leak emptyFlatLeakCtx flatFn fuel₂ 0x1000 [] ([99, 77, 1].map (BitVec.ofNat 64))
          emptyMem =
        some tr₂) :
    tr₁ = tr₂ := by
  let call : LowerCtCall :=
    { inst := fun _ => false
      args₁ := [.scalar .u64 11, .scalar .u64 22, .scalar .bool 1]
      args₂ := [.scalar .u64 99, .scalar .u64 77, .scalar .bool 1]
      w₁ := []
      w₂ := []
      words₁ := [11, 22, 1]
      words₂ := [99, 77, 1]
      mem₁ := emptyMem
      mem₂ := emptyMem
      r₁ := ⟨.scalar .u64 11, [], []⟩
      r₂ := ⟨.scalar .u64 99, [], []⟩
      fuel₁ := fuel₁
      fuel₂ := fuel₂
      tr₁ := tr₁
      tr₂ := tr₂ }
  have hcall : call.Ok (ctPubBranchTarget flatFn) :=
    { pub := ctPubBranch_pubAgree
      trace := rfl
      shape := ctPubBranch_shapeAgree
      fit₁ := ⟨rfl, rfl, rfl, trivial⟩
      fit₂ := ⟨rfl, rfl, rfl, trivial⟩
      small₁ := by
        intro w hw
        simp only [call, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> decide
      small₂ := by
        intro w hw
        simp only [call, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl <;> decide
      view₁ := rfl
      view₂ := rfl
      sameSpans := rfl
      freeOk₁ := fun _ _ => rfl
      freeOk₂ := fun _ _ => rfl
      m₁ := rfl
      m₂ := rfl
      lk₁ := hlk₁
      lk₂ := hlk₂ }
  exact lowerFn_ct_sound (ctPubBranchTarget flatFn) call (ctPubBranchTarget_ok h) hcall

/-! ## Axiom checks -/

/-- info: 'Millipede.LowerCt.lowerFn_ct_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Millipede.LowerCt.lowerFn_ct_sound

/-- info: 'Millipede.Flat.Stmt.leak_fuel_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Millipede.Flat.Stmt.leak_fuel_mono

end Millipede.Tests.LowerCt
