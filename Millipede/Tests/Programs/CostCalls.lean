module

public import Millipede.Examples.Net.CrcRecords
import Millipede.Target.Target

/-!
# Tests of the charge of a callee in the sizes a call passes

A caller charges a callee that declares a cost in the sizes of its arguments,
`Core.Decl.sizeCost`, that cost at the static bounds of what its calls pass, `Core.Fn.allowed`,
when it is less than the callee's declared cost, as `Driver.sizedCharge` finds. The CRC-32 of
`Examples/Net/Udp.lean` declares 2^27 instructions for a slice of up to 65536 bytes, and 4096 more
than 2048 for each byte of its slice; a call on a slice that ends at the literal 64 is charged
2048 · 66.

A slice that ends at a variable the caller does not bound passes no static bound, and neither does
a slice when a call passed an exclusive reference comes between it and the call, since that call
may write the slice's variable back; each of them is charged the declared cost.
-/

namespace Millipede.Tests.Programs.CostCalls
open Millipede Millipede.Core

/-- The symbol of the CRC-32 of `Examples/Net/Udp.lean`. -/
@[expose] public def crcSym : String := "Millipede.Examples.Udp.crc32"

/-- The declarations `Examples/Net/Udp.lean` publishes. -/
@[expose] public def udp : List Decl := Millipede.Examples.Net.Udp.interface.exports

-- the CRC-32 of a record of 64 bytes, as `Examples/Net/CrcRecords.lean` computes it
mp def crcOf (buf : &(Arr UInt8 65536)) : UInt64 := do
  let tab := Examples.Udp.crcTab.make ()
  Examples.Udp.crc32 (&tab) (&buf[0...<64]) 0xFFFFFFFF

-- the CRC-32 of a prefix whose length the caller does not bound by a literal
mp def crcPrefix (buf : &(Arr UInt8 65536)) (n : usize) requires n ≤ 64 : UInt64 := do
  let tab := Examples.Udp.crcTab.make ()
  Examples.Udp.crc32 (&tab) (&buf[0...<n]) 0xFFFFFFFF

-- the call passes the table by reference, which has no bound, a slice of at most 64 bytes and a
-- literal
example : crcOf.core.allowed crcSym = [[none, some 64, some 0xFFFFFFFF]] := by decide +kernel

-- it is charged the CRC-32's cost at 64 bytes, far below its declared cost
example : Driver.sizedCharge udp crcOf.core crcSym = some (2048 * 66) := by decide +kernel
example : (Decl.find? udp crcSym).map (·.cost.const) = some (2 ^ 27) := by decide +kernel

-- a slice to a parameter passes no static bound, and is charged the declared cost
example : crcPrefix.core.allowed crcSym = [[none, none, some 0xFFFFFFFF]] := by decide +kernel
example : Driver.sizedCharge udp crcPrefix.core crcSym = none := by decide +kernel

/-- A slice of 64 bytes, then a call of `touch` passed a reference of the kind `exclusive`, then
the CRC-32 of the slice. -/
@[expose] public def touchThenCrc (exclusive : Bool) : Exp :=
  .letIn (.slice false (.scalar .u8))
    (.slice false (Place.var 1).deref (.lit .usize 0) (.lit .usize 64))
    (.seq (.call (.fn "touch") ⟨[.ref exclusive (.scalar .u64)], .unit⟩ [.var 2])
      (.call (.fn crcSym) ⟨[.ref false ((Ty.scalar .u64).arr 256), .slice false (.scalar .u8),
        .scalar .u64], .scalar .u64⟩ [.var 2, .var 0, .lit .u64 0]))

-- a call passed a shared reference keeps the slice's bound, and one passed an exclusive reference
-- drops it
example : ((touchThenCrc false).sites [none, none]).getLast? =
    some (crcSym, [none, some 64, some 0]) := by decide +kernel
example : ((touchThenCrc true).sites [none, none]).getLast? =
    some (crcSym, [none, none, some 0]) := by decide +kernel

-- the reactor's CRC of a record declares no more than the CRC-32's declared cost alone, to
-- which its own cost rounds up
example : ((Decl.find? Examples.Net.CrcRecords.interface.exports
    "Millipede.Examples.CrcRecords.recordCrc").map fun d => decide (d.cost.const ≤ 2 ^ 27)) =
    some true := by decide +kernel

private def tyT : Ty := .slots .unit (2 * Generic.holeBase)
private def sizeN (k : Nat) : Nat := Generic.holeBase + k

/-- A generic array-fill function over element type `T` and length `n`. -/
private def genericFill : Fn where
  name := "cost_fill"
  sig := ⟨[.ref true (.arr tyT (sizeN 1)), tyT], .unit⟩
  params := [.type "T", .size "n"]
  body :=
    .loop .usize (.lit .usize 0) (.lit .usize (sizeN 1)) (sizeN 1) <|
      .assign (.index (.deref (.var 2)) (.var 0)) (.atom (.var 1))

/-- A generic array-sum function over length `n`. -/
private def genericTotal : Fn where
  name := "cost_total"
  sig := ⟨[.ref false (.arr .u64 (sizeN 0))], .u64⟩
  params := [.size "n"]
  body :=
    .letIn .u64 (.atom (.lit .u64 0)) <|
    .seq (.loop .usize (.lit .usize 0) (.lit .usize (sizeN 0)) (sizeN 0) <|
      .letIn .u64 (.read (.index (.deref (.var 2)) (.var 0))) <|
      .assign (.var 2) (.bin .addW .u64 (.var 2) (.var 0)))
    (.atom (.var 0))

/-- Compile one generic instance and verify its tighter bound and `DeclCovers` soundness (`own ≤
promised`) on `tc`. -/
private def checkGenericBound (tc : Toolchain) (fn : Fn) (req : Instance) (maxPromised : Nat) :
    Bool :=
  match Driver.declareGeneric tc [] [] fn with
  | .error _ => false
  | .ok decl =>
    let unit : CompiledUnit :=
      { object := default, interface := { name := fn.name, exports := [decl] }, generics := [fn] }
    match decl.instantiate tc.width req.args, Driver.compileInstance tc [decl] unit req with
    | .ok promised, .ok instUnit =>
      let instFn := Driver.instanceFn unit fn promised.name req
      match Driver.compileUnitParts tc [decl] (Driver.instanceModule instFn) with
      | .error _ => false
      | .ok parts =>
        match Driver.compiledFn tc parts instFn with
        | .error _ => false
        | .ok cfn =>
          match Driver.declare tc [decl] cfn with
          | .error _ => false
          | .ok own =>
            instUnit.interface.exports.length == 1 &&
              decide (promised.cost.const ≤ maxPromised) &&
              decide (own.cost.const ≤ promised.cost.const) &&
              decide (own.stack ≤ promised.stack) &&
              own.sig == promised.sig
    | _, _ => false

private def fillReq : Instance := { generic := "cost_fill", args := [.type .u64, .size 4] }
private def totalReq : Instance := { generic := "cost_total", args := [.size 4] }

-- generic instance declarations are tight (≤ 16384 instead of > 1,000,000) and sound across targets
#guard [X64.linuxToolchain, A64.linuxToolchain, RV64.linuxToolchain, RV32.linuxToolchain].all fun tc =>
  checkGenericBound tc genericFill fillReq 16384 &&
    checkGenericBound tc genericTotal totalReq 16384

end Millipede.Tests.Programs.CostCalls

