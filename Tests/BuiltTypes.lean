module

public import Millipede.Meta.MpDef
meta import Millipede.Meta.MpDef

@[expose] public section

/-!
# Tests of built types

A type is built when `deriving Data` or a built-in instance makes it from canonical types, and
`mp def` then proves `f.built`, that the parameter, `&mut` referent and result types of `f` are
built. `Result` and slices of built types are built too. A struct with a hand-written `Data` instance whose `repr` reads a padding byte is not
built, so `mp def` flags a function that returns it and declares no `f.built`. The seeded bug
`built-silent` drops the flag, and the test of the flag catches it.
-/

namespace Millipede.Tests.BuiltTypes

open Millipede

/-- A derived struct with seven bytes of padding after `tag`. -/
structure Padded where
  tag : UInt8
  val : UInt64
  deriving Data

/-- A derived enum. -/
inductive Shape2 where
  | dot
  | line (len : UInt32)
  deriving Data

mp def mkPadded (t : UInt8) (v : UInt64) : Padded := { tag := t, val := v }

mp def pick (s : Shape2) (a : UInt64) : UInt64 :=
  match s with
  | .dot => a
  | .line _ => a +% 1

/-- The parameter and result types of the derived types' functions are built. -/
example : Sig.Built [.u64, .u8] [] ⟨Padded⟩ := mkPadded.built
example : Sig.Built [.u64, ⟨Shape2⟩] [] .u64 := pick.built

mp def getChk (a : Arr UInt64 4) (i : usize) : Result Unit UInt64 := a[i]?

mp def bumpLast (s : &mut [UInt64; 8]) (d : UInt64) : Unit := do
  if 0 < s.len then
    s[s.len - 1] := s[s.len - 1] +% d
    ()
  else ()

/-- A function that returns a `Result`, and one whose `&mut` referent is a slice, are built. -/
example : (Ty.result .unit .u64).Built := getChk.built.ret
example : (Ty.u64.slots 8).Built := bumpLast.built.outs _ List.mem_cons_self

/-- The same struct with a hand-written instance whose `repr` reads the padding byte after `tag`,
which must be zero: the layout of `Padded`, but not built. -/
structure Odd where
  tag : UInt8
  val : UInt64

instance : Data Odd where
  shape := .prod [.word .w8, .word .w64]
  linear := false
  repr o v := v.val = natBytes 1 o.tag.toNat ++ zeroBytes 7 ++ natBytes 8 o.val.toNat
  encode o := ⟨natBytes 1 o.tag.toNat ++ zeroBytes 7 ++ natBytes 8 o.val.toNat, by
    simp [natBytes_length, Shape.size, Shape.prodEnd, Shape.alignMax, alignUp, Shape.align, Width.bytes]⟩
  encode_repr _ := rfl

instance : Inhabited Odd := ⟨⟨0, 0⟩⟩

/--
warning: `oddOf` takes or returns `Odd`, which is not a built type (`Ty.Built`): its `Data` instance is not derived, so its `repr` may read padding, and `mp def` declares no `oddOf.built`
-/
#guard_msgs (warning) in
mp def oddOf (o : Odd) : Odd := o

-- the seeded bug `built-silent` drops the warning, which the check above catches
#guard_msgs (warning) in
set_option mp.selftest.doMutant "built-silent" in
mp def oddOf2 (o : Odd) : Odd := o

-- `oddOf` has no `built` theorem, while a function of derived types has one.
open Lean in
#eval show CoreM Unit from do
  unless !(← getEnv).contains `Millipede.Tests.BuiltTypes.oddOf.built &&
      (← getEnv).contains `Millipede.Tests.BuiltTypes.mkPadded.built do
    throwError "the hand-written instance was not flagged"

end Millipede.Tests.BuiltTypes
