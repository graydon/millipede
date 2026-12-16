module

public import Millipede.Compile.LabelCheck
public meta import Millipede.Compile.LabelCheck

/-!
# Tests of Core's label check

Each function below is a Core term built by hand, so that a flow the elaborator would refuse
reaches Core's check, and each is checked at labels under which it leaks and at labels under which
it does not. The leaks are a secret returned as public, a write to a public place under a secret
branch, a return under a secret branch from a function with a public result, a secret written
through a reference into a public cell, a secret passed to a public parameter of an extern, an
extern called under a secret branch, a label variable returned at a public result, labels that
do not say which parameters are slices, and a slice cut at a secret bound. Deleting the check in
`Millipede/Compile/LabelCheck.lean` that refuses each makes its `#guard` fail. The accepted cases
show that a `let` takes a secret label when a secret is assigned to it, directly or through a
reference, that a generic identity is accepted at its variable, and that every slice's length is
public whatever its elements' label: a slice parameter's, a slice's of it, of an array bound by
`let` (even one assigned whole) or of an array behind a reference at public bounds, and the offset
in an extern's answer that a secret slice's length sets.
-/

namespace LabelCheckTests

open Millipede.Core
open Millipede.LabelCheck

/-- The secret label. -/
def secret : SigLabel := { secret := true }

/-- The public label. -/
def «public» : SigLabel := {}

/-- Labels of a function that does not reach the world. -/
def pure (params : List SigLabel) (result : SigLabel) (finals : List SigLabel := []) : FnLabels :=
  { params, finals, result, effectful := false }

/-- The labels of the extern `send`, whose parameter and result are public, of the extern `fill`,
which takes a secret slice and a public reference, of the extern `fillSecret`, which takes a
secret slice and a secret reference, and of the extern `zero`, which takes a secret slice. -/
def callees : Callee → Option FnLabels
  | .externC "send" => some { params := [«public»], result := «public» }
  | .externC "fill" =>
    some { params := [secret, «public»], result := «public», slices := [true, false] }
  | .externC "fillSecret" =>
    some { params := [secret, secret], result := «public», slices := [true, false] }
  | .externC "zero" => some { params := [secret], result := «public», slices := [true] }
  | _ => none

/-- Whether the check accepts `f` at labels `own`. -/
def accepts (f : Fn) (own : FnLabels) : Bool := (fnOk callees f own).toBool

/-- The `UInt64` literal `n`. -/
def lit (n : Nat) : Atom := .lit .u64 n

/-- `k`. -/
def ident : Fn := { name := "ident", sig := { params := [.u64], result := .u64 }, body := .atom (.var 0) }

#guard accepts ident (pure [secret] secret)
#guard !accepts ident (pure [secret] «public»)
#guard accepts ident { vars := 1, params := [{ vars := [0] }], result := { vars := [0] }, effectful := false }
#guard !accepts ident { vars := 1, params := [{ vars := [0] }], result := «public», effectful := false }

/-- `if k == 0 then out := 1`, with `k` and then `out : &mut UInt64`. -/
def implicit : Fn :=
  { name := "implicit", sig := { params := [.u64, .ref true .u64], result := .unit },
    body := .letIn .bool (.bin .eq .u64 (.var 1) (lit 0))
      (.ite (.var 0) (.assign (.deref (.var 1)) (.atom (lit 1))) (.atom .unit)) }

#guard accepts implicit (pure [«public», «public»] secret [«public»])
#guard !accepts implicit (pure [secret, «public»] secret [«public»])
#guard accepts implicit (pure [secret, secret] secret [secret])

/-- `if k == 0 then return 1; 2`. -/
def early : Fn :=
  { name := "early", sig := { params := [.u64], result := .u64 },
    body := .letIn .bool (.bin .eq .u64 (.var 0) (lit 0))
      (.seq (.ite (.var 0) (.ret (lit 1)) (.atom .unit)) (.atom (lit 2))) }

#guard accepts early (pure [«public»] «public»)
#guard !accepts early (pure [secret] «public»)
#guard accepts early (pure [secret] secret)

/-- `let mut acc := 0; acc := k; acc`. -/
def raised : Fn :=
  { name := "raised", sig := { params := [.u64], result := .u64 },
    body := .letIn .u64 (.atom (lit 0)) (.seq (.assign (.var 0) (.atom (.var 1))) (.atom (.var 0))) }

#guard accepts raised (pure [secret] secret)
#guard !accepts raised (pure [secret] «public»)

/-- `let mut st := 0; let r := &mut st; *r := k; return st`. -/
def through : Fn :=
  { name := "through", sig := { params := [.u64], result := .u64 },
    body := .letIn .u64 (.atom (lit 0)) (.letIn (.ref true .u64) (.borrow true (.var 0))
      (.seq (.assign (.deref (.var 0)) (.atom (.var 2))) (.ret (.var 1)))) }

#guard accepts through (pure [secret] secret)
#guard !accepts through (pure [secret] «public»)

/-- `send k`. -/
def sends : Fn :=
  { name := "sends", sig := { params := [.u64], result := .u64 },
    body := .call (.externC "send") { params := [.u64], result := .u64 } [.var 0] }

#guard accepts sends { params := [«public»], result := «public» }
#guard !accepts sends { params := [secret], result := «public» }

/-- `if k == 0 then send 1 else 0`. -/
def sendsIf : Fn :=
  { name := "sendsIf", sig := { params := [.u64], result := .u64 },
    body := .letIn .bool (.bin .eq .u64 (.var 0) (lit 0))
      (.ite (.var 0) (.call (.externC "send") { params := [.u64], result := .u64 } [lit 1])
        (.atom (lit 0))) }

#guard accepts sendsIf { params := [«public»], result := «public» }
#guard !accepts sendsIf { params := [secret], result := secret }

/-- `name buf out`, with `buf : &mut [UInt8]` and then `out : &mut UInt64`. The answer's bytes for
`out` come after as many as `buf` has, so `out`'s final value depends on `buf`'s length, which is
public. -/
def fills (name : String) : Fn :=
  { name := "fills", sig := { params := [.slice true (.scalar .u8), .ref true .u64], result := .unit },
    body := .seq (.call (.externC name)
      { params := [.slice true (.scalar .u8), .ref true .u64], result := .unit } [.var 1, .var 0])
      (.atom .unit) }

#guard accepts (fills "fillSecret")
  { params := [secret, secret], finals := [secret, secret], result := «public»,
    slices := [true, false] }
#guard accepts (fills "fill")
  { params := [secret, «public»], finals := [secret, «public»], result := «public»,
    slices := [true, false] }
-- labels that do not say which parameters are slices
#guard !accepts (fills "fill")
  { params := [secret, «public»], finals := [secret, «public»], result := «public» }

/-! ## Lengths of slices -/

/-- The labels of a function of a secret count and a slice of secret bytes, with a public result. -/
def countAndSlice : FnLabels := { pure [secret, secret] «public» with slices := [false, true] }

/-- `buf.len`, with `buf : &[UInt8]`: a slice parameter's length, public whatever its elements'
label. -/
def lenOf : Fn :=
  { name := "lenOf", sig := { params := [.slice false (.scalar .u8)], result := .usize },
    body := .len (.var 0) }

#guard accepts lenOf { params := [secret], result := «public», effectful := false, slices := [true] }

/-- `let s := &buf[lo...<hi]; s.len`, with `k : usize` and then `buf : &[UInt8]`, where each bound
is `k` or the literal 1. -/
def cutLen (lo hi : Atom) : Fn :=
  { name := "cutLen", sig := { params := [.usize, .slice false (.scalar .u8)], result := .usize },
    body := .letIn (.slice false (.scalar .u8)) (.slice false (.var 0) lo hi) (.len (.var 0)) }

-- at public bounds the cut is fixed and its length public; a slice is not cut at a secret count,
-- even when its length is not shown
#guard accepts (cutLen (.lit .usize 0) (.lit .usize 1)) countAndSlice
#guard !accepts (cutLen (.lit .usize 0) (.var 1)) countAndSlice
#guard !accepts (cutLen (.var 1) (.lit .usize 1)) countAndSlice
#guard !accepts (cutLen (.lit .usize 0) (.var 1)) { countAndSlice with result := secret }
#guard !accepts (cutLen (.lit .usize 0) (.var 1))
  { countAndSlice with params := [secret, «public»] }
-- at a public count it is cut, and its length is public
#guard accepts (cutLen (.lit .usize 0) (.var 1)) { countAndSlice with params := [«public», secret] }

/-- `let s := &mut buf[0...<hi]; zero s`, with `k : usize` and then `buf : &mut [UInt8]`. -/
def cutZero (hi : Atom) : Fn :=
  { name := "cutZero", sig := { params := [.usize, .slice true (.scalar .u8)], result := .unit },
    body := .letIn (.slice true (.scalar .u8)) (.slice true (.var 0) (.lit .usize 0) hi)
      (.call (.externC "zero") { params := [.slice true (.scalar .u8)], result := .unit }
        [.var 0]) }

-- `zero` sees the length of the slice it is passed, public at a public bound
#guard accepts (cutZero (.lit .usize 1)) { countAndSlice with finals := [secret] }
#guard !accepts (cutZero (.var 1)) { countAndSlice with finals := [secret] }

/-- `let r := &k; let s := &(*r)[0...<2]; zero s; s.len`, with `k : &Arr UInt8 2`: a slice
of a secret array behind a reference, cut at public bounds. -/
def refZero : Fn :=
  { name := "refZero", sig := { params := [.ref false (.arr (.scalar .u8) 2)], result := .usize },
    body := .letIn (.slice false (.scalar .u8)) (.slice false (.deref (.var 0)) (.lit .usize 0) (.lit .usize 2))
      (.seq (.call (.externC "zero") { params := [.slice false (.scalar .u8)], result := .unit }
        [.var 0]) (.len (.var 0))) }

#guard accepts refZero
  { params := [secret], result := «public», effectful := false, slices := [false] }

/-- `let buf := [k, 0]; let s := &mut buf[0...<hi]; zero s; tail`, with `k : UInt8`: a slice of
an array bound by `let`, which `tail` may assign whole. -/
def localZero (hi : Atom) (tail : Exp) : Fn :=
  { name := "localZero", sig := { params := [.scalar .u8], result := .unit },
    body := .letIn (.arr (.scalar .u8) 2) (.mk (.arr (.scalar .u8) 2) [.var 0, .lit .u8 0])
      (.letIn (.slice true (.scalar .u8)) (.slice true (.var 0) (.lit .usize 0) hi)
        (.seq (.call (.externC "zero") { params := [.slice true (.scalar .u8)], result := .unit }
          [.var 0]) tail)) }

/-- The labels of `localZero`, of a secret byte. -/
def localLabels : FnLabels := pure [secret] «public»

-- every slice of a secret array bound by `let` at public bounds passes to `zero` and has public
-- length, whether read, element-written, or assigned whole at the array's type
#guard accepts (localZero (.lit .usize 2) (.atom .unit)) localLabels
#guard accepts (localZero (.lit .usize 2) (.seq (.read (.index (.var 1) (.lit .usize 0))) (.atom .unit)))
  localLabels
#guard accepts (localZero (.lit .usize 2) (.assign (.index (.var 1) (.lit .usize 0)) (.atom (.var 2))))
  localLabels
#guard accepts (localZero (.lit .usize 2) (.assign (.var 1) (.mk (.arr (.scalar .u8) 2) [.var 2, .lit .u8 0])))
  localLabels
-- a slice is not cut at a secret bound
#guard !accepts (localZero (.var 1) (.atom .unit)) { localLabels with params := [secret] }

/-! ## The table of callees' labels -/

/-- A caller of `ident` that records `ident`'s labels as `recorded`. -/
def caller (recorded : FnLabels) : Fn :=
  { name := "caller", sig := { params := [.u64], result := .u64 },
    body := .call (.fn "ident") { params := [.u64], result := .u64 } [.var 0],
    labels := some { own := pure [«public»] «public», callees := [(.fn "ident", recorded)] } }

/-- A module of `ident`, labelled public, and a caller of it. -/
def tableModule (recorded : FnLabels) : Module :=
  { name := "table", imports := [],
    fns := [{ ident with labels := some { own := pure [«public»] «public», callees := [] } },
            caller recorded] }

-- the caller records what `ident` publishes, or a secret parameter it does not have
#guard (module [] (tableModule (pure [«public»] «public»))).toBool
#guard !(module [] (tableModule (pure [secret] secret))).toBool

end LabelCheckTests
