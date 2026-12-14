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
extern called under a secret branch, an extern's answer for a public exclusive parameter read at an
offset that a secret slice's length sets, and a label variable returned at a public result. Deleting
the check in `Millipede/Compile/LabelCheck.lean` that refuses each makes its `#guard` fail. The
accepted cases show that a `let` takes a secret label when a secret is assigned to it, directly or
through a reference, and that a generic identity is accepted at its variable.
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
which takes a secret slice and a public reference, and of the extern `fillSecret`, which takes a
secret slice and a secret reference. -/
def callees : Callee → Option FnLabels
  | .externC "send" => some { params := [«public»], result := «public» }
  | .externC "fill" => some { params := [secret, «public»], result := «public» }
  | .externC "fillSecret" => some { params := [secret, secret], result := «public» }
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
`out` come after as many as `buf` has, so `out`'s final value depends on `buf`'s length. -/
def fills (name : String) : Fn :=
  { name := "fills", sig := { params := [.slice true (.scalar .u8), .ref true .u64], result := .unit },
    body := .seq (.call (.externC name)
      { params := [.slice true (.scalar .u8), .ref true .u64], result := .unit } [.var 1, .var 0])
      (.atom .unit) }

#guard accepts (fills "fillSecret")
  { params := [secret, secret], finals := [secret, secret], result := «public» }
#guard !accepts (fills "fill")
  { params := [secret, «public»], finals := [secret, «public»], result := «public» }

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
