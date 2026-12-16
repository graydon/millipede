module

public import Millipede.Meta
public import Millipede.Tests.AbiCases
public import Millipede.Target.Target
meta import Millipede.Tests.AbiCases
meta import Millipede.Target.Target
meta import Millipede.Object.Ledger

open Millipede

/-!
# Tests of the declared cost and stack of C functions

`mp extern c "sym" f (params) stack S cost N : T` states the stack bytes a C function uses besides
its return address and the instructions of one call, both trusted. `put` and `big` declare both,
`logOnly` declares neither, `costOnly` declares a cost and `stackOnly` a stack. The functions that
call them show what a caller's declaration says: `twice` calls `put` twice, so its `twice.cost`
holds two calls of `put` and its declaration bounds a call, with a stack of its frame, the return
addresses of its calls and the stack of `put`; `heavy` calls `big`, whose stack is larger, so its
stack is larger by the same amount. A caller of a C function that declares less than both, or that
mixes in one, is unbounded, and `Decl.bounded` is false for it. `Millipede/Tests/CExternLedger.lean` checks the ledger's list. The refused forms are a bound that
is not a number known before the program runs, a bound that names a parameter, and a second
declaration of one symbol with other bounds.

The suite catches seeded bugs, which were checked by hand. When `Exp.costBound` leaves the C
functions out of its terms, `twice.cost` falls below the guard on it. When `Driver.bounds` takes
the stack of a C callee as `cStack` and ignores its declaration, the stacks of `twice` and `heavy`
no longer differ as the declarations say. When `Driver.cDecl` marks a function that declares only
one bound as bounded, the guards on `costOnlyCaller` and `stackOnlyCaller` fail.
-/

set_option experimental.vcgen true

namespace Millipede.Tests.CExtern

mp extern c "mp_cext_put" put (b : UInt64) stack 48 cost 300 : UInt64
mp extern c "mp_cext_big" big (b : UInt64) stack 4096 cost 300 : UInt64
mp extern c "mp_cext_log" logOnly (b : UInt64) : UInt64
mp extern c "mp_cext_cost" costOnly (b : UInt64) cost 300 : UInt64
mp extern c "mp_cext_stack" stackOnly (b : UInt64) stack 48 : UInt64

-- the same symbol with the same bounds is declared again without a refusal
mp extern c "mp_cext_put" putAgain (b : UInt64) stack 48 cost 300 : UInt64

/-- error: the C function `mp_cext_put` is already declared with other bounds; a symbol has one declaration -/
#guard_msgs in
mp extern c "mp_cext_put" putOther (b : UInt64) stack 64 cost 300 : UInt64

/-- error: a cost bound is a number known before the program runs -/
#guard_msgs in
mp extern c "mp_cext_fn" notNumber (b : UInt64) cost (Classical.choice ⟨3⟩) : UInt64

/--
error: Unknown identifier `b`
---
error: a cost bound is a number known before the program runs
-/
#guard_msgs in
mp extern c "mp_cext_param" byParam (b : UInt64) cost b : UInt64

public mp def twice (b : UInt64) : Unit := do
  let _ := put b
  let _ := put b

public mp def heavy (b : UInt64) : Unit := do
  let _ := put b
  let _ := big b

public mp def logCaller (b : UInt64) : Unit := do
  let _ := put b
  let _ := logOnly b

public mp def costOnlyCaller (b : UInt64) : Unit := do
  let _ := costOnly b

public mp def stackOnlyCaller (b : UInt64) : Unit := do
  let _ := stackOnly b

mp unit

/-- The declaration of a function of this module in its interface. -/
@[expose] public def declOf (sym : String) : Option Core.Decl :=
  Core.Decl.find? Millipede.Tests.MetaCExtern.interface.exports s!"Millipede.Tests.CExtern.{sym}"

/-- The stack of a function of this module as its declaration bounds it. -/
@[expose] public def stackOf (sym : String) : Nat := ((declOf sym).map (·.stack)).getD 0

-- two calls of `put` cost at least their declared 600 instructions, in the declared cost and
-- in the declaration, and the cost of a caller of `put` alone is not more than a few of them in
-- the declared cost; the declaration charges each call a callee's cost for every step of Lin a
-- run may take, which for `twice` is a small multiple
#guard 600 ≤ twice.cost && twice.cost ≤ 2048
#guard 600 ≤ heavy.cost && heavy.cost ≤ 2048
#guard ((declOf "twice").map fun d => 600 ≤ d.cost.const && d.cost.const ≤ 32768) = some true

-- the caller of two functions that declare both bounds is bounded, and its stack is its frame
-- and the larger stack of its callees, which is the declared stack and a return address
#guard (declOf "twice").map (·.bounded) = some true
#guard (declOf "heavy").map (·.bounded) = some true
#guard 64 ≤ stackOf "twice"
#guard stackOf "heavy" = stackOf "twice" + (4096 - 48)

-- a caller of a C function that declares less than both is unbounded
#guard (declOf "logCaller").map (·.bounded) = some false
#guard (declOf "costOnlyCaller").map (·.bounded) = some false
#guard (declOf "stackOnlyCaller").map (·.bounded) = some false

-- the ledger renders a C function with its declared bounds, or as undeclared
#guard (Ledger.CFunction.render ⟨"mp_cext_put", some 300, some 48⟩) =
  "mp_cext_put cost 300 instructions stack 48 bytes"
#guard (Ledger.CFunction.render ⟨"mp_cext_log", none, none⟩) =
  "mp_cext_log cost undeclared stack undeclared"

end Millipede.Tests.CExtern

/-! ### CExternLedger -/

/-!
# Tests of the bounds that C functions declare, at the compile and in the ledger

The cases of `AbiCases` call C with `Callee.externC`, and `cDecls` declares each such C function
with a cost of 64 instructions and 32 bytes of stack. `mp_x_call1` calls `c_take1`, so its
declaration is bounded, its cost holds the declared 64 and its stack holds the return address
and 32 bytes more than the frame it would have if the C function used none. The same function
compiled against no declaration of `c_take1` is unbounded, with the stack of the return address
alone. The ledger lists the C function with its declared bounds when the compile was given them
and as undeclared when it was not, or when it declared a cost and no stack.

The suite catches seeded bugs: when `Driver.bounds` ignores the declaration of a C callee, the
stack of the bounded case is the return address alone and the guard on it fails, and when
`Driver.cFunctions` lists a function whose declaration does not bound a call, the guard on the
undeclared case fails.
-/


namespace Millipede.Tests.Abi

open Millipede.Core

/-- The module of `mp_x_call1`, which calls `c_take1`. -/
def callOne : Module :=
  ((cases.map (·.module)).find? (·.name == "mp_x_call1")).getD { name := "", fns := [], imports := [] }

/-- A declaration of `c_take1` that states a cost and no stack. -/
def costOnly : Decl := Driver.cDecl "c_take1" ⟨[.u64], .u64⟩ (some 64) none

/-- The unit of `callOne` compiled against the given declarations. -/
def callOneUnit (decls : List Decl) : Option CompiledUnit :=
  (Driver.compileUnit X64.linuxToolchain decls callOne).toOption

/-- The declaration of `mp_x_call1` in its unit. -/
def callOneDecl (decls : List Decl) : Option Decl :=
  (callOneUnit decls).bind fun unit => Decl.find? unit.interface.exports "mp_x_call1"

-- compiled against the declaration of `c_take1`, the function is bounded by it
#guard (callOneDecl (cDecls callOne)).map (·.bounded) = some true
#guard (callOneDecl (cDecls callOne)).map (fun d => decide (64 ≤ d.cost.const)) = some true
-- its stack is the callee's, the return address and the declared 32 bytes, and the frame
#guard (callOneDecl (cDecls callOne)).map (fun d => decide (48 ≤ d.stack)) = some true
#guard (callOneDecl (cDecls callOne)).map (·.stack) =
  (callOneDecl []).map (·.stack + 32)

-- compiled against no declaration of it, or one that declares a cost and no stack, the function
-- is unbounded
#guard (callOneDecl []).map (·.bounded) = some false
#guard (callOneDecl [costOnly]).map (·.bounded) = some false

-- the ledger lists the declared bounds, or none when the compile was given none
#guard (callOneUnit (cDecls callOne)).map (Driver.cFunctions [·]) =
  some [⟨"c_take1", some 64, some 32⟩]
#guard (callOneUnit []).map (Driver.cFunctions [·]) = some [⟨"c_take1", none, none⟩]
#guard (callOneUnit [costOnly]).map (Driver.cFunctions [·]) = some [⟨"c_take1", none, none⟩]

end Millipede.Tests.Abi
