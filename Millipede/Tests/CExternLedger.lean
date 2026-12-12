module

public import Millipede.Tests.AbiCases
public import Millipede.Target.Target
meta import Millipede.Tests.AbiCases
meta import Millipede.Target.Target
meta import Millipede.Object.Ledger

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

@[expose] public section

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
