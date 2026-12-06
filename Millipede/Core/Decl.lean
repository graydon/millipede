module

public import Millipede.Core.Contract
public import Millipede.Core.Cost

/-!
# Declarations

A declaration describes one exported function to its callers, and it is all that a caller's
compile and every proof about the caller read of the function. It holds the function's symbol, its
signature, its declared bounds on cost and stack, and, for a function marked `inline`, its body.
The calling convention is not stored, because it is computed from the signature alone, so an
edit of a body never changes how the function is called.

A module compiles to a relocatable object and the declarations of its exports. The compile of a
module takes the declarations of the functions it imports and nothing else of the modules that
define them, so every stage of the compiler works on one module at a time. The linker joins the
objects, and the bounds of a program come from the declarations of its entry functions.

A function's contract is proof-only, so it is kept beside the declaration as a `Spec` and not in
it.
-/

@[expose] public section

namespace Millipede.Core

/-- A declaration: what a caller knows of an exported function. This is data, the public
interface of the function, and an importer is rebuilt only when it changes. -/
structure Decl where
  /-- the symbol the function is compiled and called under -/
  name : String
  /-- the signature, from which the calling convention is computed -/
  sig : Sig
  /-- the declared bound on the steps of one call, a linear function in named quantities of the
  inputs; it includes the steps of the functions the function calls -/
  cost : LinExpr
  /-- the declared bound on the stack bytes of one call, the return address and the stack of the
  functions it calls included -/
  stack : Nat
  /-- the body, published only when the function is marked `inline` -/
  inlineBody : Option Fn := none
  /-- whether `cost` and `stack` bound a call; false when the function, or one it calls, calls a
  C function, whose cost and stack Millipede does not know -/
  bounded : Bool := true
  deriving Inhabited

/-- The interface of a compiled module: its name and the declarations of its exports. This is
data, the only part of a module that the compile of another module reads. -/
structure Interface where
  /-- the module's name -/
  name : String
  /-- the declarations of the module's exports, in order of definition -/
  exports : List Decl
  deriving Inhabited

/-- The declaration of a symbol among a list of declarations, if there is one. -/
def Decl.find? (decls : List Decl) (sym : String) : Option Decl :=
  decls.find? (·.name == sym)

/-- The specs a list of declarations gives callers, from the contract each declaration's symbol
has in `contracts`; a symbol without a declaration has no spec. -/
def Decl.specs (decls : List Decl) (contracts : String → Contract) : Specs := fun sym =>
  (Decl.find? decls sym).map fun decl => { sig := decl.sig, contract := contracts sym }

end Millipede.Core
