module

public import Millipede.Core.Contract
public import Millipede.Core.Cost
public import Millipede.Core.CostSized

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

/-- What the declaration of a generic function adds to its signature and cost: its parameters
and its bound on stack. Its body is not part of it: the compile of each instance reads the body
from the unit of the module that defines the function. This is data. -/
structure GenericDecl where
  /-- the parameters, which the signature names by `Generic.typeHole` and `Generic.sizeHole` -/
  params : List GenericParam
  /-- the bound on the stack bytes of one call of an instance, a linear function in the named
  quantities of `Generic.quantity` -/
  stack : LinExpr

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
  /-- the parameters and stack bound of a generic function, whose `sig` then names the
  parameters, whose `cost` is a linear function in the named quantities of `Generic.quantity`,
  and whose `stack` is unused; none for a function that is not generic -/
  generic : Option GenericDecl := none
  /-- the labels of the parameters and results, none for a function that names no label -/
  labels : Option FnLabels := none
  /-- a second bound on the steps of one call, linear in the sizes of its arguments as
  `Core.Val.size` measures them; none when `cost` is not a number -/
  sizeCost : Option SizeLin := none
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
