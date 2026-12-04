module

public import Millipede.Compile.Hoist
public import Millipede.Opt.Config

@[expose] public section

/-!
# The lowered program

The frontend checks a typed `Program`, runs the Core passes and lowers the result to Flat. A
`Lowered` is its result, the Flat program in table form with the size of the entry's data block,
which holds no Lean function or proof and is the input of the backend.
-/

namespace Millipede.Compile

deriving instance DecidableEq for Opt.Config
deriving instance DecidableEq for Except

/-- A lowered program: the Flat program in table form, with each distinct callee once, and the
size in bytes of the data block of the entry function, which holds the program's state. -/
structure Lowered where
  tab : Flat.Tab.Prog
  mainData : Nat
deriving Repr, DecidableEq

end Millipede.Compile
