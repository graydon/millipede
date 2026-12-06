module

public import Millipede.Compile.Inline
public import Millipede.Compile.Lower

/-!
# The front of the compiler

`Front.compile` takes a Core module through the stages before the backend: the checks, the
inliner and `lower`. It gives the module's Flat form, or the message of the first check or
lowering step that refuses the module.
-/

@[expose] public section

namespace Millipede.Front

open Millipede.Core

/-- Check a module, inline the calls of inlinable functions, taking the bodies of imported ones
from `imported`, and lower the result to Flat for a target whose word has width `width`. -/
def compile (width : Width) (imported : List Fn) (m : Module) : Except String Flat.Module := do
  Check.module width m
  Borrow.module width m
  Lower.lower width (Inline.module imported m)

end Millipede.Front
