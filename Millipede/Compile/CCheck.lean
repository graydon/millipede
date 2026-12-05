module

public import Millipede.Compile.Lin
public import Millipede.Extern.CExt

@[expose] public section

/-!
# The check of a program's C calls

The module compile runs `cInstrOk` on each instruction of the allocated Lin code of a module with C
calls before it selects instructions (`Mod.cCallsOkFns`). The check compares each call with the
module's declarations of its C functions. A C call must name a declared C function, its arguments
must have C kinds, and its stack must be the declared stack when the declaration gives one. A
system call must not have the symbol of a C function.
-/

namespace Millipede.Comp.X64

open Flat (ExtArg)

/-- The kind of a parameter of a C function, which is data: a word, a buffer the function reads,
or a buffer the function writes. Each kind but a word takes two argument words, the address and
the length. -/
inductive CKind where
  | word
  | mem
  | outMem
deriving DecidableEq, Repr

/-- The kinds of the arguments of a C call, constant buffers included, or `none` when an argument
is an output buffer the backend provides or a constant buffer whose length does not fit a word. A
constant buffer is a buffer the function reads, so its kind is `mem`, and the call passes the
address of the read-only data item that holds it. A second-word destination is no argument,
so it has no kind. -/
def cSig : List ExtArg → Option (List CKind)
  | [] => some []
  | .word _ :: as => (cSig as).map (.word :: ·)
  | .mem _ _ :: as => (cSig as).map (.mem :: ·)
  | .bytes bs :: as => if bs.length < 2 ^ 64 then (cSig as).map (.mem :: ·) else none
  | .outMem _ _ :: as => (cSig as).map (.outMem :: ·)
  | .out _ :: _ => none
  | .wordOut _ :: as => cSig as

/-- Whether instruction `ins` agrees with the declarations `exts` of the C functions. A C call
names a declared function, has arguments of C kinds and carries the declared stack when there is
one, and a system call names no declared C function. -/
def cInstrOk (exts : List (String × CExt)) : Lin.Instr → Bool
  | .ext sym _ _ args (some n) =>
    (cSig args).isSome && match exts.lookup sym with
      | some cx => cx.stack.all (· == n)
      | none => false
  | .ext sym _ _ _ none => (exts.lookup sym).isNone
  | _ => true

end Millipede.Comp.X64
