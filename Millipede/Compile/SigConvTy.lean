module

public import Millipede.Core.Ty

@[expose] public section

/-!
# The shape of a calling convention

A calling convention says how each parameter of a function arrives in its argument words and how
its result comes back (`SigConv`). The lowering reads it at every call by signature, and
`Millipede.Compile.SigConv` reads it off a function's types and modes.
-/

namespace Millipede

/-- How a parameter of an export arrives in its argument words. This is data. -/
inductive ParamKind where
  /-- a scalar of one or eight bytes, zero-extended in one word -/
  | word
  /-- a reference, one word holding the address; `writable` says whether it is `&mut` -/
  | ref (writable : Bool)
  /-- a slice, one word holding the address of its first cell, whose number of cells is the word of
  the length parameter that follows it; `writable` says whether it is `&mut` -/
  | slice (writable : Bool)
deriving DecidableEq, Repr, Inhabited

/-- The number of argument words a parameter of this kind takes. -/
def ParamKind.words : ParamKind → Nat
  | .word => 1
  | .ref _ => 1
  | .slice _ => 1

/-- Whether the callee may write through a parameter of this kind. -/
def ParamKind.isMut : ParamKind → Bool
  | .word => false
  | .ref m => m
  | .slice m => m

/-- How a function hands its declared result to its caller. This is data. -/
inductive RetWay where
  /-- in the returned words, one word per slot of the result type -/
  | words
  /-- through memory: the caller passes the address of the result's bytes as a hidden first
  argument word, and the callee writes the result there and returns the address -/
  | ptr
  /-- not at all, because the result has no bytes and is not laid out in words -/
  | none
deriving DecidableEq, Repr, Inhabited

/-- The convention of a function as its signature records it: the kind of each parameter, in
parameter order, the bytes each reference parameter's referent or each slice parameter's cell
takes, how its declared result comes back, and the bytes of that result. This is data. -/
structure SigConv where
  /-- the kind of each parameter -/
  kinds : List ParamKind := []
  /-- the bytes of each parameter's referent, of one cell for a slice, and 0 for a word -/
  sizes : List Nat := []
  /-- how the declared result comes back -/
  ret : RetWay := .words
  /-- the bytes of the declared result -/
  resSize : Nat := 0
deriving DecidableEq, Repr, Inhabited

/-- Parameter `j` of a function of convention `c` arrives as a word, so a caller passes its value.
Any other parameter arrives as the address of a copy that the caller makes. -/
def SigConv.wordParam (c : SigConv) (j : Nat) : Bool := c.kinds[j]? == some .word

/-- A function of convention `c` returns its result through memory, at an address that its caller
passes. -/
def SigConv.retPtr (c : SigConv) : Bool := c.ret == .ptr

end Millipede
