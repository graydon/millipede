module

public import Millipede.Link.OpenDet
public import Millipede.Link.ModuleOf
public import Millipede.Compile.LowerCalls

@[expose] public section

/-!
# The arguments of an export, as words and memory

A C caller sees an export of a compiled module as a function of machine words. This module states
which Core values those words and the bytes of memory denote, which the machine contract of an
import (Millipede/Link/Iface.lean) reads at every entry.

Each parameter has a kind, which says how its value arrives. A word parameter is a scalar of one or
eight bytes passed in one argument word, which holds the value zero-extended. A reference `&` or
`&mut` is one argument word holding the address of the value's bytes. A slice is passed in two
argument words, as in C: its own word holds the address of its first cell, and the word of the
parameter before it in the list, its hidden length, holds the number of cells it views. A reference
or a slice may hold any address, because the lowering reads and writes a referent byte by byte.

An import is also said to read its argument words only at the locations of its signature's entry
map (`Imp.ReadsAt`), so its meaning, cost and precondition agree on argument lists that agree there.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The bytes a slice of `len` cells of type `t` views: `len` cells of its element shape, and none
when `t` is not laid out as cells. -/
def _root_.Millipede.Ty.sliceBytes (t : Ty) (len : Nat) : Nat :=
  match t.data.shape with
  | .slots _ sh => len * sh.size
  | _ => 0

/-- The value `v` of type `t` is laid out as at least `len` cells, and its first `len` cells are
full. A slice argument of length `len` meets it, which a function's `requires` states of each of
its slice parameters. This is proof-only. -/
def SliceAt (t : Ty) (v : t.carrier) (len : Nat) : Prop :=
  ∃ (cnt : Nat) (sh : Shape), t.data.shape = .slots cnt sh ∧ len ≤ cnt ∧ OccsFull len (Data.occs v)

/-- The byte range `[address, address + size)` that a reference or slice parameter of type `t`
lends, read from its argument words, and `none` for a word parameter. -/
def _root_.Millipede.ParamKind.range (t : Ty) : ParamKind → List UInt64 → Option (Nat × Nat)
  | .ref _, [a] => some (a.toNat, t.size)
  | .slice _, [a, n] => some (a.toNat, t.sliceBytes n.toNat)
  | _, _ => none

/-- The value `v` of type `t` is represented by the `t.size` bytes of memory `h` at address `A`. -/
def RefDenotes (h : Heap) (t : Ty) (A : Nat) (v : t.carrier) : Prop :=
  ∃ B, Data.reprBytes v B ∧ rd h A t.size = B

/-- The `Slots` value `v` of type `t` has its first `len` cells full, and the bytes of memory `h`
from `A` are the first `t.sliceBytes len` bytes of a representation of it. -/
def SliceDenotes (h : Heap) (t : Ty) (A len : Nat) (v : t.carrier) : Prop :=
  SliceAt t v len ∧
    ∃ B, Data.reprBytes v B ∧ rd h A (t.sliceBytes len) = B.take (t.sliceBytes len)

/-- The Core value `v` of type `t` that a parameter of kind `k` denotes from its argument words `ws`
and memory `h`. A word parameter denotes the value its word represents, as `WordRel` reads it. A
reference denotes the value its bytes represent, and a slice the view whose cells its bytes
represent. -/
def ParamDenotes (h : Heap) (t : Ty) :
    ParamKind → List UInt64 → t.carrier → Prop
  | .word, [w], v => t.wordTy = true ∧ WordRel t v w
  | .ref _, [a], v => RefDenotes h t a.toNat v
  | .slice _, [a, n], v => SliceDenotes h t a.toNat n.toNat v
  | _, _, _ => False

/-- The words a parameter of kind `k` with word `w` is read from, when `prev` is the word of the
parameter before it: a slice's address and its length, and otherwise the parameter's own word. This
is data. -/
def _root_.Millipede.ParamKind.argWords (k : ParamKind) (prev w : UInt64) : List UInt64 :=
  match k with
  | .slice _ => [w, prev]
  | _ => [w]

/-- The environment `env` of parameters `ps` with kinds `ks` that the argument words `ws` and memory
`h` denote, one word per parameter, when `prev` is the word before the first (0 at a call). -/
def ArgsDenote (h : Heap) :
    {ps : List Ty} → Env ps → List ParamKind → List UInt64 → UInt64 → Prop
  | _, .nil, [], [], _ => True
  | _, .cons (t := t) v env, k :: ks, w :: ws, prev =>
      ParamDenotes h t k (k.argWords prev w) v ∧ ArgsDenote h env ks ws w
  | _, _, _, _, _ => False

/-- The byte ranges that the reference and slice parameters lend, in parameter order, each with
whether it is `&mut`, when `prev` is the word before the first parameter's. -/
def refRanges : List Ty → List ParamKind → List UInt64 → UInt64 → List (Nat × Nat × Bool)
  | t :: ts, k :: ks, w :: ws, prev =>
      ((k.range t (k.argWords prev w)).map fun r => (r.1, r.2, k.isMut)).toList ++ refRanges ts ks ws w
  | _, _, _, _ => []

/-- The C argument words of parameters of kinds `ks` whose words `ws` follow the order of
`fn.params`. A Core function lists its parameters last first, so C, which passes them in source
order, passes the words of the last parameter in the list first, and each parameter's own words in
their order. This is data. -/
def cArgWords : List ParamKind → List UInt64 → List UInt64
  | [], _ => []
  | k :: ks, ws => cArgWords ks (ws.drop k.words) ++ ws.take k.words

/-- Each `&mut` range shares no byte with any other lent range. An empty range shares no byte with
any range, wherever its address lies. -/
def MutDisjoint (rs : List (Nat × Nat × Bool)) : Prop :=
  rs.Pairwise fun x y => (x.2.2 || y.2.2) = true → ∀ z, InR x.1 x.2.1 z → ¬ InR y.1 y.2.1 z

/-- The `&mut` parameters among parameters `ps` of kinds `ks` with words `ws`, when `prev` is the
word before the first: the type, kind and words (`ParamKind.argWords`) of each, in parameter order. -/
def mutParams : List Ty → List ParamKind → List UInt64 → UInt64 → List (Ty × ParamKind × List UInt64)
  | t :: ts, k :: ks, w :: ws, prev =>
      (if k.isMut then [(t, k, k.argWords prev w)] else []) ++ mutParams ts ks ws w
  | _, _, _, _ => []

/-- Memory `h` holds the values `vs` of types `os` at the `&mut` parameters `ms`, one value per
parameter in order, each as its kind denotes it. -/
def OutsDenote (h : Heap) : List (Ty × ParamKind × List UInt64) → (os : List Ty) → (Ty.tup os).carrier → Prop
  | [], [], _ => True
  | (_, k, ws) :: ms, t :: os, vs => ParamDenotes h t k ws vs.1 ∧ OutsDenote h ms os vs.2
  | _, _, _ => False

/-- Two argument lists hold the same words at the locations that the entry map `E` assigns. -/
def LocsAgree (E : RegAlloc.LocMap) (vs vs' : List UInt64) : Prop :=
  ∀ p ∈ E, Flat.Frame.ofList vs p.2 = Flat.Frame.ofList vs' p.2

/-- An import reads its argument words only at the locations of the entry map `E` and returns `n`
words when it leaves the world running, so its meaning, cost and precondition agree on argument
lists that agree at those locations. This is proof-only evidence. -/
structure Imp.ReadsAt (E : RegAlloc.LocMap) (n : Nat) (im : Imp) : Prop where
  /-- the meaning reads only the words at the locations of `E` -/
  mean : ∀ oracle vs vs' h w, LocsAgree E vs vs' → im.mean oracle vs h w = im.mean oracle vs' h w
  /-- the cost reads only the words at the locations of `E` -/
  cost : ∀ oracle vs vs' h w, LocsAgree E vs vs' → im.cost oracle vs h w = im.cost oracle vs' h w
  /-- the precondition reads only the words at the locations of `E` -/
  pre : ∀ oracle vs vs' h w, LocsAgree E vs vs' → im.pre oracle vs h w → im.pre oracle vs' h w
  /-- a call from a running world that meets the precondition and leaves the world running returns
  `n` words -/
  rets : ∀ oracle vs h w, w.halted = false → im.pre oracle vs h w →
    (im.mean oracle vs h w).world.halted = false → (im.mean oracle vs h w).rets.length = n
  /-- the ranges lent to the import are read only from the words at the locations of `E` -/
  lends : ∀ vs vs', LocsAgree E vs vs' → im.data vs = im.data vs' ∧ im.shared vs = im.shared vs'

/-- Each import reads its argument words at the locations of the entry map of its signature in
`sigs` and returns as many words as the signature records. This is proof-only. -/
def ImpsReadSig (sigs : List Mod.Sig) (I : List Imp) : Prop :=
  ∀ (g : Nat) (im : Imp) (sg : Mod.Sig), I[g]? = some im → sigs[g]? = some sg → im.ReadsAt sg.entry sg.rets

end Millipede.Comp.X64
