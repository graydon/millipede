module

public import Millipede.Compile.RefDef

@[expose] public section

/-!
# The calling convention a signature records

A caller in another module sees a function only through its signature, so the signature records
how each parameter arrives in the argument words and how the declared result comes back. A
parameter is a word, a reference or a slice (`ParamKind`). The result comes back in the returned
words, through memory at an address the caller passes as a hidden first argument word, or not at
all when it has no bytes (`RetWay`). `SigConv.lent` reads the writable ranges a call lends the
function off its C argument words, and a function that is lent none owns all it writes
(`SigConv.lent_owned`). `RefDef.conv` reads this convention off the parameter modes and
the declared result of a function with reference parameters, and `FnDef.conv` off a function whose
parameters are all passed by value.
-/

namespace Millipede

/-- How a parameter of an export arrives in its argument words. This is data. -/
inductive ParamKind where
  /-- a scalar of one or eight bytes, zero-extended in one word -/
  | word
  /-- a reference, one word holding the address; `writable` says whether it is `&mut` -/
  | ref (writable : Bool)
  /-- a slice, the address of its first cell and the number of cells it views; `writable` says whether
  it is `&mut` -/
  | slice (writable : Bool)
deriving DecidableEq, Repr, Inhabited

/-- The number of argument words a parameter of this kind takes. -/
def ParamKind.words : ParamKind → Nat
  | .word => 1
  | .ref _ => 1
  | .slice _ => 2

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

/-- The kind of each parameter of modes `modes`: an owned parameter is a word, `&t` a read-only
reference and `&mut t` a writable one, each passed as the address of its referent. This is data. -/
def RModes.paramKinds : {ps os : List Ty} → RModes ps os → List ParamKind
  | _, _, .nil => []
  | _, _, .own m => .word :: m.paramKinds
  | _, _, .shr m => .ref false :: m.paramKinds
  | _, _, .mut m => .ref true :: m.paramKinds

/-- The bytes of the referent of each parameter of modes `modes`, and 0 for an owned parameter. -/
def RModes.paramSizes : {ps os : List Ty} → RModes ps os → List Nat
  | _, _, .nil => []
  | _, _, .own m => 0 :: m.paramSizes
  | _, _, .shr (t := t) m => t.size :: m.paramSizes
  | _, _, .mut (t := t) m => t.size :: m.paramSizes

/-- The way the code of a call returns a declared result of type `r` from a function with
reference parameters: in words when `Flat.refWordRet r` holds, through the result pointer when
`Flat.resPtr r` does, and otherwise not at all. -/
def RetWay.ofRef (r : Ty) : RetWay :=
  if Flat.refWordRet r then .words else if Flat.resPtr r then .ptr else .none

/-- The convention of reference function `d`: its parameters' kinds from their modes, and its
declared result's way. -/
def RefDef.conv (d : RefDef) : SigConv :=
  ⟨d.modes.paramKinds, d.modes.paramSizes, RetWay.ofRef d.ret, d.ret.size⟩

/-- The convention of function `f` with parameters by value: each parameter a word, and the result
in words when `Exp.wordRet` holds of its body, through the result pointer when it has bytes, and
otherwise not at all. -/
def FnDef.conv (f : FnDef) : SigConv :=
  ⟨f.params.map fun _ => .word, f.params.map fun _ => 0,
    if f.body.wordRet then .words else if 0 < f.ret.size then .ptr else .none, f.ret.size⟩

/-- The writable ranges that parameters of kinds `ks` and sizes `ns` lend, each as an address and
a number of bytes, read from their argument words `ws`, which hold each parameter's words in turn:
a `&mut` reference lends its referent's bytes at its address, and a `&mut` slice the bytes of the
cells it views. This is data. -/
def mutRanges : List ParamKind → List Nat → List UInt64 → List (UInt64 × Nat)
  | k :: ks, n :: ns, ws =>
    (match k, ws with
      | .ref true, a :: _ => [(a, n)]
      | .slice true, a :: c :: _ => [(a, c.toNat * n)]
      | _, _ => []) ++ mutRanges ks ns (ws.drop k.words)
  | _, _, _ => []

/-- Parameters none of whose kinds is writable lend no writable range. -/
theorem mutRanges_nil : ∀ {ks : List ParamKind} (ns : List Nat) (ws : List UInt64),
    (∀ k ∈ ks, k.isMut = false) → mutRanges ks ns ws = []
  | [], _, _, _ => by simp [mutRanges]
  | _ :: _, [], _, _ => by simp [mutRanges]
  | k :: ks, n :: ns, ws, h => by
    have hk := h k (by simp)
    have ih := mutRanges_nil (ks := ks) ns (ws.drop k.words) fun k' hk' => h k' (List.mem_cons_of_mem k hk')
    rcases k with _ | ⟨_ | _⟩ | ⟨_ | _⟩ <;> simp_all [mutRanges, ParamKind.isMut]

/-- The writable ranges that a call of a function of convention `c` lends it, read from its C
argument words `vs`: the result's bytes at the address in the first word when the result comes
back through memory, then the ranges of the `&mut` parameters, whose words C passes last parameter
first. This is data. -/
def SigConv.lent (c : SigConv) (vs : List UInt64) : List (UInt64 × Nat) :=
  match c.ret with
  | .ptr => (vs.headD 0, c.resSize) :: mutRanges c.kinds.reverse c.sizes.reverse (vs.drop 1)
  | _ => mutRanges c.kinds.reverse c.sizes.reverse vs

/-- A function of convention `c` owns all it writes: it has no `&mut` parameter and returns no
result through memory. This is proof-only evidence. -/
structure SigConv.Owned (c : SigConv) : Prop where
  /-- no parameter is writable -/
  noMut : ∀ k ∈ c.kinds, k.isMut = false
  /-- the result does not come back through memory -/
  noPtr : c.ret ≠ .ptr

/-- A function that owns all it writes is lent no range. -/
theorem SigConv.lent_owned {c : SigConv} (h : c.Owned) (vs : List UInt64) : c.lent vs = [] := by
  unfold SigConv.lent
  cases hr : c.ret
  · exact mutRanges_nil _ _ fun k hk => h.noMut k (List.mem_reverse.1 hk)
  · exact absurd hr h.noPtr
  · exact mutRanges_nil _ _ fun k hk => h.noMut k (List.mem_reverse.1 hk)

/-- A function with parameters by value whose result comes back in words owns all it writes. -/
theorem FnDef.conv_owned {f : FnDef} (h : f.body.wordRet = true) : f.conv.Owned :=
  ⟨by simp [FnDef.conv, ParamKind.isMut], by simp [FnDef.conv, h]⟩

end Millipede
