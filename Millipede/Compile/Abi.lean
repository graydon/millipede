module

public import Millipede.Core.Layout

/-!
# The word convention of a signature

How the parameters and the result of a function cross a call as machine words, computed from the
signature alone, so an edit of a body never changes how the function is called. `lower` uses it
on both sides of every call, and the stages after `lower` see only lists of words.

A scalar or a reference is one word, a slice is its pointer and then its length, and `Unit` takes
no word. A scalar wider than a word, a `UInt64` on a 32-bit target, is two words, its low word
first, as C passes it, so a scalar takes as many words as its bytes fill. A structure, array or enum passed by value is one word holding its bytes, little-endian,
and a wider one is refused, so the caller passes it by reference. A result of at most two words
returns in result words, lowest bytes first, and a wider one goes through a hidden pointer that the
caller passes as the first argument word and the callee returns, as the C convention does.
-/

namespace Millipede.Lower

open Millipede.Core

/-- How one parameter crosses a call. This is data. -/
public inductive ParamClass where
  /-- a value of `Unit`, which takes no word -/
  | none
  /-- a scalar, or an aggregate of at most one word, as one word; `bytes` is its size -/
  | word (bytes : Nat)
  /-- a reference, as one word holding the address of its target -/
  | ref
  /-- a slice, as two words, its address and its length -/
  | slice
  /-- a scalar wider than one word, as two words, its low word first; a scalar is at most two
  words wide on every target -/
  | wide
  deriving DecidableEq, Repr, Inhabited

/-- How the result crosses a call. This is data. -/
public inductive ResultClass where
  /-- the result is `Unit` and takes no word -/
  | none
  /-- the result's `bytes` bytes return in `words` words, one or two, lowest bytes first -/
  | words (count bytes : Nat)
  /-- the result's `bytes` bytes go through a hidden pointer passed as the first argument word -/
  | hidden (bytes : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The convention of one signature: how each parameter and the result cross a call. This is
data, computed by `Convention.ofSig` from the signature alone. -/
public structure Convention where
  /-- the class of each parameter, in order -/
  params : List ParamClass
  /-- the class of the result -/
  result : ResultClass
  deriving DecidableEq, Repr, Inhabited

/-- The number of words a parameter of a class takes. -/
@[expose]
public def ParamClass.wordCount : ParamClass → Nat
  | .none => 0
  | .word _ => 1
  | .ref => 1
  | .slice => 2
  | .wide => 2

/-- The number of result words a result of a class returns. -/
@[expose]
public def ResultClass.wordCount : ResultClass → Nat
  | .none => 0
  | .words count _ => count
  | .hidden _ => 1

/-- Whether a result of a class goes through a hidden pointer. -/
@[expose]
public def ResultClass.isHidden : ResultClass → Bool
  | .hidden _ => true
  | _ => false

/-- The number of argument words of a call, the hidden pointer included. -/
@[expose]
public def Convention.argWords (conv : Convention) : Nat :=
  (match conv.result with
    | .hidden _ => 1
    | _ => 0) +
    (conv.params.map (·.wordCount)).sum

/-- The number of result words of a call. -/
@[expose]
public def Convention.resultWords (conv : Convention) : Nat :=
  conv.result.wordCount

/-- The slices among parameters of types `tys` and classes `classes` whose words start at index
`start`: the index of each slice's address word and whether the slice is exclusive. Its equations
are simp lemmas, so a signature's slices compute by `simp`. -/
@[simp, expose]
public def sliceSlots : Nat → List Ty → List ParamClass → List (Nat × Bool)
  | start, ty :: tys, cls :: classes =>
    (match ty with
      | .slice exclusive _ => [(start, exclusive)]
      | _ => []) ++
      sliceSlots (start + cls.wordCount) tys classes
  | _, [], _ => []
  | _, _ :: _, [] => []

/-- Whether a type contains a reference or a slice, which no value stored in memory or returned
may hold. -/
@[expose]
public def Ty.holdsRef : Ty → Bool
  | .ref _ _ | .slice _ _ => true
  | .unit | .scalar _ => false
  | .arr elem _ | .slots elem _ => Ty.holdsRef elem
  | .struct fields _ | .enum fields _ => TyList.holdsRef fields
where
  /-- Whether any type of a list contains a reference or a slice. -/
  TyList.holdsRef : TyList → Bool
    | .nil => false
    | .cons t ts => Ty.holdsRef t || TyList.holdsRef ts

/-- The class of a parameter of type `ty` on a target whose word has width `width`, or a refusal
naming the parameter. -/
@[expose]
public def ParamClass.ofTy (width : Width) (index : Nat) (ty : Ty) : Except String ParamClass :=
  match ty with
  | .unit => .ok .none
  | .scalar s => .ok (if s.bytes width ≤ width.bytes then .word (s.bytes width) else .wide)
  | .ref _ target =>
    if Ty.holdsRef target then
      .error s!"parameter {index}: a reference to a value that holds a reference is not allowed"
    else .ok .ref
  | .slice _ elem =>
    if Ty.holdsRef elem then
      .error s!"parameter {index}: a slice of values that hold references is not allowed"
    else .ok .slice
  | other =>
    if Ty.holdsRef other then
      .error s!"parameter {index}: a value passed by value may not hold a reference"
    else
      let bytes := other.size width
      if bytes ≤ width.bytes then .ok (.word bytes)
      else
        .error
          s!"parameter {index}: a value of {bytes} bytes is wider than one word and \
        cannot be passed by value; pass it by reference instead"

/-- The class of a result of type `ty` on a target whose word has width `width`, or a
refusal. -/
@[expose]
public def ResultClass.ofTy (width : Width) (ty : Ty) : Except String ResultClass :=
  if Ty.holdsRef ty then .error "the result may not be or hold a reference or a slice"
  else
    match ty with
    | .unit => .ok .none
    | other =>
      let bytes := other.size width
      if bytes = 0 then .ok .none
      else
        if bytes ≤ width.bytes then .ok (.words 1 bytes)
        else if bytes ≤ 2 * width.bytes then .ok (.words 2 bytes) else .ok (.hidden bytes)

/-- The classes of a list of parameters, numbered from `index`. -/
@[expose]
public def paramClasses (width : Width) : Nat → List Ty → Except String (List ParamClass)
  | _, [] => .ok []
  | index, ty :: tys => do
    let c ← ParamClass.ofTy width index ty
    let cs ← paramClasses width (index + 1) tys
    return c :: cs

/-- The convention of a signature on a target whose word has width `width`, or a refusal naming
the parameter or the result that cannot cross a call. -/
@[expose]
public def Convention.ofSig (width : Width) (sig : Sig) : Except String Convention := do
  let params ← paramClasses width 0 sig.params
  let result ← ResultClass.ofTy width sig.result
  return { params, result }

/-- Whether a call of a function of signature `sig` passes a hidden result pointer, which is false
for a signature that cannot cross a call. -/
@[expose]
public def Convention.hiddenOf (width : Width) (sig : Sig) : Bool :=
  match Convention.ofSig width sig with
  | .ok conv => conv.result.isHidden
  | .error _ => false

end Millipede.Lower
