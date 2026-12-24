module

public import Millipede.Meta.Ir
public import Millipede.Meta.Units
public meta import Millipede.Meta.Ir

/-!
# Arithmetic on quantities

The rules by which `mp def` checks arithmetic on quantities `Q u`, as `Meta/Units.lean` describes
them. Each rule takes the checked operands and builds the operation on their words, so a quantity
costs nothing after the elaborator: `a + b` of two `Q u` is the structure of `a.val + b.val`.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Meta
open Millipede.Core

/-- The head of a quantity type, which holds its unit. -/
def quantity? : MTy → Option TyHead
  | .struct head _ => if head.decl == ``Millipede.Q then some head else none
  | _ => none

/-- The word of a quantity. -/
def quantVal (e : Ex) : Ex :=
  match e with
  | .var id name ty => .read (.field (.var id name ty) 0 `val .u64)
  | .read p => .read (.field p 0 `val .u64)
  | e => .proj e 0 `val .u64

/-- The quantity of type `ty` whose word is `e`. -/
def quantMk (ty : MTy) (e : Ex) : Ex :=
  .mk ty [e]

/-- The dimension and the number of base units of a quantity's unit, from its reduced index. -/
def unitScale (head : TyHead) : MetaM (Expr × Nat) := do
  let some unit := head.indices.getLast? | throwError "a quantity has a unit"
  let args := unit.getAppArgs
  unless unit.isAppOfArity ``Millipede.Measure.mk 3 do
    throwError "the unit of {head.shown} does not reduce to a `Measure` as every module sees it; \
      a unit's value is exposed, as an `abbrev` is, so that every module converts alike"
  match args[2]!.nat? <|> args[2]!.rawNatLit? with
  | some n =>
    return (args[1]!, n)
  | none =>
    throwError "the scale of the unit of {head.shown} must be known before the program runs"

/-- Refuse two quantities of different units. -/
def sameUnit (stx : Syntax) (a b : TyHead) (what : String) : MetaM Unit := do
  unless a == b do
    throwErrorAt stx "{what} a quantity in {a.shown} and one in {b.shown}, whose units differ; \
      convert one with `Q.conv`"

/-- Check a binary arithmetic operation on operands of which one at least is a quantity, or give
`none` when neither is. -/
def quantArith? (stx : Syntax) (op : BinOp) (a b : Ex) : MetaM (Option Ex) := do
  match quantity? a.ty, quantity? b.ty with
  | none, none =>
    return none
  | some u, some v =>
    if op == .add || op == .sub || op == .addW || op == .subW || op == .mod then
      sameUnit stx u v "this combines"
      return some (quantMk a.ty (.bin op .u64 (quantVal a) (quantVal b)))
    if op == .div then
      sameUnit stx u v "this divides"
      return some (.bin .div .u64 (quantVal a) (quantVal b))
    if op == .mul || op == .mulW then
      throwErrorAt stx "the product of two quantities has no unit, because Millipede has no \
        algebra of dimensions; multiply a quantity by a plain number"
    throwErrorAt stx "this operation does not apply to quantities; apply it to `.val`"
  | some _, none =>
    unless b.ty == .u64 do
      throwErrorAt stx "a quantity is scaled by a `UInt64`"
    unless op == .mul || op == .mulW || op == .div do
      throwErrorAt stx "this combines a quantity in {a.ty.display} with a plain number; give the \
        number a unit with `⟨n⟩`"
    return some (quantMk a.ty (.bin op .u64 (quantVal a) b))
  | none, some _ =>
    unless a.ty == .u64 do
      throwErrorAt stx "a quantity is scaled by a `UInt64`"
    unless op == .mul || op == .mulW do
      throwErrorAt stx "this combines a plain number with a quantity in {b.ty.display}; give the \
        number a unit with `⟨n⟩`"
    return some (quantMk b.ty (.bin op .u64 a (quantVal b)))

/-- Check a comparison of operands of which one at least is a quantity, or give `none` when
neither is. -/
def quantCompare? (stx : Syntax) (op : BinOp) (a b : Ex) : MetaM (Option Ex) := do
  match quantity? a.ty, quantity? b.ty with
  | none, none =>
    return none
  | some u, some v =>
    sameUnit stx u v "this compares"
    return some (.bin op .u64 (quantVal a) (quantVal b))
  | _, _ =>
    throwErrorAt stx "a quantity is compared only with a quantity of its unit"

/-- `Q.conv` of the quantity `e` into the quantity type `target`: the word times the exact factor
from a coarse unit to a fine one, or divided by it from a fine unit to a coarse one. Units of
different dimensions, or whose scales do not divide one another, are refused. -/
def quantConv (stx : Syntax) (target : MTy) (e : Ex) : MetaM Ex := do
  let some to := quantity? target
    | throwErrorAt stx "`Q.conv` gives a quantity, but {target.display} is expected"
  let some src := quantity? e.ty
    | throwErrorAt stx "`Q.conv` converts a quantity, but this has type {e.ty.display}"
  let (fromDim, fromScale) ← unitScale src
  let (toDim, toScale) ← unitScale to
  unless fromDim == toDim do
    throwErrorAt stx "{src.shown} and {to.shown} measure different dimensions, so no factor \
      converts one into the other"
  if 2 ^ 64 ≤ fromScale / toScale || 2 ^ 64 ≤ toScale / fromScale then
    throwErrorAt stx "the factor between {src.shown} and {to.shown} does not fit in a word"
  if toScale ≤ fromScale && fromScale % toScale == 0 then
    let factor := fromScale / toScale
    return if factor == 1 then quantMk target (quantVal e)
      else quantMk target (.bin .mul .u64 (quantVal e) (.lit .u64 factor))
  if fromScale ≤ toScale && toScale % fromScale == 0 then
    return quantMk target (.bin .div .u64 (quantVal e) (.lit .u64 (toScale / fromScale)))
  throwErrorAt stx "no whole factor converts {src.shown} into {to.shown}"

end Millipede.Meta
