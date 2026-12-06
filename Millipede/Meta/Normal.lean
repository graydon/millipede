module

public import Millipede.Meta.Check
public meta import Millipede.Meta.Check

/-!
# The normal form of a body

`nfBody` writes the normal form of a typed body as Lean `do` notation in the `Option` monad, which
Lean then elaborates into the function `f`. Each partial operation becomes the checked operation
of `Millipede.Op`, which returns `none` when its obligation fails, and every other construct keeps
its Lean meaning, so `break`, `continue`, `return` and `let mut` are translated by Lean's own `do`
elaborator. A loop runs over a `Millipede.Range`, whose list of counter values the kernel can
evaluate.

A partial operation inside an expression is written as a nested action `(← Op.add a b)`, which
Lean runs before the statement that contains it. The right operand of `&&` and `||` and the
branches of an `if` expression run only when they are chosen, so when one of them contains a
nested action the whole expression becomes a nested action over an `if`.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Term Meta
open Millipede.Core

/-- A term of the normal form and whether it contains a nested action `(← …)`. -/
structure NfTerm where
  /-- the term, valid inside a `do` element -/
  term : Term
  /-- whether the term contains a nested action -/
  action : Bool

/-- A term with no nested action. -/
def NfTerm.pure (t : Term) : NfTerm := { term := t, action := false }

/-- A term that is a nested action. -/
def NfTerm.act (t : Term) : NfTerm := { term := t, action := true }

/-- The Lean type of a scalar. -/
def scalarTerm (s : Core.Scalar) : MetaM Term := (MTy.scalar s).lean

/-- A numeral of a scalar type, with its type written so Lean does not default it to `Nat`. -/
def litTerm (s : Core.Scalar) (n : Nat) : MetaM Term := do
  match s with
  | .bool => if n == 0 then `(false) else `(true)
  | _ => `(($(quote n) : $(← scalarTerm s)))

/-- The checked operation of `Millipede.Op` for a binary operation, if it is partial. -/
def partialOp? : BinOp → Option Name
  | .add => some ``Millipede.Op.add
  | .sub => some ``Millipede.Op.sub
  | .mul => some ``Millipede.Op.mul
  | .div => some ``Millipede.Op.div
  | .mod => some ``Millipede.Op.mod
  | _ => none

mutual

/-- The normal form of an expression. -/
partial def nfExp : Ex → MetaM NfTerm
  | .var _ name _ => return .pure (mkIdent name)
  | .lit s n => return .pure (← litTerm s n)
  | .unit => return .pure (← `(()))
  | .bin op s a b => do
    let a ← nfExp a
    let b ← nfExp b
    let action := a.action || b.action
    let (a, b) := (a.term, b.term)
    if let some f := partialOp? op then
      let fId := mkCIdent f
      return .act (← `((← ($fId $a $b))))
    let width := quote (scalarWidth s)
    let t ← match op with
      | .addW => `($a + $b)
      | .subW => `($a - $b)
      | .mulW => `($a * $b)
      | .band => `($a &&& $b)
      | .bor => `($a ||| $b)
      | .bxor => `($a ^^^ $b)
      | .shl => `((← Millipede.Op.shl $width $a $b))
      | .shr => `((← Millipede.Op.shr $width $a $b))
      | .eq => `($a == $b)
      | .ne => `($a != $b)
      | .lt => `(decide ($a < $b))
      | .le => `(decide ($a ≤ $b))
      | _ => `($a)
    return { term := ← `(($t)), action := action || op == .shl || op == .shr }
  | .checked op _ a b => do
    let a ← nfExp a
    let b ← nfExp b
    let f := match op with
      | .add => ``Millipede.Op.addChecked
      | .sub => ``Millipede.Op.subChecked
      | .mul => ``Millipede.Op.mulChecked
    return { term := ← `(($(mkCIdent f) $a.term $b.term)), action := a.action || b.action }
  | .un op s _ a => do
    let a ← nfExp a
    let t := a.term
    match op, s with
    | .not, .bool => return { a with term := ← `((!$t)) }
    | .not, _ => return { a with term := ← `((~~~$t)) }
    | .toU64, .usize => return { a with term := ← `((Millipede.Op.usizeToU64 $t)) }
    | .toU64, _ => return { a with term := ← `((UInt8.toUInt64 $t)) }
    | .toU8, .usize => return .act (← `((← Millipede.Op.usizeToU8 $t)))
    | .toU8, _ => return .act (← `((← Millipede.Op.wordToU8 $t)))
    | .toUsize, .u8 => return { a with term := ← `((UInt8.toNat $t)) }
    | .toUsize, _ => return .act (← `((← Millipede.Op.wordToUsize $t)))
    | .toU8W, _ => return { a with term := ← `((UInt64.toUInt8 $t)) }
  | .and a b => do
    let a ← nfExp a
    let b ← nfExp b
    if b.action then
      return .act (← `((← if $a.term then (do pure $b.term) else pure false)))
    return { term := ← `(($a.term && $b.term)), action := a.action }
  | .or a b => do
    let a ← nfExp a
    let b ← nfExp b
    if b.action then
      return .act (← `((← if $a.term then pure true else (do pure $b.term))))
    return { term := ← `(($a.term || $b.term)), action := a.action }
  | .minLit a s n => do
    let a ← nfExp a
    return { a with term := ← `((min $a.term $(← litTerm s n)))  }
  | .read p => nfRead p
  | .mk ty args => do
    let args ← args.mapM nfExp
    let action := args.any (·.action)
    let ts := args.map (·.term) |>.toArray
    match ty with
    | .arr .. => return { term := ← `(#v[$ts,*]), action }
    | .pair .. => return { term := ← `(($(ts[0]!), $(ts[1]!))), action }
    | .struct decl _ => return { term := ← `(($(mkCIdent (decl ++ `mk)) $ts*)), action }
    | _ => throwError "no normal form for a value of type {ty.display}"
  | .call fn _ _ args _ => do
    let args ← args.mapM nfExp
    let ts := args.map (·.term) |>.toArray
    let fId := mkCIdent fn
    return .act (← `((← ($fId $ts*))))
  | .ite c a b _ => do
    let c ← nfExp c
    let a ← nfExp a
    let b ← nfExp b
    if a.action || b.action then
      return .act (← `((← if $c.term then (do pure $a.term) else (do pure $b.term))))
    return { term := ← `((if $c.term then $a.term else $b.term)), action := c.action }

/-- The normal form of reading a place. -/
partial def nfRead : Pl → MetaM NfTerm
  | .var _ name _ => return .pure (mkIdent name)
  | .field base _ fname _ => do
    let b ← nfRead base
    return { b with term := ← `(($b.term).$(mkIdent fname):ident) }
  | .index base i _ => do
    let b ← nfRead base
    let i ← nfExp i
    return .act (← `((← Millipede.Op.idx $b.term $i.term)))

end

/-- The normal form of assigning `v` to a place: the name of the place's root variable and the
root's new value. -/
partial def nfUpdate (p : Pl) (v : Term) : MetaM (Name × Term) := do
  match p with
  | .var _ name _ => return (name, v)
  | .field base _ fname _ =>
    let b ← nfRead base
    nfUpdate base (← `({ $b.term with $(mkIdent fname):ident := $v }))
  | .index base i _ =>
    let b ← nfRead base
    let i ← nfExp i
    nfUpdate base (← `((← Millipede.Op.set $b.term $i.term $v)))

/-- A `do` sequence of statements. -/
def mkDoSeq (elems : Array (TSyntax `doElem)) : MetaM (TSyntax ``Lean.Parser.Term.doSeq) := do
  let items ← elems.mapM fun e => `(Lean.Parser.Term.doSeqItem| $e:doElem)
  `(Lean.Parser.Term.doSeq| $items*)

mutual

/-- The normal form of a block whose value has type `valueTy`, as the elements of a `do`
sequence. -/
partial def nfBlock (b : List St) (valueTy : MTy) : MetaM (Array (TSyntax `doElem)) := do
  let mut out := #[]
  for st in b do
    out := out ++ (← nfStmt st)
  let needsUnit := match b.getLast? with
    | none => true
    | some (.letDecl ..) | some (.assign ..) | some (.loop ..) => true
    | some (.expr e) => e.ty == .unit && !(e matches .call ..)
    | _ => false
  if needsUnit && valueTy == .unit then
    out := out.push (← `(doElem| pure ()))
  return out

/-- The normal form of one statement. The last statement of a block that has a value gives it
with `pure`. -/
partial def nfStmt : St → MetaM (Array (TSyntax `doElem))
  | .letDecl _ name ty mutable rhs => do
    let r ← nfExp rhs
    let t ← ty.lean
    if mutable then
      return #[← `(doElem| let mut $(mkIdent name):ident : $t := $r.term)]
    if name == `_unused then
      return #[← `(doElem| let _ : $t := $r.term)]
    return #[← `(doElem| let $(mkIdent name):ident : $t := $r.term)]
  | .assign p rhs => do
    let r ← nfExp rhs
    let (root, v) ← nfUpdate p r.term
    return #[← `(doElem| $(mkIdent root):ident := $v)]
  | .ite c t e => do
    let c ← nfExp c
    let t ← mkDoSeq (← nfBlock t .unit)
    if e.isEmpty then
      return #[← `(doElem| if $c.term then $t)]
    let e ← mkDoSeq (← nfBlock e .unit)
    return #[← `(doElem| if $c.term then $t else $e)]
  | .loop _ name s lo hi _ body => do
    let lo ← nfExp lo
    let hi ← nfExp hi
    let ty ← scalarTerm s
    let body ← mkDoSeq (← nfBlock body .unit)
    return #[← `(doElem| for $(mkIdent name):ident in (Millipede.Range.mk ($lo.term : $ty) $hi.term) do
        $body)]
  | .brk => return #[← `(doElem| break)]
  | .cont => return #[← `(doElem| continue)]
  | .ret e => do
    let r ← nfExp e
    return #[← `(doElem| return $r.term)]
  | .expr (.call fn _ _ args _) => do
    let args ← args.mapM nfExp
    let ts := args.map (·.term) |>.toArray
    return #[← `(doElem| $(mkCIdent fn):ident $ts*)]
  | .expr e => do
    let r ← nfExp e
    return #[← `(doElem| pure $r.term)]

end

end Millipede.Meta
