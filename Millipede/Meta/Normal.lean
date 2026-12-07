module

public import Millipede.Meta.Check
public import Millipede.Meta.Loop
public import Millipede.Meta.Effect
public meta import Millipede.Meta.Check

/-!
# The normal form of a body

`nfBody` writes the normal form of a typed body as Lean `do` notation in the `Option` monad, which
Lean then elaborates into the function `f`. Each partial operation becomes the checked operation
of `Millipede.Op`, which returns `none` when its obligation fails, and every other construct keeps
its Lean meaning, so `break`, `continue`, `return` and `let mut` are translated by Lean's own `do`
elaborator. A loop runs over a `Millipede.Range`, whose list of counter values the kernel can
evaluate.

A loop is `Millipede.Loop.run` over the loop's carried state, the variables declared outside the
loop that its body assigns, in the order they are declared. The body is a function of the counter
and the carried state into a `Loop.Step`, so `break`, `continue` and `return` inside it end the
iteration with a step, and after the loop the carried variables take their final values.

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
  | _ =>
    match ← sizeParamName? n with
    | some name => `(($(mkIdent name) : $(← scalarTerm s)))
    | none => `(($(quote n) : $(← scalarTerm s)))

/-- The checked operation of `Millipede.Op` for a binary operation, if it is partial. -/
def partialOp? : BinOp → Option Name
  | .add => some ``Millipede.Op.add
  | .sub => some ``Millipede.Op.sub
  | .mul => some ``Millipede.Op.mul
  | .div => some ``Millipede.Op.div
  | .mod => some ``Millipede.Op.mod
  | _ => none

/-- Whether the function `fn` calls an extern, directly or through a callee, so that a call of it
changes the world. -/
def isEffectful (fn : Name) : MetaM Bool :=
  return (findFn? (← getEnv) fn).any (·.effectful)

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
    | .window _ => return .act (← nfWindow ts[0]! ts[1]!)
    | .pair .. => return { term := ← `(($(ts[0]!), $(ts[1]!))), action }
    | .struct head _ =>
      -- a value with ghost data is built by its checked constructor, at the type's indices
      if let some t ← ghostBuild? head.decl ts then
        return .act (← `((← ($t:term : Option $(← ty.lean)))))
      return { term := ← `(($(mkCIdent (head.decl ++ `mk)) $ts*)), action }
    | _ => throwError "no normal form for a value of type {ty.display}"
  | .call fn _ _ args _ => do
    if ← isEffectful fn then
      throwError "a call of `{fn}`, which calls an extern, is a statement of its own: write \
        `let x := {fn} …`"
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
  | .ctor ty _ ctor payload => do
    let hasField := match ty with
      | .enum _ ctors => ctors.any fun (c, p) => c == ctor && p.isSome
      | _ => true
    if !hasField then return .pure (mkCIdent ctor)
    -- a constructor of several fields takes them one by one
    if let .mk pty args := payload then
      if (ctorFields? ctor pty).isSome then
        let args ← args.mapM nfExp
        let ts := args.map (·.term) |>.toArray
        return { term := ← `(($(mkCIdent ctor) $ts*)), action := args.any (·.action) }
    let p ← nfExp payload
    return { p with term := ← `(($(mkCIdent ctor) $p.term)) }
  | .borrow _ p => do
    -- a cursor's window is lent at the type of the callee's window
    if p.ty matches .window _ then
      let w ← nfRead p
      return .act (← nfWindow (← `(($w.term).lo)) (← `(($w.term).hi)))
    nfRead p
  | .proj e _ fname _ => do
    let a ← nfExp e
    return { a with term := ← `(($a.term).$(mkIdent fname):ident) }
  | .replace .. => throwError "`replace` is the right side of a `let`"
  | .slice _ p lo hi => do
    let b ← nfRead p
    return .act (← nfSlice p.ty b.term (← nfExp lo).term (← nfExp hi).term)
  | .len p => do
    let b ← nfRead p
    return { b with term := ← nfLen p.ty b.term }
  | .elem e i _ => do
    return .act (← `((← Millipede.Op.sidx $((← nfExp e).term) $((← nfExp i).term))))

/-- The normal form of reading a place. -/
partial def nfRead : Pl → MetaM NfTerm
  | .var _ name _ => return .pure (mkIdent name)
  | .field base _ fname _ => do
    let b ← nfRead base
    return { b with term := ← `(($b.term).$(mkIdent fname):ident) }
  | .index base i _ => do
    let b ← nfRead base
    let i ← nfExp i
    let op := nfIndexOp base.ty
    return .act (← `((← $op:ident $b.term $i.term)))
  | .deref base _ => nfRead base

end

/-- The normal form of assigning `v` to a place: the name of the place's root variable and the
root's new value. -/
partial def nfUpdate (p : Pl) (v : Term) : MetaM (Name × Term) := do
  match p with
  | .var _ name _ => return (name, v)
  | .field base _ fname _ =>
    let b ← nfRead base
    -- a field that a ghost field mentions is assigned by building the value again
    match ← ghostUpdate? base.ty fname b.term v with
    | some t => nfUpdate base (← `((← $t:term)))
    | none => nfUpdate base (← `({ $b.term with $(mkIdent fname):ident := $v }))
  | .index base i _ =>
    let b ← nfRead base
    let i ← nfExp i
    nfUpdate base (← `((← Millipede.Op.set $b.term $i.term $v)))
  | .deref base _ => nfUpdate base v

/-- The statements of a `do` sequence built by `mkDoSeq`. -/
def doElemsOf (seq : TSyntax ``Lean.Parser.Term.doSeq) : Array (TSyntax `doElem) :=
  seq.raw[0].getArgs.map fun item => ⟨item[0]⟩

/-- A `do` sequence of statements. -/
def mkDoSeq (elems : Array (TSyntax `doElem)) : MetaM (TSyntax ``Lean.Parser.Term.doSeq) := do
  let items ← elems.mapM fun e => `(Lean.Parser.Term.doSeqItem| $e:doElem)
  `(Lean.Parser.Term.doSeq| $items*)

/-- The components of a function's result `t` when it has `finals` final values of `&mut`
parameters: `t` itself without any, else its result and each final value, from the right-nested
pairs `(r, f₁, …, fₖ)`. -/
def tupleParts (t : Term) (finals : Nat) : MetaM (Array Term) := do
  if finals == 0 then return #[t]
  let mut parts := #[← `(($t).1)]
  let mut rest ← `(($t).2)
  for _ in [1:finals] do
    parts := parts.push (← `(($rest).1))
    rest ← `(($rest).2)
  return parts.push rest

/-- The tuple `(v, f₁, …, fₖ)` of a value and the final values of the `&mut` parameters. -/
def mkTuple (v : Term) (finals : Array Ident) : MetaM Term := do
  if finals.isEmpty then return v
  let fs : Array Term := finals.map fun f => ⟨f.raw⟩
  `(($v, $fs,*))

/-- The number of `&mut` parameters of a signature, which give back final values. -/
def exclusiveCount (sig : Sig) : Nat :=
  sig.params.countP fun | .ref true _ | .slice true _ => true | _ => false

/-- Where a block's statements are: whether the block is in tail position, so that its value is
the function's, the `&mut` parameters, whose final values the function gives back with its
result, and the innermost loop around the block. -/
structure NfCtx where
  /-- the `&mut` parameters, in order -/
  finals : Array Ident
  /-- whether the block's value is the function's result -/
  tail : Bool
  /-- the Lean type of the function's result -/
  result : Term
  /-- the carried variables of the innermost loop around the block, if there is one -/
  loop? : Option (Array Ident) := none
  /-- for the normal form of an effectful function, the variables that hold the context of the
  run and the world -/
  effect? : Option (Ident × Ident) := none

mutual
/-- The functions an expression calls. -/
partial def Ex.callees : Ex → List Name
  | .call fn _ _ args _ => fn :: args.flatMap Ex.callees
  | .bin _ _ a b | .checked _ _ a b | .and a b | .or a b => a.callees ++ b.callees
  | .un _ _ _ a | .minLit a _ _ => a.callees
  | .read p => p.callees
  | .mk _ args => args.flatMap Ex.callees
  | .ite c a b _ => c.callees ++ a.callees ++ b.callees
  | .ctor _ _ _ payload => payload.callees
  | .borrow _ p => p.callees
  | .proj e .. => e.callees
  | .replace p e => p.callees ++ e.callees
  | .slice _ p lo hi => p.callees ++ lo.callees ++ hi.callees
  | .len p => p.callees
  | .elem e i _ => e.callees ++ i.callees
  | _ => []

/-- The functions the indices of a place call. -/
partial def Pl.callees : Pl → List Name
  | .var .. => []
  | .field base .. => base.callees
  | .index base i _ => base.callees ++ i.callees
  | .deref base _ => base.callees
end

/-- The functions a block calls. -/
partial def blockCallees (b : List St) : List Name :=
  b.flatMap fun
    | .letDecl _ _ _ _ e | .expr e | .ret e => e.callees
    | .assign p e => p.callees ++ e.callees
    | .ite c t e => c.callees ++ blockCallees t ++ blockCallees e
    | .loop _ _ _ lo hi _ body => lo.callees ++ hi.callees ++ blockCallees body
    | .matchEnum scrut arms => scrut.callees ++ arms.flatMap fun | .mk _ _ _ _ b => blockCallees b
    | .switch scrut cases dflt =>
      scrut.callees ++ cases.flatMap (blockCallees ·.2) ++ blockCallees dflt
    | _ => []

/-- The roots of the places an expression lends with `&mut`, which a call may assign. -/
partial def Ex.lent : Ex → List (Name × Nat)
  | .borrow true p | .slice true p .. => [p.root]
  | .call _ _ _ args _ | .mk _ args => args.flatMap Ex.lent
  | .bin _ _ a b | .checked _ _ a b | .and a b | .or a b => a.lent ++ b.lent
  | .un _ _ _ a | .minLit a _ _ | .ctor _ _ _ a | .proj a .. => a.lent
  | .replace p e => p.root :: e.lent
  | .ite c a b _ => c.lent ++ a.lent ++ b.lent
  | _ => []

/-- The roots of the places a block assigns or lends with `&mut`, and the ids of the variables it
declares, its own and those of the blocks inside it. -/
partial def blockWrites (b : List St) : List (Name × Nat) × List Nat :=
  b.foldl (init := ([], [])) fun (w, d) st =>
    let (w', d') : List (Name × Nat) × List Nat := match st with
      | .letDecl id _ _ _ rhs => (rhs.lent, [id])
      | .assign p rhs => (p.root :: rhs.lent, [])
      | .ite c t e =>
        let (wt, dt) := blockWrites t
        let (we, de) := blockWrites e
        (c.lent ++ wt ++ we, dt ++ de)
      | .loop id _ _ lo hi _ body =>
        let (wb, db) := blockWrites body
        (lo.lent ++ hi.lent ++ wb, id :: db)
      | .ret e | .expr e => (e.lent, [])
      | .matchEnum scrut arms =>
        arms.foldl (init := (scrut.lent, [])) fun (w, d) (.mk _ id _ _ body) =>
          let (wb, db) := blockWrites body
          (w ++ wb, d ++ id :: db)
      | .switch scrut cases dflt =>
        (cases.map (·.2) ++ [dflt]).foldl (init := (scrut.lent, [])) fun (w, d) body =>
          let (wb, db) := blockWrites body
          (w ++ wb, d ++ db)
      | .brk | .cont | .require .. => ([], [])
    (w ++ w', d ++ d')

/-- The carried variables of a loop with body `body`: the variables declared outside the loop that
the body assigns or lends with `&mut`, in the order of their unique ids, which is the order they
are declared in. The proof of `f.denote_eq` finds the same variables in the Core term, in the
order of their de Bruijn levels, which is the same order. -/
def loopCarried (body : List St) : Array Ident :=
  let (writes, declared) := blockWrites body
  let outside := writes.filter fun (_, id) => !declared.contains id
  let sorted := outside.toArray.qsort (fun a b => a.2 < b.2)
  let unique := sorted.foldl (init := #[]) fun (acc : Array (Name × Nat)) w =>
    if acc.any (·.2 == w.2) then acc else acc.push w
  unique.map fun (name, _) => mkIdent name

/-- The carried state of a loop as one term: `()`, the variable, or the tuple of the variables. -/
def carriedTuple (carried : Array Ident) : MetaM Term := do
  match carried.toList with
  | [] => `(())
  | [x] => pure x
  | _ => mkTuple carried[0]! carried[1:].toArray

/-- The statements that give the carried variables the values of a carried state `s`, declaring
them with `let mut` when `declare` holds. -/
def restoreCarried (carried : Array Ident) (s : Term) (declare : Bool) :
    MetaM (Array (TSyntax `doElem)) := do
  if carried.isEmpty then return #[]
  let parts ← tupleParts s (carried.size - 1)
  (carried.zip parts).mapM fun (x, v) =>
    if declare then `(doElem| let mut $x:ident := $v) else `(doElem| $x:ident := $v)

/-- The fields an arm reads out of its payload `id` of several fields, by position, with the
names they are bound to, and the arm's block after those reads. -/
def payloadReads (id : Nat) : List St → List (Nat × Name) × List St
  | st@(.letDecl _ x _ _ (.read (.field (.var pid ..) k ..))) :: rest =>
    if pid == id then
      let (named, body) := payloadReads id rest
      ((k, x) :: named, body)
    else ([], st :: rest)
  | body => ([], body)

mutual

/-- The normal form of a block, as the elements of a `do` sequence. A block in tail position
gives back its value together with the final values of the `&mut` parameters. -/
partial def nfBlock (ctx : NfCtx) (b : List St) : MetaM (Array (TSyntax `doElem)) := do
  let mut out := #[]
  let n := b.length
  for (st, k) in b.zipIdx do
    out := out ++ (← nfStmt { ctx with tail := ctx.tail && k + 1 == n } st)
  let needsUnit : Bool := match b.getLast? with
    | none => true
    | some (.letDecl ..) | some (.assign ..) | some (.loop ..) => true
    | some (.expr _) => false
    | _ => false
  if needsUnit then
    out := out.push (← `(doElem| pure $(← mkTuple (← `(())) (if ctx.tail then ctx.finals else #[]))))
  return out

/-- The normal form of a call whose `&mut` arguments get the callee's final values back, binding
its result to `x` when there is one. A call whose callee has no `&mut` parameter is an ordinary
expression. -/
partial def nfCallStmt (ctx : NfCtx) (x? : Option (Name × MTy × Bool)) (fn : Name) (sig : Sig)
    (args : List Ex) : MetaM (Array (TSyntax `doElem)) := do
  let argTerms ← args.toArray.mapM fun a => do pure (← nfExp a).term
  let r := mkIdent `__mp_call
  let fId := mkCIdent fn
  let call ← `(doElem| let $r:ident ← $fId:ident $argTerms*)
  return #[call] ++ (← nfCallResult ctx x? args r (exclusiveCount sig))

/-- What follows a call that gave back `r`, the result paired with the final values of the
callee's `k` `&mut` parameters: the final values written back to the places borrowed with `&mut`,
and the result bound to `x`, or given back in tail position. -/
partial def nfCallResult (ctx : NfCtx) (x? : Option (Name × MTy × Bool)) (args : List Ex)
    (r : Term) (k : Nat) : MetaM (Array (TSyntax `doElem)) := do
  let parts ← tupleParts r k
  let mut out := #[]
  let mut j := 1
  for a in args do
    -- an exclusive slice is spliced back into what it was cut from, and a cursor's window is
    -- rebuilt at the type of the caller's
    let written? ← match a with
      | .borrow true p =>
        if p.ty matches .window _ then
          pure (some (p, ← nfWindow (← `(($(parts[j]!)).lo)) (← `(($(parts[j]!)).hi))))
        else pure (some (p, parts[j]!))
      | .slice true p lo hi => do
        let b ← nfRead p
        let spliced ← `((← Millipede.Op.splice $b.term $((← nfExp lo).term) $((← nfExp hi).term)
          $(parts[j]!)))
        pure (some (p, spliced))
      | _ => pure none
    if let some (p, final) := written? then
      let (root, v) ← nfUpdate p final
      out := out.push (← `(doElem| $(mkIdent root):ident := $v))
      j := j + 1
  match x? with
  | some (x, ty, mutable) =>
    let t ← ty.lean
    out := out.push (← if mutable then `(doElem| let mut $(mkIdent x):ident : $t := $(parts[0]!))
      else `(doElem| let $(mkIdent x):ident : $t := $(parts[0]!)))
  | none =>
    if ctx.tail then
      out := out.push (← `(doElem| pure $(← mkTuple parts[0]! ctx.finals)))
  return out

/-- The normal form of a call of an extern or of an effectful function `fn`, in the normal form
of an effectful function: `Effect.call` against the run's context and the world, which reads what
the call gives back as Lean values, then the new world, and then what follows any call. -/
partial def nfEffectCall (ctx : NfCtx) (x? : Option (Name × MTy × Bool)) (fn : Name)
    (callee : Callee) (args : List Ex) : MetaM (Array (TSyntax `doElem)) := do
  let some (c, w) := ctx.effect?
    | throwError "a call of `{fn}`, which calls an extern, has no normal form here"
  let some decl := findFn? (← getEnv) fn | throwError "`{fn}` is not a Millipede function"
  let vals ← args.toArray.mapM fun a => do `(Millipede.Data.toVal $((← nfExp a).term))
  -- what the callee gives back: its result and the final values of its `&mut` parameters
  let finals := (finalsOf decl.params).map (·.2)
  let tys ← (decl.result :: finals).toArray.mapM (·.lean)
  let resTy ← tys.pop.foldrM (init := tys.back!) fun t acc => `($t × $acc)
  let b := mkIdent `__mp_b
  let parts ← tupleParts b finals.length
  let finalVals ← parts[1:].toArray.mapM fun t => `(Millipede.Data.toVal $t)
  let enc ← `(fun ($b : $resTy) => (Millipede.Data.toVal $(parts[0]!), [$finalVals,*]))
  let calleeTerm ← match callee with
    | .fn sym => `(Millipede.Core.Callee.fn $(quote sym))
    | .externC sym => `(Millipede.Core.Callee.externC $(quote sym))
    | .syscall n => `(Millipede.Core.Callee.syscall $(quote n))
  let r := mkIdent `__mp_call
  let sigId := mkCIdent (fn ++ `sig)
  let valList ← `([$vals,*])
  let callTerm ← `(Millipede.Effect.call $c $calleeTerm $sigId $valList $w $enc)
  let call ← `(doElem| let $r:ident ← $callTerm:term)
  let world ← `(doElem| $w:ident := ($r).2)
  return #[call, world] ++ (← nfCallResult ctx x? args (← `(($r).1)) finals.length)

/-- The normal form of one statement. -/
partial def nfStmt (ctx : NfCtx) : St → MetaM (Array (TSyntax `doElem))
  | .letDecl _ name ty mutable (.call fn callee sig args _) => do
    if ← isEffectful fn then return ← nfEffectCall ctx (some (name, ty, mutable)) fn callee args
    if exclusiveCount sig > 0 then nfCallStmt ctx (some (name, ty, mutable)) fn sig args
    else nfLet name ty mutable (.call fn (.fn "") sig args ty)
  | .letDecl _ name ty _ (.replace p rhs) => do
    -- the old value, then the place's root with the new one
    let old ← nfRead p
    let (root, v) ← nfUpdate p (← nfExp rhs).term
    return #[← `(doElem| let $(mkIdent name):ident : $(← ty.lean) := $old.term),
      ← `(doElem| $(mkIdent root):ident := $v)]
  | .letDecl _ name ty mutable rhs => nfLet name ty mutable rhs
  | .require pre args => do
    -- an obligation the normal form tests, classically when it is not decidable
    let args ← args.toArray.mapM fun a => do pure (← nfExp a).term
    return #[← `(doElem| let _ ← Millipede.Op.ghost ($(mkCIdent pre) $args*) fun _ => pure ())]
  | .assign p rhs => do
    let r ← nfExp rhs
    let (root, v) ← nfUpdate p r.term
    return #[← `(doElem| $(mkIdent root):ident := $v)]
  | .ite c t e => do
    let c ← nfExp c
    let t ← mkDoSeq (← nfBlock ctx t)
    if e.isEmpty && !ctx.tail then
      return #[← `(doElem| if $c.term then $t)]
    let e ← mkDoSeq (← nfBlock ctx e)
    return #[← `(doElem| if $c.term then $t else $e)]
  | loop@(.loop ..) => nfLoop ctx loop
  | .brk => do
    let some carried := ctx.loop? | return #[← `(doElem| break)]
    return #[← `(doElem| return Millipede.Loop.Step.brk $(← carriedTuple carried))]
  | .cont => do
    let some carried := ctx.loop? | return #[← `(doElem| continue)]
    return #[← `(doElem| return Millipede.Loop.Step.next $(← carriedTuple carried))]
  | .ret e => do
    let r ← nfExp e
    if let some carried := ctx.loop? then
      return #[← `(doElem| return Millipede.Loop.Step.ret $r.term $(← carriedTuple carried))]
    return #[← `(doElem| return $(← mkTuple r.term ctx.finals))]
  | .expr (.call fn callee sig args _) => do
    if ← isEffectful fn then return ← nfEffectCall ctx none fn callee args
    if exclusiveCount sig > 0 then return ← nfCallStmt ctx none fn sig args
    let args ← args.mapM nfExp
    let ts := args.map (·.term) |>.toArray
    if ctx.tail && !ctx.finals.isEmpty then
      let r := mkIdent `__mp_call
      return #[← `(doElem| let $r:ident ← $(mkCIdent fn):ident $ts*),
        ← `(doElem| pure $(← mkTuple r ctx.finals))]
    return #[← `(doElem| $(mkCIdent fn):ident $ts*)]
  | .expr e => do
    let r ← nfExp e
    let v ← if ctx.tail then mkTuple r.term ctx.finals else pure r.term
    return #[← `(doElem| pure $v)]
  | .matchEnum scrut arms => do
    let sc ← nfExp scrut
    let pats ← arms.toArray.mapM fun
      | .mk ctor id name? payloadTy body => do
        let hasField := match scrut.ty with
          | .enum _ ctors => ctors.any fun (c, p) => c == ctor && p.isSome
          | _ => true
        if !hasField then return (← `($(mkCIdent ctor):ident))
        -- a payload of several fields binds each field the arm's first `let`s read out of it
        if let some fields := ctorFields? ctor payloadTy then
          let named := (payloadReads id body).1
          let xs ← (List.range fields.length).toArray.mapM fun k =>
            match named.lookup k with
            | some x => pure (⟨(mkIdent x).raw⟩ : Term)
            | none => `(_)
          return ← `($(mkCIdent ctor):ident $xs*)
        let x : Term ← match name? with
          | some x => pure (mkIdent x)
          | none => `(_)
        `($(mkCIdent ctor):ident $x)
    let rhss ← arms.toArray.mapM fun
      | .mk ctor id _ payloadTy body => do
        let body := if (ctorFields? ctor payloadTy).isSome then (payloadReads id body).2 else body
        mkDoSeq (← nfBlock ctx body)
    return #[← `(doElem| match $sc.term:term with $[| $pats => $rhss]*)]
  | .switch scrut cases dflt => do
    let sc ← nfExp scrut
    let s := mkIdent `__mp_switch
    let s0 ← match scrut.ty with
      | .scalar sc => pure sc
      | _ => throwError "a switch is on a scalar"
    let dfltSeq ← mkDoSeq (← nfBlock ctx dflt)
    let chain ← cases.foldrM (init := dfltSeq) fun (v, body) acc => do
      let lit ← litTerm s0 v
      let b ← mkDoSeq (← nfBlock ctx body)
      mkDoSeq #[← `(doElem| if $s:ident == $lit then $b else $acc)]
    return #[← `(doElem| let $s:ident := $sc.term)] ++ (doElemsOf chain)

/-- The normal form of a loop `for name in lo...<hi`: a `Loop.run` over the carried state, whose
body is a function of the counter and the carried state, then the carried variables' final values,
and the function's return when the loop returned. A bound `min e n` is read once, before the loop,
which runs up to `n` and leaves when the counter reaches `e`, as the Core loop does. -/
partial def nfLoop (ctx : NfCtx) (loop : St) : MetaM (Array (TSyntax `doElem)) := do
  let .loop _ name s lo hi limit body := loop | throwError "not a loop"
  let ty ← scalarTerm s
  -- a loop that calls the world carries the world too, last
  let effects ← (blockCallees body).anyM isEffectful
  let carried := match ctx.effect? with
    | some (_, w) => if effects then (loopCarried body).push w else loopCarried body
    | none => loopCarried body
  let tuple ← carriedTuple carried
  let counter := mkIdent name
  let state := mkIdent `__mp_s
  let bound := mkIdent `__mp_bound
  let lo ← nfExp lo
  -- a bound `min e n` is read before the loop, which leaves when the counter reaches it
  let (pre, hiTerm, guard) ← match hi with
    | .minLit e _ n => do
      let e ← nfExp e
      let leave ← `(doElem| return Millipede.Loop.Step.brk $tuple)
      pure (#[← `(doElem| let $bound:ident : $ty := $e.term)], ← litTerm s n,
        #[← `(doElem| if $bound:ident ≤ $counter:ident then $leave:doElem)])
    | _ => pure (#[], (← nfExp hi).term, #[])
  let inner ← nfBlock { ctx with tail := false, loop? := some carried } body
  -- the block's closing `pure ()`, if it has one, gives way to the step that goes on
  let (inner, next) ← match body.getLast? with
    | some .brk | some .cont | some (.ret _) => pure (inner, #[])
    | some (.expr _) | some (.ite ..) | some (.matchEnum ..) | some (.switch ..) =>
      pure (inner, #[← `(doElem| pure (Millipede.Loop.Step.next $tuple))])
    | _ => pure (inner.pop, #[← `(doElem| pure (Millipede.Loop.Step.next $tuple))])
  let bodySeq ← mkDoSeq ((← restoreCarried carried state true) ++ guard ++ inner ++ next)
  let r := mkIdent `__mp_loop
  -- a loop without `return` returns nothing
  let resultTy ← if hasReturn body then pure ctx.result else `(Empty)
  let loTerm := lo.term
  -- a size parameter's placeholder is the parameter's variable
  let limitTerm (n : Nat) : MetaM Term := do
    match ← sizeParamName? n with
    | some name => pure (mkIdent name)
    | none => pure (quote n)
  let lam ← `(fun ($counter : $ty) $state:ident => do $bodySeq)
  let runTerm ← `(@Millipede.Loop.run $ty $resultTy _ _ (Millipede.Range.mk $loTerm $hiTerm)
      $(← limitTerm limit) $tuple $lam)
  let run ← `(doElem| let $r:ident ← $runTerm:term)
  let after ← restoreCarried carried (← `($r:ident.2)) false
  -- a `return` inside the loop returns from the function, or from the enclosing loop's iteration
  let ret ← if hasReturn body then
      let v := mkIdent `__mp_v
      let value ← match ctx.loop? with
        | some outer => `(Millipede.Loop.Step.ret $v $(← carriedTuple outer))
        | none => mkTuple v ctx.finals
      pure #[← `(doElem| if let some $v:ident := $r:ident.1 then return $value)]
    else pure #[]
  return pre ++ #[run] ++ after ++ ret

/-- The normal form of `let x := rhs`. -/
partial def nfLet (name : Name) (ty : MTy) (mutable : Bool) (rhs : Ex) :
    MetaM (Array (TSyntax `doElem)) := do
  let r ← nfExp rhs
  let t ← ty.lean
  if mutable then
    return #[← `(doElem| let mut $(mkIdent name):ident : $t := $r.term)]
  if name == `_unused then
    return #[← `(doElem| let _ : $t := $r.term)]
  return #[← `(doElem| let $(mkIdent name):ident : $t := $r.term)]

end

end Millipede.Meta
