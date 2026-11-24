module

public import Lean

@[expose] public section

/-!
# Site names of generic instances

A call in Core carries the name of its callee, and a program's table of named functions maps each
name to one body. An instance of a generic definition is the definition applied to arguments, and
two instances have different bodies, so the name of a call of an instance carries the instance's
arguments. The name of `g` at the arguments `a₁ … aₖ` is `g$k₁$…$kₖ`, where each key `kᵢ` is
computed from `aᵢ` alone and a proof argument has no key. A natural number's key is its decimal
numeral, a constant's key is its name, and any other closed argument's key is a hash of its term,
so an instance has the same name in every module and every program.

Inside a generic definition the arguments of a call may mention the definition's own variables.
The name is then the term `instName "g" [k₁, …]`, in which a natural number's key is the term
`natKey a`, so the name is computed when the definition is applied to its arguments. An argument
of another type has no key there, which is written `_`, and two instances that differ only in such
an argument share a name; the table then leaves that name out and the frontend lowers its
instances at each call site.
-/

namespace Millipede

/-- The decimal digits of `n` before `ds`, by a recursion on `fuel` that the kernel unfolds. -/
def natKeyDigits : Nat → Nat → List Char → List Char
  | 0, _, ds => ds
  | fuel + 1, n, ds =>
    let ds := Char.ofNat (48 + n % 10) :: ds
    if n / 10 = 0 then ds else natKeyDigits fuel (n / 10) ds

/-- The decimal numeral of `n`. Unlike `Nat.repr`, whose body a module does not export, a proof
in a module that imports this one can evaluate it. -/
def natKey (n : Nat) : String := String.ofList (natKeyDigits (n + 1) n [])

/-- The site name of the instance of `b` whose arguments have the keys `ks`. -/
def instName (b : String) (ks : List String) : String := ks.foldl (fun s k => s ++ "$" ++ k) b

/-- The name of the definition that a site name or a function of a program's table comes from,
which is the part before the first `$` or `#`. -/
def siteBase (n : String) : String := String.ofList (n.toList.takeWhile fun c => c != '$' && c != '#')

namespace Meta

open Lean Meta

/-- The term with its metadata removed, so that its hash depends only on its structure. -/
private partial def stripMData (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (stripMData b)
    | _ => none

/-- The kernel's weak head normal form of a closed term, or the term itself when the kernel
fails. -/
def kWhnf (e : Expr) : MetaM Expr := do
  match Kernel.whnf (← getEnv) {} e with
  | .ok v => pure v
  | .error _ => pure e

/-- The key of a closed argument: the numeral of a natural number, the name of a constant, or a
hash of the term. -/
def closedKey (a : Expr) : MetaM String := do
  let a ← instantiateMVars a
  if (← whnfR (← inferType a)).isConstOf ``Nat then
    if let .lit (.natVal n) ← kWhnf a then
      return toString n
  match stripMData a with
  | .const c _ => return c.toString
  | a' => return "h" ++ String.ofList (Nat.toDigits 16 (hash a').toNat)

/-- The site name of a call of `declName` at the generic arguments `args`: a string literal when
every argument is closed, and otherwise the term `instName` that computes it. -/
def siteNameExpr (declName : Name) (args : Array Expr) : MetaM Expr := do
  let base := declName.toString
  let mut keys : Array Expr := #[]
  let mut lits : Array String := #[]
  let mut closed := true
  for a in args do
    let ty ← instantiateMVars (← inferType a)
    if ← isProp ty then continue
    let a ← instantiateMVars a
    if !a.hasFVar && !a.hasMVar then
      let k ← closedKey a
      lits := lits.push k
      keys := keys.push (mkStrLit k)
    else
      closed := false
      lits := lits.push "_"
      keys := keys.push <| if (← whnfR ty).isConstOf ``Nat then
        mkApp (mkConst ``natKey) a else mkStrLit "_"
  if closed then return mkStrLit (instName base lits.toList)
  let lst ← mkListLit (mkConst ``String) keys.toList
  return mkApp2 (mkConst ``instName) (mkStrLit base) lst

/-- The elements of a list literal. -/
private partial def listElems? (e : Expr) : Option (List Expr) :=
  if e.isAppOfArity ``List.cons 3 then (e.appFn!.appArg! :: ·) <$> listElems? e.appArg!
  else if e.isAppOfArity ``List.nil 1 then some [] else none

/-- The string that a closed site name stands for, or `none` for a term of another form or one
that mentions a variable. -/
def siteNameStr? (e : Expr) : MetaM (Option String) := do
  match e with
  | .lit (.strVal s) => return some s
  | .mdata _ b => siteNameStr? b
  | _ =>
    unless e.isAppOfArity ``instName 2 && !e.hasFVar && !e.hasMVar do return none
    let .lit (.strVal b) := e.appFn!.appArg!.consumeMData | return none
    let some ks := listElems? e.appArg! | return none
    let mut out : Array String := #[]
    for k in ks do
      match k.consumeMData with
      | .lit (.strVal s) => out := out.push s
      | k =>
        unless k.isAppOfArity ``natKey 1 do return none
        let .lit (.natVal n) ← kWhnf k.appArg! | return none
        out := out.push (toString n)
    return some (instName b out.toList)

/-- The string of a site name for messages and for looking up a function by name: the string it
stands for when it is closed, and otherwise the callee's name followed by `$…`. -/
def siteNameShow (e : Expr) : MetaM String := do
  if let some s ← siteNameStr? e then return s
  if e.isAppOfArity ``instName 2 then
    if let .lit (.strVal b) := e.appFn!.appArg!.consumeMData then return b ++ "$…"
  throwError "internal error: not a site name{indentExpr e}"

end Meta

end Millipede
