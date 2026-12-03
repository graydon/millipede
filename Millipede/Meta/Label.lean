module

public import Lean
public import Millipede.Meta.Basic
public import Millipede.Meta.MpDef
public import Millipede.Flow.CT
public import Millipede.Flow.Modular
public import Millipede.Core.Sec
public import Millipede.Meta.Endorse
public meta import Millipede.Meta.Basic
public meta import Millipede.Meta.MpDef
public meta import Millipede.Flow.CT
public meta import Millipede.Flow.Modular
public meta import Millipede.Core.Sec
public meta import Millipede.Meta.Endorse

@[expose] public meta section

/-!
# The flow checker and `mp flow`

`mp flow f under pol (x : ℓ) … {r : f₁ := ℓ₁, …}` checks the `mp def` `f` against the flow judgment
of Millipede/Flow/Label.lean. Each parameter gets a label, and a parameter whose type is a
structure may instead get a label for each of its fields. The policy `pol : Flow.Policy L` labels
the externs and lists the endorsements, each of which must be declared with its reason by
`mp policy p := base endorse f from ℓ to ℓ' because "…"`. A parameter passed by `&mut` must hold,
when `f` returns, a value whose label is at most the one declared for it, and `returns ℓ` bounds
the result in the same way.

The checker walks the Core term `f.exp`, callees included, computes the label of every value and
builds a derivation of `Flows pol cap ⊥ Λ f.exp r`, which the kernel checks. It defines `f.flows`
and `f.flow_sound`, the instance of `Flows.sound`, whose statement lists the policy's endorsers by
name. The checker records which endorsements the derivation uses and in which functions' bodies, for
`#mp_endorsements` and `#mp_report`. With `constant_time b`, every test, `match`, loop condition,
index and divisor must have a label at most `b`, and `f.ct_sound` is the instance of `Flows.steps`.
When the term breaks a rule, the checker reports where the flow ends, its label and the sources of
the data that reached it. A loop's labels are found by iterating the loop's rule until they no
longer change.

`mp flow program p under pol …` checks the `init` and `step` of the program `p` with its root
labelled as declared, and defines `p.flow_sound`, the instance of `Program.flow_sound`.

`mp policy pol` puts a policy in force for the rest of the section, and from then on every `mp def`
is checked as it is defined, a generic one for every value of its variables. Its signature and the
types in it give the labels: a parameter or result of type `Sec ℓ T` has the label `ℓ`, a value of a
structure that declares fields of type `Sec ℓ T`, itself or in a structure in one of its fields, is
labelled field by field wherever it is, and everything else has the least label. A function that was
checked this way has a flow signature, and a call of it cites its derivation through `Flows.callAt`,
`Flows.callRefAt` or, for an endorser, `Flows.callEAt` and `Flows.callRefEAt`, at the arguments of a
generic function's instance, when the arguments have labels at most the declared ones. A function
whose signature declares no labels is also checked with every parameter at the policy's top label,
which gives `f.flowsTop`. A call whose arguments are above the least label that such a signature
gives them walks the callee's body as `mp flow` does when the body is visible, which it is in the
callee's module and in one that imports it with `import all`, and otherwise cites `f.flowsTop`. A
call of a function checked otherwise walks the callee's body. An error is placed at the statement or
argument of the body where the flow ends, or at the result type or `&mut` parameter whose declared
label the function breaks.
-/

namespace Millipede.Meta.FlowCheck

open Lean Elab Command Meta Millipede.Flow

/-! ## Labels in the checker -/

/-- A label with the sources whose data reached it, each with its own label, for messages. -/
structure Lab where
  e : Expr
  srcs : List (String × Expr) := []
deriving Inhabited

/-- The checker's form of `RL`, where a pair records the types of its components. `fields t fs`
labels a value of the structure type `t` field by field: each field with its name, its lens, its
type and its label, and it stands for `RL.field l₁ r₁ (… RL.any)`. -/
inductive MRL where
  | whole (l : Lab)
  | pair (a b : Expr) (r₁ r₂ : MRL)
  | fields (t : Expr) (fs : List (String × Expr × Expr × MRL))
deriving Inhabited

/-- What the checker knows about one check. -/
structure Cfg where
  L : Expr
  inst : Expr
  pol : Expr
  bot : Expr
  /-- the endorsements of the policy: the endorser's name, the bound on its arguments' labels and
  the label of its results -/
  endorse : List (String × Expr × Expr)
  /-- the function whose body is being walked, which is where an endorser call is recorded -/
  site : String := ""
  /-- the endorsements the derivation uses, each with the function whose body calls the endorser -/
  uses : IO.Ref (Array (String × String))
  /-- the label and derivation of each callee's body already walked, by the body, the context
  label and the labels of the arguments -/
  memo : IO.Ref (Std.HashMap (Expr × Expr × Expr) (MRL × Expr))
  /-- the ceiling on the labels of tests, as a term of type `Option L` -/
  cap : Expr
  /-- the ceiling itself, in constant-time mode -/
  capB : Option Expr := none
  /-- test only: 1 makes the `ite` rule forget to raise the branches' result by the condition's
  label, 2 makes a cited call accept a context label above the callee's, 3 makes the policy's
  endorsers include every function that any `mp policy` declares an endorser, and 4 gives a field
  read from a structure labelled field by field the least label -/
  seedBug : Nat := 0
  /-- When set, a context label above a bound that an extern or endorser puts on it is recorded
  here instead of refused, so that a first run finds the bounds on a function's context label. -/
  pcBounds : Option (IO.Ref (Array Expr)) := none
  /-- When set, the terms that a failed check was inside, innermost first. -/
  errNodes : Option (IO.Ref (Array Expr)) := none

abbrev FM := ReaderT Cfg MetaM

def normL (e : Expr) : MetaM Expr := withTransparency .all <| Meta.reduce e

def botLab : FM Lab := return { e := (← read).bot }

def joinE (a b : Expr) : FM Expr := do
  let c ← read
  -- a join with the variable context label of a first run is kept as it is written, since it
  -- does not reduce
  if a.hasFVar || b.hasFVar then return mkApp4 (mkConst ``Lat.join) c.L c.inst a b
  if a == b || b == c.bot then return a
  if a == c.bot then return b
  normL (mkApp4 (mkConst ``Lat.join) c.L c.inst a b)

def leB (a b : Expr) : FM Bool := do
  let c ← read
  if a == b || a == c.bot then return true
  return (← normL (mkApp4 (mkConst ``Lat.le) c.L c.inst a b)).isConstOf ``Bool.true

def joinL (a b : Lab) : FM Lab := do
  let srcs := b.srcs.foldl (fun acc s => if acc.any (·.1 == s.1) then acc else acc ++ [s]) a.srcs
  return { e := ← joinE a.e b.e, srcs }

def joinLs (ls : List Lab) : FM Lab := do
  let mut acc ← botLab
  for l in ls do acc ← joinL acc l
  return acc

/-- A proof of `Lat.le a b = true`, by evaluation in the kernel. -/
def leProofE (a b : Expr) : FM Expr := do
  let c ← read
  mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
    (← mkEq (mkApp4 (mkConst ``Lat.le) c.L c.inst a b) (mkConst ``Bool.true))

def ppLab (e : Expr) : MetaM MessageData := return m!"{← ppExpr e}"

/-- A proof of `capOk cap ℓ = true`, by evaluation in the kernel. -/
def capProof (l : Lab) : FM Expr := do
  let c ← read
  mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
    (← mkEq (mkApp4 (mkConst ``capOk) c.L c.inst c.cap l.e) (mkConst ``Bool.true))

/-- The sources of `l` whose label is not at most `bound`, as a phrase. -/
def srcPhrase (l : Lab) (bound : Expr) : FM MessageData := do
  let mut out : List String := []
  for (s, ℓ) in l.srcs do
    unless ← leB ℓ bound do out := out ++ [s]
  match out with
  | [] => return m!""
  | [s] => return m!"; the data comes from {s}"
  | ss => return m!"; the data comes from {", ".intercalate ss}"

/-- In constant-time mode, refuse a label above the public ceiling for what `what` names. -/
def ctCheck (l : Lab) (what : String) : FM Unit := do
  let some b := (← read).capB | return
  unless ← leB l.e b do
    throwError "in constant time, {what} depends on data labelled {← ppLab l.e}, above the \
      public label {← ppLab b}{← srcPhrase l b}"

/-- Refuse the context label `pc` above the bound `b` with the message `msg`, or record the bound
when the check is looking for bounds. -/
def pcAtMost (pc : Lab) (b : Expr) (msg : FM MessageData) : FM Unit := do
  if ← leB pc.e b then return
  if let some r := (← read).pcBounds then r.modify (·.push b); return
  throwError (← msg)

/-! ## Terms of the judgment -/

def tyListE (ts : List Expr) : Expr :=
  ts.foldr (fun t acc => mkApp3 (mkConst ``List.cons [1]) (mkConst ``Ty) t acc)
    (mkApp (mkConst ``List.nil [1]) (mkConst ``Ty))

/-- The `RL` term of a label of a value of type `t`. -/
partial def rlE (t : Expr) : MRL → FM Expr
  | .whole l => do let c ← read; return mkApp3 (mkConst ``RL.whole) c.L t l.e
  | .pair a b r₁ r₂ => do
    let c ← read
    return mkAppN (mkConst ``RL.pair) #[c.L, a, b, ← rlE a r₁, ← rlE b r₂]
  | .fields t' fs => fieldsE t' fs
where
  /-- The chain of the fields `fs` of a value of type `t`. -/
  fieldsE (t : Expr) : List (String × Expr × Expr × MRL) → FM Expr
    | [] => do let c ← read; return mkApp2 (mkConst ``RL.any) c.L t
    | (_, l, u, r) :: fs => do
      let c ← read
      return mkAppN (mkConst ``RL.field) #[c.L, t, u, l, ← rlE u r, ← fieldsE t fs]

/-- The labels of a context, with a description of each variable for messages. -/
structure LC where
  tys : List Expr
  labs : List MRL
  descs : List String
  gam : Expr
  env : Expr

def LC.nil : FM LC := do
  let c ← read
  return { tys := [], labs := [], descs := [], gam := tyListE [],
           env := mkApp (mkConst ``LEnv.nil) c.L }

def LC.cons (Λ : LC) (t : Expr) (r : MRL) (d : String) : FM LC := do
  let c ← read
  return { tys := t :: Λ.tys, labs := r :: Λ.labs, descs := d :: Λ.descs,
           gam := mkApp3 (mkConst ``List.cons [1]) (mkConst ``Ty) t Λ.gam,
           env := mkAppN (mkConst ``LEnv.cons) #[c.L, t, Λ.gam, ← rlE t r, Λ.env] }

def LC.ofLists (tys : List Expr) (labs : List MRL) (descs : List String) : FM LC := do
  let mut Λ ← LC.nil
  for (t, r, d) in (tys.zip (labs.zip descs)).reverse do Λ ← Λ.cons t r d
  return Λ

def LC.set (Λ : LC) (k : Nat) (r : MRL) : FM LC :=
  LC.ofLists Λ.tys (Λ.labs.set k r) Λ.descs

def LC.get (Λ : LC) (k : Nat) : FM MRL := do
  let some r := Λ.labs[k]? | throwError "internal error: variable {k} out of context"
  return r

/-- The de Bruijn index of a `Mem`. -/
partial def memIdx (m : Expr) : MetaM Nat := do
  let m ← whnf m
  if m.isAppOfArity ``Mem.here 2 then return 0
  if m.isAppOfArity ``Mem.there 4 then return (← memIdx m.appArg!) + 1
  throwError "internal error: not a variable{indentExpr m}"

/-- Apply the rule `c` with the explicit premises `prems` so that it concludes `target`. Implicit
arguments are found by unification, from the premises and then from the target. -/
def rule (c : Name) (target : Expr) (prems : Array Expr) : MetaM Expr := do
  let f := mkConst c
  let (mvs, bis, concl) ← forallMetaTelescopeReducing (← inferType f)
  let mut retry : Array (Nat × Expr) := #[]
  let mut j := 0
  for i in [:mvs.size] do
    if bis[i]! == .default && (← isProp (← inferType mvs[i]!)) then
      let some p := prems[j]? | throwError "internal error: too few premises for {c}"
      j := j + 1
      if ← isDefEq (← inferType mvs[i]!) (← inferType p) then mvs[i]!.mvarId!.assign p
      else retry := retry.push (i, p)
  unless j == prems.size do throwError "internal error: too many premises for {c}"
  unless ← isDefEq concl target do
    throwError "internal error: {c} does not conclude{indentExpr target}\nbut{indentExpr concl}"
  for (i, p) in retry do
    unless ← isDefEq (← inferType mvs[i]!) (← inferType p) do
      throwError "internal error: premise of {c}{indentExpr (← inferType p)}\nexpected\
        {indentExpr (← inferType mvs[i]!)}"
    mvs[i]!.mvarId!.assign p
  let r ← instantiateMVars (mkAppN f mvs)
  if r.hasExprMVar then throwError "internal error: {c} leaves metavariables{indentExpr r}"
  mkExpectedTypeHint r target

/-! ## Labels of shapes -/

def flat? : MRL → FM (Option Lab)
  | .whole l => return some l
  | .fields .. => return none
  | .pair _ _ r₁ r₂ => do
    let some a ← flat? r₁ | return none
    let some b ← flat? r₂ | return none
    return some (← joinL a b)

/-- The single label of a value, or an error when it is a structure labelled field by field. -/
def flat (r : MRL) (what : MessageData) : FM Lab := do
  let some l ← flat? r
    | throwError "{what} uses a structure labelled field by field as one value; only its fields \
        may be read and written"
  return l

/-- The least label above `r₁` and `r₂`. -/
partial def joinR : MRL → MRL → FM MRL
  | .whole a, .whole b => return .whole (← joinL a b)
  | .fields t fs, .fields _ gs => do
    unless fs.length == gs.length do throwError "internal error: field labels of two lengths"
    return .fields t (← (fs.zip gs).mapM fun ((n, l, u, a), (_, _, _, b)) => do
      return (n, l, u, ← joinR a b))
  | .pair a b p q, .pair _ _ p' q' => return .pair a b (← joinR p p') (← joinR q q')
  | .whole l, .pair a b p q => return .pair a b (← joinR (.whole l) p) (← joinR (.whole l) q)
  | .pair a b p q, .whole l => return .pair a b (← joinR p (.whole l)) (← joinR q (.whole l))
  | .whole l, .fields t fs =>
    return .fields t (← fs.mapM fun (n, k, u, r) => do return (n, k, u, ← joinR (.whole l) r))
  | .fields t fs, .whole l =>
    return .fields t (← fs.mapM fun (n, k, u, r) => do return (n, k, u, ← joinR r (.whole l)))
  | _, _ => throwError "internal error: labels of two shapes"

def raise (r : MRL) (l : Lab) : FM MRL := joinR r (.whole l)

partial def MRL.beq : MRL → MRL → Bool
  | .whole a, .whole b => a.e == b.e
  | .fields _ fs, .fields _ gs =>
    fs.length == gs.length && (fs.zip gs).all fun ((_, _, _, a), (_, _, _, b)) => a.beq b
  | .pair _ _ p q, .pair _ _ p' q' => p.beq p' && q.beq q'
  | _, _ => false

/-- The chain of fields `fs` of a value of type `t` and the labels `r` of their parts, as the
`RL` term. -/
def chainE (t : Expr) (fs : List (String × Expr × Expr × MRL)) : FM Expr := rlE t (.fields t fs)

/-- A derivation of `RL.Le r r'` at type `t`. -/
partial def leProof (t : Expr) (r r' : MRL) : FM Expr := do
  let c ← read
  let target := mkAppN (mkConst ``RL.Le) #[c.L, c.inst, t, ← rlE t r, ← rlE t r']
  match r, r' with
  | .whole a, .whole b =>
    unless c.seedBug == 1 || (← leB a.e b.e) do
      throwError "internal error: {← ppLab a.e} is not below {← ppLab b.e}"
    rule ``RL.Le.whole target #[← leProofE a.e b.e]
  | .fields t' fs, .fields _ gs =>
    let rec go (fs gs : List (String × Expr × Expr × MRL)) : FM Expr := do
      let tgt := mkAppN (mkConst ``RL.Le) #[c.L, c.inst, t', ← chainE t' fs, ← chainE t' gs]
      match fs, gs with
      | (_, _, u, a) :: fs', (_, _, _, b) :: gs' =>
        rule ``RL.Le.field tgt #[← leProof u a b, ← go fs' gs']
      | _, _ => rule ``RL.Le.any tgt #[]
    go fs gs
  | .pair a b p q, .pair _ _ p' q' => rule ``RL.Le.pair target #[← leProof a p p', ← leProof b q q']
  | .whole l, .fields t' gs =>
    let rec goW (gs : List (String × Expr × Expr × MRL)) : FM Expr := do
      let tgt := mkAppN (mkConst ``RL.Le) #[c.L, c.inst, t', ← rlE t' (.whole l), ← chainE t' gs]
      match gs with
      | (_, _, u, b) :: gs' => rule ``RL.Le.wholeField tgt #[← leProof u (.whole l) b, ← goW gs']
      | [] => rule ``RL.Le.any tgt #[]
    goW gs
  | .whole l, .pair a b p q =>
    rule ``RL.Le.wholePair target #[← leProof a (.whole l) p, ← leProof b (.whole l) q]
  | .pair a b p q, .whole l =>
    rule ``RL.Le.pairWhole target #[← leProof a p (.whole l), ← leProof b q (.whole l)]
  | _, _ => throwError "internal error: no order between labels of two shapes"

/-- Whether `r ≤ r'`. -/
partial def leR : MRL → MRL → FM Bool
  | .whole a, .whole b => leB a.e b.e
  | .fields _ fs, .fields _ gs =>
    return fs.length == gs.length && (← (fs.zip gs).allM fun ((_, _, _, a), (_, _, _, b)) => leR a b)
  | .pair _ _ p q, .pair _ _ p' q' => return (← leR p p') && (← leR q q')
  | .whole l, .fields _ gs => gs.allM fun (_, _, _, b) => leR (.whole l) b
  | .whole l, .pair _ _ p q => return (← leR (.whole l) p) && (← leR (.whole l) q)
  | .pair _ _ p q, .whole l => return (← leR p (.whole l)) && (← leR q (.whole l))
  | _, _ => return false

/-- Whether every label in `r` is at most `ℓ`, and the label in `r` that is not. -/
partial def aboveIn (r : MRL) (ℓ : Expr) : FM (Option Lab) := do
  match r with
  | .whole a => return if ← leB a.e ℓ then none else some a
  | .pair _ _ p q => return (← aboveIn p ℓ) <|> (← aboveIn q ℓ)
  | .fields _ fs => do
    for (_, _, _, a) in fs do
      if let some l ← aboveIn a ℓ then return some l
    return none

/-- A derivation of `RL.Below r ℓ` at type `t`. -/
partial def belowProof (t : Expr) (r : MRL) (ℓ : Expr) : FM Expr := do
  let c ← read
  let target := mkAppN (mkConst ``RL.Below) #[c.L, c.inst, t, ← rlE t r, ℓ]
  match r with
  | .whole a => rule ``RL.Below.whole target #[← leProofE a.e ℓ]
  | .pair a b p q => rule ``RL.Below.pair target #[← belowProof a p ℓ, ← belowProof b q ℓ]
  | .fields t' fs =>
    let rec go (fs : List (String × Expr × Expr × MRL)) : FM Expr := do
      let tgt := mkAppN (mkConst ``RL.Below) #[c.L, c.inst, t', ← chainE t' fs, ℓ]
      match fs with
      | (_, _, u, a) :: fs' => rule ``RL.Below.field tgt #[← belowProof u a ℓ, ← go fs']
      | [] => rule ``RL.Below.any tgt #[]
    go fs

/-! ## Atoms, arguments and places -/

def mkALab (Λ : LC) (t a : Expr) (r : MRL) : FM Expr := do
  let c ← read
  return mkAppN (mkConst ``ALab) #[c.L, c.inst, Λ.gam, Λ.env, t, a, ← rlE t r]

def subALab (Λ : LC) (t a : Expr) (r r' : MRL) (h : Expr) : FM Expr := do
  if r.beq r' then return h
  rule ``ALab.sub (← mkALab Λ t a r') #[h, ← leProof t r r']

/-- The label of an atom of type `t` and its derivation. -/
def atomR (Λ : LC) (t a : Expr) : FM (MRL × Expr) := do
  let a ← whnf a
  if a.isAppOfArity ``Atom.var 3 then
    let r ← Λ.get (← memIdx a.appArg!)
    return (r, ← rule ``ALab.var (← mkALab Λ t a r) #[])
  if a.isAppOfArity ``Atom.lit 3 then
    let r := MRL.whole (← botLab)
    return (r, ← rule ``ALab.lit (← mkALab Λ t a r) #[])
  throwError "internal error: not an atom{indentExpr a}"

/-- A derivation that the atom has the single label `l`, which must lie above its own. -/
def atomW (Λ : LC) (t a : Expr) (l : Lab) : FM Expr := do
  let (r, h) ← atomR Λ t a
  subALab Λ t a r (.whole l) h

partial def argsList (args : Expr) : MetaM (List (Expr × Expr)) := do
  let args ← whnf args
  if args.isAppOfArity ``Args.nil 1 then return []
  if args.isAppOfArity ``Args.cons 5 then
    let xs := args.getAppArgs
    return (xs[1]!, xs[3]!) :: (← argsList xs[4]!)
  throwError "internal error: not arguments{indentExpr args}"

/-- `ArgsEnv Λ args Λ'` with the callee's labels. -/
partial def argsEnv (Λ : LC) (ps args : Expr) (descs : List String) : FM (LC × Expr) := do
  let c ← read
  let args ← whnf args
  if args.isAppOfArity ``Args.nil 1 then
    let Λ' ← LC.nil
    let target := mkAppN (mkConst ``ArgsEnv) #[c.L, c.inst, Λ.gam, Λ.env, ps, args, Λ'.env]
    return (Λ', ← rule ``ArgsEnv.nil target #[])
  let xs := args.getAppArgs
  let (t, ts, a, as) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!)
  let (r, ha) ← atomR Λ t a
  let (Λ', hs) ← argsEnv Λ ts as descs.tail
  let Λ'' ← Λ'.cons t r (descs.headD "an argument")
  let target := mkAppN (mkConst ``ArgsEnv) #[c.L, c.inst, Λ.gam, Λ.env, ps, args, Λ''.env]
  return (Λ'', ← rule ``ArgsEnv.cons target #[ha, hs])

/-- The derivation of `ArgsLe Λ args l`. -/
partial def argsLeGo (Λ : LC) (l : Lab) (ps args : Expr) : FM Expr := do
  let c ← read
  let args ← whnf args
  let target := mkAppN (mkConst ``ArgsLe) #[c.L, c.inst, Λ.gam, Λ.env, ps, args, l.e]
  if args.isAppOfArity ``Args.nil 1 then return ← rule ``ArgsLe.nil target #[]
  let xs := args.getAppArgs
  rule ``ArgsLe.cons target #[← atomW Λ xs[1]! xs[3]! l, ← argsLeGo Λ l xs[2]! xs[4]!]

/-- The single label of a list of arguments and the derivation of `ArgsLe`. -/
def argsLe (Λ : LC) (ps args : Expr) (what : MessageData) : FM (Lab × Expr) := do
  let as ← argsList args
  let mut l ← botLab
  for (t, a) in as do l ← joinL l (← flat (← atomR Λ t a).1 what)
  return (l, ← argsLeGo Λ l ps args)

def mkPRead (Λ : LC) (t p : Expr) (r : MRL) : FM Expr := do
  let c ← read
  return mkAppN (mkConst ``PRead) #[c.L, c.inst, Λ.gam, Λ.env, t, p, ← rlE t r]

/-- The position in the fields `fs` of the field that the lens `l` reads. -/
def fieldIdx (fs : List (String × Expr × Expr × MRL)) (l : Expr) : MetaM (Option Nat) := do
  for (f, i) in fs.zipIdx do
    if f.2.1 == l then return some i
  for (f, i) in fs.zipIdx do
    if ← isDefEq f.2.1 l then return some i
  return none

/-- A proof of an equation between lenses' reads that holds by evaluation, for every value, such as
`GetSet l` or `Apart l k`. -/
def lawProof (p : Expr) : MetaM Expr := do
  forallTelescopeReducing p fun xs body => do
    let some (_, _, rhs) := (← whnf body).eq? | throwError "internal error: field law{indentExpr body}"
    mkLambdaFVars xs (← mkExpectedTypeHint (← mkEqRefl rhs) body)

/-- A derivation of `RL.GetField l (chain fs) r`, where `r` is the label of the `i`-th field. -/
def getFieldProof (t u l : Expr) (fs : List (String × Expr × Expr × MRL)) (i : Nat) : FM Expr := do
  let c ← read
  let some (_, _, _, r) := fs[i]? | throwError "internal error: no field {i}"
  let rE ← rlE u r
  let rec go (fs : List (String × Expr × Expr × MRL)) (i : Nat) : FM Expr := do
    let target := mkAppN (mkConst ``RL.GetField) #[c.L, t, u, l, ← chainE t fs, rE]
    match fs, i with
    | _ :: _, 0 => rule ``RL.GetField.here target #[]
    | _ :: fs', i + 1 => rule ``RL.GetField.there target #[← go fs' i]
    | [], _ => throwError "internal error: no field"
  go fs i

/-- A derivation of `RL.SetField l r' (chain fs) (chain fs')`, where `fs'` is `fs` with the `i`-th
field's label replaced by `r'`. -/
def setFieldProof (t u l : Expr) (fs : List (String × Expr × Expr × MRL)) (i : Nat) (r' : MRL) :
    FM Expr := do
  let c ← read
  let rE ← rlE u r'
  let apart (k v : Expr) : MetaM Expr :=
    lawProof (mkAppN (mkConst ``Apart) #[t, u, v, l, k])
  let rec indep (fs : List (String × Expr × Expr × MRL)) : FM Expr := do
    let target := mkAppN (mkConst ``RL.Indep) #[c.L, t, u, l, ← chainE t fs]
    match fs with
    | [] => rule ``RL.Indep.any target #[]
    | (_, k, v, _) :: fs' => rule ``RL.Indep.field target #[← apart k v, ← indep fs']
  let rec go (fs : List (String × Expr × Expr × MRL)) (i : Nat) : FM Expr := do
    let fs' := fs.modify i fun (n, k, v, _) => (n, k, v, r')
    let target := mkAppN (mkConst ``RL.SetField) #[c.L, t, u, l, rE, ← chainE t fs, ← chainE t fs']
    match fs, i with
    | _ :: rest, 0 =>
      rule ``RL.SetField.here target #[← lawProof (mkAppN (mkConst ``GetSet) #[t, u, l]),
        ← indep rest]
    | (_, k, v, _) :: rest, i + 1 => rule ``RL.SetField.there target #[← apart k v, ← go rest i]
    | [], _ => throwError "internal error: no field"
  go fs i

mutual
/-- The label of the value at a place and its derivation. -/
partial def pread (Λ : LC) (t p : Expr) : FM (MRL × Expr) := do
  let p ← whnf p
  let xs := p.getAppArgs
  let some n := p.getAppFn.constName? | throwError "internal error: not a place{indentExpr p}"
  match n with
  | ``Place.var =>
    let r ← Λ.get (← memIdx xs[2]!)
    return (r, ← rule ``PRead.var (← mkPRead Λ t p r) #[])
  | ``Place.field =>
    let (s, base, l) := (xs[1]!, xs[3]!, xs[4]!)
    let (rb, hb) ← pread Λ s base
    if let .fields _ fs := rb then
      let some i ← fieldIdx fs l | throwError "a field is reached through a lens that the labels \
        of its structure do not name"
      let some (_, _, _, r) := fs[i]? | throwError "internal error: field {i}"
      let h ← rule ``PRead.part (← mkPRead Λ t p r) #[hb, ← getFieldProof s t l fs i]
      if (← read).seedBug == 4 then
        -- the seeded hole: the field is read with the least label
        let r' := MRL.whole (← botLab)
        return (r', ← mkExpectedTypeHint h (← mkPRead Λ t p r'))
      return (r, h)
    if let .pair _ _ r₁ r₂ := rb then
      if l.isAppOfArity ``Lens.fst 2 then
        return (r₁, ← rule ``PRead.fst (← mkPRead Λ t p r₁) #[hb])
      if l.isAppOfArity ``Lens.snd 2 then
        return (r₂, ← rule ``PRead.snd (← mkPRead Λ t p r₂) #[hb])
    let lb ← flat rb m!"a field access"
    let hb' ← preadSub Λ s base rb (.whole lb) hb
    return (.whole lb, ← rule ``PRead.field (← mkPRead Λ t p (.whole lb)) #[hb'])
  | ``Place.index | ``Place.slot =>
    let (bt, base, i) := (← baseTy n xs, xs[4]!, xs[5]!)
    let (rb, hb) ← pread Λ bt base
    let (ri, _) ← atomR Λ (mkConst ``Ty.usize) i
    ctCheck (← flat ri m!"an index") "an index"
    let l ← joinL (← flat rb m!"an element access") (← flat ri m!"an index")
    let hb' ← preadSub Λ bt base rb (.whole l) hb
    let hi ← atomW Λ (mkConst ``Ty.usize) i l
    let r := MRL.whole l
    return (r, ← rule (if n == ``Place.index then ``PRead.index else ``PRead.slot)
      (← mkPRead Λ t p r) #[hb', hi])
  | ``Place.range =>
    let (bt, base, lo, len) := (mkApp2 (mkConst ``Ty.arr) xs[1]! xs[2]!, xs[3]!, xs[4]!, xs[5]!)
    let (rb, hb) ← pread Λ bt base
    let l ← joinLs [← flat rb m!"a slice", ← flat (← atomR Λ (mkConst ``Ty.usize) lo).1 m!"a bound",
      ← flat (← atomR Λ (mkConst ``Ty.usize) len).1 m!"a bound"]
    let hb' ← preadSub Λ bt base rb (.whole l) hb
    return (.whole l, ← rule ``PRead.range (← mkPRead Λ t p (.whole l))
      #[hb', ← atomW Λ (mkConst ``Ty.usize) lo l, ← atomW Λ (mkConst ``Ty.usize) len l])
  | ``Place.pair2 =>
    let (bt, base, i, j) := (mkApp2 (mkConst ``Ty.arr) xs[1]! xs[2]!, xs[4]!, xs[5]!, xs[6]!)
    let (rb, hb) ← pread Λ bt base
    let l ← joinLs [← flat rb m!"an element access",
      ← flat (← atomR Λ (mkConst ``Ty.usize) i).1 m!"an index",
      ← flat (← atomR Λ (mkConst ``Ty.usize) j).1 m!"an index"]
    let hb' ← preadSub Λ bt base rb (.whole l) hb
    return (.whole l, ← rule ``PRead.pair2 (← mkPRead Λ t p (.whole l))
      #[hb', ← atomW Λ (mkConst ``Ty.usize) i l, ← atomW Λ (mkConst ``Ty.usize) j l])
  | ``Place.rangeS | ``Place.pair2S =>
    let isR := n == ``Place.rangeS
    let st := mkApp2 (mkConst ``Ty.slots) xs[1]! xs[2]!
    let m := if isR then xs[3]! else xs[4]!
    let (a, b) := if isR then (xs[4]!, xs[5]!) else (xs[5]!, xs[6]!)
    let mv := mkApp3 (mkConst ``Atom.var) Λ.gam st m
    let l ← joinLs [← flat (← atomR Λ st mv).1 m!"a slice",
      ← flat (← atomR Λ (mkConst ``Ty.usize) a).1 m!"an index",
      ← flat (← atomR Λ (mkConst ``Ty.usize) b).1 m!"an index"]
    return (.whole l, ← rule (if isR then ``PRead.rangeS else ``PRead.pair2S)
      (← mkPRead Λ t p (.whole l))
      #[← atomW Λ st mv l, ← atomW Λ (mkConst ``Ty.usize) a l, ← atomW Λ (mkConst ``Ty.usize) b l])
  | _ => throwError "internal error: not a place{indentExpr p}"

/-- The type of the base of an `index` or `slot` place. -/
partial def baseTy (n : Name) (xs : Array Expr) : FM Expr :=
  return mkApp2 (mkConst (if n == ``Place.index then ``Ty.arr else ``Ty.slots)) xs[1]! xs[2]!

partial def preadSub (Λ : LC) (t p : Expr) (r r' : MRL) (h : Expr) : FM Expr := do
  if r.beq r' then return h
  rule ``PRead.sub (← mkPRead Λ t p r') #[h, ← leProof t r r']
end

def mkPWrite (Λ : LC) (t p : Expr) (r : MRL) (Λ' : LC) : FM Expr := do
  let c ← read
  return mkAppN (mkConst ``PWrite) #[c.L, c.inst, Λ.gam, Λ.env, t, p, ← rlE t r, Λ'.env]

/-- A write of a value with label `rv` at a place: the labels after it and the derivation. -/
partial def pwrite (Λ : LC) (t p : Expr) (rv : MRL) : FM (LC × Expr) := do
  let p ← whnf p
  let xs := p.getAppArgs
  let some n := p.getAppFn.constName? | throwError "internal error: not a place{indentExpr p}"
  -- the write at the label `l`, followed by `PWrite.sub` down to `rv`
  let finish (Λ' : LC) (l : Lab) (h : Expr) : FM (LC × Expr) := do
    if rv.beq (.whole l) then return (Λ', h)
    return (Λ', ← rule ``PWrite.sub (← mkPWrite Λ t p rv Λ') #[← leProof t rv (.whole l), h])
  match n with
  | ``Place.var =>
    let Λ' ← Λ.set (← memIdx xs[2]!) rv
    return (Λ', ← rule ``PWrite.var (← mkPWrite Λ t p rv Λ') #[])
  | ``Place.field =>
    let (s, base, l) := (xs[1]!, xs[3]!, xs[4]!)
    let (rb, hb) ← pread Λ s base
    if let .fields st fs := rb then
      let some i ← fieldIdx fs l | throwError "a field is written through a lens that the labels \
        of its structure do not name"
      let fs' := fs.modify i fun (n, k, v, _) => (n, k, v, rv)
      let (Λ', hw) ← pwrite Λ s base (.fields st fs')
      return (Λ', ← rule ``PWrite.part (← mkPWrite Λ t p rv Λ')
        #[hb, ← setFieldProof s t l fs i rv, hw])
    if let .pair a b r₁ r₂ := rb then
      if l.isAppOfArity ``Lens.fst 2 then
        let (Λ', hw) ← pwrite Λ s base (.pair a b rv r₂)
        return (Λ', ← rule ``PWrite.fst (← mkPWrite Λ t p rv Λ') #[hb, hw])
      if l.isAppOfArity ``Lens.snd 2 then
        let (Λ', hw) ← pwrite Λ s base (.pair a b r₁ rv)
        return (Λ', ← rule ``PWrite.snd (← mkPWrite Λ t p rv Λ') #[hb, hw])
    let l ← joinL (← flat rb m!"a field write") (← flat rv m!"a field write")
    let hb' ← preadSub Λ s base rb (.whole l) hb
    let (Λ', hw) ← pwrite Λ s base (.whole l)
    finish Λ' l (← rule ``PWrite.field (← mkPWrite Λ t p (.whole l) Λ') #[hb', hw])
  | ``Place.index | ``Place.slot =>
    let bt ← baseTy n xs
    let (base, i) := (xs[4]!, xs[5]!)
    let (rb, hb) ← pread Λ bt base
    let l ← joinLs [← flat rb m!"an element write", ← flat (← atomR Λ (mkConst ``Ty.usize) i).1
      m!"an index", ← flat rv m!"an element write"]
    let hb' ← preadSub Λ bt base rb (.whole l) hb
    let (Λ', hw) ← pwrite Λ bt base (.whole l)
    finish Λ' l (← rule (if n == ``Place.index then ``PWrite.index else ``PWrite.slot)
      (← mkPWrite Λ t p (.whole l) Λ') #[hb', ← atomW Λ (mkConst ``Ty.usize) i l, hw])
  | ``Place.range =>
    let bt := mkApp2 (mkConst ``Ty.arr) xs[1]! xs[2]!
    let (base, lo, len) := (xs[3]!, xs[4]!, xs[5]!)
    let (rb, hb) ← pread Λ bt base
    let l ← joinLs [← flat rb m!"a slice write",
      ← flat (← atomR Λ (mkConst ``Ty.usize) lo).1 m!"a bound",
      ← flat (← atomR Λ (mkConst ``Ty.usize) len).1 m!"a bound", ← flat rv m!"a slice write"]
    let hb' ← preadSub Λ bt base rb (.whole l) hb
    let (Λ', hw) ← pwrite Λ bt base (.whole l)
    finish Λ' l (← rule ``PWrite.range (← mkPWrite Λ t p (.whole l) Λ')
      #[hb', ← atomW Λ (mkConst ``Ty.usize) lo l, ← atomW Λ (mkConst ``Ty.usize) len l, hw])
  | ``Place.pair2 =>
    let bt := mkApp2 (mkConst ``Ty.arr) xs[1]! xs[2]!
    let (base, i, j) := (xs[4]!, xs[5]!, xs[6]!)
    let (rb, hb) ← pread Λ bt base
    let l ← joinLs [← flat rb m!"an element write",
      ← flat (← atomR Λ (mkConst ``Ty.usize) i).1 m!"an index",
      ← flat (← atomR Λ (mkConst ``Ty.usize) j).1 m!"an index", ← flat rv m!"an element write"]
    let hb' ← preadSub Λ bt base rb (.whole l) hb
    let (Λ', hw) ← pwrite Λ bt base (.whole l)
    finish Λ' l (← rule ``PWrite.pair2 (← mkPWrite Λ t p (.whole l) Λ')
      #[hb', ← atomW Λ (mkConst ``Ty.usize) i l, ← atomW Λ (mkConst ``Ty.usize) j l, hw])
  | ``Place.rangeS | ``Place.pair2S =>
    let isR := n == ``Place.rangeS
    let st := mkApp2 (mkConst ``Ty.slots) xs[1]! xs[2]!
    let m := if isR then xs[3]! else xs[4]!
    let (a, b) := if isR then (xs[4]!, xs[5]!) else (xs[5]!, xs[6]!)
    let mv := mkApp3 (mkConst ``Atom.var) Λ.gam st m
    let l ← joinLs [← flat (← atomR Λ st mv).1 m!"a slice write",
      ← flat (← atomR Λ (mkConst ``Ty.usize) a).1 m!"an index",
      ← flat (← atomR Λ (mkConst ``Ty.usize) b).1 m!"an index", ← flat rv m!"a slice write"]
    let Λ' ← Λ.set (← memIdx m) (.whole l)
    finish Λ' l (← rule (if isR then ``PWrite.rangeS else ``PWrite.pair2S)
      (← mkPWrite Λ t p (.whole l) Λ')
      #[← atomW Λ st mv l, ← atomW Λ (mkConst ``Ty.usize) a l, ← atomW Λ (mkConst ``Ty.usize) b l])
  | _ => throwError "internal error: not a place{indentExpr p}"

/-- The label of whether a place's obligations hold. -/
partial def pcheckLab (Λ : LC) (p : Expr) : FM Lab := do
  let p ← whnf p
  let xs := p.getAppArgs
  let some n := p.getAppFn.constName? | throwError "internal error: not a place{indentExpr p}"
  let usz := mkConst ``Ty.usize
  match n with
  | ``Place.var => botLab
  | ``Place.field => pcheckLab Λ xs[3]!
  | ``Place.index => joinL (← pcheckLab Λ xs[4]!) (← flat (← atomR Λ usz xs[5]!).1 m!"an index")
  | ``Place.slot =>
    joinLs [← pcheckLab Λ xs[4]!, ← flat (← pread Λ (← baseTy n xs) xs[4]!).1 m!"a cell",
      ← flat (← atomR Λ usz xs[5]!).1 m!"an index"]
  | ``Place.range => joinLs [← pcheckLab Λ xs[3]!, ← flat (← atomR Λ usz xs[4]!).1 m!"a bound",
      ← flat (← atomR Λ usz xs[5]!).1 m!"a bound"]
  | ``Place.pair2 => joinLs [← pcheckLab Λ xs[4]!, ← flat (← atomR Λ usz xs[5]!).1 m!"an index",
      ← flat (← atomR Λ usz xs[6]!).1 m!"an index"]
  | ``Place.rangeS =>
    let st := mkApp2 (mkConst ``Ty.slots) xs[1]! xs[2]!
    joinLs [← flat (← atomR Λ st (mkApp3 (mkConst ``Atom.var) Λ.gam st xs[3]!)).1 m!"a slice",
      ← flat (← atomR Λ usz xs[4]!).1 m!"a bound", ← flat (← atomR Λ usz xs[5]!).1 m!"a bound"]
  | ``Place.pair2S =>
    let st := mkApp2 (mkConst ``Ty.slots) xs[1]! xs[2]!
    joinLs [← flat (← atomR Λ st (mkApp3 (mkConst ``Atom.var) Λ.gam st xs[4]!)).1 m!"a slice",
      ← flat (← atomR Λ usz xs[5]!).1 m!"an index", ← flat (← atomR Λ usz xs[6]!).1 m!"an index"]
  | _ => throwError "internal error: not a place{indentExpr p}"

/-- The derivation of `PCheck D Λ p l`. -/
partial def pcheck (Λ : LC) (t p : Expr) (l : Lab) : FM Expr := do
  let c ← read
  let p ← whnf p
  let xs := p.getAppArgs
  let usz := mkConst ``Ty.usize
  let target := mkAppN (mkConst ``PCheck) #[c.L, c.inst, Λ.gam, Λ.env, t, p, l.e]
  let some n := p.getAppFn.constName? | throwError "internal error: not a place{indentExpr p}"
  match n with
  | ``Place.var => rule ``PCheck.var target #[]
  | ``Place.field => rule ``PCheck.field target #[← pcheck Λ xs[1]! xs[3]! l]
  | ``Place.index =>
    rule ``PCheck.index target #[← pcheck Λ (← baseTy n xs) xs[4]! l, ← atomW Λ usz xs[5]! l]
  | ``Place.slot =>
    let bt ← baseTy n xs
    let (rb, hb) ← pread Λ bt xs[4]!
    rule ``PCheck.slot target #[← pcheck Λ bt xs[4]! l, ← preadSub Λ bt xs[4]! rb (.whole l) hb,
      ← atomW Λ usz xs[5]! l]
  | ``Place.range =>
    rule ``PCheck.range target #[← pcheck Λ (mkApp2 (mkConst ``Ty.arr) xs[1]! xs[2]!) xs[3]! l,
      ← atomW Λ usz xs[4]! l, ← atomW Λ usz xs[5]! l]
  | ``Place.pair2 =>
    rule ``PCheck.pair2 target #[← pcheck Λ (mkApp2 (mkConst ``Ty.arr) xs[1]! xs[2]!) xs[4]! l,
      ← atomW Λ usz xs[5]! l, ← atomW Λ usz xs[6]! l]
  | ``Place.rangeS =>
    let st := mkApp2 (mkConst ``Ty.slots) xs[1]! xs[2]!
    rule ``PCheck.rangeS target #[← atomW Λ st (mkApp3 (mkConst ``Atom.var) Λ.gam st xs[3]!) l,
      ← atomW Λ usz xs[4]! l, ← atomW Λ usz xs[5]! l]
  | ``Place.pair2S =>
    let st := mkApp2 (mkConst ``Ty.slots) xs[1]! xs[2]!
    rule ``PCheck.pair2S target #[← atomW Λ st (mkApp3 (mkConst ``Atom.var) Λ.gam st xs[4]!) l,
      ← atomW Λ usz xs[5]! l, ← atomW Λ usz xs[6]! l]
  | _ => throwError "internal error: not a place{indentExpr p}"

/-! ## Calls and externs -/

/-- `RArgsEnv D Λ args Λ'` with the callee's labels. -/
partial def rargsEnv (Λ : LC) (ps os args : Expr) : FM (LC × Expr) := do
  let c ← read
  let args ← whnf args
  let xs := args.getAppArgs
  let some n := args.getAppFn.constName? | throwError "internal error: not arguments"
  let mk (Λ' : LC) := mkAppN (mkConst ``RArgsEnv)
    #[c.L, c.inst, Λ.gam, Λ.env, ps, os, args, Λ'.env]
  if n == ``RArgs.nil then
    let Λ' ← LC.nil
    return (Λ', ← rule ``RArgsEnv.nil (mk Λ') #[])
  let (t, ps', os', x, as) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!, xs[5]!)
  let (r, h) ← if n == ``RArgs.own then atomR Λ t x else pread Λ t x
  let (Λ', hs) ← rargsEnv Λ ps' os' as
  let Λ'' ← Λ'.cons t r "a parameter"
  let c' := if n == ``RArgs.own then ``RArgsEnv.own else if n == ``RArgs.shr then ``RArgsEnv.shr
    else ``RArgsEnv.mut
  return (Λ'', ← rule c' (mk Λ'') #[h, hs])

/-- The two components of a label of a pair type `a × b`, as a pair label. -/
def splitPair (a b : Expr) (r : MRL) : FM MRL := do
  match r with
  | .pair .. => return r
  | .whole l => return .pair a b (.whole l) (.whole l)
  | .fields .. => throwError "internal error: field labels on a pair"

/-- The components `(t, rest)` of `Ty.pair t rest` or of `Ty.tup (t :: ts)`. -/
partial def pairTys (ty : Expr) : MetaM (Expr × Expr) := do
  let ty ← instantiateMVars ty
  if ty.isAppOfArity ``Ty.pair 2 then return (ty.appFn!.appArg!, ty.appArg!)
  if ty.isAppOfArity ``Ty.tup 1 then
    let l ← whnf ty.appArg!
    if l.isAppOfArity ``List.cons 3 then
      return (l.appFn!.appArg!, mkApp (mkConst ``Ty.tup) l.appArg!)
  match ← unfoldDefinition? ty with
  | some ty' => pairTys ty'
  | none => throwError "internal error: not a pair type{indentExpr ty}"

/-- Write back the handed-back values, with label `r` of type `Ty.tup os`. -/
partial def rargsWB (Λ : LC) (ps os args : Expr) (r : MRL) : FM (LC × Expr) := do
  let c ← read
  let args ← whnf args
  let xs := args.getAppArgs
  let tupOs := mkApp (mkConst ``Ty.tup) os
  let mk (r : MRL) (Λ' : LC) := do
    return mkAppN (mkConst ``RArgsWB)
      #[c.L, c.inst, Λ.gam, Λ.env, ps, os, args, ← rlE tupOs r, Λ'.env]
  let some n := args.getAppFn.constName? | throwError "internal error: not arguments"
  if n == ``RArgs.nil then return (Λ, ← rule ``RArgsWB.nil (← mk r Λ) #[])
  let (t, ps', os', x, as) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!, xs[5]!)
  if n != ``RArgs.mut then
    let (Λ', h) ← rargsWB Λ ps' os' as r
    return (Λ', ← rule (if n == ``RArgs.own then ``RArgsWB.own else ``RArgsWB.shr) (← mk r Λ')
      #[h])
  let restOs := os'
  let rp ← splitPair t (mkApp (mkConst ``Ty.tup) restOs) r
  let .pair _ _ r₁ r₂ := rp | throwError "internal error: hand-back"
  let (Λ₁, h₁) ← pwrite Λ t x r₁
  let (Λ', h₂) ← rargsWB Λ₁ ps' restOs as r₂
  let h ← rule ``RArgsWB.mut (← mk rp Λ') #[h₁, h₂]
  if rp.beq r then return (Λ', h)
  return (Λ', ← rule ``RArgsWB.sub (← mk r Λ') #[← leProof tupOs r rp, h])

/-- The policy's labels of an extern symbol. -/
def extLabs (sym : String) : FM (Lab × Lab × Lab) := do
  let c ← read
  let el := mkApp3 (mkConst ``Policy.ext) c.L c.pol (mkStrLit sym)
  let sink ← normL (mkApp2 (mkConst ``ExtLab.sink) c.L el)
  let res ← normL (mkApp2 (mkConst ``ExtLab.result) c.L el)
  let out ← normL (mkApp2 (mkConst ``ExtLab.out) c.L el)
  return ({ e := sink }, { e := res, srcs := [(s!"the result of extern \"{sym}\"", res)] },
    { e := out, srcs := [(s!"the bytes that extern \"{sym}\" writes", out)] })

/-- The label of everything an extern call reads from its arguments. -/
partial def eInLab (Λ : LC) (args : Expr) : FM Lab := do
  let args ← whnf args
  let xs := args.getAppArgs
  let u64 := mkConst ``Ty.u64
  let usz := mkConst ``Ty.usize
  let some n := args.getAppFn.constName? | throwError "internal error: not extern arguments"
  if n == ``EArgs.nil then return ← botLab
  if n == ``EArgs.word then
    let a ← flat (← atomR Λ u64 xs[2]!).1 m!"an extern argument"
    return ← joinL a (← eInLab Λ xs[3]!)
  if n == ``EArgs.bufIn then
    let b ← whnf xs[2]!
    if b.isAppOfArity ``Buf.const 2 then return ← eInLab Λ xs[3]!
    let bx := b.getAppArgs
    let aty := mkApp2 (mkConst ``Ty.arr) (mkConst ``Ty.u8) bx[1]!
    let la ← flat (← pread Λ aty bx[2]!).1 m!"an extern buffer"
    let llo ← flat (← atomR Λ usz bx[3]!).1 m!"a bound"
    let llen ← flat (← atomR Λ usz bx[4]!).1 m!"a bound"
    return ← joinLs [la, llo, llen, ← eInLab Λ xs[3]!]
  if n == ``EArgs.bufOut || n == ``EArgs.wordOut then return ← eInLab Λ xs[3]!
  if n == ``EArgs.sliceOut then
    let lc ← flat (← atomR Λ usz xs[5]!).1 m!"a capacity"
    return ← joinL lc (← eInLab Λ xs[6]!)
  throwError "internal error: not extern arguments"

/-- The derivation of `EIn D Λ args l`. -/
partial def eIn (Λ : LC) (ps args : Expr) (l : Lab) : FM Expr := do
  let c ← read
  let args ← whnf args
  let xs := args.getAppArgs
  let u64 := mkConst ``Ty.u64
  let usz := mkConst ``Ty.usize
  let target := mkAppN (mkConst ``EIn) #[c.L, c.inst, Λ.gam, Λ.env, ps, args, l.e]
  let some n := args.getAppFn.constName? | throwError "internal error: not extern arguments"
  match n with
  | ``EArgs.nil => rule ``EIn.nil target #[]
  | ``EArgs.word => rule ``EIn.word target #[← atomW Λ u64 xs[2]! l, ← eIn Λ xs[1]! xs[3]! l]
  | ``EArgs.bufIn =>
    let b ← whnf xs[2]!
    if b.isAppOfArity ``Buf.const 2 then
      return ← rule ``EIn.bufConst target #[← eIn Λ xs[1]! xs[3]! l]
    let bx := b.getAppArgs
    let aty := mkApp2 (mkConst ``Ty.arr) (mkConst ``Ty.u8) bx[1]!
    let (ra, ha) ← pread Λ aty bx[2]!
    rule ``EIn.bufSlice target #[← preadSub Λ aty bx[2]! ra (.whole l) ha, ← atomW Λ usz bx[3]! l,
      ← atomW Λ usz bx[4]! l, ← eIn Λ xs[1]! xs[3]! l]
  | ``EArgs.bufOut => rule ``EIn.bufOut target #[← eIn Λ xs[1]! xs[3]! l]
  | ``EArgs.sliceOut =>
    rule ``EIn.sliceOut target #[← atomW Λ usz xs[5]! l, ← eIn Λ xs[1]! xs[6]! l]
  | ``EArgs.wordOut => rule ``EIn.wordOut target #[← eIn Λ xs[1]! xs[3]! l]
  | _ => throwError "internal error: not extern arguments"

/-- The writes of an extern into its output slices, with bytes labelled `lb`. -/
partial def eFill (Λ₀ : LC) (ps args : Expr) (lb : Lab) (Λ : LC) : FM (LC × Expr) := do
  let c ← read
  let args ← whnf args
  let xs := args.getAppArgs
  let usz := mkConst ``Ty.usize
  let mk (Λ' : LC) := mkAppN (mkConst ``EFill)
    #[c.L, c.inst, Λ₀.gam, Λ₀.env, ps, args, lb.e, Λ.env, Λ'.env]
  let some n := args.getAppFn.constName? | throwError "internal error: not extern arguments"
  match n with
  | ``EArgs.nil => return (Λ, ← rule ``EFill.nil (mk Λ) #[])
  | ``EArgs.word | ``EArgs.bufIn | ``EArgs.bufOut =>
    let (Λ', h) ← eFill Λ₀ xs[1]! xs[3]! lb Λ
    let c' := if n == ``EArgs.word then ``EFill.word else if n == ``EArgs.bufIn then ``EFill.bufIn
      else ``EFill.bufOut
    return (Λ', ← rule c' (mk Λ') #[h])
  | ``EArgs.sliceOut =>
    let aty := mkApp2 (mkConst ``Ty.arr) (mkConst ``Ty.u8) xs[2]!
    let (a, lo) := (xs[3]!, xs[4]!)
    let (ra, ha) ← pread Λ aty a
    let la ← joinLs [← flat ra m!"an output slice", ← flat (← atomR Λ₀ usz lo).1 m!"a bound", lb]
    let ha' ← preadSub Λ aty a ra (.whole la) ha
    let (Λ₁, hw) ← pwrite Λ aty a (.whole la)
    let (Λ', hs) ← eFill Λ₀ xs[1]! xs[6]! lb Λ₁
    return (Λ', ← rule ``EFill.sliceOut (mk Λ')
      #[ha', ← atomW Λ₀ usz lo la, ← leProofE lb.e la.e, hw, hs])
  | ``EArgs.wordOut =>
    let (Λ₁, hw) ← pwrite Λ (mkConst ``Ty.u64) xs[2]! (.whole lb)
    let (Λ', hs) ← eFill Λ₀ xs[1]! xs[3]! lb Λ₁
    return (Λ', ← rule ``EFill.wordOut (mk Λ') #[hw, hs])
  | _ => throwError "internal error: not extern arguments"

/-- The tuple of the loop-carried variables, as a label. -/
partial def carryRead (Λ : LC) (ts cs : Expr) : FM (MRL × Expr) := do
  let c ← read
  let cs ← whnf cs
  let xs := cs.getAppArgs
  let tupTs := mkApp (mkConst ``Ty.tup) ts
  let mk (r : MRL) := do
    return mkAppN (mkConst ``CarryRead) #[c.L, c.inst, Λ.gam, Λ.env, ts, cs, ← rlE tupTs r]
  if cs.isAppOfArity ``Carry.nil 1 then
    let r := MRL.whole (← botLab)
    return (r, ← rule ``CarryRead.nil (← mk r) #[])
  let (t, ts', m, rest) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!)
  let (rr, hr) ← carryRead Λ ts' rest
  let r := MRL.pair t (mkApp (mkConst ``Ty.tup) ts') (← Λ.get (← memIdx m)) rr
  return (r, ← rule ``CarryRead.cons (← mk r) #[hr])

/-- Store values labelled `r` in the loop-carried variables. -/
partial def carryWB (Λ : LC) (ts cs : Expr) (r : MRL) : FM (LC × Expr) := do
  let c ← read
  let cs ← whnf cs
  let xs := cs.getAppArgs
  let tupTs := mkApp (mkConst ``Ty.tup) ts
  let mk (r : MRL) (Λ' : LC) := do
    return mkAppN (mkConst ``CarryWB) #[c.L, c.inst, Λ.gam, Λ.env, ts, cs, ← rlE tupTs r,
      Λ'.env]
  if cs.isAppOfArity ``Carry.nil 1 then return (Λ, ← rule ``CarryWB.nil (← mk r Λ) #[])
  let (t, ts', m, rest) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!)
  let rp ← splitPair t (mkApp (mkConst ``Ty.tup) ts') r
  let .pair _ _ r₁ r₂ := rp | throwError "internal error: carried values"
  let Λ₁ ← Λ.set (← memIdx m) r₁
  let (Λ', h) ← carryWB Λ₁ ts' rest r₂
  let h ← rule ``CarryWB.cons (← mk rp Λ') #[h]
  if rp.beq r then return (Λ', h)
  return (Λ', ← rule ``CarryWB.sub (← mk r Λ') #[← leProof tupTs r rp, h])

/-! ## Terms -/

def mkFlows (Λ : LC) (t : Expr) (pc : Lab) (e : Expr) (r : MRL) : FM Expr := do
  let c ← read
  return mkAppN (mkConst ``Flows) #[c.L, c.inst, c.pol, c.cap, Λ.gam, t, pc.e, Λ.env, e,
    ← rlE t r]

def subFlows (Λ : LC) (t : Expr) (pc : Lab) (e : Expr) (r r' : MRL) (h : Expr) : FM Expr := do
  if r.beq r' then return h
  rule ``Flows.sub (← mkFlows Λ t pc e r') #[h, ← leProof t r r']

def strLit (e : Expr) : MetaM String := do
  match ← whnf e with
  | .lit (.strVal s) => return s
  | e => throwError "internal error: not a string{indentExpr e}"

/-- A proof of `pol.find nameE = res`, where `nameE` is a call site's name and `name` the
declaration it names, and `res` gives the endorsement's two labels, by evaluation in the kernel. -/
def findProof (nameE : Expr) (name : String) (res : Option (Expr × Expr)) : FM Expr := do
  let c ← read
  let lhs ← mkAppM ``Policy.find #[c.pol, nameE]
  let enT := mkApp (mkConst ``Endorsement) c.L
  let rhs ← match res with
    | some (src, dst) => do
      pure (mkApp2 (mkConst ``Option.some [0]) enT
        (← mkAppOptM ``Endorsement.mk #[some c.L, some (mkStrLit name), some src, some dst]))
    | none => pure (mkApp (mkConst ``Option.none [0]) enT)
  mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)

/-- The last two components of a declaration name, such as `KReq.parseAt`. -/
def shortName (s : String) : String :=
  let cs := s.splitOn "."
  ".".intercalate (cs.drop (cs.length - 2))

/-- Refuse an endorser call under a context label above the least. -/
def endorserPc (pc : Lab) (name : String) : FM Unit := do
  let c ← read
  pcAtMost pc c.bot do
    return m!"the endorser `{shortName name}` is called under a test of data labelled \
      {← ppLab pc.e}{← srcPhrase pc c.bot}; an endorser may be called only where every test \
      before it is on data labelled {← ppLab c.bot}"

/-- Record that the derivation calls the endorser `name` in the body being walked. -/
def recordUse (name : String) : FM Unit := do
  let c ← read
  c.uses.modify fun us => if us.contains (name, c.site) then us else us.push (name, c.site)

/-- The names of the parameters of the `mp def` named `name`, in the order of the Core context. -/
def paramNames (name : String) : FM (List String) := do
  let some (.fn fi) := lookupEntry (← getEnv) name.toName | return []
  let n := fi.params.size
  return (List.range n).map fun j => (fi.params[n - 1 - j]!.1).toString

/-- A derivation of `LEnv.AtMost Λ src` for the labels `Λ` of the arguments of a call of the
endorser `name`, which refuses an argument above the bound `src` that the endorsement declares. -/
def atMost (Λ : LC) (src : Expr) (name : String) : FM Expr := do
  let c ← read
  let pn ← paramNames name
  for (r, j) in Λ.labs.zipIdx do
    if let some a ← aboveIn r src then
      let what := match pn[j]? with
        | some x => m!"the argument for parameter `{x}`"
        | none => m!"an argument"
      throwError "the endorser `{shortName name}` is declared for arguments labelled \
        {← ppLab src}, and {what} has label {← ppLab a.e}{← srcPhrase a src}"
  let rec go (tys : List Expr) (labs : List MRL) : FM (LC × Expr) := do
    match tys, labs with
    | t :: ts, r :: rs =>
      let (Λ', h) ← go ts rs
      let Λ'' ← Λ'.cons t r ""
      let target := mkAppN (mkConst ``LEnv.AtMost) #[c.L, c.inst, Λ''.gam, Λ''.env, src]
      return (Λ'', ← rule ``LEnv.AtMost.cons target #[← belowProof t r src, h])
    | _, _ =>
      let Λ' ← LC.nil
      let target := mkAppN (mkConst ``LEnv.AtMost) #[c.L, c.inst, Λ'.gam, Λ'.env, src]
      return (Λ', ← rule ``LEnv.AtMost.nil target #[])
  return (← go Λ.tys Λ.labs).2

/-! ## Calls cited from the callee's signature -/

/-- The flow signature of a function that `mp def` checked under a policy: the labels at which its
derivation `f.flows` is stated. A call whose arguments have labels at most `params` cites
`f.flows` through `Flows.callAt` or `Flows.callRefAt` instead of checking the callee's body. -/
structure FlowSig where
  pol : Expr
  /-- the ceiling on tests, a term of type `Option L` -/
  cap : Expr
  /-- the context label of `f.flows`, the highest at which a caller may cite it, or `none` when
  `f.flows` holds at every context label, which it does when `f` reaches no extern or endorser -/
  pcg : Option Expr
  /-- the labels of the parameters, in the order of the Core context -/
  params : List MRL
  pnames : List String
  /-- the label of the result, which for a function with `&mut` parameters is a pair with the
  labels of the values it hands back -/
  result : MRL
  /-- the number of variables of a generic function, for which `f.flows` is stated and over which
  the labels and the types in `params` and `result` are abstracted -/
  nvars : Nat := 0
  /-- whether the signature declares labels, in `Sec ℓ T` or in the types of its parameters; a
  call of a function that declares none is checked through the callee's body when an argument is
  above the least label -/
  labelled : Bool := true
  /-- the endorsements `f.flows` uses, each with the function whose body calls the endorser -/
  uses : Array (String × String) := #[]
  /-- for a signature that declares no labels, the signature of `f.flowsTop`, the derivation with
  every parameter at the policy's top label, which a caller cites when an argument is above the
  least label and `f`'s body is not visible to it -/
  top : Option FlowSig := none
deriving Inhabited

/-- Apply `f` to every term in a label. -/
partial def MRL.mapE (f : Expr → Expr) : MRL → MRL
  | .whole l => .whole { e := f l.e, srcs := l.srcs.map fun (s, e) => (s, f e) }
  | .pair a b p q => .pair (f a) (f b) (p.mapE f) (q.mapE f)
  | .fields t fs => .fields (f t) (fs.map fun (n, l, u, r) => (n, f l, f u, r.mapE f))

/-- The flow signatures of the functions checked as they are defined. -/
initialize flowSigs : SimplePersistentEnvExtension (Name × FlowSig) (NameMap FlowSig) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, s) => m.insert n s
    addImportedFn := fun as => as.foldl (fun m a => a.foldl (fun m (n, s) => m.insert n s) m) {}
  }

/-- Whether the caller's ceiling admits what the ceiling `capg` admits. -/
def capLeB (capg : Expr) : FM Bool := do
  let c ← read
  return (← normL (mkApp4 (mkConst ``capLe) c.L c.inst c.cap capg)).isConstOf ``Bool.true

/-- A proof of `capLe cap capg = true`, by evaluation in the kernel. -/
def capLeProof (capg : Expr) : FM Expr := do
  let c ← read
  mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true))
    (← mkEq (mkApp4 (mkConst ``capLe) c.L c.inst c.cap capg) (mkConst ``Bool.true))

/-- The callee whose body is `body`, with its signature, its derivation at the context label it
is cited at and a proof that `pc` is at most that label, when a call in context `pc` may cite the
derivation: the callee was checked under the same policy, at a context label at least `pc` or at
every one, and under a ceiling the caller's admits. A generic callee's derivation is cited at the
arguments of its instance. -/
def citable? (pc : Lab) (body : Expr) (top := false) :
    FM (Option (Name × FlowSig × Expr × Expr × Expr)) := do
  let c ← read
  let .const bn _ := body.getAppFn | return none
  let g := bn.getPrefix
  unless bn == g ++ `exp do return none
  let some sig := (flowSigs.getState (← getEnv)).find? g | return none
  let some sig := if top then sig.top else some sig | return none
  let args := body.getAppArgs
  unless args.size == sig.nvars do return none
  unless sig.pol == c.pol do return none
  unless ← capLeB sig.cap do return none
  -- the signature of a generic function at the arguments of the call
  let inst (e : Expr) : Expr := e.instantiateRev args
  let sig := { sig with params := sig.params.map (MRL.mapE inst), result := sig.result.mapE inst }
  let hg := mkAppN (mkConst (g ++ if top then `flowsTop else `flows)) args
  match sig.pcg with
  | none =>
    -- `g.flows` holds at every context label
    let hpc := mkApp3 (mkConst ``Lat.le_refl) c.L c.inst pc.e
    return some (g, sig, mkApp hg pc.e, pc.e, hpc)
  | some p =>
    unless c.seedBug == 2 || (← leB pc.e p) do
      -- a first run records the bound and goes on as if it held
      let some r := c.pcBounds | return none
      r.modify (·.push p)
    return some (g, sig, hg, p, ← leProofE pc.e p)

/-- Whether the body of a call, `g.exp` or an instance of it, is visible here, which it is when `g`
is defined in this module or in one imported with `import all`. -/
def bodyVisible (body : Expr) : MetaM Bool := do
  let some n := body.getAppFn.constName? | return true
  return ((← getEnv).find? n).any (·.value?.isSome)

/-- The derivation a call cites when its arguments are above the least label that the signature
of its callee `g`, which declares no labels, gives them: none when `g`'s body is visible, which the
checker then walks, and otherwise `g.flowsTop`, at the policy's top label. -/
def citeTop (pc : Lab) (body : Expr) (g : Name) :
    FM (Option (FlowSig × Expr × Expr)) := do
  if ← bodyVisible body then return none
  let some (_, sig, hg, _, hpc) ← citable? pc body (top := true)
    | throwError "an argument of `{g.componentsRev.head!}` is above the least label, which its \
        signature gives it, and the body of `{g.componentsRev.head!}` is in a module imported \
        without `all`, so the checker cites its derivation at the policy's top label, which \
        `{g.componentsRev.head!}` does not have"
  return some (sig, hg, hpc)

/-- Refuse an argument whose label `r` is above the label `rg` declared for the parameter `x` of
`g`. -/
def argAtMost (r rg : MRL) (x : String) (g : Name) : FM Unit := do
  if ← leR r rg then return
  let what := m!"the argument for parameter `{x}` of `{g.componentsRev.head!}`"
  let (some a, some b) := (← flat? r, ← flat? rg)
    | throwError "{what} has labels above the declared ones"
  throwError "{what} has label {← ppLab a.e}, above its declared label {← ppLab b.e}\
    {← srcPhrase a b.e}"

/-- `ArgsEnv Λ args Λg` with the callee's declared labels `decl`, each argument's label raised to
the declared one. -/
partial def argsTo (Λ : LC) (ps args : Expr) (decl : List MRL) (names : List String) (g : Name) :
    FM (LC × Expr) := do
  let c ← read
  let args ← whnf args
  if args.isAppOfArity ``Args.nil 1 then
    let Λ' ← LC.nil
    let target := mkAppN (mkConst ``ArgsEnv) #[c.L, c.inst, Λ.gam, Λ.env, ps, args, Λ'.env]
    return (Λ', ← rule ``ArgsEnv.nil target #[])
  let xs := args.getAppArgs
  let (t, ts, a, as) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!)
  let (r, ha) ← atomR Λ t a
  let rg := decl.headD r
  argAtMost r rg (names.headD "") g
  let ha ← subALab Λ t a r rg ha
  let (Λ', hs) ← argsTo Λ ts as decl.tail names.tail g
  let Λ'' ← Λ'.cons t rg (names.headD "")
  let target := mkAppN (mkConst ``ArgsEnv) #[c.L, c.inst, Λ.gam, Λ.env, ps, args, Λ''.env]
  return (Λ'', ← rule ``ArgsEnv.cons target #[ha, hs])

/-- `RArgsEnv D Λ args Λg` with the callee's declared labels `decl`. -/
partial def rargsTo (Λ : LC) (ps os args : Expr) (decl : List MRL) (names : List String)
    (g : Name) : FM (LC × Expr) := do
  let c ← read
  let args ← whnf args
  let xs := args.getAppArgs
  let some n := args.getAppFn.constName? | throwError "internal error: not arguments"
  let mk (Λ' : LC) := mkAppN (mkConst ``RArgsEnv)
    #[c.L, c.inst, Λ.gam, Λ.env, ps, os, args, Λ'.env]
  if n == ``RArgs.nil then
    let Λ' ← LC.nil
    return (Λ', ← rule ``RArgsEnv.nil (mk Λ') #[])
  let (t, ps', os', x, as) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!, xs[5]!)
  let own := n == ``RArgs.own
  let (r, h) ← if own then atomR Λ t x else pread Λ t x
  let rg := decl.headD r
  argAtMost r rg (names.headD "") g
  let h ← if own then subALab Λ t x r rg h else preadSub Λ t x r rg h
  let (Λ', hs) ← rargsTo Λ ps' os' as decl.tail names.tail g
  let Λ'' ← Λ'.cons t rg "a parameter"
  let c' := if own then ``RArgsEnv.own else if n == ``RArgs.shr then ``RArgsEnv.shr
    else ``RArgsEnv.mut
  return (Λ'', ← rule c' (mk Λ'') #[h, hs])

/-- The structure that the `Ty` term `t` is, with its fields, each with its name, its lens at the
arguments of the structure's parameters and its type, or `none` for any other type. -/
def structOf? (t : Expr) : MetaM (Option (Name × Array (Name × Expr × Expr))) := do
  let t' ← whnf t
  unless t'.isAppOfArity ``Ty.mk 2 do return none
  let some (.adt n _ _ iargs) ← exprToSTy t'.appFn!.appArg! | return none
  let some info := lookupAdt (← getEnv) n | return none
  let .struct fs _ := info.kind | return none
  let out ← fs.mapM fun f => do
    let l := mkAppN (mkConst f.lens) iargs
    let lty ← whnf (← inferType l)
    return (f.name, l, lty.appArg!)
  return some (n, out)

/-- The variable at position `j` of the context `ps`, a `Mem` term. -/
partial def memE (ps : List Expr) (j : Nat) : MetaM Expr := do
  match ps, j with
  | t :: varTypes, 0 => mkAppOptM ``Mem.here #[some t, some (tyListE varTypes)]
  | s :: varTypes, j + 1 =>
    let m ← memE varTypes j
    let t := (← whnf (← inferType m)).appFn!.appArg!
    mkAppOptM ``Mem.there #[some t, some s, some (tyListE varTypes), some m]
  | [], _ => throwError "internal error: no variable {j}"

/-- A derivation of `RL.Built c.build Λ' r` for the structure constructor `c` of the type `t`,
where the fields `fs` take the labels of the arguments in order. -/
def builtProof (t ps ctor : Expr) (Λ' : LC) (fs : List (String × Expr × Expr × MRL)) :
    FM Expr := do
  let c ← read
  let build ← mkAppM ``Ctor.build #[ctor]
  let rec go (fs : List (String × Expr × Expr × MRL)) (j : Nat) : FM Expr := do
    let target := mkAppN (mkConst ``RL.Built) #[c.L, c.inst, ps, t, build, Λ'.env, ← chainE t fs]
    match fs with
    | [] => rule ``RL.Built.any target #[]
    | (_, l, u, r) :: fs' =>
      let m ← memE Λ'.tys j
      let law ← withLocalDeclD `vs (mkApp (mkConst ``Env) ps) fun vs => do
        mkForallFVars #[vs] (← mkEq (← mkAppM ``Lens.get #[l, mkApp build vs])
          (mkAppN (mkConst ``Env.get) #[u, ps, vs, m]))
      rule ``RL.Built.field target #[← lawProof law, ← leProof u r r, ← go fs' (j + 1)]
  go fs 0

/-- Finishes the derivation of the node `e` of type `t`: its label is `r`, by the rule `cn` applied to the premises `prems`. -/
def nodeDone (pc : Lab) (Λ : LC) (e t : Expr) (r : MRL) (cn : Name) (prems : Array Expr) :
    FM (MRL × Expr) :=
  return (r, ← rule cn (← mkFlows Λ t pc e r) prems)

/-- The label of the tuple of a context's values. -/
partial def tupR (ps : Expr) (labs : List MRL) : FM MRL := do
  let ps ← whnf ps
  if ps.isAppOfArity ``List.cons 3 then
    let (t, ts) := (ps.appFn!.appArg!, ps.appArg!)
    return .pair t (mkApp (mkConst ``Ty.tup) ts) labs.head! (← tupR ts labs.tail)
  return .whole (← botLab)
def mkFlowsTup (Λ : LC) (t : Expr) (pc : Lab) (e : Expr) (Λ' : LC) : FM Expr := do
  let c ← read
  return mkAppN (mkConst ``Flows) #[c.L, c.inst, c.pol, c.cap, Λ.gam, t, pc.e, Λ.env,
    e, mkAppN (mkConst ``LEnv.toRL) #[c.L, c.inst, Λ'.gam, Λ'.env]]
def subFlowsRaw (_Λ : LC) (_t : Expr) (_pc : Lab) (_e : Expr) (_Λ' : LC) (_r : MRL) (h : Expr) :
    FM Expr := return h

mutual
/-- The label of a term and the derivation of its flow judgment. When the check fails, the terms
it was inside are recorded, innermost first, so that the error can be placed in the source. -/
partial def expr (pc : Lab) (Λ : LC) (e : Expr) : FM (MRL × Expr) := do
  try exprNode pc Λ e
  catch ex =>
    if let some r := (← read).errNodes then r.modify (·.push e)
    throw ex

/-- The label and derivation of the body of the function `name`, called with the labels `Λ'` under
the context label `pc`. A body walked once at the same labels in the same check is not walked again,
since its derivation is the same. -/
partial def walkBody (pc : Lab) (Λ' : LC) (body : Expr) (name : String) : FM (MRL × Expr) := do
  let c ← read
  let key := (body, pc.e, Λ'.env)
  if let some r := (← c.memo.get)[key]? then return r
  let r ← withReader ({ · with site := name }) (expr pc Λ' body)
  c.memo.modify (·.insert key r)
  return r

/-- The rule of the judgment for the term `e`, by its head constructor. -/
partial def exprNode (pc : Lab) (Λ : LC) (e : Expr) : FM (MRL × Expr) := do
  let c ← read
  let e ← whnf e
  let xs := e.getAppArgs
  let some n := e.getAppFn.constName? | throwError "internal error: not a Core term{indentExpr e}"
  let u64 := mkConst ``Ty.u64
  let usz := mkConst ``Ty.usize
  let done (t : Expr) (r : MRL) (cn : Name) (prems : Array Expr) : FM (MRL × Expr) := do
    return (r, ← rule cn (← mkFlows Λ t pc e r) prems)
  match n with
  | ``Exp.atom =>
    let (r, h) ← atomR Λ xs[2]! xs[3]!
    done xs[2]! r ``Flows.atom #[h]
  | ``Exp.let_ =>
    let (s, t, e₁, e₂) := (xs[2]!, xs[3]!, xs[4]!, xs[5]!)
    let (r₁, h₁) ← expr pc Λ e₁
    let (r₂, h₂) ← expr pc (← Λ.cons s r₁ "a local") e₂
    done t r₂ ``Flows.let_ #[h₁, h₂]
  | ``Exp.ite =>
    let (t, cnd, e₁, e₂) := (xs[2]!, xs[3]!, xs[4]!, xs[5]!)
    let lc ← flat (← atomR Λ (mkConst ``Ty.bool) cnd).1 m!"a test"
    ctCheck lc "a test"
    let pc' ← joinL pc lc
    let (r₁, h₁) ← expr pc' Λ e₁
    let (r₂, h₂) ← expr pc' Λ e₂
    let r ← if c.seedBug == 1 then joinR r₁ r₂ else raise (← joinR r₁ r₂) lc
    done t r ``Flows.ite #[← atomW Λ (mkConst ``Ty.bool) cnd lc, ← capProof lc,
      ← subFlows Λ t pc' e₁ r₁ r h₁, ← subFlows Λ t pc' e₂ r₂ r h₂,
      ← leProof t (.whole lc) r]
  | ``Exp.prim =>
    let pr ← whnf xs[4]!
    let (l, h) ← argsLe Λ xs[2]! xs[5]! m!"an operation"
    if pr.isConstOf ``Prim.udiv || pr.isConstOf ``Prim.umod || pr.isConstOf ``Prim.udivNz ||
        pr.isConstOf ``Prim.umodNz then ctCheck l "a division"
    done xs[3]! (.whole l) ``Flows.prim #[h]
  | ``Exp.callB => exprCallB pc Λ e
  | ``Exp.ok | ``Exp.err =>
    let (ty, a) := if n == ``Exp.ok then (xs[3]!, xs[4]!) else (xs[2]!, xs[4]!)
    let rt := mkApp2 (mkConst ``Ty.result) xs[2]! xs[3]!
    let l ← flat (← atomR Λ ty a).1 m!"a result"
    done rt (.whole l) (if n == ``Exp.ok then ``Flows.ok else ``Flows.err) #[← atomW Λ ty a l]
  | ``Exp.match_ => exprMatch_ pc Λ e
  | ``Exp.case => exprCase pc Λ e
  | ``Exp.ext | ``Exp.extMut => exprExt pc Λ e
  | ``Exp.mk => exprMk pc Λ e
  | ``Exp.read =>
    let (r, h) ← pread Λ xs[2]! xs[3]!
    done xs[2]! r ``Flows.read #[h]
  | ``Exp.assign =>
    let (t, u, p, a, k) := (xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[6]!)
    let (ra, ha) ← atomR Λ t a
    let (Λ', hw) ← pwrite Λ t p ra
    let (rk, hk) ← expr pc Λ' k
    done u rk ``Flows.assign #[ha, hw, hk]
  | ``Exp.put => exprPut pc Λ e
  | ``Exp.take =>
    let (t, nn, u, p, i, k) := (xs[2]!, xs[3]!, xs[4]!, xs[6]!, xs[7]!, xs[8]!)
    let st := mkApp2 (mkConst ``Ty.slots) t nn
    let (rp, hp) ← pread Λ st p
    let l ← joinL (← flat rp m!"a cell") (← flat (← atomR Λ usz i).1 m!"an index")
    let (Λ', hw) ← pwrite Λ st p (.whole l)
    let (rk, hk) ← expr pc (← Λ'.cons t (.whole l) "a cell's value") k
    done u rk ``Flows.take #[← preadSub Λ st p rp (.whole l) hp, ← atomW Λ usz i l, hw, hk]
  | ``Exp.borrowShr =>
    let (t, u, v, p, body, k) := (xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[6]!, xs[7]!)
    let (rp, hp) ← pread Λ t p
    let (rb, hb) ← expr pc (← Λ.cons t rp "a borrow") body
    let (rk, hk) ← expr pc (← Λ.cons u rb "a borrow's result") k
    done v rk ``Flows.borrowShr #[hp, hb, hk]
  | ``Exp.borrowMut => exprBorrowMut pc Λ e
  | ``Exp.borrowMut2 => exprBorrowMut2 pc Λ e
  | ``Exp.callRefB => exprCallRefB pc Λ e
  | ``Exp.guard =>
    let g ← whnf xs[2]!
    let gx := g.getAppArgs
    let l ← pcheckLab Λ gx[2]!
    let rt := mkApp2 (mkConst ``Ty.result) (mkConst ``Ty.unit) (mkConst ``Ty.unit)
    done rt (.whole l) ``Flows.guard #[← pcheck Λ gx[1]! gx[2]! l]
  | ``Exp.loop => exprLoop pc Λ e
  | _ =>
    -- A body that another module keeps private reduces no further.
    if ((← getEnv).find? n).any (·.value?.isNone) then
      throwError "the body of `{n}` is private to its module, and the flow checker walks it \
        because the function has no flow derivation it can cite; import its module with \
        `import all`{indentExpr e}"
    throwError "internal error: not a Core term{indentExpr e}"

/-- A call of a function by its site name. The call is cited from the callee's signature when its flow derivation is visible, and the callee's body is walked otherwise. -/
partial def exprCallB (pc : Lab) (Λ : LC) (e : Expr) : FM (MRL × Expr) := do
  let xs := e.getAppArgs
  let c ← read
  let done := nodeDone pc Λ e
  let (ps, t, nameE, body, args) := (xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[6]!)
  -- the callee's declaration, which the policy names and messages show
  let name := siteBase (← siteNameShow nameE)
  if let some (g, sig, hg, _, hpc) ← citable? pc body then
    -- a callee whose signature declares no labels is walked when an argument is above them, or
    -- cited at the top label when its body is not visible
    let cited ← try some <$> argsTo Λ ps args sig.params sig.pnames g
      catch ex => if sig.labelled then throw ex else pure none
    let cited ← match cited with
      | some x => pure (some (x, sig, hg, hpc))
      | none => match ← citeTop pc body g with
        | some (sigT, hgT, hpcT) =>
          pure (some (← argsTo Λ ps args sigT.params sigT.pnames g, sigT, hgT, hpcT))
        | none => pure none
    if let some ((Λg, ha), sig, hg, hpc) := cited then
      for u in sig.uses do c.uses.modify fun us => if us.contains u then us else us.push u
      match c.endorse.lookup name with
      | none =>
        return ← done t sig.result ``Flows.callAt #[← findProof nameE name none, ha, hg, hpc,
          ← capLeProof sig.cap]
      | some (src, dst) =>
        endorserPc pc name
        let hs ← atMost Λg src name
        recordUse name
        let l : Lab := { e := dst, srcs := [(s!"the result of endorser `{shortName name}`", dst)] }
        return ← done t (.whole l) ``Flows.callEAt #[← findProof nameE name (some (src, dst)),
          ← leProofE pc.e c.bot, ha, hs, hg, hpc, ← capLeProof sig.cap]
  let (Λ', ha) ← argsEnv Λ ps args []
  let (rb, hb) ← walkBody pc Λ' body name
  match c.endorse.lookup name with
  | none => done t rb ``Flows.callB #[← findProof nameE name none, ha, hb]
  | some (src, dst) =>
    endorserPc pc name
    let hs ← atMost Λ' src name
    recordUse name
    let l : Lab := { e := dst, srcs := [(s!"the result of endorser `{shortName name}`", dst)] }
    done t (.whole l) ``Flows.callE #[← findProof nameE name (some (src, dst)),
      ← leProofE pc.e c.bot, ha, hs, hb]

/-- A match on a `Result` value. Both arms run under the label of the scrutinee. -/
partial def exprMatch_ (pc : Lab) (Λ : LC) (e : Expr) : FM (MRL × Expr) := do
  let xs := e.getAppArgs
  let done := nodeDone pc Λ e
  let (ε, α, t, s, eE, eO) := (xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[6]!, xs[7]!)
  let rt := mkApp2 (mkConst ``Ty.result) ε α
  let ls ← flat (← atomR Λ rt s).1 m!"a match"
  ctCheck ls "a match"
  let pc' ← joinL pc ls
  let (rE, hE) ← expr pc' (← Λ.cons ε (.whole ls) "a payload") eE
  let (rO, hO) ← expr pc' (← Λ.cons α (.whole ls) "a payload") eO
  let r ← raise (← joinR rE rO) ls
  done t r ``Flows.match_ #[← atomW Λ rt s ls, ← capProof ls,
    ← subFlows (← Λ.cons ε (.whole ls) "") t pc' eE rE r hE,
    ← subFlows (← Λ.cons α (.whole ls) "") t pc' eO rO r hO, ← leProof t (.whole ls) r]

/-- A match on a sum value. Both arms run under the label of the scrutinee. -/
partial def exprCase (pc : Lab) (Λ : LC) (e : Expr) : FM (MRL × Expr) := do
  let xs := e.getAppArgs
  let done := nodeDone pc Λ e
  let (ty, p, q, u, s, eP, eQ) := (xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[6]!, xs[8]!, xs[9]!)
  let ls ← flat (← atomR Λ ty s).1 m!"a match"
  ctCheck ls "a match"
  let pc' ← joinL pc ls
  let ΛP ← Λ.cons p (.whole ls) "a payload"
  let ΛQ ← Λ.cons q (.whole ls) "a payload"
  let (rP, hP) ← expr pc' ΛP eP
  let (rQ, hQ) ← expr pc' ΛQ eQ
  let r ← raise (← joinR rP rQ) ls
  done u r ``Flows.case #[← atomW Λ ty s ls, ← capProof ls, ← subFlows ΛP u pc' eP rP r hP,
    ← subFlows ΛQ u pc' eQ rQ r hQ, ← leProof u (.whole ls) r]

/-- A call of an extern symbol. The argument labels and the context label must be at most the symbol's sink label. -/
partial def exprExt (pc : Lab) (Λ : LC) (e : Expr) : FM (MRL × Expr) := do
  let xs := e.getAppArgs
  let c ← read
  let u64 := mkConst ``Ty.u64
  let some n := e.getAppFn.constName? | throwError "internal error: not a Core term{indentExpr e}"
  let done := nodeDone pc Λ e
  let isMut := n == ``Exp.extMut
  let (sig, args) := if isMut then (xs[3]!, xs[4]!) else (xs[2]!, xs[3]!)
  let sym ← strLit (mkApp (mkConst ``ExtSig.sym) sig)
  let nr := (← whnf (mkApp (mkConst ``ExtSig.noreturn) sig)).isConstOf ``Bool.true
  let ps := mkApp (mkConst ``ExtSig.params) sig
  let (sink, res, out) ← extLabs sym
  let la ← eInLab Λ args
  unless ← leB la.e sink.e do
    throwError "the extern \"{sym}\" receives data labelled {← ppLab la.e} at its sink, which \
      is labelled {← ppLab sink.e}{← srcPhrase la sink.e}"
  pcAtMost pc sink.e do
    return m!"the extern \"{sym}\" is called under a test of data labelled \
      {← ppLab pc.e}, above its sink, which is labelled {← ppLab sink.e}{← srcPhrase pc sink.e}"
  if nr then
    pcAtMost pc c.bot do
      return m!"the extern \"{sym}\" ends the program under a test of data labelled \
        {← ppLab pc.e}{← srcPhrase pc c.bot}"
  let hin ← eIn Λ ps args la
  let pcBot ← mkEq (mkApp4 (mkConst ``Lat.le) c.L c.inst pc.e c.bot) (mkConst ``Bool.true)
  let hnr ← if nr then mkAppOptM ``nr_of #[some sig, some pcBot, some (← leProofE pc.e c.bot)]
    else mkAppOptM ``nr_of_false #[some sig, some pcBot, some (← mkEqRefl (mkConst ``Bool.false))]
  if !isMut then
    let r := MRL.whole (← joinLs [sink, res, out])
    done u64 r ``Flows.ext #[hin, ← leProofE la.e sink.e, ← leProofE pc.e sink.e, hnr]
  else
    let (Λ', hf) ← eFill Λ ps args (← joinL sink out) Λ
    let (rk, hk) ← expr pc (← Λ'.cons u64 (.whole (← joinL sink res)) "an extern result") xs[5]!
    done xs[2]! rk ``Flows.extMut #[hin, ← leProofE la.e sink.e, ← leProofE pc.e sink.e, hnr,
      hf, hk]

/-- A constructor application. A tuple or pair keeps the labels of its arguments, a structure keeps them field by field, and any other value takes their join. -/
partial def exprMk (pc : Lab) (Λ : LC) (e : Expr) : FM (MRL × Expr) := do
  let xs := e.getAppArgs
  let done := nodeDone pc Λ e
  let (ps, t, ctor, args) := (xs[2]!, xs[3]!, xs[4]!, xs[5]!)
  let ps' ← whnf ps
  if ps'.isAppOfArity ``List.cons 3 then
    let (t₀, ts) := (ps'.appFn!.appArg!, ps'.appArg!)
    if ← isDefEq ctor (mkApp2 (mkConst ``Ctor.tupMk) t₀ ts) then
      let (Λ', ha) ← argsEnv Λ ps args []
      let r ← tupR ps Λ'.labs
      let h ← rule ``Flows.mkTup (← mkFlowsTup Λ t pc e Λ') #[ha]
      return (r, ← subFlowsRaw Λ t pc e Λ' r h)
    let ts' ← whnf ts
    if ts'.isAppOfArity ``List.cons 3 then
      let t₁ := ts'.appFn!.appArg!
      if ← isDefEq ctor (mkApp2 (mkConst ``Ctor.pairMk) t₀ t₁) then
        let (Λ', ha) ← argsEnv Λ ps args []
        let r := MRL.pair t₀ t₁ (← Λ'.get 0) (← Λ'.get 1)
        return ← done t r ``Flows.mkPair #[ha]
  -- a structure built from an argument labelled field by field is labelled field by field
  let (Λ', ha) ← argsEnv Λ ps args []
  if Λ'.labs.any (fun | .fields .. => true | _ => false) then
    if let some (_, fs) ← structOf? t then
      if fs.size == Λ'.labs.length then
        let fsL := (fs.toList.zip Λ'.labs).map fun ((f, l, u), r) => (f.toString, l, u, r)
        return ← done t (.fields t fsL) ``Flows.mkFields #[ha, ← builtProof t ps ctor Λ' fsL]
  let (l, h) ← argsLe Λ ps args m!"a constructor"
  done t (.whole l) ``Flows.mk #[h]

/-- A write of one cell of a slots value. The old label, the index and the written value join into the new label of the place. -/
partial def exprPut (pc : Lab) (Λ : LC) (e : Expr) : FM (MRL × Expr) := do
  let xs := e.getAppArgs
  let usz := mkConst ``Ty.usize
  let done := nodeDone pc Λ e
  let (t, nn, u, p, i, a, k) := (xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[6]!, xs[7]!, xs[8]!)
  let st := mkApp2 (mkConst ``Ty.slots) t nn
  let (rp, hp) ← pread Λ st p
  let l ← joinLs [← flat rp m!"a cell write", ← flat (← atomR Λ usz i).1 m!"an index",
    ← flat (← atomR Λ t a).1 m!"a cell write"]
  let (Λ', hw) ← pwrite Λ st p (.whole l)
  let (rk, hk) ← expr pc Λ' k
  done u rk ``Flows.put #[← preadSub Λ st p rp (.whole l) hp, ← atomW Λ usz i l,
    ← atomW Λ t a l, hw, hk]

/-- A mutable borrow. The body runs on the place's label, and the place takes the label of the borrowed value afterwards. -/
partial def exprBorrowMut (pc : Lab) (Λ : LC) (e : Expr) : FM (MRL × Expr) := do
  let xs := e.getAppArgs
  let done := nodeDone pc Λ e
  let (t, u, v, p, body, k) := (xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[6]!, xs[7]!)
  let (rp, hp) ← pread Λ t p
  let Λb ← Λ.cons t rp "a borrow"
  let (rb, hb) ← expr pc Λb body
  let pt := mkApp2 (mkConst ``Ty.pair) u t
  let rb' ← splitPair u t rb
  let .pair _ _ ru rt := rb' | throwError "internal error: borrow"
  let hb' ← subFlows Λb pt pc body rb rb' hb
  let (Λ', hw) ← pwrite Λ t p rt
  let (rk, hk) ← expr pc (← Λ'.cons u ru "a borrow's result") k
  done v rk ``Flows.borrowMut #[hp, hb', hw, hk]

/-- A mutable borrow of two places. Each reference starts at the label of its component of the
place, and the place takes the labels of the two final values afterwards. -/
partial def exprBorrowMut2 (pc : Lab) (Λ : LC) (e : Expr) : FM (MRL × Expr) := do
  let xs := e.getAppArgs
  let done := nodeDone pc Λ e
  let (t, u, v, p, body, k) := (xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[6]!, xs[7]!)
  let tt := mkApp2 (mkConst ``Ty.pair) t t
  -- the place's label, split into the labels of its two components
  let (rp, hp) ← pread Λ tt p
  let rp' ← splitPair t t rp
  let .pair _ _ r₁ r₂ := rp' | throwError "internal error: borrow of two places"
  let Λb ← (← Λ.cons t r₁ "a borrow").cons t r₂ "a borrow"
  -- the body's result and the hand-back pair
  let (rb, hb) ← expr pc Λb body
  let pt := mkApp2 (mkConst ``Ty.pair) u tt
  let rb' ← splitPair u tt rb
  let .pair _ _ ru rt := rb' | throwError "internal error: borrow of two places"
  let hb' ← subFlows Λb pt pc body rb rb' hb
  let (Λ', hw) ← pwrite Λ tt p rt
  let (rk, hk) ← expr pc (← Λ'.cons u ru "a borrow's result") k
  done v rk ``Flows.borrowMut2 #[hp, ← leProof tt rp rp', hb', hw, hk]

/-- A call with reference arguments. It is as `callB`, and the hand-back values of the references get the callee's result labels. -/
partial def exprCallRefB (pc : Lab) (Λ : LC) (e : Expr) : FM (MRL × Expr) := do
  let xs := e.getAppArgs
  let c ← read
  let done := nodeDone pc Λ e
  let (ps, os, t, u, nameE, body, args, k) :=
    (xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[6]!, xs[8]!, xs[9]!, xs[10]!)
  -- the callee's declaration, which the policy names and messages show
  let name := siteBase (← siteNameShow nameE)
  if let some (g, sig, hg, _, hpc) ← citable? pc body then
    -- a callee whose signature declares no labels is walked when an argument is above them, or
    -- cited at the top label when its body is not visible
    let cited ← try some <$> rargsTo Λ ps os args sig.params sig.pnames g
      catch ex => if sig.labelled then throw ex else pure none
    let cited ← match cited with
      | some x => pure (some (x, sig, hg, hpc))
      | none => match ← citeTop pc body g with
        | some (sigT, hgT, hpcT) =>
          pure (some (← rargsTo Λ ps os args sigT.params sigT.pnames g, sigT, hgT, hpcT))
        | none => pure none
    if let some ((Λg, ha), sig, hg, hpc) := cited then
      for u in sig.uses do c.uses.modify fun us => if us.contains u then us else us.push u
      match c.endorse.lookup name with
      | none =>
        let .pair _ _ rr ro := sig.result | throwError "internal error: hand-back of `{g}`"
        let (Λ', hw) ← rargsWB Λ ps os args ro
        let (rk, hk) ← expr pc (← Λ'.cons t rr "a call's result") k
        return ← done u rk ``Flows.callRefAt #[← findProof nameE name none, ha, hg, hpc,
          ← capLeProof sig.cap, hw, hk]
      | some (src, dst) =>
        endorserPc pc name
        let hs ← atMost Λg src name
        recordUse name
        let l : Lab := { e := dst, srcs := [(s!"the result of endorser `{shortName name}`", dst)] }
        let (Λ', hw) ← rargsWB Λ ps os args (.whole l)
        let (rk, hk) ← expr pc (← Λ'.cons t (.whole l) "an endorsed value") k
        return ← done u rk ``Flows.callRefEAt #[← findProof nameE name (some (src, dst)),
          ← leProofE pc.e c.bot, ha, hs, hg, hpc, ← capLeProof sig.cap, hw, hk]
  let (Λb, ha) ← rargsEnv Λ ps os args
  let (rb, hb) ← walkBody pc Λb body name
  let tupOs := mkApp (mkConst ``Ty.tup) os
  match c.endorse.lookup name with
  | none =>
    let rb' ← splitPair t tupOs rb
    let .pair _ _ rr ro := rb' | throwError "internal error: hand-back"
    let hb' ← subFlows Λb (mkApp2 (mkConst ``Ty.pair) t tupOs) pc body rb rb' hb
    let (Λ', hw) ← rargsWB Λ ps os args ro
    let (rk, hk) ← expr pc (← Λ'.cons t rr "a call's result") k
    done u rk ``Flows.callRefB #[← findProof nameE name none, ha, hb', hw, hk]
  | some (src, dst) =>
    endorserPc pc name
    let hs ← atMost Λb src name
    recordUse name
    let l : Lab := { e := dst, srcs := [(s!"the result of endorser `{shortName name}`", dst)] }
    let (Λ', hw) ← rargsWB Λ ps os args (.whole l)
    let (rk, hk) ← expr pc (← Λ'.cons t (.whole l) "an endorsed value") k
    done u rk ``Flows.callRefE #[← findProof nameE name (some (src, dst)), ← leProofE pc.e c.bot, ha,
      hs, hb, hw, hk]

/-- A loop. The labels of the loop condition, the accumulator and the carried state are iterated to a fixed point before the derivation is built. -/
partial def exprLoop (pc : Lab) (Λ : LC) (e : Expr) : FM (MRL × Expr) := do
  let xs := e.getAppArgs
  let usz := mkConst ``Ty.usize
  let done := nodeDone pc Λ e
  let (ts, s, u, cs, init, cnd, body, k) :=
    (xs[2]!, xs[3]!, xs[4]!, xs[6]!, xs[7]!, xs[8]!, xs[9]!, xs[10]!)
  let tupTs := mkApp (mkConst ``Ty.tup) ts
  let pt := mkApp2 (mkConst ``Ty.pair) s tupTs
  let (ra0, hi0) ← atomR Λ s init
  let (rc0, hcr) ← carryRead Λ ts cs
  let mut lc ← botLab
  let mut ra := ra0
  let mut rc := rc0
  let mut fuel := 12
  repeat
    if fuel == 0 then throwError "the labels of a loop do not settle"
    fuel := fuel - 1
    let (Λi, _) ← carryWB Λ ts cs rc
    let Λb ← (← Λi.cons s ra "a loop's accumulator").cons usz (.whole (← botLab)) "a counter"
    let pc' ← joinL pc lc
    let (rcnd, _) ← expr pc' Λb cnd
    let lc' ← joinL lc (← flat rcnd m!"a loop condition")
    let (rb, _) ← expr pc' Λb body
    let .pair _ _ rba rbc ← splitPair s tupTs rb | throwError "internal error: loop body"
    let ra' ← raise (← joinR ra rba) lc'
    let rc' ← raise (← joinR rc rbc) lc'
    if lc'.e == lc.e && ra'.beq ra && rc'.beq rc then break
    (lc, ra, rc) := (lc', ra', rc')
  ctCheck lc "a loop condition"
  let (Λi, hcw) ← carryWB Λ ts cs rc
  let Λb ← (← Λi.cons s ra "a loop's accumulator").cons usz (.whole (← botLab)) "a counter"
  let pc' ← joinL pc lc
  let (rcnd, hc) ← expr pc' Λb cnd
  let (rb, hb) ← expr pc' Λb body
  let (rk, hk) ← expr pc (← Λi.cons s ra "a loop's result") k
  done u rk ``Flows.loop #[← subALab Λ s init ra0 ra hi0, hcr, ← leProof tupTs rc0 rc, hcw,
    ← capProof lc,
    ← subFlows Λb (mkConst ``Ty.bool) pc' cnd rcnd (.whole lc) hc,
    ← subFlows Λb pt pc' body rb (.pair s tupTs ra rc) hb,
    ← leProof s (.whole lc) ra, ← leProof tupTs (.whole lc) rc, hk]

end

/-! ## The result -/

/-- The labels in `r` that are not at most the corresponding labels in `r'`, each with the path of
fields that leads to it, the label and the declared label. -/
partial def badLeaves (r r' : MRL) (path : String) : FM (Array (String × Lab × Lab)) := do
  let sub (n : String) : String := if path.isEmpty then n else s!"{path}.{n}"
  match r, r' with
  | .fields _ fs, .fields _ gs =>
    let mut out := #[]
    for ((n, _, _, a), (_, _, _, b)) in fs.zip gs do out := out ++ (← badLeaves a b (sub n))
    return out
  | .whole a, .fields _ gs =>
    let mut out := #[]
    for (n, _, _, b) in gs do out := out ++ (← badLeaves (.whole a) b (sub n))
    return out
  | _, _ =>
    if ← leR r r' then return #[]
    let c ← read
    let a := (← flat? r).getD { e := c.bot }
    let b := (← flat? r').getD { e := c.bot }
    return #[(path, a, b)]

/-- Check that the label `r` of what a function hands back is at most the declared `r'`, naming the
first part that is not, with the sources of its data. `descs` names the parts of a pair from the
left. An error is placed at the syntax that `refs` gives for its part, in the order of `descs`. -/
partial def checkLe (r r' : MRL) (desc : String) (descs : List String)
    (refs : List Syntax := []) : FM Unit := do
  match r, r' with
  | .pair _ _ p q, .pair _ _ p' q' =>
    checkLe p p' (descs.headD desc) [] refs.head?.toList
    checkLe q q' desc descs.tail refs.tail
  | _, _ =>
  withRef (refs.headD (← getRef)) do
  let bad ← badLeaves r r' ""
  let some (f, a, b) := bad[0]? | return
  if f.isEmpty then
    throwError "{desc} has label {← ppLab a.e} when the function returns, above its declared \
      label {← ppLab b.e}{← srcPhrase a b.e}"
  if bad.size == 1 then
    throwError "field `{f}` of {desc} has label {← ppLab a.e} when the function returns, \
      above its declared label {← ppLab b.e}{← srcPhrase a b.e}"
  let names := ", ".intercalate (bad.toList.map fun (f, _, _) => s!"`{f}`")
  let all ← joinLs (bad.toList.map (·.2.1))
  throwError "fields {names} of {desc} have labels above their declared labels when the \
      function returns; the first, `{f}`, has label {← ppLab a.e} and is declared \
      {← ppLab b.e}{← srcPhrase all b.e}"

/-! ## `mp flow` -/

register_option mp.flow.maxHeartbeats : Nat := {
  defValue := 1000000
  descr := "the heartbeats, in thousands, that the flow check of an `mp def` or `mp program` under \
    `mp policy` may take, apart from those of the rest of the command"
}

/-- `trace.mp.flow` reports the time and heartbeats of each check made under `mp policy`. -/
initialize registerTraceClass `mp.flow

/-- Run the flow check `x` with a heartbeat budget of its own, `mp.flow.maxHeartbeats`. -/
def withFlowBudget {α : Type} (x : TermElabM α) : TermElabM α := do
  let n := mp.flow.maxHeartbeats.get (← getOptions)
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := n * 1000 })
    (withCurrHeartbeats x)

register_option mp.flow.seedBug : Nat := {
  defValue := 0
  descr := "test only: 1 makes the flow checker forget to raise the result of an `if` by the \
    label of its condition, 2 makes it cite a callee's derivation under a context label above \
    the callee's, 3 makes it treat as an endorser every function that any `mp policy` declares \
    one, and 4 makes it give a field of a structure labelled field by field the least label, so \
    that the kernel rejects the derivation it builds"
}

declare_syntax_cat flowBinder
/-- `(x : ℓ)` labels the parameter `x` with `ℓ`. -/
syntax "(" ident " : " term ")" : flowBinder
/-- `{r : f := ℓ, …}` labels the fields of the structure parameter `r`. -/
syntax "{" ident " : " sepBy1(ident " := " term, ", ") "}" : flowBinder

/-- `mp flow f under pol (x : ℓ) … {r : f₁ := ℓ₁, …} returns ℓ` checks the flows of `f`, and
`mp flow f under pol constant_time b …` also bounds the label of every test by `b`. -/
syntax (name := mpFlow) (docComment)? mpKw &"flow " ident &" under " term:max
  (&" constant_time " term:max)? flowBinder* (&" returns " term:max)? : command

/-- `mp flow program p under pol {r : f₁ := ℓ₁, …}` checks the flows of the program `p`. -/
syntax (name := mpFlowProgram) (docComment)? mpKw &"flow " &"program " ident &" under " term:max
  flowBinder : command

/-- The endorsements that the policy `pol` lists, each as the endorser's name and its two labels,
normalised. -/
def policyEndorse (L pol : Expr) : MetaM (List (String × Expr × Expr)) := do
  let rec go (es : Expr) (fuel : Nat) : MetaM (List (String × Expr × Expr)) := do
    let es ← whnf es
    match fuel with
    | 0 => return []
    | fuel + 1 =>
    if es.isAppOfArity ``List.cons 3 then
      let p ← whnf es.appFn!.appArg!
      unless p.isAppOfArity ``Endorsement.mk 4 do throwError "internal error: not an endorsement"
      let xs := p.getAppArgs
      return (← strLit xs[1]!, ← normL xs[2]!, ← normL xs[3]!) :: (← go es.appArg! fuel)
    return []
  go (mkApp2 (mkConst ``Policy.endorse) L pol) 1000

/-- The policy's lattice, its `Lat` instance and its endorsements, each of which must be declared
by `mp policy … endorse … because`. -/
def elabPolicy (stx : Syntax) : TermElabM (Expr × Expr × Expr × List (String × Expr × Expr)) := do
  let pol ← instantiateMVars (← Term.elabTerm stx none)
  Term.synthesizeSyntheticMVarsNoPostponing
  let pol ← instantiateMVars pol
  let ty ← whnf (← inferType pol)
  unless ty.isAppOfArity ``Policy 1 do throwErrorAt stx "expected a `Flow.Policy L`, got{indentExpr ty}"
  let L := ty.appArg!
  let inst ← synthInstance (mkApp (mkConst ``Lat) L)
  let endorse ← policyEndorse L pol
  let env ← getEnv
  for (name, src, dst) in endorse do
    let some d := Endorse.findDecl env name src dst
      | throwErrorAt stx "the policy lists `{name}` as an endorser from {← ppExpr src} to \
          {← ppExpr dst}, but no `mp policy … endorse … because` declares that endorsement"
    if d.pending && env.contains d.fn then
      throwErrorAt stx "`{name}` was declared an endorser before it was defined, and it was \
        defined with no policy in force, so its declaration is not checked"
  if mp.flow.seedBug.get (← getOptions) == 3 then
    -- the seeded hole: every declared endorsement over this lattice counts
    let mut extra := endorse
    for d in Endorse.endorseDecls.getState env do
      if extra.any (·.1 == d.fn.toString) then continue
      if ← isDefEq (← inferType d.src) L then extra := extra ++ [(d.fn.toString, d.src, d.dst)]
    return (pol, L, inst, extra)
  return (pol, L, inst, endorse)

/-- The labels that the fields of the structure `sn` declare with `Sec ℓ T`, by field name, or
`none` when no field has one. -/
def secFields? (sn : Name) (L : Expr) : MetaM (Option (Array (Name × Option Expr))) := do
  let env ← getEnv
  let some info := getStructureInfo? env sn | return none
  let mut out : Array (Name × Option Expr) := #[]
  let mut any := false
  for f in info.fieldNames do
    let some ci := env.find? (sn ++ f) | continue
    let l? ← forallTelescope ci.type fun _ b => do
      unless b.isAppOfArity ``Sec 4 do return none
      unless ← isDefEq (b.getArg! 0) L do
        throwError "field `{f}` of `{sn}` has a label of type{indentExpr (b.getArg! 0)}\nbut the \
          policy in force labels with{indentExpr L}"
      return some (← normL (b.getArg! 2))
    if l?.isSome then any := true
    out := out ++ #[(f, l?)]
  return if any then some out else none

/-- The label written `l`, a term of the lattice `L`, normalised. -/
def elabLabel (l : Syntax) (L : Expr) : TermElabM Expr := do
  let e ← Term.elabTermEnsuringType l L
  Term.synthesizeSyntheticMVarsNoPostponing
  normL (← instantiateMVars e)

/-- The label of a value of the type `t`, a `Ty` term, field by field, when its structure or a
structure in one of its fields declares a field of type `Sec ℓ T`, and otherwise `none`. A field of
type `Sec ℓ S` for a structure `S` that labels its own fields has those labels raised by `ℓ`, and
every other field has the least label. `what` names the value in the sources of the labels. -/
partial def tyLabel (t : Expr) (what : String) (depth : Nat := 0) : FM (Option MRL) := do
  let c ← read
  if depth > 16 then return none
  let some (sn, fs) ← structOf? t | return none
  let fl := (← secFields? sn c.L).getD #[]
  let mut any := false
  let mut out : List (String × Expr × Expr × MRL) := []
  for (f, l, u) in fs do
    let w := s!"field `{f}` of {what}"
    let sub ← tyLabel u w (depth + 1)
    let lab? := (fl.find? (·.1 == f)).bind (·.2)
    if sub.isSome || lab?.isSome then any := true
    let r ← match sub, lab? with
      | some r, some ℓ => raise r { e := ℓ, srcs := [(w, ℓ)] }
      | some r, none => pure r
      | none, some ℓ => pure (.whole { e := ℓ, srcs := [(w, ℓ)] })
      | none, none => pure (.whole { e := c.bot, srcs := [(w, c.bot)] })
    out := out ++ [(f.toString, l, u, r)]
  return if any then some (.fields t out) else none

/-- The label of a value of type `t` that is declared `decl`, if anything, with the source `src`:
its type's labels raised by `decl`, or `decl` alone, or the least label. -/
def declLabel (t : Expr) (what src : String) (decl : Option Expr) : FM MRL := do
  let c ← read
  match ← tyLabel t what, decl with
  | some r, some ℓ => raise r { e := ℓ, srcs := [(src, ℓ)] }
  | some r, none => pure r
  | none, some ℓ => pure (.whole { e := ℓ, srcs := [(src, ℓ)] })
  | none, none => pure (.whole { e := c.bot })

/-- The label of a value of the structure type `t` whose fields are labelled as `decl` says, by
field name; a field it does not name gets the label of its type. -/
def declFields (t : Expr) (decl : Array (Syntax × Expr)) (what : String) : FM MRL := do
  let some (_, fs) ← structOf? t | throwError "{what} is not a structure"
  for (f, _) in decl do
    unless fs.any (·.1 == f.getId) do throwErrorAt f "`{f.getId}` is not a field of {what}"
  let mut out : List (String × Expr × Expr × MRL) := []
  for (f, l, u) in fs do
    let w := s!"field `{f}` of {what}"
    let ℓ? := (decl.find? (·.1.getId == f)).map (·.2)
    out := out ++ [(f.toString, l, u, ← declLabel u w w ℓ?)]
  return .fields t out

/-- Add a theorem, reporting a kernel rejection plainly. -/
def addThmChecked (name : Name) (type value : Expr) (what : MessageData) : MetaM Unit := do
  try
    -- checked now, so that a rejection is reported here
    withOptions (·.setBool `Elab.async false) do
      addDecl (.thmDecl { name, levelParams := [], type, value })
  catch _ =>
    throwError "the kernel rejects the flow derivation that the checker built for {what}"

/-- The policy's top label, for a label type whose values are its constructors, none of which
takes an argument, or a pair of such types: the join of all of them. -/
partial def topLabel? (L inst : Expr) : MetaM (Option Expr) := do
  let L' ← whnf L
  if L'.isAppOfArity ``Prod 2 then
    let (A, B) := (L'.appFn!.appArg!, L'.appArg!)
    let some iA ← (synthInstance? (mkApp (mkConst ``Lat) A)) | return none
    let some iB ← (synthInstance? (mkApp (mkConst ``Lat) B)) | return none
    let (some a, some b) := (← topLabel? A iA, ← topLabel? B iB) | return none
    return some (← normL (mkAppN (mkConst ``Prod.mk [0, 0]) #[A, B, a, b]))
  let .const n _ := L'.getAppFn | return none
  let some (.inductInfo iv) := (← getEnv).find? n | return none
  unless iv.numParams == 0 && iv.numIndices == 0 do return none
  let mut acc := mkApp2 (mkConst ``Lat.bot) L inst
  for c in iv.ctors do
    let some (.ctorInfo ci) := (← getEnv).find? c | return none
    unless ci.numFields == 0 do return none
    acc := mkApp4 (mkConst ``Lat.join) L inst acc (mkConst c)
  return some (← normL acc)

/-- The configuration of a check. -/
def mkCfg (pol L inst : Expr) (endorse : List (String × Expr × Expr))
    (capB : Option Expr := none) : MetaM Cfg := do
  let cap := match capB with
    | some b => mkApp2 (mkConst ``Option.some [0]) L b
    | none => mkApp (mkConst ``Option.none [0]) L
  let bot ← normL (mkApp2 (mkConst ``Lat.bot) L inst)
  return { L, inst, pol, bot, endorse, cap, capB,
           seedBug := mp.flow.seedBug.get (← getOptions), uses := ← IO.mkRef #[],
           memo := ← IO.mkRef {} }

/-- The elements of a `List Ty` term. -/
partial def tyElems (l : Expr) : MetaM (List Expr) := do
  let l ← whnf l
  if l.isAppOfArity ``List.cons 3 then return l.appFn!.appArg! :: (← tyElems l.appArg!)
  return []

/-- The label of what the function `fi`, with Core result type `t`, hands back as declared: its
result with the label `ret`, given the computed label `r`, and for a function with `&mut`
parameters each of them with its label `mutLab`, with a description of each part. -/
def declaredResult (cfg : Cfg) (fi : FnInfo) (short : Name) (t : Expr) (r : MRL)
    (ret : MRL → MRL) (mutLab : Name → MRL → MRL) : TermElabM (MRL × List String) := do
  let run {α : Type} (m : FM α) : TermElabM α := m.run cfg
  if fi.isRef then
    let .pair a b rr rt ← run (splitPair (← pairTys t).1 (← pairTys t).2 r)
      | throwError "internal error: result"
    let muts := (fi.params.toList.reverse.filter (·.2.2 == .mut)).map (·.1)
    -- the declared labels of the `&mut` parameters; the final `Unit` keeps its own label
    let rec tup (ms : List Name) (ty : Expr) (rc : MRL) : TermElabM MRL := do
      match ms with
      | [] => return rc
      | m :: ms =>
        let (a, rest) ← pairTys ty
        let .pair _ _ rm rc₂ ← run (splitPair a rest rc) | throwError "internal error: result"
        return .pair a rest (mutLab m rm) (← tup ms rest rc₂)
    let (_, tupTy) ← pairTys t
    return (MRL.pair a b (ret rr) (← tup muts tupTy rt),
      s!"the result of `{short}`" :: muts.map fun m => s!"the parameter `{m}`")
  return (ret r, [s!"the result of `{short}`"])

/-- The type `t` of a flow theorem with the policy's list of endorsers written out, so that the
statement names them. -/
def nameEndorsers (cfg : Cfg) (t : Expr) : MetaM Expr := do
  let lit ← mkListLit (mkConst ``String) (cfg.endorse.map fun (n, _) => mkStrLit n)
  return t.replace fun e => if e.isAppOf ``Policy.endorsers then some lit else none

/-- Record the endorsements that the check of `decl` used. -/
def recordFlowUse (cfg : Cfg) (decl : Name) : MetaM Unit := do
  let u : Endorse.FlowUse :=
    { decl := decl, pol := cfg.pol, ens := cfg.endorse, uses := ← cfg.uses.get }
  modifyEnv (Endorse.flowUses.addEntry · u)

/-- Add the theorems of a check of `f`: `f.flows`, the derivation `h` of `ty`; `f.flow_sound`, the
instance of `Flows.sound`; and in constant-time mode `f.ct_sound`, the instance of `Flows.steps`.
All three are stated for every value of the variables `gvars` of a generic function. `f.flows` is
also stated for every context label `pcVar` when there is one, and the instances are taken at the
least label. -/
def emitFlowThms (cfg : Cfg) (declName short : Name) (gen : String) (gvars : Array Expr)
    (pcVar : Option Expr) (ty h Λenv expC : Expr) : TermElabM Unit := do
  let L := cfg.L
  let inst := cfg.inst
  let pol := cfg.pol
  let flowsN := declName ++ `flows
  let vars := gvars ++ pcVar.toArray
  addThmChecked flowsN (← mkForallFVars vars ty) (← mkLambdaFVars vars h) m!"`{short}`"
  addDocStringCore flowsN s!"The flow derivation of `{short}` under the declared labels \
    (generated by `{gen}`)."
  let atBot (e : Expr) : Expr := match pcVar with
    | some v => e.replaceFVar v cfg.bot
    | none => e
  let flowsC := mkAppN (mkConst flowsN) (gvars ++ (pcVar.map fun _ => cfg.bot).toArray)
  let Λenv := atBot Λenv
  -- the noninterference statement of `f`
  let ni ← withLocalDeclD `o L fun o => do
    withLocalDeclD `oracle₁ (mkConst ``Oracle) fun oracle₁ => withLocalDeclD `oracle₂ (mkConst ``Oracle) fun oracle₂ => do
    let horacleTy := mkAppN (mkConst ``OAgree) #[L, inst, o, pol, oracle₁, oracle₂]
    withLocalDeclD `horacle horacleTy fun horacle => do
      let v ← mkAppOptM ``Flows.sound #[some L, some inst, some o, some pol, some cfg.cap,
        some oracle₁, some oracle₂, some horacle, none, none, none, some Λenv, some expC, none, some flowsC]
      mkLambdaFVars #[o, oracle₁, oracle₂, horacle] v
  let ni ← mkLambdaFVars gvars ni
  addThmChecked (declName ++ `flow_sound) (← nameEndorsers cfg (← inferType ni)) ni m!"`{short}`"
  recordFlowUse cfg declName
  if let some b := cfg.capB then
    let ct ← withLocalDeclD `o L fun o => do
      withLocalDeclD `oracle₁ (mkConst ``Oracle) fun oracle₁ => withLocalDeclD `oracle₂ (mkConst ``Oracle) fun oracle₂ => do
      let horacleTy := mkAppN (mkConst ``OAgree) #[L, inst, o, pol, oracle₁, oracle₂]
      withLocalDeclD `horacle horacleTy fun horacle => do
      withLocalDeclD `hob (mkApp4 (mkConst ``lo) L inst o b) fun hob => do
      withLocalDeclD `costModel (mkConst ``CostModel) fun costModel => do
        let v ← mkAppOptM ``Flows.steps #[some L, some inst, some o, some pol, some oracle₁, some oracle₂,
          some horacle, some b, some hob, some costModel, none, none, none, some Λenv, some expC, none,
          some flowsC]
        mkLambdaFVars #[o, oracle₁, oracle₂, horacle, hob, costModel] v
    let ct ← mkLambdaFVars gvars ct
    addThmChecked (declName ++ `ct_sound) (← nameEndorsers cfg (← inferType ct)) ct m!"`{short}`"
    addDocStringCore (declName ++ `ct_sound) s!"Constant time of `{short}` at the source: two \
      runs from environments and worlds that agree for an observer who sees the public label \
      either receive different values from an endorser or take the same number of steps of \
      `Exp.exec` (generated by `{gen} … constant_time`)."
  addDocStringCore (declName ++ `flow_sound) s!"Noninterference of `{short}`: two runs from \
    environments and worlds that agree for an observer either receive different values from an \
    endorser or agree on the result and the world (generated by `{gen}`)."

@[command_elab mpFlow] def elabMpFlow : CommandElab := fun stx => liftTermElabM do
  let fId := stx[3]
  let (pol, L, inst, endorse) ← elabPolicy stx[5]
  let declName ← realizeGlobalConstNoOverloadWithInfo fId
  let some (.fn fi) := lookupEntry (← getEnv) declName
    | throwErrorAt fId "`{declName}` is not an `mp def`"
  let short := fId.getId
  let expC := mkConst (declName ++ `exp)
  let ety ← whnf (← inferType expC)
  unless ety.isAppOfArity ``Exp 3 do
    throwErrorAt fId "`{short}` is generic; check it under `mp policy` as it is defined"
  let (ps, t) := (ety.appFn!.appArg!, ety.appArg!)
  let tys ← tyElems ps
  let n := fi.params.size
  -- the declared labels: whole labels by parameter, or labels by field
  let mut whole : Std.HashMap Name Expr := {}
  let mut byField : Std.HashMap Name (Array (Syntax × Expr)) := {}
  for b in stx[7].getArgs do
    let x := b[1].getId
    if b[0].getAtomVal == "(" then
      whole := whole.insert x (← elabLabel b[3] L)
    else
      let fs ← b[3].getSepArgs.mapM fun f => do return (f[0], ← elabLabel f[2] L)
      byField := byField.insert x fs
  let capB ← if stx[6].getNumArgs == 0 then pure none else
    pure (some (← elabLabel stx[6][1] L))
  let cfg := { (← mkCfg pol L inst endorse capB) with site := declName.toString }
  let run {α : Type} (m : FM α) : TermElabM α := m.run cfg
  let mut labs : List MRL := []
  let mut descs : List String := []
  let mut byName : Std.HashMap Name MRL := {}
  for j in [:n] do
    let (x, _, _) := fi.params[n - 1 - j]!
    let r ← match byField[x]? with
      | some fs => run (declFields tys[j]! fs s!"`{x}`")
      | none =>
        -- the length `s.len` of a slice parameter `s` has the label of `s`
        let some e := whole[x]? <|> whole[x.getPrefix]?
          | throwErrorAt stx "give a label to the parameter `{x}`"
        run (declLabel tys[j]! s!"`{x}`" s!"parameter `{x}`" (some e))
    labs := labs ++ [r]
    byName := byName.insert x r
    descs := descs ++ [s!"parameter `{x}`"]
  let Λ ← run (LC.ofLists tys labs descs)
  let bot ← run botLab
  let (r, h) ← run (expr bot Λ expC)
  -- the declared bound on what the function hands back
  let declRet ← if stx[8].getNumArgs == 0 then pure none else
    pure (some (← elabLabel stx[8][1] L))
  let retR (computed : MRL) : MRL := match declRet with
    | some e => .whole { e }
    | none => computed
  let mutLab (m : Name) (_ : MRL) : MRL := byName[m]?.getD (.whole { e := cfg.bot })
  let (expected, rdescs) ← declaredResult cfg fi short t r retR mutLab
  run (checkLe r expected (rdescs.headD "") rdescs)
  let h ← run (subFlows Λ t bot expC r expected h)
  let ty ← run (mkFlows Λ t bot expC expected)
  emitFlowThms cfg declName short "mp flow" #[] none ty h Λ.env expC

/-- The label and derivation of the closed term `e` of a function `g` without parameters, cited from
`g.flows` at the context label `pc`, or `none` when `e` is not such a term or `g.flows` cannot be
cited there. -/
def citeClosed (pc : Lab) (e : Expr) : FM (Option (MRL × Expr)) := do
  let c ← read
  let some (_, sig, hg, _, hpc) ← citable? pc e | return none
  unless sig.params.isEmpty do return none
  for u in sig.uses do c.uses.modify fun us => if us.contains u then us else us.push u
  return some (sig.result, ← mkAppM ``Flows.mono #[← capLeProof sig.cap, hg, hpc])

/-- Check the program `P` with its root labelled `rt`, and add `P.flows_init`, `P.flows_step`
and `P.flow_sound`, the instance of `Program.flow_sound`. -/
def checkProgram (cfg : Cfg) (declName short : Name) (rt : MRL) (what : String)
    (gen : String) : TermElabM Unit := do
  let cfg := { cfg with site := s!"{declName}.step" }
  let run {α : Type} (m : FM α) : TermElabM α := m.run cfg
  let P := mkConst declName
  let T ← whnf (mkApp (mkConst ``Program.State) P)
  let L := cfg.L
  let bot ← run botLab
  let Λ0 ← run LC.nil
  let Λ1 ← run (Λ0.cons T rt what)
  let initE := mkApp (mkConst ``Program.init) P
  let stepE := mkApp (mkConst ``Program.step) P
  -- An `init` that is a function's term cites that function's derivation, whose body the module
  -- of the program need not see.
  let initV := match (← getEnv).find? declName with
    | some (.defnInfo pv) => pv.value.getAppArgs[1]?
    | _ => none
  let cited ← match initV with
    | some v => run (citeClosed bot v)
    | none => pure none
  let (ri, hi) ← match cited with
    | some r => pure r
    | none => run (expr bot Λ0 initE)
  run (checkLe ri rt s!"{what} after `init`" [])
  let (rs, hs) ← run (expr bot Λ1 stepE)
  run (checkLe rs rt s!"{what} after a step" [])
  let tyI ← run (mkFlows Λ0 T bot initE ri)
  let tyS ← run (mkFlows Λ1 T bot stepE rs)
  addThmChecked (declName ++ `flows_init) tyI hi m!"`{short}`"
  addThmChecked (declName ++ `flows_step) tyS hs m!"`{short}`"
  let hri ← run (leProof T ri rt)
  let hrs ← run (leProof T rs rt)
  let rtE ← run (rlE T rt)
  let ni ← withLocalDeclD `o L fun o => do
    withLocalDeclD `oracle₁ (mkConst ``Oracle) fun oracle₁ => withLocalDeclD `oracle₂ (mkConst ``Oracle) fun oracle₂ => do
    let horacleTy := mkAppN (mkConst ``OAgree) #[L, cfg.inst, o, cfg.pol, oracle₁, oracle₂]
    withLocalDeclD `horacle horacleTy fun horacle => withLocalDeclD `n (mkConst ``Nat) fun n => do
      let v ← mkAppOptM ``Program.flow_sound #[some L, some cfg.inst, some o, some cfg.pol,
        some cfg.cap, some P, some rtE, none, none, none, none,
        some (mkConst (declName ++ `flows_init)), some hri,
        some (mkConst (declName ++ `flows_step)), some hrs, some oracle₁, some oracle₂, some horacle, some n]
      mkLambdaFVars #[o, oracle₁, oracle₂, horacle, n] v
  addThmChecked (declName ++ `flow_sound) (← nameEndorsers cfg (← inferType ni)) ni m!"`{short}`"
  recordFlowUse cfg declName
  addDocStringCore (declName ++ `flow_sound) s!"Noninterference of the program `{short}` with its \
    root labelled as declared, after every step (generated by `{gen}`)."

@[command_elab mpFlowProgram] def elabMpFlowProgram : CommandElab := fun stx => liftTermElabM do
  let pId := stx[4]
  let (pol, L, inst, endorse) ← elabPolicy stx[6]
  let declName ← realizeGlobalConstNoOverloadWithInfo pId
  let T ← whnf (mkApp (mkConst ``Program.State) (mkConst declName))
  let b := stx[7]
  let x := b[1].getId
  let cfg ← mkCfg pol L inst endorse
  let rt ← if b[0].getAtomVal == "(" then do
      let e ← elabLabel b[3] L
      (declLabel T s!"the root `{x}`" s!"the root `{x}`" (some e)).run cfg
    else do
      let fs ← b[3].getSepArgs.mapM fun f => do return (f[0], ← elabLabel f[2] L)
      (declFields T fs s!"the root `{x}`").run cfg
  checkProgram cfg declName pId.getId rt s!"the root `{x}`" "mp flow program"

/-! ## Labels in signatures

`mp policy pol` puts the policy `pol` in force for the rest of the section, and with
`constant_time b` also the ceiling `b` on the labels of tests. While a policy is in force, every
`mp def` is checked as it is defined. A parameter or result of type `Sec ℓ T` has the label `ℓ`, a
value of a structure that declares fields of type `Sec ℓ T`, directly or in a nested structure, is
labelled field by field, and every other parameter and result has the least label. The check adds
`f.flows`, `f.flow_sound` and the flow signature of `f`, so that a call of `f` cites `f.flows`
instead of checking `f`'s body again. An `mp program` whose root is such a structure is checked in
the same way. -/

/-- The policy in force, with its lattice, `Lat` instance, endorsers and ceiling on tests. -/
structure PolicyEntry where
  pol : Expr
  L : Expr
  inst : Expr
  endorse : List (String × Expr × Expr)
  capB : Option Expr
deriving Inhabited

/-- The policy in force in the current section. -/
initialize policyExt : SimpleScopedEnvExtension PolicyEntry (Option PolicyEntry) ←
  registerSimpleScopedEnvExtension { addEntry := fun _ p => some p, initial := none }

/-- `mp policy pol` checks every later `mp def` of the section under the policy `pol`, and
`mp policy pol constant_time b` also bounds the label of every test by `b`. -/
syntax (name := mpPolicy) (docComment)? mpKw &"policy " term:max (&" constant_time " term:max)? :
  command

@[command_elab mpPolicy] def elabMpPolicy : CommandElab := fun stx => liftTermElabM do
  let (pol, L, inst, endorse) ← elabPolicy stx[3]
  let capB ← if stx[4].getNumArgs == 0 then pure none else do
    let e ← Term.elabTermEnsuringType stx[4][1] L
    Term.synthesizeSyntheticMVarsNoPostponing
    pure (some (← normL (← instantiateMVars e)))
  modifyEnv (policyExt.addLocalEntry · { pol, L, inst, endorse, capB })
  -- `Sec ℓ T` in the rest of the section takes its labels from `L`, through an instance named
  -- after the module, so that two modules that do not import each other declare different names
  let base := (← getCurrNamespace) ++ (← getMainModule) ++ `mpLabelType
  let mut n := base
  let mut i := 0
  while (← getEnv).contains n do
    i := i + 1
    n := base.appendIndexAfter i
  let ty := mkApp (mkConst ``LabelType) L
  let val := mkApp (mkConst ``LabelType.mk) L
  addDecl (forceExpose := true) (Declaration.defnDecl (mkDefinitionValEx n [] ty val (.regular 0) .safe [n]))
  setReducibilityStatus n .instanceReducible
  addInstance n AttributeKind.«local» 1000

/-- The label of a type in a signature written `Sec ℓ T`, after its mode `&` or `&mut`. -/
partial def secLabel? (ty : Syntax) : Option Syntax :=
  if ty.getKind == ``mpRefMut || ty.getKind == ``mpRefShr then secLabel? ty[1] else
  match ty with
  | `(Sec $l $_) => some l
  | `(($t)) => secLabel? t
  | _ => none

/-- Whether the signature of an `mp def` has a labelled parameter or result. -/
def hasSec (stx : Syntax) : Bool :=
  stx[4].getArgs.any (fun b => (secLabel? b[3]).isSome) || (secLabel? stx[7]).isSome

/-- The syntax of the `mp def` body at the term `t` of its Core term `e`, found by walking the body
`a` in A-normal form beside `e`; a term without a position of its own takes that of the nearest
statement around it, `near`. -/
partial def findRef (t : Expr) (near : Syntax) (a : AExp) (e : Expr) : Option Syntax :=
  let own : Option Syntax := match a with
    | .let_ _ r _ _ _ | .ite r _ _ _ | .match_ r .. | .extMut r .. | .read r .. | .assign r ..
    | .case r .. | .put r .. | .take r .. | .borrow r .. | .borrow2 r .. | .callRef r .. | .guard r _
    | .loop r .. => some r
    | _ => none
  -- an operation, call or extern without a position of its own takes that of its first argument
  let atoms : List Syntax := match a with
    | .prim _ as | .call _ as | .mk _ _ _ as => as.map (·.ref)
    | .ok _ _ x | .err _ _ x => [x.ref]
    | .ext _ as => as.filterMap fun
      | .word x => some x.ref
      | .slice p | .sliceOut p => some p.ref
      | _ => none
    | _ => []
  let near := match own, atoms.find? (·.getPos?.isSome) with
    | some r, _ => if r.getPos?.isSome then r else near
    | none, some r => r
    | none, none => near
  if e == t then some near else
  let xs := e.getAppArgs
  let sub (ps : List (AExp × Nat)) : Option Syntax :=
    ps.findSome? fun (a', i) => xs[i]?.bind (findRef t near a')
  match a with
  | .let_ _ _ _ e₁ e₂ | .ite _ _ e₁ e₂ => sub [(e₁, 3), (e₂, 4)]
  | .match_ _ _ _ _ _ eE _ eO => sub [(eE, 5), (eO, 6)]
  | .extMut _ _ _ _ k => sub [(k, 4)]
  | .assign _ _ _ _ k => sub [(k, 5)]
  | .case _ _ _ _ _ _ _ _ eP _ eQ => sub [(eP, 7), (eQ, 8)]
  | .put _ _ _ _ k | .take _ _ _ _ _ _ k => sub [(k, 7)]
  | .borrow _ _ _ _ _ _ body _ _ k => sub [(body, 5), (k, 6)]
  | .borrow2 _ _ _ _ _ _ _ body _ _ k => sub [(body, 6), (k, 7)]
  | .callRef _ _ _ _ k => sub [(k, 9)]
  | .loop _ _ _ _ _ _ _ c b _ k => sub [(c, 7), (b, 8), (k, 9)]
  | _ => none

/-- Place the error `ex` of the check of `f` at the source of the innermost of the terms `nodes`
that is part of `f`'s own body, by elaborating the body again to its A-normal form. -/
def placeError (stx : Syntax) (declName : Name) (gvars : Array Expr) (nodes : Array Expr)
    (ex : Exception) : TermElabM Exception := do
  let .error _ msg := ex | return ex
  if nodes.isEmpty then return ex
  let some v := ((← getEnv).find? (declName ++ `exp)).bind (·.value?) | return ex
  let v := v.beta gvars
  let (_, _, body, _) ← (elabHeaderBody stx).run' 0
  for t in nodes do
    let t := if t.getAppFn.isConstOf (declName ++ `exp) then v else t
    if let some r := findRef t stx[9] body v then return .error r msg
  return ex

/-- The functions that the body of the `mp def` `f` calls, directly or not, with `f` itself. -/
partial def callees (env : Environment) (f : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := [f]
  while !todo.isEmpty do
    let g :: rest := todo | break
    todo := rest
    if seen.contains g then continue
    seen := seen.insert g
    let some v := (env.find? (g ++ `exp)).bind (·.value? (allowOpaque := true)) | continue
    for c in v.getUsedConstants do
      if c.isStr && c.getString! == "exp" then
        if let some (.fn _) := lookupEntry env c.getPrefix then todo := todo ++ [c.getPrefix]
  return seen

/-- Check a theorem cited for the endorsement of `f`. -/
def checkCited (f : Name) (id : Syntax) : TermElabM Name := do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let ci ← getConstInfo n
  unless ← isProp ci.type do
    throwErrorAt id "`{n}` is not a theorem, so it cannot justify the endorsement of `{f}`"
  if (← collectAxioms n).contains ``sorryAx then
    throwErrorAt id "`{n}` depends on `sorryAx`, so it cannot justify the endorsement of `{f}`"
  let fs := callees (← getEnv) f
  let about := ci.type.getUsedConstants.any fun c =>
    fs.contains c || (!c.isAnonymous && fs.contains c.getPrefix)
  unless about do
    throwErrorAt id "`{n}` is not about `{f}`: its statement mentions neither `{f}` nor a \
      function that `{f}` calls"
  return n

/-- Check the endorsements of `f` that a policy declared before `f` was defined, now that it is,
and record them as checked. -/
def checkPending (f : Name) : TermElabM Unit := do
  let ds := Endorse.endorseDecls.getState (← getEnv)
  for d in ds do
    unless d.fn == f && d.pending do continue
    if ds.any fun d' => d'.fn == f && d'.policy == d.policy && !d'.pending then continue
    let thms ← d.thms.mapM fun n => checkCited f (mkIdent n)
    modifyEnv (Endorse.endorseDecls.addEntry · { d with thms, pending := false })

/-- Apply `f` to every label of a shape. -/
partial def MRL.mapLabs (f : Lab → Lab) : MRL → MRL
  | .whole l => .whole (f l)
  | .pair a b p q => .pair a b (p.mapLabs f) (q.mapLabs f)
  | .fields t fs => .fields t (fs.map fun (n, l, u, r) => (n, l, u, r.mapLabs f))

/-- The labels in a shape. -/
partial def MRL.leaves : MRL → List Expr
  | .whole l => [l.e]
  | .pair _ _ p q => p.leaves ++ q.leaves
  | .fields _ fs => fs.flatMap fun (_, _, _, r) => r.leaves

/-- The labels that the signature of the `mp def` command `stx` declares, as the label of each
parameter name that has one and the label of the result, when it has one. -/
def declaredLabels (stx : Syntax) (L : Expr) :
    TermElabM (Std.HashMap Name Expr × Option Expr) := do
  let mut whole : Std.HashMap Name Expr := {}
  for b in stx[4].getArgs do
    if let some l := secLabel? b[3] then
      let e ← elabLabel l L
      for x in b[1].getArgs do whole := whole.insert x.getId e
  return (whole, ← (secLabel? stx[7]).mapM (elabLabel · L))

/-- The syntax of the binder of the parameter `m` in the `mp def` command `stx`, or its name when
there is none: an error about a `&mut` parameter is placed there. -/
def binderSyntax (stx : Syntax) (m : Name) : Syntax := Id.run do
  for b in stx[4].getArgs do
    for x in b[1].getArgs do
      if x.getId == m then return x
  return stx[3]

/-- Check `f` under the policy in force, with the labels its signature declares, and add `f.flows`,
`f.flow_sound` and the flow signature of `f`, and for a signature that declares no labels also
`f.flowsTop`. A generic `f` is checked for every value of its variables. -/
def checkDef (stx : Syntax) (P : PolicyEntry) : TermElabM Unit := do
  let declName := (← getCurrNamespace) ++ stx[3].getId
  if (← getEnv).contains (declName ++ `flows) then return
  let some (.fn fi) := lookupEntry (← getEnv) declName | return
  checkPending declName
  let short := stx[3].getId
  let L := P.L
  -- the labels the signature declares
  let (whole, ret) ← declaredLabels stx L
  let exp0 := mkConst (declName ++ `exp)
  forallTelescopeReducing (← inferType exp0) fun gvars ety => do
  let expC := mkAppN exp0 gvars
  let ety ← whnf ety
  let (ps, t) := (ety.appFn!.appArg!, ety.appArg!)
  let tys ← tyElems ps
  let n := fi.params.size
  let cfg := { (← mkCfg P.pol L P.inst P.endorse P.capB) with site := declName.toString }
  let run {α : Type} (m : FM α) : TermElabM α := m.run cfg
  let bot := cfg.bot
  let mut labs : List MRL := []
  let mut descs : List String := []
  let mut byName : Std.HashMap Name MRL := {}
  for j in [:n] do
    let (x, _, _) := fi.params[n - 1 - j]!
    let r ← run (declLabel tys[j]! s!"`{x}`" s!"parameter `{x}`"
      (whole[x]? <|> whole[x.getPrefix]?))
    labs := labs ++ [r]
    byName := byName.insert x r
    descs := descs ++ [s!"parameter `{x}`"]
  let Λ ← run (LC.ofLists tys labs descs)
  let resTy ← if fi.isRef then pure (← pairTys t).1 else pure t
  let retLab ← run (declLabel resTy s!"the result of `{short}`" s!"the result of `{short}`" ret)
  let lab (x : Name) : MRL := byName[x]?.getD (.whole { e := bot })
  -- the syntax an error about the result or a `&mut` parameter is placed at
  let refs := stx[7] :: (fi.params.toList.reverse.filter (·.2.2 == .mut)).map (binderSyntax stx ·.1)
  -- A run of the checker at the parameters' labels `Λ` and the context label `pc`. With `top`, the
  -- result and the `&mut` parameters keep the labels computed for them.
  let attempt (Λ : LC) (top : Bool) (cfg : Cfg) (pc : Lab) (bounds : Option (IO.Ref (Array Expr))) :
      TermElabM (MRL × Expr) := do
    let nodes ← IO.mkRef #[]
    let (r, h) ← try (expr pc Λ expC).run { cfg with pcBounds := bounds, errNodes := some nodes }
      catch ex => throw (← placeError stx declName gvars (← nodes.get) ex)
    -- an unlabelled `Unit` result carries nothing, so it keeps the label it has
    let retOf (computed : MRL) : MRL :=
      if top || (ret.isNone && fi.ret == .unit) then computed else retLab
    let (expected, rdescs) ← declaredResult cfg fi short t r retOf fun m rm => if top then rm else lab m
    unless top do (checkLe r expected (rdescs.headD "") rdescs refs).run cfg
    return (expected, ← (subFlows Λ t pc expC r expected h).run cfg)
  -- The first run is at a variable context label, and records the bounds that the externs,
  -- endorsers and cited callees put on it. With none, its derivation holds at every context
  -- label. Otherwise the second run is at the highest of the labels `cands` that is below every
  -- bound.
  withLocalDeclD `pc L fun pcv => do
  let derive (Λ : LC) (top : Bool) (cfg : Cfg) (cands : List Expr) :
      TermElabM (Expr × MRL × Expr × Option Expr × Bool) := do
    let ref ← IO.mkRef #[]
    -- a failure after a bound was recorded is reported by the second run, in the order of the body
    let first ← try some <$> attempt Λ top cfg { e := pcv } (some ref)
      catch ex => if (← ref.get).isEmpty then throw ex else pure none
    let bounds ← ref.get
    if let (some (expected₀, h₀), true) := (first, bounds.isEmpty) then
      return (pcv, expected₀, h₀, some pcv, true)
    let mut ok : List Lab := []
    for c in cands do
      if ← bounds.allM fun b => run (leB c b) then ok := ok ++ [{ e := c }]
    let pcg ← run (joinLs ok)
    let (ex, h) ← attempt Λ top cfg pcg none
    return (pcg.e, ex, h, none, false)
  let (pcg, expected, h, pcVar, free) ← derive Λ false cfg
    ([bot] ++ labs.flatMap (·.leaves) ++ ret.toList ++ P.endorse.map (·.2.2))
  let ty ← run (mkFlows Λ t { e := pcg } expC expected)
  emitFlowThms cfg declName short "mp def` under `mp policy" gvars pcVar ty h Λ.env expC
  let src (m : MRL) : MRL :=
    m.mapLabs fun l => { l with srcs := [(s!"the result of `{short}`", l.e)] }
  let abs (m : MRL) : MRL := m.mapE (·.abstract gvars)
  let pnames := (List.range n).map fun j => (fi.params[n - 1 - j]!.1).toString
  let labelled := hasSec stx || (retLab :: labs).any fun | .fields .. => true | _ => false
  -- A function whose signature declares no labels is also checked with every parameter at the
  -- policy's top label, so that a caller that does not see its body can cite `f.flowsTop` when an
  -- argument is above the least label. A function for which this check fails has no `flowsTop`.
  let top? ← if labelled || n == 0 then pure none else do
    let some topE ← topLabel? L P.inst | pure none
    let cfgT := { cfg with uses := ← IO.mkRef #[], memo := ← IO.mkRef {} }
    let labsT := labs.map fun _ => MRL.whole { e := topE }
    let ΛT ← run (LC.ofLists tys labsT descs)
    try
      let (pcgT, expectedT, hT, pcVarT, freeT) ← derive ΛT true cfgT
        ([bot, topE] ++ P.endorse.map (·.2.2))
      let tyT ← run (mkFlows ΛT t { e := pcgT } expC expectedT)
      let vars := gvars ++ pcVarT.toArray
      let nT := declName ++ `flowsTop
      addThmChecked nT (← mkForallFVars vars tyT) (← mkLambdaFVars vars hT) m!"`{short}`"
      addDocStringCore nT s!"The flow derivation of `{short}` with every parameter at the \
        policy's top label (generated by `mp def` under `mp policy`)."
      pure (some ({
        pol := P.pol, cap := cfg.cap, pcg := if freeT then none else some pcgT,
        params := labsT.map abs, pnames, result := abs (src expectedT), nvars := gvars.size,
        uses := ← cfgT.uses.get, labelled := true } : FlowSig))
    catch _ => pure none
  modifyEnv (flowSigs.addEntry · (declName, {
    pol := P.pol, cap := cfg.cap, pcg := if free then none else some pcg,
    params := labs.map abs, pnames, result := abs (src expected), nvars := gvars.size,
    uses := ← cfg.uses.get, labelled, top := top? }))

/-- The `mp def` or `mp def … ensures` command without its `ensures` clause. -/
def defBase (stx : Syntax) : Syntax :=
  if stx.getKind == ``mpDefEns then
    let a := stx.getArgs
    Syntax.node stx.getHeadInfo ``mpDef ((a.extract 0 6) ++ (a.extract 8 12))
  else stx

/-- Run the elaborator `inner` of `mp def`, then check the definition when it is labelled or a
policy is in force. An unlabelled definition with no policy in force is left to `inner` alone. -/
def checkedDef (inner : CommandElab) : CommandElab := fun stx => do
  let base := defBase stx
  let pol? := policyExt.getState (← getEnv)
  if pol?.isNone && !hasSec base then throwUnsupportedSyntax
  let some P := pol?
    | throwErrorAt base[3] "a signature with labels needs a policy in force; declare one with \
        `mp policy`"
  inner stx
  liftTermElabM do
    let (t0, h0) := (← IO.monoMsNow, ← IO.getNumHeartbeats)
    withFlowBudget (checkDef base P)
    trace[mp.flow] "the flow check of `{base[3].getId}` took {(← IO.monoMsNow) - t0} ms and \
      {((← IO.getNumHeartbeats) - h0) / 1000} thousand heartbeats"

@[command_elab mpDef] def elabMpDefFlow : CommandElab := checkedDef elabMpDef

@[command_elab mpDefEns] def elabMpDefEnsFlow : CommandElab := checkedDef elabMpDefEns

/-- `mp program` under a policy also checks the program, with its root labelled field by field as
its structure, and the structures in its fields, declare, and adds `p.flow_sound`. -/
@[command_elab mpProgram] def elabMpProgramFlow : CommandElab := fun stx => do
  let some P := policyExt.getState (← getEnv) | throwUnsupportedSyntax
  elabMpProgram stx
  liftTermElabM <| withFlowBudget do
    let declName := (← getCurrNamespace) ++ stx[3].getId
    let T ← whnf (mkApp (mkConst ``Program.State) (mkConst declName))
    let what := s!"the root of `{stx[3].getId}`"
    let cfg ← mkCfg P.pol P.L P.inst P.endorse P.capB
    let (t0, h0) := (← IO.monoMsNow, ← IO.getNumHeartbeats)
    let rt ← (declLabel T what what none).run cfg
    checkProgram cfg declName stx[3].getId rt what "mp program` under `mp policy"
    trace[mp.flow] "the flow check of `{stx[3].getId}` took {(← IO.monoMsNow) - t0} ms and \
      {((← IO.getNumHeartbeats) - h0) / 1000} thousand heartbeats"

/-! ## Declared endorsements

`mp policy p := base endorse f from ℓ to ℓ' because "…" by thm, …` defines the policy `p`, which
labels the externs as `base` does and adds to the endorsements of `base` one for each clause. A
clause makes the `mp def` `f` an endorser: a call of `f` whose arguments have labels at most `ℓ`
returns results labelled `ℓ'`. The reason is required, and the theorems after `by` are optional.
An endorser may be named before it is defined, so that the policy can be in force where it is
defined; what concerns the function itself is then checked when it is defined.

The command checks what it can check of an endorsement. `f` must be an `mp def`, `ℓ'` must not lie
above `ℓ`, since an endorsement that lowers nothing is a mistake, the reason must not be empty, and
each cited theorem must be a proved proposition that does not depend on `sorryAx` and whose
statement mentions `f` or a function that `f` calls. Whether the theorem and the reason justify
trusting `f`'s results is the user's to judge, and `#mp_endorsements` and `#mp_report` show them
wherever the endorsement is used. -/

/-- `endorse f from ℓ to ℓ' because "reason" by thm, …` declares `f` an endorser. -/
syntax endorseClause := &"endorse " ident " from " term:max &" to " term:max
  (&" because " str)? (" by " sepBy1(ident, ", "))?

/-- `mp policy p := base endorse f from ℓ to ℓ' because "…" by thm …` defines the policy `p`. -/
syntax (name := mpPolicyDef) (docComment)? mpKw &"policy " ident " := " term:max endorseClause* :
  command

@[command_elab mpPolicyDef] def elabMpPolicyDef : CommandElab := fun stx => do
  let declName := (← getCurrNamespace) ++ stx[3].getId
  let fileMap ← getFileMap
  let mainModule := (← getEnv).mainModule
  liftTermElabM do
    let (base, L, inst, baseEn) ← elabPolicy stx[5]
    let mut decls : Array Endorse.EndorseDecl := #[]
    for cl in stx[6].getArgs do
      let fnId := cl[1]
      -- an endorser not defined yet is checked when it is defined
      let (fn, pending) ← try pure (← realizeGlobalConstNoOverloadWithInfo fnId, false)
        catch _ => pure ((← getCurrNamespace) ++ fnId.getId, true)
      if !pending then
        let some (.fn _) := lookupEntry (← getEnv) fn
          | throwErrorAt fnId "`{fn}` is not an `mp def`, so it cannot be an endorser"
      if decls.any (·.fn == fn) || baseEn.any (·.1 == fn.toString) then
        throwErrorAt fnId "`{fn}` is already an endorser of this policy"
      let src ← elabLabel cl[3] L
      let dst ← elabLabel cl[5] L
      if (← normL (mkApp4 (mkConst ``Lat.le) L inst src dst)).isConstOf ``Bool.true then
        throwErrorAt cl[5] "the endorsement of `{fn}` from {← ppExpr src} to {← ppExpr dst} lowers \
          no label, since {← ppExpr dst} is at least {← ppExpr src}"
      let reason := if cl[6].getNumArgs == 0 then "" else cl[6][1].isStrLit?.getD ""
      if reason.trimAscii.toString.isEmpty then
        throwErrorAt fnId "the endorsement of `{fn}` gives no reason; write `because \"…\"` to say \
          why its results may be labelled {← ppExpr dst} whatever its arguments are"
      let ids := if cl[7].getNumArgs == 0 then #[] else cl[7][1].getSepArgs
      let thms ← if pending then pure (ids.map (·.getId)) else ids.mapM (checkCited fn)
      let line := (cl.getPos?.map fun p => (fileMap.toPosition p).line).getD 0
      let d : Endorse.EndorseDecl :=
        { policy := declName, fn := fn, src := src, dst := dst,
          srcS := toString (← ppExpr src), dstS := toString (← ppExpr dst), reason := reason,
          thms := thms, module := mainModule, line := line, pending := pending }
      decls := decls.push d
    let lits ← decls.toList.mapM fun d =>
      mkAppOptM ``Endorsement.mk #[some L, some (mkStrLit d.fn.toString), some d.src, some d.dst]
    let added ← mkListLit (mkApp (mkConst ``Endorsement) L) lits
    let val ← mkAppM ``Policy.mk #[← mkAppM ``Policy.ext #[base],
      ← mkAppM ``List.append #[← mkAppM ``Policy.endorse #[base], added]]
    let decl := Declaration.defnDecl
      (mkDefinitionValEx declName [] (mkApp (mkConst ``Policy) L) val (.regular 0) .safe [declName])
    addDecl decl (forceExpose := true)
    compileDecl decl
    if let some doc := stx[0].getOptional? then
      addDocStringCore declName (← getDocStringText ⟨doc⟩)
    for d in decls do modifyEnv (Endorse.endorseDecls.addEntry · d)

/-- `#mp_endorsements pol` lists the endorsements of the policy `pol`: for each its labels, its
reason, the theorems it cites, where it is declared, and the flow checks whose derivations use it,
or that none does. -/
syntax (name := mpEndorsements) "#mp_endorsements " term:max : command

@[command_elab mpEndorsements] def elabMpEndorsements : CommandElab := fun stx => liftTermElabM do
  let (pol, _, _, ens) ← elabPolicy stx[1]
  let env ← getEnv
  let checks := (Endorse.flowUses.getState env).filter (·.pol == pol)
  let mut out := [s!"policy `{← ppExpr pol}`: {ens.length} endorsement(s)"]
  for d in Endorse.declsOf env ens do
    let users := checks.toList.filterMap fun u =>
      if u.uses.any (·.1 == d.fn.toString) then some s!"`{Endorse.short u.decl.toString}`" else none
    out := out ++ Endorse.describe d ++ [if users.isEmpty then "  unused: no flow check under \
      this policy calls it" else s!"  used by the checks of {", ".intercalate users}"]
  logInfo (String.intercalate "\n" out)

end Millipede.Meta.FlowCheck
