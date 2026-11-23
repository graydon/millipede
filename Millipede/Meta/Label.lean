import Lean
import Millipede.Meta.Basic
import Millipede.Meta.MpDef
import Millipede.Flow.CT
import Millipede.Flow.Modular
import Millipede.Core.Sec
import Millipede.Meta.Endorse

/-!
# The flow checker and `mp flow`

`mp flow f under pol (x : ℓ) … {r : f₁ := ℓ₁, …}` checks the `mp def` `f` against the flow judgment
of Millipede/Flow/Label.lean. Each parameter gets a label, and one parameter whose type is a
structure may instead get a label for each of its fields. The policy `pol : Flow.Policy L` labels
the externs and lists the endorsements, each of which must be declared with its reason by
`mp policy p := base endorse f from ℓ to ℓ' because "…"`. A parameter passed by `&mut` must hold,
when `f` returns, a value whose label is at most the one declared for it, and `returns ℓ` bounds
the result in the same way.

The checker walks the Core term `f.exp`, callees included, computes the label of every value and
builds a derivation of `Flows pol cap D ⊥ Λ f.exp r`, which the kernel checks. It defines
`f.flows`, the laws `f.flowLawful` of the fields declared, and `f.flow_sound`, the instance of
`Flows.sound`, whose statement lists the policy's endorsers by name. The checker records which
endorsements the derivation uses and in which functions' bodies, for `#mp_endorsements` and
`#mp_report`. With `constant_time b`, every test, `match`, loop condition, index and divisor must
have a label at most `b`, and `f.ct_sound` is the instance of `Flows.steps`. When the term breaks a
rule, the checker reports where the flow ends, its label and the sources of the data that reached
it. A loop's labels are found by iterating the loop's rule until they no longer change.

`mp flow program p under pol …` checks the `init` and `step` of the program `p` with its root
labelled as declared, and defines `p.flow_sound`, the instance of `Program.flow_sound`.

`mp policy pol` puts a policy in force for the rest of the section, and from then on every
`mp def` is checked as it is defined. Its signature gives the labels: a parameter or result of
type `Sec ℓ T` has the label `ℓ`, a parameter whose structure declares fields of type `Sec ℓ T`
is labelled field by field, and everything else has the least label. A function that was checked
this way has a flow signature, and a call of it cites its derivation through `Flows.callAt` or
`Flows.callRefAt` when the arguments have labels at most the declared ones, instead of walking
its body again. A call of any other function walks the callee's body as `mp flow` does. An error
is placed at the statement or argument of the body where the flow ends, or at the result type
or `&mut` parameter whose declared label the function breaks.
-/

namespace Millipede.Meta.FlowCheck

open Lean Elab Command Meta Millipede.Flow

/-! ## Labels in the checker -/

/-- A label with the sources whose data reached it, each with its own label, for messages. -/
structure Lab where
  e : Expr
  srcs : List (String × Expr) := []
deriving Inhabited

/-- The checker's form of `RL`, where a pair records the types of its components. -/
inductive MRL where
  | whole (l : Lab)
  | parts (ls : List Lab)
  | pair (a b : Expr) (r₁ r₂ : MRL)
deriving Inhabited

/-- What the checker knows about one check. -/
structure Cfg where
  L : Expr
  inst : Expr
  pol : Expr
  T : Expr
  D : Expr
  bot : Expr
  dlens : Array Expr
  dtys : Array Expr
  dnames : Array String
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
  label, 2 makes a cited call accept a context label above the callee's, and 3 makes the policy's
  endorsers include every function that any `mp policy` declares an endorser -/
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

partial def rlE (t : Expr) : MRL → FM Expr
  | .whole l => do let c ← read; return mkApp4 (mkConst ``RL.whole) c.L c.T t l.e
  | .parts ls => do
    let c ← read
    return mkApp3 (mkConst ``RL.parts) c.L c.T (← mkListLit c.L (ls.map (·.e)))
  | .pair a b r₁ r₂ => do
    let c ← read
    return mkAppN (mkConst ``RL.pair) #[c.L, c.T, a, b, ← rlE a r₁, ← rlE b r₂]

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
           env := mkApp2 (mkConst ``LEnv.nil) c.L c.T }

def LC.cons (Λ : LC) (t : Expr) (r : MRL) (d : String) : FM LC := do
  let c ← read
  return { tys := t :: Λ.tys, labs := r :: Λ.labs, descs := d :: Λ.descs,
           gam := mkApp3 (mkConst ``List.cons [1]) (mkConst ``Ty) t Λ.gam,
           env := mkAppN (mkConst ``LEnv.cons) #[c.L, c.T, t, Λ.gam, ← rlE t r, Λ.env] }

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
  | .parts _ => return none
  | .pair _ _ r₁ r₂ => do
    let some a ← flat? r₁ | return none
    let some b ← flat? r₂ | return none
    return some (← joinL a b)

/-- The single label of a value, or an error when it is the root labelled by fields. -/
def flat (r : MRL) (what : MessageData) : FM Lab := do
  let some l ← flat? r
    | throwError "{what} uses the root labelled by fields as one value; only its fields may be \
        read and written"
  return l

/-- The least label above `r₁` and `r₂`. -/
partial def joinR : MRL → MRL → FM MRL
  | .whole a, .whole b => return .whole (← joinL a b)
  | .parts as, .parts bs => do
    unless as.length == bs.length do throwError "internal error: field labels of two lengths"
    return .parts (← (as.zip bs).mapM fun (a, b) => joinL a b)
  | .pair a b p q, .pair _ _ p' q' => return .pair a b (← joinR p p') (← joinR q q')
  | .whole l, .pair a b p q => return .pair a b (← joinR (.whole l) p) (← joinR (.whole l) q)
  | .pair a b p q, .whole l => return .pair a b (← joinR p (.whole l)) (← joinR q (.whole l))
  | .whole l, .parts bs => return .parts (← bs.mapM (joinL l))
  | .parts as, .whole l => return .parts (← as.mapM (joinL · l))
  | _, _ => throwError "internal error: labels of two shapes"

def raise (r : MRL) (l : Lab) : FM MRL := joinR r (.whole l)

partial def MRL.beq : MRL → MRL → Bool
  | .whole a, .whole b => a.e == b.e
  | .parts as, .parts bs => as.length == bs.length && (as.zip bs).all fun (a, b) => a.e == b.e
  | .pair _ _ p q, .pair _ _ p' q' => p.beq p' && q.beq q'
  | _, _ => false

/-- A derivation of `RL.Le r r'` at type `t`. -/
partial def leProof (t : Expr) (r r' : MRL) : FM Expr := do
  let c ← read
  let target := mkAppN (mkConst ``RL.Le) #[c.L, c.inst, c.T, t, ← rlE t r, ← rlE t r']
  match r, r' with
  | .whole a, .whole b =>
    unless c.seedBug == 1 || (← leB a.e b.e) do
      throwError "internal error: {← ppLab a.e} is not below {← ppLab b.e}"
    rule ``RL.Le.whole target #[← leProofE a.e b.e]
  | .parts as, .parts bs =>
    let p ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq
      (mkAppN (mkConst ``partsLe) #[c.L, c.inst, ← mkListLit c.L (as.map (·.e)),
        ← mkListLit c.L (bs.map (·.e))]) (mkConst ``Bool.true))
    rule ``RL.Le.parts target #[p]
  | .pair a b p q, .pair _ _ p' q' => rule ``RL.Le.pair target #[← leProof a p p', ← leProof b q q']
  | .whole l, .parts bs =>
    let lam ← withLocalDeclD `x c.L fun x => do
      mkLambdaFVars #[x] (mkApp4 (mkConst ``Lat.le) c.L c.inst l.e x)
    let p ← mkExpectedTypeHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq
      (mkApp3 (mkConst ``List.all [0]) c.L (← mkListLit c.L (bs.map (·.e))) lam)
      (mkConst ``Bool.true))
    rule ``RL.Le.wholeParts target #[p]
  | .whole l, .pair a b p q =>
    rule ``RL.Le.wholePair target #[← leProof a (.whole l) p, ← leProof b (.whole l) q]
  | .pair a b p q, .whole l =>
    rule ``RL.Le.pairWhole target #[← leProof a p (.whole l), ← leProof b q (.whole l)]
  | _, _ => throwError "internal error: no order between labels of two shapes"

/-- Whether `r ≤ r'`. -/
partial def leR : MRL → MRL → FM Bool
  | .whole a, .whole b => leB a.e b.e
  | .parts as, .parts bs =>
    return as.length == bs.length && (← (as.zip bs).allM fun (a, b) => leB a.e b.e)
  | .pair _ _ p q, .pair _ _ p' q' => return (← leR p p') && (← leR q q')
  | .whole l, .parts bs => bs.allM fun b => leB l.e b.e
  | .whole l, .pair _ _ p q => return (← leR (.whole l) p) && (← leR (.whole l) q)
  | .pair _ _ p q, .whole l => return (← leR p (.whole l)) && (← leR q (.whole l))
  | _, _ => return false

/-! ## Atoms, arguments and places -/

def mkALab (Λ : LC) (t a : Expr) (r : MRL) : FM Expr := do
  let c ← read
  return mkAppN (mkConst ``ALab) #[c.L, c.inst, c.T, Λ.gam, Λ.env, t, a, ← rlE t r]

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
    let target := mkAppN (mkConst ``ArgsEnv) #[c.L, c.inst, c.T, Λ.gam, Λ.env, ps, args, Λ'.env]
    return (Λ', ← rule ``ArgsEnv.nil target #[])
  let xs := args.getAppArgs
  let (t, ts, a, as) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!)
  let (r, ha) ← atomR Λ t a
  let (Λ', hs) ← argsEnv Λ ts as descs.tail
  let Λ'' ← Λ'.cons t r (descs.headD "an argument")
  let target := mkAppN (mkConst ``ArgsEnv) #[c.L, c.inst, c.T, Λ.gam, Λ.env, ps, args, Λ''.env]
  return (Λ'', ← rule ``ArgsEnv.cons target #[ha, hs])

/-- The derivation of `ArgsLe Λ args l`. -/
partial def argsLeGo (Λ : LC) (l : Lab) (ps args : Expr) : FM Expr := do
  let c ← read
  let args ← whnf args
  let target := mkAppN (mkConst ``ArgsLe) #[c.L, c.inst, c.T, Λ.gam, Λ.env, ps, args, l.e]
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
  return mkAppN (mkConst ``PRead) #[c.L, c.inst, c.T, c.D, Λ.gam, Λ.env, t, p, ← rlE t r]

/-- The field of the decomposition that the lens `l` is. -/
def partIdx (l : Expr) : FM (Option Nat) := do
  let c ← read
  for i in [:c.dlens.size] do
    if c.dlens[i]! == l then return some i
  for i in [:c.dlens.size] do
    if ← isDefEq c.dlens[i]! l then return some i
  return none

/-- `Λ.get m = parts ℓs` and `D[i]? = some ⟨u, l⟩`, by evaluation. -/
def partProofs (Λ : LC) (m : Expr) (ls : List Lab) (i : Nat) (u l : Expr) : FM (Expr × Expr) := do
  let c ← read
  let lhs := mkAppN (mkConst ``LEnv.get) #[c.L, c.T, c.T, Λ.gam, Λ.env, m]
  let rhs ← rlE c.T (.parts ls)
  let hm ← mkExpectedTypeHint (← mkEqRefl rhs) (← mkEq lhs rhs)
  let sig := mkApp2 (mkConst ``Sigma [1, 0]) (mkConst ``Ty)
    (.lam `u (mkConst ``Ty) (mkApp2 (mkConst ``Lens) c.T (.bvar 0)) .default)
  let entry := mkApp4 (mkConst ``Sigma.mk [1, 0]) (mkConst ``Ty)
    (.lam `u (mkConst ``Ty) (mkApp2 (mkConst ``Lens) c.T (.bvar 0)) .default) u l
  let some_ := mkApp2 (mkConst ``Option.some [1]) sig entry
  let get ← mkAppOptM ``GetElem?.getElem? #[none, none, none, none, none,
    some c.D, some (mkNatLit i)]
  let hd ← mkExpectedTypeHint (← mkEqRefl some_) (← mkEq get some_)
  return (hm, hd)

mutual
/-- The label of the value at a place and its derivation. -/
partial def pread (Λ : LC) (t p : Expr) : FM (MRL × Expr) := do
  let c ← read
  let p ← whnf p
  let xs := p.getAppArgs
  let some n := p.getAppFn.constName? | throwError "internal error: not a place{indentExpr p}"
  match n with
  | ``Place.var =>
    let r ← Λ.get (← memIdx xs[2]!)
    return (r, ← rule ``PRead.var (← mkPRead Λ t p r) #[])
  | ``Place.field =>
    let (s, base, l) := (xs[1]!, xs[3]!, xs[4]!)
    let base' ← whnf base
    if base'.isAppOfArity ``Place.var 3 then
      let k ← memIdx base'.appArg!
      if let .parts ls ← Λ.get k then
        let some i ← partIdx l | throwError "a field of the root is reached through a lens that \
          the declaration of its labels does not name"
        let some li := ls[i]? | throwError "internal error: field {i} has no label"
        let (hm, hd) ← partProofs Λ base'.appArg! ls i t l
        let pr ← mkExpectedTypeHint (← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) c.L li.e))
          (← mkEq (← mkAppOptM ``GetElem?.getElem? #[none, none, none, none, none,
              some (← mkListLit c.L (ls.map (·.e))), some (mkNatLit i)])
            (mkApp2 (mkConst ``Option.some [0]) c.L li.e))
        return (.whole li, ← rule ``PRead.part (← mkPRead Λ t p (.whole li)) #[hm, pr, hd])
    let (rb, hb) ← pread Λ s base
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
    let (ri, _) ← atomR Λ (mkConst ``Ty.u64) i
    ctCheck (← flat ri m!"an index") "an index"
    let l ← joinL (← flat rb m!"an element access") (← flat ri m!"an index")
    let hb' ← preadSub Λ bt base rb (.whole l) hb
    let hi ← atomW Λ (mkConst ``Ty.u64) i l
    let r := MRL.whole l
    return (r, ← rule (if n == ``Place.index then ``PRead.index else ``PRead.slot)
      (← mkPRead Λ t p r) #[hb', hi])
  | ``Place.range =>
    let (bt, base, lo, len) := (mkApp2 (mkConst ``Ty.arr) xs[1]! xs[2]!, xs[3]!, xs[4]!, xs[5]!)
    let (rb, hb) ← pread Λ bt base
    let l ← joinLs [← flat rb m!"a slice", ← flat (← atomR Λ (mkConst ``Ty.u64) lo).1 m!"a bound",
      ← flat (← atomR Λ (mkConst ``Ty.u64) len).1 m!"a bound"]
    let hb' ← preadSub Λ bt base rb (.whole l) hb
    return (.whole l, ← rule ``PRead.range (← mkPRead Λ t p (.whole l))
      #[hb', ← atomW Λ (mkConst ``Ty.u64) lo l, ← atomW Λ (mkConst ``Ty.u64) len l])
  | ``Place.pair2 =>
    let (bt, base, i, j) := (mkApp2 (mkConst ``Ty.arr) xs[1]! xs[2]!, xs[4]!, xs[5]!, xs[6]!)
    let (rb, hb) ← pread Λ bt base
    let l ← joinLs [← flat rb m!"an element access",
      ← flat (← atomR Λ (mkConst ``Ty.u64) i).1 m!"an index",
      ← flat (← atomR Λ (mkConst ``Ty.u64) j).1 m!"an index"]
    let hb' ← preadSub Λ bt base rb (.whole l) hb
    return (.whole l, ← rule ``PRead.pair2 (← mkPRead Λ t p (.whole l))
      #[hb', ← atomW Λ (mkConst ``Ty.u64) i l, ← atomW Λ (mkConst ``Ty.u64) j l])
  | ``Place.rangeS | ``Place.pair2S =>
    let isR := n == ``Place.rangeS
    let st := mkApp2 (mkConst ``Ty.slots) xs[1]! xs[2]!
    let m := if isR then xs[3]! else xs[4]!
    let (a, b) := if isR then (xs[4]!, xs[5]!) else (xs[5]!, xs[6]!)
    let mv := mkApp3 (mkConst ``Atom.var) Λ.gam st m
    let l ← joinLs [← flat (← atomR Λ st mv).1 m!"a slice",
      ← flat (← atomR Λ (mkConst ``Ty.u64) a).1 m!"an index",
      ← flat (← atomR Λ (mkConst ``Ty.u64) b).1 m!"an index"]
    return (.whole l, ← rule (if isR then ``PRead.rangeS else ``PRead.pair2S)
      (← mkPRead Λ t p (.whole l))
      #[← atomW Λ st mv l, ← atomW Λ (mkConst ``Ty.u64) a l, ← atomW Λ (mkConst ``Ty.u64) b l])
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
  return mkAppN (mkConst ``PWrite) #[c.L, c.inst, c.T, c.D, Λ.gam, Λ.env, t, p, ← rlE t r, Λ'.env]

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
    let base' ← whnf base
    if base'.isAppOfArity ``Place.var 3 then
      let k ← memIdx base'.appArg!
      if let .parts ls ← Λ.get k then
        let some i ← partIdx l | throwError "a field of the root is written through a lens that \
          the declaration of its labels does not name"
        let lv ← flat rv m!"a write to a field"
        let Λ' ← Λ.set k (.parts (ls.set i lv))
        let (hm, hd) ← partProofs Λ base'.appArg! ls i t l
        let h ← rule ``PWrite.part (← mkPWrite Λ t p (.whole lv) Λ') #[hm, hd]
        return ← finish Λ' lv h
    let (rb, hb) ← pread Λ s base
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
    let l ← joinLs [← flat rb m!"an element write", ← flat (← atomR Λ (mkConst ``Ty.u64) i).1
      m!"an index", ← flat rv m!"an element write"]
    let hb' ← preadSub Λ bt base rb (.whole l) hb
    let (Λ', hw) ← pwrite Λ bt base (.whole l)
    finish Λ' l (← rule (if n == ``Place.index then ``PWrite.index else ``PWrite.slot)
      (← mkPWrite Λ t p (.whole l) Λ') #[hb', ← atomW Λ (mkConst ``Ty.u64) i l, hw])
  | ``Place.range =>
    let bt := mkApp2 (mkConst ``Ty.arr) xs[1]! xs[2]!
    let (base, lo, len) := (xs[3]!, xs[4]!, xs[5]!)
    let (rb, hb) ← pread Λ bt base
    let l ← joinLs [← flat rb m!"a slice write",
      ← flat (← atomR Λ (mkConst ``Ty.u64) lo).1 m!"a bound",
      ← flat (← atomR Λ (mkConst ``Ty.u64) len).1 m!"a bound", ← flat rv m!"a slice write"]
    let hb' ← preadSub Λ bt base rb (.whole l) hb
    let (Λ', hw) ← pwrite Λ bt base (.whole l)
    finish Λ' l (← rule ``PWrite.range (← mkPWrite Λ t p (.whole l) Λ')
      #[hb', ← atomW Λ (mkConst ``Ty.u64) lo l, ← atomW Λ (mkConst ``Ty.u64) len l, hw])
  | ``Place.pair2 =>
    let bt := mkApp2 (mkConst ``Ty.arr) xs[1]! xs[2]!
    let (base, i, j) := (xs[4]!, xs[5]!, xs[6]!)
    let (rb, hb) ← pread Λ bt base
    let l ← joinLs [← flat rb m!"an element write",
      ← flat (← atomR Λ (mkConst ``Ty.u64) i).1 m!"an index",
      ← flat (← atomR Λ (mkConst ``Ty.u64) j).1 m!"an index", ← flat rv m!"an element write"]
    let hb' ← preadSub Λ bt base rb (.whole l) hb
    let (Λ', hw) ← pwrite Λ bt base (.whole l)
    finish Λ' l (← rule ``PWrite.pair2 (← mkPWrite Λ t p (.whole l) Λ')
      #[hb', ← atomW Λ (mkConst ``Ty.u64) i l, ← atomW Λ (mkConst ``Ty.u64) j l, hw])
  | ``Place.rangeS | ``Place.pair2S =>
    let isR := n == ``Place.rangeS
    let st := mkApp2 (mkConst ``Ty.slots) xs[1]! xs[2]!
    let m := if isR then xs[3]! else xs[4]!
    let (a, b) := if isR then (xs[4]!, xs[5]!) else (xs[5]!, xs[6]!)
    let mv := mkApp3 (mkConst ``Atom.var) Λ.gam st m
    let l ← joinLs [← flat (← atomR Λ st mv).1 m!"a slice write",
      ← flat (← atomR Λ (mkConst ``Ty.u64) a).1 m!"an index",
      ← flat (← atomR Λ (mkConst ``Ty.u64) b).1 m!"an index", ← flat rv m!"a slice write"]
    let Λ' ← Λ.set (← memIdx m) (.whole l)
    finish Λ' l (← rule (if isR then ``PWrite.rangeS else ``PWrite.pair2S)
      (← mkPWrite Λ t p (.whole l) Λ')
      #[← atomW Λ st mv l, ← atomW Λ (mkConst ``Ty.u64) a l, ← atomW Λ (mkConst ``Ty.u64) b l])
  | _ => throwError "internal error: not a place{indentExpr p}"

/-- The label of whether a place's obligations hold. -/
partial def pcheckLab (Λ : LC) (p : Expr) : FM Lab := do
  let p ← whnf p
  let xs := p.getAppArgs
  let some n := p.getAppFn.constName? | throwError "internal error: not a place{indentExpr p}"
  let u64 := mkConst ``Ty.u64
  match n with
  | ``Place.var => botLab
  | ``Place.field => pcheckLab Λ xs[3]!
  | ``Place.index => joinL (← pcheckLab Λ xs[4]!) (← flat (← atomR Λ u64 xs[5]!).1 m!"an index")
  | ``Place.slot =>
    joinLs [← pcheckLab Λ xs[4]!, ← flat (← pread Λ (← baseTy n xs) xs[4]!).1 m!"a cell",
      ← flat (← atomR Λ u64 xs[5]!).1 m!"an index"]
  | ``Place.range => joinLs [← pcheckLab Λ xs[3]!, ← flat (← atomR Λ u64 xs[4]!).1 m!"a bound",
      ← flat (← atomR Λ u64 xs[5]!).1 m!"a bound"]
  | ``Place.pair2 => joinLs [← pcheckLab Λ xs[4]!, ← flat (← atomR Λ u64 xs[5]!).1 m!"an index",
      ← flat (← atomR Λ u64 xs[6]!).1 m!"an index"]
  | ``Place.rangeS =>
    let st := mkApp2 (mkConst ``Ty.slots) xs[1]! xs[2]!
    joinLs [← flat (← atomR Λ st (mkApp3 (mkConst ``Atom.var) Λ.gam st xs[3]!)).1 m!"a slice",
      ← flat (← atomR Λ u64 xs[4]!).1 m!"a bound", ← flat (← atomR Λ u64 xs[5]!).1 m!"a bound"]
  | ``Place.pair2S =>
    let st := mkApp2 (mkConst ``Ty.slots) xs[1]! xs[2]!
    joinLs [← flat (← atomR Λ st (mkApp3 (mkConst ``Atom.var) Λ.gam st xs[4]!)).1 m!"a slice",
      ← flat (← atomR Λ u64 xs[5]!).1 m!"an index", ← flat (← atomR Λ u64 xs[6]!).1 m!"an index"]
  | _ => throwError "internal error: not a place{indentExpr p}"

/-- The derivation of `PCheck D Λ p l`. -/
partial def pcheck (Λ : LC) (t p : Expr) (l : Lab) : FM Expr := do
  let c ← read
  let p ← whnf p
  let xs := p.getAppArgs
  let u64 := mkConst ``Ty.u64
  let target := mkAppN (mkConst ``PCheck) #[c.L, c.inst, c.T, c.D, Λ.gam, Λ.env, t, p, l.e]
  let some n := p.getAppFn.constName? | throwError "internal error: not a place{indentExpr p}"
  match n with
  | ``Place.var => rule ``PCheck.var target #[]
  | ``Place.field => rule ``PCheck.field target #[← pcheck Λ xs[1]! xs[3]! l]
  | ``Place.index =>
    rule ``PCheck.index target #[← pcheck Λ (← baseTy n xs) xs[4]! l, ← atomW Λ u64 xs[5]! l]
  | ``Place.slot =>
    let bt ← baseTy n xs
    let (rb, hb) ← pread Λ bt xs[4]!
    rule ``PCheck.slot target #[← pcheck Λ bt xs[4]! l, ← preadSub Λ bt xs[4]! rb (.whole l) hb,
      ← atomW Λ u64 xs[5]! l]
  | ``Place.range =>
    rule ``PCheck.range target #[← pcheck Λ (mkApp2 (mkConst ``Ty.arr) xs[1]! xs[2]!) xs[3]! l,
      ← atomW Λ u64 xs[4]! l, ← atomW Λ u64 xs[5]! l]
  | ``Place.pair2 =>
    rule ``PCheck.pair2 target #[← pcheck Λ (mkApp2 (mkConst ``Ty.arr) xs[1]! xs[2]!) xs[4]! l,
      ← atomW Λ u64 xs[5]! l, ← atomW Λ u64 xs[6]! l]
  | ``Place.rangeS =>
    let st := mkApp2 (mkConst ``Ty.slots) xs[1]! xs[2]!
    rule ``PCheck.rangeS target #[← atomW Λ st (mkApp3 (mkConst ``Atom.var) Λ.gam st xs[3]!) l,
      ← atomW Λ u64 xs[4]! l, ← atomW Λ u64 xs[5]! l]
  | ``Place.pair2S =>
    let st := mkApp2 (mkConst ``Ty.slots) xs[1]! xs[2]!
    rule ``PCheck.pair2S target #[← atomW Λ st (mkApp3 (mkConst ``Atom.var) Λ.gam st xs[4]!) l,
      ← atomW Λ u64 xs[5]! l, ← atomW Λ u64 xs[6]! l]
  | _ => throwError "internal error: not a place{indentExpr p}"

/-! ## Calls and externs -/

/-- `RArgsEnv D Λ args Λ'` with the callee's labels. -/
partial def rargsEnv (Λ : LC) (ps os args : Expr) : FM (LC × Expr) := do
  let c ← read
  let args ← whnf args
  let xs := args.getAppArgs
  let some n := args.getAppFn.constName? | throwError "internal error: not arguments"
  let mk (Λ' : LC) := mkAppN (mkConst ``RArgsEnv)
    #[c.L, c.inst, c.T, c.D, Λ.gam, Λ.env, ps, os, args, Λ'.env]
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
  | .parts _ => throwError "internal error: field labels on a pair"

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
      #[c.L, c.inst, c.T, c.D, Λ.gam, Λ.env, ps, os, args, ← rlE tupOs r, Λ'.env]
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
    let llo ← flat (← atomR Λ u64 bx[3]!).1 m!"a bound"
    let llen ← flat (← atomR Λ u64 bx[4]!).1 m!"a bound"
    return ← joinLs [la, llo, llen, ← eInLab Λ xs[3]!]
  if n == ``EArgs.bufOut then return ← eInLab Λ xs[3]!
  if n == ``EArgs.sliceOut then
    let lc ← flat (← atomR Λ u64 xs[5]!).1 m!"a capacity"
    return ← joinL lc (← eInLab Λ xs[6]!)
  throwError "internal error: not extern arguments"

/-- The derivation of `EIn D Λ args l`. -/
partial def eIn (Λ : LC) (ps args : Expr) (l : Lab) : FM Expr := do
  let c ← read
  let args ← whnf args
  let xs := args.getAppArgs
  let u64 := mkConst ``Ty.u64
  let target := mkAppN (mkConst ``EIn) #[c.L, c.inst, c.T, c.D, Λ.gam, Λ.env, ps, args, l.e]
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
    rule ``EIn.bufSlice target #[← preadSub Λ aty bx[2]! ra (.whole l) ha, ← atomW Λ u64 bx[3]! l,
      ← atomW Λ u64 bx[4]! l, ← eIn Λ xs[1]! xs[3]! l]
  | ``EArgs.bufOut => rule ``EIn.bufOut target #[← eIn Λ xs[1]! xs[3]! l]
  | ``EArgs.sliceOut =>
    rule ``EIn.sliceOut target #[← atomW Λ u64 xs[5]! l, ← eIn Λ xs[1]! xs[6]! l]
  | _ => throwError "internal error: not extern arguments"

/-- The writes of an extern into its output slices, with bytes labelled `lb`. -/
partial def eFill (Λ₀ : LC) (ps args : Expr) (lb : Lab) (Λ : LC) : FM (LC × Expr) := do
  let c ← read
  let args ← whnf args
  let xs := args.getAppArgs
  let u64 := mkConst ``Ty.u64
  let mk (Λ' : LC) := mkAppN (mkConst ``EFill)
    #[c.L, c.inst, c.T, c.D, Λ₀.gam, Λ₀.env, ps, args, lb.e, Λ.env, Λ'.env]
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
    let la ← joinLs [← flat ra m!"an output slice", ← flat (← atomR Λ₀ u64 lo).1 m!"a bound", lb]
    let ha' ← preadSub Λ aty a ra (.whole la) ha
    let (Λ₁, hw) ← pwrite Λ aty a (.whole la)
    let (Λ', hs) ← eFill Λ₀ xs[1]! xs[6]! lb Λ₁
    return (Λ', ← rule ``EFill.sliceOut (mk Λ')
      #[ha', ← atomW Λ₀ u64 lo la, ← leProofE lb.e la.e, hw, hs])
  | _ => throwError "internal error: not extern arguments"

/-- The tuple of the loop-carried variables, as a label. -/
partial def carryRead (Λ : LC) (ts cs : Expr) : FM (MRL × Expr) := do
  let c ← read
  let cs ← whnf cs
  let xs := cs.getAppArgs
  let tupTs := mkApp (mkConst ``Ty.tup) ts
  let mk (r : MRL) := do
    return mkAppN (mkConst ``CarryRead) #[c.L, c.inst, c.T, Λ.gam, Λ.env, ts, cs, ← rlE tupTs r]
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
    return mkAppN (mkConst ``CarryWB) #[c.L, c.inst, c.T, Λ.gam, Λ.env, ts, cs, ← rlE tupTs r,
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
  return mkAppN (mkConst ``Flows) #[c.L, c.inst, c.pol, c.cap, c.T, c.D, Λ.gam, t, pc.e, Λ.env, e,
    ← rlE t r]

def subFlows (Λ : LC) (t : Expr) (pc : Lab) (e : Expr) (r r' : MRL) (h : Expr) : FM Expr := do
  if r.beq r' then return h
  rule ``Flows.sub (← mkFlows Λ t pc e r') #[h, ← leProof t r r']

def strLit (e : Expr) : MetaM String := do
  match ← whnf e with
  | .lit (.strVal s) => return s
  | e => throwError "internal error: not a string{indentExpr e}"

/-- A proof of `pol.find name = res`, where `res` gives the endorsement's two labels, by evaluation
in the kernel. -/
def findProof (name : String) (res : Option (Expr × Expr)) : FM Expr := do
  let c ← read
  let lhs ← mkAppM ``Policy.find #[c.pol, mkStrLit name]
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
    unless ← leR r (.whole { e := src }) do
      let what := match pn[j]? with
        | some x => m!"the argument for parameter `{x}`"
        | none => m!"an argument"
      let some a ← flat? r
        | throwError "the endorser `{shortName name}` is declared for arguments labelled \
            {← ppLab src}, and {what} has labels above it"
      throwError "the endorser `{shortName name}` is declared for arguments labelled \
        {← ppLab src}, and {what} has label {← ppLab a.e}{← srcPhrase a src}"
  let rec go (tys : List Expr) (labs : List MRL) : FM (LC × Expr) := do
    match tys, labs with
    | t :: ts, r :: rs =>
      let (Λ', h) ← go ts rs
      let Λ'' ← Λ'.cons t r ""
      let target := mkAppN (mkConst ``LEnv.AtMost) #[c.L, c.inst, c.T, Λ''.gam, Λ''.env, src]
      return (Λ'', ← rule ``LEnv.AtMost.cons target #[← leProof t r (.whole { e := src }), h])
    | _, _ =>
      let Λ' ← LC.nil
      let target := mkAppN (mkConst ``LEnv.AtMost) #[c.L, c.inst, c.T, Λ'.gam, Λ'.env, src]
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
  /-- whether `f.flows` is stated for every root type and decomposition, which it is when no
  parameter is labelled by fields -/
  poly : Bool
  T : Expr
  D : Expr
  /-- the endorsements `f.flows` uses, each with the function whose body calls the endorser -/
  uses : Array (String × String) := #[]
deriving Inhabited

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
derivation: the callee was checked under the same policy, at the same root or for every root, at
a context label at least `pc` or at every one, and under a ceiling the caller's admits. -/
def citable? (pc : Lab) (body : Expr) : FM (Option (Name × FlowSig × Expr × Expr × Expr)) := do
  let c ← read
  let .const bn _ := body | return none
  let g := bn.getPrefix
  unless bn == g ++ `exp do return none
  let some sig := (flowSigs.getState (← getEnv)).find? g | return none
  unless sig.pol == c.pol do return none
  unless sig.poly || (sig.T == c.T && sig.D == c.D) do return none
  unless ← capLeB sig.cap do return none
  let hg := if sig.poly then mkApp2 (mkConst (g ++ `flows)) c.T c.D else mkConst (g ++ `flows)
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
    let target := mkAppN (mkConst ``ArgsEnv) #[c.L, c.inst, c.T, Λ.gam, Λ.env, ps, args, Λ'.env]
    return (Λ', ← rule ``ArgsEnv.nil target #[])
  let xs := args.getAppArgs
  let (t, ts, a, as) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!)
  let (r, ha) ← atomR Λ t a
  let rg := decl.headD r
  argAtMost r rg (names.headD "") g
  let ha ← subALab Λ t a r rg ha
  let (Λ', hs) ← argsTo Λ ts as decl.tail names.tail g
  let Λ'' ← Λ'.cons t rg (names.headD "")
  let target := mkAppN (mkConst ``ArgsEnv) #[c.L, c.inst, c.T, Λ.gam, Λ.env, ps, args, Λ''.env]
  return (Λ'', ← rule ``ArgsEnv.cons target #[ha, hs])

/-- `RArgsEnv D Λ args Λg` with the callee's declared labels `decl`. -/
partial def rargsTo (Λ : LC) (ps os args : Expr) (decl : List MRL) (names : List String)
    (g : Name) : FM (LC × Expr) := do
  let c ← read
  let args ← whnf args
  let xs := args.getAppArgs
  let some n := args.getAppFn.constName? | throwError "internal error: not arguments"
  let mk (Λ' : LC) := mkAppN (mkConst ``RArgsEnv)
    #[c.L, c.inst, c.T, c.D, Λ.gam, Λ.env, ps, os, args, Λ'.env]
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
  let done (t : Expr) (r : MRL) (cn : Name) (prems : Array Expr) : FM (MRL × Expr) := do
    return (r, ← rule cn (← mkFlows Λ t pc e r) prems)
  match n with
  | ``Exp.atom =>
    let (r, h) ← atomR Λ xs[1]! xs[2]!
    done xs[1]! r ``Flows.atom #[h]
  | ``Exp.let_ =>
    let (s, t, e₁, e₂) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!)
    let (r₁, h₁) ← expr pc Λ e₁
    let (r₂, h₂) ← expr pc (← Λ.cons s r₁ "a local") e₂
    done t r₂ ``Flows.let_ #[h₁, h₂]
  | ``Exp.ite =>
    let (t, cnd, e₁, e₂) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!)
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
    let pr ← whnf xs[3]!
    let (l, h) ← argsLe Λ xs[1]! xs[4]! m!"an operation"
    if pr.isConstOf ``Prim.udiv || pr.isConstOf ``Prim.umod then ctCheck l "a division"
    done xs[2]! (.whole l) ``Flows.prim #[h]
  | ``Exp.call =>
    let (ps, t, name, body, args) := (xs[1]!, xs[2]!, ← strLit xs[3]!, xs[4]!, xs[5]!)
    if (c.endorse.lookup name).isNone then
      if let some (g, sig, hg, _, hpc) ← citable? pc body then
        let (_, ha) ← argsTo Λ ps args sig.params sig.pnames g
        for u in sig.uses do c.uses.modify fun us => if us.contains u then us else us.push u
        return ← done t sig.result ``Flows.callAt #[← findProof name none, ha, hg, hpc,
          ← capLeProof sig.cap]
    let (Λ', ha) ← argsEnv Λ ps args []
    let (rb, hb) ← walkBody pc Λ' body name
    match c.endorse.lookup name with
    | none => done t rb ``Flows.call #[← findProof name none, ha, hb]
    | some (src, dst) =>
      endorserPc pc name
      let hs ← atMost Λ' src name
      recordUse name
      let l : Lab := { e := dst, srcs := [(s!"the result of endorser `{shortName name}`", dst)] }
      done t (.whole l) ``Flows.callE #[← findProof name (some (src, dst)),
        ← leProofE pc.e c.bot, ha, hs, hb]
  | ``Exp.ok | ``Exp.err =>
    let (ty, a) := if n == ``Exp.ok then (xs[2]!, xs[3]!) else (xs[1]!, xs[3]!)
    let rt := mkApp2 (mkConst ``Ty.result) xs[1]! xs[2]!
    let l ← flat (← atomR Λ ty a).1 m!"a result"
    done rt (.whole l) (if n == ``Exp.ok then ``Flows.ok else ``Flows.err) #[← atomW Λ ty a l]
  | ``Exp.match_ =>
    let (ε, α, t, s, eE, eO) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[6]!)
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
  | ``Exp.case =>
    let (ty, p, q, u, s, eP, eQ) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[7]!, xs[8]!)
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
  | ``Exp.ext | ``Exp.extMut =>
    let isMut := n == ``Exp.extMut
    let (sig, args) := if isMut then (xs[2]!, xs[3]!) else (xs[1]!, xs[2]!)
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
      let (rk, hk) ← expr pc (← Λ'.cons u64 (.whole (← joinL sink res)) "an extern result") xs[4]!
      done xs[1]! rk ``Flows.extMut #[hin, ← leProofE la.e sink.e, ← leProofE pc.e sink.e, hnr,
        hf, hk]
  | ``Exp.mk =>
    let (ps, t, ctor, args) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!)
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
    let (l, h) ← argsLe Λ ps args m!"a constructor"
    done t (.whole l) ``Flows.mk #[h]
  | ``Exp.read =>
    let (r, h) ← pread Λ xs[1]! xs[2]!
    done xs[1]! r ``Flows.read #[h]
  | ``Exp.assign =>
    let (t, u, p, a, k) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!, xs[5]!)
    let (ra, ha) ← atomR Λ t a
    let (Λ', hw) ← pwrite Λ t p ra
    let (rk, hk) ← expr pc Λ' k
    done u rk ``Flows.assign #[ha, hw, hk]
  | ``Exp.put =>
    let (t, nn, u, p, i, a, k) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[6]!, xs[7]!)
    let st := mkApp2 (mkConst ``Ty.slots) t nn
    let (rp, hp) ← pread Λ st p
    let l ← joinLs [← flat rp m!"a cell write", ← flat (← atomR Λ u64 i).1 m!"an index",
      ← flat (← atomR Λ t a).1 m!"a cell write"]
    let (Λ', hw) ← pwrite Λ st p (.whole l)
    let (rk, hk) ← expr pc Λ' k
    done u rk ``Flows.put #[← preadSub Λ st p rp (.whole l) hp, ← atomW Λ u64 i l,
      ← atomW Λ t a l, hw, hk]
  | ``Exp.take =>
    let (t, nn, u, p, i, k) := (xs[1]!, xs[2]!, xs[3]!, xs[5]!, xs[6]!, xs[7]!)
    let st := mkApp2 (mkConst ``Ty.slots) t nn
    let (rp, hp) ← pread Λ st p
    let l ← joinL (← flat rp m!"a cell") (← flat (← atomR Λ u64 i).1 m!"an index")
    let (Λ', hw) ← pwrite Λ st p (.whole l)
    let (rk, hk) ← expr pc (← Λ'.cons t (.whole l) "a cell's value") k
    done u rk ``Flows.take #[← preadSub Λ st p rp (.whole l) hp, ← atomW Λ u64 i l, hw, hk]
  | ``Exp.borrowShr =>
    let (t, u, v, p, body, k) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[6]!)
    let (rp, hp) ← pread Λ t p
    let (rb, hb) ← expr pc (← Λ.cons t rp "a borrow") body
    let (rk, hk) ← expr pc (← Λ.cons u rb "a borrow's result") k
    done v rk ``Flows.borrowShr #[hp, hb, hk]
  | ``Exp.borrowMut =>
    let (t, u, v, p, body, k) := (xs[1]!, xs[2]!, xs[3]!, xs[4]!, xs[5]!, xs[6]!)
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
  | ``Exp.callRef =>
    let (ps, os, t, u, name, body, args, k) :=
      (xs[1]!, xs[2]!, xs[3]!, xs[4]!, ← strLit xs[5]!, xs[7]!, xs[8]!, xs[9]!)
    if (c.endorse.lookup name).isNone then
      if let some (g, sig, hg, _, hpc) ← citable? pc body then
        let (_, ha) ← rargsTo Λ ps os args sig.params sig.pnames g
        for u in sig.uses do c.uses.modify fun us => if us.contains u then us else us.push u
        let .pair _ _ rr ro := sig.result | throwError "internal error: hand-back of `{g}`"
        let (Λ', hw) ← rargsWB Λ ps os args ro
        let (rk, hk) ← expr pc (← Λ'.cons t rr "a call's result") k
        return ← done u rk ``Flows.callRefAt #[← findProof name none, ha, hg, hpc,
          ← capLeProof sig.cap, hw, hk]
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
      done u rk ``Flows.callRef #[← findProof name none, ha, hb', hw, hk]
    | some (src, dst) =>
      endorserPc pc name
      let hs ← atMost Λb src name
      recordUse name
      let l : Lab := { e := dst, srcs := [(s!"the result of endorser `{shortName name}`", dst)] }
      let (Λ', hw) ← rargsWB Λ ps os args (.whole l)
      let (rk, hk) ← expr pc (← Λ'.cons t (.whole l) "an endorsed value") k
      done u rk ``Flows.callRefE #[← findProof name (some (src, dst)), ← leProofE pc.e c.bot, ha,
        hs, hb, hw, hk]
  | ``Exp.guard =>
    let g ← whnf xs[1]!
    let gx := g.getAppArgs
    let l ← pcheckLab Λ gx[2]!
    let rt := mkApp2 (mkConst ``Ty.result) (mkConst ``Ty.unit) (mkConst ``Ty.unit)
    done rt (.whole l) ``Flows.guard #[← pcheck Λ gx[1]! gx[2]! l]
  | ``Exp.loop =>
    let (ts, s, u, cs, init, cnd, body, k) :=
      (xs[1]!, xs[2]!, xs[3]!, xs[5]!, xs[6]!, xs[7]!, xs[8]!, xs[9]!)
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
      let Λb ← (← Λi.cons s ra "a loop's accumulator").cons u64 (.whole (← botLab)) "a counter"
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
    let Λb ← (← Λi.cons s ra "a loop's accumulator").cons u64 (.whole (← botLab)) "a counter"
    let pc' ← joinL pc lc
    let (rcnd, hc) ← expr pc' Λb cnd
    let (rb, hb) ← expr pc' Λb body
    let (rk, hk) ← expr pc (← Λi.cons s ra "a loop's result") k
    done u rk ``Flows.loop #[← subALab Λ s init ra0 ra hi0, hcr, ← leProof tupTs rc0 rc, hcw,
      ← capProof lc,
      ← subFlows Λb (mkConst ``Ty.bool) pc' cnd rcnd (.whole lc) hc,
      ← subFlows Λb pt pc' body rb (.pair s tupTs ra rc) hb,
      ← leProof s (.whole lc) ra, ← leProof tupTs (.whole lc) rc, hk]
  | _ => throwError "internal error: not a Core term{indentExpr e}"
where
  /-- The label of the tuple of a context's values. -/
  tupR (ps : Expr) (labs : List MRL) : FM MRL := do
    let ps ← whnf ps
    if ps.isAppOfArity ``List.cons 3 then
      let (t, ts) := (ps.appFn!.appArg!, ps.appArg!)
      return .pair t (mkApp (mkConst ``Ty.tup) ts) labs.head! (← tupR ts labs.tail)
    return .whole (← botLab)
  mkFlowsTup (Λ : LC) (t : Expr) (pc : Lab) (e : Expr) (Λ' : LC) : FM Expr := do
    let c ← read
    return mkAppN (mkConst ``Flows) #[c.L, c.inst, c.pol, c.cap, c.T, c.D, Λ.gam, t, pc.e, Λ.env,
      e, mkAppN (mkConst ``LEnv.toRL) #[c.L, c.inst, c.T, Λ'.gam, Λ'.env]]
  subFlowsRaw (_Λ : LC) (_t : Expr) (_pc : Lab) (_e : Expr) (_Λ' : LC) (_r : MRL) (h : Expr) :
      FM Expr := return h
end

/-! ## The result -/

/-- Check that the label `r` of what a function hands back is at most the declared `r'`, naming the
first part that is not, with the sources of its data. `descs` names the parts of a pair from the
left, and `fields` the fields of the root. An error is placed at the syntax that `refs` gives
for its part, in the order of `descs`. -/
partial def checkLe (r r' : MRL) (desc : String) (descs : List String) (fields : Array String)
    (refs : List Syntax := []) : FM Unit := do
  match r, r' with
  | .pair _ _ p q, .pair _ _ p' q' =>
    checkLe p p' (descs.headD desc) [] fields refs.head?.toList
    checkLe q q' desc descs.tail fields refs.tail
  | _, _ =>
  withRef (refs.headD (← getRef)) do
  match r, r' with
  | .parts ls, .parts ls' =>
    let mut bad : Array (String × Lab × Lab) := #[]
    for i in [:ls'.length] do
      let (a, b) := (ls[i]!, ls'[i]!)
      unless ← leB a.e b.e do bad := bad.push (fields[i]?.getD s!"{i}", a, b)
    if let some (f, a, b) := bad[0]? then
      if bad.size == 1 then
        throwError "field `{f}` of {desc} has label {← ppLab a.e} when the function returns, \
          above its declared label {← ppLab b.e}{← srcPhrase a b.e}"
      let names := ", ".intercalate (bad.toList.map fun (f, _, _) => s!"`{f}`")
      let all ← joinLs (bad.toList.map (·.2.1))
      throwError "fields {names} of {desc} have labels above their declared labels when the \
          function returns; the first, `{f}`, has label {← ppLab a.e} and is declared \
          {← ppLab b.e}{← srcPhrase all b.e}"
  | _, _ =>
    unless ← leR r r' do
      let some a ← flat? r | throwError "{desc} has a label above its declared label"
      let some b ← flat? r' | throwError "{desc} has a label above its declared label"
      throwError "{desc} has label {← ppLab a.e} when the function returns, above its declared \
        label {← ppLab b.e}{← srcPhrase a b.e}"

/-! ## `mp flow` -/

register_option mp.flow.maxHeartbeats : Nat := {
  defValue := 1000000
  descr := "the heartbeats, in thousands, that the flow check of an `mp def` or `mp program` under \
    `mp policy` may take, apart from those of the rest of the command"
}

/-- Run the flow check `x` with a heartbeat budget of its own, `mp.flow.maxHeartbeats`. -/
def withFlowBudget {α : Type} (x : TermElabM α) : TermElabM α := do
  let n := mp.flow.maxHeartbeats.get (← getOptions)
  withTheReader Core.Context (fun ctx => { ctx with maxHeartbeats := n * 1000 })
    (withCurrHeartbeats x)

register_option mp.flow.seedBug : Nat := {
  defValue := 0
  descr := "test only: 1 makes the flow checker forget to raise the result of an `if` by the \
    label of its condition, 2 makes it cite a callee's derivation under a context label above \
    the callee's, and 3 makes it treat as an endorser every function that any `mp policy` \
    declares one, so that the kernel rejects the derivation it builds"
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
    if (Endorse.findDecl env name src dst).isNone then
      throwErrorAt stx "the policy lists `{name}` as an endorser from {← ppExpr src} to \
        {← ppExpr dst}, but no `mp policy … endorse … because` declares that endorsement"
  if mp.flow.seedBug.get (← getOptions) == 3 then
    -- the seeded hole: every declared endorsement over this lattice counts
    let mut extra := endorse
    for d in Endorse.endorseDecls.getState env do
      if extra.any (·.1 == d.fn.toString) then continue
      if ← isDefEq (← inferType d.src) L then extra := extra ++ [(d.fn.toString, d.src, d.dst)]
    return (pol, L, inst, extra)
  return (pol, L, inst, endorse)

/-- A field of a structure type `T`: its name, its lens and its type. -/
def structFields (T : Expr) : MetaM (Name × Array (Name × Expr × Expr)) := do
  let T ← whnf T
  let S := T.appFn!.appArg!
  let some sn := S.getAppFn.constName? | throwError "the root labelled by fields must be a structure"
  let some info := lookupAdt (← getEnv) sn | throwError "`{sn}` is not a structure with `deriving Data`"
  let .struct fs _ := info.kind | throwError "`{sn}` is not a structure"
  let out ← fs.mapM fun f => do
    let l := mkConst f.lens
    let lty ← whnf (← inferType l)
    return (f.name, l, lty.appArg!)
  return (sn, out)

/-- The label written `l`, a term of the lattice `L`, normalised. -/
def elabLabel (l : Syntax) (L : Expr) : TermElabM Expr := do
  let e ← Term.elabTermEnsuringType l L
  Term.synthesizeSyntheticMVarsNoPostponing
  normL (← instantiateMVars e)

/-- The decomposition of the root into its declared fields, the labels of the fields, and the
field names. -/
def partsOf (L T : Expr) (fields : Array (Name × Expr × Expr)) (decl : Array (Syntax × Syntax))
    (what : String) : TermElabM (Expr × List Lab × Array String) := do
  let mut entries : Array Expr := #[]
  let mut labs : List Lab := []
  let mut names : Array String := #[]
  let lamT := Expr.lam `u (mkConst ``Ty) (mkApp2 (mkConst ``Lens) T (.bvar 0)) .default
  for (f, ℓ) in decl do
    let some (fn, l, u) := fields.find? (·.1 == f.getId)
      | throwErrorAt f "`{f.getId}` is not a field of the root"
    let e ← elabLabel ℓ L
    entries := entries.push (mkApp4 (mkConst ``Sigma.mk [1, 0]) (mkConst ``Ty) lamT u l)
    labs := labs ++ [{ e, srcs := [(s!"field `{fn}` of {what}", e)] }]
    names := names.push fn.toString
  let D ← mkListLit (mkApp2 (mkConst ``Sigma [1, 0]) (mkConst ``Ty) lamT) entries.toList
  return (D, labs, names)

/-- The decomposition with no fields, of the root `T`. -/
def emptyDecomp (T : Expr) : MetaM Expr :=
  mkListLit (mkApp2 (mkConst ``Sigma [1, 0]) (mkConst ``Ty)
    (.lam `u (mkConst ``Ty) (mkApp2 (mkConst ``Lens) T (.bvar 0)) .default)) []

/-- A proof of `LawfulL D` for a concrete decomposition, by conjunctions and `rfl`. -/
partial def proveLawfulL (p : Expr) : MetaM Expr := do
  let p' ← whnf p
  if p'.isConstOf ``True then return mkConst ``True.intro
  if p'.isAppOfArity ``And 2 then
    return mkApp4 (mkConst ``And.intro) p'.appFn!.appArg! p'.appArg!
      (← proveLawfulL p'.appFn!.appArg!) (← proveLawfulL p'.appArg!)
  forallTelescopeReducing p' fun xs body => do
    let some (_, _, rhs) := body.eq? | throwError "internal error: field law{indentExpr body}"
    mkLambdaFVars xs (← mkExpectedTypeHint (← mkEqRefl rhs) body)

/-- `Lawful D` for a concrete decomposition. -/
def proveLawful (T D : Expr) : MetaM Expr := do
  let l ← proveLawfulL (mkApp2 (mkConst ``LawfulL) T D)
  return mkApp3 (mkConst ``Lawful.ofL) T D l

/-- Add a theorem, reporting a kernel rejection plainly. -/
def addThmChecked (name : Name) (type value : Expr) (what : MessageData) : MetaM Unit := do
  try
    -- checked now, so that a rejection is reported here
    withOptions (·.setBool `Elab.async false) do
      addDecl (.thmDecl { name, levelParams := [], type, value })
  catch _ =>
    throwError "the kernel rejects the flow derivation that the checker built for {what}"

/-- The configuration of a check. -/
def mkCfg (pol L inst T D : Expr) (endorse : List (String × Expr × Expr))
    (fields : Array (Name × Expr × Expr)) (names : Array String) (capB : Option Expr := none) :
    MetaM Cfg := do
  let cap := match capB with
    | some b => mkApp2 (mkConst ``Option.some [0]) L b
    | none => mkApp (mkConst ``Option.none [0]) L
  let bot ← normL (mkApp2 (mkConst ``Lat.bot) L inst)
  let dl := names.filterMap fun n => (fields.find? (·.1.toString == n)).map (·.2.1)
  let dt := names.filterMap fun n => (fields.find? (·.1.toString == n)).map (·.2.2)
  return { L, inst, pol, T, D, bot, dlens := dl, dtys := dt, dnames := names, endorse, cap, capB,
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
    (ret : MRL → MRL) (mutLab : Name → MRL) : TermElabM (MRL × List String) := do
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
        let .pair _ _ _ rc₂ ← run (splitPair a rest rc) | throwError "internal error: result"
        return .pair a rest (mutLab m) (← tup ms rest rc₂)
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

/-- Add the theorems of a check of `f`: `f.flows`, the derivation `h` of `ty`; `f.flowLawful`, the
laws of the decomposition; `f.flow_sound`, the instance of `Flows.sound`; and in constant-time mode
`f.ct_sound`, the instance of `Flows.steps`. `f.flows` is stated for every value of the variables
`vars`, which may be the root `T` with its decomposition `D` and the context label, and the
instances are taken at the values `dflt`, which are the root `Unit` and the least label. -/
def emitFlowThms (cfg : Cfg) (declName short : Name) (gen : String) (ty h Λenv expC : Expr)
    (vars dflt : Array Expr) : TermElabM Unit := do
  let L := cfg.L
  let inst := cfg.inst
  let pol := cfg.pol
  let flowsN := declName ++ `flows
  addThmChecked flowsN (← mkForallFVars vars ty) (← mkLambdaFVars vars h) m!"`{short}`"
  let T := cfg.T.replaceFVars vars dflt
  let D := cfg.D.replaceFVars vars dflt
  let Λenv := Λenv.replaceFVars vars dflt
  let flowsC := mkAppN (mkConst flowsN) dflt
  addDocStringCore flowsN s!"The flow derivation of `{short}` under the declared labels \
    (generated by `{gen}`)."
  let hD ← proveLawful T D
  unless cfg.T.isFVar do
    addThmChecked (declName ++ `flowLawful) (mkApp2 (mkConst ``Lawful) T D) hD m!"`{short}`"
    addDocStringCore (declName ++ `flowLawful) s!"The fields of the root of `{short}` are \
      independent (generated by `{gen}`)."
  -- the noninterference statement of `f`
  let ni ← withLocalDeclD `o L fun o => do
    withLocalDeclD `ω₁ (mkConst ``Oracle) fun ω₁ => withLocalDeclD `ω₂ (mkConst ``Oracle) fun ω₂ => do
    let hωTy := mkAppN (mkConst ``OAgree) #[L, inst, o, pol, ω₁, ω₂]
    withLocalDeclD `hω hωTy fun hω => do
      let v ← mkAppOptM ``Flows.sound #[some L, some inst, some T, some D, some o, some pol,
        some cfg.cap, some hD, some ω₁, some ω₂, some hω, none, none, none, some Λenv, some expC,
        none, some flowsC]
      mkLambdaFVars #[o, ω₁, ω₂, hω] v
  addThmChecked (declName ++ `flow_sound) (← nameEndorsers cfg (← inferType ni)) ni m!"`{short}`"
  recordFlowUse cfg declName
  if let some b := cfg.capB then
    let ct ← withLocalDeclD `o L fun o => do
      withLocalDeclD `ω₁ (mkConst ``Oracle) fun ω₁ => withLocalDeclD `ω₂ (mkConst ``Oracle) fun ω₂ => do
      let hωTy := mkAppN (mkConst ``OAgree) #[L, inst, o, pol, ω₁, ω₂]
      withLocalDeclD `hω hωTy fun hω => do
      withLocalDeclD `hob (mkApp4 (mkConst ``lo) L inst o b) fun hob => do
      withLocalDeclD `κ (mkConst ``CostModel) fun κ => do
        let v ← mkAppOptM ``Flows.steps #[some L, some inst, some T, some D, some o, some pol,
          some hD, some ω₁, some ω₂, some hω, some b, some hob, some κ, none, none, none,
          some Λenv, some expC, none, some flowsC]
        mkLambdaFVars #[o, ω₁, ω₂, hω, hob, κ] v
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
  let (ps, t) := (ety.appFn!.appArg!, ety.appArg!)
  let tys ← tyElems ps
  let n := fi.params.size
  -- the declared labels: whole labels by parameter, and at most one parameter by fields
  let mut whole : Std.HashMap Name Lab := {}
  let mut partsDecl : Option (Name × Array (Syntax × Syntax)) := none
  for b in stx[7].getArgs do
    if b[0].getAtomVal == "(" then
      let x := b[1].getId
      let e ← elabLabel b[3] L
      whole := whole.insert x { e, srcs := [(s!"parameter `{x}`", e)] }
    else
      if partsDecl.isSome then throwErrorAt b "only one parameter may be labelled by fields"
      let x := b[1].getId
      let fs := b[3].getSepArgs.map fun f => (f[0], f[2])
      partsDecl := some (x, fs)
  -- the root type, its decomposition and the labels of its fields
  let mut T := mkConst ``Ty.unit
  let mut D ← emptyDecomp T
  let mut partLabs : List Lab := []
  let mut names : Array String := #[]
  let mut fields : Array (Name × Expr × Expr) := #[]
  if let some (x, fs) := partsDecl then
    let some j := fi.params.findIdx? (·.1 == x) | throwErrorAt stx "`{x}` is not a parameter"
    T := tys[n - 1 - j]!
    let (_, flds) ← structFields T
    fields := flds
    let (D', ls, nm) ← partsOf L T flds fs s!"`{x}`"
    D := D'; partLabs := ls; names := nm
  let capB ← if stx[6].getNumArgs == 0 then pure none else
    pure (some (← elabLabel stx[6][1] L))
  let cfg := { (← mkCfg pol L inst T D endorse fields names capB) with site := declName.toString }
  let run {α : Type} (m : FM α) : TermElabM α := m.run cfg
  let mut labs : List MRL := []
  let mut descs : List String := []
  for j in [:n] do
    let (x, _, _) := fi.params[n - 1 - j]!
    if partsDecl.map (·.1) == some x then
      labs := labs ++ [.parts partLabs]
    else
      -- the length `s.len` of a slice parameter `s` has the label of `s`
      let some l := whole[x]? <|> whole[x.getPrefix]?
        | throwErrorAt stx "give a label to the parameter `{x}`"
      labs := labs ++ [.whole l]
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
  let mutLab (m : Name) : MRL := if partsDecl.map (·.1) == some m then MRL.parts partLabs
    else .whole (whole[m]?.getD (whole[m.getPrefix]?.getD default))
  let (expected, rdescs) ← declaredResult cfg fi short t r retR mutLab
  run (checkLe r expected (rdescs.headD "") rdescs names)
  let h ← run (subFlows Λ t bot expC r expected h)
  let ty ← run (mkFlows Λ t bot expC expected)
  emitFlowThms cfg declName short "mp flow" ty h Λ.env expC #[] #[]

/-- Check the program `P` with its root labelled `rt`, and add `P.flows_init`, `P.flows_step`
and `P.flow_sound`, the instance of `Program.flow_sound`. -/
def checkProgram (cfg : Cfg) (declName short : Name) (rt : MRL) (what : String)
    (gen : String) : TermElabM Unit := do
  let cfg := { cfg with site := s!"{declName}.step" }
  let run {α : Type} (m : FM α) : TermElabM α := m.run cfg
  let P := mkConst declName
  let T := cfg.T
  let L := cfg.L
  let bot ← run botLab
  let Λ0 ← run LC.nil
  let Λ1 ← run (Λ0.cons T rt what)
  let initE := mkApp (mkConst ``Program.init) P
  let stepE := mkApp (mkConst ``Program.step) P
  let (ri, hi) ← run (expr bot Λ0 initE)
  run (checkLe ri rt s!"{what} after `init`" [] cfg.dnames)
  let (rs, hs) ← run (expr bot Λ1 stepE)
  run (checkLe rs rt s!"{what} after a step" [] cfg.dnames)
  let tyI ← run (mkFlows Λ0 T bot initE ri)
  let tyS ← run (mkFlows Λ1 T bot stepE rs)
  addThmChecked (declName ++ `flows_init) tyI hi m!"`{short}`"
  addThmChecked (declName ++ `flows_step) tyS hs m!"`{short}`"
  let hri ← run (leProof T ri rt)
  let hrs ← run (leProof T rs rt)
  let hD ← proveLawful T cfg.D
  let rtE ← run (rlE T rt)
  let ni ← withLocalDeclD `o L fun o => do
    withLocalDeclD `ω₁ (mkConst ``Oracle) fun ω₁ => withLocalDeclD `ω₂ (mkConst ``Oracle) fun ω₂ => do
    let hωTy := mkAppN (mkConst ``OAgree) #[L, cfg.inst, o, cfg.pol, ω₁, ω₂]
    withLocalDeclD `hω hωTy fun hω => withLocalDeclD `n (mkConst ``Nat) fun n => do
      let v ← mkAppOptM ``Program.flow_sound #[some L, some cfg.inst, some o, some cfg.pol,
        some cfg.cap, some P,
        some cfg.D, some hD, some rtE, none, none, none, none,
        some (mkConst (declName ++ `flows_init)), some hri,
        some (mkConst (declName ++ `flows_step)), some hrs, some ω₁, some ω₂, some hω, some n]
      mkLambdaFVars #[o, ω₁, ω₂, hω, n] v
  addThmChecked (declName ++ `flow_sound) (← nameEndorsers cfg (← inferType ni)) ni m!"`{short}`"
  recordFlowUse cfg declName
  addDocStringCore (declName ++ `flow_sound) s!"Noninterference of the program `{short}` with its \
    root labelled as declared, after every step (generated by `{gen}`)."

@[command_elab mpFlowProgram] def elabMpFlowProgram : CommandElab := fun stx => liftTermElabM do
  let pId := stx[4]
  let (pol, L, inst, endorse) ← elabPolicy stx[6]
  let declName ← realizeGlobalConstNoOverloadWithInfo pId
  let P := mkConst declName
  let T ← whnf (mkApp (mkConst ``Program.State) P)
  let b := stx[7]
  let x := b[1].getId
  let (D, rt, names, fields) ← if b[0].getAtomVal == "(" then do
      let e ← elabLabel b[3] L
      pure (← emptyDecomp T, MRL.whole { e, srcs := [(s!"the root `{x}`", e)] }, #[], #[])
    else do
      let (_, flds) ← structFields T
      let fs := b[3].getSepArgs.map fun f => (f[0], f[2])
      let (D, ls, nm) ← partsOf L T flds fs s!"the root `{x}`"
      pure (D, MRL.parts ls, nm, flds)
  let cfg ← mkCfg pol L inst T D endorse fields names
  checkProgram cfg declName pId.getId rt s!"the root `{x}`" "mp flow program"

/-! ## Labels in signatures

`mp policy pol` puts the policy `pol` in force for the rest of the section, and with
`constant_time b` also the ceiling `b` on the labels of tests. While a policy is in force, every
`mp def` is checked as it is defined. A parameter or result of type `Sec ℓ T` has the label `ℓ`, a
parameter whose structure type has fields of type `Sec ℓ T` is labelled field by field, and every
other parameter and result has the least label. The check adds `f.flows`, `f.flow_sound` and the
flow signature of `f`, so that a call of `f` cites `f.flows` instead of checking `f`'s body
again. An `mp program` whose root is such a structure is checked in the same way. -/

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
  -- `Sec ℓ T` in the rest of the section takes its labels from `L`.
  let base := (← getCurrNamespace) ++ `mpLabelType
  let mut n := base
  let mut i := 0
  while (← getEnv).contains n do
    i := i + 1
    n := base.appendIndexAfter i
  let ty := mkApp (mkConst ``LabelType) L
  let val := mkApp (mkConst ``LabelType.mk) L
  addDecl (Declaration.defnDecl (mkDefinitionValEx n [] ty val (.regular 0) .safe [n]))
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
    out := out.push (f, l?)
  return if any then some out else none

/-- The syntax of the `mp def` body at the term `t` of its Core term `e`, found by walking the body
`a` in A-normal form beside `e`; a term without a position of its own takes that of the nearest
statement around it, `near`. -/
partial def findRef (t : Expr) (near : Syntax) (a : AExp) (e : Expr) : Option Syntax :=
  let own : Option Syntax := match a with
    | .let_ _ r _ _ _ | .ite r _ _ _ | .match_ r .. | .extMut r .. | .read r .. | .assign r ..
    | .case r .. | .put r .. | .take r .. | .borrow r .. | .callRef r .. | .guard r _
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
  | .callRef _ _ _ _ k => sub [(k, 9)]
  | .loop _ _ _ _ _ _ _ c b _ k => sub [(c, 7), (b, 8), (k, 9)]
  | _ => none

/-- Place the error `ex` of the check of `f` at the source of the innermost of the terms `nodes`
that is part of `f`'s own body, by elaborating the body again to its A-normal form. -/
def placeError (stx : Syntax) (declName : Name) (nodes : Array Expr) (ex : Exception) :
    TermElabM Exception := do
  let .error _ msg := ex | return ex
  if nodes.isEmpty then return ex
  let some v := ((← getEnv).find? (declName ++ `exp)).bind (·.value?) | return ex
  let (_, _, body, _) ← (elabHeaderBody stx).run' 0
  for t in nodes do
    let t := if t.isConstOf (declName ++ `exp) then v else t
    if let some r := findRef t stx[9] body v then return .error r msg
  return ex

/-- Apply `f` to every label of a shape. -/
def MRL.mapLabs (f : Lab → Lab) : MRL → MRL
  | .whole l => .whole (f l)
  | .parts ls => .parts (ls.map f)
  | .pair a b p q => .pair a b (p.mapLabs f) (q.mapLabs f)

/-- Check `f` under the policy in force, with the labels its signature declares, and add `f.flows`,
`f.flow_sound` and the flow signature of `f`. -/
def checkDef (stx : Syntax) (P : PolicyEntry) : TermElabM Unit := do
  let declName := (← getCurrNamespace) ++ stx[3].getId
  if (← getEnv).contains (declName ++ `flows) then return
  let some (.fn fi) := lookupEntry (← getEnv) declName | return
  if fi.nGen > 0 then
    if hasSec stx then throwErrorAt stx[3] "a generic definition cannot have labels"
    return
  let short := stx[3].getId
  let L := P.L
  let elabLab (l : Syntax) : TermElabM Expr := do
    let e ← Term.elabTermEnsuringType l L
    Term.synthesizeSyntheticMVarsNoPostponing
    normL (← instantiateMVars e)
  -- the labels the signature declares
  let mut whole : Std.HashMap Name Lab := {}
  for b in stx[4].getArgs do
    if let some l := secLabel? b[3] then
      let e ← elabLab l
      for x in b[1].getArgs do
        whole := whole.insert x.getId { e, srcs := [(s!"parameter `{x.getId}`", e)] }
  let ret ← (secLabel? stx[7]).mapM elabLab
  let expC := mkConst (declName ++ `exp)
  let ety ← whnf (← inferType expC)
  let (ps, t) := (ety.appFn!.appArg!, ety.appArg!)
  let tys ← tyElems ps
  let n := fi.params.size
  -- the root: the first parameter whose structure type labels its fields, and the parameters of
  -- that type; a parameter of another such structure has the join of its fields' labels
  let mut root : Option (Name × Expr × Array (Name × Option Expr)) := none
  let mut partsPs : List Name := []
  for j in [:n] do
    let (x, sty, _) := fi.params[j]!
    if whole.contains x then continue
    let .adt sn _ cargs _ := sty | continue
    unless cargs.isEmpty do continue
    let some fl ← secFields? sn L | continue
    match root with
    | none =>
      root := some (sn, tys[n - 1 - j]!, fl)
      partsPs := [x]
    | some (sn', _, _) =>
      if sn' == sn then partsPs := x :: partsPs
      else
        let bot ← normL (mkApp2 (mkConst ``Lat.bot) L P.inst)
        let mut e := bot
        for (_, l?) in fl do
          if let some l := l? then e ← normL (mkApp4 (mkConst ``Lat.join) L P.inst e l)
        whole := whole.insert x { e, srcs := [(s!"parameter `{x}`", e)] }
  let bot ← normL (mkApp2 (mkConst ``Lat.bot) L P.inst)
  let poly := root.isNone
  let withRoot {α : Type} (k : Expr → Expr → Option (Expr × Expr) → TermElabM α) : TermElabM α :=
    match root with
    | some (_, T, _) => do
      let (_, flds) ← structFields T
      let D ← mkListLit (mkApp2 (mkConst ``Sigma [1, 0]) (mkConst ``Ty)
        (.lam `u (mkConst ``Ty) (mkApp2 (mkConst ``Lens) T (.bvar 0)) .default))
        (flds.toList.map fun (_, l, u) => mkApp4 (mkConst ``Sigma.mk [1, 0]) (mkConst ``Ty)
          (.lam `u (mkConst ``Ty) (mkApp2 (mkConst ``Lens) T (.bvar 0)) .default) u l)
      k T D none
    | none =>
      withLocalDeclD `T (mkConst ``Ty) fun Tv =>
        withLocalDeclD `D (mkApp (mkConst ``Decomp) Tv) fun Dv => k Tv Dv (some (Tv, Dv))
  withRoot fun T D polyVars => do
  let (fields, partLabs, names) ← match root with
    | some (_, _, fl) => do
      let (_, flds) ← structFields T
      let x := partsPs.getLast?.getD `_
      let labs ← flds.toList.mapM fun (f, _, _) => do
        let e := ((fl.find? (·.1 == f)).bind (·.2)).getD bot
        return ({ e, srcs := [(s!"field `{f}` of `{x}`", e)] } : Lab)
      pure (flds, labs, flds.map (·.1.toString))
    | none => pure (#[], [], #[])
  let cfg := { (← mkCfg P.pol L P.inst T D P.endorse fields names P.capB) with
    site := declName.toString }
  let run {α : Type} (m : FM α) : TermElabM α := m.run cfg
  let lab (x : Name) : MRL :=
    if partsPs.contains x then .parts partLabs
    else match whole[x]? <|> whole[x.getPrefix]? with
      | some l => .whole l
      | none => .whole { e := bot }
  let mut labs : List MRL := []
  let mut descs : List String := []
  for j in [:n] do
    let (x, _, _) := fi.params[n - 1 - j]!
    labs := labs ++ [lab x]
    descs := descs ++ [s!"parameter `{x}`"]
  let Λ ← run (LC.ofLists tys labs descs)
  let retLab : MRL := match ret, fi.ret, root with
    | some e, _, _ => .whole { e }
    | none, .adt sn _ _ _, some (sn', _, _) => if sn == sn' then .parts partLabs else .whole { e := bot }
    | _, _, _ => .whole { e := bot }
  -- the syntax an error about the result or a `&mut` parameter is placed at
  let binder (m : Name) : Syntax := Id.run do
    for b in stx[4].getArgs do
      for x in b[1].getArgs do
        if x.getId == m then return x
    return stx[3]
  let refs := stx[7] :: (fi.params.toList.reverse.filter (·.2.2 == .mut)).map (binder ·.1)
  let attempt (pc : Lab) (bounds : Option (IO.Ref (Array Expr))) : TermElabM (MRL × Expr) := do
    let nodes ← IO.mkRef #[]
    let (r, h) ← try (expr pc Λ expC).run { cfg with pcBounds := bounds, errNodes := some nodes }
      catch ex => throw (← placeError stx declName (← nodes.get) ex)
    -- an unlabelled `Unit` result carries nothing, so it keeps the label it has
    let retOf (computed : MRL) : MRL := if ret.isNone && fi.ret == .unit then computed else retLab
    let (expected, rdescs) ← declaredResult cfg fi short t r retOf lab
    (checkLe r expected (rdescs.headD "") rdescs names refs).run cfg
    return (expected, ← (subFlows Λ t pc expC r expected h).run cfg)
  -- The first run is at a variable context label, and records the bounds that the externs,
  -- endorsers and cited callees put on it. With none, its derivation holds at every context
  -- label. Otherwise the second run is at the highest of the labels the signature and the
  -- policy name that is below every bound.
  withLocalDeclD `pc L fun pcv => do
  let ref ← IO.mkRef #[]
  -- a failure after a bound was recorded is reported by the second run, in the order of the body
  let first ← try some <$> attempt { e := pcv } (some ref)
    catch ex => if (← ref.get).isEmpty then throw ex else pure none
  let bounds ← ref.get
  let (pcg, expected, h, vars) ← do
    if let (some (expected₀, h₀), true) := (first, bounds.isEmpty) then
      pure (pcv, expected₀, h₀, #[pcv])
    else
      let cands := [bot] ++ whole.toList.map (·.2.e) ++ partLabs.map (·.e) ++ ret.toList ++
        P.endorse.map (·.2.2)
      let mut ok : List Lab := []
      for c in cands do
        if ← bounds.allM fun b => run (leB c b) then ok := ok ++ [{ e := c }]
      let pcg ← run (joinLs ok)
      let (ex, h) ← attempt pcg none
      pure (pcg.e, ex, h, #[])
  let ty ← run (mkFlows Λ t { e := pcg } expC expected)
  let D0 ← emptyDecomp (mkConst ``Ty.unit)
  let (vars, dflt) := match polyVars with
    | some (Tv, Dv) => (#[Tv, Dv] ++ vars, #[mkConst ``Ty.unit, D0])
    | none => (vars, #[])
  let dflt := if bounds.isEmpty then dflt.push bot else dflt
  emitFlowThms cfg declName short "mp def` under `mp policy" ty h Λ.env expC vars dflt
  let src (m : MRL) : MRL :=
    m.mapLabs fun l => { l with srcs := [(s!"the result of `{short}`", l.e)] }
  modifyEnv (flowSigs.addEntry · (declName, {
    pol := P.pol, cap := cfg.cap, pcg := if bounds.isEmpty then none else some pcg,
    params := labs, pnames := (List.range n).map fun j => (fi.params[n - 1 - j]!.1).toString,
    result := src expected, poly, T := if poly then default else T,
    D := if poly then default else D, uses := ← cfg.uses.get }))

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
  liftTermElabM (withFlowBudget (checkDef base P))

@[command_elab mpDef] def elabMpDefFlow : CommandElab := checkedDef elabMpDef

@[command_elab mpDefEns] def elabMpDefEnsFlow : CommandElab := checkedDef elabMpDefEns

/-- `mp program` under a policy also checks the program, with its root labelled field by field as
its structure declares, and adds `p.flow_sound`. -/
@[command_elab mpProgram] def elabMpProgramFlow : CommandElab := fun stx => do
  let some P := policyExt.getState (← getEnv) | throwUnsupportedSyntax
  elabMpProgram stx
  liftTermElabM <| withFlowBudget do
    let declName := (← getCurrNamespace) ++ stx[3].getId
    let T ← whnf (mkApp (mkConst ``Program.State) (mkConst declName))
    let bot ← normL (mkApp2 (mkConst ``Lat.bot) P.L P.inst)
    let what := s!"the root of `{stx[3].getId}`"
    -- a root that is not a structure with labelled fields has the least label
    let some (sn, flds) ← (try some <$> structFields T catch _ => pure none) |
      let cfg ← mkCfg P.pol P.L P.inst T (← emptyDecomp T) P.endorse #[] #[] P.capB
      checkProgram cfg declName stx[3].getId (.whole { e := bot }) what
        "mp program` under `mp policy"
    let fl := (← secFields? sn P.L).getD #[]
    let D ← mkListLit (mkApp2 (mkConst ``Sigma [1, 0]) (mkConst ``Ty)
      (.lam `u (mkConst ``Ty) (mkApp2 (mkConst ``Lens) T (.bvar 0)) .default))
      (flds.toList.map fun (_, l, u) => mkApp4 (mkConst ``Sigma.mk [1, 0]) (mkConst ``Ty)
        (.lam `u (mkConst ``Ty) (mkApp2 (mkConst ``Lens) T (.bvar 0)) .default) u l)
    let labs : List Lab := flds.toList.map fun (f, _, _) =>
      let e := ((fl.find? (·.1 == f)).bind (·.2)).getD bot
      { e, srcs := [(s!"field `{f}` of {what}", e)] }
    let cfg ← mkCfg P.pol P.L P.inst T D P.endorse flds (flds.map (·.1.toString)) P.capB
    checkProgram cfg declName stx[3].getId (.parts labs) what "mp program` under `mp policy"

/-! ## Declared endorsements

`mp policy p := base endorse f from ℓ to ℓ' because "…" by thm, …` defines the policy `p`, which
labels the externs as `base` does and adds to the endorsements of `base` one for each clause. A
clause makes the `mp def` `f` an endorser: a call of `f` whose arguments have labels at most `ℓ`
returns results labelled `ℓ'`. The reason is required, and the theorems after `by` are optional.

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

@[command_elab mpPolicyDef] def elabMpPolicyDef : CommandElab := fun stx => do
  let declName := (← getCurrNamespace) ++ stx[3].getId
  let fileMap ← getFileMap
  let mainModule := (← getEnv).mainModule
  liftTermElabM do
    let (base, L, inst, baseEn) ← elabPolicy stx[5]
    let mut decls : Array Endorse.EndorseDecl := #[]
    for cl in stx[6].getArgs do
      let fnId := cl[1]
      let fn ← realizeGlobalConstNoOverloadWithInfo fnId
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
      let thms ← if cl[7].getNumArgs == 0 then pure #[] else
        cl[7][1].getSepArgs.mapM (checkCited fn)
      let line := (cl.getPos?.map fun p => (fileMap.toPosition p).line).getD 0
      let d : Endorse.EndorseDecl :=
        { policy := declName, fn := fn, src := src, dst := dst,
          srcS := toString (← ppExpr src), dstS := toString (← ppExpr dst), reason := reason,
          thms := thms, module := mainModule, line := line }
      decls := decls.push d
    let lits ← decls.toList.mapM fun d =>
      mkAppOptM ``Endorsement.mk #[some L, some (mkStrLit d.fn.toString), some d.src, some d.dst]
    let added ← mkListLit (mkApp (mkConst ``Endorsement) L) lits
    let val ← mkAppM ``Policy.mk #[← mkAppM ``Policy.ext #[base],
      ← mkAppM ``List.append #[← mkAppM ``Policy.endorse #[base], added]]
    let decl := Declaration.defnDecl
      (mkDefinitionValEx declName [] (mkApp (mkConst ``Policy) L) val (.regular 0) .safe [declName])
    addDecl decl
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
