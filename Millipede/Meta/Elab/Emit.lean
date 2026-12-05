module

public import Millipede.Meta.Elab.Syntax
public meta import Millipede.Meta.Elab.Syntax

@[expose] public meta section

/-! # Elaborator of `mp def`: the emission of the de Bruijn term and the simp normal form. -/

namespace Millipede.Meta

open Lean Elab Command Term Meta

/-! ## Emission of the de Bruijn term -/

/-- `Mem t varTypes` for position `k` of `ctx`. The context below each `Mem.there` is the one below
the next, with one more type in front, so the term is built from the bottom in time linear in `k`.
-/
def memExpr (ts : List STy) (k : Nat) : Expr := Id.run do
  let some t := ts[k]? | return default
  let tE := t.toTy
  -- At position `j` the context below the head is `ts.drop (j + 1)`.
  let mut below := tyList (ts.drop (k + 1))
  let mut m := mkApp2 (mkConst ``Mem.here) tE below
  below := mkApp3 (mkConst ``List.cons [1]) (mkConst ``Ty) tE below
  for s in (ts.take k).reverse do
    m := mkApp4 (mkConst ``Mem.there) tE s.toTy below m
    below := mkApp3 (mkConst ``List.cons [1]) (mkConst ``Ty) s.toTy below
  return m

/-- The types of a context. -/
def Ctx.tys (ctx : Ctx) : List STy := ctx.map (·.ty)

/-- The `Atom varTypes t` term for a named atom. -/
def atomExpr (ctx : Ctx) (a : SAtom) : MetaM (Expr × STy) := do
  let varTypes := tyList ctx.tys
  match a with
  | .lit t v => return (mkApp3 (mkConst ``Atom.lit) varTypes t.toTy v, t)
  | .var n _ =>
    let some k := ctx.findIdx? (·.name == n) | throwError "internal error: unbound {n}"
    let t := ctx[k]!.ty
    return (mkApp3 (mkConst ``Atom.var) varTypes t.toTy (memExpr ctx.tys k), t)

/-- The `Args varTypes ps` term for atoms, in the order of `ps`. -/
def argsExpr (ctx : Ctx) : List SAtom → MetaM (Expr × List STy)
  | [] => return (mkApp (mkConst ``Args.nil) (tyList ctx.tys), [])
  | a :: as => do
    let (ae, t) ← atomExpr ctx a
    let (re, ts) ← argsExpr ctx as
    return (mkApp5 (mkConst ``Args.cons) (tyList ctx.tys) t.toTy (tyList ts) ae re, t :: ts)

/-- The `Args varTypes ps` term for atoms, with the parameter types `ps` given. They may differ from
the atoms' types up to unfolding, as `Ty.tup []` differs from `Ty.unit`. -/
def argsExprT (ctx : Ctx) : List SAtom → List STy → MetaM Expr
  | a :: as, t :: ts => do
    let (ae, _) ← atomExpr ctx a
    let re ← argsExprT ctx as ts
    return mkApp5 (mkConst ``Args.cons) (tyList ctx.tys) t.toTy (tyList ts) ae re
  | _, _ => return mkApp (mkConst ``Args.nil) (tyList ctx.tys)

/-- An `Inhabited t.carrier` instance, which gives the default of a partial selector. -/
def inhabitedExpr (t : STy) : MetaM Expr := do
  match ← synthInstance? (mkApp (mkConst ``Inhabited [1]) t.carrier) with
  | some i => return i
  | none => throwError "the type {t} needs an `Inhabited` instance (the value read by a `!` \
      access when its obligation fails)"

/-- The `Place varTypes t` term for a named place. -/
partial def placeExpr (ctx : Ctx) (p : SPlace) : MetaM (Expr × STy) := do
  let varTypes := tyList ctx.tys
  match p with
  | .var n _ =>
    let some k := ctx.findIdx? (·.name == n) | throwError "internal error: unbound {n}"
    let t := ctx[k]!.ty
    return (mkApp3 (mkConst ``Place.var) varTypes t.toTy (memExpr ctx.tys k), t)
  | .field q l _ t _ =>
    let (qe, s) ← placeExpr ctx q
    return (mkApp5 (mkConst ``Place.field) varTypes s.toTy t.toTy qe l, t)
  | .index q i _ | .slot q i _ | .elem q i _ =>
    let (qe, s) ← placeExpr ctx q
    let some (e, n, _) := selOf s | throwError "internal error: selector on {s}"
    let (ie, _) ← atomExpr ctx i
    let c := match p with | .index .. => ``Place.index | _ => ``Place.slot
    return (mkAppN (mkConst c) #[varTypes, e.toTy, n, ← inhabitedExpr e, qe, ie], e)
  | .range q lo len _ =>
    let (qe, s) ← placeExpr ctx q
    let (le, _) ← atomExpr ctx lo
    let (ne, _) ← atomExpr ctx len
    match s, q with
    | .arr e n, _ =>
      return (mkAppN (mkConst ``Place.range) #[varTypes, e.toTy, n, qe, le, ne], .slice e n)
    | .slice e n, .var x _ =>
      -- A sub-slice of a view variable.
      let some k := ctx.findIdx? (·.name == x) | throwError "internal error: unbound {x}"
      return (mkAppN (mkConst ``Place.rangeS) #[varTypes, e.toTy, n, memExpr ctx.tys k, le, ne],
        .slice e n)
    | _, _ => throwError "internal error: range on {s}"
  | .pair2 q i j _ =>
    let (qe, s) ← placeExpr ctx q
    let (ie, _) ← atomExpr ctx i
    let (je, _) ← atomExpr ctx j
    match s, q with
    | .arr e n, _ =>
      return (mkAppN (mkConst ``Place.pair2) #[varTypes, e.toTy, n, ← inhabitedExpr e, qe, ie, je],
        .pair e e)
    | .slice e n, .var x _ =>
      -- Two cells of a view variable.
      let some k := ctx.findIdx? (·.name == x) | throwError "internal error: unbound {x}"
      return (mkAppN (mkConst ``Place.pair2S)
        #[varTypes, e.toTy, n, ← inhabitedExpr e, memExpr ctx.tys k, ie, je], .pair e e)
    | _, _ => throwError "internal error: pair2 on {s}"

/-- The `List ExtParam` term. -/
def extParamsExpr (ps : List EPTy) : Expr :=
  ps.foldr (fun p acc => mkApp3 (mkConst ``List.cons [0]) (mkConst ``ExtParam)
      (match p with
        | .word => mkConst ``ExtParam.word
        | .bytes => mkConst ``ExtParam.bufIn
        | .outByte => mkApp (mkConst ``ExtParam.bufOut) (toExpr (1 : Nat))
        | .sliceOut => mkConst ``ExtParam.sliceOut
        | .wordOut => mkConst ``ExtParam.wordOut) acc)
    (mkApp (mkConst ``List.nil [0]) (mkConst ``ExtParam))

/-- The `EArgs varTypes ps` term. -/
def eargsExpr (ctx : Ctx) : List EArg → List EPTy → MetaM Expr
  | [], _ => return mkApp (mkConst ``EArgs.nil) (tyList ctx.tys)
  | .word a :: as, _ :: ps => do
    let (ae, _) ← atomExpr ctx a
    return mkApp4 (mkConst ``EArgs.word) (tyList ctx.tys) (extParamsExpr ps) ae
      (← eargsExpr ctx as ps)
  | .bytes bs :: as, _ :: ps => do
    let varTypes := tyList ctx.tys
    return mkApp4 (mkConst ``EArgs.bufIn) varTypes (extParamsExpr ps)
      (mkApp2 (mkConst ``Buf.const) varTypes (toExpr bs)) (← eargsExpr ctx as ps)
  | .outByte :: as, _ :: ps => do
    return mkApp4 (mkConst ``EArgs.bufOut) (tyList ctx.tys) (extParamsExpr ps) (toExpr (1 : Nat))
      (← eargsExpr ctx as ps)
  | .slice (.range q lo len _) :: as, _ :: ps => do
    let varTypes := tyList ctx.tys
    let (qe, qt) ← placeExpr ctx q
    let .arr _ n := qt | throwError "internal error: slice of {qt}"
    let (le, _) ← atomExpr ctx lo
    let (ne, _) ← atomExpr ctx len
    return mkApp4 (mkConst ``EArgs.bufIn) varTypes (extParamsExpr ps)
      (mkAppN (mkConst ``Buf.slice) #[varTypes, n, qe, le, ne]) (← eargsExpr ctx as ps)
  | .sliceOut (.range q lo len _) :: as, _ :: ps => do
    let varTypes := tyList ctx.tys
    let (qe, qt) ← placeExpr ctx q
    let .arr _ n := qt | throwError "internal error: slice of {qt}"
    let (le, _) ← atomExpr ctx lo
    let (ne, _) ← atomExpr ctx len
    return mkAppN (mkConst ``EArgs.sliceOut)
      #[varTypes, extParamsExpr ps, n, qe, le, ne, ← eargsExpr ctx as ps]
  | .wordOut q :: as, _ :: ps => do
    let (qe, _) ← placeExpr ctx q
    return mkAppN (mkConst ``EArgs.wordOut) #[tyList ctx.tys, extParamsExpr ps, qe,
      ← eargsExpr ctx as ps]
  | _ :: _, _ :: _ => throwError "internal error: an extern's slice argument is not a slice"
  | _, [] => throwError "internal error: extern arity"

/-- The `RArgs varTypes ps os` term, with the arguments in the callee's context order. -/
def rargsExpr (ctx : Ctx) : List (RArg × STy) → MetaM (Expr × List STy × List STy)
  | [] => return (mkApp (mkConst ``RArgs.nil) (tyList ctx.tys), [], [])
  | (a, t) :: as => do
    let (re, ps, os) ← rargsExpr ctx as
    let varTypes := tyList ctx.tys
    match a with
    | .own x =>
      let (xe, _) ← atomExpr ctx x
      return (mkAppN (mkConst ``RArgs.own) #[varTypes, t.toTy, tyList ps, tyList os, xe, re], t :: ps, os)
    | .shr p =>
      let (pe, _) ← placeExpr ctx p
      return (mkAppN (mkConst ``RArgs.shr) #[varTypes, t.toTy, tyList ps, tyList os, pe, re], t :: ps, os)
    | .mut p =>
      let (pe, _) ← placeExpr ctx p
      return (mkAppN (mkConst ``RArgs.mut) #[varTypes, t.toTy, tyList ps, tyList os, pe, re], t :: ps,
        t :: os)

/-- The callee's context, which is its parameters with the last first, and the types of its `mut`
parameters in the same order. -/
def FnInfo.psOs (f : FnInfo) : List STy × List STy :=
  let ps := f.params.toList.reverse
  (ps.map (·.2.1), ps.filterMap fun (_, t, m) => if m == .mut then some t else none)

/-- The type of the Core term, which is the result, or for a reference function the result with
the final values of the `mut` parameters. -/
def FnInfo.expTy (f : FnInfo) : STy :=
  if f.isRef then .pair f.ret (.tup f.psOs.2) else f.ret

/-- The `Ty` term of the Core term's type, with `Ty.tup` folded as in the signature of
`Exp.callRef`, so that the rewrite lemmas of `Sem.lean` match it syntactically. -/
def FnInfo.expTyExpr (f : FnInfo) : Expr := f.expTy.toTy

/-- The type of the Core term with the tuple expanded, which is the type of the emitted body. -/
def FnInfo.expTyX (f : FnInfo) : STy :=
  if f.isRef then .pair f.ret (tupX f.psOs.2) else f.ret

/-- The precondition `fun env => env.wf ∧ req env` that a call with reference arguments carries,
so that the callee's body may assume well-formed arguments. -/
def wfReqExpr (ps req : Expr) : Expr :=
  .lam `env (mkApp (mkConst ``Env) ps)
    (mkAnd (mkApp2 (mkConst ``Env.wf) ps (.bvar 0)) (mkApp req (.bvar 0))) .default

/-- The state of an emission by name. Each callee is a member of the callee signatures, kept as
its signature, its site name, its term `g.exp a…` and the placeholder that stands for its
membership proof until the signature list is complete. The placeholder `delta` stands for the list
itself. -/
structure ByName where
  delta : FVarId
  callees : Array (Expr × Expr × Expr × FVarId) := #[]

/-- Set while `emit` emits a term that calls by name. -/
initialize byNameRef : IO.Ref (Option ByName) ← IO.mkRef none

/-- The placeholder of the membership of a callee, in an emission by name, added at the end of the
signature list when the callee is new. It is `none` outside an emission by name. -/
def byNameMember (sig nameE bodyE : Expr) : MetaM (Option Expr) := do
  let some b ← byNameRef.get | return none
  match b.callees.findIdx? (fun c => c.2.1 == nameE && c.2.2.1 == bodyE) with
  | some i => return some (.fvar b.callees[i]!.2.2.2)
  | none =>
    let id ← mkFreshFVarId
    byNameRef.set (some { b with callees := b.callees.push (sig, nameE, bodyE, id) })
    return some (.fvar id)

/-- The `Exp varTypes t` term for a named ANF term in context `ctx`. -/
partial def emit (ctx : Ctx) (e : AExp) : MetaM (Expr × STy) := do
  -- In an emission by name, the callee signatures are a placeholder until the end.
  let fsigNil := match ← byNameRef.get with
    | some b => Expr.fvar b.delta
    | none => fsigNil
  let varTypes := tyList ctx.tys
  let bind (x : Name) (t : STy) : Ctx := { name := x, ty := t } :: ctx
  match e with
  | .atom a =>
    let (ae, t) ← atomExpr ctx a
    return (mkApp4 (mkConst ``Exp.atom) fsigNil varTypes t.toTy ae, t)
  | .let_ x _ s e₁ e₂ =>
    let (e₁', _) ← emit ctx e₁
    let (e₂', t) ← emit (bind x s) e₂
    return (mkApp6 (mkConst ``Exp.let_) fsigNil varTypes s.toTy t.toTy e₁' e₂', t)
  | .ite _ c e₁ e₂ =>
    let (ce, _) ← atomExpr ctx c
    let (e₁', t) ← emit ctx e₁
    let (e₂', _) ← emit ctx e₂
    return (mkApp6 (mkConst ``Exp.ite) fsigNil varTypes t.toTy ce e₁' e₂', t)
  | .prim p args =>
    let (ae, _) ← argsExpr ctx args
    return (mkApp6 (mkConst ``Exp.prim) fsigNil varTypes (tyList p.ins) p.out.toTy (mkConst p.con) ae, p.out)
  | .loop _ n s init i acc carried c b x k =>
    let accName ← if s == .unit then pure "_" else loopVarName acc
    let names := #[accName] ++ (← carried.toArray.mapM fun (z, _) => loopVarName z)
    loopNamesRef.modify (·.push names)
    let (ie, _) ← atomExpr ctx init
    let ctx' := { name := i, ty := .usize : Local } :: { name := acc, ty := s : Local } :: ctx
    let (ce, _) ← emit ctx' c
    let (be, _) ← emit ctx' b
    let (ke, u) ← emit (bind x s) k
    let ts := carried.map (·.2)
    let cse ← carried.foldrM (fun (z, t) (rest : Expr × List STy) => do
        let some j := ctx.findIdx? (·.name == z) | throwError "internal error: unbound {z}"
        return (mkAppN (mkConst ``Carry.cons) #[varTypes, t.toTy, tyList rest.2, memExpr ctx.tys j, rest.1],
          t :: rest.2))
      (mkApp (mkConst ``Carry.nil) varTypes, [])
    return (mkAppN (mkConst ``Exp.loop)
      #[fsigNil, varTypes, tyList ts, s.toTy, u.toTy, n, cse.1, ie, ce, be, ke], u)
  | .call f args =>
    let (ae, _) ← argsExpr ctx args.reverse
    let ps := f.params.toList.reverse.map (·.2.1)
    let nameE ← siteNameExpr f.declName f.genArgs
    let req := Expr.lam `env (mkApp (mkConst ``Env) (tyList ps)) (mkConst ``True) .default
    let sig := mkApp3 (mkConst ``FSig.mk) (tyList ps) f.ret.toTy req
    if let some m ← byNameMember sig nameE (f.const `exp) then
      return (mkAppN (mkConst ``Exp.call) #[fsigNil, varTypes, tyList ps, f.ret.toTy, req, m, ae], f.ret)
    return (mkAppN (mkConst ``Exp.callB)
      #[fsigNil, varTypes, tyList ps, f.ret.toTy, nameE, f.const `exp, ae],
      f.ret)
  | .ok ε α a =>
    let (ae, _) ← atomExpr ctx a
    return (mkApp5 (mkConst ``Exp.ok) fsigNil varTypes ε.toTy α.toTy ae, .result ε α)
  | .err ε α a =>
    let (ae, _) ← atomExpr ctx a
    return (mkApp5 (mkConst ``Exp.err) fsigNil varTypes ε.toTy α.toTy ae, .result ε α)
  | .match_ _ ε α s x eE y eO =>
    let (se, _) ← atomExpr ctx s
    let (eE', t) ← emit (bind x ε) eE
    let (eO', _) ← emit (bind y α) eO
    return (mkAppN (mkConst ``Exp.match_) #[fsigNil, varTypes, ε.toTy, α.toTy, t.toTy, se, eE', eO'], t)
  | .ext x args =>
    let ae ← eargsExpr ctx args (x.params.toList.map (·.2))
    return (mkApp4 (mkConst ``Exp.ext) fsigNil varTypes (mkConst x.declName) ae, .u64)
  | .extMut _ x args y k =>
    let ae ← eargsExpr ctx args (x.params.toList.map (·.2))
    let (ke, u) ← emit (bind y .u64) k
    return (mkAppN (mkConst ``Exp.extMut) #[fsigNil, varTypes, u.toTy, mkConst x.declName, ae, ke], u)
  | .mk c ins out args =>
    let ae ← argsExprT ctx args ins
    return (mkAppN (mkConst ``Exp.mk) #[fsigNil, varTypes, tyList ins, out.toTy, c, ae], out)
  | .read _ p _ =>
    let (pe, t) ← placeExpr ctx p
    return (mkApp4 (mkConst ``Exp.read) fsigNil varTypes t.toTy pe, t)
  | .assign _ p _ a k =>
    let (pe, t) ← placeExpr ctx p
    let (ae, _) ← atomExpr ctx a
    let (ke, u) ← emit ctx k
    return (mkAppN (mkConst ``Exp.assign) #[fsigNil, varTypes, t.toTy, u.toTy, pe, ae, ke], u)
  | .case _ s sp t pt qt x _ eP y eQ =>
    let (se, _) ← atomExpr ctx s
    let (pE, u) ← emit (bind x pt) eP
    let (qE, _) ← emit (bind y qt) eQ
    return (mkAppN (mkConst ``Exp.case) #[fsigNil, varTypes, t.toTy, pt.toTy, qt.toTy, u.toTy, se, sp, pE, qE], u)
  | .put _ p i a k =>
    let (pe, st) ← placeExpr ctx p
    let .slots t n := st | throwError "internal error: put on {st}"
    let (ie, _) ← atomExpr ctx i
    let (ae, _) ← atomExpr ctx a
    let (ke, u) ← emit ctx k
    return (mkAppN (mkConst ``Exp.put) #[fsigNil, varTypes, t.toTy, n, u.toTy, pe, ie, ae, ke], u)
  | .take _ p i x _ t k =>
    let (pe, st) ← placeExpr ctx p
    let .slots _ n := st | throwError "internal error: take on {st}"
    let (ie, _) ← atomExpr ctx i
    let (ke, u) ← emit (bind x t) k
    return (mkAppN (mkConst ``Exp.take)
      #[fsigNil, varTypes, t.toTy, n, u.toTy, ← inhabitedExpr t, pe, ie, ke], u)
  | .borrow _ excl p t r _ body u x k =>
    let (pe, _) ← placeExpr ctx p
    let (be, _) ← emit (bind r t) body
    let (ke, v) ← emit (bind x u) k
    let c := if excl then ``Exp.borrowMut else ``Exp.borrowShr
    return (mkAppN (mkConst c) #[fsigNil, varTypes, t.toTy, u.toTy, v.toTy, pe, be, ke], v)
  | .borrow2 _ p t x _ y _ body u z k =>
    let (pe, _) ← placeExpr ctx p
    let (be, _) ← emit ({ name := y, ty := t } :: { name := x, ty := t } :: ctx) body
    let (ke, v) ← emit (bind z u) k
    return (mkAppN (mkConst ``Exp.borrowMut2) #[fsigNil, varTypes, t.toTy, u.toTy, v.toTy, pe, be, ke], v)
  | .callRef _ f args x k =>
    let (ps, os) := f.psOs
    let (re, _, _) ← rargsExpr ctx (args.reverse.zip ps)
    let (ke, u) ← emit (bind x f.ret) k
    let nameE ← siteNameExpr f.declName f.genArgs
    let req := wfReqExpr (tyList ps) (f.const `req)
    let sig := mkApp3 (mkConst ``FSig.mk) (tyList ps)
      (mkApp2 (mkConst ``Ty.pair) f.ret.toTy (mkApp (mkConst ``Ty.tup) (tyList os))) req
    if let some m ← byNameMember sig nameE (f.const `exp) then
      return (mkAppN (mkConst ``Exp.callRef)
        #[fsigNil, varTypes, tyList ps, tyList os, f.ret.toTy, u.toTy, req, m, re, ke], u)
    return (mkAppN (mkConst ``Exp.callRefB) #[fsigNil, varTypes, tyList ps, tyList os, f.ret.toTy, u.toTy,
      nameE, req, f.const `exp, re, ke], u)
  | .guard _ g =>
    let ge ← match g with
      | .valid p => do
        let (pe, t) ← placeExpr ctx p
        -- `p.checkable = true` holds by `rfl`, since the elaborator builds guards only on
        -- checkable places.
        pure (mkApp4 (mkConst ``Guard.valid) varTypes t.toTy pe
          (mkApp2 (mkConst ``rfl [1]) (mkConst ``Bool) (mkConst ``Bool.true)))
    return (mkApp3 (mkConst ``Exp.guard) fsigNil varTypes ge, .result .unit .unit)

/-- The term of a named ANF term that calls by name, as `emitByName` returns it: the callee
signatures `fnSigs`, the term of type `Exp fnSigs varTypes t`, and the closure of type
`Closure fnSigs` that holds each callee's site name and term. -/
structure ByNameTerm where
  delta : Expr
  term : Expr
  closure : Expr
  /-- The signature of each callee, in the order of `delta`. -/
  sigs : Array Expr
  /-- The term `g.exp a…` of each callee, in the order of `delta`, which names the callee. -/
  bodies : Array Expr

/-- Emits a term that calls its callees by name, each callee once in the signatures, in the order
of their site names. -/
def emitByName (ctx : Ctx) (e : AExp) : MetaM ByNameTerm := do
  let delta ← mkFreshFVarId
  byNameRef.set (some { delta })
  let r ← try emit ctx e catch ex => byNameRef.set none; throw ex
  let some b ← byNameRef.get | throwError "internal error: emission by name"
  byNameRef.set none
  let fsig := Lean.mkConst ``FSig
  -- The callees sorted by site name, so that reordering the calls of a body keeps the signatures.
  let keyed ← b.callees.mapM fun c => do
    return ((← siteNameStr? c.2.1).getD (toString c.2.1), c)
  let cs := (keyed.qsort (fun a b => a.1 < b.1)).map (·.2)
  -- `tails[i]` is the list of the signatures from callee `i` on.
  let mut tails : Array Expr := #[mkApp (mkConst ``List.nil [1]) fsig]
  for c in cs.reverse do
    tails := tails.push (mkApp3 (mkConst ``List.cons [1]) fsig c.1 tails.back!)
  tails := tails.reverse
  let mut mems : Array Expr := #[]
  for _h : i in [0:cs.size] do
    let s := cs[i]!.1
    let mut m := mkApp2 (mkConst ``FMem.here) s tails[i+1]!
    for j in (List.range i).reverse do
      m := mkApp4 (mkConst ``FMem.there) s cs[j]!.1 tails[j+1]! m
    mems := mems.push m
  let mut K := Lean.mkConst ``Closure.nil
  -- The seeded bug `closure-name` gives every callee of the closure the name `_`.
  let badName ← doMutant "closure-name"
  for _h : i' in [0:cs.size] do
    let i := cs.size - 1 - i'
    let (s, n, body, _) := cs[i]!
    let n := if badName then mkStrLit "_" else n
    K := mkAppN (mkConst ``Closure.cons) #[s, tails[i+1]!, n, body, K]
  let term := r.1.replaceFVars (#[Expr.fvar delta] ++ cs.map (Expr.fvar ·.2.2.2))
    (#[tails[0]!] ++ mems)
  return { delta := tails[0]!, term, closure := K, sigs := cs.map (·.1), bodies := cs.map (·.2.2.1) }

/-! ## The simp-normal form -/

/-- The equations of `Prim.denote`, one per primitive. A simp set that unfolds `Prim.denote`
instead tries its match equations one after another at every primitive, which costs `mp_safe`
about twenty times as much on straight-line arithmetic. -/
def primDenoteLemmas : List Name :=
  [``Prim.denote_add, ``Prim.denote_sub, ``Prim.denote_mul, ``Prim.denote_udiv,
   ``Prim.denote_umod, ``Prim.denote_band, ``Prim.denote_bor, ``Prim.denote_bxor,
   ``Prim.denote_shl, ``Prim.denote_shr, ``Prim.denote_eq, ``Prim.denote_ne, ``Prim.denote_ult,
   ``Prim.denote_ule, ``Prim.denote_ugt, ``Prim.denote_uge, ``Prim.denote_addNuw,
   ``Prim.denote_subNuw, ``Prim.denote_mulNuw, ``Prim.denote_bnot, ``Prim.denote_not,
   ``Prim.denote_zext8, ``Prim.denote_trunc8, ``Prim.denote_trunc8Nuw, ``Prim.denote_and,
   ``Prim.denote_or, ``Prim.denote_beq, ``Prim.denote_udivNz, ``Prim.denote_umodNz,
   ``Prim.denote_addW, ``Prim.denote_subW, ``Prim.denote_mulW, ``Prim.denote_divW,
   ``Prim.denote_modW, ``Prim.denote_eqW, ``Prim.denote_neW, ``Prim.denote_ltW, ``Prim.denote_leW,
   ``Prim.denote_wordOfU64, ``Prim.denote_wordToU64, ``Prim.denote_wordOfU8,
   ``Prim.denote_wordToU8, ``Prim.denote_addWrap, ``Prim.denote_subWrap, ``Prim.denote_mulWrap,
   ``Prim.denote_divWrap, ``Prim.denote_modWrap, ``Prim.denote_wordOfU64Wrap,
   ``Prim.denote_wordToU8Wrap]

/-- Lemmas of the normal-form simp set common to both views. -/
def commonLemmas : List Name :=
  [``Env.get_here, ``Env.get_there, ``Env.set_here, ``Env.set_there, ``pure_bind, ``bind_assoc,
   ``decide_eq_true_eq, ``decide_not, ``Bool.not_eq_true', ``Bool.and_eq_true, ``Bool.or_eq_true,
   ``beq_iff_eq, ``Bool.not_eq_eq_eq_not, ``Bool.not_true, ``Bool.not_false, ``ite_not,
   ``decide_eq_false_iff_not, ``beq_true, ``beq_false, ``Bool.not_not, ``bne_iff_ne, ``ne_eq,
   ``eq_self_iff_true, ``ite_true, ``ite_false, ``Bool.false_eq_true, ``Bool.true_and,
   ``Bool.and_true, ``Flat.tupBuild_cons, ``Flat.tupBuild_nil,
   -- The accumulator of a loop carrying nothing, projected at the body's tails.
   ``map_bind, ``LawfulApplicative.map_pure, ``map_ite,
   -- Bytes computed through words with `zext8` and `trunc8` read back as byte operations.
   ``UInt8.toUInt8_toUInt64, ``UInt64.toUInt8_add, ``UInt64.toUInt8_sub, ``UInt64.toUInt8_mul,
   ``UInt64.toUInt8_and, ``UInt64.toUInt8_or, ``UInt64.toUInt8_xor, ``trunc8_div, ``trunc8_mod,
   ``UInt8.toUInt64_inj, ``UInt8.toUInt64_lt, ``UInt8.toUInt64_le] ++ primDenoteLemmas

/-- Definitions the normal-form simp set unfolds. -/
def commonUnfolds : List Name :=
  [``Atom.denote, ``Args.denote, ``ExtSig.call, ``EArgs.words, ``EArgs.bytesIn, ``EArgs.outCaps,
   ``EArgs.fill, ``List.headD, ``List.tail,
   ``Buf.denote, ``Place.get, ``Place.set, ``Place.check, ``RArgs.denote, ``RArgs.writeBack,
   ``Guard.denote, ``Lens.fst, ``Lens.snd, ``Ctor.pairMk, ``Ctor.pair2Mk, ``Flat.pair2Build, ``Ctor.tupMk, ``Ctor.vec, ``Ctor.fill,
   ``Ctor.slotsEmpty, ``Env.elems, ``Carry.get, ``Carry.set]

/-- Lemmas for the `Id` view, `Exp.run`. -/
def runLemmas : List Name :=
  [``Exp.run_atom, ``Exp.run_let, ``Exp.run_ite, ``Exp.run_prim, ``Exp.run_call,
   ``Exp.run_ok, ``Exp.run_err, ``Exp.run_match, ``Exp.run_mk, ``Exp.run_read, ``Exp.run_assign,
   ``Exp.run_case, ``Exp.run_put, ``Exp.run_take, ``Exp.run_borrowShr, ``Exp.run_borrowMut, ``Exp.run_borrowMut2,
   ``Exp.run_callRef, ``Exp.run_guard, ``Exp.run_loop, ``Exp.run_loop_nil]

/-- Lemmas for the `StateM World` view, `Exp.denoteM`. -/
def denoteMLemmas : List Name :=
  [``Exp.denoteM_atom, ``Exp.denoteM_let, ``Exp.denoteM_ite, ``Exp.denoteM_prim,
   ``Exp.denoteM_call, ``Exp.denoteM_ok, ``Exp.denoteM_err,
   ``Exp.denoteM_match, ``Exp.denoteM_ext, ``Exp.denoteM_extMut, ``Exp.denoteM_mk, ``Exp.denoteM_read,
   ``Exp.denoteM_assign, ``Exp.denoteM_case, ``Exp.denoteM_put, ``Exp.denoteM_take,
   ``Exp.denoteM_borrowShr, ``Exp.denoteM_borrowMut, ``Exp.denoteM_borrowMut2, ``Exp.denoteM_callRef,
   ``Exp.denoteM_guard, ``Exp.denoteM_loop, ``Exp.denoteM_loop_nil]

/-- Lemmas for the `Id` view of a term that calls by signature. -/
def runSigLemmas : List Name :=
  (runLemmas.filter (· ∉ [``Exp.run_call, ``Exp.run_callRef])) ++ [``Exp.run_callSig, ``Exp.run_callRefSig]

/-- Lemmas for the `StateM World` view of a term that calls by signature. -/
def denoteMSigLemmas : List Name :=
  (denoteMLemmas.filter (· ∉ [``Exp.denoteM_call, ``Exp.denoteM_callRef])) ++
    [``Exp.denoteM_callSig, ``Exp.denoteM_callRefSig]

/-- `Env.get env m` with as many leading `Env.cons` of `env` dropped as `m` has `Mem.there`, which
is the value at `m` when `m` ends in `Mem.here` within them. One step of this procedure does what
`Env.get_there` does in as many steps as the variable's depth. -/
dsimproc_decl envGetReduce (Env.get _ _) := fun e => do
  unless e.isAppOfArity ``Env.get 4 do return .continue
  let t := e.getArg! 0
  let mut (varTypes, env, m) := (e.getArg! 1, e.getArg! 2, e.getArg! 3)
  let mut steps := 0
  while env.isAppOfArity ``Env.cons 4 do
    if m.isAppOfArity ``Mem.here 2 then return .visit (env.getArg! 2)
    unless m.isAppOfArity ``Mem.there 4 do break
    (varTypes, env, m) := (env.getArg! 1, env.getArg! 3, m.getArg! 3)
    steps := steps + 1
  if steps == 0 then return .continue
  return .visit (mkApp4 (mkConst ``Env.get) t varTypes env m)

/-- The entry of a callee environment at a member, `PEnv.get` or `FEnv.get` of a chain of
`cons` at a chain of `FMem.there` ending in `FMem.here`, applied to the remaining arguments. It
reads the entry syntactically, since a callee's normal form has its own result type, such as
`Id (UInt64 × Unit)`, which unifies with the signature's carrier only by unfolding. -/
def calleeGetReduce (e : Expr) : MetaM Simp.DStep := do
  let args := e.getAppArgs
  unless args.size ≥ 5 do return .continue
  let mut (env, m) := (args[2]!, args[3]!)
  while env.getAppNumArgs == 4 do
    if m.isAppOfArity ``FMem.here 2 then
      return .visit ((mkAppN (env.getArg! 2) (args.extract 4 args.size)).headBeta)
    unless m.isAppOfArity ``FMem.there 4 do break
    (env, m) := (env.getArg! 3, m.getArg! 3)
  return .continue

dsimproc_decl penvGetReduce (PEnv.get _ _ _) := fun e => do
  unless e.isAppOf ``PEnv.get do return .continue
  calleeGetReduce e

dsimproc_decl fenvGetReduce (FEnv.get _ _ _) := fun e => do
  unless e.isAppOf ``FEnv.get do return .continue
  calleeGetReduce e

/-- `Env.set env m v` with the leading `Env.cons` of `env` down to the binder at `m` rebuilt
around the new value, which is what `Env.set_there` and `Env.set_here` do in as many steps as the
variable's depth. -/
dsimproc_decl envSetReduce (Env.set _ _ _) := fun e => do
  unless e.isAppOfArity ``Env.set 5 do return .continue
  let t := e.getArg! 0
  let v := e.getArg! 4
  let mut (varTypes, env, m) := (e.getArg! 1, e.getArg! 2, e.getArg! 3)
  -- The `Env.cons` passed on the way down, outermost first.
  let mut path : Array Expr := #[]
  let mut done := false
  while env.isAppOfArity ``Env.cons 4 do
    if m.isAppOfArity ``Mem.here 2 then
      env := mkApp4 (mkConst ``Env.cons) (env.getArg! 0) (env.getArg! 1) v (env.getArg! 3)
      done := true
      break
    unless m.isAppOfArity ``Mem.there 4 do break
    path := path.push env
    (varTypes, env, m) := (env.getArg! 1, env.getArg! 3, m.getArg! 3)
  if path.isEmpty && !done then return .continue
  let mut r := if done then env else mkApp5 (mkConst ``Env.set) t varTypes env m v
  for c in path.reverse do
    r := mkApp4 (mkConst ``Env.cons) (c.getArg! 0) (c.getArg! 1) (c.getArg! 2) r
  return .visit r

/-- The lemmas about a construct of `Exp` with a continuation, a subterm that runs after it, which
the normal form uses as rewrites even where they hold by `rfl`. -/
def rewriteLemmas : List Name :=
  [``Exp.run_let, ``Exp.run_assign, ``Exp.run_put, ``Exp.run_take, ``Exp.run_borrowShr,
   ``Exp.run_borrowMut, ``Exp.run_borrowMut2, ``Exp.run_callRef, ``Exp.denoteM_let, ``Exp.denoteM_assign,
   ``Exp.denoteM_put, ``Exp.denoteM_take, ``Exp.denoteM_borrowShr, ``Exp.denoteM_borrowMut, ``Exp.denoteM_borrowMut2,
   ``Exp.denoteM_callRef, ``Exp.denoteM_extMut, ``Exp.run_callRefSig, ``Exp.denoteM_callRefSig]

/-- Run `x` with a bound on the depth of recursion that a long function body does not reach.
`simp` and `whnf` recurse through a term to a depth that grows with its nesting, so a loop body of
a dozen statements that jump goes deeper than Lean's default bound of 512, and one of eighty
deeper than 100000. The bound is set as the option, since `withOptions` sets the context's bound
again from the option. -/
def withDeepRecursion {m : Type → Type} {α : Type} [MonadWithOptions m] (x : m α) : m α :=
  withOptions (fun o => maxRecDepth.set o (max (maxRecDepth.get o) 1000000)) x

/-- Run `simp` with the given lemmas, the local hypotheses `hyps`, the definitions to unfold, the
default simprocs and the two that look up and update environments.

A lemma of `rewriteLemmas`, such as `Exp.run_let`, enters the proof as a rewrite even when it
holds by `rfl`. As a definitional step it would leave the kernel to show that the two sides agree,
which it does by evaluating `Exp.eval` on the continuation each time, at a cost that grows as the
cube of the size of the term. The other lemmas about constructs of `Exp` stay definitional steps,
which the kernel checks by unfolding one construct, and the normal form depends on which steps are
definitional. The number of steps grows with the size of the term, so it is bounded by the
heartbeat limit and not by `simp`'s own limit on steps. -/
def simpWith (e : Expr) (lemmas unfolds : List Name) (hyps : Array Expr := #[]) :
    MetaM Simp.Result := do
  let mut thms : SimpTheorems := {}
  for h in hyps do thms ← thms.add (.fvar h.fvarId!) #[] h
  -- A loop carrying nothing gets its own lemma, `forIn` over the accumulator alone.
  for n in lemmas do
    let prio := if n == ``Exp.run_loop_nil || n == ``Exp.denoteM_loop_nil
      then 2000 else eval_prio default
    for t in ← mkSimpTheoremFromConst n (prio := prio) do
      thms := thms.addSimpTheorem
        (if rewriteLemmas.contains n then { t with rfl := false, backwardRfl := false } else t)
  for n in unfolds do thms ← thms.addDeclToUnfold n
  let ctx ← Simp.mkContext (config := { maxSteps := 1000000000 }) (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let procs ← (← Simp.getSimprocs).add ``envGetReduce (post := false)
  let procs ← procs.add ``envSetReduce (post := false)
  let procs ← procs.add ``penvGetReduce (post := false)
  let procs ← procs.add ``fenvGetReduce (post := false)
  let (r, _) ← withDeepRecursion (simp e ctx (simprocs := #[procs]))
  return r

/-- Synthesise the `Decidable` instance of every `if` and `dite` again. Simp does not rewrite
instance arguments, so after a condition is rewritten its instance can be an awkward cast. -/
def resynthDecidable (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    if (e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5) then
      let args := e.getAppArgs
      if let some inst ← synthInstance? (mkApp (mkConst ``Decidable) args[1]!) then
        return .done (mkAppN e.getAppFn (args.set! 2 inst))
    return .done e)

/-- Whether `e` mentions a constant of the Core language, which means the normal form was not
reached. -/
def mentionsCore (e : Expr) : Bool :=
  (e.find? fun
    | .const n _ => n == ``Exp.run || n == ``Exp.denoteM || n == ``Exp.denote || n == ``Exp.eval
    | _ => false).isSome

/-- Replace every carrier `t.carrier` whose type `t` reduces reducibly to a literal `⟨C, _⟩` by
`C`, and every carrier of a tuple type `(Ty.tup ts).carrier` by the nested product it unfolds to,
such as `A × (B × Unit)`. The two forms are definitionally equal, but the folded form, which
`Exp.run_callRef` leaves in the type arguments of a call's `bind`, keeps `simp` and `vcgen` from
matching lemmas about the callee. `vcgen`'s matcher is structural and does not reduce a
projection of a structure literal, so `Spec.pure` fails on a `bind` at a folded carrier over a
`pure` at the reduced one. -/
def expandTupCarriers (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    if e.isAppOfArity ``Ty.carrier 1 then
      if e.appArg!.isAppOfArity ``Ty.tup 1 then
        return .visit (← withTransparency .default <| whnf e)
      -- Any type that reduces reducibly to a literal `⟨C, _⟩`, such as `Ty.u64`, `Ty.pair a b`,
      -- `Ty.view T n`, `Ty.slots T n` or a struct's type, gives its carrier `C`, expanded further.
      match (← whnfR e.appArg!).getAppFnArgs with
      | (``Ty.mk, #[c, _]) => return .visit c
      | _ => pure ()
    return .done e)

/-- Simp-normalise `lhs`, a monadic view of a term, and return the normal form and a proof of
`lhs = nf`. There are two passes with the `Decidable` instances synthesised again in between, and
then the tuple carriers are expanded, which is a definitional change. -/
def normalForm (lhs : Expr) (lemmas unfolds : List Name) (hyps : Array Expr := #[]) :
    MetaM (Expr × Expr) := do
  let (nf, p) ← go
  return (← expandTupCarriers nf, p)
where
  go : MetaM (Expr × Expr) := do
    let r ← simpWith lhs lemmas unfolds hyps
    let nf₁ ← instantiateMVars r.expr
    let p₁ ← r.getProof
    let nf₂ ← resynthDecidable nf₁
    if nf₂ == nf₁ then return (nf₁, p₁)
    -- The second pass: `nf₁` and `nf₂` differ only in `Decidable` instances, which are
    -- subsingletons.
    let goal ← mkFreshExprMVar (← mkEq nf₁ nf₂)
    let gs ← try goal.mvarId!.congrN catch _ => pure [goal.mvarId!]
    if gs.isEmpty then
      return (nf₂, ← mkEqTrans p₁ (← instantiateMVars goal))
    return (nf₁, p₁)

/-- `e` with the bound of every loop `Exp.loop b …` whose `b` is among `bs` replaced by the
corresponding local of `ns`. -/
partial def abstractLoopBounds (bs ns : Array Expr) (e : Expr) : Expr :=
  e.replace fun e => do
    guard (e.isAppOfArity ``Exp.loop 11)
    let args := e.getAppArgs
    let j ← bs.idxOf? args[5]!
    some (mkAppN e.getAppFn ((args.map (abstractLoopBounds bs ns)).set! 5 ns[j]!))

/-- A callee of a function, as its normal form is computed: the callee's Core term `g.exp` and
its normal form `g`, both at the generic arguments of the call, and the equation between their
views (`g.exp_run` or `g.exp_denoteM`) at the same arguments. -/
structure CalleeEq where
  exp : Expr
  fn : Expr
  eq : Expr

/-- The normal form of the view `lhsOf e` of a Core term `e`, rewritten by `post`, and a proof
that the view `stmtOf e`, definitionally equal to `lhsOf e`, equals it.

Both are computed with every loop bound of `e` replaced by a local `n : Nat`, and every callee by
locals for its term, its normal form and the equation between them, which `simp` uses in place of
the callee's lemma. The proof is a function of these locals applied to the bounds and the callees.
The kernel checks its body, including the definitional steps that `simp`, `post` and `stmtOf`
leave, with the locals opaque: `forIn (upto n)` does not reduce and a callee does not unfold, so
the cost of the check does not depend on the bound of any loop, the function's own or a callee's.
With the literal bound and the callee's definition, the kernel can evaluate the loop symbolically
whenever it compares two terms that differ by unfolding around it, at a cost that grows with the
bound. -/
def normalFormOfExp (e : Expr) (callees : Array CalleeEq) (lhsOf stmtOf : Expr → Expr)
    (lemmas unfolds : List Name) (post : Expr → MetaM Expr) : MetaM (Expr × Expr) := do
  let found ← IO.mkRef (#[] : Array Expr)
  e.forEach fun s => do
    if s.isAppOfArity ``Exp.loop 11 then
      let b := s.getArg! 5
      unless b.hasLooseBVars || b.isFVar || (← found.get).contains b do
        found.modify (·.push b)
  let bs ← found.get
  -- A callee called twice, at the same generic arguments, is abstracted once.
  let callees := callees.foldl (fun acc c => if acc.any (·.exp == c.exp) then acc else acc.push c)
    #[]
  let mut cDecls : Array (Name × Expr) := #[]
  for c in callees do
    cDecls := cDecls.push (`gExp, ← inferType c.exp)
  withLocalDeclsDND (bs.mapIdx fun i _ => (Name.mkSimple s!"n{i}", mkConst ``Nat)) fun ns =>
  withLocalDeclsDND cDecls fun gEs => do
  let fnDecls ← callees.mapM fun c => return (`g, ← inferType c.fn)
  withLocalDeclsDND fnDecls fun gFs => do
  let olds := callees.map (·.exp) ++ callees.map (·.fn)
  let news := gEs ++ gFs
  let abs (t : Expr) : Expr := t.replace fun s => (olds.idxOf? s).map (news[·]!)
  let hDecls ← callees.mapM fun c => return (`gEq, abs (← instantiateMVars (← inferType c.eq)))
  withLocalDeclsDND hDecls fun gHs => do
    let e' := abs (abstractLoopBounds bs ns e)
    let (nf, prf) ← normalForm (lhsOf e') lemmas unfolds gHs
    let nf ← post nf
    -- The statement over the locals, so that the kernel compares the proof's type with it while
    -- the bounds and callees are still opaque.
    let prf ← mkExpectedTypeHint (← instantiateMVars prf) (← mkEq (stmtOf e') nf)
    let nf := nf.replaceFVars (ns ++ news) (bs ++ olds)
    -- One copy of each repeated subterm, which the kernel then checks once.
    let prf := ShareCommon.shareCommon' (← mkLambdaFVars (ns ++ news ++ gHs) prf)
    return (nf, mkAppN prf (bs ++ olds ++ callees.map (·.eq)))

/-- The normal form of the view `lhsOf e fns` of a Core term `e` that calls by signature, where
`fns` are the normal forms of its callees, rewritten by `post`, and a proof that the view
`stmtOf e fns`, definitionally equal to `lhsOf e fns`, equals it. As in `normalFormOfExp`, every
loop bound and every callee's normal form is a local while `simp` runs, so the kernel checks the
proof without unfolding a callee or evaluating a loop. -/
def normalFormOfLexp (e : Expr) (fns : Array Expr) (lhsOf stmtOf : Expr → Array Expr → MetaM Expr)
    (lemmas unfolds : List Name) (post : Expr → MetaM Expr) : MetaM (Expr × Expr) := do
  let found ← IO.mkRef (#[] : Array Expr)
  e.forEach fun s => do
    if s.isAppOfArity ``Exp.loop 11 then
      let b := s.getArg! 5
      unless b.hasLooseBVars || b.isFVar || (← found.get).contains b do
        found.modify (·.push b)
  let bs ← found.get
  let fns := fns.foldl (fun acc f => if acc.contains f then acc else acc.push f) #[]
  withLocalDeclsDND (bs.mapIdx fun i _ => (Name.mkSimple s!"n{i}", mkConst ``Nat)) fun ns => do
  let fnDecls ← fns.mapM fun f => return (`g, ← inferType f)
  withLocalDeclsDND fnDecls fun gFs => do
    let e' := abstractLoopBounds bs ns e
    let (nf, prf) ← normalForm (← lhsOf e' gFs) lemmas unfolds
    let nf ← post nf
    let prf ← mkExpectedTypeHint (← instantiateMVars prf) (← mkEq (← stmtOf e' gFs) nf)
    let nf := nf.replaceFVars (ns ++ gFs) (bs ++ fns)
    let prf := ShareCommon.shareCommon' (← mkLambdaFVars (ns ++ gFs) prf)
    return (nf, mkAppN prf (bs ++ fns))

end Millipede.Meta
