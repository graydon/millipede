module

public import Millipede.Meta.Sealed
public import Millipede.Meta.MonitorStep
public import Millipede.Meta.Carry
public meta import Millipede.Meta.Sealed
public meta import Millipede.Meta.MonitorStep

/-!
# The proofs that `mp def` and `mp prove` make

`mp def` tries to prove `f.spec` with `vcgen` and `grind`, through the tactic `autoTactic`.
When it succeeds it also proves `f.safe : f.SafeGoal` and `f.contract : f.Contract` from `f.spec`
and `f.denote_eq`, and when it fails it reports the goals left, which `mp prove f by tac` proves.
`f.safe` also follows from the interval analysis, or from a triple that says only that the normal
form gives a result. `tryProve` runs a tactic on a statement and adds the theorem through
`addProof`, which `checkSealed` checks and which records it as a contract theorem.
-/

@[expose] public meta section

namespace Millipede.Meta

open Lean Elab Command Term Meta
open Millipede.Core

/-- The loops of a block without an `invariant` clause, in the order `vcgen` meets them, each with
whether it carries the world, as a loop of an effectful function that calls the world does. A loop
with a clause carries its invariant in the normal form, so `vcgen` asks for none. -/
partial def loopWorlds (effectful : Bool) (b : List St) : MetaM (List Bool) :=
  b.foldlM (init := []) fun acc st => do
    -- each arm gives its value with `pure`, since a `return` in an arm would leave the fold's step
    let loops ← match st with
      | .ite _ t e => pure ((← loopWorlds effectful t) ++ (← loopWorlds effectful e))
      | .loop _ name _ _ _ _ body =>
        let inner ← loopWorlds effectful body
        if LoopClause.hasClause name then pure inner
        else pure ((effectful && (← (blockCallees body).anyM isEffectful)) :: inner)
      | _ => pure []
    return acc ++ loops

/-- The `simp` arguments naming `names`. -/
def simpArgs (names : Array Name) : MetaM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :=
  names.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)

/-- Take apart every hypothesis that is a conjunction or an existential. -/
partial def splitHyps : Tactic.TacticM Unit := do
  let goal ← Tactic.getMainGoal
  let found ← goal.withContext do
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty ← whnfR (← instantiateMVars decl.type)
      if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 then return some decl.fvarId
    return none
  let some fvar := found | return
  let subgoals ← goal.cases fvar
  Tactic.setGoals (subgoals.toList.map (·.mvarId) ++ (← Tactic.getGoals).tail)
  splitHyps

/-- `mp_split_hyps` takes apart every hypothesis that is a conjunction or an existential. -/
elab "mp_split_hyps" : tactic => splitHyps

/-- `mp_same_ty` proves `a = b` of two terms equal by unfolding any definition, such as the Core
type `Data.ty T` and the literal type that a signature holds, with a proof whose type is the goal
itself. It discharges `Data.admits_of_fits` in `simp`, which refuses a proof of another type, and
it fails, without logging an error, on any goal that is not such an equation. -/
elab "mp_same_ty" : tactic => do
  let goal ← Tactic.getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  let some (_, a, b) := ty.eq? | throwError "`mp_same_ty` proves an equation"
  unless ← withTransparency .all (isDefEq a b) do throwError "`mp_same_ty`: the sides differ"
  goal.assign (← mkExpectedTypeHint (← mkEqRefl a) ty)
  Tactic.replaceMainGoal []

/-- The lemmas that instantiate the Core term of a generic function at the arguments its
statements are about, which replace each placeholder by a parameter's Lean variable. -/
def instLemmas : Array Name :=
  #[``Millipede.Core.Fn.inst, ``Millipede.Core.Sig.inst, ``Millipede.Core.Exp.inst,
    ``Millipede.Core.ExpList.inst, ``Millipede.Core.Place.inst, ``Millipede.Core.Atom.inst,
    ``Millipede.Core.Ty.inst, ``Millipede.Core.TyList.inst, ``Millipede.Core.Generic.natInst,
    ``Millipede.Core.Generic.typeHole, ``Millipede.Core.Generic.sizeHole,
    ``Millipede.Core.Generic.holeBase, ``List.map_cons, ``List.map_nil,
    ``List.getElem?_cons_zero, ``List.getElem?_cons_succ, ``Nat.add_sub_cancel_left,
    ``Nat.sub_self, ``and_true, ``true_and, ``and_false, ``false_and, ``ite_true, ``ite_false,
    ``and_self, ``reduceCtorEq]

/-- The lemmas that show a callee's arguments admitted and its precondition met, and read the
result it gives back. -/
def calleeLemmas : Array Name :=
  #[``Millipede.Core.Sig.admitsArgs, ``Millipede.Core.admitsArgList,
    ``Millipede.Core.Ty.admitsPassed, ``Millipede.Core.Scalar.size,
    ``Millipede.Core.Sig.admitsResult, ``Millipede.Core.admitsFinalList,
    ``Millipede.Core.Ty.isExclusive, ``Millipede.Core.Ty.admits_scalar_iff,
    ``Millipede.Core.Ty.admits_unit_iff, ``Millipede.Data.toVal_u64,
    ``Millipede.Effect.exists_eq_toNat_u64_and, ``Millipede.Effect.exists_eq_toNat_u64,
    ``Millipede.Data.toVal_i64, ``Millipede.Effect.exists_eq_toNat_i64,
    ``List.cons.injEq, ``Millipede.Core.Val.scalar.injEq,
    ``List.isEmpty_iff, ``Bool.and_eq_true, ``decide_eq_true_eq, ``beq_iff_eq,
    ``Millipede.toNat_lt_u64, ``Nat.mod_lt, ``Millipede.Effect.spec, ``Prod.exists]

/-- The lemmas that evaluate an extern call that passes and returns scalars, at a width that is
known, and read what the specification of an effectful function says of the world. -/
def effectLemmas : Array Name :=
  #[``Millipede.Core.Ctx.callExtern, ``Millipede.Core.Sig.syscallForm,
    ``Millipede.Core.externParams, ``Millipede.Core.externParam_scalar,
    ``Millipede.Core.externResult_scalar, ``Millipede.Core.externFinals,
    ``List.getElem?_cons_zero, ``List.getElem?_cons_succ,
    ``Millipede.Core.Exp.eval.eq_19, ``Millipede.toNat_lt_u64,
    ``Millipede.Effect.externResult_unit, ``Millipede.Core.scalarWords,
    ``Millipede.Core.Scalar.size, ``Millipede.World.callExtern, ``Millipede.Core.Scalar.bytes,
    ``Millipede.Core.Width.bytes, ``Millipede.Core.Width.w32, ``Millipede.Core.Width.w64,
    ``Millipede.Data.toVal_u64, ``Millipede.Data.toVal_u8, ``Millipede.Data.toVal_bool,
    ``Millipede.Data.toVal_unit, ``Prod.mk.injEq, ``List.append_assoc, ``List.cons_append,
    ``List.nil_append, ``List.append_cancel_left_eq, ``exists_eq_left', ``exists_eq_left,
    ``Option.some.injEq, ``exists_eq', ``and_true, ``true_and, ``ite_true, ``ite_false,
    ``Nat.reduceDiv, ``Nat.reduceLT, ``Nat.reduceLeDiff, ``List.length_cons, ``List.length_nil,
    ``Millipede.Trace.Calls, ``Millipede.Effect.exists_toNat_u64,
    ``Millipede.Effect.exists_toNat_u8, ``Nat.mod_lt, ``Nat.reducePow, ``UInt64.toNat_inj,
    ``Millipede.Data.toVal_i64, ``Millipede.Effect.exists_toNat_i64,
    ``Millipede.Effect.exists_eq_toNat_i64,
    ``Millipede.Core.Val.scalar.injEq]

/-- The lemmas that read a goal about the world after a call, once its appends are regrouped to
the right: the events that a world extends another by found. -/
def worldLemmas : Array Name :=
  #[``List.cons_append, ``List.nil_append, ``List.append_cancel_left_eq,
    ``exists_eq_left', ``exists_eq', ``exists_eq_left, ``and_true, ``true_and,
    ``List.self_eq_append_right, ``List.append_right_eq_self, ``exists_eq,
    ``List.length_append, ``List.length_cons, ``List.length_nil, ``Millipede.Trace.always_append,
    ``Millipede.Trace.always_cons, ``Millipede.Trace.always_nil, ``Millipede.Trace.Calls]

/-- The lemmas that read the fit of what an effectful call gives back, `Sig.admitsResult` of the
callee's signature, as the fit of each final value at its parameter's type. -/
def admittedLemmas : Array Name :=
  #[``Millipede.Core.Sig.admitsResult, ``Millipede.Core.admitsFinalList,
    ``Millipede.Core.Ty.isExclusive, ``Millipede.Core.Ty.admitsPassed, ``Bool.and_eq_true,
    ``ite_true, ``ite_false, ``List.isEmpty_nil, ``and_true, ``true_and, ``Bool.false_eq_true,
    ``Bool.and_true, ``reduceIte]

/-- The binders of the arguments of a call of the extern `g`. -/
def externBinders (g : FnDecl) : TermElabM (Array (TSyntax ``Lean.Parser.Term.funBinder)) :=
  (g.params.toArray.zipIdx).mapM fun ((_, ty), k) => do
    `(Lean.Parser.Term.funBinder| ($(mkIdent (.mkSimple s!"__mp_y{k}")) : $(← ty.lean)))

/-- The triple of a call of the extern `c`, whose declaration `g` passes byte slices, as
`externTriple` gives it: one event of the extern's name, the result read from the answer's word,
the bytes the call reads, which are those of the shared slices for a system call and of every
slice for a C function, and the final bytes of each exclusive slice, which `Core.layBytes` gives
from the answer's bytes after those of the exclusive slices before it. The call is evaluated at
each width by the lemmas of `Core/ExternBytes.lean`. -/
def bulkTriple (c : Name) (g : FnDecl) (callee : Callee) :
    TermElabM (Option (Option (Term × Term) × Term)) := do
  let ys := (Array.range g.params.length).map fun k => mkIdent (.mkSimple s!"__mp_y{k}")
  let vals ← ys.mapM fun y => `(Millipede.Data.toVal $y:ident)
  let (calleeTerm, name, readsAll) ← match callee with
    | .externC sym => pure (← `(Millipede.Core.Callee.externC $(quote sym)),
        ← `(Millipede.ExternName.cfn $(quote sym)), true)
    | .syscall n => pure (← `(Millipede.Core.Callee.syscall $(quote n)),
        ← `(Millipede.ExternName.syscall $(quote n)), false)
    | .fn _ => return none
  let (b, ctx, v, e) := (mkIdent `__mp_b, mkIdent `__mp_ctx, mkIdent `__mp_v, mkIdent `__mp_e)
  let sig := mkCIdent (c ++ `sig)
  let paramYs := g.params.toArray.zip ys
  -- the exclusive slices, whose final values the call gives back after its result
  let finals := paramYs.filterMap fun ((_, ty), y) => if ty matches .slice true _ then some y else none
  let finalTys ← finals.mapM fun _ => `(Millipede.Slice UInt8)
  let tys := #[← g.result.lean] ++ finalTys
  let outTy ← tys.pop.foldrM (init := tys.back!) fun t acc => `($t × $acc)
  let outs ← tupleParts b finals.size
  let finalVals ← outs[1:].toArray.mapM fun t => `(Millipede.Data.toVal $t)
  let enc ← `(fun ($b : $outTy) => (Millipede.Data.toVal $(outs[0]!), [$finalVals,*]))
  let generic ← `(@Millipede.Effect.extern_triple _ $ctx $calleeTerm $sig [$vals,*] __mp_w $enc
    $name (fun _ _ => rfl))
  let vOuts ← tupleParts (← `(($v).1)) finals.size
  let res := vOuts[0]!
  let some result ← (match g.result with
    | .scalar .u64 => some <$> `(($res).toNat = ($e).answer.result % 2 ^ 64)
    | .scalar .u8 => some <$> `(($res).toNat = ($e).answer.result % 2 ^ 8)
    | .scalar .i64 => some <$> `(($res).toBitVec.toNat = ($e).answer.result % 2 ^ 64)
    | .scalar .usize => some <$> `($res = ($e).answer.result % 2 ^ ($ctx).width.bits)
    | .unit => some <$> `(True)
    | _ => pure none : TermElabM (Option Term))
    | throwError "an extern that passes a byte slice returns a word, an Int64, a byte, a size or \
      `Unit`"
  -- the bytes the call reads, in parameter order
  let read := paramYs.filterMap fun ((_, ty), y) =>
    if ty matches .slice false _ || (readsAll && ty matches .slice true _) then some y else none
  let readBytes ← read.mapM fun y => `(($y).toList)
  let bytesIn ← if readBytes.isEmpty then `([]) else
    readBytes.pop.foldrM (init := readBytes.back!) fun t acc => `($t ++ $acc)
  -- each exclusive slice takes the answer's bytes past those of the exclusive slices before it
  let mut out ← `(($e).answer.bytesOut)
  let mut facts := #[← `(($e).call.bytesIn = $bytesIn)]
  for (y, k) in finals.zipIdx do
    facts := facts.push (← `(($(vOuts[k + 1]!)).toList = Millipede.Core.layBytes ($y).toList $out))
    out ← `(List.drop ($y).toList.length $out)
  let conj ← facts.foldrM (init := result) fun f acc => `($f ∧ $acc)
  let post ← `(∃ $e:ident : Millipede.Event, ($v).2 = __mp_w ++ [$e] ∧ ($e).call.name = $name ∧
    $conj)
  -- an extern with a contract gives back a result that meets it where its event meets it
  let contract := (← getEnv).contains (c ++ `Assumption)
  let contracted ← `($post ∧ ∀ $e:ident : Millipede.Event, ($v).2 = __mp_w ++ [$e] →
    $(mkCIdent (c ++ `Assumption)) $e → $(mkCIdent (c ++ `Post)) $ys* $res)
  -- `externFinals` is read by the lemmas of byte slices rather than unfolded
  let evalExtern ← simpArgs ((effectLemmas.filter (· != ``Millipede.Core.externFinals)).push
    (c ++ `sig) ++ #[``Millipede.toNat_lt_u8, ``Millipede.toNat_le_255_u8,
      ``Millipede.Core.Layout.bytesToNat_natBytes, ``Nat.pow_one, ``Millipede.Data.toVal_slice,
      ``Millipede.Effect.exists_toNat_u64, ``Millipede.Effect.exists_toNat_u8,
      ``Millipede.Effect.exists_toNat_i64,
      ``Millipede.Effect.exists_slice_toList, ``Millipede.Slice.bounded,
      ``Millipede.Effect.map_toVal_u8])
  let split ← `(tactic| rcases $ctx:ident with ⟨⟨_, __mp_h | __mp_h⟩, _, _⟩)
  let pre ← `(tactic| ($split <;> subst __mp_h <;>
    simp (disch := first | omega | decide) [$evalExtern,*] at *))
  let binders ← externBinders g
  let forallBinders ← (g.params.toArray.zipIdx).mapM fun ((_, ty), k) => do
    `(bracketedBinder| ($(mkIdent (.mkSimple s!"__mp_y{k}")) : $(← ty.lean)))
  let stmt ← `(∀ ($ctx : Millipede.Core.Ctx) $forallBinders* (__mp_w : Millipede.World),
    Std.WP.Triple (Millipede.Effect.call $ctx $calleeTerm $sig [$vals,*] __mp_w $enc) True
      (fun $v:ident => $(if contract then contracted else post)) Lean.Order.bot)
  -- the call's result is evaluated, substituted, and read back through the encoding
  let event ← `(by
    obtain ⟨__mp_r, __mp_hr, __mp_he, __mp_hw⟩ := __mp_hv
    show $post
    revert __mp_hr __mp_he __mp_hw
    $split:tactic <;> subst __mp_h <;> intro __mp_hr __mp_he __mp_hw <;>
    simp (disch := first | omega | decide) [$evalExtern,*] at __mp_hr <;> subst __mp_hr <;>
    simp [Millipede.Data.toVal_slice, Millipede.Effect.map_toVal_u8] at __mp_he <;>
    exact ⟨_, __mp_hw, rfl, by simp_all⟩)
  let finParts ← (← tupleParts (mkIdent `__mp_x) (finals.size - 1)).mapM fun t =>
    `(Millipede.Data.toVal $t)
  let fin ← `(fun __mp_x => [$finParts,*])
  let proved ← if contract && finals.isEmpty then
      `(⟨$event, fun $e:ident __mp_he __mp_ha => Millipede.Effect.answers_of_called
        (enc := fun __mp_x => Millipede.Data.toVal __mp_x) __mp_hv $e __mp_he __mp_ha $ys* rfl⟩)
    else if contract then
      `(⟨$event, fun $e:ident __mp_he __mp_ha => Millipede.Effect.answers_of_called_finals
        (enc := fun __mp_x => Millipede.Data.toVal __mp_x) (fin := $fin) __mp_hv $e __mp_he
        __mp_ha $ys* rfl⟩)
    else pure event
  let proof ← `(fun ($ctx : Millipede.Core.Ctx) $binders* (__mp_w : Millipede.World) =>
    Millipede.Effect.triple_weaken (pre' := True) $generic (fun _ => by $pre:tactic)
      (fun $v:ident __mp_hv => $proved))
  return some (some (stmt, proof), generic)

/-- The triple of a call of the extern `c`, whose declaration is `g`, at the run's context
`__mp_ctx`, the arguments `__mp_y0 …` and the world `__mp_w`: the statement and proof that a call
gives back one event of the extern's name, and for a word or a byte the answer's number modulo its
size, when the result has one of those types, and `Effect.extern_triple` in any case. The extern
call is evaluated at each width in turn, so that the goals of a caller's proof hold only its
event. -/
def externTriple (c : Name) (g : FnDecl) : TermElabM (Option (Option (Term × Term) × Term)) := do
  let some callee := g.extern? | return none
  if g.params.any (·.2 matches .slice ..) then return ← bulkTriple c g callee
  let ys := (Array.range g.params.length).map fun k => mkIdent (.mkSimple s!"__mp_y{k}")
  let vals ← ys.mapM fun y => `(Millipede.Data.toVal $y:ident)
  let (calleeTerm, name) ← match callee with
    | .externC sym => pure (← `(Millipede.Core.Callee.externC $(quote sym)),
        ← `(Millipede.ExternName.cfn $(quote sym)))
    | .syscall n => pure (← `(Millipede.Core.Callee.syscall $(quote n)),
        ← `(Millipede.ExternName.syscall $(quote n)))
    | .fn _ => return none
  let (b, ctx, v, e) := (mkIdent `__mp_b, mkIdent `__mp_ctx, mkIdent `__mp_v, mkIdent `__mp_e)
  let sig := mkCIdent (c ++ `sig)
  let enc ← `(fun ($b : $(← g.result.lean)) => (Millipede.Data.toVal $b, []))
  let generic ← `(@Millipede.Effect.extern_triple _ $ctx $calleeTerm $sig [$vals,*] __mp_w $enc
    $name (fun _ _ => rfl))
  let result? : Option Term ← match g.result with
    | .scalar .u64 => pure (some (← `(($v).1.toNat = ($e).answer.result % 2 ^ 64)))
    | .scalar .u8 => pure (some (← `(($v).1.toNat = ($e).answer.result % 2 ^ 8)))
    | .scalar .i64 => pure (some (← `(($v).1.toBitVec.toNat = ($e).answer.result % 2 ^ 64)))
    | .unit => pure (some (← `(True)))
    | _ => pure none
  let some result := result? | return some (none, generic)
  -- the argument words of an extern whose parameters are all bytes, which read alike at every width
  let result ← if g.params.all (·.2 matches .scalar .u8) then
      let words ← ys.mapM fun y => `(UInt8.toNat $y:ident)
      `($result ∧ ($e).call.args = [$words,*])
    else pure result
  let post ← `(∃ $e:ident : Millipede.Event, ($v).2 = __mp_w ++ [$e] ∧ ($e).call.name = $name ∧
    $result)
  -- an extern with a contract gives back a result that meets it where its event meets it
  let contract := (← getEnv).contains (c ++ `Assumption)
  let contracted ← `($post ∧ ∀ $e:ident : Millipede.Event, ($v).2 = __mp_w ++ [$e] →
    $(mkCIdent (c ++ `Assumption)) $e → $(mkCIdent (c ++ `Post)) $ys* ($v).1)
  -- a byte parameter fits its encoding, and its word is its number
  let evalExtern ← simpArgs (effectLemmas.push (c ++ `sig) ++ #[``Millipede.toNat_lt_u8,
    ``Millipede.toNat_le_255_u8, ``Millipede.Core.Layout.bytesToNat_natBytes, ``Nat.pow_one])
  let split ← `(tactic| rcases $ctx:ident with ⟨⟨_, __mp_h | __mp_h⟩, _, _⟩)
  let atWidths ← `(tactic| ($split <;> subst __mp_h <;>
    simp (disch := first | omega | decide) [$evalExtern,*] at * <;> grind))
  let binders ← externBinders g
  let forallBinders ← (g.params.toArray.zipIdx).mapM fun ((_, ty), k) => do
    `(bracketedBinder| ($(mkIdent (.mkSimple s!"__mp_y{k}")) : $(← ty.lean)))
  let stmt ← `(∀ ($ctx : Millipede.Core.Ctx) $forallBinders* (__mp_w : Millipede.World),
    Std.WP.Triple (Millipede.Effect.call $ctx $calleeTerm $sig [$vals,*] __mp_w $enc) True
      (fun $v:ident => $(if contract then contracted else post)) Lean.Order.bot)
  let event ← `(by
    obtain ⟨__mp_r, __mp_hr, __mp_he, __mp_hw⟩ := __mp_hv
    show $post
    revert __mp_hr __mp_he __mp_hw
    $atWidths:tactic)
  let proved ← if contract then
      `(⟨$event, fun $e:ident __mp_he __mp_ha => Millipede.Effect.answers_of_called
        (enc := fun __mp_x => Millipede.Data.toVal __mp_x) __mp_hv $e __mp_he __mp_ha $ys* rfl⟩)
    else pure event
  let proof ← `(fun ($ctx : Millipede.Core.Ctx) $binders* (__mp_w : Millipede.World) =>
    Millipede.Effect.triple_weaken (pre' := True) $generic (fun _ => by $atWidths:tactic)
      (fun $v:ident __mp_hv => $proved))
  return some (some (stmt, proof), generic)

/-- The `simp` arguments that show the arguments of the calls of effectful functions among
`callees` admitted, as the arguments of `info` are, with the discharger
`mp_admits_disch`. -/
def admitLemmas (info : FnDecl) (callees : List Name) :
    MetaM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) := do
  let env ← getEnv
  let sigs := (callees.eraseDups.filter fun c => (findFn? env c).any (·.effectful)).map (· ++ `sig)
  -- a value of a type that fits is admitted whatever computed it, before `Ty.admits` unfolds
  let fits ← `(Lean.Parser.Tactic.simpLemma| ↓ $(mkCIdent ``Millipede.Data.admits_of_fits):ident)
  let admitted ←
    `(Lean.Parser.Tactic.simpLemma| ↓ $(mkCIdent ``Millipede.Data.admits_of_admitted):ident)
  let slice ← `(Lean.Parser.Tactic.simpLemma| ↓ $(mkCIdent ``Millipede.Effect.admitsPassed_slice):ident)
  return #[fits, admitted, slice] ++ (← simpArgs (calleeLemmas ++ #[info.name ++ `sig,
    ``Millipede.Data.ty, ``Millipede.Core.Ty.admits, ``Millipede.Data.toVal_usize,
    ``Millipede.Data.toVal_u8, ``Millipede.Data.toVal_bool, ``Millipede.toNat_lt_u8,
    ``Millipede.toNat_le_u64, ``Millipede.Effect.lt_pow_bits] ++ sigs.toArray))

/-- `mp_admits_disch` discharges the side conditions of the lemmas that `admitLemmas` gives: an
arithmetic bound, a hypothesis `Data.Admitted` of a value an earlier call gave back, or the
equation of a Lean type's Core type with the literal type a signature holds. -/
macro "mp_admits_disch" : tactic =>
  `(tactic| first | omega | (with_reducible assumption) | mp_same_ty)

/-- Collect the closed arguments of `Millipede.Data.toVal` appearing in `e`. -/
partial def collectToValArgs (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let acc := if e.isAppOfArity ``Millipede.Data.toVal 3 then
      let arg := e.getArg! 2
      if !arg.hasLooseBVars && !arg.hasMVar then acc.push arg else acc
    else acc
  match e with
  | .app f a => collectToValArgs a (collectToValArgs f acc)
  | .lam _ t b _ => collectToValArgs b (collectToValArgs t acc)
  | .forallE _ t b _ => collectToValArgs b (collectToValArgs t acc)
  | .letE _ t v b _ => collectToValArgs b (collectToValArgs v (collectToValArgs t acc))
  | .mdata _ b => collectToValArgs b acc
  | .proj _ _ b => collectToValArgs b acc
  | _ => acc

/-- Find an argument `e` of an enum or `Result` type inside `Data.toVal e` in `ty` that is not
already a constructor, so `mp_split_admits` splits only values left unclosed by `Data.Fits`. -/
def findSplitTarget? (ty : Expr) : MetaM (Option Expr) := do
  let env ← getEnv
  for arg in collectToValArgs ty do
    let isCtor := match arg.getAppFn with
      | .const c _ => match env.find? c with
        | some (.ctorInfo _) => true
        | _ => false
      | _ => false
    if isCtor then continue
    let argTy ← whnf (← inferType arg)
    let .const indName _ := argTy.getAppFn | continue
    if indName == ``Bool then continue
    if let some (.inductInfo info) := env.find? indName then
      if info.numCtors > 1 then return some arg
  return none

/-- One step reducing or splitting an unclosed enum/`Result` `Data.toVal` in `goal`, or `none`
when no such subterm remains. -/
def splitAdmitsGoal? (goal : MVarId) : MetaM (Option (List MVarId)) :=
  goal.withContext do
    let ty ← instantiateMVars (← goal.getType)
    if let some arg ← findSplitTarget? ty then
      if let .fvar fv := arg then
        return some ((← goal.cases fv).toList.map (·.mvarId))
      let (fvs, g2) ← goal.generalize #[{ expr := arg, xName? := some `_mp_e, hName? := some `_mp_he }]
      return some ((← g2.cases fvs[0]!).toList.map (·.mvarId))
    let hasToVal := (ty.find? (·.isAppOfArity ``Millipede.Data.toVal 3)).isSome
    if ty.isAppOfArity ``And 2 && hasToVal then
      return some (← goal.applyConst ``And.intro)
    if ty.isForall && hasToVal then
      return some [(← goal.intro1P).2]
    return none

/-- Split any unreduced enum or `Result` values remaining in `Data.toVal` after `simp`, re-running
`simpStep` after each split. Returns immediately when `Data.admits_of_fits` already closed them. -/
partial def splitAdmitsLoop (simpStep : TSyntax `tactic) (fuel : Nat := 16) :
    Tactic.TacticM Unit := do
  if fuel == 0 then return
  let goals ← Tactic.getGoals
  let mut progress := false
  let mut nextGoals : List MVarId := []
  for goal in goals do
    if ← goal.isAssigned then continue
    if let some gs ← splitAdmitsGoal? goal then
      progress := true
      nextGoals := nextGoals ++ gs
    else
      nextGoals := nextGoals.concat goal
  Tactic.setGoals nextGoals
  if progress then
    Tactic.evalTactic (← `(tactic| all_goals (try $simpStep:tactic)))
    splitAdmitsLoop simpStep (fuel - 1)

/-- `mp_split_admits tac` repeatedly splits any enum or `Result` inside an unreduced
`Millipede.Data.toVal` and runs `tac` on the resulting subgoals. -/
elab "mp_split_admits " tac:tactic : tactic => splitAdmitsLoop tac

/-- What the fact about a call's result asks of the argument `y` of a parameter of type `ty`, at
the run's context `ctx`, so that the call's admission follows: a size is below `2^32`, and a value
that `Guard.Admits` reads as `Data.Admitted` is admitted. -/
def argCondition (ctx y : Ident) (ty : MTy) : TermElabM (Option Term) := do
  let target := match ty with
    | .ref _ target => target
    | ty => ty
  if target matches .scalar .usize then return some (← `($y < 2 ^ 32))
  let some _ := target.guardType? | return none
  let e ← elabType (← target.lean)
  let holds ← withReducibleAndInstances <| whnf (← mkAppM ``Millipede.Guard.Admits.holds
    #[← mkAppM ``Millipede.Core.Ctx.width #[← mkFreshExprMVar (mkConst ``Millipede.Core.Ctx)], ← mkFreshExprMVar e])
  unless holds.isAppOf ``Millipede.Data.Admitted do return none
  return some (← `(Millipede.Data.Admitted ($ctx).width $y))

/-- The hypotheses of the proof of an effectful function's specification about its calls of the
world, with the tactics that make them: for each effectful callee `g` among `callees`, the triple
`Effect.call_triple` of a call of `g` in the normal form, from the fact that the run's environment
meets `g.coreSpec`. The postcondition of a call that gives back a value of a type without
`Data.Fits`, such as a structure that holds a `usize`, also says that the value is
`Data.Admitted`, from `Effect.call_triple_admits`, so a later call may be passed it. Each triple
also gives a fact for `grind`, last, that a result of the call meets the triple's postcondition
where its precondition holds, which reads the hypothesis of `Spec.bind_ite` as `joinFacts`
does. -/
def effectHyps (info : FnDecl) (callees : List Name) :
    TermElabM (Array (TSyntax `tactic) × Array (TSyntax ``Lean.Parser.Tactic.simpLemma) ×
      Array Ident × Array (TSyntax ``Lean.Parser.Tactic.grindParam)) := do
  let env ← getEnv
  let mut setup := #[]
  let mut hyps := #[]
  let mut externs := #[]
  let mut facts := #[]
  for c in callees.eraseDups do
    let some g := findFn? env c | continue
    let ys := (Array.range g.params.length).map fun k => mkIdent (.mkSimple s!"__mp_y{k}")
    let fact (hyp : Ident) : TermElabM (TSyntax `tactic × TSyntax ``Lean.Parser.Tactic.grindParam) :=
      do
      let d := mkIdent (hyp.getId.appendAfter "_post")
      return (← `(tactic| have $d := fun $ys* __mp_w __mp_a __mp_hx __mp_hp =>
          Millipede.Triple.post_of_eq_some __mp_a ($hyp $ys* __mp_w) (fun _ => __mp_hp) __mp_hx),
        ← `(Lean.Parser.Tactic.grindParam| → ($d)))
    if g.extern?.isSome then
      -- an extern's call is read with the triple `mp extern` proved of it, `e.triple`, or else
      -- with `Effect.extern_triple`
      let hyp := mkIdent (.mkSimple s!"__mp_fx{hyps.size}")
      let ctx := mkIdent `__mp_ctx
      let triple ← if env.contains (c ++ `triple) then `($(mkCIdent (c ++ `triple)) $ctx)
        else match ← externTriple c g with
          | some (_, generic) => `(fun $(← externBinders g)* (__mp_w : Millipede.World) =>
              $generic)
          | none => continue
      setup := setup.push (← `(tactic| have $hyp:ident := $triple))
      hyps := hyps.push (← `(Lean.Parser.Tactic.simpLemma| $hyp:ident))
      externs := externs.push hyp
      facts := facts.push (← fact hyp)
      continue
    unless g.effectful && g.generic.isEmpty && g.hasEnsures do continue
    let hyp := mkIdent (.mkSimple s!"__mp_fx{hyps.size}")
    let binders ← (ys.zip g.params.toArray).mapM fun (y, (_, ty)) => do
      `(bracketedBinder| ($y : $(← ty.lean)))
    let vals ← ys.mapM fun y => `(Millipede.Data.toVal $y:ident)
    let finals := (finalsOf g.params).map (·.2)
    let tys ← (g.result :: finals).toArray.mapM (·.lean)
    let outTy ← tys.pop.foldrM (init := tys.back!) fun t acc => `($t × $acc)
    let b := mkIdent `__mp_b
    let outs ← tupleParts b finals.length
    let finalVals ← outs[1:].toArray.mapM fun t => `(Millipede.Data.toVal $t)
    let v := mkIdent `__mp_v
    let vOuts ← tupleParts (← `(($v).1)) finals.length
    let tuple ← if ys.isEmpty then `(()) else if ys.size == 1 then pure ys[0]!
      else `(($(ys[0]!), $(ys[1:].toArray),*))
    let preId := mkCIdent (c ++ `Pre)
    let pre : Term ← if ys.isEmpty then pure preId else `($preId $ys*)
    let ctx := mkIdent `__mp_ctx
    let meets := mkIdent `__mp_meets
    -- what the call gives back of a type that does not fit at every width is admitted, which a
    -- later call that is passed it needs
    let admitted ← ((g.result :: finals).toArray.zip vOuts).filterM fun (ty, _) => do
      if ty matches .final .. | .unit then return false
      let e ← elabType (← ty.lean)
      return (← try some <$> synthInstance (← mkAppM ``Millipede.Data.Fits #[e])
        catch _ => pure none).isNone
    let admittedProps ← admitted.mapM fun (_, t) => `(Millipede.Data.Admitted ($ctx).width $t)
    let post ← `(∃ __mp_ev, ($v).2 = __mp_w ++ __mp_ev ∧
        $(mkCIdent (c ++ `Post)) $ys* $vOuts* __mp_w __mp_ev ($ctx).width)
    let post ← if admittedProps.isEmpty then pure post else
      `($post ∧ $(← admittedProps.pop.foldrM (init := admittedProps.back!) fun p acc => `($p ∧ $acc)))
    let stmt ← `(∀ $binders* (__mp_w : Millipede.World), Std.WP.Triple
      (Millipede.Effect.call $ctx (Millipede.Core.Callee.fn $(quote g.sym)) $(mkCIdent (c ++ `sig))
        [$vals,*] __mp_w (fun ($b : $outTy) => (Millipede.Data.toVal $(outs[0]!), [$finalVals,*])))
      ($pre ∧ Millipede.Core.Sig.admitsArgs $(mkCIdent (c ++ `sig)) ($ctx).width [$vals,*] = true)
      (fun $v => $post) Lean.Order.bot)
    let specs := mkCIdent (info.name ++ `specs)
    let exactTac ← `(tactic| (intro __a __b __h; first
      | exact Subsingleton.elim __a __b
      | (simp only [Prod.mk.injEq, List.cons.injEq, and_true, true_and, Millipede.Data.toVal_u64,
          Millipede.Data.toVal_u8, Millipede.Data.toVal_bool, Millipede.Data.toVal_usize] at __h
         grind [UInt64.toNat_inj, UInt8.toNat_inj])
      | (simp only [Prod.mk.injEq, List.cons.injEq, and_true, Millipede.Data.toVal_inj] at __h
         simp_all [Prod.ext_iff])))
    let holds ← `($meets $(quote g.sym) $(mkCIdent (c ++ `coreSpec)) (by simp [$specs:ident]))
    let proof ← if admitted.isEmpty then
        `(Millipede.Effect.call_triple (vals := fun _ => _) $holds (by skip; $exactTac:tactic)
          $tuple __mp_w)
      else
        -- the fit of what the call gives back, read from the callee's signature, one value at a
        -- time, each at the Core type of its Lean type
        let sigLemmas ← simpArgs (admittedLemmas.push (c ++ `sig))
        `(Millipede.Effect.triple_weaken (Millipede.Effect.call_triple_admits (vals := fun _ => _)
          $holds (by skip; $exactTac:tactic) $tuple __mp_w) id (fun _ __mp_hv => by
            refine ⟨?_, ?_⟩
            · exact __mp_hv.1
            have __mp_fits := __mp_hv.2
            simp only [$sigLemmas,*] at __mp_fits
            mp_split_hyps
            repeat' apply And.intro
            all_goals (refine Millipede.Data.admitted_of_same ?_ (by assumption); mp_same_ty)))
    setup := setup.push (← `(tactic| have $hyp:ident : $stmt := fun $ys* __mp_w => $proof))
    hyps := hyps.push (← `(Lean.Parser.Tactic.simpLemma| $hyp:ident))
    externs := externs.push hyp
    -- the fact that a result of the call meets its postcondition asks of the arguments what
    -- `grind` can show after a join, which the call's admission follows from
    let conds ← (ys.zip g.params.toArray).filterMapM fun (y, (_, ty)) => argCondition ctx y ty
    let condTy ← if conds.isEmpty then `(True)
      else conds.pop.foldrM (init := conds.back!) fun p acc => `($p ∧ $acc)
    let call ← `(Millipede.Effect.call $ctx (Millipede.Core.Callee.fn $(quote g.sym))
      $(mkCIdent (c ++ `sig)) [$vals,*] __mp_w (fun ($b : $outTy) =>
        (Millipede.Data.toVal $(outs[0]!), [$finalVals,*])))
    let factStmt ← `(∀ $binders* (__mp_w : Millipede.World) ($v : $outTy × Millipede.World),
      $call = some $v → $pre → $condTy → $post)
    let admitArgs ← admitLemmas info callees
    let d := mkIdent (hyp.getId.appendAfter "_post")
    let (old, param) ← fact hyp
    let admitTac ← `(tactic| (
      mp_split_hyps
      try simp (disch := mp_admits_disch) only [$admitArgs,*]
      repeat' apply And.intro
      all_goals first | trivial | (with_reducible assumption) |
        (apply Millipede.Effect.lt_pow_bits; assumption)))
    let new ← `(tactic| have $d : $factStmt := by
      intro $ys* __mp_w $v __mp_hx __mp_hp __mp_ha
      refine Millipede.Triple.post_of_eq_some $v ($hyp $ys* __mp_w) (fun _ => ⟨__mp_hp, ?_⟩)
        __mp_hx
      $admitTac:tactic)
    facts := facts.push (← `(tactic| first | $new:tactic | $old:tactic), param)
  return (setup ++ facts.map (·.1), hyps, externs, facts.map (·.2))

/-- What `grind` needs to read the hypothesis `x = some r` that `Spec.bind_ite` gives about the
result `r` of an `if` `x`: the checked operations of `f`'s body, unfolded, and for each callee `g`
of `callees` with a specification, a local fact that `g`'s result meets `g.Post`, which `grind`
uses forward from an equation `g … = some _`. The facts cite only `g.spec` and `g.pre_of_isSome`. -/
def joinFacts (info : FnDecl) (callees : List Name) :
    TermElabM (Array (TSyntax `tactic) × Array (TSyntax ``Lean.Parser.Tactic.grindParam)) := do
  let env ← getEnv
  let used := ((env.find? (hiddenName env info.name)).bind (·.value?)).map (·.getUsedConstants)
  -- `grind` unfolds a reducible operation by itself and refuses it as a parameter
  let ops ← (used.getD #[]).filterM fun n =>
    return (`Millipede.Op).isPrefixOf n && (← getReducibilityStatus n) != .reducible
  let mut params ← (ops.push ``Option.bind_eq_some_iff).mapM fun n =>
    `(Lean.Parser.Tactic.grindParam| $(mkCIdent n):ident)
  let mut haves := #[]
  for c in callees.eraseDups do
    unless env.contains (c ++ `spec) && env.contains (c ++ `pre_of_isSome) &&
      (findFn? env c).any (·.generic.isEmpty) do continue
    let xs := ((findFn? env c).map (·.params.toArray)).getD #[] |>.mapIdx fun i _ =>
      mkIdent (.mkSimple s!"__mp_x{i}")
    let app (n : Name) : TermElabM Term :=
      if xs.isEmpty then pure (mkCIdent (c ++ n)) else `($(mkCIdent (c ++ n)) $xs*)
    let (spec, pre) := (← app `spec, ← app `pre_of_isSome)
    let h := mkIdent (.mkSimple s!"__mp_post{haves.size}")
    haves := haves.push (← `(tactic| have $h := fun $xs* __mp_a =>
      Millipede.Triple.post_of_eq_some __mp_a $spec $pre))
    params := params.push (← `(Lean.Parser.Tactic.grindParam| → ($h)))
  return (haves, params)

/-- The arguments of the hypothesis `h`, when it says that arguments fit a signature,
`sig.admitsArgs width [Data.toVal x, …] = true`: the signature, the width and each argument `x`. -/
def admitsArgs? (h : Expr) : Option (Expr × Expr × List Expr) := do
  let some (_, lhs, rhs) := h.eq? | none
  guard (rhs.isConstOf ``Bool.true)
  let (``Millipede.Core.Sig.admitsArgs, #[sig, width, vals]) := lhs.getAppFnArgs | none
  let rec elems : Expr → Option (List Expr)
    | .app (.app (.app (.const ``List.cons _) _) v) rest => do
      let x ← match v.getAppFnArgs with
        | (``Millipede.Data.toVal, #[_, _, x]) => some x
        | _ => none
      return x :: (← elems rest)
    | .app (.const ``List.nil _) _ => some []
    | _ => none
  return (sig, width, ← elems vals)

/-- `mp_admitted_args` adds the hypothesis `mp_admitted`, that each argument of an effectful
function whose type `Guard.Admits` reads as `Data.Admitted` is admitted at the run's width, read
from the hypothesis that the arguments fit the function's signature. A join or a loop that calls
the world carries that fact, so the arguments it passes on unchanged meet it. -/
elab "mp_admitted_args" : tactic => Tactic.withMainContext do
  let some (h, sig, width, xs) ← (← getLCtx).findDeclM? fun d => do
      if d.isImplementationDetail then return none
      return (admitsArgs? (← instantiateMVars d.type)).map fun (s, w, xs) => (d, s, w, xs)
    | return
  let some sigName := sig.constName? | return
  -- the arguments that a join or a loop would carry as `Data.Admitted`
  let facts ← xs.filterMapM fun x => do
    -- a slice is admitted element by element, which no fact names
    if (← whnfR (← inferType x)).isAppOf `Millipede.Slice then return none
    let fact ← mkAppM ``Millipede.Data.Admitted #[width, x]
    let holds ← withReducibleAndInstances <|
      whnf (← mkAppM ``Millipede.Guard.Admits.holds #[width, x])
    return if holds.isAppOf ``Millipede.Data.Admitted then some fact else none
  if facts.isEmpty then return
  let conj := facts.dropLast.foldr mkAnd facts.getLast!
  let proof ← mkFreshExprMVar conj
  -- the hypothesis read with the signature's parameter types, then each fact from its conjunct
  let (_, g) ← (← proof.mvarId!.assert `__mp_args h.type h.toExpr).intro1P
  let lemmas ← simpArgs (#[``Millipede.Core.Sig.admitsArgs, ``Millipede.Core.admitsArgList,
    ``Millipede.Core.Ty.admitsPassed, ``Bool.and_eq_true, sigName])
  let args := mkIdent `__mp_args
  let left ← try Term.withoutErrToSorry <| Tactic.run g <| withReader ({ · with recover := false }) do
    Tactic.evalTactic (← `(tactic| simp only [$lemmas,*] at $args:ident))
    Tactic.evalTactic (← `(tactic| mp_split_hyps))
    Tactic.evalTactic (← `(tactic| repeat' apply And.intro))
    Tactic.evalTactic (← `(tactic|
      all_goals (refine Millipede.Data.admitted_of_same ?_ (by assumption); mp_same_ty)))
    catch _ => return
  unless left.isEmpty do return
  let (_, main) ← (← (← Tactic.getMainGoal).assert `mp_admitted conj proof).intro1P
  Tactic.replaceMainGoal [main]

/-- Whether a hypothesis is a fact about the result of a join, `x = some r`, which `Spec.bind_ite`
and `Guard.bindJoin_world_tracks` give. -/
def isJoinFact (ty : Expr) : Bool :=
  match ty.eq? with
  | some (_, _, rhs) => rhs.isAppOfArity ``Option.some 2
  | none => false

/-- `mp_simp_facts [names]` rewrites the goal and every hypothesis but the facts about the results
of joins with the lemmas and definitions `names`, and regroups appends to the right, as
`simp only [↓ List.append_assoc, names] at *` would. A goal after the `n`-th join of a body holds
`n` such facts, which `grind` reads as they are, so rewriting them in every goal would cost time
cubic in the number of joins. The world after the `n`-th join appends `n` lists, and regrouping
them from the outside in takes `n` rewrites, where regrouping them from the inside out, as
`List.append_assoc` does by default, takes `n²`. -/
elab "mp_simp_facts " "[" names:ident,* "]" : tactic => do
  let goal ← Tactic.getMainGoal
  let mut thms : SimpTheorems ← ({} : SimpTheorems).addConst ``List.append_assoc (post := false)
  for n in names.getElems do
    let name ← realizeGlobalConstNoOverload n
    thms ← if (← isProp (← getConstInfo name).type) then thms.addConst name
      else thms.addDeclToUnfold name
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let fvars ← goal.withContext do
    (← getLCtx).foldlM (init := #[]) fun acc decl => do
      if decl.isImplementationDetail || !(← isProp decl.type) ||
          isJoinFact (← instantiateMVars decl.type) then return acc
      return acc.push decl.fvarId
  match ← simpGoal goal ctx (fvarIdsToSimp := fvars) with
  | (none, _) => Tactic.replaceMainGoal []
  | (some (_, goal), _) => Tactic.replaceMainGoal [goal]

/-- `mp_first_error tac` runs `tac` without error recovery, so that `all_goals` and `<;>` in it stop
at the first goal that fails, with its error, rather than trying the remaining goals. -/
elab "mp_first_error " tac:tactic : tactic =>
  withReader ({ · with recover := false }) (Lean.Elab.Tactic.evalTactic tac)

/-- Add `structName` and all parent structures from `extends` to `acc`. -/
partial def addStructParents (env : Environment) (structName : Name)
    (acc : Array Name) : Array Name :=
  let acc := if acc.contains structName then acc else acc.push structName
  match getStructureInfo? env structName with
  | some info =>
    info.parentInfo.foldl (init := acc) fun a p => addStructParents env p.structName a
  | none => acc

/-- The Lean structure declarations reachable inside `ty`, collected for `grind`'s extensionality
when an `atomic` function lends a field of an exclusive parameter. -/
partial def collectStructDecls (env : Environment) (ty : MTy)
    (acc : Array Name := #[]) : Array Name :=
  match ty with
  | .ref _ target => collectStructDecls env target acc
  | .arr elem _ | .slice _ elem => collectStructDecls env elem acc
  | .result a b | .pair a b => collectStructDecls env b (collectStructDecls env a acc)
  | .struct head fields =>
    let acc := addStructParents env head.decl acc
    fields.foldl (init := acc) fun a (_, fty) => collectStructDecls env fty a
  | .enum _ ctors =>
    ctors.foldl (init := acc) fun a (_, payload?) =>
      match payload? with
      | some pty => collectStructDecls env pty a
      | none => a
  | .unit | .scalar _ | .param _ _ | .window _ | .final _ _ => acc

/-- The `grind` parameters for structure extensionality on the exclusive parameters of an
`atomic` function. -/
def atomicStructParams (env : Environment) (params : List (Name × MTy)) :
    TermElabM (Array (TSyntax ``Lean.Parser.Tactic.grindParam)) := do
  let names := params.foldl (init := #[]) fun acc (_, ty) => match ty with
    | .ref true _ => collectStructDecls env ty acc
    | _ => acc
  names.mapM fun n => `(Lean.Parser.Tactic.grindParam| $(mkCIdent n):ident)

/-- The tactic that `mp def` tries on a specification, stated of the definition that holds the
body: `decide` for a function without parameters, else `vcgen` with the invariant `True` for each
of the `loops` loops, or with `invariants?` when it is given, then `grind` with the contracts of the function and of its `callees`. `vcgen`
reads each `if` followed by more statements with `Spec.bind_ite`, so the conditions grow linearly
with the number of `if`s in sequence, and `grind` gets `joinFacts` and the facts of `effectHyps`.
The tactic stops at the first condition that `grind` cannot prove. `grind` leaves its proofs in
place rather than in auxiliary theorems, whose statements would name the callees of an `if`'s
result, which `checkSealed` refuses. A loop that carries the world carries it first. -/
def autoTactic (info : FnDecl) (loops : List Bool) (callees : List Name)
    (invariants? : Option (Array Term) := none) : TermElabM (TSyntax `tactic) := do
  let f := mkCIdent (hiddenName (← getEnv) info.name)
  let pre := mkCIdent (info.name ++ `Pre)
  let post := mkCIdent (info.name ++ `Post)
  let env ← getEnv
  -- an extern with a contract has a postcondition and no precondition
  let contracts := callees.eraseDups.flatMap fun c =>
    ([c ++ `Pre, c ++ `Post].filter env.contains).map mkCIdent
  let contracts := contracts.toArray
  let lemmas : Array (TSyntax ``Lean.Parser.Tactic.grindParam) ← (#[pre, post] ++ contracts ++
      #[mkCIdent ``Millipede.Range.bounds_of_split, mkCIdent ``Millipede.length_range_usize,
        mkCIdent ``Millipede.sizeMax, mkCIdent ``Millipede.Effect.pow_bits_ge,
        mkCIdent ``Millipede.toNat_le_u64]).mapM fun i =>
    `(Lean.Parser.Tactic.grindParam| $i:ident)
  -- a loop that carries the world keeps it an extension of the world before the call, and the
  -- values it carries admitted
  let width ← `($(mkIdent `__mp_ctx).width)
  let invTerms ← invariants?.getDM <| loops.toArray.mapM fun
    | false => `(fun _ _ _ => True)
    | true => `(fun _ _ __mp_s => (∃ __mp_ev, __mp_s.2.1 = $(mkIdent `__mp_world) ++ __mp_ev) ∧
        Millipede.Guard.Tracks.holds $width __mp_s.2)
  let invs ← invTerms.mapM fun t => `(Lean.Parser.Tactic.invariantDotAlt| · $t:term)
  -- an effectful function's calls of the world are read with their triples
  let (fxSetup, fxHyps, fxIds, fxFacts) ← if info.effectful then effectHyps info callees
    else pure (#[], #[], #[], #[])
  let assoc := mkCIdent ``List.append_assoc
  let appendNil := mkCIdent ``List.append_nil
  let lemmas := lemmas ++ #[← `(Lean.Parser.Tactic.grindParam| $assoc:ident),
    ← `(Lean.Parser.Tactic.grindParam| $appendNil:ident)]
  -- a statement after an `if` is verified once, from the `if`'s result, rather than once in each
  -- branch; what follows a join that gives back the world is read with
  -- `Guard.bindJoin_world_tracks`, so that it holds the world as the world before the join
  -- followed by events and the values the join gives back admitted, and a loop with a clause
  -- carries their admission beside its invariant
  let (joinW, loopW) := (mkIdent `__mp_joinW, mkIdent `__mp_loopW)
  let carry := #[← `(tactic| have $joinW := @Millipede.Guard.bindJoin_world_tracks _ $width),
    ← `(tactic| have $loopW := @Millipede.Guard.runWith_tracks _ $width)]
  let mut vcArgs := fxHyps.push (← `(Lean.Parser.Tactic.simpLemma| Millipede.Spec.bind_ite))
  if info.effectful then
    let erase ← `(Lean.Parser.Tactic.simpErase| -$(mkCIdent ``Millipede.Loop.runWith_spec):ident)
    vcArgs := vcArgs ++ #[← `(Lean.Parser.Tactic.simpLemma| $joinW:ident),
      ← `(Lean.Parser.Tactic.simpLemma| $loopW:ident), ⟨erase.raw⟩]
  let (haves, joinParams) ← joinFacts info callees
  let extStructs ← if info.atomic then atomicStructParams env info.params else pure #[]
  let lemmas := lemmas ++ joinParams ++ fxFacts ++ extStructs
  -- each statement of a straight run, such as a serialiser's run of writes, adds a generation to
  -- the terms that `grind` instantiates, so a run of a dozen needs more than the default eight;
  -- a failure reports the goal left without `grind`'s diagnostics, whose terms can run to
  -- megabytes that take a minute to print
  let grind ← `(tactic| grind (abstractProof := false) (gen := 32) (verbose := false) [$lemmas,*])
  let vc ← if invTerms.isEmpty then
      `(tactic| vcgen [$f:ident, $pre:ident, $post:ident, $vcArgs,*])
    else
      `(tactic| vcgen [$f:ident, $pre:ident, $post:ident, $vcArgs,*] invariants $invs*)
  if info.effectful then
    let worldArgs ← simpArgs worldLemmas
    -- the postconditions of effectful callees are read in the facts, where a clause over the
    -- `err` of a `Result Unit _` loses its quantifier, which `grind` would not instantiate
    let calleePosts := (callees.eraseDups.filter fun c =>
      (findFn? env c).any (·.effectful) && env.contains (c ++ `Post)).map fun c => mkCIdent (c ++ `Post)
    let errIds := #[``forall_const, ``Millipede.Result.err.injEq, ``forall_eq', ``forall_eq].map
      mkCIdent
    let worldIds := worldLemmas.map mkCIdent ++ calleePosts.toArray ++ errIds
    let admitArgs ← admitLemmas info callees
    let ctx := mkIdent `__mp_ctx
    -- the hypothesis that the arguments are admitted is read before `vcgen`, and afterwards only
    -- the goals are, so that the calls in the hypotheses of `Spec.bind_ite` keep the arguments that
    -- the facts of `effectHyps` name
    let tacs := #[← `(tactic| intro $ctx $(mkIdent `__mp_meets) $(mkIdent `__mp_world)),
        ← `(tactic| intros), ← `(tactic| mp_admitted_args),
        ← `(tactic| (try simp (disch := mp_admits_disch) only [$admitArgs,*] at *))] ++
      fxSetup ++ haves ++ carry ++
      -- the goals `vcgen` leaves no longer need the triples, which would slow `grind` down
      #[← `(tactic| $vc:tactic)] ++
      -- `vcgen` may meet a loop more than once, on each path to it, and its copies take the
      -- invariant of the loops given
      (← invTerms.toList.reverse.mapM fun t => `(tactic| all_goals (try exact $t:term))).toArray ++
      #[← `(tactic| all_goals ((try clear $fxIds* $joinW $loopW $(mkIdent `__mp_meets)) <;> mp_split_hyps <;>
          (try mp_simp_facts [$post:ident, Millipede.Guard.Tracks.holds,
            Millipede.Guard.Admits.holds, $worldIds,*]) <;> (try subst_vars) <;>
          (try mp_simp_facts [$errIds,*]) <;>
          (try simp only [↓ List.append_assoc, $worldArgs,*]) <;> (try monitor_step) <;>
          (try simp (disch := mp_admits_disch) only [$admitArgs,*]) <;> $grind:tactic))]
    return ← `(tactic| mp_first_error ($tacs;*))
  let tacs := haves.push (← `(tactic| ($vc <;> $grind:tactic)))
  `(tactic| (intros; first
      | (simp only [$f:ident, $pre:ident, $post:ident]; decide)
      | mp_first_error ($tacs;*)))

/-- Run `x` with the scoped instances of `Std.WP` active, which make `Prop` the assertion lattice
of triples, as `open Std.WP` would. -/
def withStdWP {α : Type} (x : CommandElabM α) : CommandElabM α := do
  pushScope
  activateScoped `Std.WP
  try x finally popScope

/-- Add the theorem `name` of type `ty` with the proof `value`, which `checkSealed` checks, and
record it as a contract theorem of its function unless `record` is false. Constants that the
proof made since `env` stay private. On refusal, return why and restore `env`. -/
def addProof (name : Name) (ty value : Expr) (env : Environment) (record := true) :
    TermElabM (Option MessageData) := do
  let value ← keepNewConstantsPrivate env value
  if let some why ← checkSealed name.getPrefix ty value then
    setEnv env
    return some m!"`{name}` is refused: {why}"
  addDecl <| .thmDecl { name, levelParams := [], type := ty, value := ← withStandardAxioms value }
  if record then
    enableRealizationsForConst name
    modifyEnv (recordContract · name name.getPrefix)
  return none

/-- `set_option mp.proofHeartbeats n` bounds each proof that `mp def` and `mp prove` attempt to
`n` thousand heartbeats; a proof that runs out leaves its theorem unproved. -/
register_option mp.proofHeartbeats : Nat := {
  defValue := 400000
  descr := "the heartbeats, in thousands, of each proof that `mp def` attempts"
}

/-- Run a tactic on a statement and add the theorem `name` of the function `f` when it proves it,
where `name` is `f.spec`, `f.safe` or another theorem of `f`. The tactic proves `goal?` when it is
given, a statement that equals `stmt` by unfolding `f`. On failure, return the errors or the goals
left as a message and add nothing. The lemmas that the tactic realizes stay private to the module
either way, and the proof is refused when it relies on the body of another function of the
module. -/
def tryProve (name : Name) (stmt : TermElabM Expr) (tac : TSyntax `tactic)
    (goal? : Option (TermElabM Expr) := none) (record := true) :
    CommandElabM (Option MessageData) := withStdWP <| liftTermElabM <| withCurrHeartbeats <|
    -- the tactic's own bound is below, and what follows it, such as the checks of the proof, has
    -- as much again
    withTheReader Core.Context (fun c =>
      { c with maxHeartbeats := 2 * mp.proofHeartbeats.get c.options * 1000 }) do
  if (← getEnv).contains name then
    return some m!"`{name}` is refused: a declaration that `mp` did not make has its name, which \
      is reserved for a contract theorem of `{name.getPrefix}`"
  let ty ← stmt
  let goal ← mkFreshExprMVar (← goal?.getD (pure ty))
  let env ← getEnv
  let before ← Core.getMessageLog
  Core.resetMessageLog
  -- each attempt has its own bound on heartbeats, and running out of them leaves the theorem
  -- unproved rather than failing the command
  let budget := mp.proofHeartbeats.get (← getOptions)
  let attempt := withCurrHeartbeats <|
    withTheReader Core.Context (fun c => { c with maxHeartbeats := budget * 1000 }) <|
      Tactic.run goal.mvarId! (Tactic.evalTactic tac)
  let result ← tryCatchRuntimeEx (Except.ok <$> attempt) fun ex =>
    pure (Except.error ex.toMessageData)
  let remaining ← match result with
    | .ok remaining => pure remaining
    | .error msg =>
      Core.setMessageLog before
      setEnv env
      return some m!"`{name}` is not proved: {msg}"
  let remaining ← remaining.filterM fun g => return !(← g.isAssigned)
  let logged ← Core.getMessageLog
  Core.setMessageLog before
  let value ← instantiateMVars goal
  let failure? ← if logged.hasErrors then
      let errs := logged.toList.filter (·.severity == .error) |>.map (·.data)
      pure (some m!"`{name}` is not proved:\n{MessageData.joinSep errs "\n"}")
    else if !remaining.isEmpty then
      let goals ← remaining.mapM fun g => do pure m!"{← Meta.ppGoal g}"
      pure (some m!"`{name}` is not proved; goals left:\n{MessageData.joinSep goals "\n\n"}")
    else if value.hasSyntheticSorry || value.hasMVar then
      pure (some m!"`{name}` is not proved")
    else pure none
  if let some msg := failure? then
    setEnv env
    return some msg
  addProof name ty value env record

/-- Add the theorem `name` of a function with the proof term that `proof` builds of `stmt`, as
`tryProve` adds one that a tactic proves, and return why it is refused, if it is. -/
def proveByTerm (name : Name) (stmt : Expr) (proof : TermElabM Expr) :
    CommandElabM (Option MessageData) := liftTermElabM do
  if (← getEnv).contains name then
    return some m!"`{name}` is refused: a declaration that `mp` did not make has its name, which \
      is reserved for a contract theorem of `{name.getPrefix}`"
  addProof name stmt (← proof) (← getEnv)

/-- Whether `mp def` or `mp prove` has made the contract theorem `name`. A theorem of the same name
made any other way does not count. -/
def hasTheorem (name : Name) : CommandElabM Bool := return (contractFn? (← getEnv) name).isSome

/-- Whether a type holds an enum, a `Result`, or a generic type parameter anywhere inside it. -/
partial def hasEnumOrResult : MTy → Bool
  | .enum .. | .result .. | .param .. => true
  | .ref _ t | .arr t _ => hasEnumOrResult t
  | .pair a b => hasEnumOrResult a || hasEnumOrResult b
  | .struct _ fields => fields.any fun (_, t) => hasEnumOrResult t
  | _ => false

/-- The tactic that proves that the arguments `ys` of a call of `callee` fit its Core types, from
`this`, which says that they meet its precondition: a size among them fits because the precondition
or the invariant of a value that holds it bounds it. `inst` holds the lemmas that instantiate a
generic callee's types. -/
def admitsTactic (callee : FnDecl) (ys : Array Ident)
    (inst : Array (TSyntax ``Lean.Parser.Tactic.simpLemma))
    (callArgs? : Option (Array MArg) := none) : CommandElabM (TSyntax `tactic) := do
  let calleePre := mkCIdent (callee.name ++ `Pre)
  let tys : List MTy := match callArgs? with
    | some args => callee.params.map fun (p : Name × MTy) => MTy.instArgs args p.2
    | none => callee.params.map fun (p : Name × MTy) => p.2
  unless tys.any hasEnumOrResult do
    let _ := ys
    return ← `(tactic|
      (simp [$(mkCIdent (callee.name ++ `coreSpec)):ident, $(mkCIdent (callee.name ++ `sig)):ident,
        Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
        Millipede.Core.Ty.admitsPassed, Millipede.Core.Ty.admits, Millipede.Core.TyList.admitsAll,
        Millipede.Core.TyList.admitsAt, Millipede.Core.TyList.ofList, Millipede.Core.Scalar.size,
        List.length_map, Vector.length_toList, List.all_map, List.all_eq_true, Millipede.toNat_lt_u64,
        Millipede.toNat_lt_u8, Millipede.Data.ty, $inst,*]
        <;> grind [Millipede.Effect.lt_pow_bits, Millipede.Core.Ty.isByRef, $calleePre:ident]))
  let _ := ys
  let fits ← `(Lean.Parser.Tactic.simpLemma| ↓ $(mkCIdent ``Millipede.Data.admits_of_fits):ident)
  let admitted ←
    `(Lean.Parser.Tactic.simpLemma| ↓ $(mkCIdent ``Millipede.Data.admits_of_admitted):ident)
  let slice ← `(Lean.Parser.Tactic.simpLemma| ↓ $(mkCIdent ``Millipede.Effect.admitsPassed_slice):ident)
  let simpStep ← `(tactic|
    simp (disch := mp_admits_disch) [
      $fits, $admitted, $slice,
      $(mkCIdent (callee.name ++ `coreSpec)):ident, $(mkCIdent (callee.name ++ `sig)):ident,
      Millipede.Core.Sig.admitsArgs, Millipede.Core.admitsArgList,
      Millipede.Core.Ty.admitsPassed, Millipede.Core.Ty.admits, Millipede.Core.TyList.admitsAll,
      Millipede.Core.TyList.admitsAt, Millipede.Core.TyList.ofList, Millipede.Core.Scalar.size,
      List.length_map, Vector.length_toList, List.all_map, List.all_eq_true,
      Bool.and_eq_true, Bool.and_true, Bool.true_and, decide_eq_true_eq,
      Millipede.toNat_lt_u64, Millipede.toNat_lt_u8, Millipede.toNat_le_u64,
      Millipede.Data.ty, $inst,*])
  `(tactic|
    ((try $simpStep:tactic);
      mp_split_admits (try $simpStep:tactic);
      all_goals grind [Millipede.Effect.lt_pow_bits, Millipede.Core.Ty.isByRef, $calleePre:ident]))

/-- The private theorem of the current module that arguments of the function `callee` that meet
its precondition fit its signature, `∀ width ys, g.Pre ys → g.sig.admitsArgs width (vals ys)`,
proved by `admitsTactic` the first time a proof of the module needs it, so that the proofs of every
caller in the module cite it rather than prove it again at each call. It mentions only the
callee's precondition and signature, so `checkSealed` checks it with the bodies of every function
of the module sealed. A generic callee, whose signature an instance's arguments fill in, has none,
and neither has a callee whose theorem fails, whose callers prove the fit at the call. -/
def calleeAdmits? (callee : FnDecl) : CommandElabM (Option Name) := do
  unless callee.generic.isEmpty && !callee.effectful do return none
  let name := mkPrivateName (← getEnv) (callee.name ++ `admits_mp)
  if ((← getEnv).setExporting false).contains name then return some name
  let ys := (Array.range callee.params.length).map fun k => mkIdent (.mkSimple s!"__mp_y{k}")
  let tac ← `(tactic| (intro __mp_width $ys* this; $(← admitsTactic callee ys #[]):tactic))
  let stmt := withParamsOf callee <| withParamVars callee.params fun xs =>
    withLocalDeclD `width (Lean.mkConst ``Millipede.Core.Width) fun width => do
      let fits ← mkEq (mkApp3 (Lean.mkConst ``Millipede.Core.Sig.admitsArgs)
        (Lean.mkConst (callee.name ++ `sig)) width (← valsExpr xs)) (toExpr true)
      mkForallFVars (#[width] ++ xs)
        (← mkImp (← appExpr (Lean.mkConst (callee.name ++ `Pre)) xs) fits)
  -- the theorem's name is no function's, so `checkSealed` seals the body of every function
  return if (← tryProve name stmt tac (record := false)).isNone then some name else none

/-- The tactic step that proves `hyp : g.Agrees (setting.env "g")` for a callee `g` of `f` in the
proof of `f.safe` or `f.contract`, from the hypothesis that the environment meets `g`'s spec,
`g.coreSpec`. Where the normal form `g` gives a result, `g.pre_of_isSome` says that `g`'s
precondition held, so the spec says that the environment's meaning gives a result, which
`g.coreSpec`'s postcondition says is the normal form's. The spec applies to arguments that fit
`g`'s Core types, and a size among them fits because `g`'s precondition or the invariant of a value
that holds it bounds it. Nothing of `g`'s body is read. For a call of an instance of a generic `g`,
the agreement and the spec are `g`'s at the instance's arguments, under the instance's symbol. -/
def calleeAgreement (info callee : FnDecl) (call? : Option InstanceCall) (hyp : Ident) :
    CommandElabM (TSyntax `tactic) := do
  let ys := (Array.range callee.params.length).map fun k => mkIdent (.mkSimple s!"__mp_y{k}")
  let vals ← ys.mapM fun y => `(Millipede.Data.toVal $y:ident)
  let named ← liftTermElabM <| match call? with
    | some call => instanceNamedArgs callee call
    | none => pure #[]
  let sym := match call? with
    | some call => call.request.symbol
    | none => callee.sym
  let agrees := appNamed (mkCIdent (callee.name ++ `Agrees)) named
  let coreSpecId := mkCIdent (callee.name ++ `coreSpec)
  let coreSpec := appNamed coreSpecId named
  let specs := mkCIdent (info.name ++ `specs)
  let preOfSome ← appIdents (mkCIdent (callee.name ++ `pre_of_isSome)) ys
  let held ← (ys.map (fun y => (⟨y.raw⟩ : Term))).foldrM (fun y acc => `(⟨$y, $acc⟩))
    (← `(⟨rfl, $preOfSome __mp_some⟩))
  -- the fit of the arguments, from the module's theorem of the callee when it has one
  let admits ← match ← (if call?.isSome then pure none else calleeAdmits? callee) with
    | some lemma => `(tactic| exact $(mkCIdent lemma) _ $ys* this)
    | none =>
      let inst ← liftTermElabM <| simpArgs instLemmas
      admitsTactic callee ys inst (call?.map (·.args.toArray))
  let agree ← if callee.hasEnsures then `(__mp_ens.1) else `(__mp_ens)
  let agree ← if ys.isEmpty then `($agree rfl __mp_res __mp_hres)
    else `($agree $ys* rfl __mp_res __mp_hres)
  `(tactic| have $hyp:ident : $agrees (setting.env $(quote sym)) := by
      intro $ys* __mp_w __mp_some
      obtain ⟨__mp_res, __mp_hres⟩ := Option.isSome_iff_exists.mp __mp_some
      obtain ⟨__mp_r, __mp_hr, -, __mp_ens⟩ := setting.meets $(quote sym) $coreSpec
        (by simp [$specs:ident]) [$vals,*] __mp_w
        (by have := $preOfSome __mp_some
            $admits:tactic)
        (by dsimp only [$coreSpecId:ident]; exact $held)
      dsimp only [$coreSpecId:ident] at __mp_ens
      rw [__mp_hr, __mp_hres, Option.map_some]
      exact congrArg some $agree)

/-- What a proof by `bridgeTactic` proves: `f.safe` from the normal form's specification `f.spec`,
`f.safe` from a triple that says only that the normal form gives a result, proved by the tactic
given, or `f.contract`. -/
inductive BridgeGoal where
  /-- `f.safe` from `f.spec` -/
  | safeBySpec
  /-- `f.safe` from a triple without a postcondition, proved by the tactic -/
  | safeByTriple (tac : TSyntax `tactic)
  /-- `f.contract` -/
  | contract

/-- The tactic that proves `f.safe` or `f.contract` of a function with a normal form from the
normal form's specification and `f.denote_eq`. The precondition gives the arguments as encodings
of Lean values, the specification gives the normal form's result, and `f.denote_eq`, applied to the
callees' agreements that `calleeAgreement` proves from their specs, says that the Core meaning
gives the same. The postcondition of `f.contract` says that the result is the normal form's,
which `f.denote_eq` gives for all arguments with a result, and, when the function has an
`ensures` clause, that it meets the clause, which `f.spec` gives. -/
def bridgeTactic (info : FnDecl) (callees : List (FnDecl × Option InstanceCall))
    (goal : BridgeGoal) : CommandElabM (TSyntax `tactic) := do
  let xs := info.paramIdents
  let f := mkCIdent info.name
  let denote := mkCIdent (info.name ++ `denote_eq)
  let hyps := (Array.range callees.length).map fun k => mkIdent (.mkSimple s!"__mp_callee{k}")
  let contract := goal matches .contract
  let mut tacs : Array (TSyntax `tactic) := #[]
  let stmt := mkCIdent (info.name ++ if contract then `Contract else `SafeGoal)
  -- a generic function's parameters and what they fit come first, and pass on to `f.denote_eq`
  let generic := genericBinderNames info ++ genericHypNames info
  tacs := tacs.push (← `(tactic| unfold $stmt:ident))
  tacs := tacs.push (← if contract then `(tactic| intro $generic* width setting res hres)
    else `(tactic| intro $generic* width setting))
  -- peel the arguments off the precondition, one existential at a time
  tacs := tacs.push (← `(tactic| have hreq := setting.«requires»))
  for x in xs do
    tacs := tacs.push (← `(tactic| obtain ⟨$x:ident, hreq⟩ := hreq))
  tacs := tacs.push (← `(tactic| obtain ⟨hargs, hpre⟩ := hreq))
  -- the callees' meanings agree with their normal forms where their contracts apply
  for ((callee, call?), hyp) in callees.zip hyps.toList do
    tacs := tacs.push (← calleeAgreement info callee call? hyp)
  -- the meaning of `f.core` at arguments where the normal form gives `r`
  let meaningAt (ys : Array Ident) (r : Term) : CommandElabM (TSyntax `tactic) := do
    `(tactic| have hm := @$denote $generic* width setting.env setting.oracle $hyps* $ys*
        setting.world (by simp only [$r:term, Option.isSome_some]))
  match goal with
  | .contract =>
    let ys := (Array.range xs.size).map fun k => mkIdent (.mkSimple s!"__mp_x{k}")
    let agree ← `(tactic| (
      intro $ys* hy res' hres'
      $(← meaningAt ys (← `(hres'))):tactic
      rw [hres', Option.map_some] at hm
      simp only [Millipede.Core.Fn.Setting.ctx, hy, hm, Option.some.injEq] at hres
      exact hres.symm))
    if info.hasEnsures then
      let spec ← appIdents (mkCIdent (info.name ++ `spec)) xs
      let witnesses ← (xs.map (fun x => (⟨x.raw⟩ : Term)) ++ #[← `(hargs)]).foldrM
        (fun w acc => `(⟨$w, $acc⟩)) (← `(⟨r, hres.symm, hpost⟩))
      let meetsPost ← `(tactic| (
        obtain ⟨r, hr, hpost⟩ := Millipede.Triple.option_some $spec hpre
        $(← meaningAt xs (← `(hr))):tactic
        rw [hr, Option.map_some] at hm
        simp only [Millipede.Core.Fn.Setting.ctx, hargs, hm, Option.some.injEq] at hres
        exact $witnesses))
      -- each block closes the first goal left
      tacs := tacs.push (← `(tactic| refine ⟨?_, ?_⟩))
      tacs := tacs.push agree
      tacs := tacs.push meetsPost
    else
      tacs := tacs.push agree
  | .safeBySpec | .safeByTriple _ =>
    let triple ← match goal with
      | .safeByTriple tac =>
        let pre ← appIdents (mkCIdent (info.name ++ `Pre)) xs
        `((show Std.WP.Triple $(← appIdents f xs) $pre (fun _ => True) Lean.Order.bot by
            simp only [$f:ident]; $tac:tactic))
      | _ => appIdents (mkCIdent (info.name ++ `spec)) xs
    tacs := tacs.push (← `(tactic|
      obtain ⟨r, hr, -⟩ := Millipede.Triple.option_some $triple hpre))
    tacs := tacs.push (← meaningAt xs (← `(hr)))
    tacs := tacs.push (← `(tactic| rw [hr, Option.map_some] at hm))
    tacs := tacs.push (← `(tactic| simp only [Millipede.Core.Fn.Setting.ctx, hargs]))
    tacs := tacs.push (← `(tactic| rw [hm]))
    tacs := tacs.push (← `(tactic| simp))
  `(tactic| ($tacs;*))

/-- The tactic that proves `f.contract` of an effectful function from `f.spec` and `f.denote_eq`.
The postcondition of `Effect.spec` is about every tuple of Lean arguments whose encodings are the
arguments; for each, `f.spec` gives the normal form's result, which meets the postcondition with
the events it appends, and `f.denote_eq`, applied to the agreements of the callees that call no
extern, says that the Core meaning gives back its encoding. -/
def effectContractTactic (info : FnDecl) (callees : List (FnDecl × Option InstanceCall)) :
    CommandElabM (TSyntax `tactic) := do
  let xs := info.paramIdents
  let hyps := (Array.range callees.length).map fun k => mkIdent (.mkSimple s!"__mp_callee{k}")
  let stmt := mkCIdent (info.name ++ `Contract)
  let coreSpec := mkCIdent (info.name ++ `coreSpec)
  let spec := mkCIdent (info.name ++ `spec)
  let denote := mkCIdent (info.name ++ `denote_eq)
  let mut tacs : Array (TSyntax `tactic) := #[
    ← `(tactic| unfold $stmt:ident),
    ← `(tactic| intro width setting res hres),
    -- the tuple of arguments, taken apart into the parameters
    ← `(tactic| simp only [$coreSpec:ident, Millipede.Effect.spec, Prod.forall]),
    ← if xs.isEmpty then `(tactic| intro _ hargs hpre) else `(tactic| intro $xs* hargs hpre)]
  for ((callee, call?), hyp) in callees.zip hyps.toList do
    tacs := tacs.push (← calleeAgreement info callee call? hyp)
  let k := info.finals.length
  let r := mkIdent `__mp_nf
  let parts ← liftTermElabM (tupleParts r (k + 1))
  let outs := parts.pop
  let b ← if k == 0 then pure outs[0]! else `(($(outs[0]!), $(outs[1:].toArray),*))
  tacs := tacs ++ #[
    ← `(tactic| have hadm := setting.admits),
    ← `(tactic| simp only [$coreSpec:ident, Millipede.Effect.spec, hargs] at hadm),
    ← `(tactic| obtain ⟨$r:ident, hr, events, hev, hpost⟩ := Millipede.Triple.option_some
      ($spec setting.ctx setting.meets setting.world $xs* hadm) hpre),
    ← `(tactic| simp only [Millipede.Core.Fn.Setting.ctx] at hr hpost),
    ← `(tactic| have hm := @$denote width setting.env setting.oracle $hyps* $xs* setting.world
      (by simp only [hr, Option.isSome_some])),
    ← `(tactic| rw [hr, Option.map_some] at hm),
    ← `(tactic| simp only [Millipede.Core.Fn.Setting.ctx, hargs, hm, Option.some.injEq] at hres),
    ← `(tactic| subst hres),
    ← `(tactic| exact ⟨$b, events, rfl, hev, hpost⟩)]
  `(tactic| ($tacs;*))

/-- The tactic that proves `f.safe` of an effectful function from `f.spec` and `f.denote_eq`: the
precondition of `Effect.spec` gives Lean arguments that meet `f.Pre`, `f.spec` says that the normal
form gives a result on them, and `f.denote_eq` that the Core meaning gives its encoding. -/
def effectSafeTactic (info : FnDecl) (callees : List (FnDecl × Option InstanceCall)) :
    CommandElabM (TSyntax `tactic) := do
  let xs := info.paramIdents
  let hyps := (Array.range callees.length).map fun k => mkIdent (.mkSimple s!"__mp_callee{k}")
  let coreSpec := mkCIdent (info.name ++ `coreSpec)
  let spec := mkCIdent (info.name ++ `spec)
  let denote := mkCIdent (info.name ++ `denote_eq)
  let r := mkIdent `__mp_nf
  let mut tacs : Array (TSyntax `tactic) := #[
    ← `(tactic| unfold $(mkCIdent (info.name ++ `SafeGoal)):ident),
    ← `(tactic| intro width setting),
    ← `(tactic| have hreq := setting.«requires»),
    ← `(tactic| simp only [$coreSpec:ident, Millipede.Effect.spec, Prod.exists] at hreq)]
  -- the arguments, one existential at a time
  for x in (if xs.isEmpty then #[mkIdent `__mp_unit] else xs) do
    tacs := tacs.push (← `(tactic| obtain ⟨$x:ident, hreq⟩ := hreq))
  tacs := tacs.push (← `(tactic| obtain ⟨hargs, hpre⟩ := hreq))
  for ((callee, call?), hyp) in callees.zip hyps.toList do
    tacs := tacs.push (← calleeAgreement info callee call? hyp)
  tacs := tacs ++ #[
    ← `(tactic| have hadm := setting.admits),
    ← `(tactic| simp only [$coreSpec:ident, Millipede.Effect.spec, hargs] at hadm),
    ← `(tactic| obtain ⟨$r:ident, hr, -⟩ := Millipede.Triple.option_some
      ($spec setting.ctx setting.meets setting.world $xs* hadm) hpre),
    ← `(tactic| simp only [Millipede.Core.Fn.Setting.ctx] at hr),
    ← `(tactic| have hm := @$denote width setting.env setting.oracle $hyps* $xs* setting.world
      (by simp only [hr, Option.isSome_some])),
    ← `(tactic| rw [hr, Option.map_some] at hm),
    ← `(tactic| simp only [Millipede.Core.Fn.Setting.ctx, hargs]),
    ← `(tactic| rw [hm]),
    ← `(tactic| simp)]
  `(tactic| ($tacs;*))

/-- Prove `f.pre_of_isSome` of a function with a normal form: by the test the normal form starts
with when the function has a `requires` clause, and trivially otherwise. -/
def provePreOfSome (info : LocalFn) : CommandElabM Unit := do
  let name := info.name ++ `pre_of_isSome
  if info.effectful || (← hasTheorem name) then return
  -- a generic function's parameters come first
  let xs := info.generic.toArray.map (mkIdent ·.1) ++ info.paramIdents
  let nf ← liftTermElabM <| simpArgs #[info.name, hiddenName (← getEnv) info.name]
  -- unification reaches the test without walking the body, which `simp` does within a step limit
  let tac ← if info.hasRequires then
      `(tactic| (intro $xs* h; first
        | exact Millipede.pre_of_isSome_guard h
        | (simp only [$nf,*] at h; split at h <;> first | assumption | simp [Millipede.isSome_throw] at h)))
    else `(tactic| (intro $xs* _; trivial))
  if let some msg ← tryProve name (preOfSomeStatement info.toFnDecl) tac then
    logError msg

/-- Prove what `mp def` can of a function once its normal-form specification `f.spec` is proved
or given up on: `f.denote_eq`, then `f.safe` by the interval analysis, from `f.spec` and
`f.denote_eq`, or from `f.denote_eq` and a triple that `triple?` proves, which says only that the
normal form gives a result, then `f.contract`. Returns the messages of what is left. -/
def proveCore (info : LocalFn) (callees : List Name) (triple? : Option (TSyntax `tactic) := none) :
    CommandElabM (List MessageData) := do
  let mut left := []
  let denoteName := info.name ++ `denote_eq
  let env ← getEnv
  -- each callee, and each instance of a generic callee, in the order of `f.DenoteEq`'s premises
  let calleeDecls : List (FnDecl × Option InstanceCall) := (pureCallees env callees).flatMap fun c =>
    match findFn? env c with
    | some decl => if decl.generic.isEmpty then [(decl, none)]
      else (info.instanceCalls.filter (·.fn == c)).map fun call => (decl, some call)
    | none => []
  let specProved ← hasTheorem (info.name ++ `spec)
  let denoteProved := info.hasNormalForm && (← hasTheorem denoteName)
  let safeName := info.name ++ `safe
  -- the interval analysis needs the numbers of a Core term, which a generic function's lacks; its
  -- proof is a term, which the kernel checks by running the analysis
  if !(← hasTheorem safeName) && info.generic.isEmpty && Core.Fn.check info.body then
    -- the arguments are explicit, so that the analysis runs in the kernel alone
    let core := Lean.mkConst (coreName env info.name)
    if let some msg ← proveByTerm safeName (Lean.mkConst (info.name ++ `SafeGoal)) do
        let hsig ← mkEqRefl (mkApp (Lean.mkConst ``Millipede.Core.Fn.sig) core)
        let checked ← mkEqRefl (Lean.mkConst ``Bool.true)
        withLocalDeclD `width (Lean.mkConst ``Millipede.Core.Width) fun width => do
          mkLambdaFVars #[width] (mkAppN (Lean.mkConst ``Millipede.Core.Fn.safe_of_check)
            #[core, width, Lean.mkConst (info.name ++ `specs),
              Lean.mkConst (info.name ++ `coreSpec), hsig, checked]) then
      left := left ++ [msg]
  if !(← hasTheorem safeName) then
    let safeGoal := pure (Lean.mkConst (info.name ++ `SafeGoal))
    let mut tacs := #[]
    if denoteProved && specProved then
      tacs := tacs.push (← if info.effectful then effectSafeTactic info.toFnDecl calleeDecls
        else bridgeTactic info.toFnDecl calleeDecls .safeBySpec)
    -- without an `ensures` clause the triple is `f.spec` itself, whose proof has just failed
    if let (true, some triple) := (denoteProved && !info.effectful && info.hasEnsures, triple?) then
      tacs := tacs.push (← bridgeTactic info.toFnDecl calleeDecls (.safeByTriple triple))
    if tacs.isEmpty then
      let why := if info.generic.isEmpty then m!"the interval analysis does not show it"
        else m!"the interval analysis does not read a generic function"
      left := left ++ [m!"`{safeName}` is not proved: {why}"]
    else
      let tac ← tacs[1:].foldlM (init := tacs[0]!) fun acc t =>
        `(tactic| first | $acc:tactic | $t:tactic)
      if let some msg ← tryProve safeName safeGoal tac then
        left := left ++ [msg]
  let contractName := info.name ++ `contract
  let contractStmt := Lean.mkConst (info.name ++ `Contract)
  let contractGoal := pure contractStmt
  if !(← hasTheorem contractName) then
    if info.effectful && info.hasNormalForm && denoteProved && specProved then
      if let some msg ← tryProve contractName contractGoal
          (← effectContractTactic info.toFnDecl calleeDecls) then
        left := left ++ [msg]
    else if info.effectful && !info.hasNormalForm && !info.hasEnsures then
      -- the postcondition of a function that promises nothing is `True`
      if let some msg ← proveByTerm contractName contractStmt do
          forallTelescopeReducing contractStmt fun xs _ => mkLambdaFVars xs (mkConst ``True.intro) then
        left := left ++ [msg]
    else if denoteProved && !info.effectful && (specProved || !info.hasEnsures) then
      if let some msg ← tryProve contractName contractGoal
          (← bridgeTactic info.toFnDecl calleeDecls .contract) then
        left := left ++ [msg]
    else
      let reason :=
        if !info.hasNormalForm then m!"a function without a normal form has no proof of it yet"
        else if info.effectful && !specProved then m!"`{info.name}.spec` is not proved"
        else if !denoteProved then m!"`{denoteName}` is not proved"
        else m!"`{info.name}.spec` is not proved"
      left := left ++ [m!"`{contractName}` is not proved, because {reason}"]
  let proved := (← hasTheorem safeName) && (← hasTheorem contractName)
  let claims := if info.hasNormalForm then [`spec, `denote_eq, `safe, `contract]
    else [`safe, `contract]
  let openClaims ← claims.filterM fun n => do
    return !(← hasTheorem (info.name ++ n))
  modifyEnv fun env => addLocalFn env { info with proved, openClaims }
  return left

/-- Whether `f.safe` is left unproved while `f.spec` is proved, for a function with a normal form.
`f.safe` follows from `f.spec` and `f.denote_eq`, so this is an error rather than a goal left for
`mp prove`, which proves only the specification. -/
def safeLeftWithSpec (info : LocalFn) : CommandElabM Bool := do
  return !info.effectful && coreStated (← getEnv) info &&
    (← hasTheorem (info.name ++ `spec)) &&
    !(← hasTheorem (info.name ++ `safe))

/-- Prove the specification `f.spec` of the normal form with `tac` and tag it `@[spec]`. -/
def proveSpec (info : FnDecl) (tac : TSyntax `tactic) : CommandElabM (Option MessageData) := do
  let specName := info.name ++ `spec
  let hidden := hiddenName (← getEnv) info.name
  if let some msg ← tryProve specName (specStatement info) tac (some (specStatement info hidden)) then
    return some msg
  elabGenerated (← `(attribute [spec] $(mkCIdent specName)))
  return none

/-- Prove `f.denote_eq` of a function with a typed body: `Typed.Exp.agrees` at the body, which
`checkSealed` and the kernel check as any other proof. -/
def proveTypedDenote (info : LocalFn) (b : Translate.Body) : CommandElabM Unit := do
  let name := info.name ++ `denote_eq
  let msg? ← liftTermElabM do
    let env ← getEnv
    let some (.defnInfo stmt) := (env.setExporting false).find? (info.name ++ `DenoteEq)
      | throwError "`{info.name ++ `DenoteEq}` is not defined"
    let value ← Translate.denoteProof b stmt.value
    addProof name (mkConst (info.name ++ `DenoteEq)) value env
  if let some msg := msg? then logError msg

/-- Elaborate `t` as a number known before the program runs, or refuse it; `what` names the number
in the refusal. -/
def elabStaticNat (t : Term) (what : String) (own : List FnDecl := []) : CommandElabM Nat :=
  liftTermElabM <| withSealedBodies do
    let e ← elabTermEnsuringType t (some (mkConst ``Nat))
    synthesizeSyntheticMVarsNoPostponing
    let e ← withRef t <| reduceStatic e own
    match e.nat? <|> e.rawNatLit? with
    | some n => pure n
    | none => throwErrorAt t "{what} is a number known before the program runs"

/-- Infer the bound on the instructions of one call of a function from its Core term, with the
callees' declared bounds for their calls, a C function's being what its `cost` clause declares,
and check a written bound against it. Defines
`f.cost`, the declared bound, and `f.CostLe`, the statement that the inferred bound is at most the
declared one, and proves it as `f.cost_le`. The statement names the callees, so `f.CostLe` is
public by name only. -/
def declareCost (info : LocalFn) (written? : Option Term) : CommandElabM LocalFn := do
  let env ← getEnv
  let calleeCost (sym : String) : Nat :=
    ((findSym? env sym).map (·.costBound) <|> (findCSym? env sym).bind (·.declaredCost?) <|>
      instanceCost? env info.instances sym).getD 0
  let bound := Core.Fn.costBound Millipede.declaredCostModel Core.Width.w64 info.body
  let inferred := bound.eval calleeCost
  let declared ← match written? with
    | none => pure (roundCost inferred)
    | some t =>
      let n ← elabStaticNat t "a cost bound" [info.toFnDecl]
      unless inferred ≤ n do
        throwErrorAt t "the declared cost {n} is below the inferred bound {inferred}"
      pure n
  let costName := info.name ++ `cost
  liftTermElabM (addMpDef costName (mkConst ``Nat) (mkNatLit declared) (expose := true))
  -- each callee's cost is the number its declaration record publishes
  let costLe := info.name ++ `CostLe
  let stmt ← liftTermElabM do
    let stmt ← costStatement info (bound.terms.toArray.map fun (sym, _) => (sym, calleeCost sym))
    addStatement costLe (mkSort .zero) stmt (expose := false)
    return stmt
  -- the kernel decides the statement, which holds because the inferred bound is at most the
  -- declared one
  let _ ← proveByTerm (info.name ++ `cost_le) (mkConst costLe) (mkDecideProof stmt)
  return { info with costBound := declared }

end Millipede.Meta
