module

public import Millipede.Meta.Normal
public import Millipede.Meta.Eval
public meta import Millipede.Meta.Normal
public meta import Millipede.Meta.Eval

/-!
# The symbolic evaluation that proves `f.denote_eq`

`mp_eval` proves a goal that says a Core term means what a normal form gives, from a hypothesis
`hnf : nf = some r` about the normal form. It works one step at a time, in a fixed order, so that
each step is a small `simp` call:

1. it takes the normal form apart into facts, one per operation, by rewriting `hnf` with the
   lemmas of `nfLemmas`, and substitutes each value the facts give;
2. it reads each call of another Millipede function `g` in the normal form, `g xs = some y`, with
   the hypothesis `g.Agrees (env "g")` that `f.DenoteEq` takes, which says what the Core meaning of
   the call gives, and never with `g`'s body;
3. it evaluates the Core term with the lemmas of `coreLemmas`, which stop at an `if` whose
   condition is not known and at a loop;
4. it proves a loop with `Loop.eval_agrees`, whose hypothesis about one iteration it proves by
   `mp_eval` again, and goes on after the loop with the state it ends in;
5. it splits on the condition of an `if`, of the Core term or of the normal form, and goes on in
   each case;
6. it closes what is left, equations between encodings of values, with `simp`, `omega` and
   `grind`.

A loop's carried state is found in the Core term: the cells that the loop's body assigns or lends
with `&mut`, ordered by their de Bruijn levels, which is the order of the variables the normal
form carries.
-/

@[expose] public meta section

namespace Millipede.Meta.Denote

open Lean Elab Tactic Meta

/-- `set_option mp.eval.trace true` logs each goal that `mp_eval` leaves to its last step. -/
register_option mp.eval.trace : Bool := {
  defValue := false
  descr := "log the goals that `mp_eval` leaves to its last step"
}

/-- The lemmas that take the normal form apart into facts. -/
def nfLemmas : Array Name :=
  #[``Option.bind_eq_some_iff, ``Option.pure_def, ``Option.bind_eq_bind, ``bind,
    ``Option.some.injEq, ``Prod.mk.injEq, ``Option.map_some, ``Option.map_none, ``reduceCtorEq,
    ``Millipede.Op.add_eq_some, ``Millipede.Op.sub_eq_some, ``Millipede.Op.mul_eq_some,
    ``Millipede.Op.div_eq_some, ``Millipede.Op.mod_eq_some, ``Millipede.Op.shl_eq_some,
    ``Millipede.Op.shr_eq_some, ``Millipede.Op.wordToUsize_eq_some,
    ``Millipede.Op.wordToU8_eq_some, ``Millipede.Op.usizeToU8_eq_some,
    ``Millipede.Op.idx_eq_some, ``Millipede.Op.set_eq_some, ``Millipede.Op.ghost_eq_some,
    ``decide_eq_true_eq,
    ``Bool.and_eq_true, ``Bool.or_eq_true, ``Bool.not_eq_true', ``beq_iff_eq, ``bne_iff_ne,
    ``UInt64.le_iff_toNat_le, ``UInt64.lt_iff_toNat_lt, ``UInt8.le_iff_toNat_le,
    ``UInt8.lt_iff_toNat_lt, ``UInt64.toNat_ofNat, ``UInt8.toNat_ofNat, ``Nat.reduceMod,
    ``eq_self_iff_true, ``ite_true, ``ite_false, ``dite_true, ``dite_false, ``Bool.true_and,
    ``Bool.and_true, ``Bool.false_and, ``Bool.and_false, ``Bool.true_or, ``Bool.or_true,
    ``Bool.false_or, ``Bool.or_false, ``Bool.not_true, ``Bool.not_false, ``true_and, ``and_true,
    ``not_true_eq_false, ``not_false_eq_true, ``Bool.false_eq_true,
    ``Millipede.Scalar.toNat_u64, ``Millipede.Scalar.toNat_u8, ``Millipede.Scalar.toNat_usize,
    ``Millipede.Scalar.bound_u64, ``Millipede.Scalar.bound_u8, ``Millipede.Scalar.bound_usize,
    ``Millipede.sizeMax, ``Nat.reducePow, ``Nat.reduceAdd, ``Nat.reduceSub, ``Vector.getElem_mk,
    ``List.getElem_toArray, ``List.getElem_cons_zero, ``List.getElem_cons_succ] ++ sliceNfLemmas

/-- The equations of `Core.Exp.eval` that `simp` uses, all but those of `if` and of a loop, which
`Eval.eval_ite` and `Loop.eval_agrees` take the place of. -/
def evalEquations : Array Name :=
  (List.range 22).toArray.filterMap fun k =>
    if k + 1 == 16 || k + 1 == 19 then none
    else some (Name.mkStr ``Millipede.Core.Exp.eval s!"eq_{k + 1}")

/-- The lemmas that evaluate a Core term and compare its values with the normal form's. -/
def coreLemmas : Array Name :=
  evalEquations ++
  #[``Millipede.Eval.eval_ite, ``Millipede.Core.Fn.meaning, ``Millipede.Eval.entryCells_nil,
    ``Millipede.Eval.entryCells_ref, ``Millipede.Eval.entryCells_slice,
    ``Millipede.Core.Atom.evalScalar, ``Millipede.Core.Atom.evalNat, ``Millipede.Core.Atom.eval,
    ``Millipede.Core.BinOp.apply, ``Millipede.Core.UnOp.apply, ``Millipede.Core.CheckedOp.apply,
    ``Millipede.Core.Scalar.size, ``Millipede.Core.Scalar.result, ``Millipede.Core.Scalar.hasWrap,
    ``Millipede.Core.Scalar.hasArith, ``Millipede.Core.Scalar.hasBits,
    ``Millipede.Core.Scalar.shiftBits, ``Millipede.Core.Signal.result,
    ``Millipede.Core.finalValues, ``Millipede.Data.callResult, ``Millipede.Data.toVal,
    ``Millipede.Core.Outcome.value, ``Millipede.Core.State.tick, ``Millipede.Eval.isByRef_ref,
    ``Millipede.Eval.isByRef_slice, ``Millipede.Eval.isByRef_unit, ``Millipede.Eval.isByRef_scalar,
    ``Millipede.Eval.isByRef_arr, ``Millipede.Eval.isByRef_struct, ``Millipede.Eval.isByRef_enum,
    ``Millipede.Eval.isByRef_slots,
    ``Millipede.Core.Ctx.call, ``Millipede.Core.State.passArgs, ``Millipede.Core.State.passArg,
    ``Millipede.Core.State.writeBack, ``Millipede.Core.Outcome.pop, ``Millipede.Core.State.pop,
    ``Millipede.Core.State.push, ``Millipede.Core.Place.resolve, ``Millipede.Core.State.get,
    ``Millipede.Core.State.set, ``Millipede.Core.State.cellAt, ``Millipede.Core.Val.get,
    ``Millipede.Core.Val.set, ``Millipede.Core.ExpList.evalArm, ``Millipede.Core.firstCase,
    ``Millipede.Core.ExpList.ofList, ``Millipede.Core.Ty.isExclusive,
    ``Millipede.Core.State.writeArg, ``Millipede.Data.ty, ``Millipede.Loop.StepAgrees,
    ``Millipede.Loop.Frame.Holds, ``Millipede.Data.toVal_u64, ``Millipede.Data.toVal_u8,
    ``Millipede.Data.toVal_bool, ``Millipede.Data.toVal_usize, ``Millipede.Data.toVal_unit,
    ``UInt64.le_iff_toNat_le, ``UInt64.lt_iff_toNat_lt, ``UInt8.le_iff_toNat_le,
    ``UInt8.lt_iff_toNat_lt, ``Millipede.Core.Path.disjoint, ``Millipede.Eval.lt_pow_bits,
    ``Millipede.Eval.le_width_max, ``Millipede.sizeMax, ``Millipede.Eval.entryCells_byValue,
    ``Millipede.Eval.u8_le_width_max]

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

/-- The lemmas that close an equation between the encodings of a Core value and a normal-form
value. -/
def closeLemmas : Array Name :=
  #[``UInt64.toNat_add, ``UInt64.toNat_sub_of_le, ``UInt64.toNat_mul, ``UInt64.toNat_div,
    ``UInt64.toNat_mod, ``UInt8.toNat_add, ``UInt8.toNat_mul, ``UInt8.toNat_div,
    ``UInt8.toNat_mod, ``UInt64.toNat_ofNat, ``UInt8.toNat_ofNat, ``Millipede.Op.addChecked,
    ``Millipede.Op.subChecked, ``Millipede.Op.mulChecked, ``Millipede.Op.usizeToU64,
    ``Millipede.sizeMax, ``UInt64.toNat_or, ``UInt64.toNat_and, ``UInt64.toNat_xor,
    ``UInt64.toNat_shiftLeft, ``UInt64.toNat_shiftRight, ``UInt8.toNat_or, ``UInt8.toNat_and,
    ``UInt8.toNat_xor, ``UInt64.toNat_toUInt8, ``UInt8.toNat_toUInt64, ``Nat.shiftLeft_eq,
    ``Vector.toList_set, ``List.map_set]

/-- The `simp` arguments naming `names`. -/
def simpArgs (names : Array Name) : MetaM (Array (TSyntax ``Lean.Parser.Tactic.simpLemma)) :=
  names.mapM fun n => `(Lean.Parser.Tactic.simpLemma| $(mkCIdent n):ident)

/-! ## Facts of the normal form -/

/-- Take apart every hypothesis that is a conjunction or an existential. -/
partial def splitHyps : TacticM Unit := do
  let goal ← getMainGoal
  let found ← goal.withContext do
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let ty ← whnfR (← instantiateMVars decl.type)
      if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Exists 2 then return some decl.fvarId
    return none
  let some fvar := found | return
  let subgoals ← goal.cases fvar
  setGoals (subgoals.toList.map (·.mvarId) ++ (← getGoals).tail)
  splitHyps

/-- For each fact `g xs = some y` about a call of a function `g` whose agreement `hcallee`, of type
`∀ xs world, (g xs).isSome = true → m (encoded xs) world = (g xs).map …`, is a hypothesis, add
what the agreement says of this call, `∀ world, m (encoded xs) world = some …`, and drop the
fact. -/
partial def instantiateCalls : TacticM Unit := withMainContext do
  let lctx ← getLCtx
  -- the agreements, by the function whose normal form their last premise names, with the number
  -- of arguments they take before the world; an agreement of an instance of a generic function
  -- is at the instance's arguments, which it does not take again
  let mut agreements : Array (Name × Expr × Nat) := #[]
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let fn? ← forallTelescopeReducing (← instantiateMVars decl.type) fun xs _ => do
      let some last := xs.back? | return none
      let some (_, lhs, _) := (← inferType last).eq? | return none
      unless lhs.isAppOfArity ``Option.isSome 2 do return none
      let fn := lhs.appArg!.getAppFn
      return if fn.isConst then some (fn.constName!, xs.size - 2) else none
    if let some (fn, arity) := fn? then agreements := agreements.push (fn, decl.toExpr, arity)
  if agreements.isEmpty then return
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let some (_, lhs, rhs) := ty.eq? | continue
    unless rhs.isAppOfArity ``Option.some 2 do continue
    let fn := lhs.getAppFn
    unless fn.isConst do continue
    let callArgs := lhs.getAppArgs
    -- the agreement of this call: of the function, at the instance whose arguments it has
    let some (_, agreement, arity) ← agreements.findM? fun (name, agreement, arity) => do
        unless name == fn.constName! && arity ≤ callArgs.size do return false
        let given := callArgs.extract 0 (callArgs.size - arity)
        if given.isEmpty then return true
        forallTelescopeReducing (← inferType agreement) fun xs _ => do
          let some last := xs.back? | return false
          let some (_, isSome, _) := (← inferType last).eq? | return false
          let at_ := isSome.appArg!.getAppArgs
          return at_.size == callArgs.size &&
            (← (at_.extract 0 given.size).zip given |>.allM fun (a, b) => isDefEq a b)
      | continue
    let agreementStx ← Term.exprToSyntax agreement
    let args ← (callArgs.extract (callArgs.size - arity) callArgs.size).mapM fun a =>
      Term.exprToSyntax a
    let fact ← Term.exprToSyntax decl.toExpr
    let value ← Term.exprToSyntax rhs.appArg!
    let call := mkIdent `__mp_call
    evalTactic (← `(tactic| have $call:ident := fun w =>
      $agreementStx $args* w (Option.isSome_iff_exists.mpr ⟨$value, $fact⟩)))
    evalTactic (← `(tactic| simp only [$fact:term, $(← simpArgs #[``Option.map_some,
      ``Option.isSome_some, ``Millipede.Data.callResult, ``Millipede.Data.toVal_u64,
      ``Millipede.Data.toVal_u8, ``Millipede.Data.toVal_bool, ``Millipede.Data.toVal_usize,
      ``Millipede.Data.toVal_unit]),*] at $call:ident))
    -- then the encodings of slices and windows, once the fact has rewritten the call
    evalTactic (← `(tactic| try simp only [$(← simpArgs sliceValLemmas),*] at $call:ident))
    replaceMainGoal [← (← getMainGoal).clear decl.fvarId]
    -- the next call, in the context that now has this one's agreement
    return ← instantiateCalls

/-- For each fact `Effect.call ctx callee sig args world enc = some v` of the normal form of an
effectful function, add what Core's call of the same arguments gives, by `Effect.call_some`, with
the call and the callee's signature unfolded as the Core term has them, and drop the fact. -/
partial def instantiateEffects : TacticM Unit := withMainContext do
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let some (_, lhs, _) := ty.eq? | continue
    unless lhs.isAppOfArity ``Millipede.Effect.call 7 do continue
    let sigConsts := (lhs.getArg! 3).getUsedConstants.filter fun c =>
      c.isStr && c.getString! == "sig"
    let fact ← Term.exprToSyntax decl.toExpr
    let call := mkIdent `__mp_core_call
    let unfold ← simpArgs (#[``Millipede.Core.Ctx.call] ++ sigConsts)
    evalTactic (← `(tactic| have $call:ident := Millipede.Effect.call_some $fact))
    evalTactic (← `(tactic| simp only [$unfold,*, $(← simpArgs #[``Millipede.Data.toVal_u64,
      ``Millipede.Data.toVal_u8, ``Millipede.Data.toVal_bool, ``Millipede.Data.toVal_usize,
      ``Millipede.Data.toVal_unit, ``UInt64.toNat_ofNat, ``UInt8.toNat_ofNat,
      ``UInt8.toNat_toUInt64, ``Nat.reduceMod, ``Nat.reducePow, ``Millipede.Effect.bool_true,
      ``Millipede.Effect.bool_false]),*] at $call:ident))
    replaceMainGoal [← (← getMainGoal).clear decl.fvarId]
    return ← instantiateEffects

/-! ## Loops -/

/-- The cell, by index into the cells before a loop, innermost first, at the root of a Core place
inside the loop's body, at binder depth `depth`. A dereferenced reference in a cell before the loop
roots the place at the cell the reference names. -/
partial def placeRoot (cells : Array Expr) (depth : Nat) (p : Expr) : Option Nat :=
  match p.getAppFnArgs with
  | (``Core.Place.var, #[i]) => do
    let i ← i.nat?
    if i ≥ depth then some (i - depth) else none
  | (``Core.Place.field, #[base, _]) => placeRoot cells depth base
  | (``Core.Place.index, #[base, _]) => do
    -- an element of a slice is an element of the array the slice views
    let at_ ← placeRoot cells depth base
    return (sliceTarget cells at_).getD at_
  | (``Core.Place.deref, #[base]) => do
    let at_ ← placeRoot cells depth base
    refTarget cells at_
  | _ => none
where
  /-- The cell that the reference in cell `i` names. -/
  refTarget (cells : Array Expr) (i : Nat) : Option Nat := do
    let cell ← cells[i]?
    guard (cell.isAppOfArity ``Core.Val.ref 1)
    pathCell cells cell.appArg!
  /-- The cell of the array that the slice in cell `i` views. -/
  sliceTarget (cells : Array Expr) (i : Nat) : Option Nat := do
    let cell ← cells[i]?
    guard (cell.isAppOfArity ``Core.Val.slice 3)
    pathCell cells (cell.getArg! 0)
  /-- The cell at the root of a path. -/
  pathCell (cells : Array Expr) (path : Expr) : Option Nat := do
    guard (path.isAppOfArity ``Core.Path.mk 2)
    let level ← path.appFn!.appArg!.nat?
    if level < cells.size then some (cells.size - 1 - level) else none

/-- Whether a Core type is an exclusive reference or slice. -/
def isExclusiveTy (ty : Expr) : Bool :=
  (ty.isAppOfArity ``Core.Ty.ref 2 || ty.isAppOfArity ``Core.Ty.slice 2) &&
    ty.appFn!.appArg!.isConstOf ``Bool.true

mutual
/-- The cells before a loop, by index, that a term inside the loop's body at binder depth `depth`
assigns or lends with `&mut`. -/
partial def termWrites (cells : Array Expr) (depth : Nat) (e : Expr) : List Nat :=
  match e.getAppFnArgs with
  | (``Core.Exp.assign, #[p, rhs]) =>
    (placeRoot cells depth p).toList ++ termWrites cells depth rhs
  | (``Core.Exp.borrow, #[x, p]) =>
    if x.isConstOf ``Bool.true then (placeRoot cells depth p).toList else []
  | (``Core.Exp.borrow2, #[p, q]) =>
    (placeRoot cells depth p).toList ++ (placeRoot cells depth q).toList
  | (``Core.Exp.slice, #[x, p, _, _]) =>
    if x.isConstOf ``Bool.true then
      (placeRoot cells depth p).toList.map fun i => (placeRoot.sliceTarget cells i).getD i
    else []
  | (``Core.Exp.call, #[_, sig, args]) =>
    -- an exclusive reference passed as it is names a cell that the call writes back
    let params := (sig.getAppArgs[0]?.bind (·.listLit?)).map (·.2) |>.getD []
    let atoms := (args.listLit?.map (·.2)).getD []
    (params.zip atoms).filterMap fun (ty, a) => do
      guard (isExclusiveTy ty)
      guard (a.isAppOfArity ``Core.Atom.var 1)
      let i ← a.appArg!.nat?
      guard (i ≥ depth)
      placeRoot.refTarget cells (i - depth)
  | (``Core.Exp.letIn, #[_, bound, body]) =>
    termWrites cells depth bound ++ termWrites cells (depth + 1) body
  | (``Core.Exp.seq, #[a, b]) | (``Core.Exp.ite, #[_, a, b]) =>
    termWrites cells depth a ++ termWrites cells depth b
  | (``Core.Exp.matchEnum, #[_, arms]) => armsWrites cells (depth + 1) arms
  | (``Core.Exp.switch, #[_, _, arms, dflt]) =>
    armsWrites cells depth arms ++ termWrites cells depth dflt
  | (``Core.Exp.loop, #[_, _, _, _, body]) => termWrites cells (depth + 1) body
  | _ => []

/-- The cells before a loop that the arms of a `match` or `switch` write. -/
partial def armsWrites (cells : Array Expr) (depth : Nat) (arms : Expr) : List Nat :=
  match arms.getAppFnArgs with
  | (``Core.ExpList.cons, #[arm, rest]) =>
    termWrites cells depth arm ++ armsWrites cells depth rest
  | (``Core.ExpList.ofList, #[list]) =>
    ((list.listLit?.map (·.2)).getD []).flatMap (termWrites cells depth)
  | _ => []
end

/-- The components of a value of a carried state of `count` variables, as projections. -/
def carriedParts (s : Expr) (count : Nat) : MetaM (Array Expr) := do
  if count == 0 then return #[]
  let mut parts := #[]
  let mut rest := s
  for _ in [1:count] do
    parts := parts.push (← mkAppM ``Prod.fst #[rest])
    rest ← mkAppM ``Prod.snd #[rest]
  return parts.push rest

/-- The number of variables in a carried state of type `β`: none for `Unit`, else the components
of the right-nested pairs, up to `bound`. -/
def carriedCount (β : Expr) (bound : Nat) : MetaM Nat := do
  let β ← whnfR β
  if β.isConstOf ``Unit || β.isConstOf ``PUnit then return 0
  let mut count := 1
  let mut t := β
  while count < bound && t.isAppOfArity ``Prod 2 do
    count := count + 1
    t ← whnfR t.appArg!
  return count

/-- Find a loop `Exp.eval ctx (.loop …) st` in the goal with a hypothesis `Loop.run … = some e`
about the normal form's loop, prove that they agree with `Loop.eval_agrees`, and go on after the
loop in each way it can end. The goals left are the proof of each iteration, the bounds and the
initial state, which `drive` proves, and the goal after the loop. Returns whether it found a
loop. -/
def loopStep : TacticM Bool := withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some evalLoop := target.find? fun t =>
      t.isAppOfArity ``Core.Exp.eval 3 && (t.getArg! 1).isAppOfArity ``Core.Exp.loop 5 &&
        !t.hasLooseBVars
    | return false
  -- the newest fact about a loop of the normal form, which is the innermost
  let some hrun ← (← getLCtx).findDeclRevM? fun decl => do
      if decl.isImplementationDetail then return none
      let ty ← instantiateMVars decl.type
      let some (_, lhs, _) := ty.eq? | return none
      return if lhs.isAppOfArity ``Millipede.Loop.run 8 then some decl else none
    | throwError "no fact about the normal form's loop matches the Core loop{indentExpr evalLoop}"
  let ctx := evalLoop.getArg! 0
  let loopArgs := (evalLoop.getArg! 1).getAppArgs
  let st ← whnfR (evalLoop.getArg! 2)
  unless st.isAppOfArity ``Core.State.mk 3 do
    throwError "the state before a loop is not known{indentExpr st}"
  let some (_, cellList) := (st.getArg! 0).listLit?
    | throwError "the cells before a loop are not known{indentExpr st}"
  let cells := cellList.toArray
  let world := st.getArg! 1
  -- the run of the normal form's loop: its bounds, carried state and body
  let some (_, runLhs, _) := hrun.type.eq? | return false
  let runArgs := runLhs.getAppArgs
  let β := runArgs[2]!
  let (range, limit, init, body) := (runArgs[4]!, runArgs[5]!, runArgs[6]!, runArgs[7]!)
  -- the carried cells, in the order of their levels, which is the order the normal form carries
  let writes := (termWrites cells 1 loopArgs[4]!).eraseDups.toArray.qsort (· > ·)
  -- a loop of an effectful function that calls the world carries the world too, last
  let effects ← withLocalDeclD `s β fun s => do
    let count ← carriedCount β (writes.size + 1)
    unless count == writes.size + 1 do return false
    let some last := (← carriedParts s count).back? | return false
    isDefEq (← inferType last) (mkConst ``Millipede.World)
  let count ← carriedCount β (if effects then writes.size + 1 else writes.size)
  unless count == writes.size + (if effects then 1 else 0) do
    throwError "the normal form's loop carries {count} variables and the Core loop writes \
      {writes.size} cells"
  let cellsOf ← withLocalDeclD `s β fun s => do
    let parts ← carriedParts s count
    let mut cells' := cells
    for (i, part) in writes.zip parts do
      cells' := cells'.set! i (← mkAppM ``Millipede.Data.toVal #[part])
    mkLambdaFVars #[s] (← mkListLit (mkConst ``Core.Val) cells'.toList)
  let worldOf ← withLocalDeclD `s β fun s => do
    let parts ← carriedParts s count
    mkLambdaFVars #[s] (if effects then parts.back! else world)
  let frame ← mkAppM ``Millipede.Loop.Frame.mk #[cellsOf, worldOf]
  let core ← mkAppM ``Millipede.Loop.CoreLoop.mk
    #[ctx, loopArgs[0]!, loopArgs[1]!, loopArgs[2]!, loopArgs[4]!]
  let nf ← mkAppM ``Millipede.Loop.NfLoop.mk #[range, limit, init, body]
  let agreesTy ← mkAppM ``Millipede.Loop.Agrees #[core, st, frame, nf]
  -- the proof of the loop does not see the fact about the normal form's loop, which it consumes
  let agrees ← withLCtx ((← getLCtx).erase hrun.fvarId) (← getLocalInstances) do
    mkFreshExprSyntheticOpaqueMVar agreesTy
  let proof ← mkAppM ``Millipede.Loop.eval_agrees #[agrees, hrun.toExpr]
  let some (_, _, result) := hrun.type.eq? | return false
  let result := result.appArg!
  -- stated of the loop as the goal has it, which the lemma's statement unfolds to
  let agreeTy ← mkAppM ``Millipede.Loop.ExitAgrees #[frame, result, evalLoop]
  let goal ← goal.assert `__mp_agree agreeTy proof
  let (_, goal) ← goal.intro1P
  let goal ← goal.clear hrun.fvarId
  -- the ways the loop ends: normally, or with a `return`
  let ends ← goal.withContext do
    let some resultVar := result.fvarId? | throwError "the result of a loop is not a variable"
    let pairs ← goal.cases resultVar
    let mut ends := #[]
    for pair in pairs do
      let some first := pair.fields[0]? | throwError "a loop's result is not a pair"
      let some firstVar := first.fvarId? | throwError "a loop's result is not a pair"
      for c in ← pair.mvarId.cases firstVar do
        -- a loop whose result type is `Empty` never returns
        if let some v := c.fields[0]? then
          if (← whnfR (← c.mvarId.withContext (inferType v))).isConstOf ``Empty then
            let _ ← c.mvarId.cases v.fvarId!
            continue
        ends := ends.push c.mvarId
    return ends
  let mut after := #[]
  for g in ends do
    setGoals [g]
    let agree := mkIdent `__mp_agree
    let (st, heq, cellsEq, worldEq) := (mkIdent `__mp_st, mkIdent `__mp_heq,
      mkIdent `__mp_cells, mkIdent `__mp_world)
    let (c, w, n) := (mkIdent `__mp_c, mkIdent `__mp_w, mkIdent `__mp_n)
    let tacs : Array (TSyntax `tactic) := #[
      ← `(tactic| simp only [Millipede.Loop.ExitAgrees, Millipede.Loop.Frame.Holds] at $agree:ident),
      ← `(tactic| obtain ⟨$st, $heq, $cellsEq, $worldEq⟩ := $agree:ident),
      ← `(tactic| rw [$heq:ident]),
      ← `(tactic| obtain ⟨$c, $w, $n⟩ := $st:ident),
      ← `(tactic| try simp only at $cellsEq:ident $worldEq:ident),
      ← `(tactic| subst $cellsEq:ident $worldEq:ident)]
    evalTactic (← `(tactic| ($tacs;*)))
    after := after ++ (← getGoals).toArray
  -- the proof of the loop: bounds, iterations and initial state
  let parts ← agrees.mvarId!.constructor
  setGoals (parts ++ after.toList)
  return true

/-! ## The driver -/

/-- The condition of the first `if` in the goal or in a hypothesis, which does not depend on a
bound variable and which no hypothesis decides. -/
def findIte : TacticM (Option Expr) := withMainContext do
  let mut known : Array Expr := #[]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      let ty ← instantiateMVars decl.type
      known := known.push ty
      if let some p := ty.not? then known := known.push p
  let decided := known
  let isIte (t : Expr) : Bool :=
    (t.isAppOfArity ``ite 5 || t.isAppOfArity ``dite 5) && !(t.getArg! 1).hasLooseBVars &&
      !decided.contains (t.getArg! 1) && !(t.getArg! 1).isConstOf ``True &&
      !(t.getArg! 1).isConstOf ``False
  -- the normal form's conditions first, which a case of the Core term's then follows
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    unless ty.isEq do continue
    if let some t := ty.find? isIte then return some (t.getArg! 1)
  let target ← instantiateMVars (← getMainTarget)
  if let some t := target.find? isIte then return some (t.getArg! 1)
  return none

/-- An index that is not a numeral into a list that is written out, in the goal or a hypothesis,
with the length of the list. -/
def findLiteralIndex : TacticM (Option (Expr × Nat)) := withMainContext do
  let isIndex (t : Expr) : Option (Expr × Nat) := do
    let (list, idx) ← if t.isAppOfArity ``GetElem.getElem 8 then some (t.getArg! 5, t.getArg! 6)
      else if t.isAppOfArity ``GetElem?.getElem? 7 then some (t.getArg! 5, t.getArg! 6)
      else none
    let (_, elems) ← list.listLit?
    guard (idx.nat?.isNone && idx.rawNatLit?.isNone && !idx.hasLooseBVars && !elems.isEmpty)
    return (idx, elems.length)
  let mut places := #[← instantiateMVars (← getMainTarget)]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do places := places.push (← instantiateMVars decl.type)
  for e in places do
    if let some t := e.find? (isIndex · |>.isSome) then return isIndex t
  return none

/-- Rewrite the goal and every other hypothesis with the hypothesis `factVar`, the condition of a
case, which stays as it is. An equation decides the conditions that are that equation, or, when
`rewrite` holds, rewrites its left side to its right. -/
def simpWithFact (factVar : FVarId) (rewrite : Bool := false) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let fact ← factVar.getDecl
    if mp.eval.trace.get (← getOptions) then
      IO.eprintln s!"mp_eval rewrites with {fact.userName} : {← ppExpr fact.type}"
    let mut thms : SimpTheorems := {}
    -- an equation decides the conditions that are that equation, and rewrites nothing else
    let proof ← if !rewrite && (← instantiateMVars fact.type).isEq then
        mkAppM ``eq_true #[fact.toExpr]
      else pure fact.toExpr
    thms ← thms.add (.fvar fact.fvarId) #[] proof
    for c in [``ite_true, ``ite_false, ``dite_true, ``dite_false, ``not_true_eq_false,
        ``not_false_eq_true, ``decide_true, ``decide_false, ``and_true, ``true_and,
        ``and_false, ``false_and, ``Bool.true_and, ``Bool.and_true, ``Bool.false_and,
        ``Bool.and_false] do
      thms ← thms.addConst c
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let others := (← getLCtx).getFVarIds.filter (· != fact.fvarId)
    try
      match ← simpGoal goal ctx (fvarIdsToSimp := others) with
      | (none, _) => replaceMainGoal []
      | (some (_, goal'), _) => replaceMainGoal [goal']
    catch _ => pure ()

/-- The least numeral of a Core term that `generalizeNumerals` replaces by a variable. -/
def bigNumeral : Nat := 4096

/-- The first numeral of at least `bigNumeral` that a literal of the Core term in the goal holds. -/
def findBigNumeral : TacticM (Option Nat) := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  let isBig (t : Expr) : Bool :=
    t.isAppOfArity ``Core.Atom.lit 2 && ((t.getArg! 1).nat?.any (· ≥ bigNumeral))
  return (target.find? isBig).bind (·.getArg! 1 |>.nat?)

/-- Replace each numeral of at least `bigNumeral` that a literal of the Core term in the goal holds
by a variable `k`, in the goal and every hypothesis, with the fact `Eval.Lit n k` and the bounds of
`k` that the evaluation of a literal tests. The kernel checks the proof without multiplying by the
numeral: where a step of `simp` holds by definition, the kernel may evaluate the Core term, and it
computes `x * n` for a variable `x` by unfolding the multiplication `n` times. The last step of
`drive` puts the numerals back. -/
partial def generalizeNumerals : TacticM Unit := do
  let some n ← findBigNumeral | return
  let goal ← getMainGoal
  let goal ← goal.withContext do
    -- the hypotheses that state something of the numeral go into the goal first
    let numeral := mkNatLit n
    let hyps ← (← getLCtx).decls.toList.filterMap id |>.filterM fun d => do
      if d.isImplementationDetail then return false
      return ((← instantiateMVars d.type).find? (· == numeral)).isSome
    let (_, goal) ← goal.revert (hyps.map (·.fvarId)).toArray (preserveOrder := true)
    goal.withContext do
      let target ← instantiateMVars (← goal.getType)
      let abstracted ← kabstract target numeral
      let motive := Expr.lam `k (mkConst ``Nat) abstracted .default
      -- `Lit.intro` rather than an application of a lambda, which instantiating the proof would
      -- reduce, putting the numeral back into every step
      let newTy ← withLocalDeclD `k (mkConst ``Nat) fun k => do
        let lit ← mkAppM ``Millipede.Eval.Lit #[numeral, k]
        mkForallFVars #[k] (← mkArrow lit (abstracted.instantiate1 k))
      let next ← mkFreshExprSyntheticOpaqueMVar newTy
      goal.assign (mkApp3 (mkConst ``Millipede.Eval.Lit.intro) motive numeral next)
      let (_, g) ← next.mvarId!.introN 2 [`__mp_k, `__mp_lit]
      let (_, g) ← g.introNP hyps.length
      return g
  replaceMainGoal [goal]
  let (lit, k) := (mkIdent `__mp_lit, mkIdent `__mp_k)
  let bounds := [2 ^ 64, 2 ^ 32].filter (n < ·)
  for b in bounds do
    evalTactic (← `(tactic|
      have : $k < $(quote b) := by unfold Millipede.Eval.Lit at $lit:ident; subst $lit:ident; decide))
  generalizeNumerals

/-- Put back each numeral that `generalizeNumerals` replaced by a variable. -/
def restoreNumerals : TacticM Unit := do
  let lits ← withMainContext do
    (← getLCtx).decls.toList.filterMap id |>.filter (·.type.isAppOfArity ``Millipede.Eval.Lit 2)
      |>.mapM fun d => Term.exprToSyntax d.toExpr
  for h in lits do
    evalTactic (← `(tactic| try (unfold Millipede.Eval.Lit at $h:term; subst $h:term)))

/-- Whether the goal is the hypothesis of `Loop.eval_agrees` about one iteration. -/
def isStepsGoal : TacticM Bool := withMainContext do
  let target ← instantiateMVars (← getMainTarget)
  return target.isForall && (target.find? (·.isConstOf ``Millipede.Loop.StepAgrees)).isSome

/-- Start the proof of one iteration: introduce the counter, the carried state, the Core state
that holds it, and the fact `hnf` about the normal form's iteration. -/
def introStep : TacticM Unit := do
  let tacs : Array (TSyntax `tactic) := #[
    ← `(tactic| intro __mp_ctr __mp_s __mp_st __mp_lo __mp_hi __mp_hold __mp_step __mp_hnf),
    ← `(tactic| obtain ⟨__mp_c, __mp_w, __mp_n⟩ := __mp_st),
    ← `(tactic| obtain ⟨__mp_hc, __mp_hw⟩ := __mp_hold),
    ← `(tactic| try simp only at __mp_hc __mp_hw),
    ← `(tactic| subst __mp_hc __mp_hw),
    ← `(tactic| try simp only at __mp_hnf)]
  evalTactic (← `(tactic| ($tacs;*)))

/-- Prove the main goal by symbolic evaluation, within `fuel` splits. -/
partial def drive (fuel : Nat) (numerals : Bool) : TacticM Unit := do
  if fuel == 0 then throwError "the symbolic evaluation took too many steps"
  if mp.eval.trace.get (← getOptions) then
    IO.eprintln s!"mp_eval drives:\n{← ppGoal (← getMainGoal)}"
  if ← isStepsGoal then introStep
  let nf ← simpArgs nfLemmas
  let core ← simpArgs coreLemmas
  -- the normal form's facts
  evalTactic (← `(tactic| try simp only [$nf,*] at *))
  if (← getGoals).isEmpty then return
  let unsplit ← getMainGoal
  splitHyps
  evalTactic (← `(tactic| try subst_vars))
  -- the facts that a split gave, about a slice of a slice in particular, in the same form
  if (← getMainGoal) != unsplit then
    evalTactic (← `(tactic| try simp only [$nf,*] at *))
    if (← getGoals).isEmpty then return
  instantiateCalls
  instantiateEffects
  -- the Core term, with its large numerals as variables
  if numerals then generalizeNumerals
  evalTactic (← `(tactic| try simp [$core,*, *]))
  if (← getGoals).isEmpty then return
  let rest (gs : List MVarId) : TacticM Unit := do
    let mut left := []
    for g in gs do
      setGoals [g]
      drive (fuel - 1) numerals
      left := left ++ (← getGoals)
    setGoals left
  if ← loopStep then
    if mp.eval.trace.get (← getOptions) then IO.eprintln s!"mp_eval proves a loop"
    let gs ← getGoals
    rest gs
    return
  -- an index into a list written out takes each of its values in turn
  if let some (idx, len) ← findLiteralIndex then
    let i ← withMainContext (Term.exprToSyntax idx)
    -- the facts bound the index by the list's length, so it is one of the list's positions
    let cases ← (List.range (len - 1)).foldrM (init := ← `($i = $(quote (len - 1))))
      fun k acc => `($i = $(quote k) ∨ $acc)
    let hk := mkIdent `__mp_hk
    -- `omega` does not read an index of type `usize`, which `grind` does
    evalTactic (← `(tactic| rcases (by first | omega | grind : $cases) with $hk | $hk))
    let mut goals := []
    for g in ← getGoals do
      setGoals [g]
      evalTactic (← `(tactic| repeat' rcases $hk:ident with $hk | $hk))
      for g' in ← getGoals do
        setGoals [g']
        let some fact ← g'.withContext do
            return (← getLCtx).findDeclRev? fun d =>
              if d.userName.eraseMacroScopes == `__mp_hk then some d.fvarId else none
          | goals := goals ++ [g']; continue
        simpWithFact fact (rewrite := true)
        goals := goals ++ (← getGoals)
    rest goals
    return
  if let some cond ← findIte then
    if mp.eval.trace.get (← getOptions) then
      IO.eprintln s!"mp_eval splits on {← withMainContext (ppExpr cond)} at fuel {fuel} in\n{← ppGoal (← getMainGoal)}"
    let (yes, no) ← (← getMainGoal).byCases cond `__mp_hp
    -- each case rewrites the goal and the other hypotheses with the condition, and keeps it; an
    -- equation of words or bytes is also read as one of their numbers, as the Core term has it
    let inj? : Option Name := match cond.eq? with
      | some (ty, _, _) =>
        if ty.isConstOf ``UInt64 then some ``UInt64.toNat_inj
        else if ty.isConstOf ``UInt8 then some ``UInt8.toNat_inj else none
      | none => none
    let mut cases := []
    for (case, positive) in [(yes, true), (no, false)] do
      setGoals [case.mvarId]
      simpWithFact case.fvarId
      if mp.eval.trace.get (← getOptions) then
        for g in ← getGoals do IO.eprintln s!"mp_eval case:\n{← ppGoal g}"
      if let some inj := inj? then
       if let [g] ← getGoals then
        let hp ← g.withContext (Term.exprToSyntax (mkFVar case.fvarId))
        let hn := mkIdent `__mp_hn
        let inj := mkCIdent inj
        let fact ← if positive then `(tactic| have $hn:ident := congrArg (·.toNat) $hp)
          else `(tactic| have $hn:ident := fun h => $hp (Iff.mp $inj h))
        evalTactic fact
        evalTactic (← `(tactic| try simp only [$(← simpArgs nfLemmas),*] at $hn:ident))
        if let [g] ← getGoals then
          let some fact ← g.withContext do
              return (← getLCtx).findDeclRev? fun d =>
                if d.userName.eraseMacroScopes == `__mp_hn then some d.fvarId else none
            | pure ()
          simpWithFact fact
      cases := cases ++ (← getGoals)
    rest cases
    return
  -- what is left compares encodings of values
  if mp.eval.trace.get (← getOptions) then
    IO.eprintln s!"mp_eval closes:\n{← ppGoal (← getMainGoal)}"
  let close ← simpArgs (coreLemmas ++ closeLemmas)
  restoreNumerals
  evalTactic (← `(tactic| first
    | done
    | (simp_all [$close,*]; done)
    | (simp_all [$close,*]; omega)
    | (simp_all [$close,*]; grind)
    | grind))

/-- `mp_split_hyps` takes apart every hypothesis that is a conjunction or an existential. -/
elab "mp_split_hyps" : tactic => splitHyps

/-- Whether a hypothesis is a fact about the result of a join, `x = some r`, which `Spec.bind_ite`
and `Effect.bindJoin_triple` give. -/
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
  let goal ← getMainGoal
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
  | (none, _) => replaceMainGoal []
  | (some (_, goal), _) => replaceMainGoal [goal]

/-- `mp_eval` proves a goal about a Core term from facts about the normal form by symbolic
evaluation. -/
elab "mp_eval" : tactic => do
  -- with its large numerals as variables when it has any, else, or when that fails, as it is
  if (← findBigNumeral).isSome then
    let saved ← saveState
    try
      drive 64 true
      if (← getGoals).isEmpty then return
    catch ex =>
      if mp.eval.trace.get (← getOptions) then
        IO.eprintln s!"mp_eval with numerals as variables failed: {← ex.toMessageData.toString}"
    saved.restore
  drive 64 false

end Millipede.Meta.Denote
