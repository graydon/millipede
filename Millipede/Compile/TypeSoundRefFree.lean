module

public import Millipede.Compile.TypeSoundFn
import Millipede.Compile.InlineProofs

/-!
# A checked function gives back no reference when passed none

`fn_refFree` proves that a function that passes the checks gives back no reference when it is
passed none and its callees do the same, `Inline.RefFree`, from the borrow checker's invariant
along the run: the target cells, which hold the final values, hold no reference, and a value the
body finishes with has the shape of the result type, which holds none. A returned value is an
atom of the result type at a visit of `return`, `ret_from`, whose cell has the shape of that type.
-/

namespace Millipede.TypeSound

open Millipede.Core
open Millipede.Borrow.NoAlias (refFree cvisits CVisit Ghost visitIterate armAt)
open Millipede.Lower (callSites)

/-- Evidence that a checked visit `cv` is a `return a` whose atom evaluates to `v` and whose ghost
checker context shares `g`'s result type. This is proof-only evidence. -/
public structure RetVisit (ctx : Ctx) (g : Ghost) (v : Val) (cv : CVisit) (a : Atom) : Prop where
  /-- the visited expression is `.ret a` -/
  isRet : cv.visit.exp = .ret a
  /-- evaluating `a` in the visit's store yields `v` -/
  evals : a.eval ctx.width cv.visit.state.cells = some v
  /-- the ghost checker context preserves the function's result type -/
  sameResult : cv.ghost.ctx.result = g.ctx.result

/-- A run of a term that returns a value returns it at a visit of `return` an atom of that value,
whose checker's state has the term's result type. This is a `Prop`. -/
@[expose]
public def RetFrom (ctx : Ctx) (e : Exp) : Prop :=
  ∀ g st v st',
    e.eval ctx st = some ⟨.ret v, st'⟩ → ∃ cv ∈ cvisits ctx g e st, ∃ a, RetVisit ctx g v cv a

/-- Every arm of a list returns as `RetFrom` says. This is a `Prop`. -/
@[expose]
public def ArmsRetFrom (ctx : Ctx) : ExpList → Prop
  | .nil => True
  | .cons arm rest => RetFrom ctx arm ∧ ArmsRetFrom ctx rest

/-- Selecting an arm from `ArmsRetFrom` yields `RetFrom` for that arm. -/
public theorem ArmsRetFrom.at {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      ArmsRetFrom ctx arms → armAt arms k = some arm → RetFrom ctx arm
  | .cons _ _, 0, _, ok, found => by
    cases found
    exact ok.1
  | .cons _ rest, k + 1, _, ok, found => ArmsRetFrom.at (arms := rest) (k := k) ok.2 found
  | .nil, _, _, _, found => by simp [armAt] at found

/-- A term without `return` never returns. -/
private theorem retFrom_noRet {ctx : Ctx} {e : Exp} (plain : Inline.noRet e = true) :
    RetFrom ctx e := by
  intro g st v st' returned
  have same := Inline.noRet_eval ctx e st plain
  rw [returned] at same
  simp [Inline.unretOutcome, Inline.unretSignal] at same

/-- Data describing a sub-expression return embedded into an enclosing visit list. This is data. -/
public structure RetPartSite where
  /-- the Core execution context -/
  ctx : Ctx
  /-- the sub-expression that returned -/
  exp : Exp
  /-- the outer ghost state -/
  outerGhost : Ghost
  /-- the store at entry to the sub-expression -/
  st : State
  /-- the returned value -/
  val : Val
  /-- the store after returning -/
  outSt : State
  /-- the enclosing visit list -/
  cvs : List CVisit

/-- Premises for lifting a `RetFrom` witness from a sub-expression into `s.cvs`. This is
proof-only evidence. -/
public structure RetPartPremises (s : RetPartSite) (innerGhost : Ghost) : Prop where
  /-- the sub-expression satisfies `RetFrom` -/
  ok : RetFrom s.ctx s.exp
  /-- evaluating the sub-expression returned `s.val` -/
  returned : s.exp.eval s.ctx s.st = some ⟨.ret s.val, s.outSt⟩
  /-- every visit of the sub-expression lies in `s.cvs` -/
  within : ∀ cv ∈ cvisits s.ctx innerGhost s.exp s.st, cv ∈ s.cvs
  /-- the inner ghost preserves the outer ghost's result type -/
  sameResult : innerGhost.ctx.result = s.outerGhost.ctx.result

/-- What a part of a term returns, at a visit of the part with the same result type, the term
returns. -/
public theorem RetFrom.part {s : RetPartSite} (innerGhost : Ghost)
    (pre : RetPartPremises s innerGhost) :
    ∃ cv ∈ s.cvs, ∃ a, RetVisit s.ctx s.outerGhost s.val cv a := by
  obtain ⟨cv, member, rest⟩ := pre.ok innerGhost s.st s.val s.outSt pre.returned
  obtain ⟨a, rv⟩ := rest
  exact ⟨cv, pre.within cv member, a, ⟨rv.isRet, rv.evals, rv.sameResult.trans pre.sameResult⟩⟩

/-- `RetFrom` for `.letIn`. -/
private theorem letIn_retFrom {ctx : Ctx} {ty : Ty} {bound body : Exp} (okBound : RetFrom ctx bound)
    (okBody : RetFrom ctx body) : RetFrom ctx (.letIn ty bound body) := by
  intro g st v st' returned
  simp only [Exp.eval] at returned
  cases evalB : bound.eval ctx st.tick with
  | none => simp [evalB] at returned
  | some outB =>
    rcases outB with ⟨signal, st''⟩
    cases signal <;>
      simp only [evalB, Option.some.injEq, Outcome.mk.injEq, reduceCtorEq, Signal.ret.injEq,
        Option.map_eq_some_iff, false_and] at returned
    · obtain ⟨outBody, evalBody, same⟩ := returned
      rcases outBody with ⟨sigBody, stBody⟩
      simp only [Outcome.pop, Outcome.mk.injEq] at same
      obtain ⟨rfl, -⟩ := same
      apply
        RetFrom.part (s :=
          ⟨ctx, body, g, st''.push _, v, stBody, cvisits ctx g (.letIn ty bound body) st⟩)
      apply RetPartPremises.mk okBody evalBody
      · intro _ m
        simp only [cvisits, evalB]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ m)
      · rfl
    · obtain ⟨rfl, rfl⟩ := returned
      apply
        RetFrom.part (s := ⟨ctx, bound, g, st.tick, _, _, cvisits ctx g (.letIn ty bound body) st⟩)
      apply RetPartPremises.mk okBound evalB
      · intro _ m
        simp only [cvisits]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ m)
      · rfl

/-- `RetFrom` for `.assign`. -/
private theorem assign_retFrom {ctx : Ctx} {p : Place} {rhs : Exp} (okRhs : RetFrom ctx rhs) :
    RetFrom ctx (.assign p rhs) := by
  intro g st v st' returned
  simp only [Exp.eval] at returned
  cases evalR : rhs.eval ctx st.tick with
  | none => simp [evalR] at returned
  | some outR =>
    rcases outR with ⟨signal, st''⟩
    cases signal <;>
      simp only [evalR, Option.some.injEq, Outcome.mk.injEq, reduceCtorEq, Signal.ret.injEq,
        false_and] at returned
    · split at returned <;> simp [Outcome.value] at returned
    · obtain ⟨rfl, rfl⟩ := returned
      apply RetFrom.part (s := ⟨ctx, rhs, g, st.tick, _, _, cvisits ctx g (.assign p rhs) st⟩)
      apply RetPartPremises.mk okRhs evalR
      · intro _ m
        simp only [cvisits]
        exact List.mem_cons_of_mem _ m
      · rfl

/-- `RetFrom` for `.seq`. -/
private theorem seq_retFrom {ctx : Ctx} {first second : Exp} (okFirst : RetFrom ctx first)
    (okSecond : RetFrom ctx second) : RetFrom ctx (.seq first second) := by
  intro g st v st' returned
  simp only [Exp.eval] at returned
  cases evalF : first.eval ctx st.tick with
  | none => simp [evalF] at returned
  | some outF =>
    rcases outF with ⟨signal, st''⟩
    cases signal <;>
      simp only [evalF, Option.some.injEq, Outcome.mk.injEq, reduceCtorEq, Signal.ret.injEq,
        false_and] at returned
    · exact
        RetFrom.part (s := ⟨ctx, second, g, st'', v, st', cvisits ctx g (.seq first second) st⟩) g
          ⟨okSecond, returned, fun _ m => by simp [cvisits, evalF, m], rfl⟩
    · obtain ⟨rfl, rfl⟩ := returned
      apply RetFrom.part (s := ⟨ctx, first, g, st.tick, _, _, cvisits ctx g (.seq first second) st⟩)
      apply RetPartPremises.mk okFirst evalF
      · intro _ m
        simp only [cvisits]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ m)
      · rfl

/-- `RetFrom` for `.ite`. -/
private theorem ite_retFrom {ctx : Ctx} {cond : Atom} {thenBranch elseBranch : Exp}
    (okThen : RetFrom ctx thenBranch) (okElse : RetFrom ctx elseBranch) :
    RetFrom ctx (.ite cond thenBranch elseBranch) := by
  intro g st v st' returned
  simp only [Exp.eval] at returned
  split at returned
  · rename_i isTrue
    exact
      RetFrom.part (s :=
        ⟨ctx, thenBranch, g, st.tick, v, st', cvisits ctx g (.ite cond thenBranch elseBranch) st⟩) g
        ⟨okThen, returned, fun _ m => by simp [cvisits, isTrue, m], rfl⟩
  · rename_i isFalse
    exact
      RetFrom.part (s :=
        ⟨ctx, elseBranch, g, st.tick, v, st', cvisits ctx g (.ite cond thenBranch elseBranch) st⟩) g
        ⟨okElse, returned, fun _ m => by simp [cvisits, isFalse, m], rfl⟩
  · cases returned

/-- `RetFrom` for `.matchEnum`. -/
private theorem matchEnum_retFrom {ctx : Ctx} {scrut : Place} {arms : ExpList}
    (okArms : ArmsRetFrom ctx arms) : RetFrom ctx (.matchEnum scrut arms) := by
  intro g st v st' returned
  simp only [Exp.eval] at returned
  split at returned <;> try cases returned
  rename_i path resolved
  split at returned <;> try cases returned
  rename_i tag payload got
  obtain ⟨outArm, evalArms, same⟩ := Option.map_eq_some_iff.mp returned
  rcases outArm with ⟨sigArm, stArm⟩
  rw [Borrow.NoAlias.evalArm_eq] at evalArms
  cases found : armAt arms tag with
  | none => simp [found] at evalArms
  | some arm =>
    simp only [found, Option.bind_some] at evalArms
    simp only [Outcome.pop, Outcome.mk.injEq] at same
    obtain ⟨rfl, -⟩ := same
    apply
      RetFrom.part (s :=
        ⟨ctx, arm, g, st.tick.push payload, v, stArm, cvisits ctx g (.matchEnum scrut arms) st⟩)
    apply RetPartPremises.mk (okArms.at found) evalArms
    · intro _ m
      simp only [cvisits, resolved, got, Borrow.NoAlias.cvisitArm_eq, found]
      exact List.mem_cons_of_mem _ m
    · rfl

/-- Scrutinee atom and case-value list of a `switch` expression for `switch_retFrom`. This is data. -/
private structure SwitchRetHead where
  /-- the scrutinee atom -/
  scrut : Atom
  /-- the case numerals matched by the arms -/
  cases : List Nat

/-- `RetFrom` for `.switch`. -/
private theorem switch_retFrom {ctx : Ctx} {hd : SwitchRetHead} {arms : ExpList} {dflt : Exp}
    (okArms : ArmsRetFrom ctx arms) (okDflt : RetFrom ctx dflt) :
    RetFrom ctx (.switch hd.scrut hd.cases arms dflt) := by
  intro g st v st' returned
  simp only [Exp.eval] at returned
  split at returned <;> try cases returned
  rename_i n gotN
  split at returned
  · rename_i k first
    rw [Borrow.NoAlias.evalArm_eq] at returned
    cases found : armAt arms k with
    | none => simp [found] at returned
    | some arm =>
      simp only [found, Option.bind_some] at returned
      exact
        RetFrom.part (s :=
          ⟨ctx, arm, g, st.tick, v, st', cvisits ctx g (.switch hd.scrut hd.cases arms dflt) st⟩) g
          ⟨okArms.at found, returned, fun _ m => by
            simp [cvisits, gotN, first, Borrow.NoAlias.cvisitArm_eq, found, m], rfl⟩
  · rename_i none
    exact
      RetFrom.part (s :=
        ⟨ctx, dflt, g, st.tick, v, st', cvisits ctx g (.switch hd.scrut hd.cases arms dflt) st⟩) g
        ⟨okDflt, returned, fun _ m => by simp [cvisits, gotN, none, m], rfl⟩

/-- `RetFrom` for `.loop`. -/
private theorem loop_retFrom {ctx : Ctx} {s : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (okBody : RetFrom ctx body) : RetFrom ctx (.loop s lo hi limit body) := by
  intro g st v st' returned
  simp only [Exp.eval] at returned
  split at returned <;> try cases returned
  rename_i l h gotL gotH
  split at returned <;> try cases returned
  rename_i small
  let bodyGhost : Ghost :=
    { g with
      ctx := { g.ctx.push (.scalar s) .counter with inLoop := true },
      liveAfter := g.liveAfter ++ Borrow.usedLevels g.ctx (.loop s lo hi limit body) }
  -- the iteration that returns is visited among the loop's iterations
  have iterated :
    ∀ count counter st₀,
      Exp.iterate (fun i s' => (body.eval ctx (s'.push (.scalar s i))).map Outcome.pop) count
            counter st₀ =
          some ⟨.ret v, st'⟩ →
        ∃
          cv ∈
            visitIterate (fun i s' => cvisits ctx bodyGhost body (s'.push (.scalar s i)))
              (fun i s' => (body.eval ctx (s'.push (.scalar s i))).map Outcome.pop) count counter
              st₀,
          ∃ a, RetVisit ctx g v cv a := by
    intro count
    induction count with
    | zero =>
      intro counter st₀ done
      cases done
    | succ count more =>
      intro counter st₀ step
      simp only [Exp.iterate] at step
      cases evalBody : body.eval ctx (st₀.push (.scalar s counter)) with
      | none => simp [evalBody] at step
      | some outBody =>
        rcases outBody with ⟨signal, st''⟩
        cases signal <;>
          simp only [evalBody, Option.map_some, Outcome.pop, Option.some.injEq, Outcome.mk.injEq,
            reduceCtorEq, Signal.ret.injEq, false_and] at step
        case ret =>
          obtain ⟨rfl, -⟩ := step
          refine
            RetFrom.part (s :=
              ⟨ctx, body, g, st₀.push (.scalar s counter), _, st'',
                visitIterate (fun i s' => cvisits ctx bodyGhost body (s'.push (.scalar s i)))
                  (fun i s' => (body.eval ctx (s'.push (.scalar s i))).map Outcome.pop) (count + 1)
                  counter st₀⟩)
              bodyGhost ⟨okBody, evalBody, ?_, rfl⟩
          intro cv member
          simp only [visitIterate, evalBody, Option.map_some]
          exact List.mem_append_left _ member
        all_goals
          obtain ⟨cv, member, rest⟩ := more _ _ step
          exact ⟨cv, by simp [visitIterate, evalBody, Outcome.pop, member], rest⟩
  obtain ⟨cv, member, rest⟩ := iterated (h - l) l st.tick returned
  exact ⟨cv, by simp [cvisits, gotL, gotH, small, bodyGhost, member], rest⟩

mutual
/-- Every term returns as `RetFrom` says, by structural induction on the term. -/
private theorem ret_from (ctx : Ctx) : (e : Exp) → RetFrom ctx e
  | .ret a => fun g st v st' returned => by
    simp only [Exp.eval, Option.map_eq_some_iff] at returned
    obtain ⟨w, value, same⟩ := returned
    simp only [Outcome.mk.injEq, Signal.ret.injEq] at same
    obtain ⟨rfl, -⟩ := same
    exact ⟨⟨⟨.ret a, st⟩, g⟩, by simp [cvisits], a, ⟨rfl, value, rfl⟩⟩
  | .letIn _ bound body => letIn_retFrom (ret_from ctx bound) (ret_from ctx body)
  | .assign _ rhs => assign_retFrom (ret_from ctx rhs)
  | .seq first second => seq_retFrom (ret_from ctx first) (ret_from ctx second)
  | .ite _ thenBranch elseBranch => ite_retFrom (ret_from ctx thenBranch) (ret_from ctx elseBranch)
  | .matchEnum _ arms => matchEnum_retFrom (arms_retFrom ctx arms)
  | .switch scrut cases arms dflt =>
    switch_retFrom (hd := ⟨scrut, cases⟩) (arms_retFrom ctx arms) (ret_from ctx dflt)
  | .loop _ lo hi _ body => loop_retFrom (ret_from ctx body)
  | .atom _ | .bin .. | .checked .. | .un .. | .read _ | .borrow .. | .borrow2 .. | .slice .. |
    .len _ | .mk .. | .ctor .. | .call .. | .brk | .cont => retFrom_noRet (by simp [Inline.noRet])
/-- Every arm of a list returns as `RetFrom` says. -/
private theorem arms_retFrom (ctx : Ctx) : (arms : ExpList) → ArmsRetFrom ctx arms
  | .nil => trivial
  | .cons arm rest => ⟨ret_from ctx arm, arms_retFrom ctx rest⟩
end

/-! ## The function -/

/-- An `entryCells` layout has one target cell per reference or slice parameter. -/
private theorem entryCells_targets :
    ∀ {tys : List Ty} {vs : List Val} {next : Nat} {e : EntryCells},
      entryCells tys vs next = some e → e.targets.length = (tys.filter Ty.isByRef).length
  | [], [], _, e, made => by
    simp only [entryCells, Option.some.injEq] at made
    subst made
    rfl
  | ty :: tys, v :: vs, next, e, made => by
    simp only [entryCells] at made
    split at made <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at made <;>
      obtain ⟨later, laterIs, rfl⟩ := made <;>
      have ih := entryCells_targets laterIs
    · simp [List.filter_cons, Ty.isByRef, ih]
    · simp [List.filter_cons, Ty.isByRef, ih]
    · rename_i hRef hSlice _
      cases ty with
      | ref _ _ => exact absurd rfl (hRef _ _)
      | slice _ _ => exact absurd rfl (hSlice _ _)
      | _ =>
        simp only [List.filter_cons, Ty.isByRef, Bool.false_eq_true, ↓reduceIte]
        exact ih
  | [], _ :: _, _, _, made | _ :: _, [], _, _, made => by simp [entryCells] at made

/-- The final values of target cells that hold no reference hold none. -/
private theorem finalValues_refFree {st : State} :
    ∀ {tys : List Ty} {next : Nat} {finals : List Val},
      (∀ k < (tys.filter Ty.isByRef).length, (st.cellAt (next + k)).all refFree = true) →
        finalValues st tys next = some finals → ∀ v ∈ finals, refFree v = true
  | [], _, finals, _, read => by
    simp only [finalValues, Option.some.injEq] at read
    subst read
    simp
  | ty :: tys, next, finals, free, read => by
    simp only [finalValues] at read
    cases byRef : ty.isByRef
    · simp only [byRef, Bool.false_eq_true, ↓reduceIte] at read
      exact finalValues_refFree (fun k lt => free k (by simpa [byRef] using lt)) read
    · have rest : ∀ fs, finalValues st tys (next + 1) = some fs → ∀ v ∈ fs, refFree v = true :=
        fun fs read' =>
        finalValues_refFree
          (fun k lt => by
            have hlt : k + 1 < ((ty :: tys).filter Ty.isByRef).length := by
              simp [byRef]
              omega
            simpa [Nat.add_assoc, Nat.add_comm 1] using free (k + 1) hlt)
          read'
      simp only [byRef, ↓reduceIte] at read
      split at read
      · split at read <;> cases read
        rename_i v later cell laterIs
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨by simpa [cell] using free 0 (by simp [byRef]), rest _ laterIs⟩
      · exact rest _ read

/-- Function execution data shared by `fn_refFree_normal` and `fn_refFree_ret`. This is data. -/
private structure FnRefFreeSite where
  /-- the evaluation context -/
  ctx : Ctx
  /-- the Core function -/
  fn : Fn
  /-- the checked body type -/
  tyB : Option Ty
  /-- the allocated entry cells -/
  entry : EntryCells
  /-- the starting world -/
  world : World
  /-- the returned or completed value -/
  val : Val
  /-- the store at body completion -/
  st : State

/-- Normal-completion case of `fn_refFree`: target cells and the returned value hold no
reference. -/
private theorem fn_refFree_normal {s : FnRefFreeSite} (chk : CheckedFn s.ctx.width s.fn s.tyB)
    (post :
      (Ghost.entry s.ctx.width (callSites s.fn.body) s.fn s.entry.targets.length).post s.fn.body
          ⟨.normal s.val, s.st⟩ =
        true) :
    (∀ lvl < s.entry.targets.length, (s.st.cellAt lvl).all refFree = true) ∧
      refFree s.val = true := by
  rcases s with ⟨ctx, fn, tyB, entry, world, val, st⟩
  dsimp only at chk post ⊢
  let g := Ghost.entry ctx.width (callSites fn.body) fn entry.targets.length
  have sameCtx : g.ctx = entryCheck fn ctx.width := by simp [g, Ghost.entry, entryCheck]
  obtain ⟨ty, targets, rest⟩ := Borrow.NoAlias.post_normal.mp post
  have typedB := rest.1
  have inv := rest.2.2
  rw [sameCtx, chk.bodyTyped] at typedB
  cases typedB
  cases chk.resultEq ty rfl
  have len := inv.len
  simp [Ghost.value, Ghost.pushed, Ghost.pushVar, State.push, Check.Ctx.push, Ghost.entry] at len
  refine
    ⟨fun lvl lt => ?_,
      Borrow.NoAlias.refFree_of_shapeOk chk.resultNoRef
        (inv.shapes _ _ val (Ghost.varTy_pushed_top g _) ?_)⟩
  · have h := inv.targets lvl lt
    have ne : lvl ≠ st.cells.length := by omega
    rwa [Borrow.NoAlias.cellAt_push, ite_eq_right ne] at h
  · simp [Borrow.NoAlias.cellAt_push, Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, g,
      Ghost.entry]
    omega

/-- Early-return case of `fn_refFree`: target cells and the returned value hold no reference. -/
private theorem fn_refFree_ret {s : FnRefFreeSite} (chk : CheckedFn s.ctx.width s.fn s.tyB)
    (keeps :
      (∀
          cv ∈
            Borrow.NoAlias.cvisits s.ctx
              (Ghost.entry s.ctx.width (callSites s.fn.body) s.fn s.entry.targets.length) s.fn.body
              ⟨s.entry.params.reverse ++ s.entry.targets.reverse, s.world, 0⟩,
          cv.good = true) ∧
        ∀ out,
          s.fn.body.eval s.ctx ⟨s.entry.params.reverse ++ s.entry.targets.reverse, s.world, 0⟩ =
              some out →
            (Ghost.entry s.ctx.width (callSites s.fn.body) s.fn s.entry.targets.length).post
                s.fn.body out =
              true)
    (evalBody :
      s.fn.body.eval s.ctx ⟨s.entry.params.reverse ++ s.entry.targets.reverse, s.world, 0⟩ =
        some ⟨.ret s.val, s.st⟩) :
    (∀ lvl < s.entry.targets.length, (s.st.cellAt lvl).all refFree = true) ∧
      refFree s.val = true := by
  let g := Ghost.entry s.ctx.width (callSites s.fn.body) s.fn s.entry.targets.length
  have post := keeps.2 ⟨.ret s.val, s.st⟩ evalBody
  have inv := Ghost.inv_iff.mp (by rwa [Borrow.NoAlias.post_exit (by simp)] at post)
  refine ⟨inv.targets, ?_⟩
  obtain ⟨cv, member, hret⟩ := ret_from s.ctx s.fn.body g _ s.val s.st evalBody
  obtain ⟨a, rv⟩ := hret
  have good := Borrow.NoAlias.good_iff.mp (keeps.1 cv member)
  obtain ⟨_, typedRet⟩ := good.typed
  rw [rv.isRet] at typedRet
  have atomTy := Lower.Sim.typed_ret typedRet
  rw [rv.sameResult] at atomTy
  exact
    Borrow.NoAlias.refFree_of_shapeOk chk.resultNoRef
      (Borrow.NoAlias.shapeOk_atom good.inv atomTy rv.evals)

/-- A checked function gives back no reference when passed none when its callees do the
same: the borrow checker's invariant holds at its end, where the target cells hold no reference,
and the value it finishes with or returns has the shape of its result type, which holds none. -/
public theorem fn_refFree {ctx : Ctx} {f : Fn} (premises : FnPremises ctx f) :
    Inline.RefFree (f.meaning ctx) := by
  intro passed world r free called
  obtain ⟨tyB, chk⟩ := checked_fn premises.checked
  simp only [Fn.meaning] at called
  split at called <;> try cases called
  rename_i entry entryIs
  split at called <;> try cases called
  rename_i out evalBody
  split at called <;> try cases called
  rename_i result finals resultIs finalsIs
  have prem : Borrow.NoAlias.Premises ctx (callSites f.body) f passed :=
    ⟨premises.checked, premises.borrowed, free, premises.calleesRefFree⟩
  let g := Ghost.entry ctx.width (callSites f.body) f entry.targets.length
  have keeps :=
    Borrow.NoAlias.keeps_all ctx f.body g _ prem.calleesRefFree
      (Borrow.NoAlias.entry_good ctx _ f passed world prem entryIs)
  obtain ⟨targetsFree, resultFree⟩ :
    (∀ lvl < entry.targets.length, (out.state.cellAt lvl).all refFree = true) ∧
      refFree result = true :=
    by
    rcases out with ⟨signal, st⟩
    cases signal <;> simp only [Signal.result, reduceCtorEq, Option.some.injEq] at resultIs
    case normal v =>
      subst resultIs
      exact fn_refFree_normal (s := ⟨ctx, f, tyB, entry, world, v, st⟩) chk (keeps.2 _ evalBody)
    case ret v =>
      subst resultIs
      exact fn_refFree_ret (s := ⟨ctx, f, tyB, entry, world, v, st⟩) chk keeps evalBody
  refine ⟨resultFree, finalValues_refFree (fun k lt => ?_) finalsIs⟩
  rw [Nat.zero_add]
  have ltTgt : k < entry.targets.length := by
    rw [entryCells_targets entryIs]
    exact lt
  exact targetsFree k ltTgt

end Millipede.TypeSound
