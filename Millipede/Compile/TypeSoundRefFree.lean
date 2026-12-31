module

public import Millipede.Compile.TypeSoundFn

/-!
# A checked function gives back no reference when passed none

`fn_refFree` proves that a function passing the type and borrow checks gives back no reference
when passed none and its callees do the same (`Inline.RefFree`).

The proof uses the borrow checker's invariant `Borrow.NoAlias.keeps_all` along the body's run:
- `ret_from` shows by `Exp.eval_hoare` that any early `return v` comes from a checked visit
  `cv ∈ cvisits` of `.ret a` whose atom evaluates to `v` under the same result type.
- `entryCells_targets` and `finalValues_refFree` connect target-cell invariants to the exclusive
  final values read back by `finalValues`.
- `fn_refFree` combines normal completion and early return in one pass over the body's outcome.
-/

namespace Millipede.TypeSound

open Millipede.Core
open Millipede.Borrow.NoAlias (refFree cvisits CVisit Ghost visitIterate armAt)
open Millipede.Lower (callSites)

/-- Evidence that a checked visit `cv` is a `return a` evaluating to `v` under `g`'s result type.
This is proof-only evidence. -/
private structure RetVisit (ctx : Ctx) (g : Ghost) (v : Val) (cv : CVisit) (a : Atom) : Prop where
  /-- the visited expression is `.ret a` -/
  isRet : cv.visit.exp = .ret a
  /-- evaluating `a` in the visit's store yields `v` -/
  evals : a.eval ctx.width cv.visit.state.cells = some v
  /-- the ghost checker context preserves the function's result type -/
  sameResult : cv.ghost.ctx.result = g.ctx.result

/-- Every returning run of `e` is witnessed by a `RetVisit` in `cvisits`. -/
private def RetFrom (ctx : Ctx) (e : Exp) : Prop :=
  ∀ g st v st',
    e.eval ctx st = some ⟨.ret v, st'⟩ → ∃ cv ∈ cvisits ctx g e st, ∃ a, RetVisit ctx g v cv a

/-- Lifts a `RetVisit` witness from a sub-expression's visit function into `cvs`. -/
private theorem ret_lift {ctx : Ctx} {g : Ghost} {cvs : List CVisit}
    {subVisits : Ghost → List CVisit} {o : Outcome}
    (sub : ∀ g' v st', o = ⟨.ret v, st'⟩ → ∃ cv ∈ subVisits g', ∃ a, RetVisit ctx g' v cv a) :
    (∃ inner : Ghost, (∀ cv ∈ subVisits inner, cv ∈ cvs) ∧ inner.ctx.result = g.ctx.result) →
      ∀ {v st'},
        (o = ⟨.ret v, st'⟩ ∨ o.pop = ⟨.ret v, st'⟩) → ∃ cv ∈ cvs, ∃ a, RetVisit ctx g v cv a := by
  intro embed v st' hEq
  obtain ⟨inner, within, sameRes⟩ := embed
  rcases o with ⟨sigB, stB⟩
  have hRet : sigB = .ret v := by
    rcases hEq with h | h <;> simp only [Outcome.pop, Outcome.mk.injEq] at h
    · exact h.1
    · exact h.1
  subst hRet
  obtain ⟨cv, member, hWitness⟩ := sub inner v stB rfl
  obtain ⟨a, rv⟩ := hWitness
  exact ⟨cv, within cv member, a, ⟨rv.isRet, rv.evals, rv.sameResult.trans sameRes⟩⟩

/-- Leaf obligation of `Exp.eval_hoare` for `ret_from`. -/
private theorem leaf_retFrom {ctx : Ctx} {e : Exp} {st : State} {out : Outcome}
    (isLeaf :
      match e with
      | .call .. | .letIn .. | .assign .. | .seq .. | .ite .. | .matchEnum .. | .switch .. |
        .loop .. => False
      | _ => True)
    (ran : e.eval ctx st = some out) :
    ∀ g v st', out = ⟨.ret v, st'⟩ → ∃ cv ∈ cvisits ctx g e st, ∃ a, RetVisit ctx g v cv a := by
  intro g v st' eq
  subst eq
  cases e with
  | ret a =>
    simp only [Exp.eval, Option.map_eq_some_iff] at ran
    obtain ⟨w, value, same⟩ := ran
    simp only [Outcome.mk.injEq, Signal.ret.injEq] at same
    obtain ⟨rfl, -⟩ := same
    exact ⟨⟨⟨.ret a, st⟩, g⟩, by simp [cvisits], a, ⟨rfl, value, rfl⟩⟩
  | call c s a => exact False.elim isLeaf
  | letIn t b body => exact False.elim isLeaf
  | assign p rhs => exact False.elim isLeaf
  | seq f s => exact False.elim isLeaf
  | ite c a b => exact False.elim isLeaf
  | matchEnum p arms => exact False.elim isLeaf
  | switch a cs arms dflt => exact False.elim isLeaf
  | loop ty lo hi lim body => exact False.elim isLeaf
  | _ =>
    simp only [Exp.eval] at ran
    (repeat' split at ran) <;> simp_all [Outcome.value]

/-- Inputs for the loop case of `ret_from`. This is data. -/
private structure LoopRetSite where
  /-- the loop counter scalar type -/
  ty : Scalar
  /-- the lower bound atom -/
  lo : Atom
  /-- the upper bound atom -/
  hi : Atom
  /-- the loop iteration limit -/
  limit : Nat
  /-- the loop body expression -/
  body : Exp
  /-- the ghost borrow-checker state at loop entry -/
  g : Ghost
  /-- the store state at loop entry -/
  st : State
  /-- the evaluated lower bound numeral -/
  loVal : Nat
  /-- the evaluated upper bound numeral -/
  hiVal : Nat
  /-- the loop's evaluation outcome -/
  out : Outcome

/-- Evidence for the loop case of `ret_from`. This is proof-only evidence. -/
private structure LoopRetPremises (ctx : Ctx) (s : LoopRetSite) : Prop where
  /-- `s.lo` evaluates to `s.loVal` -/
  gotL : s.lo.evalScalar ctx.width s.st.cells s.ty = some s.loVal
  /-- `s.hi` evaluates to `s.hiVal` -/
  gotH : s.hi.evalScalar ctx.width s.st.cells s.ty = some s.hiVal
  /-- the iteration count lies within `s.limit` -/
  small : s.hiVal - s.loVal ≤ s.limit
  /-- iterating the loop body produces `s.out` -/
  iter :
    Exp.iterate (fun i s' => (s.body.eval ctx (s'.push (.scalar s.ty i))).map Outcome.pop)
        (s.hiVal - s.loVal) s.loVal s.st.tick =
      some s.out

/-- Loop obligation of `Exp.eval_hoare` for `ret_from`, proved via `Exp.iterate_inv`. -/
private theorem loop_retFrom {ctx : Ctx} {s : LoopRetSite}
    (ihBody :
      ∀ {st' o},
        s.body.eval ctx st' = some o →
          ∀ g' v st'',
            o = ⟨.ret v, st''⟩ → ∃ cv ∈ cvisits ctx g' s.body st', ∃ a, RetVisit ctx g' v cv a)
    (pre : LoopRetPremises ctx s) :
    ∀ v st',
      s.out = ⟨.ret v, st'⟩ →
        ∃ cv ∈ cvisits ctx s.g (.loop s.ty s.lo s.hi s.limit s.body) s.st,
          ∃ a, RetVisit ctx s.g v cv a := by
  let bodyGhost : Ghost :=
    { s.g with
      ctx := { s.g.ctx.push (.scalar s.ty) .counter with inLoop := true },
      liveAfter :=
        s.g.liveAfter ++ Borrow.usedLevels s.g.ctx (.loop s.ty s.lo s.hi s.limit s.body) }
  let step := fun i (s' : State) => (s.body.eval ctx (s'.push (.scalar s.ty i))).map Outcome.pop
  let visit := fun i (s' : State) => cvisits ctx bodyGhost s.body (s'.push (.scalar s.ty i))
  let inv := fun rem counter s₀ =>
    ∀ cv ∈ visitIterate visit step rem counter s₀,
      cv ∈ cvisits ctx s.g (.loop s.ty s.lo s.hi s.limit s.body) s.st
  let post := fun o : Outcome =>
    ∀ v st',
      o = ⟨.ret v, st'⟩ →
        ∃ cv ∈ cvisits ctx s.g (.loop s.ty s.lo s.hi s.limit s.body) s.st,
          ∃ a, RetVisit ctx s.g v cv a
  refine Exp.iterate_inv (inv := inv) (post := post) ⟨?_, ?_, ?_, ?_⟩ ?_ pre.iter
  · intro ctr st0 hInv v st' eq
    cases eq
  · intro rem counter s₀ out' sub ran hsig cv mem
    apply sub
    rcases out' with ⟨sig', st'⟩
    have hStep : step counter s₀ = some ⟨sig', st'⟩ := ran
    simp only [visitIterate, List.mem_append, hStep]
    rcases hsig with rfl | ⟨_, rfl⟩
    · exact .inr mem
    · exact .inr mem
  · intro rem ctr st0 st1 hInv ran v st' eq
    cases eq
  · intro rem counter s₀ v st'' sub ran v' st' eq
    cases eq
    obtain ⟨outB, evalB, popEq⟩ := Option.map_eq_some_iff.mp ran
    exact
      ret_lift (g := s.g) (ihBody evalB)
        ⟨bodyGhost, fun cv m => sub cv (by simp [visitIterate, visit, m]), rfl⟩ (Or.inr popEq)
  · intro cv m
    simp [cvisits, pre.gotL, pre.gotH, pre.small, bodyGhost, visit, step, m]

/-- Every term returns as `RetFrom` says, by `Exp.eval_hoare`. -/
private theorem ret_from (ctx : Ctx) (e : Exp) : RetFrom ctx e := by
  intro g st v st' returned
  let P : Exp → State → Outcome → Prop := fun e st out =>
    ∀ g v st', out = ⟨.ret v, st'⟩ → ∃ cv ∈ cvisits ctx g e st, ∃ a, RetVisit ctx g v cv a
  have rules : EvalRules ctx P :=
    { leaf := leaf_retFrom, call := fun _hVals _hPass _hCall _hWb _ _ _ eq => (by cases eq),
      letIn := fun _ ihBody evalB evalBody g _ _ eq =>
        (by
          refine ret_lift (g := g) (ihBody evalBody) ?_ (Or.inr eq)
          simp only [cvisits, evalB]
          exact ⟨_, fun _ m => List.mem_cons_of_mem _ (List.mem_append_right _ m), rfl⟩),
      letInEarly := fun ihBound evalB _ g _ _ eq =>
        (by
          refine ret_lift (g := g) (ihBound evalB) ?_ (Or.inl eq)
          simp only [cvisits]
          exact ⟨_, fun _ m => List.mem_cons_of_mem _ (List.mem_append_left _ m), rfl⟩),
      assign := fun _ihR _evalR _resolved _written _ _ _ eq => (by cases eq),
      assignEarly := fun ihRhs evalR _ g _ _ eq =>
        (by
          refine ret_lift (g := g) (ihRhs evalR) ?_ (Or.inl eq)
          simp only [cvisits]
          exact ⟨_, fun _ m => List.mem_cons_of_mem _ m, rfl⟩),
      seq := fun _ ihSecond evalF evalS g _ _ eq =>
        ret_lift (g := g) (ihSecond evalS) ⟨g, fun _ m => by simp [cvisits, evalF, m], rfl⟩
          (Or.inl eq),
      seqEarly := fun ihFirst evalF _ g _ _ eq =>
        (by
          refine ret_lift (g := g) (ihFirst evalF) ?_ (Or.inl eq)
          simp only [cvisits]
          exact ⟨_, fun _ m => List.mem_cons_of_mem _ (List.mem_append_left _ m), rfl⟩),
      iteTrue := fun ihThen isTrue evalA g _ _ eq =>
        ret_lift (g := g) (ihThen evalA) ⟨g, fun _ m => by simp [cvisits, isTrue, m], rfl⟩
          (Or.inl eq),
      iteFalse := fun ihElse isFalse evalB g _ _ eq =>
        ret_lift (g := g) (ihElse evalB) ⟨g, fun _ m => by simp [cvisits, isFalse, m], rfl⟩
          (Or.inl eq),
      matchEnum := fun ihArm resolved got found evalA g _ _ eq =>
        (by
          refine ret_lift (g := g) (ihArm evalA) ?_ (Or.inr eq)
          simp only [cvisits, resolved, got, Borrow.NoAlias.cvisitArm_eq, armAt, found]
          exact ⟨_, fun _ m => List.mem_cons_of_mem _ m, rfl⟩),
      switchCase := fun ihArm gotN first found evalA g _ _ eq =>
        ret_lift (g := g) (ihArm evalA)
          ⟨g, fun _ m => by
            simp [cvisits, gotN, first, Borrow.NoAlias.cvisitArm_eq, armAt, found, m], rfl⟩
          (Or.inl eq),
      switchDefault := fun ihDflt gotN none' evalD g _ _ eq =>
        ret_lift (g := g) (ihDflt evalD) ⟨g, fun _ m => by simp [cvisits, gotN, none', m], rfl⟩
          (Or.inl eq),
      loop := fun {ty lo hi limit body st loVal hiVal out} ihBody gotL gotH small iter g w st' eq =>
        loop_retFrom (s := ⟨ty, lo, hi, limit, body, g, st, loVal, hiVal, out⟩) ihBody
          ⟨gotL, gotH, small, iter⟩ w st' eq }
  exact Exp.eval_hoare rules e st ⟨.ret v, st'⟩ returned g v st' rfl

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

/-- Normal-completion case of `fn_refFree`: target cells and final value are reference-free. -/
private theorem fn_refFree_normal {ctx : Ctx} {f : Fn} {tyB : Option Ty}
    (chk : CheckedFn ctx.width f tyB) :
    ∀ {n : Nat} {v : Val} {st : State},
      (Ghost.entry ctx.width (callSites f.body) f n).post f.body ⟨.normal v, st⟩ →
        (∀ lvl < n, (st.cellAt lvl).all refFree = true) ∧ refFree v = true := by
  intro n v st post
  let g := Ghost.entry ctx.width (callSites f.body) f n
  obtain ⟨ty, _, hNormal⟩ := Borrow.NoAlias.post_normal.mp post
  obtain ⟨typedB, -, inv⟩ := hNormal
  rw [show g.ctx = entryCheck f ctx.width by simp [g, Ghost.entry, entryCheck],
    chk.bodyTyped] at typedB
  have noRef : Lower.Ty.holdsRef ty = false := by
    rw [chk.resultEq ty (Except.ok.inj typedB)]
    exact chk.resultNoRef
  have len := inv.len
  simp [Ghost.value, Ghost.pushed, Ghost.pushVar, State.push, Check.Ctx.push, Ghost.entry] at len
  refine
    ⟨fun lvl lt => by
      have h := inv.targets lvl lt
      rwa [Borrow.NoAlias.cellAt_push, ite_eq_right (by omega : lvl ≠ st.cells.length)] at h,
      Borrow.NoAlias.refFree_of_shapeOk noRef (inv.shapes _ _ v (Ghost.varTy_pushed_top g _) ?_)⟩
  simp [Borrow.NoAlias.cellAt_push, Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, g,
    Ghost.entry]
  omega

/-- A checked function gives back no reference when passed none when its callees do the same:
the borrow checker's invariant holds at its end, where the target cells hold no reference, and
the value it finishes with or returns has the shape of its result type, which holds none. -/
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
  let g := Ghost.entry ctx.width (callSites f.body) f entry.targets.length
  have keeps :=
    Borrow.NoAlias.keeps_all ctx f.body g _ premises.calleesRefFree
      (Borrow.NoAlias.entry_good ⟨ctx, _, f, passed, world⟩
        ⟨premises.checked, premises.borrowed, free, premises.calleesRefFree⟩ entryIs)
  obtain ⟨targetsFree, resultFree⟩ :
    (∀ lvl < entry.targets.length, (out.state.cellAt lvl).all refFree = true) ∧
      refFree result = true :=
    by
    rcases out with ⟨signal, st⟩
    cases signal <;> simp only [Signal.result, reduceCtorEq, Option.some.injEq] at resultIs
    case normal v =>
      subst resultIs
      exact fn_refFree_normal chk (keeps.2 _ evalBody)
    case ret v =>
      subst resultIs
      have post := keeps.2 _ evalBody
      have inv := Ghost.inv_iff.mp (by rwa [Borrow.NoAlias.post_exit (by simp)] at post)
      obtain ⟨cv, member, hRet⟩ := ret_from ctx f.body g _ v st evalBody
      obtain ⟨a, rv⟩ := hRet
      have good := Borrow.NoAlias.good_iff.mp (keeps.1 cv member)
      obtain ⟨_, typedRet⟩ := good.typed
      rw [rv.isRet] at typedRet
      have atomTy := Lower.Sim.typed_ret typedRet
      rw [rv.sameResult] at atomTy
      exact
        ⟨inv.targets,
          Borrow.NoAlias.refFree_of_shapeOk chk.resultNoRef
            (Borrow.NoAlias.shapeOk_atom
              ⟨cv.ghost, cv.ghost.liveAfter ++ Borrow.usedLevels cv.ghost.ctx cv.visit.exp,
                cv.visit.state, ctx.width, a, f.sig.result, v⟩
              good.inv atomTy rv.evals)⟩
  exact
    ⟨resultFree,
      finalValues_refFree
        (fun k lt => by
          rw [Nat.zero_add]
          exact targetsFree k (by rwa [entryCells_targets entryIs]))
        finalsIs⟩

end Millipede.TypeSound
