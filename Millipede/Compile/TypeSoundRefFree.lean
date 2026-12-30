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
public abbrev ArmsRetFrom (ctx : Ctx) : ExpList → Prop :=
  ExpList.Forall (RetFrom ctx)

/-- Selecting an arm from `ArmsRetFrom` yields `RetFrom` for that arm. -/
public theorem ArmsRetFrom.at {ctx : Ctx} {arms : ExpList} {k : Nat} {arm : Exp}
    (ok : ArmsRetFrom ctx arms) (found : armAt arms k = some arm) : RetFrom ctx arm :=
  ExpList.Forall.at ok found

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
  obtain ⟨cv, member, hWitness⟩ := pre.ok innerGhost s.st s.val s.outSt pre.returned
  obtain ⟨a, rv⟩ := hWitness
  exact ⟨cv, pre.within cv member, a, ⟨rv.isRet, rv.evals, rv.sameResult.trans pre.sameResult⟩⟩

/-- `RetFrom` for a loop iteration, proved with `Exp.iterate_inv`. -/
private theorem loop_retFrom {ctx : Ctx} {ty : Scalar} {lo hi : Atom} {limit : Nat} {body : Exp}
    (okBody : RetFrom ctx body) :
    ∀ {g : Ghost} {st : State} {loVal hiVal : Nat} {out : Outcome},
      lo.evalScalar ctx.width st.cells ty = some loVal →
        hi.evalScalar ctx.width st.cells ty = some hiVal →
        hiVal - loVal ≤ limit →
        Exp.iterate (fun i s' => (body.eval ctx (s'.push (.scalar ty i))).map Outcome.pop)
            (hiVal - loVal) loVal st.tick =
          some out →
        ∀ v st',
          out = ⟨.ret v, st'⟩ →
            ∃ cv ∈ cvisits ctx g (.loop ty lo hi limit body) st, ∃ a, RetVisit ctx g v cv a := by
  intro g st loVal hiVal out gotL gotH small iter
  let bodyGhost : Ghost :=
    { g with
      ctx := { g.ctx.push (.scalar ty) .counter with inLoop := true },
      liveAfter := g.liveAfter ++ Borrow.usedLevels g.ctx (.loop ty lo hi limit body) }
  let step := fun i (s' : State) => (body.eval ctx (s'.push (.scalar ty i))).map Outcome.pop
  let visit := fun i (s' : State) => cvisits ctx bodyGhost body (s'.push (.scalar ty i))
  let inv := fun rem counter s₀ =>
    ∀ cv ∈ visitIterate visit step rem counter s₀, cv ∈ cvisits ctx g (.loop ty lo hi limit body) st
  let post := fun o : Outcome =>
    ∀ v st',
      o = ⟨.ret v, st'⟩ →
        ∃ cv ∈ cvisits ctx g (.loop ty lo hi limit body) st, ∃ a, RetVisit ctx g v cv a
  refine Exp.iterate_inv (inv := inv) (post := post) ⟨?_, ?_, ?_, ?_⟩ ?_ iter
  · intro ctr s hInv v st' eq
    cases eq
  · intro rem counter s₀ out' sub ran hsig cv mem
    apply sub
    rcases out' with ⟨sig', st'⟩
    have hStep : step counter s₀ = some ⟨sig', st'⟩ := ran
    simp only [visitIterate, List.mem_append, hStep]
    rcases hsig with rfl | ⟨_, rfl⟩
    · exact .inr mem
    · exact .inr mem
  · intro rem ctr s st1 hInv ran v st' eq
    cases eq
  · intro rem counter s₀ v st'' sub ran v' st' eq
    cases eq
    obtain ⟨outB, evalB, popEq⟩ := Option.map_eq_some_iff.mp ran
    rcases outB with ⟨sigB, stB⟩
    simp only [Outcome.pop, Outcome.mk.injEq] at popEq
    obtain ⟨rfl, -⟩ := popEq
    refine
      RetFrom.part (s :=
        ⟨ctx, body, g, s₀.push (.scalar ty counter), v, stB,
          cvisits ctx g (.loop ty lo hi limit body) st⟩)
        bodyGhost ⟨okBody, evalB, fun cv m => sub cv (by simp [visitIterate, visit, m]), rfl⟩
  · intro cv m
    simp [cvisits, gotL, gotH, small, bodyGhost, visit, step, m]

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
  | _ =>
    first
    | exact False.elim isLeaf
    | exact retFrom_noRet (by simp [Inline.noRet]) g st v st' ran

/-- Popped sub-expression return step for `letIn` and `matchEnum` in `ret_from`. -/
private theorem ret_from_pop (ctx : Ctx) :
    ∀ {part : Exp} {stPart : State} {o : Outcome} {g : Ghost} {cvs : List CVisit} {inner : Ghost},
      (∀ {s out},
          part.eval ctx s = some out →
            ∀ g' v st',
              out = ⟨.ret v, st'⟩ → ∃ cv ∈ cvisits ctx g' part s, ∃ a, RetVisit ctx g' v cv a) →
        part.eval ctx stPart = some o →
        (∀ cv ∈ cvisits ctx inner part stPart, cv ∈ cvs) →
        inner.ctx.result = g.ctx.result →
        ∀ w st', o.pop = ⟨.ret w, st'⟩ → ∃ cv ∈ cvs, ∃ a, RetVisit ctx g w cv a := by
  intro part stPart o g cvs inner ih evalPart within sameRes w st' popEq
  rcases o with ⟨sigB, stB⟩
  simp only [Outcome.pop, Outcome.mk.injEq] at popEq
  obtain ⟨rfl, -⟩ := popEq
  exact
    RetFrom.part (s := ⟨ctx, part, g, stPart, w, stB, cvs⟩) inner
      ⟨fun g' s' v' s'' h => ih h g' v' s'' rfl, evalPart, within, sameRes⟩

/-- Direct sub-expression return step for non-popping constructors in `ret_from`. -/
private theorem ret_from_direct (ctx : Ctx) :
    ∀ {part : Exp} {stPart : State} {out : Outcome} {g : Ghost} {cvs : List CVisit} {inner : Ghost},
      (∀ {s o},
          part.eval ctx s = some o →
            ∀ g' v st',
              o = ⟨.ret v, st'⟩ → ∃ cv ∈ cvisits ctx g' part s, ∃ a, RetVisit ctx g' v cv a) →
        part.eval ctx stPart = some out →
        (∀ cv ∈ cvisits ctx inner part stPart, cv ∈ cvs) →
        inner.ctx.result = g.ctx.result →
        ∀ w st', out = ⟨.ret w, st'⟩ → ∃ cv ∈ cvs, ∃ a, RetVisit ctx g w cv a := by
  intro part stPart out g cvs inner ih evalPart within sameRes w st' eq
  subst eq
  exact
    RetFrom.part (s := ⟨ctx, part, g, stPart, w, st', cvs⟩) inner
      ⟨fun g' s' v' s'' h => ih h g' v' s'' rfl, evalPart, within, sameRes⟩

/-- Every term returns as `RetFrom` says, by `Exp.eval_hoare`. -/
private theorem ret_from (ctx : Ctx) (e : Exp) : RetFrom ctx e := by
  intro g st v st' returned
  refine
    Exp.eval_hoare (ctx := ctx) (P := fun e st out =>
      ∀ g v st', out = ⟨.ret v, st'⟩ → ∃ cv ∈ cvisits ctx g e st, ∃ a, RetVisit ctx g v cv a)
      ⟨leaf_retFrom, fun hVals hPass hCall hWb g w st' eq => (by cases eq), ?_, ?_,
        fun ihR evalR resolved written g w st' eq => (by cases eq), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_⟩
      e st ⟨.ret v, st'⟩ returned g v st' rfl
  · intro ty bound body st v st1 o _ ihBody evalB evalBody g
    apply ret_from_pop ctx ihBody evalBody
    · intro _ m
      simp only [cvisits, evalB]
      exact List.mem_cons_of_mem _ (List.mem_append_right _ m)
    · rfl
  · intro ty bound body st out ihBound evalB _ g
    apply ret_from_direct ctx ihBound evalB
    · intro _ m
      simp only [cvisits]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ m)
    · rfl
  · intro p rhs st out ihRhs evalR _ g
    apply ret_from_direct ctx ihRhs evalR
    · intro _ m
      simp only [cvisits]
      exact List.mem_cons_of_mem _ m
    · rfl
  · intro first second st v st1 out _ ihSecond evalF evalS g
    exact
      ret_from_direct ctx ihSecond evalS (inner := g) (fun _ m => by simp [cvisits, evalF, m]) rfl
  · intro first second st out ihFirst evalF _ g
    apply ret_from_direct ctx ihFirst evalF
    · intro _ m
      simp only [cvisits]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ m)
    · rfl
  · intro cond a b st out ihThen isTrue evalA g
    exact
      ret_from_direct ctx ihThen evalA (inner := g) (fun _ m => by simp [cvisits, isTrue, m]) rfl
  · intro cond a b st out ihElse isFalse evalB g
    exact
      ret_from_direct ctx ihElse evalB (inner := g) (fun _ m => by simp [cvisits, isFalse, m]) rfl
  · intro scrut arms st path tag payload arm o ihArm resolved got found evalA g
    apply ret_from_pop ctx ihArm evalA
    · intro _ m
      simp only [cvisits, resolved, got, Borrow.NoAlias.cvisitArm_eq, armAt, found]
      exact List.mem_cons_of_mem _ m
    · rfl
  · intro scrut cases arms dflt st n k arm out ihArm gotN first found evalA g
    exact
      ret_from_direct ctx ihArm evalA (inner := g)
        (fun _ m => by simp [cvisits, gotN, first, Borrow.NoAlias.cvisitArm_eq, armAt, found, m])
        rfl
  · intro scrut cases arms dflt st n out ihDflt gotN none' evalD g
    exact
      ret_from_direct ctx ihDflt evalD (inner := g) (fun _ m => by simp [cvisits, gotN, none', m])
        rfl
  · intro ty lo hi limit body st loVal hiVal out ihBody gotL gotH small iter g w st' eq
    exact loop_retFrom (fun g' s' v' s'' h => ihBody h g' v' s'' rfl) gotL gotH small iter w st' eq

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

/-- In the normal-completion case of `fn_refFree`, target cells and the returned value hold no
reference. -/
private theorem fn_refFree_normal {s : FnRefFreeSite} (chk : CheckedFn s.ctx.width s.fn s.tyB)
    (post :
      (Ghost.entry s.ctx.width (callSites s.fn.body) s.fn s.entry.targets.length).post s.fn.body
          ⟨.normal s.val, s.st⟩ =
        true) :
    (∀ lvl < s.entry.targets.length, (s.st.cellAt lvl).all refFree = true) ∧
      refFree s.val = true := by
  let g := Ghost.entry s.ctx.width (callSites s.fn.body) s.fn s.entry.targets.length
  have sameCtx : g.ctx = entryCheck s.fn s.ctx.width := by simp [g, Ghost.entry, entryCheck]
  obtain ⟨ty, targets, hNormal⟩ := Borrow.NoAlias.post_normal.mp post
  obtain ⟨typedB, -, inv⟩ := hNormal
  rw [sameCtx, chk.bodyTyped] at typedB
  have resEq : ty = s.fn.sig.result := chk.resultEq ty (Except.ok.inj typedB)
  have noRef : Lower.Ty.holdsRef ty = false := by
    rw [resEq]
    exact chk.resultNoRef
  have len := inv.len
  simp [Ghost.value, Ghost.pushed, Ghost.pushVar, State.push, Check.Ctx.push, Ghost.entry] at len
  refine
    ⟨fun lvl lt => ?_,
      Borrow.NoAlias.refFree_of_shapeOk noRef
        (inv.shapes _ _ s.val (Ghost.varTy_pushed_top g _) ?_)⟩
  · have h := inv.targets lvl lt
    have ne : lvl ≠ s.st.cells.length := by omega
    rwa [Borrow.NoAlias.cellAt_push, ite_eq_right ne] at h
  · simp [Borrow.NoAlias.cellAt_push, Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push, g,
      Ghost.entry]
    omega

/-- In the early-return case of `fn_refFree`, target cells and the returned value hold no
reference. -/
private theorem fn_refFree_ret {s : FnRefFreeSite} (chk : CheckedFn s.ctx.width s.fn s.tyB)
    (goodAll :
      ∀
        cv ∈
          Borrow.NoAlias.cvisits s.ctx
            (Ghost.entry s.ctx.width (callSites s.fn.body) s.fn s.entry.targets.length) s.fn.body
            ⟨s.entry.params.reverse ++ s.entry.targets.reverse, s.world, 0⟩,
        cv.good = true)
    (postAll :
      ∀ out,
        s.fn.body.eval s.ctx ⟨s.entry.params.reverse ++ s.entry.targets.reverse, s.world, 0⟩ =
            some out →
          (Ghost.entry s.ctx.width (callSites s.fn.body) s.fn s.entry.targets.length).post s.fn.body
              out =
            true)
    (evalBody :
      s.fn.body.eval s.ctx ⟨s.entry.params.reverse ++ s.entry.targets.reverse, s.world, 0⟩ =
        some ⟨.ret s.val, s.st⟩) :
    (∀ lvl < s.entry.targets.length, (s.st.cellAt lvl).all refFree = true) ∧
      refFree s.val = true := by
  let g := Ghost.entry s.ctx.width (callSites s.fn.body) s.fn s.entry.targets.length
  have post := postAll ⟨.ret s.val, s.st⟩ evalBody
  have inv := Ghost.inv_iff.mp (by rwa [Borrow.NoAlias.post_exit (by simp)] at post)
  refine ⟨inv.targets, ?_⟩
  obtain ⟨cv, member, hret⟩ := ret_from s.ctx s.fn.body g _ s.val s.st evalBody
  obtain ⟨a, rv⟩ := hret
  have good := Borrow.NoAlias.good_iff.mp (goodAll cv member)
  obtain ⟨_, typedRet⟩ := good.typed
  rw [rv.isRet] at typedRet
  have atomTy := Lower.Sim.typed_ret typedRet
  rw [rv.sameResult] at atomTy
  exact
    Borrow.NoAlias.refFree_of_shapeOk chk.resultNoRef
      (Borrow.NoAlias.shapeOk_atom
        ⟨cv.ghost, cv.ghost.liveAfter ++ Borrow.usedLevels cv.ghost.ctx cv.visit.exp,
          cv.visit.state, s.ctx.width, a, s.fn.sig.result, s.val⟩
        good.inv atomTy rv.evals)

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
      (Borrow.NoAlias.entry_good ⟨ctx, _, f, passed, world⟩ prem entryIs)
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
      exact fn_refFree_ret (s := ⟨ctx, f, tyB, entry, world, v, st⟩) chk keeps.1 keeps.2 evalBody
  refine ⟨resultFree, finalValues_refFree (fun k lt => ?_) finalsIs⟩
  rw [Nat.zero_add]
  have ltTgt : k < entry.targets.length := by
    rw [entryCells_targets entryIs]
    exact lt
  exact targetsFree k ltTgt

end Millipede.TypeSound
