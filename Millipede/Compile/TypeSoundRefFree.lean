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

/-- A run of a term that returns a value returns it at a visit of `return` an atom of that value,
whose checker's state has the term's result type. This is a `Prop`. -/
@[expose] public def RetFrom (ctx : Ctx) (e : Exp) : Prop :=
  ∀ g st v st',
    e.eval ctx st = some ⟨.ret v, st'⟩ →
      ∃ cv ∈ cvisits ctx g e st,
        ∃ a,
          cv.visit.exp = .ret a ∧
            a.eval ctx.width cv.visit.state.cells = some v ∧ cv.ghost.ctx.result = g.ctx.result

/-- Every arm of a list returns as `RetFrom` says. This is a `Prop`. -/
@[expose] public def ArmsRetFrom (ctx : Ctx) : ExpList → Prop
  | .nil => True
  | .cons arm rest => RetFrom ctx arm ∧ ArmsRetFrom ctx rest

public theorem ArmsRetFrom.at {ctx : Ctx} :
    ∀ {arms : ExpList} {k : Nat} {arm : Exp},
      ArmsRetFrom ctx arms → armAt arms k = some arm → RetFrom ctx arm
  | .cons _ _, 0, _, ok, found => by
    cases found; exact ok.1
  | .cons _ rest, k + 1, _, ok, found => ArmsRetFrom.at (arms := rest) (k := k) ok.2 found
  | .nil, _, _, _, found => by simp [armAt] at found

/-- A term without `return` never returns. -/
private theorem retFrom_noRet {ctx : Ctx} {e : Exp} (plain : Inline.noRet e = true) : RetFrom ctx e := by
  intro g st v st' returned
  have same := Inline.noRet_eval ctx e st plain
  rw [returned] at same
  simp [Inline.unretOutcome, Inline.unretSignal] at same

/-- What a part of a term returns, at a visit of the part with the same result type, the term
returns. -/
public theorem RetFrom.part {ctx : Ctx} {e : Exp} {g : Ghost} {st' : State} {v : Val} {out : State}
    {cvs : List CVisit} (ok : RetFrom ctx e) (returned : e.eval ctx st' = some ⟨.ret v, out⟩)
    (g' : Ghost) (within : ∀ cv ∈ cvisits ctx g' e st', cv ∈ cvs)
    (result : g'.ctx.result = g.ctx.result) :
    ∃ cv ∈ cvs,
      ∃ a,
        cv.visit.exp = .ret a ∧
          a.eval ctx.width cv.visit.state.cells = some v ∧ cv.ghost.ctx.result = g.ctx.result := by
  obtain ⟨cv, member, a, isRet, value, same⟩ := ok g' st' v out returned
  exact ⟨cv, within cv member, a, isRet, value, same.trans result⟩

private theorem letIn_retFrom {ctx : Ctx} {ty : Ty} {bound body : Exp} (okBound : RetFrom ctx bound)
    (okBody : RetFrom ctx body) : RetFrom ctx (.letIn ty bound body) := by
  intro g st v st' returned; simp only [Exp.eval] at returned
  cases evalB : bound.eval ctx st.tick with
  | none => simp [evalB] at returned
  | some outB =>
    rcases outB with ⟨signal, st''⟩
    cases signal <;>
      simp only [evalB, Option.some.injEq, Outcome.mk.injEq, reduceCtorEq, Signal.ret.injEq,
        Option.map_eq_some_iff, false_and] at returned
    · obtain ⟨⟨_, _⟩, evalBody, same⟩ := returned
      simp only [Outcome.pop, Outcome.mk.injEq] at same; obtain ⟨rfl, -⟩ := same
      apply okBody.part evalBody
      · intro _ m; simp only [cvisits, evalB];
        exact List.mem_cons_of_mem _ (List.mem_append_right _ m)
      · rfl
    · obtain ⟨rfl, rfl⟩ := returned
      apply okBound.part evalB
      · intro _ m; simp only [cvisits]; exact List.mem_cons_of_mem _ (List.mem_append_left _ m)
      · rfl

private theorem assign_retFrom {ctx : Ctx} {p : Place} {rhs : Exp} (okRhs : RetFrom ctx rhs) :
    RetFrom ctx (.assign p rhs) := by
  intro g st v st' returned; simp only [Exp.eval] at returned
  cases evalR : rhs.eval ctx st.tick with
  | none => simp [evalR] at returned
  | some outR =>
    rcases outR with ⟨signal, st''⟩
    cases signal <;>
      simp only [evalR, Option.some.injEq, Outcome.mk.injEq, reduceCtorEq, Signal.ret.injEq,
        false_and] at returned
    · split at returned <;> simp [Outcome.value] at returned
    · obtain ⟨rfl, rfl⟩ := returned
      apply okRhs.part evalR
      · intro _ m; simp only [cvisits]; exact List.mem_cons_of_mem _ m
      · rfl

private theorem seq_retFrom {ctx : Ctx} {first second : Exp} (okFirst : RetFrom ctx first)
    (okSecond : RetFrom ctx second) : RetFrom ctx (.seq first second) := by
  intro g st v st' returned; simp only [Exp.eval] at returned
  cases evalF : first.eval ctx st.tick with
  | none => simp [evalF] at returned
  | some outF =>
    rcases outF with ⟨signal, st''⟩
    cases signal <;>
      simp only [evalF, Option.some.injEq, Outcome.mk.injEq, reduceCtorEq, Signal.ret.injEq,
        false_and] at returned
    · exact okSecond.part returned _ (fun _ m => by simp [cvisits, evalF, m]) rfl
    · obtain ⟨rfl, rfl⟩ := returned
      apply okFirst.part evalF
      · intro _ m; simp only [cvisits]; exact List.mem_cons_of_mem _ (List.mem_append_left _ m)
      · rfl

private theorem ite_retFrom {ctx : Ctx} {cond : Atom} {thenBranch elseBranch : Exp}
    (okThen : RetFrom ctx thenBranch) (okElse : RetFrom ctx elseBranch) :
    RetFrom ctx (.ite cond thenBranch elseBranch) := by
  intro g st v st' returned; simp only [Exp.eval] at returned
  split at returned
  · rename_i isTrue; exact okThen.part returned _ (fun _ m => by simp [cvisits, isTrue, m]) rfl
  · rename_i isFalse; exact okElse.part returned _ (fun _ m => by simp [cvisits, isFalse, m]) rfl
  · cases returned

private theorem matchEnum_retFrom {ctx : Ctx} {scrut : Place} {arms : ExpList}
    (okArms : ArmsRetFrom ctx arms) : RetFrom ctx (.matchEnum scrut arms) := by
  intro g st v st' returned; simp only [Exp.eval] at returned
  split at returned <;> try cases returned
  rename_i path resolved
  split at returned <;> try cases returned
  rename_i tag payload got
  obtain ⟨⟨_, _⟩, evalArms, same⟩ := Option.map_eq_some_iff.mp returned
  rw [Borrow.NoAlias.evalArm_eq] at evalArms
  cases found : armAt arms tag with
  | none => simp [found] at evalArms
  | some arm =>
    simp only [found, Option.bind_some] at evalArms
    simp only [Outcome.pop, Outcome.mk.injEq] at same; obtain ⟨rfl, -⟩ := same
    apply (okArms.at found).part evalArms
    · intro _ m; simp only [cvisits, resolved, got, Borrow.NoAlias.cvisitArm_eq, found]
      exact List.mem_cons_of_mem _ m
    · rfl

private theorem switch_retFrom {ctx : Ctx} {scrut : Atom} {cases : List Nat} {arms : ExpList} {dflt : Exp}
    (okArms : ArmsRetFrom ctx arms) (okDflt : RetFrom ctx dflt) :
    RetFrom ctx (.switch scrut cases arms dflt) := by
  intro g st v st' returned; simp only [Exp.eval] at returned
  split at returned <;> try cases returned
  rename_i n gotN
  split at returned
  · rename_i k first
    rw [Borrow.NoAlias.evalArm_eq] at returned
    cases found : armAt arms k with
    | none => simp [found] at returned
    | some arm =>
      simp only [found, Option.bind_some] at returned
      apply (okArms.at found).part returned
      · intro _ m; simp only [cvisits, gotN, first, Borrow.NoAlias.cvisitArm_eq, found]
        exact List.mem_cons_of_mem _ m
      · rfl
  · rename_i none
    exact okDflt.part returned _ (fun _ m => by simp [cvisits, gotN, none, m]) rfl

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
          ∃ a,
            cv.visit.exp = .ret a ∧
              a.eval ctx.width cv.visit.state.cells = some v ∧
              cv.ghost.ctx.result = g.ctx.result := by
    intro count
    induction count with
    | zero =>
      intro counter st₀ done; cases done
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
          refine okBody.part evalBody bodyGhost (fun cv member => ?_) rfl
          simp only [visitIterate, evalBody, Option.map_some]
          exact List.mem_append_left _ member
        all_goals
          obtain ⟨cv, member, rest⟩ := more _ _ step
          exact ⟨cv, by simp [visitIterate, evalBody, Outcome.pop, member], rest⟩
  obtain ⟨cv, member, rest⟩ := iterated _ _ _ returned
  exact ⟨cv, by simp [cvisits, gotL, gotH, small, bodyGhost, member], rest⟩

mutual
/-- Every term returns as `RetFrom` says, by structural induction on the term. -/
private theorem ret_from (ctx : Ctx) : (e : Exp) → RetFrom ctx e
  | .ret a => fun g st v st' returned => by
    simp only [Exp.eval, Option.map_eq_some_iff] at returned
    obtain ⟨w, value, same⟩ := returned
    simp only [Outcome.mk.injEq, Signal.ret.injEq] at same; obtain ⟨rfl, -⟩ := same
    exact ⟨⟨⟨.ret a, st⟩, g⟩, by simp [cvisits], a, rfl, value, rfl⟩
  | .letIn _ bound body => letIn_retFrom (ret_from ctx bound) (ret_from ctx body)
  | .assign _ rhs => assign_retFrom (ret_from ctx rhs)
  | .seq first second => seq_retFrom (ret_from ctx first) (ret_from ctx second)
  | .ite _ thenBranch elseBranch => ite_retFrom (ret_from ctx thenBranch) (ret_from ctx elseBranch)
  | .matchEnum _ arms => matchEnum_retFrom (arms_retFrom ctx arms)
  | .switch _ _ arms dflt => switch_retFrom (arms_retFrom ctx arms) (ret_from ctx dflt)
  | .loop _ _ _ _ body => loop_retFrom (ret_from ctx body)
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
    simp only [entryCells, Option.some.injEq] at made; subst made; rfl
  | ty :: tys, v :: vs, next, e, made => by
    simp only [entryCells] at made
    split at made <;> simp only [Option.map_eq_some_iff, reduceCtorEq] at made <;>
      obtain ⟨later, laterIs, rfl⟩ := made <;>
      have := entryCells_targets laterIs
    · simp [List.filter_cons, Ty.isByRef, this]
    · simp [List.filter_cons, Ty.isByRef, this]
    · rename_i hRef hSlice _
      cases ty <;>
        first
        | (simp only [List.filter_cons, Ty.isByRef, Bool.false_eq_true, ↓reduceIte]; exact this)
        | exact absurd rfl (hRef _ _)
        | exact absurd rfl (hSlice _ _)
  | [], _ :: _, _, _, made | _ :: _, [], _, _, made => by simp [entryCells] at made

/-- The final values of target cells that hold no reference hold none. -/
private theorem finalValues_refFree {st : State} :
    ∀ {tys : List Ty} {next : Nat} {finals : List Val},
      (∀ k < (tys.filter Ty.isByRef).length, (st.cellAt (next + k)).all refFree = true) →
        finalValues st tys next = some finals → ∀ v ∈ finals, refFree v = true
  | [], _, finals, _, read => by
    simp only [finalValues, Option.some.injEq] at read; subst read; simp
  | ty :: tys, next, finals, free, read => by
    simp only [finalValues] at read
    cases byRef : ty.isByRef
    · simp only [byRef, Bool.false_eq_true, ↓reduceIte] at read
      exact finalValues_refFree (fun k lt => free k (by simpa [byRef] using lt)) read
    · have rest : ∀ fs, finalValues st tys (next + 1) = some fs → ∀ v ∈ fs, refFree v = true :=
        fun fs read' =>
        finalValues_refFree
          (fun k lt => by
            have :=
              free (k + 1)
                (by
                  simp [byRef]; omega)
            rwa [show next + (k + 1) = next + 1 + k by omega] at this)
          read'
      simp only [byRef, ↓reduceIte] at read
      split at read
      · split at read <;> cases read
        rename_i v later cell laterIs
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨by simpa [cell] using free 0 (by simp [byRef]), rest _ laterIs⟩
      · exact rest _ read

/-- **A checked function gives back no reference when passed none** when its callees do the
same: the borrow checker's invariant holds at its end, where the target cells hold no reference,
and the value it finishes with or returns has the shape of its result type, which holds none. -/
public theorem fn_refFree {ctx : Ctx} {f : Fn} (premises : FnPremises ctx f) :
    Inline.RefFree (f.meaning ctx) := by
  intro passed world r free called
  obtain ⟨⟨-, noRef⟩, tyB, typed, tyIs⟩ := checked_fn premises.checked
  simp only [Fn.meaning] at called
  split at called <;> try cases called
  rename_i entry entryIs
  split at called <;> try cases called
  rename_i out evalBody
  split at called <;> try cases called
  rename_i result finals resultIs finalsIs
  have prem : Borrow.NoAlias.Premises ctx (callSites f.body) f passed :=
    ⟨by
      rw [premises.width]; exact premises.checked, by
      rw [premises.width]; exact premises.borrowed, free, premises.calleesRefFree⟩
  let g := Ghost.entry ctx.width (callSites f.body) f entry.targets.length
  have keeps :=
    Borrow.NoAlias.keeps_all ctx f.body g _ prem.calleesRefFree
      (Borrow.NoAlias.entry_good ctx _ f passed world prem entryIs)
  have sameCtx : g.ctx = entryCheck f := by simp [g, Ghost.entry, entryCheck, premises.width]
  -- the target cells hold no reference at the end, nor what the body finishes with
  obtain ⟨targetsFree, resultFree⟩ :
    (∀ lvl < entry.targets.length, (out.state.cellAt lvl).all refFree = true) ∧
      refFree result = true :=
    by
    have post := keeps.2 out evalBody
    rcases out with ⟨signal, st⟩
    cases signal <;> simp only [Signal.result, reduceCtorEq, Option.some.injEq] at resultIs
    case normal v =>
      subst resultIs
      obtain ⟨ty, targets, typedB, -, inv⟩ := Borrow.NoAlias.post_normal.mp post
      rw [sameCtx, typed] at typedB
      cases typedB; cases tyIs ty rfl
      have len := inv.len
      simp [Ghost.value, Ghost.pushed, Ghost.pushVar, State.push, Check.Ctx.push, g,
        Ghost.entry] at len
      refine
        ⟨fun lvl lt => ?_,
          Borrow.NoAlias.refFree_of_shapeOk noRef
            (inv.shapes _ _ v (Ghost.varTy_pushed_top g _) ?_)⟩
      · have := inv.targets lvl lt
        rwa [Borrow.NoAlias.cellAt_push,
          ite_eq_right
            (by
              intro; omega)] at
          this
      · simp [Borrow.NoAlias.cellAt_push, Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push,
          g, Ghost.entry]
        omega
    case ret v =>
      subst resultIs
      have inv := Ghost.inv_iff.mp (by rwa [Borrow.NoAlias.post_exit (by simp)] at post)
      refine ⟨inv.targets, ?_⟩
      obtain ⟨⟨⟨e, at_⟩, gh⟩, member, a, isRet, value, sameResult⟩ :=
        ret_from ctx f.body g _ v st evalBody
      simp only at isRet value sameResult; subst isRet
      have good := Borrow.NoAlias.good_iff.mp (keeps.1 _ member)
      obtain ⟨_, typedRet⟩ := good.typed
      have atomTy := Lower.Sim.typed_ret typedRet
      rw [sameResult] at atomTy
      exact
        Borrow.NoAlias.refFree_of_shapeOk noRef (Borrow.NoAlias.shapeOk_atom good.inv atomTy value)
  refine ⟨resultFree, finalValues_refFree (fun k lt => ?_) finalsIs⟩
  rw [Nat.zero_add];
  exact
    targetsFree k
      (by
        rw [entryCells_targets entryIs]; exact lt)

end Millipede.TypeSound
