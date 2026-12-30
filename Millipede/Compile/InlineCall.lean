module

public import Millipede.Compile.InlineFrame

/-!
# A substitute runs as its call

`statement` proves `Inline.Statement` from `statement_of_call` and `call_statement`. The
substitute for a call binds each argument passed by reference, a copy of the value each reference
points at, and the parameters, runs the callee's body under `Embed.Holds` via `eval_embed`, and
assigns the exclusive copies back through their references.

- Step-ignoring runs: `Runs`, `Runs.congr`, `Runs.same`, `Runs.letIn`, `Runs.seq`, `Runs.bindStep`,
  `bindRefs_runs`, `bindCopies_runs`, `bindParams_runs`, and `writeBacks_runs`.
- Call-site setup and layout: `CallSetup`, `Laid`, `laid_of_allRef`, `laid_of_slice`, and
  `runs_of_laid`.
- Headline theorem: `call_statement` and `statement`.
-/

namespace Millipede.Inline

open Millipede.Core
open Borrow.NoAlias (refFree)

/-! ## Step-ignoring runs and monadic binding combinators -/

/-- A term runs from every state with the cells and world of `st` to an outcome with the signal,
cells and world of `out`, whatever steps each counts. This is a `Prop`. -/
public def Runs (ctx : Ctx) (e : Exp) (st : State) (out : Core.Outcome) : Prop :=
  ∀ st', st.Same st' → ∃ out', e.eval ctx st' = some out' ∧ out.Same out'

private def dropOut (k : Nat) (out : Core.Outcome) : Core.Outcome :=
  { out with state := { out.state with cells := out.state.cells.drop k } }

private theorem dropOut_succ (k : Nat) (out : Core.Outcome) :
    (dropOut k out).pop = dropOut (k + 1) out := by
  simp only [dropOut, Outcome.pop, State.pop, List.tail_drop]

/-- A term runs alike from states with the same cells and world. -/
public theorem Runs.congr {ctx : Ctx} {e : Exp} {a b : State} {out : Core.Outcome}
    (runs : Runs ctx e b out) (same : a.Same b) : Runs ctx e a out := fun st' h =>
  runs st' ⟨same.1.symm.trans h.1, same.2.symm.trans h.2⟩

/-- A term that runs to an outcome runs to any outcome with the same signal, cells and world. -/
public theorem Runs.same {ctx : Ctx} {e : Exp} {st : State} {a b : Core.Outcome}
    (runs : Runs ctx e st a) (same : b.Same a) : Runs ctx e st b := fun st' sameSt =>
  let ⟨o, ran, sameO⟩ := runs st' sameSt
  ⟨o, ran, same.trans sameO⟩

private theorem Runs.of_eval {ctx : Ctx} {e : Exp} {st : State} {out out' : Core.Outcome}
    (ran : e.eval ctx st = some out) (same : out'.Same out) : Runs ctx e st out' := fun _ sameSt =>
  let ⟨o, ran', sameO⟩ := Exp.eval_same sameSt ran
  ⟨o, ran', same.trans sameO⟩

private theorem Runs.letIn {ctx : Ctx} {ty : Ty} {bound body : Exp} :
    ∀ {st mid : State} {v : Val} {out : Core.Outcome},
      Runs ctx bound st (.value v mid) →
        Runs ctx body (mid.push v) out → Runs ctx (.letIn ty bound body) st out.pop := by
  intro st mid v out first second st' same
  obtain ⟨o, ran, sameF⟩ := first st'.tick same
  rcases o with ⟨_, s⟩
  obtain ⟨sigIs, sameS⟩ := sameF
  cases sigIs
  obtain ⟨o', ran', sameO⟩ := second (s.push v) (samePush sameS v)
  exact ⟨o'.pop, by simp only [Exp.eval, ran, ran', Option.map_some], samePop sameO⟩

private theorem Runs.bindStep {ctx : Ctx} {ty : Ty} {bound body : Exp} :
    ∀ {st : State} {v : Val} {out : Core.Outcome},
      bound.eval ctx st = some (.value v st.tick) →
        Runs ctx body (st.push v) out → Runs ctx (.letIn ty bound body) st out.pop :=
  fun hEval hNext => Runs.letIn (Runs.of_eval hEval ⟨rfl, rfl, rfl⟩) hNext

private theorem Runs.seq {ctx : Ctx} {first second : Exp} :
    ∀ {st mid : State} {v : Val} {out : Core.Outcome},
      Runs ctx first st (.value v mid) →
        Runs ctx second mid out → Runs ctx (.seq first second) st out := by
  intro st mid v out one two st' same
  obtain ⟨o, ran, sameF⟩ := one st'.tick same
  rcases o with ⟨_, s⟩
  obtain ⟨sigIs, sameS⟩ := sameF
  cases sigIs
  obtain ⟨o', ran', sameO⟩ := two s sameS
  exact ⟨o', by simpa only [Exp.eval, ran] using ran', sameO⟩

private theorem Runs.of_letIn_var {ctx : Ctx} {ty : Ty} {bound : Exp} {st : State}
    {out : Core.Outcome} (runs : Runs ctx (.letIn ty bound (.atom (.var 0))) st out) :
    Runs ctx bound st out := by
  intro st' same
  obtain ⟨out', ran, sameO⟩ := runs st'.tick same
  simp only [Exp.eval] at ran
  cases found : bound.eval ctx st'.tick.tick <;> simp only [found, reduceCtorEq] at ran
  rename_i o
  obtain ⟨o', ran', sameO'⟩ := Exp.eval_same (a := st'.tick.tick) (b := st') ⟨rfl, rfl⟩ found
  refine ⟨o', ran', sameO.trans (Outcome.Same.trans ?_ sameO')⟩
  obtain ⟨signal, _⟩ := o
  cases signal <;>
    simp only [Atom.eval, State.push, Outcome.pop, Outcome.value, State.pop, Option.map_some,
      List.getElem?_cons_zero, Option.some.injEq] at ran <;>
    subst ran <;>
    exact ⟨rfl, rfl, rfl⟩

private theorem shiftAtom_eval {width : Width} {cells : List Val} (k : Nat) (a : Atom) :
    (shiftAtom k a).eval width cells = a.eval width (cells.drop k) := by
  cases a <;> simp only [shiftAtom, Atom.eval, List.getElem?_drop, Nat.add_comm]

/-! ## By-reference arguments, `entryCells`, and parameter shapes -/

private theorem byRef_cases {ty : Ty} (h : ty.isByRef = true) :
    (∃ ex target, ty = .ref ex target) ∨ ∃ ex target, ty = .slice ex target := by
  cases ty with
  | ref ex target => exact .inl ⟨ex, target, rfl⟩
  | slice ex target => exact .inr ⟨ex, target, rfl⟩
  | _ => cases h

/-- How a call passes the argument `r` of a by-reference parameter of type `ty` as target `t`.
This is a `Prop`. -/
private def Passes (st : State) (ty : Ty) (r t : Val) : Prop :=
  match ty, r with
  | .ref .., .ref path => st.get path = some t
  | .slice .., .slice array start len =>
    ∃ arr, st.get array = some (.agg arr) ∧ t = .agg ((arr.drop start).take len)
  | _, _ => False

private theorem refArgs_eval {f : Atom → Option Val} :
    ∀ (tys : List Ty) (as : List Atom) (vs : List Val),
      as.mapM f = some vs →
        ((refArgs tys as).map (·.2)).mapM f = some ((refArgs tys vs).map (·.2)) ∧
          (refArgs tys as).map (·.1) = (refArgs tys vs).map (·.1)
  | [], _, _, _ => by simp [refArgs]
  | _ :: _, [], _, h => by
    cases h
    simp [refArgs]
  | _ :: _, _ :: _, [], h => by
    have := mapM_option_length h
    simp at this
  | _ :: tys, _ :: as, _ :: vs', h => by
    have ⟨hv, hvs'⟩ := mapM_option_cons_inv.mp h
    have later := refArgs_eval tys as vs' hvs'
    simp only [refArgs]
    split <;> simp [hv, later.1, later.2]

private theorem refArgs_byRef {α : Type} :
    ∀ (tys : List Ty) (vs : List α), ∀ ty ∈ (refArgs tys vs).map (·.1), ty.isByRef = true
  | [], _ | _ :: _, [] => by simp [refArgs]
  | ty :: tys, _ :: vs => by
    by_cases byRef : ty.isByRef <;> simp only [refArgs, byRef, Bool.false_eq_true, ↓reduceIte]
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨byRef, refArgs_byRef tys vs⟩
    · exact refArgs_byRef tys vs

private theorem refArgs_getElem {α : Type} :
    ∀ (tys : List Ty) (vs : List α) (k : Nat) (ty : Ty) (v : α),
      (refArgs tys vs)[k]? = some (ty, v) → ∃ i : Nat, tys[i]? = some ty ∧ vs[i]? = some v
  | [], _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [refArgs] at h
  | _ :: tys, _ :: vs, k, ty, v, h => by
    simp only [refArgs] at h
    split at h
    · cases k with
      | zero =>
        cases h
        exact ⟨0, rfl, rfl⟩
      | succ k =>
        obtain ⟨i, a, b⟩ := refArgs_getElem tys vs k ty v h
        exact ⟨i + 1, a, b⟩
    · obtain ⟨i, a, b⟩ := refArgs_getElem tys vs k ty v h
      exact ⟨i + 1, a, b⟩

private theorem refArgs_passed {st : State} :
    ∀ (tys : List Ty) (vals passed : List Val),
      st.passArgs tys vals = some passed →
        (refArgs tys vals).map (·.1) = (refArgs tys passed).map (·.1) ∧
          ∀ (k : Nat) (ty : Ty) (r t : Val),
            (refArgs tys vals)[k]? = some (ty, r) →
              (refArgs tys passed)[k]? = some (ty, t) → st.passArg ty r = some t
  | [], [], _, h => by
    cases h
    simp [refArgs]
  | ty :: tys, _ :: vs, _, h => by
    simp only [State.passArgs] at h
    split at h <;> try cases h
    rename_i _ later one rest
    have ih := refArgs_passed tys vs later rest
    by_cases byRef : ty.isByRef
    · simp only [refArgs, byRef, ↓reduceIte, List.map_cons, ih.1, true_and]
      intro k ty' r t a b
      cases k with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at a b
        rcases a with ⟨rfl, rfl⟩
        rcases b with ⟨_, rfl⟩
        exact one
      | succ k => exact ih.2 k ty' r t a b
    · simpa only [refArgs, byRef, Bool.false_eq_true, ↓reduceIte] using ih
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [State.passArgs] at h

private theorem entryCells_targets :
    ∀ (tys : List Ty) (passed : List Val) (next : Nat) (entry : EntryCells),
      entryCells tys passed next = some entry →
        entry.targets = (refArgs tys passed).map (·.2) ∧ entry.params.length = tys.length
  | [], [], _, _, h => by
    cases h
    exact ⟨rfl, rfl⟩
  | ty :: tys, v :: vs, _, _, h => by
    simp only [entryCells] at h
    split at h <;> try cases h
    all_goals
      obtain ⟨later, found, rfl⟩ := Option.map_eq_some_iff.mp h
      have ih := entryCells_targets tys vs _ later found
    · simp [refArgs, Ty.isByRef, ih.1, ih.2]
    · simp [refArgs, Ty.isByRef, ih.1, ih.2]
    · rename_i notRef notSlice _
      have byVal : ty.isByRef = false := by
        cases ty <;>
          first
          | rfl
          | exact False.elim (notRef _ _ rfl)
          | exact False.elim (notSlice _ _ rfl)
      simp [refArgs, byVal, ih.1, ih.2]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h

private theorem refusal_shape {α : Type} :
    ∀ (refSeen : Bool) (tys : List Ty) (xs : List α),
      paramsRefusal refSeen tys = none →
        (∀ ty ∈ (refArgs tys xs).map (·.1), ∃ ex t, ty = .ref ex t) ∨
          (refSeen = false ∧
            ∃ t rest,
              (refArgs tys xs).map (·.1) = .slice true t :: rest ∧
                ∀ ty ∈ rest, ∃ ex target, ty = .ref ex target)
  | _, [], _, _ | _, _ :: _, [], _ =>
    .inl fun _ m => by simp only [refArgs, List.map_nil, List.not_mem_nil] at m
  | refSeen, ty :: tys, _ :: xs, h => by
    by_cases isRef : ty.isByRef
    · rcases byRef_cases isRef with ⟨ex, target, rfl⟩ | ⟨ex, target, rfl⟩
      · simp only [paramsRefusal] at h
        split at h
        · cases h
        exact
          (refusal_shape true tys xs h).elim
            (fun all =>
              .inl fun ty' m =>
                (List.mem_cons.mp (by simpa [refArgs, Ty.isByRef] using m)).elim (⟨ex, target, ·⟩)
                  (all ty'))
            fun ⟨no, _⟩ => nomatch no
      · cases ex <;> cases refSeen <;>
          simp only [paramsRefusal, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
            reduceCtorEq] at h
        exact
          (refusal_shape true tys xs h).elim
            (fun all => .inr ⟨rfl, target, _, by simp [refArgs, Ty.isByRef], all⟩) fun ⟨no, _⟩ =>
            nomatch no
    · simp only [Bool.not_eq_true] at isRef
      have h' : paramsRefusal refSeen tys = none := by
        cases ty <;>
          first
          | exact False.elim (Bool.noConfusion isRef)
          | exact h
      simpa only [refArgs, isRef, Bool.false_eq_true, ↓reduceIte] using
        refusal_shape refSeen tys xs h'

private theorem refusal_none {g : Fn} (h : (refusal g).isNone = true) :
    paramsRefusal false g.sig.params = none ∧ inScope g.sig.params.length g.body = true := by
  simp only [refusal] at h
  (repeat' split at h) <;> simp_all

private theorem writeBack_refArgs :
    ∀ (st : State) (tys : List Ty) (vals finals : List Val),
      tys.length = vals.length →
        st.writeBack tys vals finals =
          st.writeBack ((refArgs tys vals).map (·.1)) ((refArgs tys vals).map (·.2)) finals
  | _, [], [], _, _ => rfl
  | st, ty :: tys, _ :: vs, finals, lengths => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at lengths
    simp only [refArgs]
    split
    · simp only [List.map_cons, State.writeBack]
      (repeat' split) <;>
        first
        | rfl
        | exact writeBack_refArgs _ tys vs _ lengths
    · rename_i byValue
      have shared : ty.isExclusive = false := by
        cases ty <;>
          first
          | rfl
          | exact absurd rfl byValue
      simp only [State.writeBack, shared, Bool.false_eq_true, ↓reduceIte]
      exact writeBack_refArgs st tys vs finals lengths
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by cases h

private theorem finalValues_refArgs (st : State) :
    ∀ (tys : List Ty) (vals : List Val) (next : Nat),
      tys.length = vals.length →
        finalValues st tys next = finalValues st ((refArgs tys vals).map (·.1)) next
  | [], [], _, _ => rfl
  | _ :: tys, _ :: vs, _, lengths => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at lengths
    simp only [refArgs]
    split <;>
      simp only [List.map_cons, finalValues, *, ↓reduceIte, Bool.false_eq_true,
        finalValues_refArgs st tys vs _ lengths]
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

/-! ## Binding chains before the body -/

private theorem bindRefs_runs {ctx : Ctx} {rest : Exp} {out : Core.Outcome} :
    ∀ (refs : List (Ty × Atom)) (k : Nat) (vs : List Val) (st : State),
      (refs.map (·.2)).mapM (Atom.eval ctx.width (st.cells.drop k)) = some vs →
        Runs ctx rest { st with cells := vs.reverse ++ st.cells } out →
        Runs ctx (bindRefs rest refs k) st (dropOut refs.length out)
  | [], _, _, _, found, runs => by
    cases found
    exact runs.congr ⟨rfl, rfl⟩
  | _ :: _, _, [], _, found, _ => by
    have := mapM_option_length found
    simp at this
  | (_, _) :: more, k, v :: vs', st, found, runs => by
    have ⟨hv, hvs'⟩ := mapM_option_cons_inv.mp found
    rw [List.length_cons, ← dropOut_succ]
    exact
      Runs.bindStep (by simp only [Exp.eval, shiftAtom_eval, hv, Option.map_some])
        (bindRefs_runs more (k + 1) vs' (st.push v) hvs' (runs.congr ⟨by simp [State.push], rfl⟩))

private def copy (ty : Ty) (t : Val) : Val :=
  if isSlice ty then .unit else t

private theorem bindCopies_runs {ctx : Ctx} {rest : Exp} {out : Core.Outcome} {count : Nat}
    {base : State} :
    ∀ (tys : List Ty) (refs targets done mid : List Val) (st : State),
      tys.length = refs.length →
        targets.length = refs.length →
        (∀ (k : Nat) (ty : Ty) (r t : Val),
          tys[k]? = some ty → refs[k]? = some r → targets[k]? = some t → Passes base ty r t) →
        done.length + refs.length = count →
        st.cells = done ++ refs.reverse ++ mid ++ base.cells →
        Runs ctx rest { st with cells := (List.zipWith copy tys targets).reverse ++ st.cells } out →
        Runs ctx (bindCopies rest count tys) st (dropOut tys.length out)
  | [], [], [], _, _, _, _, _, _, _, _, runs => runs.congr ⟨rfl, rfl⟩
  | ty :: tys, r :: refs, t :: targets, done, mid, st, tysLen, targetsLen, passes, counted, cells,
    runs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at tysLen targetsLen
    have here := passes 0 ty r t rfl rfl rfl
    have next :=
      bindCopies_runs (count := count) (base := base) tys refs targets (copy ty t :: done)
        (r :: mid) (st.push (copy ty t)) tysLen targetsLen (fun k => passes (k + 1))
        (by
          simp only [List.length_cons] at counted ⊢
          omega)
        (by simp [State.push, cells]) (runs.congr ⟨by simp [State.push, List.zipWith], rfl⟩)
    rw [List.length_cons, ← dropOut_succ]
    simp only [bindCopies]
    unfold Passes at here
    split at here
    · rename_i path
      simp only [copy, isSlice, Bool.false_eq_true, ↓reduceIte] at next ⊢
      have ref : st.cells[count - 1]? = some (.ref path) := by
        rw [cells,
          show count - 1 = (done ++ refs.reverse).length
            by
            simp only [List.length_append, List.length_reverse, List.length_cons] at counted ⊢
            omega,
          List.reverse_cons]
        simp only [List.append_assoc, List.singleton_append]
        rw [← List.append_assoc done refs.reverse, List.getElem?_append_right (Nat.le_refl _),
          Nat.sub_self]
        rfl
      exact
        Runs.bindStep
          (by
            simp only [Exp.eval, Place.resolve_deref_var ref,
              State.get_above (s := st) (above := done ++ (Val.ref path :: refs).reverse ++ mid)
                  (by simp [cells]) here]
            rfl)
          next
    · simp only [copy, isSlice, ↓reduceIte] at next ⊢
      exact Runs.bindStep (by simp [Exp.eval, Atom.eval]) next
    · exact here.elim
  | [], _ :: _, _, _, _, _, h, _, _, _, _, _ | _ :: _, [], _, _, _, _, h, _, _, _, _, _ | [], [],
    _ :: _, _, _, _, _, h, _, _, _, _ | _ :: _, _ :: _, [], _, _, _, _, h, _, _, _, _ => by
    simp at h

private abbrev OnRefArgs (tys : List Ty) (vs : List Val) (j : Nat) (P : Nat → Ty → Val → Prop) :
    Prop :=
  ∀ (k : Nat) (ty : Ty) (v : Val), (refArgs tys vs)[k]? = some (ty, v) → P (j + k) ty v

private theorem OnRefArgs.cons_ref {P : Nat → Ty → Val → Prop} :
    ∀ {ty : Ty} {tys : List Ty} {v : Val} {vs : List Val} {j : Nat},
      ty.isByRef = true →
        OnRefArgs (ty :: tys) (v :: vs) j P → P j ty v ∧ OnRefArgs tys vs (j + 1) P :=
  fun {ty tys v vs j} isRef h =>
  ⟨by simpa using h 0 _ _ (by simp [refArgs, isRef]), fun k ty' v' m => by
    simpa [show j + 1 + k = j + (k + 1) by omega] using
      h (k + 1) ty' v' (by simpa [refArgs, isRef] using m)⟩

private theorem OnRefArgs.cons_val {P : Nat → Ty → Val → Prop} :
    ∀ {ty : Ty} {tys : List Ty} {v : Val} {vs : List Val} {j : Nat},
      ty.isByRef = false → OnRefArgs (ty :: tys) (v :: vs) j P → OnRefArgs tys vs j P :=
  fun byVal h k ty' v' m => h k ty' v' (by simpa [refArgs, byVal] using m)

private abbrev RefBindAt (embed : Embed) (refs : List Val) (j : Nat) (ty : Ty) (v : Val) : Prop :=
  match ty with
  | .ref .. => embed.at? j = none
  | .slice .. =>
    ∀ elems, v = .agg elems → refs[j]? = some (embed.val (.slice ⟨j, []⟩ 0 elems.length))
  | _ => True

private theorem params_fine {embed : Embed} :
    ∀ (tys : List Ty) (passed : List Val) (j : Nat) (entry : EntryCells),
      (∀ v ∈ passed, refFree v = true) →
        OnRefArgs tys passed j
          (fun idx ty v =>
            match ty with
            | .ref .. => embed.at? idx = none
            | .slice .. =>
              ∀ elems, v = .agg elems → embed.okVal (.slice ⟨idx, []⟩ 0 elems.length) = true
            | _ => True) →
        entryCells tys passed j = some entry → ∀ p ∈ entry.params, embed.okVal p = true
  | [], [], _, _, _, _, found => by
    cases found
    intro _ m
    cases m
  | ty :: tys, v :: vs, j, _, free, byRefOk, found => by
    simp only [List.mem_cons, forall_eq_or_imp] at free
    simp only [entryCells] at found
    split at found <;> try cases found
    all_goals obtain ⟨entry', found', rfl⟩ := Option.map_eq_some_iff.mp found
    · obtain ⟨hHead, hShift⟩ := OnRefArgs.cons_ref (ty := .ref _ _) rfl byRefOk
      exact
        List.forall_mem_cons.mpr
          ⟨by simp [Embed.okVal, Embed.whole, hHead],
            params_fine tys vs (j + 1) entry' free.2 hShift found'⟩
    · obtain ⟨hHead, hShift⟩ := OnRefArgs.cons_ref (ty := .slice _ _) rfl byRefOk
      exact
        List.forall_mem_cons.mpr
          ⟨hHead _ rfl, params_fine tys vs (j + 1) entry' free.2 hShift found'⟩
    · rename_i notRef notSlice _
      have byVal : ty.isByRef = false := by
        cases ty <;>
          first
          | rfl
          | exact False.elim (notRef _ _ rfl)
          | exact False.elim (notSlice _ _ rfl)
      exact
        List.forall_mem_cons.mpr
          ⟨Embed.okVal_free embed v free.1,
            params_fine tys vs j entry' free.2 (OnRefArgs.cons_val byVal byRefOk) found'⟩
  | [], _ :: _, _, _, _, _, h | _ :: _, [], _, _, _, _, h => by cases h

private theorem bindParams_step_ref {ctx : Ctx} {embed : Embed} {count i j : Nat}
    {refs base : List Val} :
    ∀ {st : State} {ty : Ty} {tys : List Ty} {here : Val} {later : List Val} {entry : EntryCells},
      ty.isByRef = true →
        RefBindAt embed refs j ty here →
        entryCells (ty :: tys) (here :: later) j = some entry →
        j + entry.targets.length = count →
        st.cells.drop (count + i) = refs.reverse ++ base →
        refs.length = count →
        st.cells.length = i + count + embed.below.length →
        ∃ ent' pVal,
          (entryCells tys later (j + 1) = some ent' ∧
              entry = ⟨pVal :: ent'.params, here :: ent'.targets⟩) ∧
            (if isSlice ty then Exp.atom (.var (2 * count + i - j - 1))
                  else Exp.borrow ty.isExclusive (.var (count + i - j - 1))).eval
                ctx st =
              some (.value (embed.val pVal) st.tick) := by
  intro st ty tys here later entry isRef hHead found counted low refsLen len
  simp only [entryCells] at found
  split at found <;> try cases found
  · obtain ⟨ent', f', rfl⟩ := Option.map_eq_some_iff.mp found
    simp only [List.length_cons] at counted
    refine ⟨ent', _, ⟨f', rfl⟩, ?_⟩
    simp only [isSlice, Bool.false_eq_true, ↓reduceIte, Exp.eval, Place.resolve,
      ite_eq_left (by omega : count + i - j - 1 < st.cells.length), Option.map_some, Embed.val,
      Embed.path, hHead]
    congr 4
    omega
  · obtain ⟨ent', f', rfl⟩ := Option.map_eq_some_iff.mp found
    simp only [List.length_cons] at counted
    refine ⟨ent', _, ⟨f', rfl⟩, ?_⟩
    simp only [isSlice, ↓reduceIte, Exp.eval, Atom.eval]
    rw [show 2 * count + i - j - 1 = (count + i) + (count - 1 - j) by omega, ← List.getElem?_drop,
      low,
      List.getElem?_append_left
        (by simpa only [List.length_reverse, refsLen] using (show count - 1 - j < count by omega)),
      List.getElem?_reverse (by omega), refsLen, show count - 1 - (count - 1 - j) = j by omega,
      hHead _ rfl]
    rfl
  · rename_i notRef notSlice _
    cases ty <;>
      first
      | exact False.elim (Bool.noConfusion isRef)
      | exact False.elim (notRef _ _ rfl)
      | exact False.elim (notSlice _ _ rfl)

private theorem bindParams_runs {ctx : Ctx} {embed : Embed} {body : Exp} {out : Core.Outcome} :
    ∀ {count : Nat} {base refs : List Val} {any : State} (tys : List Ty) (as : List Atom)
      (vals passed : List Val) (i j : Nat) (entry : EntryCells) (st : State),
      as.mapM (Atom.eval ctx.width base) = some vals →
        any.passArgs tys vals = some passed →
        (∀ v ∈ passed, refFree v = true) →
        OnRefArgs tys passed j (RefBindAt embed refs) →
        entryCells tys passed j = some entry →
        j + entry.targets.length = count →
        st.cells.drop (count + i) = refs.reverse ++ base →
        refs.length = count →
        st.cells.length = i + count + embed.below.length →
        Runs ctx body { st with cells := (entry.params.map embed.val).reverse ++ st.cells } out →
        Runs ctx (bindParams body count tys as i j) st (dropOut tys.length out)
  | _, _, _, _, [], [], _, [], _, _, _, _, hEval, _, _, _, found, _, _, _, _, runs => by
    cases hEval
    cases found
    exact runs.congr ⟨rfl, rfl⟩
  | _, _, _, _, [], [], _, _ :: _, _, _, _, _, hEval, hPass, _, _, _, _, _, _, _, _ => by
    cases hEval
    cases hPass
  | _, _, _, _, _ :: _, _ :: _, [], _, _, _, _, _, hEval, _, _, _, _, _, _, _, _, _ => by
    have := mapM_option_length hEval
    simp at this
  | count, base, refs, any, ty :: tys, a :: as, val :: vs, passed, i, j, entry, st, hEval, hPass,
    free, refOk, found, counted, low, refsLen, len, runs => by
    have ⟨hA, hAs⟩ := mapM_option_cons_inv.mp hEval
    simp only [State.passArgs] at hPass
    split at hPass <;> try cases hPass
    rename_i here later hOne hRest
    simp only [List.mem_cons, forall_eq_or_imp] at free
    have low' : ∀ x, (st.push x).cells.drop (count + (i + 1)) = refs.reverse ++ base := fun _ => by
      rwa [show count + (i + 1) = (count + i) + 1 by omega]
    have len' : ∀ x, (st.push x).cells.length = i + 1 + count + embed.below.length := fun _ => by
      simp only [State.push, List.length_cons, len]
      omega
    rw [List.length_cons, ← dropOut_succ]
    simp only [bindParams]
    by_cases isRef : ty.isByRef
    · obtain ⟨hHead, hShift⟩ := OnRefArgs.cons_ref isRef refOk
      obtain ⟨ent', _, hStep⟩ := bindParams_step_ref isRef hHead found counted low refsLen len
      obtain ⟨⟨f', rfl⟩, hEv⟩ := hStep
      simp only [List.length_cons] at counted
      simp only [isRef, ↓reduceIte]
      exact
        Runs.bindStep hEv
          (bindParams_runs tys as vs later (i + 1) (j + 1) ent' _ hAs hRest free.2 hShift f'
            (by omega) (low' _) refsLen (len' _) (runs.congr ⟨by simp [State.push], rfl⟩))
    · simp only [Bool.not_eq_true] at isRef
      simp only [State.passArg, isRef, Option.some.injEq] at hOne
      subst hOne
      have hEnt :
        (entryCells tys later j).map (fun l => ⟨val :: l.params, l.targets⟩) = some entry := by
        cases ty <;>
          first
          | exact False.elim (Bool.noConfusion isRef)
          | simpa only [entryCells] using found
      obtain ⟨ent', f', rfl⟩ := Option.map_eq_some_iff.mp hEnt
      have below : st.cells.drop (2 * count + i) = base := by
        rw [show 2 * count + i = (count + i) + count by omega, ← List.drop_drop, low,
          List.drop_left' (by simp [refsLen])]
      simp only [isRef, Bool.false_eq_true, ↓reduceIte]
      exact
        Runs.bindStep (by simp [Exp.eval, shiftAtom_eval, below, hA])
          (bindParams_runs tys as vs later (i + 1) j ent' _ hAs hRest free.2
            (OnRefArgs.cons_val isRef refOk) f' counted (low' val) refsLen (len' val)
            (runs.congr ⟨by simp [State.push, Embed.val_free embed val free.1], rfl⟩))
  | _, _, _, _, [], _ :: _, _, _, _, _, _, _, hEval, hPass, _, _, _, _, _, _, _, _ => by
    have h1 := (State.passArgs_length hPass).1
    have h2 := mapM_option_length hEval
    simp [h1] at h2
  | _, _, _, _, _ :: _, [], _, _, _, _, _, _, hEval, hPass, _, _, _, _, _, _, _, _ => by
    cases hEval
    cases hPass

/-! ## Write-back chain after the body -/

/-- Where the write-back after a substitute's body finds what it writes, from the `j`th
argument passed by reference on, of types `tys`: above the caller's cells lie `top`, the body's
value, the `count` copies and the `count` arguments, and the arguments `refs` are references
kept in `top`. This is proof-only evidence. -/
public structure WriteBackAt (count : Nat) (top : List Val) (tys : List Ty) (refs : List Val)
    (j : Nat) : Prop where
  /-- `top` holds the value, the copies and the arguments -/
  length : top.length = 2 * count + 1
  /-- the arguments from the `j`th on are the last -/
  counted : j + tys.length = count
  /-- every type is a reference -/
  isRef : ∀ ty ∈ tys, ∃ ex target, ty = .ref ex target
  /-- each argument is a reference, kept in `top` -/
  refs : ∀ k r, refs[k]? = some r → (∃ path, r = .ref path) ∧ top[2 * count - (j + k)]? = some r

/-- Advancing past one by-reference parameter preserves `WriteBackAt` for the remaining tail. -/
public theorem WriteBackAt.next {count j : Nat} {top refs : List Val} {ty : Ty} {tys : List Ty}
    {r : Val} (at' : WriteBackAt count top (ty :: tys) (r :: refs) j) :
    WriteBackAt count top tys refs (j + 1) :=
  ⟨at'.length, by
    have := at'.counted
    simp at this
    omega, fun ty m => at'.isRef ty (.tail _ m), fun k r found => by
    simpa [Nat.add_assoc, Nat.add_comm 1] using at'.refs (k + 1) r found⟩

private theorem writeBacks_runs {ctx : Ctx} {count : Nat} {top : List Val} {val : Val}
    {target : State} (value : top[0]? = some val) :
    ∀ (tys : List Ty) (refs finals : List Val) (j : Nat) (cur st : State),
      WriteBackAt count top tys refs j →
        finalValues ⟨top.take (count + 1), [], 0⟩ tys j = some finals →
        cur.writeBack tys refs finals = some target →
        st.cells = top ++ cur.cells →
        Runs ctx (writeBacks count tys j) st (.value val { st with cells := top ++ target.cells })
  | [], [], _, _, _, st, at', found, written, cells => by
    cases found
    obtain rfl := Option.some.inj written
    exact
      Runs.of_eval (out := .value val st.tick)
        (by
          simp only [writeBacks, Exp.eval, Atom.eval, cells,
            List.getElem?_append_left (List.getElem?_eq_some_iff.mp value).1, value,
            Option.map_some])
        ⟨rfl, cells.symm, rfl⟩
  | [], _ :: _, _, _, _, _, _, found, written, _ => by
    cases found
    cases written
  | _ :: _, [], _, _, _, _, _, _, written, _ => by cases written
  | ty :: tys, r :: refs, finals, j, cur, st, at', found, written, cells => by
    have counted := at'.counted
    simp only [List.length_cons] at counted
    obtain ⟨⟨path, rfl⟩, refAt⟩ := at'.refs 0 r rfl
    simp only [Nat.add_zero] at refAt
    obtain ⟨exclusive, _, rfl⟩ := at'.isRef ty (.head _)
    simp only [finalValues, Ty.isByRef, ↓reduceIte, Ty.isExclusive] at found
    simp only [writeBacks, writesBack]
    cases exclusive
    · simp only [Bool.false_eq_true, ↓reduceIte] at found ⊢
      simp only [State.writeBack, Ty.isExclusive, Bool.false_eq_true, ↓reduceIte] at written
      exact writeBacks_runs value tys refs finals (j + 1) cur st at'.next found written cells
    · simp only [↓reduceIte] at found ⊢
      split at found <;> try cases found
      rename_i final finals' copy more
      simp only [State.writeBack, Ty.isExclusive, ↓reduceIte, State.writeArg] at written
      split at written <;> try cases written
      rename_i cur1 hSet
      have hTopLen := at'.length
      have copyAt : st.cells[count - j]? = some final := by
        rw [cells, List.getElem?_append_left (by omega), ← copy]
        simp only [State.cellAt, List.length_take, hTopLen,
          ite_eq_left (by omega : j < min (count + 1) (2 * count + 1)), List.getElem?_take,
          ite_eq_left (by omega : min (count + 1) (2 * count + 1) - 1 - j < count + 1)]
        congr 1
        omega
      have refIn : st.cells[2 * count - j]? = some (.ref path) := by
        rw [cells, List.getElem?_append_left (by omega), refAt]
      have ⟨hRes, hGet⟩ := Place.resolve_var_some (width := ctx.width) (st := st.tick) copyAt
      exact
        Runs.seq
          (Runs.of_eval (out := .value .unit { st.tick.tick with cells := top ++ cur1.cells })
            (by
              simp only [Exp.eval, hRes, hGet, Option.map_some, Outcome.value,
                Place.resolve_deref_var (st := st.tick.tick) refIn,
                State.set_above (s := st.tick.tick) cells hSet])
            ⟨rfl, rfl, rfl⟩)
          (writeBacks_runs value tys refs finals' (j + 1) cur1 _ at'.next more written rfl)

private theorem finalValues_map {a b : State} {f : Val → Val} :
    ∀ (tys : List Ty) (next : Nat) (finals : List Val),
      (∀ ty ∈ tys, ty.isByRef = true) →
        (∀ level,
          next ≤ level → level < next + tys.length → b.cellAt level = (a.cellAt level).map f) →
        finalValues a tys next = some finals → finalValues b tys next = some (finals.map f)
  | [], _, _, _, _, found => by
    cases found
    rfl
  | ty :: tys, next, finals, byRef, cells, found => by
    simp only [finalValues, byRef ty (.head _), ↓reduceIte] at found ⊢
    have shifted :
      ∀ l, next + 1 ≤ l → l < next + 1 + tys.length → b.cellAt l = (a.cellAt l).map f :=
      fun l lo hi =>
      cells l (Nat.le_of_succ_le lo)
        (by
          simp only [List.length_cons]
          omega)
    by_cases exclusive : ty.isExclusive
    · simp only [exclusive, ↓reduceIte] at found ⊢
      split at found <;> try cases found
      rename_i _ more got rest
      rw [cells next (Nat.le_refl _)
          (by simpa only [List.length_cons] using Nat.lt_add_of_pos_right (Nat.zero_lt_succ _)),
        got, finalValues_map tys (next + 1) more (fun ty m => byRef ty (.tail _ m)) shifted rest]
      rfl
    · simp only [exclusive, Bool.false_eq_true, ↓reduceIte] at found ⊢
      exact finalValues_map tys (next + 1) finals (fun ty m => byRef ty (.tail _ m)) shifted found

private theorem writeBacks_shared {count : Nat} :
    ∀ (tys : List Ty) (j : Nat),
      tys.any writesBack = false → writeBacks count tys j = .atom (.var 0)
  | [], _, _ => rfl
  | _ :: tys, j, shared => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at shared
    simp only [writeBacks, shared.1, Bool.false_eq_true, ↓reduceIte]
    exact writeBacks_shared tys (j + 1) shared.2

private theorem cellAt_top {embed : Embed} {frame : State} :
    ∀ {value : Val} {rest : List Val} {params count level : Nat},
      frame.cells.length = params + count →
        level < count →
        embed.at? level = none →
        (⟨(value :: (embed.frame frame.cells).drop params ++ rest).take (count + 1), [], 0⟩ :
                State).cellAt
            level =
          (frame.cellAt level).map embed.val := by
  intro value rest params count level frameLen lt free
  have hDropLen : ((embed.frame frame.cells).drop params).length = count := by
    simp only [List.length_drop, Embed.frame_length, frameLen]
    omega
  rw [show
      (value :: (embed.frame frame.cells).drop params ++ rest).take (count + 1) =
        [value] ++ (embed.frame frame.cells).drop params
      by
      simp only [List.cons_append, List.take_succ_cons, List.take_left' hDropLen, List.nil_append],
    State.cellAt_above (st := ⟨(embed.frame frame.cells).drop params, [], 0⟩) rfl
      (by simpa only [hDropLen] using lt)]
  have at' :=
    List.getElem?_eq_getElem (l := frame.cells) (i := params + count - 1 - level) (by omega)
  simp only [State.cellAt, List.length_drop, Embed.frame_length, frameLen, List.getElem?_drop,
    ite_eq_left (by omega : level < params + count - params),
    ite_eq_left (by omega : level < params + count),
    show params + (params + count - params - 1 - level) = params + count - 1 - level by omega]
  rw [Embed.frame_getElem embed _ _ _ at', at',
    show frame.cells.length - 1 - (params + count - 1 - level) = level by omega, free]
  rfl

private theorem getElem_top :
    ∀ {value : Val} {copies refs : List Val} {count k : Nat},
      copies.length = count →
        refs.length = count →
        k < count → (value :: copies ++ refs.reverse)[2 * count - k]? = refs[k]? := by
  intro value copies refs count k copiesLen refsLen lt
  rw [show 2 * count - k = (count + 1) + (count - 1 - k) by omega,
    List.getElem?_append_right
      (by simpa only [List.length_cons, copiesLen] using Nat.le_add_right _ _)]
  simp only [List.length_cons, copiesLen, Nat.add_sub_cancel_left,
    List.getElem?_reverse (by omega : count - 1 - k < refs.length), refsLen,
    show count - 1 - (count - 1 - k) = k by omega]

private theorem frame_append_free (embed : Embed) :
    ∀ (xs ys : List Val),
      (∀ level, ys.length ≤ level → level < ys.length + xs.length → embed.at? level = none) →
        embed.frame (xs ++ ys) = xs.map embed.val ++ embed.frame ys
  | [], _, _ => rfl
  | _ :: xs, ys, free => by
    have hTop : embed.at? (xs.length + ys.length) = none :=
      free _ (Nat.le_add_left _ _)
        (by
          simp only [List.length_cons]
          omega)
    simp only [List.cons_append, Embed.frame, List.length_append, List.map_cons, hTop,
      frame_append_free embed xs ys (fun l lo hi => free l lo (Nat.lt_succ_of_lt hi)),
      Option.isSome_none, Bool.false_eq_true, ↓reduceIte]

private theorem okVal_none {embed : Embed} (none' : embed.window = none) (v : Val) :
    embed.okVal v = true := by
  have free : ∀ level, embed.at? level = none := fun _ => by simp [Embed.at?, none']
  induction v using Val.rec (motive_2 := fun vs => embed.okVals vs = true) with
  | unit
  | scalar
  | nil => rfl
  | agg _ ih
  | enum _ _ ih => exact ih
  | ref _ => simp [Embed.okVal, Embed.whole, free]
  | slice _ _ _ => simp [Embed.okVal, free]
  | cons _ _ a b => simp [Embed.okVals, a, b]

/-! ## Call-site setup and layout -/

private theorem pair_of_maps {α β : Type} {l : List (α × β)} :
    ∀ {k : Nat} {a : α} {b : β},
      (l.map (·.1))[k]? = some a → (l.map (·.2))[k]? = some b → l[k]? = some (a, b) := by
  intro k a b first second
  obtain ⟨_, h⟩ : ∃ x, l[k]? = some (a, x) := by simpa [List.getElem?_map] using first
  simp [List.getElem?_map, h] at second
  rwa [← second]

private theorem zipWith_copy_refs :
    ∀ (tys : List Ty) (targets : List Val),
      (∀ ty ∈ tys, ∃ ex target, ty = .ref ex target) →
        tys.length = targets.length → List.zipWith copy tys targets = targets
  | [], [], _, _ => rfl
  | ty :: tys, _ :: targets, refs, lengths => by
    obtain ⟨_, _, rfl⟩ := refs ty (.head _)
    simp only [List.zipWith, copy, isSlice, Bool.false_eq_true, ↓reduceIte, List.cons.injEq,
      true_and]
    exact zipWith_copy_refs tys targets (fun ty m => refs ty (.tail _ m)) (by simpa using lengths)
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

/-- Unpacked call-site evaluation data and soundness hypotheses shared across the 0-slice and
1-slice layout proofs. This is a mix of data and proof. -/
private structure CallSetup where
  /-- execution context -/
  ctx : Ctx
  /-- caller state -/
  st : State
  /-- callee function -/
  g : Fn
  /-- body transform applied before `tailValue` -/
  transform : Exp → Exp
  /-- argument atoms -/
  args : List Atom
  /-- evaluated argument values -/
  vals : List Val
  /-- values passed into the callee -/
  passed : List Val
  /-- callee entry cells -/
  entry : EntryCells
  /-- callee body outcome -/
  outB : Core.Outcome
  /-- call return value -/
  result : Val
  /-- final by-ref values -/
  finals : List Val
  /-- caller state after write-back -/
  st2 : State
  /-- tail-valued transformed callee body -/
  body' : Exp
  /-- callee body is movable into the caller's store -/
  movable :
    Movable ctx g.body.callees
      (Borrow.NoAlias.visits ctx g.body
        ⟨entry.params.reverse ++ entry.targets.reverse, st.world, 0⟩)
  /-- call-site argument passing guarantees -/
  passes : ArgsPassed ctx.width st g.sig args
  /-- `tailValue` of the transformed body succeeds -/
  tail : tailValue (transform g.body) = some body'
  /-- callee body is in scope of its parameters -/
  scope : inScope g.sig.params.length g.body = true
  /-- argument evaluation -/
  found : args.mapM (Atom.eval ctx.width st.cells) = some vals
  /-- argument passing -/
  passedFound : st.passArgs g.sig.params vals = some passed
  /-- passed values hold no references -/
  passedFree : ∀ v ∈ passed, refFree v = true
  /-- return and final values hold no references -/
  back : refFree result = true ∧ ∀ v ∈ finals, refFree v = true
  /-- entry cell layout -/
  entryFound : entryCells g.sig.params passed 0 = some entry
  /-- callee body evaluation -/
  ranB : g.body.eval ctx ⟨entry.params.reverse ++ entry.targets.reverse, st.world, 0⟩ = some outB
  /-- callee body produces `result` -/
  hasResult : outB.signal.result = some result
  /-- final values extracted from `outB.state` -/
  hasFinals : finalValues outB.state g.sig.params 0 = some finals
  /-- write-back produces `st2` -/
  written : st.writeBack g.sig.params vals finals = some st2

namespace CallSetup

private abbrev tys (s : CallSetup) : List Ty :=
  (refArgs s.g.sig.params s.vals).map (·.1)

private abbrev refs (s : CallSetup) : List Val :=
  (refArgs s.g.sig.params s.vals).map (·.2)

private abbrev count (s : CallSetup) : Nat :=
  (refArgs s.g.sig.params s.vals).length

private theorem tysLen (s : CallSetup) : s.tys.length = s.count :=
  List.length_map _

private theorem refsLen (s : CallSetup) : s.refs.length = s.count :=
  List.length_map _

private theorem passedTys (s : CallSetup) : s.tys = (refArgs s.g.sig.params s.passed).map (·.1) :=
  (refArgs_passed s.g.sig.params s.vals s.passed s.passedFound).1

private theorem targetsAre (s : CallSetup) :
    s.entry.targets = (refArgs s.g.sig.params s.passed).map (·.2) :=
  (entryCells_targets s.g.sig.params s.passed 0 s.entry s.entryFound).1

private theorem targetsLen (s : CallSetup) : s.entry.targets.length = s.count := by
  rw [s.targetsAre, List.length_map, ← List.length_map (f := (·.1)), ← s.passedTys, List.length_map]

private theorem targetsFree (s : CallSetup) : ∀ v ∈ s.entry.targets, refFree v = true := by
  intro v m
  rw [s.targetsAre, List.mem_map] at m
  obtain ⟨pair, m, rfl⟩ := m
  obtain ⟨k, hk⟩ := List.getElem?_of_mem m
  exact
    s.passedFree pair.2
      (List.mem_of_getElem? (refArgs_getElem _ _ k pair.1 pair.2 hk).choose_spec.2)

private theorem passesK (s : CallSetup) :
    ∀ (k : Nat) (ty : Ty) (r t : Val),
      s.tys[k]? = some ty →
        s.refs[k]? = some r → s.entry.targets[k]? = some t → Passes s.st ty r t := by
  intro k ty r t tyAt rAt tAt
  have val := pair_of_maps tyAt rAt
  have pass := pair_of_maps (by rwa [← s.passedTys]) (by rwa [s.targetsAre] at tAt)
  obtain ⟨i, tyI, rI⟩ := refArgs_getElem _ _ k ty r val
  have hPass := (refArgs_passed _ _ _ s.passedFound).2 k ty r t val pass
  rcases byRef_cases (refArgs_byRef _ s.vals ty (List.mem_of_getElem? tyAt)) with
    ⟨ex, target, rfl⟩ | ⟨ex, target, rfl⟩
  · obtain ⟨_, rfl⟩ := (s.passes s.vals s.found).1 i ex target r tyI rI
    exact hPass
  · obtain ⟨array, start, hSl⟩ := (s.passes s.vals s.found).2.1 i ex target r tyI rI
    obtain ⟨len, rfl⟩ := hSl
    simp only [State.passArg, Ty.isByRef] at hPass
    split at hPass <;> cases hPass
    exact ⟨_, ‹_›, rfl⟩

private theorem outLen (s : CallSetup) :
    s.outB.state.cells.length = s.g.sig.params.length + s.count := by
  simpa only [List.length_append, List.length_reverse,
    (entryCells_targets s.g.sig.params s.passed 0 s.entry s.entryFound).2, s.targetsLen] using
    Exp.eval_length s.ctx s.g.body _ _ s.ranB

private theorem finalsAre (s : CallSetup) : finalValues s.outB.state s.tys 0 = some s.finals := by
  simpa only [tys,
    ←
      finalValues_refArgs s.outB.state s.g.sig.params s.vals 0
        (State.passArgs_length s.passedFound).1.symm] using
    s.hasFinals

private theorem writtenR (s : CallSetup) : s.st.writeBack s.tys s.refs s.finals = some s.st2 := by
  simpa only [tys, refs,
    ←
      writeBack_refArgs s.st s.g.sig.params s.vals s.finals
        (State.passArgs_length s.passedFound).1.symm] using
    s.written

private abbrev inner (s : CallSetup) : Exp :=
  if s.tys.any writesBack then
    .letIn s.g.sig.result (bindParams s.body' s.count s.g.sig.params s.args 0 0)
      (writeBacks s.count s.tys 0)
  else bindParams s.body' s.count s.g.sig.params s.args 0 0

end CallSetup

/-- What a call's run gives its substitute once any leading slice parameter (`j0 = 0` or `1`) is
split off into a window. This is a mix of data and proof. -/
private structure Laid (setup : CallSetup) where
  /-- the store embedding relating callee frame and caller store -/
  embed : Embed
  /-- the count of leading slice parameters split off, either 0 or 1 -/
  j0 : Nat
  /-- the caller state after writing back any leading slice -/
  st1 : State
  /-- the outcome of running the callee body in the caller's store -/
  outB' : Core.Outcome
  /-- the cells below the frame are the arguments passed by reference and the caller's -/
  below : embed.below = setup.refs.reverse ++ setup.st.cells
  /-- the frame's entry cells in the caller's store are the parameters and the copies -/
  frame :
    embed.frame (setup.entry.params.reverse ++ setup.entry.targets.reverse) =
      (setup.entry.params.map embed.val).reverse ++
        (List.zipWith copy setup.tys setup.entry.targets).reverse
  /-- the body runs in the caller's store -/
  runs :
    setup.g.body.eval setup.ctx
        ⟨embed.frame (setup.entry.params.reverse ++ setup.entry.targets.reverse) ++ embed.below,
          setup.st.world, 0⟩ =
      some outB'
  /-- and its outcome and visits hold the callee's -/
  evalOut :
    embed.EvalOut setup.ctx setup.outB
      (Borrow.NoAlias.visits setup.ctx setup.g.body
        ⟨embed.frame (setup.entry.params.reverse ++ setup.entry.targets.reverse) ++ embed.below,
          setup.st.world, 0⟩)
      outB'
  /-- the substitute binds by-reference parameters matching `embed` -/
  refBind : OnRefArgs setup.g.sig.params setup.passed 0 (RefBindAt embed setup.refs)
  /-- the arguments split off come first -/
  split : j0 ≤ setup.tys.length
  /-- the window is none of the targets after them -/
  free : ∀ level, j0 ≤ level → embed.at? level = none
  /-- the arguments after them are references -/
  isRef : ∀ ty ∈ setup.tys.drop j0, ∃ ex target, ty = .ref ex target
  /-- the substitute writes back after them -/
  writeBacks :
    ∀ count,
      writeBacks count setup.tys 0 = writeBacks count (setup.tys.drop j0) j0 ∧
        setup.tys.any writesBack = (setup.tys.drop j0).any writesBack
  /-- the final values after them -/
  finalsAt : finalValues setup.outB.state (setup.tys.drop j0) j0 = some (setup.finals.drop j0)
  /-- the call writes them back from `st1` -/
  written :
    st1.writeBack (setup.tys.drop j0) (setup.refs.drop j0) (setup.finals.drop j0) = some setup.st2
  /-- and the caller's store holds `st1` below the frame after the body -/
  low : outB'.state.cells = embed.frame setup.outB.state.cells ++ setup.refs.reverse ++ st1.cells

private abbrev Laid.top {setup : CallSetup} (laid : Laid setup) : List Val :=
  setup.result :: (laid.embed.frame setup.outB.state.cells).drop setup.g.sig.params.length ++
    setup.refs.reverse

private abbrev Laid.mid {setup : CallSetup} (laid : Laid setup) : State :=
  { setup.st with
    cells :=
      (laid.embed.frame setup.outB.state.cells).drop setup.g.sig.params.length ++
        setup.refs.reverse ++
        laid.st1.cells
    world := setup.outB.state.world }

private theorem laid_of_allRef (setup : CallSetup)
    (allRef : ∀ ty ∈ setup.tys, ∃ ex t, ty = .ref ex t) : Nonempty (Laid setup) := by
  let embed : Embed := ⟨setup.refs.reverse ++ setup.st.cells, none⟩
  obtain ⟨outB', runs, evalOut⟩ :=
    eval_embed setup.ctx embed setup.g.body _
      ⟨setup.entry.params.reverse ++ setup.entry.targets.reverse, setup.st.world, 0⟩
      ⟨embed.frame (setup.entry.params.reverse ++ setup.entry.targets.reverse) ++ embed.below,
        setup.st.world, 0⟩
      setup.outB setup.movable setup.scope
      ⟨⟨⟨embed.below, rfl, rfl⟩, rfl, rfl⟩, fun v _ => okVal_none rfl v, fun _ hw => by cases hw⟩
      setup.ranB
  obtain ⟨low, cells, lowIs⟩ := evalOut.ran.holds.cells
  simp only [Embed.Low] at lowIs
  refine
    ⟨⟨embed, 0, setup.st, outB', rfl, ?_, runs, evalOut, fun k ty _ h => by
        obtain ⟨_, _, rfl⟩ :=
          allRef ty (List.mem_of_getElem? (by simp [setup.passedTys, h] : setup.tys[k]? = some ty))
        rfl, Nat.zero_le _, fun _ _ => rfl, by simpa only [List.drop_zero] using allRef, fun _ => by
        simp only [List.drop_zero, and_self], by simpa only [List.drop_zero] using setup.finalsAre,
        by simpa only [List.drop_zero] using setup.writtenR, by
        rw [cells, lowIs, List.append_assoc]⟩⟩
  have whole :=
    frame_append_free embed (setup.entry.params.reverse ++ setup.entry.targets.reverse) []
      (fun _ _ _ => rfl)
  simp only [List.append_nil, Embed.frame] at whole
  rw [whole, zipWith_copy_refs _ _ allRef (setup.tysLen.trans setup.targetsLen.symm),
    List.map_append, List.map_reverse, List.map_reverse, Embed.vals_free' setup.targetsFree]

/-- Unpacked leading-slice call data for `laid_of_slice`. This is a mix of data and proof. -/
private structure SliceSetup (setup : CallSetup) where
  /-- the slice element type -/
  t0 : Ty
  /-- the remaining by-reference parameter types -/
  restTys : List Ty
  /-- the remaining by-reference argument values -/
  refsR : List Val
  /-- the remaining target cell values -/
  targetsR : List Val
  /-- the backing array path in the caller's store -/
  array : Path
  /-- the starting index in the backing array -/
  start : Nat
  /-- the slice length -/
  len : Nat
  /-- the backing array elements -/
  arr : List Val
  /-- `setup.tys` begins with the exclusive slice followed by `restTys` -/
  tysEq : setup.tys = .slice true t0 :: restTys
  /-- all remaining by-reference types are references -/
  restRef : ∀ ty ∈ restTys, ∃ ex t, ty = .ref ex t
  /-- `setup.refs` begins with the slice argument followed by `refsR` -/
  refsEq : setup.refs = .slice array start len :: refsR
  /-- `setup.entry.targets` begins with the slice run followed by `targetsR` -/
  targetsEq : setup.entry.targets = .agg ((arr.drop start).take len) :: targetsR
  /-- reading `array` in `setup.st` yields `arr` -/
  getA : setup.st.get array = some (.agg arr)

private abbrev SliceSetup.win {setup : CallSetup} (slice : SliceSetup setup) : Window :=
  ⟨0, slice.array, slice.start, ((slice.arr.drop slice.start).take slice.len).length⟩

private abbrev SliceSetup.embed {setup : CallSetup} (slice : SliceSetup setup) : Embed :=
  ⟨setup.refs.reverse ++ setup.st.cells, some slice.win⟩

private theorem SliceSetup.getBelow {setup : CallSetup} (slice : SliceSetup setup) :
    State.get ⟨slice.embed.below, [], 0⟩ slice.array = some (.agg slice.arr) :=
  State.get_above (st := setup.st) (above := setup.refs.reverse) rfl slice.getA

private theorem SliceSetup.free {setup : CallSetup} (slice : SliceSetup setup) :
    ∀ level, 1 ≤ level → slice.embed.at? level = none := fun _ le => by
  simp only [Embed.at?, Option.filter_some, beq_iff_eq]
  split <;>
    first
    | rfl
    | omega

private theorem SliceSetup.onRefArgs {setup : CallSetup} (slice : SliceSetup setup)
    {P : Nat → Ty → Val → Prop}
    (h0 : P 0 (.slice true slice.t0) (.agg ((slice.arr.drop slice.start).take slice.len)))
    (hRef : ∀ k ex t v, 1 ≤ k → P k (.ref ex t) v) :
    OnRefArgs setup.g.sig.params setup.passed 0 P := by
  intro k ty val h
  have tyAt : setup.tys[k]? = some ty := by simp [setup.passedTys, h]
  have vAt : setup.entry.targets[k]? = some val := by simp [setup.targetsAre, h]
  cases k with
  | zero =>
    simp only [slice.tysEq, slice.targetsEq, List.getElem?_cons_zero, Option.some.injEq] at tyAt vAt
    subst tyAt vAt
    exact h0
  | succ k =>
    simp only [slice.tysEq, List.getElem?_cons_succ] at tyAt
    obtain ⟨ex, t, rfl⟩ := slice.restRef ty (List.mem_of_getElem? tyAt)
    exact (by simpa only [Nat.zero_add] using hRef (k + 1) ex t val (by omega))

private theorem laid_of_slice_fits (setup : CallSetup) (slice : SliceSetup setup) :
    slice.embed.Fits setup.g.sig.params.length
      ⟨setup.entry.params.reverse ++ setup.entry.targets.reverse, setup.st.world, 0⟩
      ⟨slice.embed.frame (setup.entry.params.reverse ++ setup.entry.targets.reverse) ++
          slice.embed.below,
        setup.st.world, 0⟩ := by
  let E := (slice.arr.drop slice.start).take slice.len
  have atw : slice.embed.at? 0 = some slice.win := rfl
  refine
    ⟨⟨⟨slice.embed.below, rfl, E, slice.arr, by
          simpa only [slice.targetsEq, List.reverse_cons, ← List.append_assoc] using
            State.cellAt_last,
          rfl, slice.getBelow, by
          simp only [List.length_take, List.length_drop]
          omega, ?_⟩,
        rfl, rfl⟩,
      ?_, ?_⟩
  · have valE : E.map slice.embed.val = E := by
      simpa only [Embed.val, Embed.vals_eq, Val.agg.injEq] using
        Embed.val_free slice.embed (.agg E)
          (setup.targetsFree (.agg E) (by simp [slice.targetsEq, E]))
    rw [valE, List.take_drop_self]
    exact State.set_get_self slice.getBelow
  · intro v m
    rcases
      (by simpa [List.mem_append, List.mem_reverse] using m :
        v ∈ setup.entry.params ∨ v ∈ setup.entry.targets) with
      m | m
    · exact
        params_fine setup.g.sig.params setup.passed 0 setup.entry setup.passedFree
          (slice.onRefArgs
            (fun _ eq => by
              cases eq
              simp [Embed.okVal, atw])
            (fun k _ _ _ le => slice.free k le))
          setup.entryFound v m
    · exact Embed.okVal_free slice.embed v (setup.targetsFree v m)
  · intro _ hw
    cases hw
    have hPos : 0 < setup.count := by
      simpa only [← setup.tysLen, slice.tysEq, List.length_cons] using
        Nat.zero_lt_succ slice.restTys.length
    simp only [List.length_append, List.length_reverse,
      (entryCells_targets setup.g.sig.params setup.passed 0 setup.entry setup.entryFound).2,
      setup.targetsLen]
    omega

private theorem laid_of_slice_frame (setup : CallSetup) (slice : SliceSetup setup)
    (lenEq : ((slice.arr.drop slice.start).take slice.len).length = slice.len) :
    slice.embed.frame (setup.entry.params.reverse ++ setup.entry.targets.reverse) =
        (setup.entry.params.map slice.embed.val).reverse ++
          (List.zipWith copy setup.tys setup.entry.targets).reverse ∧
      OnRefArgs setup.g.sig.params setup.passed 0 (RefBindAt slice.embed setup.refs) := by
  have atw : slice.embed.at? 0 = some slice.win := rfl
  refine ⟨?_, slice.onRefArgs ?_ (fun k _ _ _ le => slice.free k le)⟩
  · rw [slice.targetsEq, slice.tysEq, List.reverse_cons, ← List.append_assoc,
      frame_append_free slice.embed _ _
        (fun _ lo _ => slice.free _ (by simpa only [List.length_singleton] using lo))]
    simp only [List.zipWith, copy, isSlice, ↓reduceIte, List.reverse_cons, Embed.frame,
      List.length_nil, atw, Option.isSome_some, List.map_append, List.map_reverse,
      List.append_assoc, List.append_cancel_left_eq]
    rw [zipWith_copy_refs _ _ slice.restRef
        (by
          have := setup.tysLen.trans setup.targetsLen.symm
          simpa only [slice.tysEq, slice.targetsEq, List.length_cons, Nat.succ.injEq] using this),
      Embed.vals_free' fun v m =>
        setup.targetsFree v (by simp only [slice.targetsEq, List.mem_cons, m, or_true])]
  · intro _ eq
    cases eq
    simp only [slice.refsEq, List.getElem?_cons_zero, Embed.val, Embed.path, Embed.offset, atw,
      Embed.shiftSel, List.append_nil, Nat.add_zero, Option.some.injEq, Val.slice.injEq, true_and]
    exact lenEq.symm

private theorem laid_of_slice_split (setup : CallSetup) (slice : SliceSetup setup) {low : List Val}
    (lowIs : slice.embed.Low setup.outB.state low) :
    ∃ st1 : State,
      ((slice.arr.drop slice.start).take slice.len).length = slice.len ∧
        (finalValues setup.outB.state (setup.tys.drop 1) 1 = some (setup.finals.drop 1) ∧
          st1.writeBack (setup.tys.drop 1) (setup.refs.drop 1) (setup.finals.drop 1) =
            some setup.st2 ∧
          low = setup.refs.reverse ++ st1.cells) := by
  obtain ⟨E', arr', win⟩ := lowIs
  obtain rfl : arr' = slice.arr := by
    simpa only [slice.getBelow, Option.some.injEq, Val.agg.injEq] using win.got.symm
  have finalsAre := setup.finalsAre
  have writtenR := setup.writtenR
  rw [slice.tysEq] at finalsAre writtenR
  simp only [finalValues, Ty.isByRef, Ty.isExclusive, ↓reduceIte, win.cell] at finalsAre
  cases restFinals : finalValues setup.outB.state slice.restTys 1 <;>
    simp only [restFinals, Option.some.injEq, reduceCtorEq] at finalsAre
  rename_i restF
  have hfin : setup.finals = .agg E' :: restF := finalsAre.symm
  rw [hfin, slice.refsEq] at writtenR
  simp only [State.writeBack, Ty.isExclusive, ↓reduceIte] at writtenR
  cases wrote : setup.st.writeArg (.slice slice.array slice.start slice.len) (.agg E') <;>
    simp only [wrote, reduceCtorEq] at writtenR
  rename_i st1
  simp only [State.writeArg, slice.getA] at wrote
  split at wrote <;> try cases wrote
  rename_i lenN
  have valE' : E'.map slice.embed.val = E' := by
    simpa only [Embed.val, Embed.vals_eq, Val.agg.injEq] using
      Embed.val_free slice.embed _ (setup.back.2 (.agg E') (by simp [hfin]))
  have lenRun : ((slice.arr.drop slice.start).take slice.len).length = slice.len :=
    win.len.symm.trans lenN
  have above :=
    State.set_above (s := ⟨slice.embed.below, [], 0⟩) (above := setup.refs.reverse) rfl wrote
  have setLow := win.set
  dsimp only [SliceSetup.win] at setLow
  rw [valE', lenRun] at setLow
  rw [setLow, Option.some.injEq] at above
  exact
    ⟨st1, lenRun, by
      simpa only [slice.tysEq, hfin, List.drop_succ_cons, List.drop_zero] using restFinals, by
      simpa only [slice.tysEq, slice.refsEq, hfin, List.drop_succ_cons, List.drop_zero] using
        writtenR,
      congrArg State.cells above⟩

private theorem laid_of_slice (setup : CallSetup) {t0 : Ty} {restTys : List Ty}
    (tysEq : setup.tys = .slice true t0 :: restTys)
    (restRef : ∀ ty ∈ restTys, ∃ ex t, ty = .ref ex t) : Nonempty (Laid setup) := by
  cases refsEq : setup.refs with
  | nil =>
    have := setup.refsLen.trans setup.tysLen.symm
    simp [refsEq, tysEq] at this
  | cons sv0 refsR =>
    cases targetsEq : setup.entry.targets with
    | nil =>
      have := setup.targetsLen.trans setup.tysLen.symm
      simp [targetsEq, tysEq] at this
    | cons T0
      targetsR =>
      have hPass :=
        setup.passesK 0 (.slice true t0) sv0 T0 (by simp [tysEq]) (by simp [refsEq])
          (by simp [targetsEq])
      cases sv0 with
      | slice array start len =>
        obtain ⟨arr, getA, rfl⟩ := hPass
        let slice : SliceSetup setup :=
          ⟨t0, restTys, refsR, targetsR, array, start, len, arr, tysEq, restRef, refsEq, targetsEq,
            getA⟩
        obtain ⟨outB', runs, evalOut⟩ :=
          eval_embed setup.ctx slice.embed setup.g.body _
            ⟨setup.entry.params.reverse ++ setup.entry.targets.reverse, setup.st.world, 0⟩ _
            setup.outB setup.movable setup.scope (laid_of_slice_fits setup slice) setup.ranB
        obtain ⟨low, cells, lowIs⟩ := evalOut.ran.holds.cells
        obtain ⟨st1, lenRun, hSplit⟩ := laid_of_slice_split setup slice lowIs
        obtain ⟨hFrame, hBind⟩ := laid_of_slice_frame setup slice lenRun
        exact
          ⟨⟨slice.embed, 1, st1, outB', rfl, hFrame, runs, evalOut, hBind, by simp [slice.tysEq],
              slice.free, by simpa [slice.tysEq] using restRef, fun _ => by
              simp [slice.tysEq, writeBacks, writesBack], hSplit.1, hSplit.2.1, by
              simpa only [hSplit.2.2, List.append_assoc] using cells⟩⟩
      | _ => simp [Passes] at hPass

/-! ## Running the substitute from a `Laid` layout -/

private theorem runs_of_laid_writeBack (setup : CallSetup) (laid : Laid setup) :
    Runs setup.ctx (writeBacks setup.count (setup.tys.drop laid.j0) laid.j0)
      (laid.mid.push setup.result)
      (.value setup.result
        { laid.mid.push setup.result with cells := laid.top ++ setup.st2.cells }) := by
  have frameLen :
    (laid.embed.frame setup.outB.state.cells).length = setup.g.sig.params.length + setup.count :=
    (Embed.frame_length _ _).trans setup.outLen
  refine
    writeBacks_runs (val := setup.result) rfl (setup.tys.drop laid.j0) (setup.refs.drop laid.j0)
      (setup.finals.drop laid.j0) laid.j0 laid.st1 (laid.mid.push setup.result)
      ⟨by
        simp only [Laid.top, List.cons_append, List.length_cons, List.length_append,
          List.length_drop, frameLen, List.length_reverse, setup.refsLen]
        omega, by simpa only [List.length_drop, setup.tysLen] using Nat.add_sub_of_le laid.split,
        laid.isRef, ?_⟩
      ?_ laid.written (by simp only [State.push, Laid.top, List.cons_append, List.append_assoc])
  · intro k r at'
    rw [List.getElem?_drop] at at'
    have lt : laid.j0 + k < setup.count := by
      simpa only [setup.refsLen] using (List.getElem?_eq_some_iff.mp at').1
    have tyAt :=
      List.getElem?_eq_getElem (l := setup.tys) (i := laid.j0 + k)
        (by simpa [setup.tysLen] using lt)
    obtain ⟨ex, target, eq⟩ := laid.isRef _ (List.mem_of_getElem? (by rwa [List.getElem?_drop]))
    rw [eq] at tyAt
    obtain ⟨i, tyI, rI⟩ := refArgs_getElem _ _ (laid.j0 + k) _ r (pair_of_maps tyAt at')
    exact
      ⟨(setup.passes setup.vals setup.found).1 i ex target r tyI rI, by
        rw [getElem_top (by simp only [List.length_drop, frameLen, Nat.add_sub_cancel_left])
            setup.refsLen lt,
          at']⟩
  · have mapped :=
      finalValues_map (a := setup.outB.state) (b := ⟨laid.top.take (setup.count + 1), [], 0⟩) (f :=
        laid.embed.val) (setup.tys.drop laid.j0) laid.j0 (setup.finals.drop laid.j0)
        (fun ty m =>
          match laid.isRef ty m with
          | ⟨_, _, h⟩ => by simp only [h, Ty.isByRef])
        (fun level low high =>
          cellAt_top setup.outLen
            (by
              simp only [List.length_drop, setup.tysLen] at high
              omega)
            (laid.free level low))
        laid.finalsAt
    rwa [Embed.vals_free' fun v m => setup.back.2 v (List.mem_of_mem_drop m)] at mapped

private theorem runs_of_laid_params (setup : CallSetup)
    (hTransform : TransformSound setup.ctx setup.transform setup.g) (laid : Laid setup) :
    Runs setup.ctx (bindParams setup.body' setup.count setup.g.sig.params setup.args 0 0)
      { setup.st with
        cells := (List.zipWith copy setup.tys setup.entry.targets).reverse ++ laid.embed.below }
      (.value setup.result laid.mid) := by
  let bodySt : State :=
    ⟨laid.embed.frame (setup.entry.params.reverse ++ setup.entry.targets.reverse) ++
        laid.embed.below,
      setup.st.world, 0⟩
  have bodyRun : Runs setup.ctx setup.body' bodySt (unretOutcome laid.outB') := by
    obtain ⟨out', ran', same'⟩ := hTransform bodySt laid.outB' laid.evalOut.visits laid.runs
    exact
      Runs.of_eval (out := unretOutcome out')
        (by
          rw [tailValue_eval setup.ctx (setup.transform setup.g.body) setup.body' bodySt setup.tail,
            ran']
          rfl)
        ⟨by simp only [unretOutcome, same'.1], same'.2⟩
  refine
    (bindParams_runs (count := setup.count) (base := setup.st.cells) (refs := setup.refs) (embed :=
          laid.embed) (any := setup.st) setup.g.sig.params setup.args setup.vals setup.passed 0 0
          setup.entry
          { setup.st with
            cells := (List.zipWith copy setup.tys setup.entry.targets).reverse ++ laid.embed.below }
          setup.found setup.passedFound setup.passedFree laid.refBind setup.entryFound
          (by rw [setup.targetsLen, Nat.zero_add])
          (by
            rw [laid.below, Nat.add_zero,
              List.drop_left' (by simp [setup.tysLen, setup.targetsLen])])
          setup.refsLen (by simp [laid.below, setup.tysLen, setup.targetsLen, setup.refsLen])
          (bodyRun.congr ⟨by simp only [bodySt, laid.frame, List.append_assoc], rfl⟩)).same
      ⟨?_, ?_, ?_⟩
  · have hasResult := setup.hasResult
    simp only [dropOut, unretOutcome, laid.evalOut.ran.signal]
    cases hsig : setup.outB.signal <;>
      simp only [hsig, Signal.result, reduceCtorEq, Option.some.injEq] at hasResult <;>
      subst hasResult <;>
      simp only [Embed.signal, unretSignal, Embed.val_free laid.embed _ setup.back.1, Outcome.value]
  · simp only [dropOut, unretOutcome, laid.low, List.append_assoc]
    rw [List.drop_append_of_le_length (by simp [Embed.frame_length, setup.outLen])]
    simp only [Laid.mid, Outcome.value, List.append_assoc]
  · simpa [Laid.mid, dropOut, unretOutcome, Outcome.value] using laid.evalOut.ran.holds.world.symm

private theorem runs_of_laid (setup : CallSetup)
    (hTransform : TransformSound setup.ctx setup.transform setup.g) (laid : Laid setup) :
    Runs setup.ctx
      (bindRefs (bindCopies setup.inner setup.count setup.tys)
        (refArgs setup.g.sig.params setup.args) 0)
      setup.st
      (.value setup.result
        { setup.st with
          cells := setup.st2.cells, world := setup.outB.state.world }) := by
  have innerRun :
    Runs setup.ctx setup.inner
      { setup.st with
        cells := (List.zipWith copy setup.tys setup.entry.targets).reverse ++ laid.embed.below }
      (Outcome.value setup.result
          { laid.mid.push setup.result with cells := laid.top ++ setup.st2.cells }).pop := by
    have run :=
      Runs.letIn (ty := setup.g.sig.result) (runs_of_laid_params setup hTransform laid)
        (runs_of_laid_writeBack setup laid)
    simp only [CallSetup.inner]
    rw [(laid.writeBacks setup.count).1, (laid.writeBacks setup.count).2]
    split
    · exact run
    · rename_i shared
      rw [writeBacks_shared _ _ (by simpa only [Bool.not_eq_true] using shared)] at run
      exact Runs.of_letIn_var run
  have hEv := refArgs_eval setup.g.sig.params setup.args setup.vals setup.found
  refine
    (bindRefs_runs (refArgs setup.g.sig.params setup.args) 0 setup.refs setup.st
          (by simpa only [List.drop_zero, List.map_map] using hEv.1)
          (bindCopies_runs (count := setup.count) (base := setup.st) setup.tys setup.refs
            setup.entry.targets [] []
            { setup.st with cells := setup.refs.reverse ++ setup.st.cells }
            (setup.tysLen.trans setup.refsLen.symm) (setup.targetsLen.trans setup.refsLen.symm)
            setup.passesK (by simp [setup.refsLen]) (by simp)
            (innerRun.congr ⟨by simp only [laid.below], rfl⟩))).same
      ?_
  rw [show (refArgs setup.g.sig.params setup.args).length = setup.count by
      simpa only [List.length_map] using congrArg List.length hEv.2,
    setup.tysLen]
  refine ⟨rfl, ?_, rfl⟩
  simp only [Laid.top, dropOut, Outcome.pop, State.pop, Outcome.value, List.cons_append,
    List.tail_cons, List.drop_drop]
  exact (List.drop_left' (by simp [Embed.frame_length, setup.outLen, setup.refsLen])).symm

/-- A substitute runs as the call it replaces. -/
private theorem call_statement : Call.Statement := by
  intro ctx callable transform g checked means free hTransform args e sub st out passes ran
  simp only [substituteFnWith, Option.bind_eq_bind] at sub
  obtain ⟨_, hGuard, hBody⟩ := Option.bind_eq_some_iff.mp sub
  have fits := guard_some hGuard
  simp only [Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨shapeOk, scope⟩ := refusal_none fits.2
  cases hTail : tailValue (transform g.body) <;>
    simp only [hTail, Option.bind_none, Option.bind_some, Option.pure_def, Option.some.injEq,
      reduceCtorEq] at hBody
  subst hBody
  rename_i body'
  simp only [Exp.eval] at ran
  split at ran <;> try cases ran
  rename_i vals found
  split at ran <;> try cases ran
  rename_i passed passedFound
  split at ran <;> try cases ran
  rename_i r called
  obtain ⟨st2, written, rfl⟩ := Option.map_eq_some_iff.mp ran
  have passedFree := (passes vals found).2.2 passed passedFound
  have back := free g.name (.head _) passed st.world r passedFree called
  simp only [Ctx.call, means, Fn.meaning] at called
  split at called <;> try cases called
  rename_i entry entryFound
  split at called <;> try cases called
  rename_i outB ranB
  split at called <;> try cases called
  rename_i result finals hasResult hasFinals
  let setup : CallSetup :=
    ⟨ctx, st, g, transform, args, vals, passed, entry, outB, result, finals, st2, body',
      ⟨fun sym m => free sym (.tail _ m), fun visit m =>
        fnVisits_pass (world := st.world)
          ⟨checked.1, checked.2, passedFree, fun sym ms => free sym (.tail _ ms)⟩ visit
          (by simpa only [Borrow.NoAlias.fnVisits, entryFound] using m)⟩,
      passes, hTail, scope, found, passedFound, passedFree, back, entryFound, ranB, hasResult,
      hasFinals, written⟩
  have hEv := refArgs_eval g.sig.params args vals found
  dsimp only
  rw [hEv.2,
    show (refArgs g.sig.params args).length = setup.count by
      simpa only [List.length_map] using congrArg List.length hEv.2]
  have ⟨laid⟩ : Nonempty (Laid setup) :=
    (refusal_shape false g.sig.params vals shapeOk).elim (laid_of_allRef setup) fun sc =>
      let ⟨_, _, hSlice⟩ := sc.2
      laid_of_slice setup hSlice.1 hSlice.2
  exact (runs_of_laid setup hTransform laid).same ⟨rfl, rfl, rfl⟩ st (State.Same.refl st)

/-- The inliner keeps the meaning of a function, by `statement_of_call`. -/
public theorem statement : Statement :=
  statement_of_call call_statement

end Millipede.Inline
