module

public import Millipede.Compile.InlineFrame

/-!
# A substitute runs as its call

`call_statement` proves `Inline.Call.Statement`, so `statement` proves `Inline.Statement`. The
substitute for a call binds each argument passed by reference, a copy of the value each reference
points at and the parameters, runs the callee's body and assigns the copies back. The proof
follows it in that order. `bindRefs_runs`, `bindCopies_runs` and `bindParams_runs` show that the
bindings lay out the callee's entry cells above the arguments and the caller's cells, as
`Embed.Holds` moves them: a slice parameter's target cell is the window onto the run of the
caller's array that the slice names, so the body runs as the callee does by `eval_embed`.
`writeBacks_runs` shows that the assignments after the body write the final values back as
`Core.State.writeBack` does. A slice comes before every reference, so the call writes its
elements back first, as the body writes them in place before the substitute's write-back.

Runs are compared by `Runs`, which ignores the count of steps.
-/

namespace Millipede.Inline

open Millipede.Core
open Borrow.NoAlias (refFree)

/-! ## Runs up to the count of steps -/

/-- A term runs from every state with the cells and world of `st` to an outcome with the signal,
cells and world of `out`, whatever steps each counts. This is a `Prop`. -/
public def Runs (ctx : Ctx) (e : Exp) (st : State) (out : Core.Outcome) : Prop :=
  ∀ st', st.Same st' → ∃ out', e.eval ctx st' = some out' ∧ out.Same out'

/-- An outcome with `k` cells dropped from its state, as the ends of `k` scopes drop them. -/
private def popN : Nat → Core.Outcome → Core.Outcome
  | 0, out => out
  | k + 1, out => (popN k out).pop

private theorem popN_cells :
    ∀ (k : Nat) (out : Core.Outcome), (popN k out).state.cells = out.state.cells.drop k
  | 0, _ => rfl
  | k + 1, out => by simp only [popN, Outcome.pop, State.pop, popN_cells k out, List.tail_drop]

private theorem popN_signal : ∀ (k : Nat) (out : Core.Outcome), (popN k out).signal = out.signal
  | 0, _ => rfl
  | k + 1, out => popN_signal k out

private theorem popN_world : ∀ (k : Nat) (out : Core.Outcome), (popN k out).state.world = out.state.world
  | 0, _ => rfl
  | k + 1, out => popN_world k out

/-- A term that ends normally with a value and leaves the cells and world alone. -/
private theorem runs_value {ctx : Ctx} {e : Exp} {st : State} {v : Val}
    (ran : e.eval ctx st = some (.value v st.tick)) : Runs ctx e st (.value v st) := by
  intro _ same; obtain ⟨out', ran', sameO⟩ := Exp.eval_same same ran; exact ⟨out', ran', sameO⟩

/-- A `let` runs its body from the state its bound term ends in, with the value pushed, and
drops the value's cell at the end. -/
private theorem runs_letIn {ctx : Ctx} {ty : Ty} {bound body : Exp} {st mid : State} {v : Val}
    {out : Core.Outcome} (first : Runs ctx bound st (.value v mid))
    (second : Runs ctx body (mid.push v) out) : Runs ctx (.letIn ty bound body) st out.pop := by
  intro st' same
  obtain ⟨⟨signal, s⟩, ran, signalIs, sameS⟩ := first st'.tick same
  cases signalIs
  obtain ⟨o', ran', sameO⟩ := second (s.push v) (samePush sameS v)
  exact ⟨o'.pop, by simp only [Exp.eval, ran, ran', Option.map_some], samePop sameO⟩

/-- A term runs alike from states with the same cells and world. -/
public theorem Runs.congr {ctx : Ctx} {e : Exp} {a b : State} {out : Core.Outcome}
    (runs : Runs ctx e b out) (cells : a.cells = b.cells) (world : a.world = b.world) :
    Runs ctx e a out := fun st' same => runs st' ⟨cells ▸ same.1, world ▸ same.2⟩

/-- A term that runs to an outcome runs to any outcome with the same signal, cells and world. -/
public theorem Runs.same {ctx : Ctx} {e : Exp} {st : State} {a b : Core.Outcome} (runs : Runs ctx e st a)
    (same : b.Same a) : Runs ctx e st b := by
  intro st' sameSt; obtain ⟨o, ran, sameO⟩ := runs st' sameSt; exact ⟨o, ran, same.trans sameO⟩

/-! ## Variables -/

private theorem shiftAtom_eval {width : Width} {cells : List Val} (k : Nat) (a : Atom) :
    (shiftAtom k a).eval width cells = a.eval width (cells.drop k) := by
  cases a <;> simp only [shiftAtom, Atom.eval, List.getElem?_drop, Nat.add_comm]

private theorem cellAt_var {st : State} {idx : Nat} (lt : idx < st.cells.length) :
    st.cellAt (st.cells.length - 1 - idx) = st.cells[idx]? := by
  simp only [State.cellAt, ite_eq_left (by omega : st.cells.length - 1 - idx < st.cells.length),
    show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega]

private theorem resolve_var {width : Width} {st : State} {idx : Nat} {v : Val}
    (h : st.cells[idx]? = some v) :
    (Place.var idx).resolve width st = some ⟨st.cells.length - 1 - idx, []⟩ ∧
      st.get ⟨st.cells.length - 1 - idx, []⟩ = some v := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  simp only [Place.resolve, State.get, ite_eq_left lt, cellAt_var lt, h, Val.get, and_self]

private theorem resolve_deref {width : Width} {st : State} {idx : Nat} {path : Path}
    (h : st.cells[idx]? = some (.ref path)) :
    (Place.deref (.var idx)).resolve width st = some path := by
  simp only [Place.resolve, ite_eq_left (List.getElem?_eq_some_iff.mp h).1,
    (resolve_var (width := width) h).2]

/-! ## The arguments passed by reference -/

private theorem isByRef_of_exclusive {ty : Ty} (h : ty.isExclusive = true) : ty.isByRef = true := by
  cases ty <;> first | rfl | exact False.elim (Bool.noConfusion h)

/-- How a call passes the argument `r` of a parameter of type `ty` passed by reference as the
target `t`: the value at the place a reference names, or the run of elements a slice names.
This is a `Prop`. -/
private def Passes (st : State) (ty : Ty) (r t : Val) : Prop :=
  match ty, r with
  | .ref .., .ref path => st.get path = some t
  | .slice .., .slice array start len =>
    ∃ arr, st.get array = some (.agg arr) ∧ t = .agg ((arr.drop start).take len)
  | _, _ => False

private theorem passes_of {st : State} {ty : Ty} {r t : Val} (byRef : ty.isByRef = true)
    (pass : st.passArg ty r = some t)
    (refs : ∀ ex target, ty = .ref ex target → ∃ path, r = .ref path)
    (slices : ∀ ex target, ty = .slice ex target → ∃ array start len, r = .slice array start len) :
    Passes st ty r t := by
  cases ty with
  | ref ex target => obtain ⟨path, rfl⟩ := refs ex target rfl; exact pass
  | slice ex target =>
    obtain ⟨array, start, len, rfl⟩ := slices ex target rfl
    simp only [State.passArg, Ty.isByRef] at pass; split at pass <;> cases pass; exact ⟨_, ‹_›, rfl⟩
  | _ => simp only [Ty.isByRef, Bool.false_eq_true] at byRef

/-- The arguments passed by reference evaluate to the values of those parameters. -/
private theorem refArgs_eval {f : Atom → Option Val} :
    ∀ (tys : List Ty) (as : List Atom) (vs : List Val),
      as.mapM f = some vs →
        ((refArgs tys as).map (·.2)).mapM f = some ((refArgs tys vs).map (·.2)) ∧
          (refArgs tys as).map (·.1) = (refArgs tys vs).map (·.1)
  | [], _, _, _ => by simp [refArgs]
  | _ :: _, [], vs, h => by cases h; simp [refArgs]
  | ty :: tys, a :: as, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, value, vs', more, rfl⟩ := h
    have later := refArgs_eval tys as vs' more
    simp only [refArgs]; split <;> simp [value, later.1, later.2]

private theorem refArgs_byRef {α : Type} :
    ∀ (tys : List Ty) (vs : List α), ∀ ty ∈ (refArgs tys vs).map (·.1), ty.isByRef = true
  | [], _ | _ :: _, [] => by simp [refArgs]
  | ty :: tys, _ :: vs => by
    by_cases byRef : ty.isByRef <;> simp only [refArgs, byRef, Bool.false_eq_true, ↓reduceIte]
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]; exact ⟨byRef, refArgs_byRef tys vs⟩
    · exact refArgs_byRef tys vs

/-- An argument passed by reference is the argument of a parameter. -/
private theorem refArgs_getElem {α : Type} :
    ∀ (tys : List Ty) (vs : List α) (k : Nat) (ty : Ty) (v : α),
      (refArgs tys vs)[k]? = some (ty, v) → ∃ i : Nat, tys[i]? = some ty ∧ vs[i]? = some v
  | [], _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [refArgs] at h
  | ty' :: tys, v' :: vs, k, ty, v, h => by
    simp only [refArgs] at h; split at h
    · cases k with
      | zero => cases h; exact ⟨0, rfl, rfl⟩
      | succ k => obtain ⟨i, a, b⟩ := refArgs_getElem tys vs k ty v h; exact ⟨i + 1, a, b⟩
    · obtain ⟨i, a, b⟩ := refArgs_getElem tys vs k ty v h; exact ⟨i + 1, a, b⟩

private theorem passArgs_length {st : State} :
    ∀ {tys : List Ty} {vals passed : List Val},
      st.passArgs tys vals = some passed → vals.length = tys.length
  | [], [], _, _ => rfl
  | _ :: tys, _ :: vs, _, h => by
    simp only [State.passArgs] at h; split at h <;> try cases h
    exact congrArg Nat.succ (passArgs_length ‹st.passArgs tys vs = some _›)
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

/-- The values passed by reference are those a call passes for the arguments. -/
private theorem refArgs_passed {st : State} :
    ∀ (tys : List Ty) (vals passed : List Val),
      st.passArgs tys vals = some passed →
        (refArgs tys vals).map (·.1) = (refArgs tys passed).map (·.1) ∧
          ∀ (k : Nat) (ty : Ty) (r t : Val),
            (refArgs tys vals)[k]? = some (ty, r) →
              (refArgs tys passed)[k]? = some (ty, t) → st.passArg ty r = some t
  | [], [], passed, h => by simp only [State.passArgs, Option.some.injEq] at h; subst h; simp [refArgs]
  | ty :: tys, v :: vs, passed, h => by
    simp only [State.passArgs] at h; split at h <;> try cases h
    rename_i here later one rest; have ih := refArgs_passed tys vs later rest
    by_cases byRef : ty.isByRef
    · simp only [refArgs, byRef, ↓reduceIte, List.map_cons, ih.1, true_and]
      intro k ty' r t a b; cases k with
      | zero => simp at a b; obtain ⟨rfl, rfl⟩ := a; obtain ⟨_, rfl⟩ := b; exact one
      | succ k => exact ih.2 k ty' r t (by simpa using a) (by simpa using b)
    · simp only [refArgs, byRef, Bool.false_eq_true, ↓reduceIte]; exact ih
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [State.passArgs] at h

private theorem byRef_cases {ty : Ty} (h : ty.isByRef = true) :
    (∃ ex target, ty = .ref ex target) ∨ ∃ ex target, ty = .slice ex target := by
  cases ty with
  | ref ex target => exact .inl ⟨ex, target, rfl⟩
  | slice ex target => exact .inr ⟨ex, target, rfl⟩
  | _ => exact False.elim (Bool.noConfusion h)

private theorem entryCells_value {ty : Ty} {tys : List Ty} {v : Val} {vs : List Val} {next : Nat}
    (byValue : ty.isByRef = false) :
    entryCells (ty :: tys) (v :: vs) next =
      (entryCells tys vs next).map fun later => ⟨v :: later.params, later.targets⟩ := by
  cases ty <;> first | exact False.elim (Bool.noConfusion byValue) | rfl

private theorem entryCells_ref_inv {ty : Ty} {tys : List Ty} {v : Val} {vs : List Val} {next : Nat}
    {entry : EntryCells} (isRef : ty.isByRef = true)
    (h : entryCells (ty :: tys) (v :: vs) next = some entry) :
    ∃ p later, entryCells tys vs (next + 1) = some later ∧
        entry = ⟨p :: later.params, v :: later.targets⟩ ∧
        (∀ ex target, ty = .ref ex target → p = .ref ⟨next, []⟩) ∧
        (∀ ex target, ty = .slice ex target → ∃ elems, v = .agg elems ∧ p = .slice ⟨next, []⟩ 0 elems.length) := by
  rcases byRef_cases isRef with ⟨ex, target, rfl⟩ | ⟨ex, target, rfl⟩
  · simp only [entryCells, Option.map_eq_some_iff] at h; obtain ⟨later, found, rfl⟩ := h
    exact ⟨_, later, found, rfl, fun _ _ _ => rfl, fun _ _ h => by cases h⟩
  · cases v with
    | agg elems =>
      simp only [entryCells, Option.map_eq_some_iff] at h; obtain ⟨later, found, rfl⟩ := h
      exact ⟨_, later, found, rfl, (fun _ _ h => by cases h), fun _ _ _ => ⟨elems, rfl, rfl⟩⟩
    | _ => simp [entryCells] at h

/-- The entry cells' targets are the values passed by reference. -/
private theorem entryCells_targets :
    ∀ (tys : List Ty) (passed : List Val) (next : Nat) (entry : EntryCells),
      entryCells tys passed next = some entry →
        entry.targets = (refArgs tys passed).map (·.2) ∧ entry.params.length = tys.length
  | [], [], _, entry, h => by cases h; exact ⟨rfl, rfl⟩
  | ty :: tys, v :: vs, next, entry, h => by
    by_cases byRef : ty.isByRef
    · obtain ⟨_, later, found, rfl, _⟩ := entryCells_ref_inv byRef h
      have ih := entryCells_targets tys vs _ later found
      simp only [refArgs, byRef, ↓reduceIte, List.map_cons, ih.1, List.length_cons, ih.2, and_self]
    · simp only [Bool.not_eq_true] at byRef
      rw [entryCells_value byRef, Option.map_eq_some_iff] at h; obtain ⟨later, found, rfl⟩ := h
      have ih := entryCells_targets tys vs _ later found
      simp only [refArgs, byRef, Bool.false_eq_true, ↓reduceIte, ih.1, List.length_cons, ih.2, and_self]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h

/-- Each argument passed by reference passes its target as `Passes` says. -/
private theorem refArgs_passes {width : Width} {st : State} {sig : Sig} {args : List Atom}
    {vals passed : List Val} (found : args.mapM (Atom.eval width st.cells) = some vals)
    (passes : ArgsPassed width st sig args)
    (passedFound : st.passArgs sig.params vals = some passed) (k : Nat) (ty : Ty) (r t : Val)
    (val : (refArgs sig.params vals)[k]? = some (ty, r))
    (pass : (refArgs sig.params passed)[k]? = some (ty, t)) : Passes st ty r t := by
  obtain ⟨i, tyAt, rAt⟩ := refArgs_getElem _ _ k ty r val
  refine passes_of (refArgs_byRef _ vals ty (List.mem_map.mpr ⟨_, List.mem_of_getElem? val, rfl⟩))
    ((refArgs_passed _ _ _ passedFound).2 k ty r t val pass)
    (fun ex target isRef => by subst isRef; exact (passes vals found).1 i ex target r tyAt rAt)
    (fun ex target isSlice' => by subst isSlice'; exact (passes vals found).2.1 i ex target r tyAt rAt)

private theorem paramsRefusal_byValue {refSeen : Bool} {ty : Ty} {tys : List Ty}
    (h : ty.isByRef = false) : paramsRefusal refSeen (ty :: tys) = paramsRefusal refSeen tys := by
  cases ty <;> first | exact False.elim (Bool.noConfusion h) | rfl

/-- The types of the parameters passed by reference, when the inliner passes them: references,
after one exclusive slice when no earlier parameter is passed by reference. -/
private theorem refusal_shape {α : Type} :
    ∀ (refSeen : Bool) (tys : List Ty) (xs : List α),
      paramsRefusal refSeen tys = none →
        (∀ ty ∈ (refArgs tys xs).map (·.1), ∃ ex t, ty = .ref ex t) ∨
          (refSeen = false ∧ ∃ t rest, (refArgs tys xs).map (·.1) = .slice true t :: rest ∧
            ∀ ty ∈ rest, ∃ ex t, ty = .ref ex t)
  | _, [], _, _ | _, _ :: _, [], _ =>
    .inl fun _ m => by simp only [refArgs, List.map_nil, List.not_mem_nil] at m
  | refSeen, ty :: tys, _ :: xs, h => by
    by_cases isRef : ty.isByRef
    · rcases byRef_cases isRef with ⟨ex, target, rfl⟩ | ⟨ex, target, rfl⟩
      · simp only [paramsRefusal] at h; split at h; · cases h
        rcases refusal_shape true tys xs h with all | ⟨no, _⟩
        · exact .inl fun ty' m => by
            simp only [refArgs, Ty.isByRef, ↓reduceIte, List.map_cons, List.mem_cons] at m
            exact m.elim (fun eq => ⟨ex, target, eq⟩) (all ty')
        · cases no
      · cases ex <;> cases refSeen <;>
          simp only [paramsRefusal, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
            reduceCtorEq] at h
        rcases refusal_shape true tys xs h with all | ⟨no, _⟩
        · exact .inr ⟨rfl, target, _, by simp [refArgs, Ty.isByRef], all⟩
        · cases no
    · simp only [Bool.not_eq_true] at isRef; rw [paramsRefusal_byValue isRef] at h
      simp only [refArgs, isRef, Bool.false_eq_true, ↓reduceIte]
      exact refusal_shape refSeen tys xs h

/-- A function the inliner can substitute has parameters it can pass and a body in scope of
them. -/
private theorem refusal_none {g : Fn} (h : (refusal g).isNone = true) :
    paramsRefusal false g.sig.params = none ∧ inScope g.sig.params.length g.body = true := by
  simp only [refusal] at h
  split at h; · cases h
  split at h; · cases h
  split at h
  · exact ⟨‹_›, ‹_›⟩
  · cases h

/-- A call writes back only through its arguments passed by reference. -/
private theorem writeBack_refArgs :
    ∀ (st : State) (tys : List Ty) (vals finals : List Val),
      tys.length = vals.length →
        st.writeBack tys vals finals =
          st.writeBack ((refArgs tys vals).map (·.1)) ((refArgs tys vals).map (·.2)) finals
  | _, [], [], _, _ => rfl
  | st, ty :: tys, v :: vs, finals, lengths => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at lengths
    simp only [refArgs]
    split
    · simp only [List.map_cons, State.writeBack]
      split <;> (try split) <;> (try split) <;>
        first | rfl | exact writeBack_refArgs _ tys vs _ lengths
    · rename_i byValue
      have shared : ty.isExclusive = false := by
        cases exclusive : ty.isExclusive <;> first | rfl | exact absurd (isByRef_of_exclusive exclusive) byValue
      simp only [State.writeBack, shared, Bool.false_eq_true, ↓reduceIte]
      exact writeBack_refArgs st tys vs finals lengths
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by cases h

/-- The final values of a function come only from its parameters passed by reference. -/
private theorem finalValues_refArgs (st : State) :
    ∀ (tys : List Ty) (vals : List Val) (next : Nat),
      tys.length = vals.length →
        finalValues st tys next = finalValues st ((refArgs tys vals).map (·.1)) next
  | [], [], _, _ => rfl
  | ty :: tys, v :: vs, next, lengths => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at lengths
    simp only [refArgs]
    split
    · simp only [List.map_cons, finalValues, *, ↓reduceIte, finalValues_refArgs st tys vs _ lengths]
    · simp only [finalValues, *, Bool.false_eq_true, ↓reduceIte]
      exact finalValues_refArgs st tys vs next lengths
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

/-! ## The bindings before the body -/

/-- The `let`s of the arguments passed by reference, the first under `k` bindings, push the
arguments' values in order. -/
private theorem bindRefs_runs {ctx : Ctx} {rest : Exp} {out : Core.Outcome} :
    ∀ (refs : List (Ty × Atom)) (k : Nat) (vs : List Val) (st : State),
      (refs.map (·.2)).mapM (Atom.eval ctx.width (st.cells.drop k)) = some vs →
        Runs ctx rest { st with cells := vs.reverse ++ st.cells } out →
        Runs ctx (bindRefs rest refs k) st (popN refs.length out)
  | [], _, vs, st, found, runs => by
    cases found; exact runs.congr rfl rfl
  | (_, a) :: more, k, vs, st, found, runs => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at found
    obtain ⟨v, value, vs', rest', rfl⟩ := found
    refine runs_letIn (runs_value ?_) (bindRefs_runs more (k + 1) vs' (st.push v) rest' ?_)
    · simp only [Exp.eval, shiftAtom_eval, value, Option.map_some]
    · exact runs.congr (by simp [State.push]) rfl

/-- The copy a substitute binds for a target: `()` for a slice's, whose elements stay in the
caller's array, and the target itself for a reference's. -/
private def copy (ty : Ty) (t : Val) : Val :=
  if isSlice ty then .unit else t

/-- The `let`s of the copies push the values the references point at in order, and `()` for a
slice. Each copy reads through the reference `count` bindings down, the next reference after the
copies made. -/
private theorem bindCopies_runs {ctx : Ctx} {rest : Exp} {out : Core.Outcome} {count : Nat} {base : State} :
    ∀ (tys : List Ty) (refs targets done mid : List Val) (st : State),
      tys.length = refs.length →
        targets.length = refs.length →
        (∀ (k : Nat) (ty : Ty) (r t : Val),
          tys[k]? = some ty → refs[k]? = some r → targets[k]? = some t → Passes base ty r t) →
        done.length + refs.length = count →
        st.cells = done ++ refs.reverse ++ mid ++ base.cells →
        Runs ctx rest { st with cells := (List.zipWith copy tys targets).reverse ++ st.cells } out →
        Runs ctx (bindCopies rest count tys) st (popN tys.length out)
  | [], [], [], _, _, st, _, _, _, _, _, runs => runs.congr rfl rfl
  | ty :: tys, r :: refs, t :: targets, done, mid, st, tysLen, targetsLen, passes, counted, cells,
    runs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at tysLen targetsLen
    have here := passes 0 ty r t rfl rfl rfl
    have next :=
      bindCopies_runs (count := count) (base := base) tys refs targets (copy ty t :: done)
        (r :: mid) (st.push (copy ty t)) tysLen targetsLen (fun k => passes (k + 1))
        (by simp at counted ⊢; omega) (by simp [State.push, cells])
        (runs.congr (by simp [State.push, List.zipWith]) rfl)
    simp only [bindCopies]; unfold Passes at here
    split at here
    · rename_i path
      simp only [copy, isSlice, Bool.false_eq_true, ↓reduceIte] at next ⊢
      have ref : st.cells[count - 1]? = some (.ref path) := by
        rw [cells, show count - 1 = done.length + refs.reverse.length by simp at counted ⊢; omega,
          List.reverse_cons]
        simp only [List.append_assoc, List.singleton_append]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_right (by omega), Nat.sub_self]; rfl
      refine runs_letIn (runs_value ?_) next
      simp only [Exp.eval, resolve_deref ref]
      rw [get_above (s := st) (above := done ++ (Val.ref path :: refs).reverse ++ mid) (by simp [cells]) here]; rfl
    · simp only [copy, isSlice, ↓reduceIte] at next ⊢
      exact runs_letIn (runs_value (by simp [Exp.eval, Atom.eval])) next
    · exact here.elim
  | [], _ :: _, _, _, _, _, h, _, _, _, _, _ | _ :: _, [], _, _, _, _, h, _, _, _, _, _ | [], [],
    _ :: _, _, _, _, _, h, _, _, _, _ | _ :: _, _ :: _, [], _, _, _, _, h, _, _, _, _ => by simp at h

/-- What the substitute binds for a parameter of type `ty` with argument `a`, passed as `v`, the
`j`th passed by reference if it is: a reference's target cell is not the window, a slice is the
slice argument, which the slice of its target cell moves to, and any other parameter's argument
has the value passed, without references, in the caller's cells `base`. This is a `Prop`. -/
private def ArgAt (width : Width) (base : List Val) (embed : Embed) (refs : List Val) (ty : Ty) (a : Atom)
    (v : Val) (j : Nat) : Prop :=
  if ty.isByRef then
    if isSlice ty then
      ∀ elems, v = .agg elems → refs[j]? = some (embed.val (.slice ⟨j, []⟩ 0 elems.length))
    else embed.at? j = none
  else a.eval width base = some v ∧ refFree v = true

/-- What the callee's frame holds for a parameter of type `ty`, passed as `v`, the `j`th passed
by reference if it is: a reference's target cell is not the window, a slice of the window lies
inside it, and any other value holds no reference. This is a `Prop`. -/
private def ParamOk (embed : Embed) (ty : Ty) (_ : Atom) (v : Val) (j : Nat) : Prop :=
  if ty.isByRef then
    if isSlice ty then ∀ elems, v = .agg elems → embed.okVal (.slice ⟨j, []⟩ 0 elems.length) = true
    else embed.at? j = none
  else refFree v = true

/-- Each parameter satisfies `Q`, given its type, argument, value passed and, if it is passed by
reference, its index among those, counted from `j`. This is a `Prop`. -/
private def EachParam (Q : Ty → Atom → Val → Nat → Prop) : List Ty → List Atom → List Val → Nat → Prop
  | [], [], [], _ => True
  | ty :: tys, a :: as, v :: vs, j =>
    Q ty a v j ∧ EachParam Q tys as vs (if ty.isByRef then j + 1 else j)
  | [], _ :: _, _, _ | [], [], _ :: _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => False

private theorem eachParam_of {Q : Ty → Atom → Val → Nat → Prop} {width : Width} {base : List Val}
    {any : State} :
    ∀ (tys : List Ty) (as : List Atom) (vs passed : List Val) (j : Nat),
      as.mapM (Atom.eval width base) = some vs → any.passArgs tys vs = some passed →
        (∀ v ∈ passed, refFree v = true) →
        (∀ ty a v j', ty.isByRef = false → a.eval width base = some v → refFree v = true → Q ty a v j') →
        (∀ (k : Nat) (ty : Ty) (a : Atom) (v : Val),
          (refArgs tys passed)[k]? = some (ty, v) → Q ty a v (j + k)) →
        EachParam Q tys as passed j
  | [], [], vs, passed, _, found, passedFound, _, _, _ => by
    cases found; cases passed <;> first | exact trivial | cases passedFound
  | ty :: tys, a :: as, vs, passed, j, found, passedFound, free, byValue, byRef => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at found
    obtain ⟨v, value, vs', more, rfl⟩ := found
    simp only [State.passArgs] at passedFound; split at passedFound <;> try cases passedFound
    rename_i here later one rest; simp only [List.mem_cons, forall_eq_or_imp] at free
    by_cases isRef : ty.isByRef
    · have list : refArgs (ty :: tys) (here :: later) = (ty, here) :: refArgs tys later := by
        simp only [refArgs, isRef, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · simpa only [list, List.getElem?_cons_zero, Nat.add_zero] using
          byRef 0 ty a here (by simp only [list, List.getElem?_cons_zero])
      · simp only [isRef, ↓reduceIte]
        exact eachParam_of tys as vs' later (j + 1) more rest free.2 byValue fun k ty' a' v' h => by
          have := byRef (k + 1) ty' a' v' (by simpa only [list, List.getElem?_cons_succ] using h)
          rwa [show j + (k + 1) = j + 1 + k by omega] at this
    · simp only [Bool.not_eq_true] at isRef; simp only [State.passArg, isRef, Option.some.injEq] at one
      subst one
      refine ⟨byValue ty a v j isRef value free.1, ?_⟩
      simp only [isRef, Bool.false_eq_true, ↓reduceIte]
      exact eachParam_of tys as vs' later j more rest free.2 byValue fun k ty' a' v' h =>
        byRef k ty' a' v' (by simpa only [refArgs, isRef, Bool.false_eq_true, ↓reduceIte] using h)
  | [], _ :: _, _, _, _, found, passedFound, _, _, _ | _ :: _, [], _, _, _, found, passedFound, _, _, _ => by
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at found
    first | (obtain ⟨_, _, _, _, rfl⟩ := found; cases passedFound) | (subst found; cases passedFound)

/-- The parameters of the callee's frame name the window only through its elements. -/
private theorem params_fine {embed : Embed} :
    ∀ (tys : List Ty) (as : List Atom) (passed : List Val) (j : Nat) (entry : EntryCells),
      EachParam (ParamOk embed) tys as passed j →
        entryCells tys passed j = some entry → ∀ p ∈ entry.params, embed.okVal p = true
  | [], [], [], _, entry, _, found => by
    cases found; intro _ m; cases m
  | ty :: tys, a :: as, v :: vs, j, entry, ⟨ok, later⟩, found => by
    by_cases isRef : ty.isByRef
    · simp only [isRef, ↓reduceIte] at later
      obtain ⟨p, entry', found', rfl, isR, isS⟩ := entryCells_ref_inv isRef found
      simp only [List.mem_cons, forall_eq_or_imp]
      refine ⟨?_, params_fine tys as vs (j + 1) entry' later found'⟩
      rcases byRef_cases isRef with ⟨ex, target, rfl⟩ | ⟨ex, target, rfl⟩
      · simp only [ParamOk, Ty.isByRef, isSlice, ↓reduceIte, Bool.false_eq_true] at ok
        simp only [isR ex target rfl, Embed.okVal, Embed.whole, ok, Option.isSome_none,
          Bool.false_and, Bool.not_false]
      · obtain ⟨elems, rfl, rfl⟩ := isS ex target rfl
        exact ok elems rfl
    · simp only [Bool.not_eq_true] at isRef
      simp only [isRef, Bool.false_eq_true, ↓reduceIte] at later
      rw [entryCells_value isRef, Option.map_eq_some_iff] at found
      obtain ⟨entry', found', rfl⟩ := found
      simp only [ParamOk, isRef, Bool.false_eq_true, ↓reduceIte] at ok
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨Embed.okVal_free embed v ok, params_fine tys as vs j entry' later found'⟩
  | [], _ :: _, _, _, _, h, _ | [], [], _ :: _, _, _, h, _ | _ :: _, [], _, _, _, h, _ | _ :: _,
    _ :: _, [], _, _, h, _ => False.elim h

/-- The `let`s of the parameters push the callee's entry cells, moved by `embed`. A reference
parameter, the `j`th passed by reference, borrows its copy, which sits at level `j` above the
cells below the frame; a slice parameter is its argument, `count` bindings below its copy; and
any other parameter is bound to its argument, read in the caller's cells below the arguments
passed by reference and their copies. -/
private theorem bindParams_runs {ctx : Ctx} {body : Exp} {out : Core.Outcome} {count : Nat}
    {base : List Val} {embed : Embed} {refs : List Val} :
    ∀ (tys : List Ty) (as : List Atom) (passed : List Val) (i j : Nat) (entry : EntryCells)
      (st : State),
      EachParam (ArgAt ctx.width base embed refs) tys as passed j →
        entryCells tys passed j = some entry →
        j + entry.targets.length = count →
        st.cells.drop (count + i) = refs.reverse ++ base →
        refs.length = count →
        st.cells.length = i + count + embed.below.length →
        Runs ctx body { st with cells := (entry.params.map embed.val).reverse ++ st.cells } out →
        Runs ctx (bindParams body count tys as i j) st (popN tys.length out)
  | [], [], [], _, _, entry, st, _, found, _, _, _, _, runs => by
    cases found; exact runs.congr rfl rfl
  | ty :: tys, a :: as, v :: vs, i, j, entry, st, ⟨arg, args⟩, found, counted, low, refsLen, len,
    runs => by
    simp only [bindParams]
    have low' : ∀ x, (st.push x).cells.drop (count + (i + 1)) = refs.reverse ++ base := fun x => by
      rw [show count + (i + 1) = (count + i) + 1 by omega]; exact low
    have below : st.cells.drop (2 * count + i) = base := by
      rw [show 2 * count + i = (count + i) + count by omega, ← List.drop_drop, low,
        List.drop_left' (by simp [refsLen])]
    by_cases isRef : ty.isByRef
    · simp only [isRef, ↓reduceIte] at args ⊢
      obtain ⟨p, later, found', rfl, isR, isS⟩ := entryCells_ref_inv isRef found
      simp only [List.length_cons] at counted
      have evalParam :
        (if isSlice ty then Exp.atom (.var (2 * count + i - j - 1))
              else Exp.borrow ty.isExclusive (.var (count + i - j - 1))).eval
            ctx st =
          some (.value (embed.val p) st.tick) := by
        rcases byRef_cases isRef with ⟨ex, target, rfl⟩ | ⟨ex, target, rfl⟩
        · simp only [isSlice, Bool.false_eq_true, ↓reduceIte, ArgAt, Ty.isByRef] at arg ⊢
          rw [isR ex target rfl]
          simp only [Exp.eval, Place.resolve,
            ite_eq_left (by omega : count + i - j - 1 < st.cells.length), Option.map_some,
            Embed.val, Embed.path, arg]
          congr 4; omega
        · obtain ⟨elems, rfl, rfl⟩ := isS ex target rfl
          simp only [isSlice, ↓reduceIte, ArgAt, Ty.isByRef] at arg ⊢
          simp only [Exp.eval, Atom.eval]
          rw [show 2 * count + i - j - 1 = (count + i) + (count - 1 - j) by omega, ← List.getElem?_drop, low,
            List.getElem?_append_left (by simp [refsLen]; omega),
            List.getElem?_reverse (by simp [refsLen]; omega),
            refsLen, show count - 1 - (count - 1 - j) = j by omega, arg elems rfl]; rfl
      exact runs_letIn (v := embed.val p) (runs_value evalParam)
        (bindParams_runs tys as vs (i + 1) (j + 1) later (st.push _) args found' (by omega) (low' _)
          refsLen (by simp [State.push]; omega) (runs.congr (by simp [State.push]) rfl))
    · simp only [Bool.not_eq_true] at isRef
      simp only [isRef, Bool.false_eq_true, ↓reduceIte] at args ⊢
      rw [entryCells_value isRef, Option.map_eq_some_iff] at found
      obtain ⟨later, found', rfl⟩ := found
      simp only [ArgAt, isRef, Bool.false_eq_true, ↓reduceIte] at arg
      exact runs_letIn (runs_value (by simp [Exp.eval, shiftAtom_eval, below, arg.1]))
        (bindParams_runs tys as vs (i + 1) j later (st.push v) args found' counted (low' v)
          refsLen (by simp [State.push]; omega)
          (runs.congr (by simp [State.push, Embed.val_free embed v arg.2]) rfl))
  | [], _ :: _, _, _, _, _, _, args, _, _, _, _, _, _ | [], [], _ :: _, _, _, _, _, args, _, _, _,
    _, _, _ | _ :: _, [], _, _, _, _, _, args, _, _, _, _, _, _ | _ :: _, _ :: _, [], _, _, _, _,
    args, _, _, _, _, _, _ => by simp [EachParam] at args

/-! ## The write-back after the body -/

private theorem runs_of_same {ctx : Ctx} {e : Exp} {st : State} {out out' : Core.Outcome}
    (ran : e.eval ctx st = some out) (same : out'.Same out) : Runs ctx e st out' := by
  intro st' sameSt
  obtain ⟨o, ran', sameO⟩ := Exp.eval_same sameSt ran
  exact ⟨o, ran', same.trans sameO⟩

/-- A sequence whose first term ends normally runs its second term from where the first ends. -/
private theorem runs_seq {ctx : Ctx} {first second : Exp} {st mid : State} {v : Val} {out : Core.Outcome}
    (one : Runs ctx first st (.value v mid)) (two : Runs ctx second mid out) :
    Runs ctx (.seq first second) st out := by
  intro st' same
  obtain ⟨⟨signal, s⟩, ran, signalIs, sameS⟩ := one st'.tick same
  cases signalIs
  obtain ⟨o', ran', sameO⟩ := two s sameS
  exact ⟨o', by simp only [Exp.eval, ran]; exact ran', sameO⟩

private theorem read_var {ctx : Ctx} {st : State} {idx : Nat} {v : Val} (h : st.cells[idx]? = some v) :
    (Exp.read (.var idx)).eval ctx st = some (.value v st.tick) := by
  simp only [Exp.eval, (resolve_var (width := ctx.width) h).1,
    (resolve_var (width := ctx.width) h).2, Option.map_some]

/-- An assignment of a variable's value through a reference to a place in the cells below writes
them as a write of the place in those cells alone does. -/
private theorem assign_eval {ctx : Ctx} {st cur cur' : State} {above : List Val} {dst src : Nat}
    {path : Path} {v : Val} (refIn : st.cells[dst]? = some (.ref path))
    (copyAt : st.cells[src]? = some v) (cells : st.cells = above ++ cur.cells)
    (set : cur.set path v = some cur') :
    (Exp.assign (.deref (.var dst)) (.read (.var src))).eval ctx st =
      some (.value .unit { st.tick.tick with cells := above ++ cur'.cells }) := by
  have read := read_var (ctx := ctx) (st := st.tick) copyAt
  simp only [Exp.eval] at read ⊢
  rw [read]; simp only [Outcome.value]
  rw [resolve_deref (st := st.tick.tick) refIn]
  simp only [set_above (s := st.tick.tick) cells set, Option.map_some]

/-- Where the write-back after a substitute's body finds what it writes, from the `j`th
argument passed by reference on, of types `tys`: above the caller's cells lie `top`, the body's
value, the `count` copies and the `count` arguments, and the arguments `refs` are references
kept in `top`. This is proof-only evidence. -/
public structure WriteBackAt (count : Nat) (top : List Val) (tys : List Ty) (refs : List Val) (j : Nat) :
    Prop where
  /-- `top` holds the value, the copies and the arguments -/
  length : top.length = 2 * count + 1
  /-- the arguments from the `j`th on are the last -/
  counted : j + tys.length = count
  /-- every type is a reference -/
  isRef : ∀ ty ∈ tys, ∃ ex target, ty = .ref ex target
  /-- each argument is a reference, kept in `top` -/
  refs : ∀ k r, refs[k]? = some r → (∃ path, r = .ref path) ∧ top[2 * count - (j + k)]? = some r

public theorem WriteBackAt.next {count j : Nat} {top refs : List Val} {ty : Ty} {tys : List Ty} {r : Val}
    (at' : WriteBackAt count top (ty :: tys) (r :: refs) j) :
    WriteBackAt count top tys refs (j + 1) :=
  ⟨at'.length, by have := at'.counted; simp at this; omega, fun ty member => at'.isRef ty (.tail _ member),
    fun k r found => by simpa [Nat.add_assoc, Nat.add_comm 1] using at'.refs (k + 1) r found⟩

/-- **The write-back assigns each copy back through its reference**, as `State.writeBack` writes
the final values, which the copies hold, back to the places the references name. -/
private theorem writeBacks_runs {ctx : Ctx} {count : Nat} {top : List Val} {v : Val}
    (value : top[0]? = some v) :
    ∀ (tys : List Ty) (refs finals : List Val) (j : Nat) (cur cur' s : State),
      WriteBackAt count top tys refs j →
        finalValues ⟨top.take (count + 1), [], 0⟩ tys j = some finals →
        cur.writeBack tys refs finals = some cur' →
        s.cells = top ++ cur.cells →
        Runs ctx (writeBacks count tys j) s (.value v { s with cells := top ++ cur'.cells })
  | [], refs, finals, j, cur, cur', s, at', found, written, cells => by
    cases found
    cases refs with
    | cons => cases written
    | nil =>
      cases written
      refine runs_of_same (out := .value v s.tick) ?_ ⟨rfl, cells.symm, rfl⟩
      simp only [writeBacks, Exp.eval, Atom.eval, cells,
        List.getElem?_append_left (by rw [at'.length]; omega : 0 < top.length), value, Option.map_some]
  | ty :: tys, [], finals, j, cur, cur', s, at', found, written, cells => by
    cases finals <;> first | cases written | (simp only [State.writeBack] at written; split at written <;> cases written)
  | ty :: tys, r :: refs, finals, j, cur, cur', s, at', found, written, cells => by
    have counted := at'.counted
    simp only [List.length_cons] at counted
    obtain ⟨⟨path, rfl⟩, refAt⟩ := at'.refs 0 r rfl
    simp only [Nat.add_zero] at refAt
    obtain ⟨exclusive, target, rfl⟩ := at'.isRef ty (.head _)
    simp only [finalValues, Ty.isByRef, ↓reduceIte, Ty.isExclusive] at found
    simp only [writeBacks, writesBack]
    cases exclusive
    · -- a shared reference is not written back
      simp only [Bool.false_eq_true, ↓reduceIte] at found ⊢
      simp only [State.writeBack, Ty.isExclusive, Bool.false_eq_true, ↓reduceIte] at written
      exact writeBacks_runs value tys refs finals (j + 1) cur cur' s at'.next found written cells
    · -- an exclusive reference: its copy is read and assigned through it
      simp only [↓reduceIte] at found ⊢
      split at found <;> try cases found
      rename_i final finals' copy more
      simp only [State.writeBack, Ty.isExclusive, ↓reduceIte, State.writeArg] at written
      split at written <;> try cases written
      rename_i cur1 set
      have copyAt : s.cells[count - j]? = some final := by
        rw [cells, List.getElem?_append_left (by rw [at'.length]; omega), ← copy]
        simp only [State.cellAt, List.length_take, at'.length]
        rw [ite_eq_left (by omega), List.getElem?_take, ite_eq_left (by omega)]; congr 1; omega
      have refIn : s.cells[2 * count - j]? = some (.ref path) := by
        rw [cells, List.getElem?_append_left (by rw [at'.length]; omega), refAt]
      exact runs_seq (mid := { s with cells := top ++ cur1.cells }) (v := .unit)
        (runs_of_same (assign_eval refIn copyAt cells set) ⟨rfl, rfl, rfl⟩)
        (writeBacks_runs value tys refs finals' (j + 1) cur1 cur' _ at'.next more written rfl)

/-- Final values read from cells that hold the images of others are the images. -/
private theorem finalValues_map {a b : State} {f : Val → Val} :
    ∀ (tys : List Ty) (next : Nat) (finals : List Val),
      (∀ ty ∈ tys, ty.isByRef = true) →
        (∀ level,
          next ≤ level → level < next + tys.length → b.cellAt level = (a.cellAt level).map f) →
        finalValues a tys next = some finals → finalValues b tys next = some (finals.map f)
  | [], _, finals, _, _, found => by cases found; rfl
  | ty :: tys, next, finals, byRef, cells, found => by
    have ih := finalValues_map (a := a) (b := b) (f := f) tys (next + 1)
    simp only [finalValues, byRef ty (.head _), ↓reduceIte] at found ⊢
    have later : ∀ ty ∈ tys, ty.isByRef = true := fun ty member => byRef ty (.tail _ member)
    have shifted : ∀ level, next + 1 ≤ level → level < next + 1 + tys.length →
        b.cellAt level = (a.cellAt level).map f :=
      fun level low high => cells level (by omega) (by simp only [List.length_cons]; omega)
    by_cases exclusive : ty.isExclusive
    · simp only [exclusive, ↓reduceIte] at found ⊢
      split at found <;> try cases found
      rename_i v more got rest
      rw [cells next (by omega) (by simp only [List.length_cons]; omega), got, ih more later shifted rest]; rfl
    · simp only [exclusive, Bool.false_eq_true, ↓reduceIte] at found ⊢
      exact ih finals later shifted found

/-- A `let` of a term whose body is its variable runs as the term. -/
private theorem runs_of_letIn_var {ctx : Ctx} {ty : Ty} {bound : Exp} {st : State} {out : Core.Outcome}
    (runs : Runs ctx (.letIn ty bound (.atom (.var 0))) st out) : Runs ctx bound st out := by
  intro st' same
  obtain ⟨out', ran, sameO⟩ := runs st'.tick same
  simp only [Exp.eval] at ran
  cases found : bound.eval ctx st'.tick.tick with
  | none =>
    rw [found] at ran; cases ran
  | some o =>
    rw [found] at ran
    obtain ⟨o', ran', sameO'⟩ := Exp.eval_same (a := st'.tick.tick) (b := st') ⟨rfl, rfl⟩ found
    refine ⟨o', ran', sameO.trans (Outcome.Same.trans ?_ sameO')⟩
    obtain ⟨signal, s⟩ := o
    cases signal <;>
      simp only [Atom.eval, State.push, Outcome.pop, Outcome.value, State.pop, Option.map_some,
        List.getElem?_cons_zero, Option.some.injEq] at ran <;>
      subst ran <;>
      exact ⟨rfl, rfl, rfl⟩

private theorem writeBacks_shared {count : Nat} :
    ∀ (tys : List Ty) (j : Nat),
      tys.any writesBack = false → writeBacks count tys j = .atom (.var 0)
  | [], _, _ => rfl
  | ty :: tys, j, shared => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at shared
    simp only [writeBacks, shared.1, Bool.false_eq_true, ↓reduceIte]
    exact writeBacks_shared tys (j + 1) shared.2

/-- The cells above the body's value, the targets' cells of a frame moved by `embed`, hold the
moved values of the frame's cells, counted from level 0 of the frame, outside the window. -/
private theorem cellAt_top {embed : Embed} {frame : State} {value : Val} {rest : List Val}
    {params count level : Nat} (frameLen : frame.cells.length = params + count) (lt : level < count)
    (free : embed.at? level = none) :
    (⟨(value :: (embed.frame frame.cells).drop params ++ rest).take (count + 1), [], 0⟩ : State).cellAt level =
      (frame.cellAt level).map embed.val := by
  have taken : (value :: (embed.frame frame.cells).drop params ++ rest).take (count + 1) =
      [value] ++ (embed.frame frame.cells).drop params := by
    simp only [List.cons_append, List.take_succ_cons]
    rw [List.take_left' (by simp only [List.length_drop, Embed.frame_length, frameLen]; omega)]; rfl
  rw [taken, cellAt_above (st := ⟨(embed.frame frame.cells).drop params, [], 0⟩)
      (by simp only [List.length_drop, Embed.frame_length, frameLen]; omega)]
  have at' := List.getElem?_eq_getElem (l := frame.cells) (i := params + count - 1 - level) (by omega)
  simp only [State.cellAt, List.length_drop, Embed.frame_length, frameLen, List.getElem?_drop]
  have idx : ∀ x, x = params + count - 1 - level →
      (embed.frame frame.cells)[x]? = (frame.cells[params + count - 1 - level]?).map embed.val := by
    rintro x rfl
    rw [Embed.frame_getElem embed _ _ _ at', at',
      show frame.cells.length - 1 - (params + count - 1 - level) = level by omega, free]; rfl
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  exact idx _ (by omega)

/-- The arguments passed by reference are found `2 * count` cells down from the body's value. -/
private theorem getElem_top {value : Val} {copies : List Val} {refs : List Val} {count k : Nat}
    (copiesLen : copies.length = count) (refsLen : refs.length = count) (lt : k < count) :
    (value :: copies ++ refs.reverse)[2 * count - k]? = refs[k]? := by
  rw [show 2 * count - k = (count + 1) + (count - 1 - k) by omega,
    List.getElem?_append_right (by simp only [List.length_cons, copiesLen]; omega)]
  simp only [List.length_cons, copiesLen]
  rw [List.getElem?_reverse (by omega), refsLen]
  congr 1; omega

/-! ## The window -/

private theorem Val.set_get_self :
    ∀ (v : Val) (sel : List Nat) (u : Val), v.get sel = some u → v.set sel u = some v
  | _, [], _, h => by cases h; rfl
  | v, k :: rest, u, h => by
    cases v with
    | agg elems =>
      simp only [Val.get] at h
      cases found : elems[k]? with
      | none => simp [found] at h
      | some elem =>
        simp only [found] at h
        have lt := List.getElem?_eq_some_iff.mp found
        simp only [Val.set, found, Val.set_get_self elem rest u h, Option.some.injEq, Val.agg.injEq]
        rw [← lt.2]; exact List.set_getElem_self lt.1
    | _ => simp [Val.get] at h

/-- Writing a place with the value it holds leaves the state as it is. -/
private theorem State.set_get_self {st : State} {path : Path} {v : Val} (h : st.get path = some v) :
    st.set path v = some st := by
  simp only [State.get] at h
  split at h <;> try cases h
  rename_i cell found
  simp only [State.set, found, Val.set_get_self cell path.sel v h]
  have lt : path.root < st.cells.length := by
    simp only [State.cellAt] at found
    split at found <;> first | omega | cases found
  have got : st.cells[st.cells.length - 1 - path.root]? = some cell := by
    simp only [State.cellAt] at found; rwa [ite_eq_left lt] at found
  have := List.getElem?_eq_some_iff.mp got
  rw [← this.2, List.set_getElem_self]

private theorem take_drop_self {α : Type} (arr : List α) (s n : Nat) :
    arr.take s ++ (arr.drop s).take n ++ arr.drop (s + ((arr.drop s).take n).length) = arr := by
  rw [List.append_assoc, ← List.drop_drop, List.length_take]
  have : (arr.drop s).drop (min n (arr.drop s).length) = (arr.drop s).drop n := by
    rcases Nat.le_total n (arr.drop s).length with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, List.drop_eq_nil_of_le h, List.drop_eq_nil_of_le (by omega)]
  rw [this, List.take_append_drop, List.take_append_drop]

private theorem frame_append_free (embed : Embed) :
    ∀ (xs ys : List Val),
      (∀ level, ys.length ≤ level → level < ys.length + xs.length → embed.at? level = none) →
        embed.frame (xs ++ ys) = xs.map embed.val ++ embed.frame ys
  | [], _, _ => rfl
  | x :: xs, ys, free => by
    simp only [List.cons_append, Embed.frame, List.length_append, List.map_cons]
    rw [free _ (by omega) (by simp; omega),
      frame_append_free embed xs ys (fun l lo hi => free l lo (by simp; omega))]; rfl

private theorem okVal_none {embed : Embed} (none' : embed.window = none) (v : Val) :
    embed.okVal v = true := by
  have free : ∀ level, embed.at? level = none := fun level => by
    simp only [Embed.at?, none', Option.filter_none]
  induction v using Val.rec (motive_2 := fun vs => embed.okVals vs = true) with
  | unit
  | scalar => rfl
  | agg _ ih
  | enum _ _ ih => exact ih
  | ref target =>
    simp only [Embed.okVal, Embed.whole, free, Option.isSome_none, Bool.false_and, Bool.not_false]
  | slice array _ _ => simp only [Embed.okVal, free]
  | nil => rfl
  | cons _ _ a b => simp only [Embed.okVals, a, b, Bool.and_self]

/-! ## The substitute -/

/-- The transformed body with its tail `return`s made values runs as the body does, ending
normally where the body returned. -/
-- readability-allow: binders (combines `TransformSound` with `tailValue_eval` on `g.body`)
private theorem body_runs_with {ctx : Ctx} {g : Fn} {transform : Exp → Exp} {body' : Exp}
    {st : State} {out : Core.Outcome}
    (hTransform : TransformSound ctx transform g)
    (tail : tailValue (transform g.body) = some body')
    (ran : g.body.eval ctx st = some out)
    (vis : ∀ visit ∈ Borrow.NoAlias.visits ctx g.body st, passesArgs ctx.width visit) :
    Runs ctx body' st (unretOutcome out) := by
  obtain ⟨out', ran', same'⟩ := hTransform st out vis ran
  have tailRan : body'.eval ctx st = some (unretOutcome out') := by
    rw [tailValue_eval ctx (transform g.body) body' st tail, ran']
    rfl
  exact runs_of_same tailRan ⟨by
    simp only [unretOutcome, same'.1], same'.2⟩

/-- What a call's run gives its substitute once the arguments passed by reference before the
references are split off: `j0` of them, a slice or none, which the window stands for. The body
runs in the caller's store as `embed` moves it, the substitute binds the slice's argument as the
parameter, and the call writes the slice back first, to `st1`, from which it writes back the
rest. This is proof-only evidence. -/
private structure Laid (ctx : Ctx) (st : State) (g : Fn) (args : List Atom) (passed : List Val)
    (tys : List Ty) (refs : List Val) (entry : EntryCells) (outB : Core.Outcome) (finals : List Val)
    (st2 : State) (embed : Embed) (j0 : Nat) (st1 : State) (outB' : Core.Outcome) : Prop where
  /-- the cells below the frame are the arguments passed by reference and the caller's -/
  below : embed.below = refs.reverse ++ st.cells
  /-- the frame's entry cells in the caller's store are the parameters and the copies -/
  frame :
    embed.frame (entry.params.reverse ++ entry.targets.reverse) =
      (entry.params.map embed.val).reverse ++ (List.zipWith copy tys entry.targets).reverse
  /-- the body runs in the caller's store -/
  runs :
    g.body.eval ctx
        ⟨embed.frame (entry.params.reverse ++ entry.targets.reverse) ++ embed.below, st.world, 0⟩ =
      some outB'
  /-- and its outcome holds the callee's -/
  ran : embed.Ran outB outB'
  /-- every call visited in the embedded body run passes valid arguments -/
  visits :
    ∀ visit ∈ Borrow.NoAlias.visits ctx g.body
      ⟨embed.frame (entry.params.reverse ++ entry.targets.reverse) ++ embed.below, st.world, 0⟩,
      passesArgs ctx.width visit
  /-- the substitute binds the parameters as the callee's entry cells, moved -/
  args : EachParam (ArgAt ctx.width st.cells embed refs) g.sig.params args passed 0
  /-- the arguments split off come first -/
  split : j0 ≤ tys.length
  /-- the window is none of the targets after them -/
  free : ∀ level, j0 ≤ level → embed.at? level = none
  /-- the arguments after them are references -/
  isRef : ∀ ty ∈ tys.drop j0, ∃ ex target, ty = .ref ex target
  /-- the substitute writes back after them -/
  writeBacks :
    ∀ count,
      writeBacks count tys 0 = writeBacks count (tys.drop j0) j0 ∧
        tys.any writesBack = (tys.drop j0).any writesBack
  /-- the final values after them -/
  finalsAt : finalValues outB.state (tys.drop j0) j0 = some (finals.drop j0)
  /-- the call writes them back from `st1` -/
  written : st1.writeBack (tys.drop j0) (refs.drop j0) (finals.drop j0) = some st2
  /-- and the caller's store holds `st1` below the frame after the body -/
  low : outB'.state.cells = embed.frame outB.state.cells ++ refs.reverse ++ st1.cells

private theorem pair_of_maps {α β : Type} {l : List (α × β)} {k : Nat} {a : α} {b : β}
    (first : (l.map (·.1))[k]? = some a) (second : (l.map (·.2))[k]? = some b) :
    l[k]? = some (a, b) := by
  simp only [List.getElem?_map, Option.map_eq_some_iff] at first second
  obtain ⟨⟨a', b'⟩, h, rfl⟩ := first
  obtain ⟨⟨a'', b''⟩, h', rfl⟩ := second
  rw [h] at h'; cases h'; exact h

private theorem passes_ref {st : State} {ex : Bool} {target : Ty} {r t : Val}
    (h : Passes st (.ref ex target) r t) : ∃ path, r = .ref path := by
  cases r <;>
    first
    | exact ⟨_, rfl⟩
    | simp [Passes] at h

private theorem passes_slice {st : State} {ex : Bool} {t : Ty} {r v : Val}
    (h : Passes st (.slice ex t) r v) :
    ∃ A s n arr,
      r = .slice A s n ∧ st.get A = some (.agg arr) ∧ v = .agg ((arr.drop s).take n) := by
  cases r <;> simp [Passes] at h
  obtain ⟨arr, getA, eq⟩ := h; exact ⟨_, _, _, arr, rfl, getA, eq⟩

private theorem zipWith_copy_refs :
    ∀ (tys : List Ty) (targets : List Val),
      (∀ ty ∈ tys, ∃ ex target, ty = .ref ex target) →
        tys.length = targets.length → List.zipWith copy tys targets = targets
  | [], [], _, _ => rfl
  | ty :: tys, t :: targets, refs, lengths => by
    obtain ⟨ex, target, rfl⟩ := refs ty (.head _)
    simp only [List.zipWith, copy, isSlice, Bool.false_eq_true, ↓reduceIte, List.cons.injEq,
      true_and]
    exact
      zipWith_copy_refs tys targets (fun ty member => refs ty (.tail _ member))
        (by simpa using lengths)
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

private theorem cellAt_last {cells : List Val} {x : Val} {world : World} {steps : Nat} :
    (⟨cells ++ [x], world, steps⟩ : State).cellAt 0 = some x := by simp [State.cellAt]

private theorem eachParam_argAt {width : Width} {base : List Val} {any : State} {embed : Embed}
    {refs : List Val} {tys : List Ty} {as : List Atom} {vs passed : List Val}
    (found : as.mapM (Atom.eval width base) = some vs)
    (passedFound : any.passArgs tys vs = some passed)
    (passedFree : ∀ v ∈ passed, refFree v = true)
    (byRef : ∀ (k : Nat) (ty : Ty) (a : Atom) (v : Val),
      (refArgs tys passed)[k]? = some (ty, v) → ArgAt width base embed refs ty a v k) :
    EachParam (ArgAt width base embed refs) tys as passed 0 :=
  eachParam_of _ _ _ _ 0 found passedFound passedFree
    (fun _ _ _ _ h v f => by simp only [ArgAt, h, Bool.false_eq_true, ↓reduceIte, v, f, and_self])
    fun k ty a v h => by simpa only [Nat.zero_add] using byRef k ty a v h

/-- The common setup for a call-site substitution proof, bundling the call's evaluated arguments,
entry cells, body outcome, and frame/write-back facts. This is proof-only evidence. -/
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
  /-- types of by-ref parameters -/
  tys : List Ty
  /-- evaluated by-ref arguments -/
  refs : List Val
  /-- callee entry cells -/
  entry : EntryCells
  /-- callee body outcome -/
  outB : Core.Outcome
  /-- final by-ref values -/
  finals : List Val
  /-- caller state after write-back -/
  st2 : State
  /-- number of by-ref parameters -/
  count : Nat
  /-- call return value -/
  result : Val
  /-- tail-valued transformed callee body -/
  body' : Exp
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
  /-- entry target cells match by-ref passed values -/
  targetsAre : entry.targets = (refArgs g.sig.params passed).map (·.2)
  /-- parameter cell count -/
  paramsLen : entry.params.length = g.sig.params.length
  /-- by-ref parameter types -/
  tysIs : (refArgs g.sig.params vals).map (·.1) = tys
  /-- by-ref types of passed values -/
  passedTys : tys = (refArgs g.sig.params passed).map (·.1)
  /-- length of `tys` -/
  tysLen : tys.length = count
  /-- length of `refs` -/
  refsLen : refs.length = count
  /-- length of `entry.targets` -/
  targetsLen : entry.targets.length = count
  /-- target values hold no references -/
  targetsFree : ∀ v ∈ entry.targets, refFree v = true
  /-- each by-ref parameter passes its target -/
  passesK : ∀ (k : Nat) (ty : Ty) (r t : Val),
    tys[k]? = some ty → refs[k]? = some r → entry.targets[k]? = some t → Passes st ty r t
  /-- callee body is movable into the caller's store -/
  movable : Movable ctx g.body.callees
    (Borrow.NoAlias.visits ctx g.body ⟨entry.params.reverse ++ entry.targets.reverse, st.world, 0⟩)
  /-- callee body preserves cell count -/
  outLen : outB.state.cells.length = g.sig.params.length + count
  /-- final values read from `outB.state` -/
  finalsAre : finalValues outB.state tys 0 = some finals
  /-- write-back produces `st2` -/
  writtenR : st.writeBack tys refs finals = some st2
  /-- by-ref argument atoms evaluate to `refs` -/
  argsR : ((refArgs g.sig.params args).map (·.2)).mapM (Atom.eval ctx.width st.cells) = some refs
  /-- by-ref argument count -/
  countEq : (refArgs g.sig.params args).length = count

private theorem laid_of_allRef (S : CallSetup)
    (allRef : ∀ ty ∈ (refArgs S.g.sig.params S.vals).map (·.1), ∃ ex t, ty = .ref ex t) :
    ∃ embed j0 st1 outB',
      Laid S.ctx S.st S.g S.args S.passed S.tys S.refs S.entry S.outB S.finals S.st2 embed j0 st1
        outB' := by
  let small : State := ⟨S.entry.params.reverse ++ S.entry.targets.reverse, S.st.world, 0⟩
  rw [S.tysIs] at allRef
  let embed : Embed := ⟨S.refs.reverse ++ S.st.cells, none⟩
  have none' : ∀ level, embed.at? level = none := fun _ => rfl
  have fitsB : embed.Fits S.g.sig.params.length small ⟨embed.frame small.cells ++ embed.below, S.st.world, 0⟩ :=
    ⟨⟨⟨embed.below, rfl, rfl⟩, rfl, rfl⟩, fun v _ => okVal_none rfl v, fun w hw => by cases hw⟩
  obtain ⟨outB', runs, eo⟩ := eval_embed S.ctx embed S.g.body _ small _ S.outB S.movable S.scope fitsB S.ranB
  obtain ⟨low, cells, lowIs⟩ := eo.ran.holds.cells
  simp only [Embed.Low] at lowIs
  refine ⟨embed, 0, S.st, outB',
    ⟨rfl, ?_, runs, eo.ran, eo.visits, ?_, Nat.zero_le _, fun level _ => none' level,
      by simpa only [List.drop_zero] using allRef,
      fun _ => by simp only [List.drop_zero, and_self],
      by simpa only [List.drop_zero] using S.finalsAre,
      by simpa only [List.drop_zero] using S.writtenR,
      by rw [cells, lowIs, List.append_assoc]⟩⟩
  · have whole := frame_append_free embed (S.entry.params.reverse ++ S.entry.targets.reverse) [] (fun _ _ _ => rfl)
    simp only [List.append_nil, Embed.frame] at whole
    rw [whole, zipWith_copy_refs _ _ allRef (S.tysLen.trans S.targetsLen.symm), List.map_append,
      List.map_reverse, List.map_reverse, Embed.vals_free' S.targetsFree]
  · refine eachParam_argAt S.found S.passedFound S.passedFree fun k ty _ v h => ?_
    have tyAt : S.tys[k]? = some ty := by simp only [S.passedTys, List.getElem?_map, h, Option.map_some]
    obtain ⟨ex, target, rfl⟩ := allRef ty (List.mem_of_getElem? tyAt)
    exact none' _

private theorem laid_of_slice_fits (S : CallSetup) {t0 : Ty} {restTys : List Ty}
    {A : Path} {s n : Nat} {arr : List Val} {targetsR' : List Val}
    (getA : S.st.get A = some (.agg arr))
    (tysEq : S.tys = .slice true t0 :: restTys)
    (restRef : ∀ ty ∈ restTys, ∃ ex t, ty = .ref ex t)
    (targetsEq : S.entry.targets = .agg ((arr.drop s).take n) :: targetsR') :
    let E := (arr.drop s).take n
    let embed : Embed := ⟨S.refs.reverse ++ S.st.cells, some ⟨0, A, s, E.length⟩⟩
    embed.Fits S.g.sig.params.length ⟨S.entry.params.reverse ++ S.entry.targets.reverse, S.st.world, 0⟩
      ⟨embed.frame (S.entry.params.reverse ++ S.entry.targets.reverse) ++ embed.below, S.st.world, 0⟩ := by
  intro E embed
  have atw : embed.at? 0 = some ⟨0, A, s, E.length⟩ := rfl
  have free' : ∀ level, 1 ≤ level → embed.at? level = none := fun level le => by
    simp only [embed, Embed.at?, Option.filter_some, beq_iff_eq]; split <;> first | rfl | omega
  have freeE : refFree (.agg E) = true := S.targetsFree _ (by rw [targetsEq]; exact .head _)
  have valE : E.map embed.val = E := by
    simpa only [Embed.val, Embed.vals_eq, Val.agg.injEq] using Embed.val_free embed _ freeE
  have getBelow : State.get ⟨embed.below, [], 0⟩ A = some (.agg arr) :=
    get_above (st := S.st) (above := S.refs.reverse) rfl getA
  have refsAt : ∀ (k : Nat) (ty : Ty) (v : Val),
      (refArgs S.g.sig.params S.passed)[k]? = some (ty, v) →
        (k = 0 ∧ ty = .slice true t0 ∧ v = .agg E) ∨ (1 ≤ k ∧ ∃ ex target, ty = .ref ex target) := fun k ty v h => by
    have tyAt : S.tys[k]? = some ty := by rw [S.passedTys, List.getElem?_map, h]; rfl
    have vAt : S.entry.targets[k]? = some v := by rw [S.targetsAre, List.getElem?_map, h]; rfl
    cases k with
    | zero =>
      simp only [tysEq, List.getElem?_cons_zero, Option.some.injEq] at tyAt
      simp only [targetsEq, List.getElem?_cons_zero, Option.some.injEq] at vAt
      exact .inl ⟨rfl, tyAt.symm, vAt.symm⟩
    | succ k =>
      simp only [tysEq, List.getElem?_cons_succ] at tyAt
      exact .inr ⟨Nat.succ_le_succ (Nat.zero_le k), restRef ty (List.mem_of_getElem? tyAt)⟩
  refine ⟨⟨⟨embed.below, rfl, ?_⟩, rfl, rfl⟩, ?_, ?_⟩
  · refine ⟨E, arr, ?_, rfl, getBelow, ?_, ?_⟩
    · simp only [targetsEq, List.reverse_cons, ← List.append_assoc]; exact cellAt_last
    · show E.length = 0 ∨ s + E.length ≤ arr.length
      simp only [E, List.length_take, List.length_drop]; omega
    · rw [valE, take_drop_self]; exact State.set_get_self getBelow
  · intro v member
    simp only [List.mem_append, List.mem_reverse] at member
    rcases member with member | member
    · refine params_fine (embed := embed) S.g.sig.params S.args S.passed 0 S.entry ?_ S.entryFound v member
      refine eachParam_of _ _ _ _ 0 S.found S.passedFound S.passedFree
        (fun _ _ _ _ h _ f => by simp only [ParamOk, h, Bool.false_eq_true, ↓reduceIte, f])
        fun k ty _ v h => ?_
      rcases refsAt k ty v h with ⟨rfl, rfl, rfl⟩ | ⟨le, ex, target, rfl⟩
      · intro elems same; cases same; simp only [Embed.okVal, atw, decide_eq_true_eq, Nat.zero_add, Nat.le_refl]
      · exact free' _ (by omega)
    · exact Embed.okVal_free embed v (S.targetsFree v member)
  · intro w' hw; cases hw
    simp only [List.length_append, List.length_reverse, S.paramsLen, S.targetsLen]
    have : 0 < S.count := by rw [← S.tysLen, tysEq]; exact Nat.zero_lt_succ _
    omega

private theorem cons_of_len_eq_succ {α : Type} {xs : List α} {n : Nat}
    (h : xs.length = n + 1) : ∃ a rest, xs = a :: rest :=
  match xs, h with | a :: rest, _ => ⟨a, rest, rfl⟩

-- readability-allow: length (slice window embedding and write-back split)
private theorem laid_of_slice (S : CallSetup) {t0 : Ty} {restTys : List Ty}
    (tysEq : (refArgs S.g.sig.params S.vals).map (·.1) = .slice true t0 :: restTys)
    (restRef : ∀ ty ∈ restTys, ∃ ex t, ty = .ref ex t) :
    ∃ embed j0 st1 outB',
      Laid S.ctx S.st S.g S.args S.passed S.tys S.refs S.entry S.outB S.finals S.st2 embed j0 st1
        outB' := by
  let small : State := ⟨S.entry.params.reverse ++ S.entry.targets.reverse, S.st.world, 0⟩
  rw [S.tysIs] at tysEq
  obtain ⟨sv, refsR, refsEq⟩ :=
    cons_of_len_eq_succ (n := restTys.length) (S.refsLen.trans (S.tysLen.symm.trans (by simp [tysEq])))
  obtain ⟨T0, targetsR, targetsEq⟩ :=
    cons_of_len_eq_succ (n := restTys.length) (S.targetsLen.trans (S.tysLen.symm.trans (by simp [tysEq])))
  obtain ⟨A, s, hSlice⟩ := passes_slice
    (S.passesK 0 (.slice true t0) sv T0 (by simp only [tysEq, List.getElem?_cons_zero])
      (by simp only [refsEq, List.getElem?_cons_zero])
      (by simp only [targetsEq, List.getElem?_cons_zero]))
  obtain ⟨n, arr, hSlice2⟩ := hSlice
  obtain ⟨rfl, getA, rfl⟩ := hSlice2
  let E := (arr.drop s).take n
  let w : Window := ⟨0, A, s, E.length⟩
  let embed : Embed := ⟨S.refs.reverse ++ S.st.cells, some w⟩
  have atw : embed.at? 0 = some w := rfl
  have free' : ∀ level, 1 ≤ level → embed.at? level = none := fun level le => by
    simp only [embed, Embed.at?, Option.filter_some, w, beq_iff_eq]
    split <;> first | rfl | omega
  have getBelow : State.get ⟨embed.below, [], 0⟩ A = some (.agg arr) :=
    get_above (st := S.st) (above := S.refs.reverse) rfl getA
  obtain ⟨outB', runs, eo⟩ := eval_embed S.ctx embed S.g.body _ small _ S.outB S.movable S.scope
    (laid_of_slice_fits S getA tysEq restRef targetsEq) S.ranB
  obtain ⟨low, cells, lowIs⟩ := eo.ran.holds.cells
  obtain ⟨E', arr', lowRest⟩ := lowIs
  obtain ⟨cellE, lenE, lowRest2⟩ := lowRest
  obtain ⟨getBelow', _, setLow⟩ := lowRest2
  rw [getBelow, Option.some.injEq, Val.agg.injEq] at getBelow'
  subst getBelow'
  have finalsAre := S.finalsAre
  have writtenR := S.writtenR
  rw [tysEq] at finalsAre writtenR
  simp only [finalValues, Ty.isByRef, Ty.isExclusive, ↓reduceIte,
    show S.outB.state.cellAt 0 = some (.agg E') from cellE] at finalsAre
  cases restFinals : finalValues S.outB.state restTys 1 with
  | none => simp [restFinals] at finalsAre
  | some restF =>
    simp only [restFinals, Option.some.injEq] at finalsAre
    have hfin : S.finals = .agg E' :: restF := finalsAre.symm
    rw [hfin, refsEq] at writtenR
    simp only [State.writeBack, Ty.isExclusive, ↓reduceIte] at writtenR
    cases wrote : S.st.writeArg (.slice A s n) (.agg E') <;> simp only [wrote, reduceCtorEq] at writtenR
    rename_i st1
    simp only [State.writeArg, getA] at wrote
    have lenN : E'.length = n := by
      by_cases h : E'.length = n
      · exact h
      · rw [ite_eq_right h] at wrote
        cases wrote
    rw [ite_eq_left lenN] at wrote
    have valE' : E'.map embed.val = E' := by
      simpa only [Embed.val, Embed.vals_eq, Val.agg.injEq] using
        Embed.val_free embed _ (S.back.2 (.agg E') (by simp only [hfin, List.mem_cons, true_or]))
    have lowIs : low = S.refs.reverse ++ st1.cells := by
      have above := set_above (s := ⟨embed.below, [], 0⟩) (above := S.refs.reverse) rfl wrote
      rw [valE', show w.len = n by omega] at setLow
      rw [setLow, Option.some.injEq] at above
      exact congrArg State.cells above
    refine ⟨embed, 1, st1, outB',
      ⟨rfl, ?_, runs, eo.ran, eo.visits, ?_,
        by simpa only [tysEq, List.length_cons] using Nat.succ_le_succ (Nat.zero_le restTys.length), free',
        by simpa only [tysEq, List.drop_succ_cons, List.drop_zero] using restRef,
        fun _ => by simp only [tysEq, writeBacks, writesBack, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add, List.drop_succ_cons, List.drop_zero, List.any_cons, Bool.false_or, and_self],
        by simpa only [tysEq, hfin, List.drop_succ_cons, List.drop_zero] using restFinals,
        by simpa only [tysEq, refsEq, hfin, List.drop_succ_cons, List.drop_zero] using writtenR,
        by simpa only [lowIs, List.append_assoc] using cells⟩⟩
    · rw [targetsEq, tysEq, List.reverse_cons, ← List.append_assoc,
        frame_append_free embed _ _ (fun level lo _ => free' level (by simpa only [List.length_singleton] using lo))]
      simp only [List.zipWith, copy, isSlice, ↓reduceIte, List.reverse_cons, Embed.frame,
        List.length_nil, atw, Option.isSome_some, List.map_append, List.map_reverse,
        List.append_assoc, List.append_cancel_left_eq]
      rw [zipWith_copy_refs _ _ restRef (by
          have := S.tysLen.trans S.targetsLen.symm
          simp only [tysEq, targetsEq, List.length_cons, Nat.succ.injEq] at this
          exact this),
        Embed.vals_free' fun v member => S.targetsFree v (by simp only [targetsEq, List.mem_cons, member, or_true])]
    · refine eachParam_argAt S.found S.passedFound S.passedFree fun k ty _ v h => ?_
      cases k with
      | zero =>
        have tyAt : S.tys[0]? = some ty := by simp only [S.passedTys, List.getElem?_map, h, Option.map_some]
        have vAt : S.entry.targets[0]? = some v := by simp only [S.targetsAre, List.getElem?_map, h, Option.map_some]
        simp only [tysEq, targetsEq, List.getElem?_cons_zero, Option.some.injEq] at tyAt vAt
        subst tyAt vAt
        intro elems same
        cases same
        simp only [refsEq, List.getElem?_cons_zero, Embed.val, Embed.path, Embed.offset, atw,
          Embed.shiftSel, List.append_nil, Nat.add_zero, Option.some.injEq, Val.slice.injEq]
        exact ⟨rfl, rfl, (lenE.symm.trans lenN).symm⟩
      | succ k =>
        have tyAt : S.tys[k + 1]? = some ty := by simp only [S.passedTys, List.getElem?_map, h, Option.map_some]
        simp only [tysEq, List.getElem?_cons_succ] at tyAt
        obtain ⟨ex, target, rfl⟩ := restRef ty (List.mem_of_getElem? tyAt)
        exact free' _ (by omega)

-- readability-allow: binders (combines `CallSetup`, `TransformSound`, and `Laid`)
-- readability-allow: length (chains `bindParams`, `writeBacks`, `bindCopies`, and `bindRefs`)
private theorem runs_of_laid (S : CallSetup) (hTransform : TransformSound S.ctx S.transform S.g)
    {embed : Embed} {j0 : Nat} {st1 : State} {outB' : Core.Outcome}
    (laid : Laid S.ctx S.st S.g S.args S.passed S.tys S.refs S.entry S.outB S.finals S.st2 embed j0 st1 outB') :
    Runs S.ctx (bindRefs (bindCopies
      (if S.tys.any writesBack then
        .letIn S.g.sig.result (bindParams S.body' S.count S.g.sig.params S.args 0 0) (writeBacks S.count S.tys 0)
      else bindParams S.body' S.count S.g.sig.params S.args 0 0) S.count S.tys) (refArgs S.g.sig.params S.args) 0)
      S.st (.value S.result { S.st with cells := S.st2.cells, world := S.outB.state.world }) := by
  have paramsRun :=
    bindParams_runs (body := S.body') (count := S.count) (base := S.st.cells) (embed := embed)
      (refs := S.refs) S.g.sig.params S.args S.passed 0 0 S.entry
      { S.st with cells := (List.zipWith copy S.tys S.entry.targets).reverse ++ embed.below } laid.args
      S.entryFound (by rw [S.targetsLen, Nat.zero_add])
      (by rw [laid.below, Nat.add_zero, List.drop_left'
        (by simp only [List.length_reverse, List.length_zipWith, S.tysLen, S.targetsLen, Nat.min_self])])
      S.refsLen (by
        simp only [laid.below, List.length_append, List.length_reverse, List.length_zipWith,
          S.tysLen, S.targetsLen, S.refsLen, Nat.min_self]
        omega)
      ((body_runs_with hTransform S.tail laid.runs laid.visits).congr (by simp only [laid.frame, List.append_assoc]) rfl)
  have frameLen : (embed.frame S.outB.state.cells).length = S.g.sig.params.length + S.count := by
    simp only [Embed.frame_length, S.outLen]
  let mid : State :=
    { S.st with
      cells := (embed.frame S.outB.state.cells).drop S.g.sig.params.length ++ S.refs.reverse ++ st1.cells
      world := S.outB.state.world }
  have midSame : (Outcome.value S.result mid).Same (popN S.g.sig.params.length (unretOutcome outB')) := by
    refine ⟨?_, ?_, by simpa only [popN_world, unretOutcome, Outcome.value, mid] using laid.ran.holds.world.symm⟩
    · rw [popN_signal]
      have signal := laid.ran.signal
      obtain ⟨signal', s'⟩ := outB'
      have hasResult := S.hasResult
      simp only at signal hasResult ⊢
      subst signal
      cases hsig : S.outB.signal <;> simp only [hsig, Signal.result, reduceCtorEq, Option.some.injEq] at hasResult <;>
        subst hasResult <;> simp only [unretOutcome, Embed.signal, unretSignal, Embed.val_free embed _ S.back.1, Outcome.value]
    · rw [popN_cells]
      simp only [unretOutcome, laid.low, List.append_assoc]
      rw [List.drop_append_of_le_length (by simpa only [Embed.frame_length, S.outLen] using Nat.le_add_right S.g.sig.params.length S.count)]
      simp only [mid, Outcome.value, List.append_assoc]
  let top : List Val := S.result :: (embed.frame S.outB.state.cells).drop S.g.sig.params.length ++ S.refs.reverse
  have topLen : top.length = 2 * S.count + 1 := by
    simp only [top, List.cons_append, List.length_cons, List.length_append, List.length_drop,
      frameLen, List.length_reverse, S.refsLen]
    omega
  have finalsAt : finalValues ⟨top.take (S.count + 1), [], 0⟩ (S.tys.drop j0) j0 = some (S.finals.drop j0) := by
    have mapped :=
      finalValues_map (a := S.outB.state) (b := ⟨top.take (S.count + 1), [], 0⟩) (f := embed.val)
        (S.tys.drop j0) j0 (S.finals.drop j0)
        (fun ty m => match laid.isRef ty m with | ⟨_, _, h⟩ => by simp only [h, Ty.isByRef])
        (fun level low high => cellAt_top S.outLen (by
          simp only [List.length_drop, S.tysLen] at high
          omega) (laid.free level low))
        laid.finalsAt
    rwa [Embed.vals_free' fun v m => S.back.2 v (List.mem_of_mem_drop m)] at mapped
  have refsAt : ∀ (k : Nat) (r : Val), (S.refs.drop j0)[k]? = some r →
      (∃ path, r = .ref path) ∧ top[2 * S.count - (j0 + k)]? = some r := by
    intro k r at'
    rw [List.getElem?_drop] at at'
    have lt : j0 + k < S.count := by simpa only [S.refsLen] using (List.getElem?_eq_some_iff.mp at').1
    refine ⟨?_, by rw [getElem_top (by simp only [List.length_drop, frameLen, Nat.add_sub_cancel_left]) S.refsLen lt, at']⟩
    have tyAt := List.getElem?_eq_getElem (l := S.tys) (i := j0 + k) (by simpa only [S.tysLen] using lt)
    have tAt := List.getElem?_eq_getElem (l := S.entry.targets) (i := j0 + k) (by simpa only [S.targetsLen] using lt)
    obtain ⟨ex, target, eq⟩ := laid.isRef _ (List.mem_of_getElem? (by rwa [List.getElem?_drop]))
    rw [eq] at tyAt
    exact passes_ref (S.passesK (j0 + k) (.ref ex target) r _ tyAt at' tAt)
  have writeRun :=
    writeBacks_runs (ctx := S.ctx) (count := S.count) (top := top) (v := S.result) rfl (S.tys.drop j0)
      (S.refs.drop j0) (S.finals.drop j0) j0 st1 S.st2 (mid.push S.result)
      ⟨topLen, by
        have := laid.split
        simp only [List.length_drop, S.tysLen] at this ⊢
        omega, laid.isRef, refsAt⟩
      finalsAt laid.written (by simp only [mid, State.push, top, List.cons_append, List.append_assoc])
  let after : Core.Outcome := (Outcome.value S.result { mid.push S.result with cells := top ++ S.st2.cells }).pop
  have innerRun : Runs S.ctx
      (if S.tys.any writesBack then
        .letIn S.g.sig.result (bindParams S.body' S.count S.g.sig.params S.args 0 0) (writeBacks S.count S.tys 0)
      else bindParams S.body' S.count S.g.sig.params S.args 0 0)
      { S.st with cells := (List.zipWith copy S.tys S.entry.targets).reverse ++ embed.below } after := by
    have run := runs_letIn (ty := S.g.sig.result) (paramsRun.same midSame) writeRun
    rw [(laid.writeBacks S.count).1, (laid.writeBacks S.count).2]
    split
    · exact run
    · rename_i shared
      rw [writeBacks_shared _ _ (by simpa only [Bool.not_eq_true] using shared)] at run
      exact runs_of_letIn_var run
  have copiesRun :=
    bindCopies_runs (count := S.count) (base := S.st) S.tys S.refs S.entry.targets [] []
      { S.st with cells := S.refs.reverse ++ S.st.cells } (by rw [S.tysLen, S.refsLen])
      (by rw [S.targetsLen, S.refsLen]) S.passesK (by simp only [List.length_nil, Nat.zero_add, S.refsLen])
      (by simp only [List.nil_append, List.append_nil]) (innerRun.congr (by simp only [laid.below]) rfl)
  have refsRun := bindRefs_runs (refArgs S.g.sig.params S.args) 0 S.refs S.st
    (by simpa only [List.drop_zero] using S.argsR) (copiesRun.congr rfl rfl)
  refine refsRun.same ?_
  rw [S.countEq, S.tysLen]
  refine ⟨by simp only [popN_signal, after, Outcome.pop, Outcome.value], ?_,
    by simp only [popN_world, after, Outcome.pop, State.pop, Outcome.value, mid, State.push]⟩
  simp only [popN_cells, after, Outcome.pop, State.pop, Outcome.value, top, List.cons_append,
    List.tail_cons, List.drop_drop]
  exact (List.drop_left' (by
    simp only [List.length_append, List.length_drop, frameLen, List.length_reverse, S.refsLen]
    omega)).symm

/-- **A substitute runs as the call it replaces.** The substitute binds the arguments passed by
reference, the copies of the references' targets and the parameters, which lays out the callee's
entry cells above the arguments, with a slice's target cell the window onto the caller's array,
so the callee's body runs as in the call by `eval_embed`. Its value and final values hold no
reference, so they do not move. The body writes a slice's elements in place, as the call writes
them back first, and the write-back assigns the other final values, which the copies hold,
through the references as the call writes them back. -/
-- readability-allow: length (assembles `CallSetup` and dispatches to `laid_of_allRef`/`laid_of_slice`)
private theorem call_statement : Call.Statement := by
  intro ctx callable transform g checked means free hTransform args e sub st out passes ran
  simp only [substituteFnWith, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at sub
  obtain ⟨_, fits, subRest⟩ := sub
  obtain ⟨body', tail, rfl⟩ := subRest
  have fits := guard_some fits
  simp only [Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨shapeOk, scope⟩ := refusal_none fits.2
  simp only [Exp.eval] at ran
  split at ran <;> (try cases ran)
  rename_i vals found
  split at ran <;> (try cases ran)
  rename_i passed passedFound
  split at ran <;> (try cases ran)
  rename_i r called
  obtain ⟨st2, written, rfl⟩ := Option.map_eq_some_iff.mp ran
  have passedFree := (passes vals found).2.2 passed passedFound
  have back := free g.name (.head _) passed st.world r passedFree called
  simp only [Ctx.call, means, Fn.meaning] at called
  split at called <;> (try cases called)
  rename_i entry entryFound
  split at called <;> (try cases called)
  rename_i outB ranB
  split at called <;> (try cases called)
  rename_i result finals hasResult hasFinals
  simp only at written back ⊢
  obtain ⟨argsR, sameTys⟩ := refArgs_eval g.sig.params args vals found
  obtain ⟨targetsAre, paramsLen⟩ := entryCells_targets g.sig.params passed 0 entry entryFound
  have valsLen : vals.length = g.sig.params.length := passArgs_length passedFound
  have passedTys := (refArgs_passed g.sig.params vals passed passedFound).1
  have countEq : (refArgs g.sig.params args).length = (refArgs g.sig.params vals).length := by
    simpa only [List.length_map] using congrArg List.length sameTys
  rw [sameTys, countEq]
  generalize tysIs : (refArgs g.sig.params vals).map (·.1) = tys at passedTys
  generalize refsIs : (refArgs g.sig.params vals).map (·.2) = refs at argsR
  generalize countIs : (refArgs g.sig.params vals).length = count
  have tysLen : tys.length = count := by rw [← tysIs, List.length_map, countIs]
  have refsLen : refs.length = count := by rw [← refsIs, List.length_map, countIs]
  have targetsLen : entry.targets.length = count := by
    rw [targetsAre, List.length_map, ← tysLen, ← List.length_map (f := (·.1)), passedTys]
  have targetsFree : ∀ v ∈ entry.targets, refFree v = true := fun v member => by
    rw [targetsAre, List.mem_map] at member
    obtain ⟨pair, member, rfl⟩ := member
    exact passedFree pair.2
      (List.mem_of_getElem? (refArgs_getElem g.sig.params passed _ pair.1 pair.2 (List.getElem?_of_mem member).choose_spec).choose_spec.2)
  have passesK : ∀ (k : Nat) (ty : Ty) (r t : Val),
      tys[k]? = some ty → refs[k]? = some r → entry.targets[k]? = some t → Passes st ty r t := by
    intro k ty r t tyAt rAt tAt
    rw [← tysIs] at tyAt
    rw [← refsIs] at rAt
    refine refArgs_passes found passes passedFound k ty r t (pair_of_maps tyAt rAt) (pair_of_maps ?_ ?_)
    · rwa [← passedTys, ← tysIs]
    · rwa [targetsAre] at tAt
  let S : CallSetup :=
    { ctx, st, g, transform, args, vals, passed, tys, refs, entry, outB, finals, st2, count, result,
      body', tail, scope, found, passedFound, passedFree, back, entryFound, ranB, hasResult,
      targetsAre := by rw [targetsAre], paramsLen, tysIs, passedTys, tysLen, refsLen, targetsLen,
      targetsFree, passesK,
      movable := ⟨fun sym member => free sym (.tail _ member), fun visit member =>
        fnVisits_pass (world := st.world)
          ⟨checked.1, checked.2, passedFree, fun sym m => free sym (.tail _ m)⟩ visit
          (by simpa only [Borrow.NoAlias.fnVisits, entryFound] using member)⟩,
      outLen := by
        simpa only [List.length_append, List.length_reverse, paramsLen, targetsLen] using
          Exp.eval_length ctx g.body _ _ ranB,
      finalsAre := by simpa only [← tysIs, ← finalValues_refArgs outB.state g.sig.params vals 0 valsLen.symm] using hasFinals,
      writtenR := by simpa only [← tysIs, ← refsIs, ← writeBack_refArgs st g.sig.params vals finals valsLen.symm] using written,
      argsR := by simpa only [← refsIs, List.map_map] using argsR,
      countEq := countEq.trans countIs }
  rcases refusal_shape false g.sig.params vals shapeOk with allRef | ⟨_, t0, hRest⟩
  · obtain ⟨_, _, hLaid⟩ := laid_of_allRef S allRef
    obtain ⟨_, _, laid⟩ := hLaid
    exact (runs_of_laid S hTransform laid).same ⟨rfl, rfl, rfl⟩ st (State.Same.refl st)
  · obtain ⟨restTys, tysEq, restRef⟩ := hRest
    obtain ⟨_, _, hLaid⟩ := laid_of_slice S tysEq restRef
    obtain ⟨_, _, laid⟩ := hLaid
    exact (runs_of_laid S hTransform laid).same ⟨rfl, rfl, rfl⟩ st (State.Same.refl st)

/-- **The inliner keeps the meaning of a function**, by `statement_of_call`. -/
public theorem statement : Statement :=
  statement_of_call call_statement

end Millipede.Inline
