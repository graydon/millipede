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

@[expose] public section

namespace Millipede.Inline

open Millipede.Core
open Borrow.NoAlias (refFree)

/-! ## Runs up to the count of steps -/

/-- A term runs from every state with the cells and world of `st` to an outcome with the signal,
cells and world of `out`, whatever steps each counts. This is a `Prop`. -/
def Runs (ctx : Ctx) (e : Exp) (st : State) (out : Core.Outcome) : Prop :=
  ∀ st', st.Same st' → ∃ out', e.eval ctx st' = some out' ∧ out.Same out'

/-- An outcome with `k` cells dropped from its state, as the ends of `k` scopes drop them. -/
def popN : Nat → Core.Outcome → Core.Outcome
  | 0, out => out
  | k + 1, out => (popN k out).pop

theorem popN_cells : ∀ (k : Nat) (out : Core.Outcome),
    (popN k out).state.cells = out.state.cells.drop k
  | 0, _ => rfl
  | k + 1, out => by
    simp only [popN, Outcome.pop, State.pop, popN_cells k out, List.tail_drop]

theorem popN_signal : ∀ (k : Nat) (out : Core.Outcome), (popN k out).signal = out.signal
  | 0, _ => rfl
  | k + 1, out => popN_signal k out

theorem popN_world : ∀ (k : Nat) (out : Core.Outcome),
    (popN k out).state.world = out.state.world
  | 0, _ => rfl
  | k + 1, out => popN_world k out

/-- A term that ends normally with a value and leaves the cells and world alone. -/
theorem runs_value {ctx : Ctx} {e : Exp} {st : State} {v : Val}
    (ran : e.eval ctx st = some (.value v st.tick)) : Runs ctx e st (.value v st) := by
  intro _ same
  obtain ⟨out', ran', sameO⟩ := Exp.eval_same same ran
  exact ⟨out', ran', sameO⟩

/-- A `let` runs its body from the state its bound term ends in, with the value pushed, and
drops the value's cell at the end. -/
theorem runs_letIn {ctx : Ctx} {ty : Ty} {bound body : Exp} {st mid : State} {v : Val}
    {out : Core.Outcome} (first : Runs ctx bound st (.value v mid))
    (second : Runs ctx body (mid.push v) out) : Runs ctx (.letIn ty bound body) st out.pop := by
  intro st' same
  obtain ⟨⟨signal, s⟩, ran, signalIs, sameS⟩ := first st'.tick same
  cases signalIs
  obtain ⟨o', ran', sameO⟩ := second (s.push v) (samePush sameS v)
  exact ⟨o'.pop, by simp only [Exp.eval, ran]; rw [ran']; rfl, samePop sameO⟩

/-- A term runs alike from states with the same cells and world. -/
theorem Runs.congr {ctx : Ctx} {e : Exp} {a b : State} {out : Core.Outcome}
    (runs : Runs ctx e b out) (cells : a.cells = b.cells) (world : a.world = b.world) :
    Runs ctx e a out :=
  fun st' same => runs st' ⟨cells ▸ same.1, world ▸ same.2⟩

/-- A term that runs to an outcome runs to any outcome with the same signal, cells and world. -/
theorem Runs.same {ctx : Ctx} {e : Exp} {st : State} {a b : Core.Outcome}
    (runs : Runs ctx e st a) (same : b.Same a) : Runs ctx e st b := by
  intro st' sameSt
  obtain ⟨o, ran, sameO⟩ := runs st' sameSt
  exact ⟨o, ran, same.trans sameO⟩

/-! ## Variables -/

theorem shiftAtom_eval {width : Width} {cells : List Val} (k : Nat) (a : Atom) :
    (shiftAtom k a).eval width cells = a.eval width (cells.drop k) := by
  cases a <;> simp [shiftAtom, Atom.eval, Nat.add_comm]

theorem cellAt_var {st : State} {idx : Nat} (lt : idx < st.cells.length) :
    st.cellAt (st.cells.length - 1 - idx) = st.cells[idx]? := by
  simp only [State.cellAt]
  rw [ite_eq_left (by omega), show st.cells.length - 1 - (st.cells.length - 1 - idx) = idx by omega]

theorem resolve_var {width : Width} {st : State} {idx : Nat} {v : Val}
    (h : st.cells[idx]? = some v) :
    (Place.var idx).resolve width st = some ⟨st.cells.length - 1 - idx, []⟩ ∧
      st.get ⟨st.cells.length - 1 - idx, []⟩ = some v := by
  have lt := (List.getElem?_eq_some_iff.mp h).1
  simp only [Place.resolve, State.get, ite_eq_left lt, cellAt_var lt, h, Val.get, and_self]

theorem resolve_deref {width : Width} {st : State} {idx : Nat} {path : Path}
    (h : st.cells[idx]? = some (.ref path)) :
    (Place.deref (.var idx)).resolve width st = some path := by
  simp only [Place.resolve, ite_eq_left (List.getElem?_eq_some_iff.mp h).1,
    (resolve_var (width := width) h).2]

/-! ## The arguments passed by reference -/

theorem isByRef_of_exclusive {ty : Ty} (h : ty.isExclusive = true) : ty.isByRef = true := by
  cases ty <;> simp_all [Ty.isExclusive, Ty.isByRef]

/-- How a call passes the argument `r` of a parameter of type `ty` passed by reference as the
target `t`: the value at the place a reference names, or the run of elements a slice names.
This is a `Prop`. -/
def Passes (st : State) (ty : Ty) (r t : Val) : Prop :=
  match ty, r with
  | .ref .., .ref path => st.get path = some t
  | .slice .., .slice array start len =>
    ∃ arr, st.get array = some (.agg arr) ∧ t = .agg ((arr.drop start).take len)
  | _, _ => False

theorem passes_of {st : State} {ty : Ty} {r t : Val} (byRef : ty.isByRef = true)
    (pass : st.passArg ty r = some t)
    (refs : ∀ ex target, ty = .ref ex target → ∃ path, r = .ref path)
    (slices : ∀ ex target, ty = .slice ex target → ∃ array start len, r = .slice array start len) :
    Passes st ty r t := by
  cases ty with
  | ref ex target =>
    obtain ⟨path, rfl⟩ := refs ex target rfl
    simpa [Passes, State.passArg, Ty.isByRef] using pass
  | slice ex target =>
    obtain ⟨array, start, len, rfl⟩ := slices ex target rfl
    simp only [State.passArg, Ty.isByRef] at pass
    split at pass <;> cases pass
    exact ⟨_, ‹_›, rfl⟩
  | _ => simp [Ty.isByRef] at byRef

/-- The arguments passed by reference evaluate to the values of those parameters. -/
theorem refArgs_eval {f : Atom → Option Val} : ∀ (tys : List Ty) (as : List Atom) (vs : List Val),
    as.mapM f = some vs →
    ((refArgs tys as).map (·.2)).mapM f = some ((refArgs tys vs).map (·.2)) ∧
      (refArgs tys as).map (·.1) = (refArgs tys vs).map (·.1)
  | [], _, _, _ => by simp [refArgs]
  | _ :: _, [], vs, h => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; simp [refArgs]
  | ty :: tys, a :: as, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, value, vs', more, rfl⟩ := h
    have later := refArgs_eval tys as vs' more
    simp only [refArgs]
    split <;> simp [value, later.1, later.2]

theorem refArgs_byRef {α : Type} : ∀ (tys : List Ty) (vs : List α),
    ∀ ty ∈ (refArgs tys vs).map (·.1), ty.isByRef = true
  | [], _ | _ :: _, [] => by simp [refArgs]
  | ty :: tys, v :: vs => by
    simp only [refArgs]
    split <;> simp_all [refArgs_byRef tys vs]

/-- An argument passed by reference is the argument of a parameter. -/
theorem refArgs_getElem {α : Type} : ∀ (tys : List Ty) (vs : List α) (k : Nat) (ty : Ty) (v : α),
    (refArgs tys vs)[k]? = some (ty, v) → ∃ i : Nat, tys[i]? = some ty ∧ vs[i]? = some v
  | [], _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [refArgs] at h
  | ty' :: tys, v' :: vs, k, ty, v, h => by
    simp only [refArgs] at h
    split at h
    · cases k with
      | zero => simp at h; exact ⟨0, by simp [h.1], by simp [h.2]⟩
      | succ k =>
        obtain ⟨i, a, b⟩ := refArgs_getElem tys vs k ty v (by simpa using h)
        exact ⟨i + 1, by simpa using a, by simpa using b⟩
    · obtain ⟨i, a, b⟩ := refArgs_getElem tys vs k ty v h
      exact ⟨i + 1, by simpa using a, by simpa using b⟩

theorem passArgs_length {st : State} : ∀ {tys : List Ty} {vals passed : List Val},
    st.passArgs tys vals = some passed → vals.length = tys.length
  | [], [], _, _ => rfl
  | _ :: tys, _ :: vs, passed, h => by
    simp only [State.passArgs] at h
    split at h <;> try cases h
    simp [passArgs_length ‹st.passArgs tys vs = some _›]
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [State.passArgs] at h

/-- The values passed by reference are those a call passes for the arguments. -/
theorem refArgs_passed {st : State} : ∀ (tys : List Ty) (vals passed : List Val),
    st.passArgs tys vals = some passed →
    (refArgs tys vals).map (·.1) = (refArgs tys passed).map (·.1) ∧
    ∀ (k : Nat) (ty : Ty) (r t : Val), (refArgs tys vals)[k]? = some (ty, r) →
      (refArgs tys passed)[k]? = some (ty, t) → st.passArg ty r = some t
  | [], [], passed, h => by
    simp only [State.passArgs, Option.some.injEq] at h; subst h; simp [refArgs]
  | ty :: tys, v :: vs, passed, h => by
    simp only [State.passArgs] at h
    split at h <;> try cases h
    rename_i here later one rest
    have ih := refArgs_passed tys vs later rest
    by_cases byRef : ty.isByRef
    · simp only [refArgs, byRef, ↓reduceIte, List.map_cons, ih.1, true_and]
      intro k ty' r t a b
      cases k with
      | zero => simp at a b; obtain ⟨rfl, rfl⟩ := a; obtain ⟨_, rfl⟩ := b; exact one
      | succ k => exact ih.2 k ty' r t (by simpa using a) (by simpa using b)
    · simp only [refArgs, byRef, Bool.false_eq_true, ↓reduceIte]
      exact ih
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp [State.passArgs] at h

/-- The entry cells' targets are the values passed by reference. -/
theorem entryCells_targets : ∀ (tys : List Ty) (passed : List Val) (next : Nat)
    (entry : EntryCells), entryCells tys passed next = some entry →
      entry.targets = (refArgs tys passed).map (·.2) ∧ entry.params.length = tys.length
  | [], [], _, entry, h => by
    simp only [entryCells, Option.some.injEq] at h; subst h; simp [refArgs]
  | ty :: tys, v :: vs, next, entry, h => by
    by_cases byRef : ty.isByRef
    · cases ty with
      | ref ex target =>
        simp only [entryCells, Option.map_eq_some_iff] at h
        obtain ⟨later, found, rfl⟩ := h
        have ih := entryCells_targets tys vs _ later found
        simp [refArgs, Ty.isByRef, ih.1, ih.2]
      | slice ex target =>
        cases v with
        | agg elems =>
          simp only [entryCells, Option.map_eq_some_iff] at h
          obtain ⟨later, found, rfl⟩ := h
          have ih := entryCells_targets tys vs _ later found
          simp [refArgs, Ty.isByRef, ih.1, ih.2]
        | _ => simp [entryCells] at h
      | _ => simp [Ty.isByRef] at byRef
    · simp only [Bool.not_eq_true] at byRef
      have value : entryCells (ty :: tys) (v :: vs) next =
          (entryCells tys vs next).map fun later => ⟨v :: later.params, later.targets⟩ := by
        cases ty <;> simp_all [entryCells, Ty.isByRef]
      rw [value, Option.map_eq_some_iff] at h
      obtain ⟨later, found, rfl⟩ := h
      have ih := entryCells_targets tys vs _ later found
      simp [refArgs, byRef, ih.1, ih.2]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp [entryCells] at h

/-- Each argument passed by reference passes its target as `Passes` says. -/
theorem refArgs_passes {width : Width} {st : State} {sig : Sig} {args : List Atom} {vals passed : List Val}
    (found : args.mapM (Atom.eval width st.cells) = some vals)
    (passes : ArgsPassed width st sig args) (passedFound : st.passArgs sig.params vals = some passed)
    (k : Nat) (ty : Ty) (r t : Val) (val : (refArgs sig.params vals)[k]? = some (ty, r))
    (pass : (refArgs sig.params passed)[k]? = some (ty, t)) : Passes st ty r t := by
  obtain ⟨i, tyAt, rAt⟩ := refArgs_getElem _ _ k ty r val
  refine passes_of (refArgs_byRef _ vals ty (List.mem_map.mpr ⟨_, List.mem_of_getElem? val, rfl⟩))
    ((refArgs_passed _ _ _ passedFound).2 k ty r t val pass) ?_ ?_
  · intro ex target isRef; subst isRef; exact (passes vals found).1 i ex target r tyAt rAt
  · intro ex target isSlice'; subst isSlice'; exact (passes vals found).2.1 i ex target r tyAt rAt

theorem byRef_cases {ty : Ty} (h : ty.isByRef = true) :
    (∃ ex target, ty = .ref ex target) ∨ ∃ ex target, ty = .slice ex target := by
  cases ty <;> simp_all [Ty.isByRef]

private theorem paramsRefusal_byValue {refSeen : Bool} {ty : Ty} {tys : List Ty}
    (h : ty.isByRef = false) : paramsRefusal refSeen (ty :: tys) = paramsRefusal refSeen tys := by
  cases ty <;> first | exact False.elim (Bool.noConfusion h) | rfl

/-- The types of the parameters passed by reference, when the inliner passes them: references,
after one exclusive slice when no earlier parameter is passed by reference. -/
theorem refusal_shape {α : Type} : ∀ (refSeen : Bool) (tys : List Ty) (xs : List α),
    paramsRefusal refSeen tys = none →
    (∀ ty ∈ (refArgs tys xs).map (·.1), ∃ ex t, ty = .ref ex t) ∨
    (refSeen = false ∧ ∃ t rest, (refArgs tys xs).map (·.1) = .slice true t :: rest ∧
      ∀ ty ∈ rest, ∃ ex t, ty = .ref ex t)
  | _, [], _, _ | _, _ :: _, [], _ => by left; simp [refArgs]
  | refSeen, ty :: tys, x :: xs, h => by
    by_cases isRef : ty.isByRef
    · rcases byRef_cases isRef with ⟨ex, target, rfl⟩ | ⟨ex, target, rfl⟩
      · simp only [paramsRefusal] at h
        split at h; · cases h
        rcases refusal_shape true tys xs h with all | ⟨no, _⟩
        · left
          simp only [refArgs, Ty.isByRef, ↓reduceIte, List.map_cons, List.mem_cons,
            forall_eq_or_imp]
          exact ⟨⟨ex, target, rfl⟩, all⟩
        · cases no
      · cases ex <;> cases refSeen <;> simp only [paramsRefusal, Bool.not_false, Bool.not_true,
          ↓reduceIte, Bool.false_eq_true, reduceCtorEq] at h
        rcases refusal_shape true tys xs h with all | ⟨no, _⟩
        · right; exact ⟨rfl, target, _, by simp [refArgs, Ty.isByRef], all⟩
        · cases no
    · simp only [Bool.not_eq_true] at isRef
      rw [paramsRefusal_byValue isRef] at h
      simp only [refArgs, isRef, Bool.false_eq_true, ↓reduceIte]
      exact refusal_shape refSeen tys xs h

/-- A function the inliner can substitute has parameters it can pass and a body in scope of
them. -/
theorem refusal_none {g : Fn} (h : (refusal g).isNone = true) :
    paramsRefusal false g.sig.params = none ∧ inScope g.sig.params.length g.body = true := by
  simp only [refusal] at h
  split at h; · cases h
  split at h; · cases h
  rename_i none'
  split at h
  · exact ⟨none', ‹_›⟩
  · cases h

/-- A call writes back only through its arguments passed by reference. -/
theorem writeBack_refArgs : ∀ (st : State) (tys : List Ty) (vals finals : List Val),
    tys.length = vals.length → st.writeBack tys vals finals =
      st.writeBack ((refArgs tys vals).map (·.1)) ((refArgs tys vals).map (·.2)) finals
  | _, [], [], _, _ => by simp [refArgs]
  | st, ty :: tys, v :: vs, finals, lengths => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at lengths
    simp only [refArgs]
    split
    · simp only [List.map_cons, State.writeBack]
      split <;> (try split) <;> (try split) <;>
        first | rfl | exact writeBack_refArgs _ tys vs _ lengths
    · rename_i byValue
      have shared : ty.isExclusive = false := by
        cases exclusive : ty.isExclusive
        · rfl
        · exact absurd (isByRef_of_exclusive exclusive) byValue
      simp only [State.writeBack, shared, Bool.false_eq_true, ↓reduceIte]
      exact writeBack_refArgs st tys vs finals lengths
  | _, [], _ :: _, _, h | _, _ :: _, [], _, h => by simp at h

/-- The final values of a function come only from its parameters passed by reference. -/
theorem finalValues_refArgs (st : State) : ∀ (tys : List Ty) (vals : List Val) (next : Nat),
    tys.length = vals.length →
      finalValues st tys next = finalValues st ((refArgs tys vals).map (·.1)) next
  | [], [], _, _ => by simp [refArgs]
  | ty :: tys, v :: vs, next, lengths => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at lengths
    simp only [refArgs]
    split
    · simp only [List.map_cons, finalValues, *, ↓reduceIte, finalValues_refArgs st tys vs _ lengths]
    · simp only [finalValues, *, Bool.false_eq_true, ↓reduceIte]
      exact finalValues_refArgs st tys vs next lengths
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

/-! ## The bindings before the body -/

/-- The `let`s of the arguments passed by reference, the first under `k` bindings, push the
arguments' values in order. -/
theorem bindRefs_runs {ctx : Ctx} {rest : Exp} {out : Core.Outcome} :
    ∀ (refs : List (Ty × Atom)) (k : Nat) (vs : List Val) (st : State),
      (refs.map (·.2)).mapM (Atom.eval ctx.width (st.cells.drop k)) = some vs →
      Runs ctx rest { st with cells := vs.reverse ++ st.cells } out →
      Runs ctx (bindRefs rest refs k) st (popN refs.length out)
  | [], _, vs, st, found, runs => by
    cases found; exact runs.congr rfl rfl
  | (ty, a) :: more, k, vs, st, found, runs => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at found
    obtain ⟨v, value, vs', rest', rfl⟩ := found
    refine runs_letIn (runs_value ?_) (bindRefs_runs more (k + 1) vs' (st.push v) rest' ?_)
    · simp only [Exp.eval, shiftAtom_eval, value, Option.map_some]
    · exact runs.congr (by simp [State.push]) rfl

/-- The copy a substitute binds for a target: `()` for a slice's, whose elements stay in the
caller's array, and the target itself for a reference's. -/
def copy (ty : Ty) (t : Val) : Val := if isSlice ty then .unit else t

/-- The `let`s of the copies push the values the references point at in order, and `()` for a
slice. Each copy reads through the reference `count` bindings down, the next reference after the
copies made. -/
theorem bindCopies_runs {ctx : Ctx} {rest : Exp} {out : Core.Outcome} {count : Nat}
    {base : State} :
    ∀ (tys : List Ty) (refs targets done mid : List Val) (st : State),
      tys.length = refs.length → targets.length = refs.length →
      (∀ (k : Nat) (ty : Ty) (r t : Val), tys[k]? = some ty → refs[k]? = some r →
        targets[k]? = some t → Passes base ty r t) →
      done.length + refs.length = count →
      st.cells = done ++ refs.reverse ++ mid ++ base.cells →
      Runs ctx rest { st with cells := (List.zipWith copy tys targets).reverse ++ st.cells } out →
      Runs ctx (bindCopies rest count tys) st (popN tys.length out)
  | [], [], [], _, _, st, _, _, _, _, _, runs => runs.congr rfl rfl
  | ty :: tys, r :: refs, t :: targets, done, mid, st, tysLen, targetsLen, passes, counted,
      cells, runs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at tysLen targetsLen
    have here := passes 0 ty r t rfl rfl rfl
    have next := bindCopies_runs (ctx := ctx) (rest := rest) (out := out) (count := count)
      (base := base) tys refs targets (copy ty t :: done) (r :: mid)
      (st.push (copy ty t)) tysLen targetsLen
      (fun k ty r t a b c => passes (k + 1) ty r t a b c) (by simp at counted ⊢; omega)
      (by simp [State.push, cells]) (runs.congr (by simp [State.push, List.zipWith]) rfl)
    simp only [bindCopies]
    unfold Passes at here
    split at here
    · -- a reference: its copy is the value it names
      rename_i path
      simp only [copy, isSlice, Bool.false_eq_true, ↓reduceIte] at next ⊢
      have ref : st.cells[count - 1]? = some (.ref path) := by
        have idx : count - 1 = done.length + refs.reverse.length := by
          simp at counted ⊢; omega
        rw [cells, idx, List.reverse_cons]
        simp only [List.append_assoc, List.singleton_append]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_right (by omega), Nat.sub_self]
        rfl
      refine runs_letIn (runs_value ?_) next
      simp only [Exp.eval, resolve_deref ref]
      rw [get_above (s := st) (above := done ++ (Val.ref path :: refs).reverse ++ mid)
        (by simp [cells]) here]; rfl
    · -- a slice: its copy is `()`
      simp only [copy, isSlice, ↓reduceIte] at next ⊢
      exact runs_letIn (runs_value (by simp [Exp.eval, Atom.eval])) next
    · exact here.elim
  | [], _ :: _, _, _, _, _, h, _, _, _, _, _ | _ :: _, [], _, _, _, _, h, _, _, _, _, _
  | [], [], _ :: _, _, _, _, _, h, _, _, _, _ | _ :: _, _ :: _, [], _, _, _, _, h, _, _, _, _ =>
    by simp at h

/-- What the substitute binds for a parameter of type `ty` with argument `a`, passed as `v`, the
`j`th passed by reference if it is: a reference's target cell is not the window, a slice is the
slice argument, which the slice of its target cell moves to, and any other parameter's argument
has the value passed, without references, in the caller's cells `base`. This is a `Prop`. -/
def ArgAt (width : Width) (base : List Val) (embed : Embed) (refs : List Val) (ty : Ty)
    (a : Atom) (v : Val) (j : Nat) : Prop :=
  if ty.isByRef then
    if isSlice ty then
      ∀ elems, v = .agg elems → refs[j]? = some (embed.val (.slice ⟨j, []⟩ 0 elems.length))
    else embed.at? j = none
  else a.eval width base = some v ∧ refFree v = true

/-- What the callee's frame holds for a parameter of type `ty`, passed as `v`, the `j`th passed
by reference if it is: a reference's target cell is not the window, a slice of the window lies
inside it, and any other value holds no reference. This is a `Prop`. -/
def ParamOk (embed : Embed) (ty : Ty) (_ : Atom) (v : Val) (j : Nat) : Prop :=
  if ty.isByRef then
    if isSlice ty then
      ∀ elems, v = .agg elems → embed.okVal (.slice ⟨j, []⟩ 0 elems.length) = true
    else embed.at? j = none
  else refFree v = true

/-- Each parameter satisfies `Q`, given its type, argument, value passed and, if it is passed by
reference, its index among those, counted from `j`. This is a `Prop`. -/
def EachParam (Q : Ty → Atom → Val → Nat → Prop) : List Ty → List Atom → List Val → Nat → Prop
  | [], [], [], _ => True
  | ty :: tys, a :: as, v :: vs, j =>
    Q ty a v j ∧ EachParam Q tys as vs (if ty.isByRef then j + 1 else j)
  | [], _ :: _, _, _ | [], [], _ :: _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => False

theorem eachParam_of {Q : Ty → Atom → Val → Nat → Prop} {width : Width} {base : List Val}
    {any : State} :
    ∀ (tys : List Ty) (as : List Atom) (vs passed : List Val) (j : Nat),
      as.mapM (Atom.eval width base) = some vs → any.passArgs tys vs = some passed →
      (∀ v ∈ passed, refFree v = true) →
      (∀ ty a v j', ty.isByRef = false → a.eval width base = some v → refFree v = true →
        Q ty a v j') →
      (∀ (k : Nat) (ty : Ty) (a : Atom) (v : Val), (refArgs tys passed)[k]? = some (ty, v) →
        Q ty a v (j + k)) →
      EachParam Q tys as passed j
  | [], [], vs, passed, _, found, passedFound, _, _, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at found; subst found
    cases passed <;> simp_all [State.passArgs, EachParam]
  | ty :: tys, a :: as, vs, passed, j, found, passedFound, free, byValue, byRef => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at found
    obtain ⟨v, value, vs', more, rfl⟩ := found
    simp only [State.passArgs] at passedFound
    split at passedFound <;> try cases passedFound
    rename_i here later one rest
    simp only [List.mem_cons, forall_eq_or_imp] at free
    by_cases isRef : ty.isByRef
    · have list : refArgs (ty :: tys) (here :: later) = (ty, here) :: refArgs tys later := by
        simp [refArgs, isRef]
      refine ⟨by simpa using byRef 0 ty a here (by simp [list]), ?_⟩
      simp only [isRef, ↓reduceIte]
      exact eachParam_of tys as vs' later (j + 1) more rest free.2 byValue
        fun k ty' a' v' h => by
          have := byRef (k + 1) ty' a' v' (by simpa [list] using h)
          rwa [show j + (k + 1) = j + 1 + k by omega] at this
    · simp only [Bool.not_eq_true] at isRef
      simp only [State.passArg, isRef, Option.some.injEq] at one; subst one
      refine ⟨byValue ty a v j isRef value free.1, ?_⟩
      simp only [isRef, Bool.false_eq_true, ↓reduceIte]
      exact eachParam_of tys as vs' later j more rest free.2 byValue
        fun k ty' a' v' h => byRef k ty' a' v' (by simpa [refArgs, isRef] using h)
  | [], _ :: _, _, _, _, found, passedFound, _, _, _
  | _ :: _, [], _, _, _, found, passedFound, _, _, _ => by
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at found
    first
      | (obtain ⟨_, _, _, _, rfl⟩ := found; simp [State.passArgs] at passedFound)
      | (subst found; simp [State.passArgs] at passedFound)

theorem entryCells_value {ty : Ty} {tys : List Ty} {v : Val} {vs : List Val} {next : Nat}
    (byValue : ty.isByRef = false) : entryCells (ty :: tys) (v :: vs) next =
      (entryCells tys vs next).map fun later => ⟨v :: later.params, later.targets⟩ := by
  cases ty <;> simp_all [entryCells, Ty.isByRef]

/-- The parameters of the callee's frame name the window only through its elements. -/
theorem params_fine {embed : Embed} :
    ∀ (tys : List Ty) (as : List Atom) (passed : List Val) (j : Nat) (entry : EntryCells),
      EachParam (ParamOk embed) tys as passed j → entryCells tys passed j = some entry →
      ∀ p ∈ entry.params, embed.okVal p = true
  | [], [], [], _, entry, _, found => by
    simp only [entryCells, Option.some.injEq] at found; subst found; simp
  | ty :: tys, a :: as, v :: vs, j, entry, ⟨ok, later⟩, found => by
    by_cases isRef : ty.isByRef
    · simp only [isRef, ↓reduceIte] at later
      rcases byRef_cases isRef with ⟨ex, target, rfl⟩ | ⟨ex, target, rfl⟩
      · simp only [entryCells, Option.map_eq_some_iff] at found
        obtain ⟨entry', found', rfl⟩ := found
        simp only [ParamOk, Ty.isByRef, isSlice, ↓reduceIte, Bool.false_eq_true] at ok
        simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨by simp [Embed.okVal, Embed.whole, ok],
          params_fine tys as vs (j + 1) entry' later found'⟩
      · cases v with
        | agg elems =>
          simp only [entryCells, Option.map_eq_some_iff] at found
          obtain ⟨entry', found', rfl⟩ := found
          simp only [ParamOk, Ty.isByRef, isSlice, ↓reduceIte] at ok
          simp only [List.mem_cons, forall_eq_or_imp]
          exact ⟨ok elems rfl, params_fine tys as vs (j + 1) entry' later found'⟩
        | _ => simp [entryCells] at found
    · simp only [Bool.not_eq_true] at isRef
      simp only [isRef, Bool.false_eq_true, ↓reduceIte] at later
      rw [entryCells_value isRef, Option.map_eq_some_iff] at found
      obtain ⟨entry', found', rfl⟩ := found
      simp only [ParamOk, isRef, Bool.false_eq_true, ↓reduceIte] at ok
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨Embed.okVal_free embed v ok, params_fine tys as vs j entry' later found'⟩
  | [], _ :: _, _, _, _, h, _ | [], [], _ :: _, _, _, h, _ | _ :: _, [], _, _, _, h, _
  | _ :: _, _ :: _, [], _, _, h, _ => by simp [EachParam] at h

/-- The `let`s of the parameters push the callee's entry cells, moved by `embed`. A reference
parameter, the `j`th passed by reference, borrows its copy, which sits at level `j` above the
cells below the frame; a slice parameter is its argument, `count` bindings below its copy; and
any other parameter is bound to its argument, read in the caller's cells below the arguments
passed by reference and their copies. -/
theorem bindParams_runs {ctx : Ctx} {body : Exp} {out : Core.Outcome} {count : Nat}
    {base : List Val} {embed : Embed} {refs : List Val} :
    ∀ (tys : List Ty) (as : List Atom) (passed : List Val) (i j : Nat) (entry : EntryCells)
      (st : State),
      EachParam (ArgAt ctx.width base embed refs) tys as passed j →
      entryCells tys passed j = some entry → j + entry.targets.length = count →
      st.cells.drop (count + i) = refs.reverse ++ base → refs.length = count →
      st.cells.length = i + count + embed.below.length →
      Runs ctx body { st with cells := (entry.params.map embed.val).reverse ++ st.cells } out →
      Runs ctx (bindParams body count tys as i j) st (popN tys.length out)
  | [], [], [], _, _, entry, st, _, found, _, _, _, _, runs => by
    cases found; exact runs.congr rfl rfl
  | ty :: tys, a :: as, v :: vs, i, j, entry, st, ⟨arg, args⟩, found, counted, low, refsLen,
      len, runs => by
    simp only [bindParams]
    have low' : ∀ x, (st.push x).cells.drop (count + (i + 1)) = refs.reverse ++ base :=
      fun x => by rw [show count + (i + 1) = (count + i) + 1 by omega]; exact low
    have below : st.cells.drop (2 * count + i) = base := by
      rw [show 2 * count + i = (count + i) + count by omega, ← List.drop_drop, low,
        List.drop_left' (by simp [refsLen])]
    by_cases isRef : ty.isByRef
    · simp only [isRef, ↓reduceIte] at args ⊢
      rcases byRef_cases isRef with ⟨ex, target, rfl⟩ | ⟨ex, target, rfl⟩
      · -- a reference parameter borrows its copy
        simp only [entryCells, Option.map_eq_some_iff] at found
        obtain ⟨later, found', rfl⟩ := found
        simp only [List.length_cons] at counted
        simp only [ArgAt, Ty.isByRef, isSlice, ↓reduceIte, Bool.false_eq_true] at arg
        simp only [isSlice, Bool.false_eq_true, ↓reduceIte]
        refine runs_letIn (v := embed.val (.ref ⟨j, []⟩)) (runs_value ?_)
          (bindParams_runs tys as vs (i + 1) (j + 1) later (st.push _) args found'
            (by omega) (low' _) refsLen
            (by simp [State.push]; omega) ?_)
        · simp only [Exp.eval, Place.resolve, ite_eq_left (by omega : count + i - j - 1 <
            st.cells.length), Option.map_some, Embed.val, Embed.path, arg]
          congr 4; omega
        · exact runs.congr (by simp [State.push]) rfl
      · -- a slice parameter is its argument
        cases v with
        | agg elems =>
          simp only [entryCells, Option.map_eq_some_iff] at found
          obtain ⟨later, found', rfl⟩ := found
          simp only [List.length_cons] at counted
          simp only [ArgAt, Ty.isByRef, isSlice, ↓reduceIte] at arg
          simp only [isSlice, ↓reduceIte]
          refine runs_letIn (v := embed.val (.slice ⟨j, []⟩ 0 elems.length)) (runs_value ?_)
            (bindParams_runs tys as vs (i + 1) (j + 1) later (st.push _) args found'
              (by omega) (low' _) refsLen
              (by simp [State.push]; omega) ?_)
          · simp only [Exp.eval, Atom.eval]
            rw [show 2 * count + i - j - 1 = (count + i) + (count - 1 - j) by omega,
              ← List.getElem?_drop, low, List.getElem?_append_left (by simp [refsLen]; omega),
              List.getElem?_reverse (by simp [refsLen]; omega), refsLen,
              show count - 1 - (count - 1 - j) = j by omega, arg elems rfl]
            rfl
          · exact runs.congr (by simp [State.push]) rfl
        | _ => simp [entryCells] at found
    · -- any other parameter is bound to its argument, which does not move
      simp only [Bool.not_eq_true] at isRef
      simp only [isRef, Bool.false_eq_true, ↓reduceIte] at args ⊢
      rw [entryCells_value isRef, Option.map_eq_some_iff] at found
      obtain ⟨later, found', rfl⟩ := found
      simp only [ArgAt, isRef, Bool.false_eq_true, ↓reduceIte] at arg
      obtain ⟨value, free⟩ := arg
      refine runs_letIn (runs_value ?_)
        (bindParams_runs tys as vs (i + 1) j later (st.push v) args found' counted
          (low' v) refsLen
          (by simp [State.push]; omega) ?_)
      · simp only [Exp.eval, shiftAtom_eval, below, value, Option.map_some]
      · exact runs.congr (by simp [State.push, Embed.val_free embed v free]) rfl
  | [], _ :: _, _, _, _, _, _, args, _, _, _, _, _, _
  | [], [], _ :: _, _, _, _, _, args, _, _, _, _, _, _
  | _ :: _, [], _, _, _, _, _, args, _, _, _, _, _, _
  | _ :: _, _ :: _, [], _, _, _, _, args, _, _, _, _, _, _ =>
    by simp [EachParam] at args

/-! ## The write-back after the body -/

theorem runs_of_same {ctx : Ctx} {e : Exp} {st : State} {out out' : Core.Outcome}
    (ran : e.eval ctx st = some out) (same : out'.Same out) : Runs ctx e st out' := by
  intro st' sameSt
  obtain ⟨o, ran', sameO⟩ := Exp.eval_same sameSt ran
  exact ⟨o, ran', same.trans sameO⟩

/-- A sequence whose first term ends normally runs its second term from where the first ends. -/
theorem runs_seq {ctx : Ctx} {first second : Exp} {st mid : State} {v : Val}
    {out : Core.Outcome} (one : Runs ctx first st (.value v mid)) (two : Runs ctx second mid out) :
    Runs ctx (.seq first second) st out := by
  intro st' same
  obtain ⟨⟨signal, s⟩, ran, signalIs, sameS⟩ := one st'.tick same
  cases signalIs
  obtain ⟨o', ran', sameO⟩ := two s sameS
  exact ⟨o', by simp only [Exp.eval, ran]; exact ran', sameO⟩

theorem read_var {ctx : Ctx} {st : State} {idx : Nat} {v : Val} (h : st.cells[idx]? = some v) :
    (Exp.read (.var idx)).eval ctx st = some (.value v st.tick) := by
  simp only [Exp.eval, (resolve_var (width := ctx.width) h).1,
    (resolve_var (width := ctx.width) h).2,
    Option.map_some]

/-- An assignment of a variable's value through a reference to a place in the cells below writes
them as a write of the place in those cells alone does. -/
theorem assign_eval {ctx : Ctx} {st cur cur' : State} {above : List Val} {dst src : Nat}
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
structure WriteBackAt (count : Nat) (top : List Val) (tys : List Ty) (refs : List Val) (j : Nat) :
    Prop where
  /-- `top` holds the value, the copies and the arguments -/
  length : top.length = 2 * count + 1
  /-- the arguments from the `j`th on are the last -/
  counted : j + tys.length = count
  /-- every type is a reference -/
  isRef : ∀ ty ∈ tys, ∃ ex target, ty = .ref ex target
  /-- each argument is a reference, kept in `top` -/
  refs : ∀ k r, refs[k]? = some r → (∃ path, r = .ref path) ∧ top[2 * count - (j + k)]? = some r

theorem WriteBackAt.next {count j : Nat} {top refs : List Val} {ty : Ty} {tys : List Ty} {r : Val}
    (at' : WriteBackAt count top (ty :: tys) (r :: refs) j) :
    WriteBackAt count top tys refs (j + 1) :=
  ⟨at'.length, by have := at'.counted; simp at this; omega,
    fun ty member => at'.isRef ty (.tail _ member),
    fun k r found => by simpa [Nat.add_assoc, Nat.add_comm 1] using at'.refs (k + 1) r found⟩

/-- **The write-back assigns each copy back through its reference**, as `State.writeBack` writes
the final values, which the copies hold, back to the places the references name. -/
theorem writeBacks_runs {ctx : Ctx} {count : Nat} {top : List Val} {v : Val}
    (value : top[0]? = some v) :
    ∀ (tys : List Ty) (refs finals : List Val) (j : Nat) (cur cur' s : State),
      WriteBackAt count top tys refs j →
      finalValues ⟨top.take (count + 1), [], 0⟩ tys j = some finals →
      cur.writeBack tys refs finals = some cur' → s.cells = top ++ cur.cells →
      Runs ctx (writeBacks count tys j) s (.value v { s with cells := top ++ cur'.cells })
  | [], refs, finals, j, cur, cur', s, at', found, written, cells => by
    simp only [finalValues, Option.some.injEq] at found; subst found
    cases refs with
    | cons => simp [State.writeBack] at written
    | nil =>
      simp only [State.writeBack, Option.some.injEq] at written; subst written
      refine runs_of_same (out := .value v s.tick) ?_ ⟨rfl, cells.symm, rfl⟩
      simp only [writeBacks, Exp.eval, Atom.eval, cells, List.getElem?_append_left
        (by rw [at'.length]; omega : 0 < top.length), value, Option.map_some]
  | ty :: tys, [], finals, j, cur, cur', s, at', found, written, cells => by
    cases finals <;> simp [State.writeBack] at written <;> split at written <;> cases written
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
        rw [ite_eq_left (by omega), List.getElem?_take]
        rw [ite_eq_left (by omega)]; congr 1; omega
      have refIn : s.cells[2 * count - j]? = some (.ref path) := by
        rw [cells, List.getElem?_append_left (by rw [at'.length]; omega), refAt]
      exact runs_seq (mid := { s with cells := top ++ cur1.cells }) (v := .unit)
        (runs_of_same (assign_eval refIn copyAt cells set) ⟨rfl, rfl, rfl⟩)
        (writeBacks_runs value tys refs finals' (j + 1) cur1 cur' _ at'.next more written rfl)

/-- Final values read from cells that hold the images of others are the images. -/
theorem finalValues_map {a b : State} {f : Val → Val} : ∀ (tys : List Ty) (next : Nat)
    (finals : List Val), (∀ ty ∈ tys, ty.isByRef = true) →
    (∀ level, next ≤ level → level < next + tys.length → b.cellAt level = (a.cellAt level).map f) →
    finalValues a tys next = some finals → finalValues b tys next = some (finals.map f)
  | [], _, finals, _, _, found => by cases found; rfl
  | ty :: tys, next, finals, byRef, cells, found => by
    have ih := finalValues_map (a := a) (b := b) (f := f) tys (next + 1)
    simp only [finalValues, byRef ty (.head _), ↓reduceIte] at found ⊢
    have later : ∀ ty ∈ tys, ty.isByRef = true := fun ty member => byRef ty (.tail _ member)
    have shifted : ∀ level, next + 1 ≤ level → level < next + 1 + tys.length →
        b.cellAt level = (a.cellAt level).map f :=
      fun level low high => cells level (by omega) (by simp; omega)
    by_cases exclusive : ty.isExclusive
    · simp only [exclusive, ↓reduceIte] at found ⊢
      split at found <;> try cases found
      rename_i v more got rest
      rw [cells next (by omega) (by simp), got, ih more later shifted rest]; rfl
    · simp only [exclusive, Bool.false_eq_true, ↓reduceIte] at found ⊢
      exact ih finals later shifted found

/-- A `let` of a term whose body is its variable runs as the term. -/
theorem runs_of_letIn_var {ctx : Ctx} {ty : Ty} {bound : Exp} {st : State} {out : Core.Outcome}
    (runs : Runs ctx (.letIn ty bound (.atom (.var 0))) st out) : Runs ctx bound st out := by
  intro st' same
  obtain ⟨out', ran, sameO⟩ := runs st'.tick same
  simp only [Exp.eval] at ran
  cases found : bound.eval ctx st'.tick.tick with
  | none => rw [found] at ran; cases ran
  | some o =>
    rw [found] at ran
    obtain ⟨o', ran', sameO'⟩ := Exp.eval_same (a := st'.tick.tick) (b := st') ⟨rfl, rfl⟩ found
    refine ⟨o', ran', sameO.trans (Outcome.Same.trans ?_ sameO')⟩
    obtain ⟨signal, s⟩ := o
    cases signal <;> simp [Atom.eval, State.push, Outcome.pop, Outcome.value, State.pop] at ran <;>
      subst ran <;> exact ⟨rfl, rfl, rfl⟩

theorem writeBacks_shared {count : Nat} : ∀ (tys : List Ty) (j : Nat),
    tys.any writesBack = false → writeBacks count tys j = .atom (.var 0)
  | [], _, _ => rfl
  | ty :: tys, j, shared => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at shared
    simp only [writeBacks, shared.1, Bool.false_eq_true, ↓reduceIte]
    exact writeBacks_shared tys (j + 1) shared.2

/-- The cells above the body's value, the targets' cells of a frame moved by `embed`, hold the
moved values of the frame's cells, counted from level 0 of the frame, outside the window. -/
theorem cellAt_top {embed : Embed} {frame : State} {value : Val} {rest : List Val}
    {params count level : Nat} (frameLen : frame.cells.length = params + count)
    (lt : level < count) (free : embed.at? level = none) :
    (⟨(value :: (embed.frame frame.cells).drop params ++ rest).take (count + 1), [], 0⟩ :
      State).cellAt level = (frame.cellAt level).map embed.val := by
  have taken : (value :: (embed.frame frame.cells).drop params ++ rest).take (count + 1) =
      [value] ++ (embed.frame frame.cells).drop params := by
    simp only [List.cons_append, List.take_succ_cons]
    rw [List.take_left' (by simp [frameLen])]; rfl
  rw [taken, cellAt_above (st := ⟨(embed.frame frame.cells).drop params, [], 0⟩)
    (by simp [frameLen]; omega)]
  have at' := List.getElem?_eq_getElem (l := frame.cells) (i := params + count - 1 - level)
    (by omega)
  simp only [State.cellAt, List.length_drop, Embed.frame_length, frameLen, List.getElem?_drop]
  have idx : ∀ x, x = params + count - 1 - level →
      (embed.frame frame.cells)[x]? = (frame.cells[params + count - 1 - level]?).map embed.val := by
    rintro x rfl
    rw [Embed.frame_getElem embed _ _ _ at', at',
      show frame.cells.length - 1 - (params + count - 1 - level) = level by omega, free]
    rfl
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  exact idx _ (by omega)

/-- The arguments passed by reference are found `2 * count` cells down from the body's value. -/
theorem getElem_top {value : Val} {copies : List Val} {refs : List Val} {count k : Nat}
    (copiesLen : copies.length = count) (refsLen : refs.length = count) (lt : k < count) :
    (value :: copies ++ refs.reverse)[2 * count - k]? = refs[k]? := by
  rw [show 2 * count - k = (count + 1) + (count - 1 - k) by omega,
    List.getElem?_append_right (by simp [copiesLen])]
  simp only [List.length_cons, copiesLen]
  rw [List.getElem?_reverse (by omega), refsLen]
  congr 1; omega

/-! ## The window -/

theorem Val.set_get_self : ∀ (v : Val) (sel : List Nat) (u : Val), v.get sel = some u →
    v.set sel u = some v
  | _, [], _, h => by cases h; rfl
  | v, k :: rest, u, h => by
    cases v with
    | agg elems =>
      simp only [Val.get] at h
      cases found : elems[k]? with
      | none => simp [found] at h
      | some elem =>
        simp only [found] at h
        have lt := (List.getElem?_eq_some_iff.mp found)
        simp only [Val.set, found, Val.set_get_self elem rest u h, Option.some.injEq,
          Val.agg.injEq]
        rw [← lt.2]; exact List.set_getElem_self lt.1
    | _ => simp [Val.get] at h

/-- Writing a place with the value it holds leaves the state as it is. -/
theorem State.set_get_self {st : State} {path : Path} {v : Val} (h : st.get path = some v) :
    st.set path v = some st := by
  simp only [State.get] at h
  split at h <;> try cases h
  rename_i cell found
  simp only [State.set, found, Val.set_get_self cell path.sel v h]
  have lt : path.root < st.cells.length := by
    simp only [State.cellAt] at found; split at found <;> first | omega | cases found
  have got : st.cells[st.cells.length - 1 - path.root]? = some cell := by
    simp only [State.cellAt] at found; rwa [ite_eq_left lt] at found
  have := List.getElem?_eq_some_iff.mp got
  rw [← this.2, List.set_getElem_self]

theorem take_drop_self {α : Type} (arr : List α) (s n : Nat) :
    arr.take s ++ (arr.drop s).take n ++ arr.drop (s + ((arr.drop s).take n).length) = arr := by
  rw [List.append_assoc, ← List.drop_drop, List.length_take]
  have : (arr.drop s).drop (min n (arr.drop s).length) = (arr.drop s).drop n := by
    rcases Nat.le_total n (arr.drop s).length with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, List.drop_eq_nil_of_le h, List.drop_eq_nil_of_le (by omega)]
  rw [this, List.take_append_drop, List.take_append_drop]

theorem frame_append_free (embed : Embed) : ∀ (xs ys : List Val),
    (∀ level, ys.length ≤ level → level < ys.length + xs.length → embed.at? level = none) →
    embed.frame (xs ++ ys) = xs.map embed.val ++ embed.frame ys
  | [], _, _ => rfl
  | x :: xs, ys, free => by
    simp only [List.cons_append, Embed.frame, List.length_append, List.map_cons]
    rw [free _ (by omega) (by simp; omega),
      frame_append_free embed xs ys (fun l lo hi => free l lo (by simp; omega))]
    rfl

theorem okVal_none {embed : Embed} (none' : embed.window = none) (v : Val) :
    embed.okVal v = true := by
  have free : ∀ level, embed.at? level = none := fun level => by simp [Embed.at?, none']
  have := Embed.okVal_free embed
  induction v using Val.rec (motive_2 := fun vs => embed.okVals vs = true) with
  | unit | scalar => rfl
  | agg _ ih => simpa [Embed.okVal] using ih
  | enum _ _ ih => simpa [Embed.okVal] using ih
  | ref target => simp [Embed.okVal, Embed.whole, free]
  | slice array _ _ => simp [Embed.okVal, free]
  | nil => rfl
  | cons _ _ a b => simp [Embed.okVals, a, b]

/-! ## The substitute -/

/-- The body with its tail `return`s made values runs as the body does, ending normally where
the body returned. -/
theorem body_runs {ctx : Ctx} {body body' : Exp} {st : State} {out : Core.Outcome}
    (tail : tailValue body = some body') (ran : body.eval ctx st = some out) :
    Runs ctx body' st (unretOutcome out) := by
  intro st' same
  obtain ⟨o, ran', sameO⟩ := Exp.eval_same same ran
  exact ⟨unretOutcome o, by rw [tailValue_eval ctx body body' st' tail, ran']; rfl,
    congrArg unretSignal sameO.1, sameO.2⟩

/-- What a call's run gives its substitute once the arguments passed by reference before the
references are split off: `j0` of them, a slice or none, which the window stands for. The body
runs in the caller's store as `embed` moves it, the substitute binds the slice's argument as the
parameter, and the call writes the slice back first, to `st1`, from which it writes back the
rest. This is proof-only evidence. -/
structure Laid (ctx : Ctx) (st : State) (g : Fn) (args : List Atom) (passed : List Val)
    (tys : List Ty) (refs : List Val) (entry : EntryCells) (outB : Core.Outcome)
    (finals : List Val) (st2 : State) (embed : Embed) (j0 : Nat) (st1 : State)
    (outB' : Core.Outcome) : Prop where
  /-- the cells below the frame are the arguments passed by reference and the caller's -/
  below : embed.below = refs.reverse ++ st.cells
  /-- the frame's entry cells in the caller's store are the parameters and the copies -/
  frame : embed.frame (entry.params.reverse ++ entry.targets.reverse) =
    (entry.params.map embed.val).reverse ++ (List.zipWith copy tys entry.targets).reverse
  /-- the body runs in the caller's store -/
  runs : g.body.eval ctx ⟨embed.frame (entry.params.reverse ++ entry.targets.reverse) ++
    embed.below, st.world, 0⟩ = some outB'
  /-- and its outcome holds the callee's -/
  ran : embed.Ran outB outB'
  /-- the substitute binds the parameters as the callee's entry cells, moved -/
  args : EachParam (ArgAt ctx.width st.cells embed refs) g.sig.params args passed 0
  /-- the arguments split off come first -/
  split : j0 ≤ tys.length
  /-- the window is none of the targets after them -/
  free : ∀ level, j0 ≤ level → embed.at? level = none
  /-- the arguments after them are references -/
  isRef : ∀ ty ∈ tys.drop j0, ∃ ex target, ty = .ref ex target
  /-- the substitute writes back after them -/
  writeBacks : ∀ count, writeBacks count tys 0 = writeBacks count (tys.drop j0) j0 ∧
    tys.any writesBack = (tys.drop j0).any writesBack
  /-- the final values after them -/
  finalsAt : finalValues outB.state (tys.drop j0) j0 = some (finals.drop j0)
  /-- the call writes them back from `st1` -/
  written : st1.writeBack (tys.drop j0) (refs.drop j0) (finals.drop j0) = some st2
  /-- and the caller's store holds `st1` below the frame after the body -/
  low : outB'.state.cells = embed.frame outB.state.cells ++ refs.reverse ++ st1.cells

theorem pair_of_maps {α β : Type} {l : List (α × β)} {k : Nat} {a : α} {b : β}
    (first : (l.map (·.1))[k]? = some a) (second : (l.map (·.2))[k]? = some b) :
    l[k]? = some (a, b) := by
  simp only [List.getElem?_map, Option.map_eq_some_iff] at first second
  obtain ⟨⟨a', b'⟩, h, rfl⟩ := first
  obtain ⟨⟨a'', b''⟩, h', rfl⟩ := second
  rw [h] at h'; cases h'; exact h

theorem passes_ref {st : State} {ex : Bool} {target : Ty} {r t : Val}
    (h : Passes st (.ref ex target) r t) : ∃ path, r = .ref path := by
  cases r <;> simp_all [Passes]

theorem zipWith_copy_refs : ∀ (tys : List Ty) (targets : List Val),
    (∀ ty ∈ tys, ∃ ex target, ty = .ref ex target) → tys.length = targets.length →
    List.zipWith copy tys targets = targets
  | [], [], _, _ => rfl
  | ty :: tys, t :: targets, refs, lengths => by
    obtain ⟨ex, target, rfl⟩ := refs ty (.head _)
    simp only [List.zipWith, copy, isSlice, Bool.false_eq_true, ↓reduceIte, List.cons.injEq,
      true_and]
    exact zipWith_copy_refs tys targets (fun ty member => refs ty (.tail _ member))
      (by simpa using lengths)
  | [], _ :: _, _, h | _ :: _, [], _, h => by simp at h

theorem cellAt_last {cells : List Val} {x : Val} {world : World} {steps : Nat} :
    (⟨cells ++ [x], world, steps⟩ : State).cellAt 0 = some x := by
  simp [State.cellAt]

/-- **A substitute runs as the call it replaces.** The substitute binds the arguments passed by
reference, the copies of the references' targets and the parameters, which lays out the callee's
entry cells above the arguments, with a slice's target cell the window onto the caller's array,
so the callee's body runs as in the call by `eval_embed`. Its value and final values hold no
reference, so they do not move. The body writes a slice's elements in place, as the call writes
them back first, and the write-back assigns the other final values, which the copies hold,
through the references as the call writes them back. -/
theorem call_statement : Call.Statement := by
  intro ctx callable g checked means free args e sub st out passes ran
  -- the substitute's parts
  simp only [substituteFn, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at sub
  obtain ⟨_, fits, body', tail, rfl⟩ := sub
  have fits := guard_some fits
  simp only [Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨shapeOk, scope⟩ := refusal_none fits.2
  -- the call: the arguments, the values passed, the callee's run and the write-back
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
  simp only at written back ⊢
  -- the arguments passed by reference, their targets and the lengths
  obtain ⟨argsR, sameTys⟩ := refArgs_eval g.sig.params args vals found
  obtain ⟨targetsAre, paramsLen⟩ := entryCells_targets _ _ _ _ entryFound
  have valsLen : vals.length = g.sig.params.length := passArgs_length passedFound
  have passedTys := (refArgs_passed _ _ _ passedFound).1
  have countEq : (refArgs g.sig.params args).length = (refArgs g.sig.params vals).length := by
    simpa using congrArg List.length sameTys
  rw [sameTys, countEq]
  generalize tysIs : (refArgs g.sig.params vals).map (·.1) = tys at passedTys
  generalize refsIs : (refArgs g.sig.params vals).map (·.2) = refs at argsR
  generalize countIs : (refArgs g.sig.params vals).length = count
  have tysLen : tys.length = count := by rw [← tysIs, List.length_map, countIs]
  have refsLen : refs.length = count := by rw [← refsIs, List.length_map, countIs]
  have targetsLen : entry.targets.length = count := by
    rw [targetsAre, List.length_map, ← tysLen, ← List.length_map (f := (·.1)), passedTys]
  have targetsFree : ∀ v ∈ entry.targets, refFree v = true := by
    intro v member
    rw [targetsAre, List.mem_map] at member
    obtain ⟨⟨ty, v'⟩, member, rfl⟩ := member
    exact passedFree v' (by
      obtain ⟨i, _, at'⟩ := refArgs_getElem _ _ _ ty v' (List.getElem?_of_mem member).choose_spec
      exact List.mem_of_getElem? at')
  have passesK : ∀ (k : Nat) (ty : Ty) (r t : Val), tys[k]? = some ty → refs[k]? = some r →
      entry.targets[k]? = some t → Passes st ty r t := by
    intro k ty r t tyAt rAt tAt
    rw [← tysIs] at tyAt; rw [← refsIs] at rAt
    have val := pair_of_maps tyAt rAt
    have pass : (refArgs g.sig.params passed)[k]? = some (ty, t) := by
      rw [targetsAre] at tAt
      refine pair_of_maps ?_ tAt
      rw [← passedTys, ← tysIs]; exact tyAt
    exact refArgs_passes found passes passedFound k ty r t val pass
  have isTy : ∀ (k : Nat) (ty : Ty) (v : Val), (refArgs g.sig.params passed)[k]? = some (ty, v) →
      tys[k]? = some ty := by
    intro k ty v h; rw [passedTys, List.getElem?_map, h]; rfl
  have isTarget : ∀ (k : Nat) (ty : Ty) (v : Val), (refArgs g.sig.params passed)[k]? = some (ty, v) →
      entry.targets[k]? = some v := by
    intro k ty v h; rw [targetsAre, List.getElem?_map, h]; rfl
  have byValue : ∀ {Q : Ty → Atom → Val → Nat → Prop},
      (∀ ty a v j, ty.isByRef = false → a.eval ctx.width st.cells = some v → refFree v = true →
        Q ty a v j) → ∀ (refsOk : ∀ (k : Nat) (ty : Ty) (a : Atom) (v : Val),
          (refArgs g.sig.params passed)[k]? = some (ty, v) → Q ty a v (0 + k)),
          EachParam Q g.sig.params args passed 0 :=
    fun valueOk refsOk => eachParam_of _ _ _ _ 0 found passedFound passedFree valueOk refsOk
  have argValue : ∀ (embed : Embed) ty a v j, ty.isByRef = false →
      a.eval ctx.width st.cells = some v → refFree v = true →
      ArgAt ctx.width st.cells embed refs ty a v j := by
    intro embed ty a v j isRef value free'
    simp only [ArgAt, isRef, Bool.false_eq_true, ↓reduceIte]; exact ⟨value, free'⟩
  have paramValue : ∀ (embed : Embed) ty a v j, ty.isByRef = false →
      a.eval ctx.width st.cells = some v → refFree v = true → ParamOk embed ty a v j := by
    intro embed ty a v j isRef value free'
    simp only [ParamOk, isRef, Bool.false_eq_true, ↓reduceIte]; exact free'
  -- the callee's body runs in the caller's store
  let small : State := ⟨entry.params.reverse ++ entry.targets.reverse, st.world, 0⟩
  have movable : Movable ctx g.body.callees (Borrow.NoAlias.visits ctx g.body small) :=
    ⟨fun sym member => free sym (.tail _ member), fun visit member => fnVisits_pass
      (world := st.world)
      ⟨checked.1, checked.2, passedFree, fun sym member => free sym (.tail _ member)⟩
      visit (by simp only [Borrow.NoAlias.fnVisits, entryFound]; exact member)⟩
  have outLen := Exp.eval_length ctx g.body _ _ ranB
  simp only [List.length_append, List.length_reverse, paramsLen, targetsLen] at outLen
  have finalsAre : finalValues outB.state tys 0 = some finals := by
    rw [← tysIs, ← finalValues_refArgs _ _ _ _ (by rw [valsLen])]; exact hasFinals
  have writtenR : st.writeBack tys refs finals = some st2 := by
    rw [← tysIs, ← refsIs, ← writeBack_refArgs _ _ _ _ (by rw [valsLen])]; exact written
  obtain ⟨embed, j0, st1, outB', laid⟩ : ∃ embed j0 st1 outB', Laid ctx st g args passed tys
      refs entry outB finals st2 embed j0 st1 outB' := by
    rcases refusal_shape false g.sig.params vals shapeOk with allRef | ⟨_, t0, restTys, tysEq,
        restRef⟩
    · -- no slice: nothing is split off
      rw [tysIs] at allRef
      let embed : Embed := ⟨refs.reverse ++ st.cells, none⟩
      have none' : ∀ level, embed.at? level = none := fun level => rfl
      have fitsB : embed.Fits g.sig.params.length small
          ⟨embed.frame small.cells ++ embed.below, st.world, 0⟩ :=
        ⟨⟨⟨embed.below, rfl, rfl⟩, rfl, rfl⟩, fun v _ => okVal_none rfl v,
          fun w hw => by cases hw⟩
      obtain ⟨outB', runs, ran⟩ := eval_embed ctx embed g.body _ small _ outB movable scope fitsB
        ranB
      obtain ⟨low, cells, lowIs⟩ := ran.holds.cells
      simp only [Embed.Low] at lowIs
      refine ⟨embed, 0, st, outB', ⟨rfl, ?_, runs, ran, ?_, by simp, fun level _ => none' level,
        by simpa using allRef, fun _ => by simp, by simpa using finalsAre,
        by simpa using writtenR, by rw [cells, lowIs]; simp [embed]⟩⟩
      · have whole := frame_append_free embed (entry.params.reverse ++ entry.targets.reverse) []
          (fun level _ _ => none' level)
        simp only [List.append_nil, Embed.frame] at whole
        rw [whole, zipWith_copy_refs _ _ allRef (by rw [tysLen, targetsLen]), List.map_append,
          List.map_reverse, List.map_reverse, Embed.vals_free' targetsFree]
      · refine byValue (argValue embed) fun k ty a v h => ?_
        obtain ⟨ex, target, rfl⟩ := allRef ty (List.mem_of_getElem? (isTy k ty v h))
        exact none' _
    · -- a slice comes first: its target cell is the window onto the caller's array
      rw [tysIs] at tysEq
      obtain ⟨sv, refsR, refsEq⟩ : ∃ sv refsR, refs = sv :: refsR := by
        cases refs with
        | nil => simp [← tysLen, tysEq] at refsLen
        | cons sv refsR => exact ⟨sv, refsR, rfl⟩
      obtain ⟨T0, targetsR, targetsEq⟩ : ∃ T0 targetsR, entry.targets = T0 :: targetsR := by
        cases h : entry.targets with
        | nil => simp [h, ← tysLen, tysEq] at targetsLen
        | cons T0 targetsR => exact ⟨T0, targetsR, rfl⟩
      have first := passesK 0 (.slice true t0) sv T0 (by simp [tysEq]) (by simp [refsEq])
        (by simp [targetsEq])
      obtain ⟨A, s, n, rfl⟩ : ∃ A s n, sv = .slice A s n := by
        cases sv <;> simp [Passes] at first
        exact ⟨_, _, _, rfl⟩
      simp only [Passes] at first
      obtain ⟨arr, getA, rfl⟩ := first
      -- the window
      let E := (arr.drop s).take n
      let w : Window := ⟨0, A, s, E.length⟩
      let embed : Embed := ⟨refs.reverse ++ st.cells, some w⟩
      have atw : embed.at? 0 = some w := rfl
      have free' : ∀ level, 1 ≤ level → embed.at? level = none := by
        intro level le; simp [embed, Embed.at?, Option.filter, w]; omega
      have freeE : refFree (.agg E) = true := targetsFree _ (by rw [targetsEq]; exact .head _)
      have valE : E.map embed.val = E := by
        have := Embed.val_free embed _ freeE
        simpa [Embed.val] using this
      have getBelow : State.get ⟨embed.below, [], 0⟩ A = some (.agg arr) :=
        get_above (st := st) (above := refs.reverse) rfl getA
      have refsAt : ∀ (k : Nat) (ty : Ty) (v : Val),
          (refArgs g.sig.params passed)[k]? = some (ty, v) →
          (k = 0 ∧ ty = .slice true t0 ∧ v = .agg E) ∨
            (1 ≤ k ∧ ∃ ex target, ty = .ref ex target) := by
        intro k ty v h
        have tyAt := isTy k ty v h
        have vAt := isTarget k ty v h
        cases k with
        | zero => simp [tysEq] at tyAt; simp [targetsEq] at vAt; exact .inl ⟨rfl, tyAt.symm, vAt.symm⟩
        | succ k =>
          simp [tysEq] at tyAt
          exact .inr ⟨by omega, restRef ty (List.mem_of_getElem? tyAt)⟩
      have fitsB : embed.Fits g.sig.params.length small
          ⟨embed.frame small.cells ++ embed.below, st.world, 0⟩ := by
        refine ⟨⟨⟨embed.below, rfl, ?_⟩, rfl, rfl⟩, ?_, ?_⟩
        · simp only [Embed.Low]
          refine ⟨E, arr, ?_, rfl, getBelow, ?_, ?_⟩
          · simp only [small, targetsEq, List.reverse_cons, ← List.append_assoc]
            exact cellAt_last
          · show E.length = 0 ∨ s + E.length ≤ arr.length
            simp only [E, List.length_take, List.length_drop]; omega
          · rw [valE, take_drop_self]; exact State.set_get_self getBelow
        · intro v member
          simp only [small, List.mem_append, List.mem_reverse] at member
          rcases member with member | member
          · refine params_fine (embed := embed) g.sig.params args passed 0 entry ?_ entryFound v
              member
            refine byValue (paramValue embed) fun k ty a v h => ?_
            rcases refsAt k ty v h with ⟨rfl, rfl, rfl⟩ | ⟨le, ex, target, rfl⟩
            · intro elems same; cases same
              simp [Embed.okVal, atw, w]
            · exact free' _ (by omega)
          · exact Embed.okVal_free embed v (targetsFree v member)
        · intro w' hw; cases hw
          simp only [small, List.length_append, List.length_reverse, paramsLen, targetsLen, w]
          have : 0 < count := by rw [← tysLen, tysEq]; simp
          omega
      obtain ⟨outB', runs, ranE⟩ := eval_embed ctx embed g.body _ small _ outB movable scope
        fitsB ranB
      -- the window's final elements
      obtain ⟨low, cells, lowIs⟩ := ranE.holds.cells
      simp only [Embed.Low] at lowIs
      obtain ⟨E', arr', cellE, lenE, getBelow', _, setLow⟩ := lowIs
      rw [getBelow, Option.some.injEq, Val.agg.injEq] at getBelow'; subst getBelow'
      rw [tysEq] at finalsAre writtenR
      obtain ⟨finalsR, restFinals, rfl⟩ : ∃ finalsR, finalValues outB.state restTys 1 = some finalsR ∧
          finals = .agg E' :: finalsR := by
        have cellE0 : outB.state.cellAt 0 = some (.agg E') := cellE
        simp only [finalValues, Ty.isByRef, Ty.isExclusive, ↓reduceIte, cellE0] at finalsAre
        cases h : finalValues outB.state restTys 1 with
        | none => simp [h] at finalsAre
        | some l => simp only [h, Option.some.injEq] at finalsAre; exact ⟨l, rfl, finalsAre.symm⟩
      rw [refsEq] at writtenR
      obtain ⟨st1, wroteSlice, writtenR⟩ : ∃ st1, st.writeArg (.slice A s n) (.agg E') = some st1 ∧
          st1.writeBack restTys refsR finalsR = some st2 := by
        simp only [State.writeBack, Ty.isExclusive, ↓reduceIte] at writtenR
        cases h : st.writeArg (.slice A s n) (.agg E') with
        | none => simp [h] at writtenR
        | some st1 => simp only [h] at writtenR; exact ⟨st1, rfl, writtenR⟩
      simp only [State.writeArg, getA] at wroteSlice
      have lenN : E'.length = n := by
        cases Nat.decEq E'.length n with
        | isTrue h => exact h
        | isFalse ne => rw [ite_eq_right ne] at wroteSlice; cases wroteSlice
      rw [ite_eq_left lenN] at wroteSlice
      have freeE' : refFree (.agg E') = true := back.2 _ (by simp)
      have valE' : E'.map embed.val = E' := by
        have := Embed.val_free embed _ freeE'
        simpa [Embed.val] using this
      have lowIs : low = refs.reverse ++ st1.cells := by
        have above := set_above (s := ⟨embed.below, [], 0⟩) (above := refs.reverse) rfl wroteSlice
        have nIs : w.len = n := by omega
        have setLow' : State.set ⟨embed.below, [], 0⟩ A
            (.agg (arr.take s ++ E' ++ arr.drop (s + n))) = some ⟨low, [], 0⟩ := by
          rw [← valE', ← nIs]; exact setLow
        rw [setLow', Option.some.injEq] at above
        exact congrArg State.cells above
      refine ⟨embed, 1, st1, outB', ⟨rfl, ?_, runs, ranE, ?_, by simp [tysEq], free',
        by simpa [tysEq] using restRef, fun _ => by simp [tysEq, writeBacks, writesBack],
        by simpa [tysEq] using restFinals, by simpa [tysEq, refsEq] using writtenR,
        by rw [cells, lowIs]; simp⟩⟩
      · rw [targetsEq, tysEq, List.reverse_cons, ← List.append_assoc,
          frame_append_free embed _ _ (fun level lo _ => free' level (by simpa using lo))]
        simp only [List.zipWith, copy, isSlice, ↓reduceIte, List.reverse_cons, Embed.frame,
          List.length_nil, atw, Option.isSome_some, List.map_append, List.map_reverse,
          List.append_assoc, List.append_cancel_left_eq]
        have lenR : restTys.length = targetsR.length := by
          have a := tysLen; have b := targetsLen
          rw [tysEq] at a; rw [targetsEq] at b; simp at a b; omega
        rw [zipWith_copy_refs _ _ restRef lenR,
          Embed.vals_free' fun v member => targetsFree v (by simp [targetsEq, member])]
      · refine byValue (argValue embed) fun k ty a v h => ?_
        rcases refsAt k ty v h with ⟨rfl, rfl, rfl⟩ | ⟨le, ex, target, rfl⟩
        · intro elems same; cases same
          have wl : w.len = E.length := rfl
          have nIs : n = E.length := by omega
          simp only [refsEq, List.getElem?_cons_zero, Embed.val, Embed.path, Embed.offset, atw,
            Embed.shiftSel, List.append_nil, Nat.add_zero, Option.some.injEq, Val.slice.injEq]
          exact ⟨rfl, rfl, nIs⟩
        · exact free' _ (by omega)
  -- the body with its tail `return`s made values, under the parameters
  have paramsRun := bindParams_runs (body := body') (count := count) (base := st.cells)
    (embed := embed) (refs := refs) g.sig.params args passed 0 0 entry
    { st with cells := (List.zipWith copy tys entry.targets).reverse ++ embed.below } laid.args
    entryFound (by simp [targetsLen])
    (by rw [laid.below, Nat.add_zero, List.drop_left' (by simp [tysLen, targetsLen])])
    refsLen (by simp [laid.below, tysLen, targetsLen, refsLen])
    ((body_runs tail laid.runs).congr (by simp [laid.frame]) rfl)
  -- after the parameters' scopes, the copies hold the final values above the arguments
  have frameLen : (embed.frame outB.state.cells).length = g.sig.params.length + count := by
    simp [outLen]
  let mid : State :=
    { st with
      cells := (embed.frame outB.state.cells).drop g.sig.params.length ++ refs.reverse ++ st1.cells
      world := outB.state.world }
  have midSame : (Outcome.value result mid).Same
      (popN g.sig.params.length (unretOutcome outB')) := by
    refine ⟨?_, ?_, by rw [popN_world]; exact laid.ran.holds.world.symm⟩
    · rw [popN_signal]
      have signal := laid.ran.signal
      obtain ⟨signal', s'⟩ := outB'
      obtain ⟨signal, s⟩ := outB
      simp only at signal hasResult ⊢; subst signal
      cases signal <;> simp only [Signal.result, reduceCtorEq, Option.some.injEq] at hasResult <;>
        subst hasResult <;> simp [unretOutcome, Embed.signal, unretSignal,
          Embed.val_free embed _ back.1, Outcome.value]
    · rw [popN_cells]
      simp only [unretOutcome, laid.low, List.append_assoc]
      rw [List.drop_append_of_le_length (by simp [frameLen])]
      simp [mid, Outcome.value]
  -- the write-back writes the final values back through the references
  let top : List Val :=
    result :: (embed.frame outB.state.cells).drop g.sig.params.length ++ refs.reverse
  have topLen : top.length = 2 * count + 1 := by simp [top, frameLen, refsLen]; omega
  have finalsAt : finalValues ⟨top.take (count + 1), [], 0⟩ (tys.drop j0) j0 =
      some (finals.drop j0) := by
    have mapped := finalValues_map (a := outB.state) (b := ⟨top.take (count + 1), [], 0⟩)
      (f := embed.val) (tys.drop j0) j0 (finals.drop j0)
      (fun ty member => by obtain ⟨ex, target, rfl⟩ := laid.isRef ty member; rfl)
      (fun level low high => cellAt_top (by simp [outLen])
        (by simp [tysLen] at high; omega) (laid.free level low))
      laid.finalsAt
    rwa [Embed.vals_free' fun v member => back.2 v (List.mem_of_mem_drop member)] at mapped
  have refsAt : ∀ (k : Nat) (r : Val), (refs.drop j0)[k]? = some r →
      (∃ path, r = .ref path) ∧ top[2 * count - (j0 + k)]? = some r := by
    intro k r at'
    rw [List.getElem?_drop] at at'
    have lt : j0 + k < count := by
      have := (List.getElem?_eq_some_iff.mp at').1; omega
    refine ⟨?_, by rw [getElem_top (by simp [frameLen]) refsLen lt, at']⟩
    obtain ⟨ty, tyAt⟩ : ∃ ty, tys[j0 + k]? = some ty := ⟨_, List.getElem?_eq_getElem
      (by omega)⟩
    obtain ⟨t, tAt⟩ : ∃ t, entry.targets[j0 + k]? = some t := ⟨_, List.getElem?_eq_getElem
      (by omega)⟩
    obtain ⟨ex, target, rfl⟩ := laid.isRef ty (List.mem_of_getElem? (by
      rw [List.getElem?_drop]; exact tyAt))
    exact passes_ref (passesK _ _ _ _ tyAt at' tAt)
  have writeRun := writeBacks_runs (ctx := ctx) (count := count) (top := top) (v := result) rfl
    (tys.drop j0) (refs.drop j0) (finals.drop j0) j0 st1 st2 (mid.push result)
    ⟨topLen, by have := laid.split; simp [tysLen] at this ⊢; omega, laid.isRef, refsAt⟩ finalsAt laid.written
    (by simp [mid, State.push, top])
  -- the body's value is bound, and is the substitute's when nothing is written back
  let after : Core.Outcome :=
    (Outcome.value result { mid.push result with cells := top ++ st2.cells }).pop
  have innerRun : Runs ctx (if tys.any writesBack then .letIn g.sig.result
      (bindParams body' count g.sig.params args 0 0) (writeBacks count tys 0)
      else bindParams body' count g.sig.params args 0 0)
      { st with cells := (List.zipWith copy tys entry.targets).reverse ++ embed.below } after := by
    have run := runs_letIn (ty := g.sig.result) (paramsRun.same midSame) writeRun
    rw [(laid.writeBacks count).1, (laid.writeBacks count).2]
    split
    · exact run
    · rename_i shared
      rw [writeBacks_shared _ _ (by simpa using shared)] at run
      exact runs_of_letIn_var run
  -- the copies and the arguments are bound before
  have copiesRun := bindCopies_runs (count := count) (base := st) tys refs entry.targets [] []
    { st with cells := refs.reverse ++ st.cells } (by rw [tysLen, refsLen])
    (by rw [targetsLen, refsLen]) passesK (by simp [refsLen]) (by simp)
    (innerRun.congr (by simp [laid.below]) rfl)
  have refsRun := bindRefs_runs (refArgs g.sig.params args) 0 refs st
    (by simpa using argsR) (copiesRun.congr (by simp) rfl)
  refine refsRun.same ?_ st (State.Same.refl st)
  rw [countEq, countIs, tysLen]
  refine ⟨by simp [popN_signal, after, Outcome.pop, Outcome.value], ?_,
    by simp [popN_world, after, Outcome.pop, Outcome.value, mid, State.push, State.pop]⟩
  have tailCells : (top ++ st2.cells).tail =
      ((embed.frame outB.state.cells).drop g.sig.params.length ++ refs.reverse) ++ st2.cells := by
    simp [top]
  simp only [popN_cells, after, Outcome.pop, State.pop, Outcome.value, tailCells, List.drop_drop]
  rw [List.drop_left' (by simp [frameLen, refsLen])]

/-- **The inliner keeps the meaning of a function**, by `statement_of_call`. -/
theorem statement : Statement := statement_of_call call_statement

end Millipede.Inline
