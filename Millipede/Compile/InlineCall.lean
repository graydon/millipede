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

private theorem popN_world :
    ∀ (k : Nat) (out : Core.Outcome), (popN k out).state.world = out.state.world
  | 0, _ => rfl
  | k + 1, out => popN_world k out

/-- A term that ends normally with a value and leaves the cells and world alone. -/
private theorem runs_value {ctx : Ctx} {e : Exp} {st : State} {v : Val}
    (ran : e.eval ctx st = some (.value v st.tick)) : Runs ctx e st (.value v st) := by
  intro _ same
  obtain ⟨out', ran', sameO⟩ := Exp.eval_same same ran
  exact ⟨out', ran', sameO⟩

/-- Starting state, intermediate value and state, and final outcome for a two-step run such as
`letIn` or `seq`. This is data. -/
private structure RunMid where
  /-- the state before the first expression -/
  start : State
  /-- the value produced by the first expression -/
  val : Val
  /-- the state after the first expression -/
  mid : State
  /-- the outcome of the second expression -/
  out : Core.Outcome

/-- A `let` runs its body from the state its bound term ends in, with the value pushed, and
drops the value's cell at the end. -/
private theorem runs_letIn {ctx : Ctx} {ty : Ty} {bound body : Exp} {r : RunMid}
    (first : Runs ctx bound r.start (.value r.val r.mid))
    (second : Runs ctx body (r.mid.push r.val) r.out) :
    Runs ctx (.letIn ty bound body) r.start r.out.pop := by
  intro st' same
  obtain ⟨o, ran, sameF⟩ := first st'.tick same
  rcases o with ⟨signal, s⟩
  obtain ⟨signalIs, sameS⟩ := sameF
  cases signalIs
  obtain ⟨o', ran', sameO⟩ := second (s.push r.val) (samePush sameS r.val)
  exact ⟨o'.pop, by simp only [Exp.eval, ran, ran', Option.map_some], samePop sameO⟩

/-- A term runs alike from states with the same cells and world. -/
public theorem Runs.congr {ctx : Ctx} {e : Exp} {a b : State} {out : Core.Outcome}
    (runs : Runs ctx e b out) (same : a.Same b) : Runs ctx e a out := fun st' h =>
  runs st' ⟨same.1.symm.trans h.1, same.2.symm.trans h.2⟩

/-- A term that runs to an outcome runs to any outcome with the same signal, cells and world. -/
public theorem Runs.same {ctx : Ctx} {e : Exp} {st : State} {a b : Core.Outcome}
    (runs : Runs ctx e st a) (same : b.Same a) : Runs ctx e st b := by
  intro st' sameSt
  obtain ⟨o, ran, sameO⟩ := runs st' sameSt
  exact ⟨o, ran, same.trans sameO⟩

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
  cases ty <;>
    first
    | rfl
    | exact False.elim (Bool.noConfusion h)

/-- How a call passes the argument `r` of a parameter of type `ty` passed by reference as the
target `t`: the value at the place a reference names, or the run of elements a slice names.
This is a `Prop`. -/
private def Passes (st : State) (ty : Ty) (r t : Val) : Prop :=
  match ty, r with
  | .ref .., .ref path => st.get path = some t
  | .slice .., .slice array start len =>
    ∃ arr, st.get array = some (.agg arr) ∧ t = .agg ((arr.drop start).take len)
  | _, _ => False

/-- Shape guarantees for a by-reference argument value `r` of type `ty`. This is proof-only
evidence. -/
private structure ArgShapes (ty : Ty) (r : Val) : Prop where
  /-- a reference type carries a `Val.ref` -/
  refs : ∀ ex target, ty = .ref ex target → ∃ path, r = .ref path
  /-- a slice type carries a `Val.slice` -/
  slices : ∀ ex target, ty = .slice ex target → ∃ array start len, r = .slice array start len

private theorem passes_of {st : State} {ty : Ty} {r t : Val} (byRef : ty.isByRef = true)
    (pass : st.passArg ty r = some t) (shapes : ArgShapes ty r) : Passes st ty r t := by
  cases ty with
  | ref ex target =>
    obtain ⟨path, rfl⟩ := shapes.refs ex target rfl
    exact pass
  | slice ex target =>
    obtain ⟨array, start, hRest⟩ := shapes.slices ex target rfl
    obtain ⟨len, rfl⟩ := hRest
    simp only [State.passArg, Ty.isByRef] at pass
    split at pass <;> cases pass
    exact ⟨_, ‹_›, rfl⟩
  | _ => simp only [Ty.isByRef, Bool.false_eq_true] at byRef

/-- The arguments passed by reference evaluate to the values of those parameters. -/
private theorem refArgs_eval {f : Atom → Option Val} :
    ∀ (tys : List Ty) (as : List Atom) (vs : List Val),
      as.mapM f = some vs →
        ((refArgs tys as).map (·.2)).mapM f = some ((refArgs tys vs).map (·.2)) ∧
          (refArgs tys as).map (·.1) = (refArgs tys vs).map (·.1)
  | [], _, _, _ => by simp [refArgs]
  | _ :: _, [], vs, h => by
    cases h
    simp [refArgs]
  | ty :: tys, a :: as, vs, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨v, value, hRest⟩ := h
    obtain ⟨vs', more, rfl⟩ := hRest
    have later := refArgs_eval tys as vs' more
    simp only [refArgs]
    split <;> simp [value, later.1, later.2]

private theorem refArgs_byRef {α : Type} :
    ∀ (tys : List Ty) (vs : List α), ∀ ty ∈ (refArgs tys vs).map (·.1), ty.isByRef = true
  | [], _ | _ :: _, [] => by simp [refArgs]
  | ty :: tys, _ :: vs => by
    by_cases byRef : ty.isByRef <;> simp only [refArgs, byRef, Bool.false_eq_true, ↓reduceIte]
    · simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]
      exact ⟨byRef, refArgs_byRef tys vs⟩
    · exact refArgs_byRef tys vs

/-- An argument passed by reference is the argument of a parameter. -/
private theorem refArgs_getElem {α : Type} :
    ∀ (tys : List Ty) (vs : List α) (k : Nat) (ty : Ty) (v : α),
      (refArgs tys vs)[k]? = some (ty, v) → ∃ i : Nat, tys[i]? = some ty ∧ vs[i]? = some v
  | [], _, _, _, _, h | _ :: _, [], _, _, _, h => by simp [refArgs] at h
  | ty' :: tys, v' :: vs, k, ty, v, h => by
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

private theorem passArgs_length {st : State} :
    ∀ {tys : List Ty} {vals passed : List Val},
      st.passArgs tys vals = some passed → vals.length = tys.length
  | [], [], _, _ => rfl
  | _ :: tys, _ :: vs, _, h => by
    simp only [State.passArgs] at h
    split at h <;> try cases h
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
  | [], [], passed, h => by
    simp only [State.passArgs, Option.some.injEq] at h
    subst h
    simp [refArgs]
  | ty :: tys, v :: vs, passed, h => by
    simp only [State.passArgs] at h
    split at h <;> try cases h
    rename_i here later one rest
    have ih := refArgs_passed tys vs later rest
    by_cases byRef : ty.isByRef
    · simp only [refArgs, byRef, ↓reduceIte, List.map_cons, ih.1, true_and]
      intro k ty' r t a b
      cases k with
      | zero =>
        simp at a b
        obtain ⟨rfl, rfl⟩ := a
        obtain ⟨_, rfl⟩ := b
        exact one
      | succ k => exact ih.2 k ty' r t (by simpa using a) (by simpa using b)
    · simp only [refArgs, byRef, Bool.false_eq_true, ↓reduceIte]
      exact ih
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
  cases ty <;>
    first
    | exact False.elim (Bool.noConfusion byValue)
    | rfl

/-- Arguments to one recursive step of `entryCells` for a cons cell. This is data. -/
private structure EntryStep where
  /-- the head parameter type -/
  ty : Ty
  /-- the remaining parameter types -/
  tys : List Ty
  /-- the head passed value -/
  val : Val
  /-- the remaining passed values -/
  vals : List Val
  /-- the next target cell level -/
  next : Nat

/-- Inversion outcome for `entryCells` on a by-reference parameter: the recursive entry cells,
how `entry` decomposes, and the parameter value shape for references and slices. This is
proof-only evidence. -/
private structure EntryRefInv (s : EntryStep) (entry : EntryCells) (p : Val) (later : EntryCells) :
    Prop where
  /-- the tail parameter list produces `later` starting at `s.next + 1` -/
  found : entryCells s.tys s.vals (s.next + 1) = some later
  /-- `entry` prepends `p` and `s.val` to `later` -/
  eq : entry = ⟨p :: later.params, s.val :: later.targets⟩
  /-- a reference parameter binds a reference to target cell `s.next` -/
  isRef : ∀ ex target, s.ty = .ref ex target → p = .ref ⟨s.next, []⟩
  /-- a slice parameter binds an aggregate target and a whole-cell slice of `s.next` -/
  isSlice :
    ∀ ex target,
      s.ty = .slice ex target → ∃ elems, s.val = .agg elems ∧ p = .slice ⟨s.next, []⟩ 0 elems.length

private theorem entryCells_ref_inv {s : EntryStep} {entry : EntryCells}
    (isRef : s.ty.isByRef = true)
    (h : entryCells (s.ty :: s.tys) (s.val :: s.vals) s.next = some entry) :
    ∃ p later, EntryRefInv s entry p later := by
  rcases s with ⟨ty, tys, v, vs, next⟩
  dsimp only at isRef h ⊢
  rcases byRef_cases isRef with ⟨ex, target, rfl⟩ | ⟨ex, target, rfl⟩
  · simp only [entryCells, Option.map_eq_some_iff] at h
    obtain ⟨later, found, rfl⟩ := h
    exact ⟨_, later, ⟨found, rfl, fun _ _ _ => rfl, fun _ _ h => by cases h⟩⟩
  · cases v with
    | agg elems =>
      simp only [entryCells, Option.map_eq_some_iff] at h
      obtain ⟨later, found, rfl⟩ := h
      exact ⟨_, later, ⟨found, rfl, (fun _ _ h => by cases h), fun _ _ _ => ⟨elems, rfl, rfl⟩⟩⟩
    | _ => simp [entryCells] at h

/-- The entry cells' targets are the values passed by reference. -/
private theorem entryCells_targets :
    ∀ (tys : List Ty) (passed : List Val) (next : Nat) (entry : EntryCells),
      entryCells tys passed next = some entry →
        entry.targets = (refArgs tys passed).map (·.2) ∧ entry.params.length = tys.length
  | [], [], _, entry, h => by
    cases h
    exact ⟨rfl, rfl⟩
  | ty :: tys, v :: vs, next, entry, h => by
    by_cases byRef : ty.isByRef
    · obtain ⟨_, later, inv⟩ := entryCells_ref_inv (s := ⟨ty, tys, v, vs, next⟩) byRef h
      have hEq := inv.eq
      subst hEq
      have ih := entryCells_targets tys vs _ later inv.found
      simp only [refArgs, byRef, ↓reduceIte, List.map_cons, ih.1, List.length_cons, ih.2, and_self]
    · simp only [Bool.not_eq_true] at byRef
      rw [entryCells_value byRef, Option.map_eq_some_iff] at h
      obtain ⟨later, found, rfl⟩ := h
      have ih := entryCells_targets tys vs _ later found
      simp only [refArgs, byRef, Bool.false_eq_true, ↓reduceIte, ih.1, List.length_cons, ih.2,
        and_self]
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h

/-- Call-site argument evaluation and passing data for `refArgs_passes`. This is data. -/
private structure CallArgs where
  /-- the target word width -/
  width : Width
  /-- the caller state -/
  st : State
  /-- the callee signature -/
  sig : Sig
  /-- the call's argument atoms -/
  args : List Atom
  /-- the evaluated argument values -/
  vals : List Val
  /-- the passed argument values -/
  passed : List Val

/-- Evaluation and passing witnesses for a `CallArgs` bundle. This is proof-only evidence. -/
private structure CallArgsOk (ca : CallArgs) : Prop where
  /-- evaluating `ca.args` in `ca.st` yields `ca.vals` -/
  found : ca.args.mapM (Atom.eval ca.width ca.st.cells) = some ca.vals
  /-- the call's arguments satisfy `ArgsPassed` -/
  passes : ArgsPassed ca.width ca.st ca.sig ca.args
  /-- passing `ca.vals` in `ca.st` yields `ca.passed` -/
  passedFound : ca.st.passArgs ca.sig.params ca.vals = some ca.passed

/-- Index, type, argument value, and passed target value of one by-reference parameter. This is
data. -/
private structure RefArgAt where
  /-- the index among by-reference parameters -/
  k : Nat
  /-- the parameter type -/
  ty : Ty
  /-- the evaluated argument value -/
  arg : Val
  /-- the passed target value -/
  target : Val

/-- Each argument passed by reference passes its target as `Passes` says. -/
private theorem refArgs_passes {ca : CallArgs} (ok : CallArgsOk ca) {a : RefArgAt}
    (val : (refArgs ca.sig.params ca.vals)[a.k]? = some (a.ty, a.arg))
    (pass : (refArgs ca.sig.params ca.passed)[a.k]? = some (a.ty, a.target)) :
    Passes ca.st a.ty a.arg a.target := by
  obtain ⟨i, tyAt, rAt⟩ := refArgs_getElem _ _ a.k a.ty a.arg val
  refine
    passes_of (refArgs_byRef _ ca.vals a.ty (List.mem_map.mpr ⟨_, List.mem_of_getElem? val, rfl⟩))
      ((refArgs_passed _ _ _ ok.passedFound).2 a.k a.ty a.arg a.target val pass)
      ⟨fun ex target isRef => by
        rw [isRef] at tyAt
        exact (ok.passes ca.vals ok.found).1 i ex target a.arg tyAt rAt, fun ex target isSlice' =>
        by
        rw [isSlice'] at tyAt
        exact (ok.passes ca.vals ok.found).2.1 i ex target a.arg tyAt rAt⟩

private theorem paramsRefusal_byValue {refSeen : Bool} {ty : Ty} {tys : List Ty}
    (h : ty.isByRef = false) : paramsRefusal refSeen (ty :: tys) = paramsRefusal refSeen tys := by
  cases ty <;>
    first
    | exact False.elim (Bool.noConfusion h)
    | rfl

/-- The types of the parameters passed by reference, when the inliner passes them: references,
after one exclusive slice when no earlier parameter is passed by reference. -/
private theorem refusal_shape {α : Type} :
    ∀ (refSeen : Bool) (tys : List Ty) (xs : List α),
      paramsRefusal refSeen tys = none →
        (∀ ty ∈ (refArgs tys xs).map (·.1), ∃ ex t, ty = .ref ex t) ∨
          (refSeen = false ∧
            ∃ t rest,
              (refArgs tys xs).map (·.1) = .slice true t :: rest ∧
                ∀ ty ∈ rest, ∃ ex t, ty = .ref ex t)
  | _, [], _, _ | _, _ :: _, [], _ =>
    .inl fun _ m => by simp only [refArgs, List.map_nil, List.not_mem_nil] at m
  | refSeen, ty :: tys, _ :: xs, h => by
    by_cases isRef : ty.isByRef
    · rcases byRef_cases isRef with ⟨ex, target, rfl⟩ | ⟨ex, target, rfl⟩
      · simp only [paramsRefusal] at h
        split at h
        · cases h
        rcases refusal_shape true tys xs h with all | ⟨no, _⟩
        · exact
            .inl fun ty' m => by
              simp only [refArgs, Ty.isByRef, ↓reduceIte, List.map_cons, List.mem_cons] at m
              exact m.elim (fun eq => ⟨ex, target, eq⟩) (all ty')
        · cases no
      · cases ex <;> cases refSeen <;>
          simp only [paramsRefusal, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true,
            reduceCtorEq] at h
        rcases refusal_shape true tys xs h with all | ⟨no, _⟩
        · exact .inr ⟨rfl, target, _, by simp [refArgs, Ty.isByRef], all⟩
        · cases no
    · simp only [Bool.not_eq_true] at isRef
      rw [paramsRefusal_byValue isRef] at h
      simp only [refArgs, isRef, Bool.false_eq_true, ↓reduceIte]
      exact refusal_shape refSeen tys xs h

/-- A function the inliner can substitute has parameters it can pass and a body in scope of
them. -/
private theorem refusal_none {g : Fn} (h : (refusal g).isNone = true) :
    paramsRefusal false g.sig.params = none ∧ inScope g.sig.params.length g.body = true := by
  simp only [refusal] at h
  split at h
  · cases h
  split at h
  · cases h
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
        first
        | rfl
        | exact writeBack_refArgs _ tys vs _ lengths
    · rename_i byValue
      have shared : ty.isExclusive = false := by
        cases exclusive : ty.isExclusive <;>
          first
          | rfl
          | exact absurd (isByRef_of_exclusive exclusive) byValue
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
    cases found
    exact runs.congr ⟨rfl, rfl⟩
  | (_, a) :: more, k, vs, st, found, runs => by
    simp only [List.map_cons, List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at found
    obtain ⟨v, value, hRest⟩ := found
    obtain ⟨vs', rest', rfl⟩ := hRest
    refine
      runs_letIn (r := ⟨st, v, st, popN more.length out⟩) (runs_value ?_)
        (bindRefs_runs more (k + 1) vs' (st.push v) rest' ?_)
    · simp only [Exp.eval, shiftAtom_eval, value, Option.map_some]
    · exact runs.congr ⟨by simp [State.push], rfl⟩

/-- The copy a substitute binds for a target: `()` for a slice's, whose elements stay in the
caller's array, and the target itself for a reference's. -/
private def copy (ty : Ty) (t : Val) : Val :=
  if isSlice ty then .unit else t

/-- The `let`s of the copies push the values the references point at in order, and `()` for a
slice. Each copy reads through the reference `count` bindings down, the next reference after the
copies made. -/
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
        Runs ctx (bindCopies rest count tys) st (popN tys.length out)
  | [], [], [], _, _, st, _, _, _, _, _, runs => runs.congr ⟨rfl, rfl⟩
  | ty :: tys, r :: refs, t :: targets, done, mid, st, tysLen, targetsLen, passes, counted, cells,
    runs => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at tysLen targetsLen
    have here := passes 0 ty r t rfl rfl rfl
    have hCount : (copy ty t :: done).length + refs.length = count := by
      simp at counted ⊢
      omega
    have next :=
      bindCopies_runs (count := count) (base := base) tys refs targets (copy ty t :: done)
        (r :: mid) (st.push (copy ty t)) tysLen targetsLen (fun k => passes (k + 1)) hCount
        (by simp [State.push, cells]) (runs.congr ⟨by simp [State.push, List.zipWith], rfl⟩)
    simp only [bindCopies]
    unfold Passes at here
    split at here
    · rename_i path
      simp only [copy, isSlice, Bool.false_eq_true, ↓reduceIte] at next ⊢
      have hIdx : count - 1 = done.length + refs.reverse.length := by
        simp at counted ⊢
        omega
      have ref : st.cells[count - 1]? = some (.ref path) := by
        rw [cells, hIdx, List.reverse_cons]
        simp only [List.append_assoc, List.singleton_append]
        rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
          List.getElem?_append_right (by omega), Nat.sub_self]
        rfl
      refine runs_letIn (r := ⟨st, t, st, popN tys.length out⟩) (runs_value ?_) next
      simp only [Exp.eval, resolve_deref ref]
      rw [get_above (s := st) (above := done ++ (Val.ref path :: refs).reverse ++ mid)
          (by simp [cells]) here]
      rfl
    · simp only [copy, isSlice, ↓reduceIte] at next ⊢
      exact
        runs_letIn (r := ⟨st, .unit, st, popN tys.length out⟩)
          (runs_value (by simp [Exp.eval, Atom.eval])) next
    · exact here.elim
  | [], _ :: _, _, _, _, _, h, _, _, _, _, _ | _ :: _, [], _, _, _, _, h, _, _, _, _, _ | [], [],
    _ :: _, _, _, _, _, h, _, _, _, _ | _ :: _, _ :: _, [], _, _, _, _, h, _, _, _, _ => by
    simp at h

/-- What the substitute binds for a parameter of type `ty` with argument `a`, passed as `v`, the
`j`th passed by reference if it is: a reference's target cell is not the window, a slice is the
slice argument, which the slice of its target cell moves to, and any other parameter's argument
has the value passed, without references, in the caller's cells `base`. This is a `Prop`. -/
private def ArgAt (width : Width) (base : List Val) (embed : Embed) (refs : List Val) (ty : Ty)
    (a : Atom) (v : Val) (j : Nat) : Prop :=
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
private def EachParam (Q : Ty → Atom → Val → Nat → Prop) :
    List Ty → List Atom → List Val → Nat → Prop
  | [], [], [], _ => True
  | ty :: tys, a :: as, v :: vs, j =>
    Q ty a v j ∧ EachParam Q tys as vs (if ty.isByRef then j + 1 else j)
  | [], _ :: _, _, _ | [], [], _ :: _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => False

private theorem eachParam_of {Q : Ty → Atom → Val → Nat → Prop} {width : Width} {base : List Val}
    {any : State} :
    ∀ (tys : List Ty) (as : List Atom) (vs passed : List Val) (j : Nat),
      as.mapM (Atom.eval width base) = some vs →
        any.passArgs tys vs = some passed →
        (∀ v ∈ passed, refFree v = true) →
        (∀ ty a v j',
          ty.isByRef = false → a.eval width base = some v → refFree v = true → Q ty a v j') →
        (∀ (k : Nat) (ty : Ty) (a : Atom) (v : Val),
          (refArgs tys passed)[k]? = some (ty, v) → Q ty a v (j + k)) →
        EachParam Q tys as passed j
  | [], [], vs, passed, _, found, passedFound, _, _, _ => by
    cases found
    cases passed <;>
      first
      | exact trivial
      | cases passedFound
  | ty :: tys, a :: as, vs, passed, j, found, passedFound, free, byValue, byRef => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at found
    obtain ⟨v, value, hRest⟩ := found
    obtain ⟨vs', more, rfl⟩ := hRest
    simp only [State.passArgs] at passedFound
    split at passedFound <;> try cases passedFound
    rename_i here later one rest
    simp only [List.mem_cons, forall_eq_or_imp] at free
    by_cases isRef : ty.isByRef
    · have list : refArgs (ty :: tys) (here :: later) = (ty, here) :: refArgs tys later := by
        simp only [refArgs, isRef, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · simpa only [list, List.getElem?_cons_zero, Nat.add_zero] using
          byRef 0 ty a here (by simp only [list, List.getElem?_cons_zero])
      · simp only [isRef, ↓reduceIte]
        exact
          eachParam_of tys as vs' later (j + 1) more rest free.2 byValue fun k ty' a' v' h => by
            have := byRef (k + 1) ty' a' v' (by simpa only [list, List.getElem?_cons_succ] using h)
            rwa [show j + (k + 1) = j + 1 + k by omega] at this
    · simp only [Bool.not_eq_true] at isRef
      simp only [State.passArg, isRef, Option.some.injEq] at one
      subst one
      refine ⟨byValue ty a v j isRef value free.1, ?_⟩
      simp only [isRef, Bool.false_eq_true, ↓reduceIte]
      exact
        eachParam_of tys as vs' later j more rest free.2 byValue fun k ty' a' v' h =>
          byRef k ty' a' v' (by simpa only [refArgs, isRef, Bool.false_eq_true, ↓reduceIte] using h)
  | [], _ :: _, _, _, _, found, passedFound, _, _, _ | _ :: _, [], _, _, _, found, passedFound, _,
    _, _ => by
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at found
    first
    | ( obtain ⟨_, _, hRest⟩ := found
        obtain ⟨_, _, rfl⟩ := hRest
        cases passedFound)
    | ( subst found
        cases passedFound)

/-- The parameters of the callee's frame name the window only through its elements. -/
private theorem params_fine {embed : Embed} :
    ∀ (tys : List Ty) (as : List Atom) (passed : List Val) (j : Nat) (entry : EntryCells),
      EachParam (ParamOk embed) tys as passed j →
        entryCells tys passed j = some entry → ∀ p ∈ entry.params, embed.okVal p = true
  | [], [], [], _, entry, _, found => by
    cases found
    intro _ m
    cases m
  | ty :: tys, a :: as, v :: vs, j, entry, ⟨ok, later⟩, found => by
    by_cases isRef : ty.isByRef
    · simp only [isRef, ↓reduceIte] at later
      obtain ⟨p, entry', inv⟩ := entryCells_ref_inv (s := ⟨ty, tys, v, vs, j⟩) isRef found
      have hEq := inv.eq
      subst hEq
      simp only [List.mem_cons, forall_eq_or_imp]
      refine ⟨?_, params_fine tys as vs (j + 1) entry' later inv.found⟩
      rcases byRef_cases isRef with ⟨ex, target, rfl⟩ | ⟨ex, target, rfl⟩
      · simp only [ParamOk, Ty.isByRef, isSlice, ↓reduceIte, Bool.false_eq_true] at ok
        simp only [inv.isRef ex target rfl, Embed.okVal, Embed.whole, ok, Option.isSome_none,
          Bool.false_and, Bool.not_false]
      · obtain ⟨elems, hVal, hP⟩ := inv.isSlice ex target rfl
        subst hVal hP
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

/-- Fixed context shared across recursive steps of `bindParams_runs`. This is data. -/
private structure BindParamsCtx where
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- the body expression after parameter bindings -/
  body : Exp
  /-- the expected outcome of `body` -/
  out : Core.Outcome
  /-- the total count of by-reference parameters -/
  count : Nat
  /-- the caller's cells below the arguments and copies -/
  base : List Val
  /-- the store embedding for the callee frame -/
  embed : Embed
  /-- the evaluated by-reference arguments -/
  refs : List Val

/-- Preconditions for evaluating one by-reference parameter binding in `bindParams_runs`. This is
a mix of data and proof. -/
private structure BindRefStep (bp : BindParamsCtx) (ty : Ty) (v p : Val) (i j : Nat) (st : State) :
    Prop where
  /-- the parameter is passed by reference -/
  isRef : ty.isByRef = true
  /-- `arg` holds for this parameter -/
  arg : ∀ a, ArgAt bp.ctx.width bp.base bp.embed bp.refs ty a v j
  /-- the target index lies below `bp.count` -/
  ltCount : j < bp.count
  /-- dropping `bp.count + i` cells reaches `bp.refs.reverse ++ bp.base` -/
  low : st.cells.drop (bp.count + i) = bp.refs.reverse ++ bp.base
  /-- `bp.refs` has length `bp.count` -/
  refsLen : bp.refs.length = bp.count
  /-- `st.cells` length matches `i + bp.count + bp.embed.below.length` -/
  len : st.cells.length = i + bp.count + bp.embed.below.length
  /-- a reference parameter binds a reference to target cell `j` -/
  isR : ∀ ex target, ty = .ref ex target → p = .ref ⟨j, []⟩
  /-- a slice parameter binds an aggregate target and a whole-cell slice of `j` -/
  isS :
    ∀ ex target, ty = .slice ex target → ∃ elems, v = .agg elems ∧ p = .slice ⟨j, []⟩ 0 elems.length

/-- Evaluating one by-reference parameter expression produces `bp.embed.val p`. -/
private theorem bindParams_evalRef {bp : BindParamsCtx} {ty : Ty} {v p : Val} {i j : Nat}
    {st : State} (step : BindRefStep bp ty v p i j st) :
    (if isSlice ty then Exp.atom (.var (2 * bp.count + i - j - 1))
          else Exp.borrow ty.isExclusive (.var (bp.count + i - j - 1))).eval
        bp.ctx st =
      some (.value (bp.embed.val p) st.tick) := by
  have arg := step.arg .unit
  have ltCount := step.ltCount
  have refsLen := step.refsLen
  have len := step.len
  rcases byRef_cases step.isRef with ⟨ex, target, rfl⟩ | ⟨ex, target, rfl⟩
  · simp only [isSlice, Bool.false_eq_true, ↓reduceIte, ArgAt, Ty.isByRef] at arg ⊢
    rw [step.isR ex target rfl]
    simp only [Exp.eval, Place.resolve,
      ite_eq_left (by omega : bp.count + i - j - 1 < st.cells.length), Option.map_some, Embed.val,
      Embed.path, arg]
    congr 4
    omega
  · obtain ⟨elems, hVal, hP⟩ := step.isS ex target rfl
    subst hVal hP
    simp only [isSlice, ↓reduceIte, ArgAt, Ty.isByRef] at arg ⊢
    simp only [Exp.eval, Atom.eval]
    have hLtRev : bp.count - 1 - j < bp.refs.reverse.length := by
      simp [refsLen]
      omega
    have hLtRefs : bp.count - 1 - j < bp.refs.length := by omega
    rw [show 2 * bp.count + i - j - 1 = (bp.count + i) + (bp.count - 1 - j) by omega, ←
      List.getElem?_drop, step.low, List.getElem?_append_left hLtRev, List.getElem?_reverse hLtRefs,
      refsLen, show bp.count - 1 - (bp.count - 1 - j) = j by omega, arg elems rfl]
    rfl

/-- The `let`s of the parameters push the callee's entry cells, moved by `embed`. A reference
parameter, the `j`th passed by reference, borrows its copy, which sits at level `j` above the
cells below the frame; a slice parameter is its argument, `count` bindings below its copy; and
any other parameter is bound to its argument, read in the caller's cells below the arguments
passed by reference and their copies. -/
private theorem bindParams_runs (bp : BindParamsCtx) :
    ∀ (tys : List Ty) (as : List Atom) (passed : List Val) (i j : Nat) (entry : EntryCells)
      (st : State),
      EachParam (ArgAt bp.ctx.width bp.base bp.embed bp.refs) tys as passed j →
        entryCells tys passed j = some entry →
        j + entry.targets.length = bp.count →
        st.cells.drop (bp.count + i) = bp.refs.reverse ++ bp.base →
        bp.refs.length = bp.count →
        st.cells.length = i + bp.count + bp.embed.below.length →
        Runs bp.ctx bp.body { st with cells := (entry.params.map bp.embed.val).reverse ++ st.cells }
          bp.out →
        Runs bp.ctx (bindParams bp.body bp.count tys as i j) st (popN tys.length bp.out)
  | [], [], [], _, _, entry, st, _, found, _, _, _, _, runs => by
    cases found
    exact runs.congr ⟨rfl, rfl⟩
  | ty :: tys, a :: as, v :: vs, i, j, entry, st, ⟨arg, args⟩, found, counted, low, refsLen, len,
    runs => by
    simp only [bindParams]
    have low' : ∀ x, (st.push x).cells.drop (bp.count + (i + 1)) = bp.refs.reverse ++ bp.base :=
      fun x => by
      rw [show bp.count + (i + 1) = (bp.count + i) + 1 by omega]
      exact low
    have below : st.cells.drop (2 * bp.count + i) = bp.base := by
      rw [show 2 * bp.count + i = (bp.count + i) + bp.count by omega, ← List.drop_drop, low,
        List.drop_left' (by simp [refsLen])]
    by_cases isRef : ty.isByRef
    · simp only [isRef, ↓reduceIte] at args ⊢
      obtain ⟨p, later, inv⟩ := entryCells_ref_inv (s := ⟨ty, tys, v, vs, j⟩) isRef found
      have hEq := inv.eq
      subst hEq
      simp only [List.length_cons] at counted
      have evalParam :=
        bindParams_evalRef (bp := bp) (ty := ty) (v := v) (p := p) (i := i) (j := j) (st := st)
          ⟨isRef, fun _ => by simpa only [ArgAt, isRef, ↓reduceIte] using arg, by omega, low,
            refsLen, len, inv.isRef, inv.isSlice⟩
      have hLen' :
        (st.push (bp.embed.val p)).cells.length = i + 1 + bp.count + bp.embed.below.length := by
        simp [State.push]
        omega
      exact
        runs_letIn (r := ⟨st, bp.embed.val p, st, popN tys.length bp.out⟩) (runs_value evalParam)
          (bindParams_runs bp tys as vs (i + 1) (j + 1) later (st.push _) args inv.found (by omega)
            (low' _) refsLen hLen' (runs.congr ⟨by simp [State.push], rfl⟩))
    · simp only [Bool.not_eq_true] at isRef
      simp only [isRef, Bool.false_eq_true, ↓reduceIte] at args ⊢
      rw [entryCells_value isRef, Option.map_eq_some_iff] at found
      obtain ⟨later, found', rfl⟩ := found
      simp only [ArgAt, isRef, Bool.false_eq_true, ↓reduceIte] at arg
      have hLen' : (st.push v).cells.length = i + 1 + bp.count + bp.embed.below.length := by
        simp [State.push]
        omega
      exact
        runs_letIn (r := ⟨st, v, st, popN tys.length bp.out⟩)
          (runs_value (by simp [Exp.eval, shiftAtom_eval, below, arg.1]))
          (bindParams_runs bp tys as vs (i + 1) j later (st.push v) args found' counted (low' v)
            refsLen hLen' (runs.congr ⟨by simp [State.push, Embed.val_free bp.embed v arg.2], rfl⟩))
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
private theorem runs_seq {ctx : Ctx} {first second : Exp} {r : RunMid}
    (one : Runs ctx first r.start (.value r.val r.mid)) (two : Runs ctx second r.mid r.out) :
    Runs ctx (.seq first second) r.start r.out := by
  intro st' same
  obtain ⟨o, ran, sameO1⟩ := one st'.tick same
  rcases o with ⟨signal, s⟩
  obtain ⟨signalIs, sameS⟩ := sameO1
  cases signalIs
  obtain ⟨o', ran', sameO⟩ := two s sameS
  exact
    ⟨o', by
      simp only [Exp.eval, ran]
      exact ran', sameO⟩

private theorem read_var {ctx : Ctx} {st : State} {idx : Nat} {v : Val}
    (h : st.cells[idx]? = some v) :
    (Exp.read (.var idx)).eval ctx st = some (.value v st.tick) := by
  simp only [Exp.eval, (resolve_var (width := ctx.width) h).1,
    (resolve_var (width := ctx.width) h).2, Option.map_some]

/-- Data for a write-back assignment through a reference variable into cells below `above`. This is
data. -/
private structure AssignSite where
  /-- the full store state before the assignment -/
  st : State
  /-- the underlying caller state before the write -/
  cur : State
  /-- the underlying caller state after the write -/
  cur' : State
  /-- the cells above `cur.cells` in `st.cells` -/
  above : List Val
  /-- the de Bruijn index holding the destination reference -/
  dst : Nat
  /-- the de Bruijn index holding the source copy -/
  src : Nat
  /-- the path referenced by `dst` -/
  path : Path
  /-- the value read from `src` -/
  val : Val

/-- Preconditions for evaluating an assignment at an `AssignSite`. This is proof-only evidence. -/
private structure AssignSiteOk (a : AssignSite) : Prop where
  /-- `a.dst` holds a reference to `a.path` -/
  refIn : a.st.cells[a.dst]? = some (.ref a.path)
  /-- `a.src` holds `a.val` -/
  copyAt : a.st.cells[a.src]? = some a.val
  /-- `a.st.cells` splits into `a.above` and `a.cur.cells` -/
  cells : a.st.cells = a.above ++ a.cur.cells
  /-- writing `a.val` at `a.path` in `a.cur` yields `a.cur'` -/
  set : a.cur.set a.path a.val = some a.cur'

/-- An assignment of a variable's value through a reference to a place in the cells below writes
them as a write of the place in those cells alone does. -/
private theorem assign_eval {ctx : Ctx} {a : AssignSite} (ok : AssignSiteOk a) :
    (Exp.assign (.deref (.var a.dst)) (.read (.var a.src))).eval ctx a.st =
      some (.value .unit { a.st.tick.tick with cells := a.above ++ a.cur'.cells }) := by
  have read := read_var (ctx := ctx) (st := a.st.tick) ok.copyAt
  simp only [Exp.eval] at read ⊢
  rw [read]
  simp only [Outcome.value]
  rw [resolve_deref (st := a.st.tick.tick) ok.refIn]
  simp only [set_above (s := a.st.tick.tick) ok.cells ok.set, Option.map_some]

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

public theorem WriteBackAt.next {count j : Nat} {top refs : List Val} {ty : Ty} {tys : List Ty}
    {r : Val} (at' : WriteBackAt count top (ty :: tys) (r :: refs) j) :
    WriteBackAt count top tys refs (j + 1) :=
  ⟨at'.length, by
    have := at'.counted
    simp at this
    omega, fun ty member => at'.isRef ty (.tail _ member), fun k r found => by
    simpa [Nat.add_assoc, Nat.add_comm 1] using at'.refs (k + 1) r found⟩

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
      have hPos : 0 < top.length := by
        rw [at'.length]
        omega
      simp only [writeBacks, Exp.eval, Atom.eval, cells, List.getElem?_append_left hPos, value,
        Option.map_some]
  | ty :: tys, [], finals, j, cur, cur', s, at', found, written, cells => by cases written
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
      have hCopyLt : count - j < top.length := by
        rw [at'.length]
        omega
      have copyAt : s.cells[count - j]? = some final := by
        rw [cells, List.getElem?_append_left hCopyLt, ← copy]
        simp only [State.cellAt, List.length_take, at'.length]
        rw [ite_eq_left (by omega), List.getElem?_take, ite_eq_left (by omega)]
        congr 1
        omega
      have hRefLt : 2 * count - j < top.length := by
        rw [at'.length]
        omega
      have refIn : s.cells[2 * count - j]? = some (.ref path) := by
        rw [cells, List.getElem?_append_left hRefLt, refAt]
      exact
        runs_seq (r :=
          ⟨s, .unit, { s with cells := top ++ cur1.cells },
            .value v { s with cells := top ++ cur'.cells }⟩)
          (runs_of_same
            (assign_eval (a := ⟨s, cur, cur1, top, 2 * count - j, count - j, path, final⟩)
              ⟨refIn, copyAt, cells, set⟩)
            ⟨rfl, rfl, rfl⟩)
          (writeBacks_runs value tys refs finals' (j + 1) cur1 cur' _ at'.next more written rfl)

/-- Final values read from cells that hold the images of others are the images. -/
private theorem finalValues_map {a b : State} {f : Val → Val} :
    ∀ (tys : List Ty) (next : Nat) (finals : List Val),
      (∀ ty ∈ tys, ty.isByRef = true) →
        (∀ level,
          next ≤ level → level < next + tys.length → b.cellAt level = (a.cellAt level).map f) →
        finalValues a tys next = some finals → finalValues b tys next = some (finals.map f)
  | [], _, finals, _, _, found => by
    cases found
    rfl
  | ty :: tys, next, finals, byRef, cells, found => by
    have ih := finalValues_map (a := a) (b := b) (f := f) tys (next + 1)
    simp only [finalValues, byRef ty (.head _), ↓reduceIte] at found ⊢
    have later : ∀ ty ∈ tys, ty.isByRef = true := fun ty member => byRef ty (.tail _ member)
    have shifted :
      ∀ level,
        next + 1 ≤ level →
          level < next + 1 + tys.length → b.cellAt level = (a.cellAt level).map f :=
      fun level low high =>
      cells level (by omega)
        (by
          simp only [List.length_cons]
          omega)
    by_cases exclusive : ty.isExclusive
    · simp only [exclusive, ↓reduceIte] at found ⊢
      split at found <;> try cases found
      rename_i v more got rest
      have hLt : next < next + (ty :: tys).length := by
        simp only [List.length_cons]
        omega
      rw [cells next (by omega) hLt, got, ih more later shifted rest]
      rfl
    · simp only [exclusive, Bool.false_eq_true, ↓reduceIte] at found ⊢
      exact ih finals later shifted found

/-- A `let` of a term whose body is its variable runs as the term. -/
private theorem runs_of_letIn_var {ctx : Ctx} {ty : Ty} {bound : Exp} {st : State}
    {out : Core.Outcome} (runs : Runs ctx (.letIn ty bound (.atom (.var 0))) st out) :
    Runs ctx bound st out := by
  intro st' same
  obtain ⟨out', ran, sameO⟩ := runs st'.tick same
  simp only [Exp.eval] at ran
  cases found : bound.eval ctx st'.tick.tick with
  | none =>
    rw [found] at ran
    cases ran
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

/-- Layout of the top cells above the body's value for `cellAt_top`. This is data. -/
private structure TopFrame where
  /-- the store embedding -/
  embed : Embed
  /-- the callee frame state -/
  frame : State
  /-- the body's returned value -/
  value : Val
  /-- the remaining cells below the target copies -/
  rest : List Val
  /-- the number of parameter cells -/
  params : Nat
  /-- the number of target cells -/
  count : Nat

/-- The cells above the body's value, the targets' cells of a frame moved by `embed`, hold the
moved values of the frame's cells, counted from level 0 of the frame, outside the window. -/
private theorem cellAt_top (t : TopFrame) {level : Nat}
    (frameLen : t.frame.cells.length = t.params + t.count) (lt : level < t.count)
    (free : t.embed.at? level = none) :
    (⟨(t.value :: (t.embed.frame t.frame.cells).drop t.params ++ t.rest).take (t.count + 1), [],
              0⟩ :
            State).cellAt
        level =
      (t.frame.cellAt level).map t.embed.val := by
  have hDropLen : ((t.embed.frame t.frame.cells).drop t.params).length = t.count := by
    simp only [List.length_drop, Embed.frame_length, frameLen]
    omega
  have taken :
    (t.value :: (t.embed.frame t.frame.cells).drop t.params ++ t.rest).take (t.count + 1) =
      [t.value] ++ (t.embed.frame t.frame.cells).drop t.params := by
    simp only [List.cons_append, List.take_succ_cons]
    rw [List.take_left' hDropLen]
    rfl
  rw [taken,
    cellAt_above (st := ⟨(t.embed.frame t.frame.cells).drop t.params, [], 0⟩)
      (by
        dsimp only
        omega)]
  have at' :=
    List.getElem?_eq_getElem (l := t.frame.cells) (i := t.params + t.count - 1 - level) (by omega)
  simp only [State.cellAt, List.length_drop, Embed.frame_length, frameLen, List.getElem?_drop]
  have idx :
    ∀ x,
      x = t.params + t.count - 1 - level →
        (t.embed.frame t.frame.cells)[x]? =
          (t.frame.cells[t.params + t.count - 1 - level]?).map t.embed.val := by
    rintro x rfl
    rw [Embed.frame_getElem t.embed _ _ _ at', at',
      show t.frame.cells.length - 1 - (t.params + t.count - 1 - level) = level by omega, free]
    rfl
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  exact idx _ (by omega)

/-- The top section holding the body's value, target copies, and reversed by-reference arguments.
This is data. -/
private structure TopRefs where
  /-- the body's returned value -/
  value : Val
  /-- the target copy cells -/
  copies : List Val
  /-- the by-reference argument values -/
  refs : List Val
  /-- the number of by-reference parameters -/
  count : Nat

/-- The arguments passed by reference are found `2 * count` cells down from the body's value. -/
private theorem getElem_top (t : TopRefs) {k : Nat} (copiesLen : t.copies.length = t.count)
    (refsLen : t.refs.length = t.count) (lt : k < t.count) :
    (t.value :: t.copies ++ t.refs.reverse)[2 * t.count - k]? = t.refs[k]? := by
  have hLe : (t.value :: t.copies).length ≤ (t.count + 1) + (t.count - 1 - k) := by
    simp only [List.length_cons, copiesLen]
    omega
  rw [show 2 * t.count - k = (t.count + 1) + (t.count - 1 - k) by omega,
    List.getElem?_append_right hLe]
  simp only [List.length_cons, copiesLen]
  rw [List.getElem?_reverse (by omega), refsLen]
  congr 1
  omega

/-! ## The window -/

private theorem Val.set_get_self :
    ∀ (v : Val) (sel : List Nat) (u : Val), v.get sel = some u → v.set sel u = some v
  | _, [], _, h => by
    cases h
    rfl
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
        rw [← lt.2]
        exact List.set_getElem_self lt.1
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
    split at found <;>
      first
      | omega
      | cases found
  have got : st.cells[st.cells.length - 1 - path.root]? = some cell := by
    simp only [State.cellAt] at found
    rwa [ite_eq_left lt] at found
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
    have hHead : xs.length + ys.length < ys.length + (x :: xs).length := by
      simp
      omega
    rw [free _ (by omega) hHead,
      frame_append_free embed xs ys
        (fun l lo hi =>
          free l lo
            (by
              simp
              omega))]
    rfl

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

/-- The callee body, transform, starting state, and outcome for `body_runs_with`. This is data. -/
private structure BodyRun where
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- the callee function -/
  g : Fn
  /-- the body transform applied before `tailValue` -/
  transform : Exp → Exp
  /-- the tail-valued transformed body -/
  body' : Exp
  /-- the starting state for the body -/
  st : State
  /-- the outcome of `g.body` -/
  out : Core.Outcome

/-- The transformed body with its tail `return`s made values runs as the body does, ending
normally where the body returned. -/
private theorem body_runs_with {b : BodyRun} (hTransform : TransformSound b.ctx b.transform b.g)
    (tail : tailValue (b.transform b.g.body) = some b.body')
    (ran : b.g.body.eval b.ctx b.st = some b.out)
    (vis : ∀ visit ∈ Borrow.NoAlias.visits b.ctx b.g.body b.st, passesArgs b.ctx.width visit) :
    Runs b.ctx b.body' b.st (unretOutcome b.out) := by
  obtain ⟨out', ran', same'⟩ := hTransform b.st b.out vis ran
  have tailRan : b.body'.eval b.ctx b.st = some (unretOutcome out') := by
    rw [tailValue_eval b.ctx (b.transform b.g.body) b.body' b.st tail, ran']
    rfl
  exact runs_of_same tailRan ⟨by simp only [unretOutcome, same'.1], same'.2⟩

private theorem pair_of_maps {α β : Type} {l : List (α × β)} {k : Nat} {p : α × β}
    (first : (l.map (·.1))[k]? = some p.1) (second : (l.map (·.2))[k]? = some p.2) :
    l[k]? = some p := by
  simp only [List.getElem?_map, Option.map_eq_some_iff] at first second
  obtain ⟨p1, h, hp1⟩ := first
  obtain ⟨p2, h', hp2⟩ := second
  rw [h] at h'
  cases h'
  rcases p with ⟨a, b⟩
  rcases p1 with ⟨a', b'⟩
  dsimp only at hp1 hp2
  subst hp1 hp2
  exact h

private theorem passes_ref {st : State} {ex : Bool} {target : Ty} {r t : Val}
    (h : Passes st (.ref ex target) r t) : ∃ path, r = .ref path := by
  cases r <;>
    first
    | exact ⟨_, rfl⟩
    | simp [Passes] at h

/-- Array path, start index, length, and backing elements for a passed slice argument. This is
data. -/
private structure SliceView where
  /-- the backing array path in the caller's store -/
  array : Path
  /-- the starting index in the array -/
  start : Nat
  /-- the slice length -/
  len : Nat
  /-- the backing array elements -/
  arr : List Val

/-- Decomposition of a passed slice argument `r` and target value `v` against `SliceView`. This is
proof-only evidence. -/
private structure SlicePassed (st : State) (r v : Val) (sv : SliceView) : Prop where
  /-- `r` is the slice described by `sv` -/
  isSlice : r = .slice sv.array sv.start sv.len
  /-- reading `sv.array` in `st` yields `sv.arr` -/
  getArr : st.get sv.array = some (.agg sv.arr)
  /-- `v` is the aggregate run of `sv.arr` -/
  isRun : v = .agg ((sv.arr.drop sv.start).take sv.len)

private theorem passes_slice {st : State} {ex : Bool} {t : Ty} {r v : Val}
    (h : Passes st (.slice ex t) r v) : ∃ sv, SlicePassed st r v sv := by
  cases r <;> simp [Passes] at h
  obtain ⟨arr, getA, eq⟩ := h
  exact ⟨⟨_, _, _, arr⟩, ⟨rfl, getA, eq⟩⟩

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
  passesK :
    ∀ (k : Nat) (ty : Ty) (r t : Val),
      tys[k]? = some ty → refs[k]? = some r → entry.targets[k]? = some t → Passes st ty r t
  /-- callee body is movable into the caller's store -/
  movable :
    Movable ctx g.body.callees
      (Borrow.NoAlias.visits ctx g.body
        ⟨entry.params.reverse ++ entry.targets.reverse, st.world, 0⟩)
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

/-- Data produced by laying out the callee frame inside the caller's store. This is data. -/
private structure LaidData where
  /-- the store embedding relating callee frame and caller store -/
  embed : Embed
  /-- the count of leading slice parameters split off, either 0 or 1 -/
  j0 : Nat
  /-- the caller state after writing back any leading slice -/
  st1 : State
  /-- the outcome of running the callee body in the caller's store -/
  outB' : Core.Outcome

/-- What a call's run gives its substitute once the arguments passed by reference before the
references are split off: `ld.j0` of them, a slice or none, which the window stands for. The body
runs in the caller's store as `ld.embed` moves it, the substitute binds the slice's argument as
the parameter, and the call writes the slice back first, to `ld.st1`, from which it writes back
the rest. This is proof-only evidence. -/
private structure Laid (S : CallSetup) (ld : LaidData) : Prop where
  /-- the cells below the frame are the arguments passed by reference and the caller's -/
  below : ld.embed.below = S.refs.reverse ++ S.st.cells
  /-- the frame's entry cells in the caller's store are the parameters and the copies -/
  frame :
    ld.embed.frame (S.entry.params.reverse ++ S.entry.targets.reverse) =
      (S.entry.params.map ld.embed.val).reverse ++ (List.zipWith copy S.tys S.entry.targets).reverse
  /-- the body runs in the caller's store -/
  runs :
    S.g.body.eval S.ctx
        ⟨ld.embed.frame (S.entry.params.reverse ++ S.entry.targets.reverse) ++ ld.embed.below,
          S.st.world, 0⟩ =
      some ld.outB'
  /-- and its outcome holds the callee's -/
  ran : ld.embed.Ran S.outB ld.outB'
  /-- every call visited in the embedded body run passes valid arguments -/
  visits :
    ∀
      visit ∈
        Borrow.NoAlias.visits S.ctx S.g.body
          ⟨ld.embed.frame (S.entry.params.reverse ++ S.entry.targets.reverse) ++ ld.embed.below,
            S.st.world, 0⟩,
      passesArgs S.ctx.width visit
  /-- the substitute binds the parameters as the callee's entry cells, moved -/
  args : EachParam (ArgAt S.ctx.width S.st.cells ld.embed S.refs) S.g.sig.params S.args S.passed 0
  /-- the arguments split off come first -/
  split : ld.j0 ≤ S.tys.length
  /-- the window is none of the targets after them -/
  free : ∀ level, ld.j0 ≤ level → ld.embed.at? level = none
  /-- the arguments after them are references -/
  isRef : ∀ ty ∈ S.tys.drop ld.j0, ∃ ex target, ty = .ref ex target
  /-- the substitute writes back after them -/
  writeBacks :
    ∀ count,
      writeBacks count S.tys 0 = writeBacks count (S.tys.drop ld.j0) ld.j0 ∧
        S.tys.any writesBack = (S.tys.drop ld.j0).any writesBack
  /-- the final values after them -/
  finalsAt : finalValues S.outB.state (S.tys.drop ld.j0) ld.j0 = some (S.finals.drop ld.j0)
  /-- the call writes them back from `ld.st1` -/
  written :
    ld.st1.writeBack (S.tys.drop ld.j0) (S.refs.drop ld.j0) (S.finals.drop ld.j0) = some S.st2
  /-- and the caller's store holds `ld.st1` below the frame after the body -/
  low : ld.outB'.state.cells = ld.embed.frame S.outB.state.cells ++ S.refs.reverse ++ ld.st1.cells

private theorem eachParam_argAt (S : CallSetup) (embed : Embed)
    (byRef :
      ∀ (k : Nat) (ty : Ty) (a : Atom) (v : Val),
        (refArgs S.g.sig.params S.passed)[k]? = some (ty, v) →
          ArgAt S.ctx.width S.st.cells embed S.refs ty a v k) :
    EachParam (ArgAt S.ctx.width S.st.cells embed S.refs) S.g.sig.params S.args S.passed 0 :=
  eachParam_of (any := S.st) S.g.sig.params S.args S.vals S.passed 0 S.found S.passedFound
    S.passedFree
    (fun _ty _a _v _j h v f => by
      simp only [ArgAt, h, Bool.false_eq_true, ↓reduceIte, v, f, and_self])
    fun k ty a v h => by simpa only [Nat.zero_add] using byRef k ty a v h

private theorem laid_of_allRef (S : CallSetup)
    (allRef : ∀ ty ∈ (refArgs S.g.sig.params S.vals).map (·.1), ∃ ex t, ty = .ref ex t) :
    ∃ ld, Laid S ld := by
  let small : State := ⟨S.entry.params.reverse ++ S.entry.targets.reverse, S.st.world, 0⟩
  rw [S.tysIs] at allRef
  let embed : Embed := ⟨S.refs.reverse ++ S.st.cells, none⟩
  have none' : ∀ level, embed.at? level = none := fun _ => rfl
  have fitsB :
    embed.Fits S.g.sig.params.length small
      ⟨embed.frame small.cells ++ embed.below, S.st.world, 0⟩ :=
    ⟨⟨⟨embed.below, rfl, rfl⟩, rfl, rfl⟩, fun v _ => okVal_none rfl v, fun w hw => by cases hw⟩
  obtain ⟨outB', runs, eo⟩ :=
    eval_embed S.ctx embed S.g.body _ small _ S.outB S.movable S.scope fitsB S.ranB
  obtain ⟨low, cells, lowIs⟩ := eo.ran.holds.cells
  simp only [Embed.Low] at lowIs
  refine
    ⟨⟨embed, 0, S.st, outB'⟩,
      ⟨rfl, ?_, runs, eo.ran, eo.visits, ?_, Nat.zero_le _, fun level _ => none' level, by
        simpa only [List.drop_zero] using allRef, fun _ => by simp only [List.drop_zero, and_self],
        by simpa only [List.drop_zero] using S.finalsAre, by
        simpa only [List.drop_zero] using S.writtenR, by rw [cells, lowIs, List.append_assoc]⟩⟩
  · have whole :=
      frame_append_free embed (S.entry.params.reverse ++ S.entry.targets.reverse) []
        (fun _ _ _ => rfl)
    simp only [List.append_nil, Embed.frame] at whole
    rw [whole, zipWith_copy_refs _ _ allRef (S.tysLen.trans S.targetsLen.symm), List.map_append,
      List.map_reverse, List.map_reverse, Embed.vals_free' S.targetsFree]
  · refine eachParam_argAt S embed fun k ty _ v h => ?_
    have tyAt : S.tys[k]? = some ty := by
      simp only [S.passedTys, List.getElem?_map, h, Option.map_some]
    obtain ⟨ex, target, rfl⟩ := allRef ty (List.mem_of_getElem? tyAt)
    exact none' _

/-- Unpacked leading-slice call data for `laid_of_slice_fits` and `laid_of_slice`. This is a mix of
data and proof. -/
private structure SliceSetup (S : CallSetup) where
  /-- the slice element type -/
  t0 : Ty
  /-- the remaining by-reference parameter types -/
  restTys : List Ty
  /-- the remaining by-reference argument values -/
  refsR : List Val
  /-- the remaining target cell values -/
  targetsR : List Val
  /-- the backing array path, start, length, and elements -/
  sv : SliceView
  /-- `S.tys` begins with the exclusive slice followed by `restTys` -/
  tysEq : S.tys = .slice true t0 :: restTys
  /-- all remaining by-reference types are references -/
  restRef : ∀ ty ∈ restTys, ∃ ex t, ty = .ref ex t
  /-- `S.refs` begins with the slice argument followed by `refsR` -/
  refsEq : S.refs = .slice sv.array sv.start sv.len :: refsR
  /-- `S.entry.targets` begins with the slice run followed by `targetsR` -/
  targetsEq : S.entry.targets = .agg ((sv.arr.drop sv.start).take sv.len) :: targetsR
  /-- reading `sv.array` in `S.st` yields `sv.arr` -/
  getA : S.st.get sv.array = some (.agg sv.arr)

/-- The window embedding constructed for a leading exclusive slice parameter. -/
private abbrev SliceSetup.embed {S : CallSetup} (ss : SliceSetup S) : Embed :=
  ⟨S.refs.reverse ++ S.st.cells,
    some ⟨0, ss.sv.array, ss.sv.start, ((ss.sv.arr.drop ss.sv.start).take ss.sv.len).length⟩⟩

/-- The `Embed.Fine` invariant on the callee's initial entry cells for a leading exclusive slice. -/
private theorem laid_of_slice_fine (S : CallSetup) (ss : SliceSetup S) :
    ss.embed.Fine ⟨S.entry.params.reverse ++ S.entry.targets.reverse, S.st.world, 0⟩ := by
  let E := (ss.sv.arr.drop ss.sv.start).take ss.sv.len
  have atw : ss.embed.at? 0 = some ⟨0, ss.sv.array, ss.sv.start, E.length⟩ := rfl
  have free' : ∀ level, 1 ≤ level → ss.embed.at? level = none := fun level le => by
    simp only [Embed.at?, Option.filter_some, beq_iff_eq]
    split <;>
      first
      | rfl
      | omega
  have refsAt :
    ∀ (k : Nat) (ty : Ty) (v : Val),
      (refArgs S.g.sig.params S.passed)[k]? = some (ty, v) →
        (k = 0 ∧ ty = .slice true ss.t0 ∧ v = .agg E) ∨
          (1 ≤ k ∧ ∃ ex target, ty = .ref ex target) :=
    fun k ty v h => by
    have tyAt : S.tys[k]? = some ty := by
      rw [S.passedTys, List.getElem?_map, h]
      rfl
    have vAt : S.entry.targets[k]? = some v := by
      rw [S.targetsAre, List.getElem?_map, h]
      rfl
    cases k with
    | zero =>
      simp only [ss.tysEq, List.getElem?_cons_zero, Option.some.injEq] at tyAt
      simp only [ss.targetsEq, List.getElem?_cons_zero, Option.some.injEq] at vAt
      exact .inl ⟨rfl, tyAt.symm, vAt.symm⟩
    | succ k =>
      simp only [ss.tysEq, List.getElem?_cons_succ] at tyAt
      exact .inr ⟨Nat.succ_le_succ (Nat.zero_le k), ss.restRef ty (List.mem_of_getElem? tyAt)⟩
  intro v member
  simp only [List.mem_append, List.mem_reverse] at member
  rcases member with member | member
  · refine
      params_fine (embed := ss.embed) S.g.sig.params S.args S.passed 0 S.entry ?_ S.entryFound v
        member
    refine
      eachParam_of (any := S.st) S.g.sig.params S.args S.vals S.passed 0 S.found S.passedFound
        S.passedFree
        (fun _ty _a _v _j h _ f => by simp only [ParamOk, h, Bool.false_eq_true, ↓reduceIte, f])
        fun k ty _ v h => ?_
    rcases refsAt k ty v h with ⟨rfl, rfl, rfl⟩ | ⟨le, ex, target, rfl⟩
    · intro elems same
      cases same
      simp only [Embed.okVal, atw, decide_eq_true_eq, Nat.zero_add, Nat.le_refl]
    · exact free' _ (by omega)
  · exact Embed.okVal_free ss.embed v (S.targetsFree v member)

private theorem laid_of_slice_fits (S : CallSetup) (ss : SliceSetup S) :
    ss.embed.Fits S.g.sig.params.length
      ⟨S.entry.params.reverse ++ S.entry.targets.reverse, S.st.world, 0⟩
      ⟨ss.embed.frame (S.entry.params.reverse ++ S.entry.targets.reverse) ++ ss.embed.below,
        S.st.world, 0⟩ := by
  let E := (ss.sv.arr.drop ss.sv.start).take ss.sv.len
  have freeE : refFree (.agg E) = true :=
    S.targetsFree _
      (by
        rw [ss.targetsEq]
        exact .head _)
  have valE : E.map ss.embed.val = E := by
    simpa only [Embed.val, Embed.vals_eq, Val.agg.injEq] using Embed.val_free ss.embed _ freeE
  have getBelow : State.get ⟨ss.embed.below, [], 0⟩ ss.sv.array = some (.agg ss.sv.arr) :=
    get_above (st := S.st) (above := S.refs.reverse) rfl ss.getA
  refine ⟨⟨⟨ss.embed.below, rfl, ?_⟩, rfl, rfl⟩, laid_of_slice_fine S ss, ?_⟩
  · refine ⟨E, ss.sv.arr, ⟨?_, rfl, getBelow, ?_, ?_⟩⟩
    · simp only [ss.targetsEq, List.reverse_cons, ← List.append_assoc]
      exact cellAt_last
    · show E.length = 0 ∨ ss.sv.start + E.length ≤ ss.sv.arr.length
      simp only [E, List.length_take, List.length_drop]
      omega
    · rw [valE, take_drop_self]
      exact State.set_get_self getBelow
  · intro w' hw
    cases hw
    simp only [List.length_append, List.length_reverse, S.paramsLen, S.targetsLen]
    have : 0 < S.count := by
      rw [← S.tysLen, ss.tysEq]
      exact Nat.zero_lt_succ _
    omega

private theorem cons_of_len_eq_succ {α : Type} {xs : List α} {n : Nat} (h : xs.length = n + 1) :
    ∃ a rest, xs = a :: rest :=
  match xs, h with
  | a :: rest, _ => ⟨a, rest, rfl⟩

/-- Entry frame layout and parameter binding obligations for `laid_of_slice`. -/
private theorem laid_of_slice_frame (S : CallSetup) (ss : SliceSetup S)
    (lenEq : ((ss.sv.arr.drop ss.sv.start).take ss.sv.len).length = ss.sv.len) :
    ss.embed.frame (S.entry.params.reverse ++ S.entry.targets.reverse) =
        (S.entry.params.map ss.embed.val).reverse ++
          (List.zipWith copy S.tys S.entry.targets).reverse ∧
      EachParam (ArgAt S.ctx.width S.st.cells ss.embed S.refs) S.g.sig.params S.args S.passed
        0 := by
  have atw :
    ss.embed.at? 0 =
      some ⟨0, ss.sv.array, ss.sv.start, ((ss.sv.arr.drop ss.sv.start).take ss.sv.len).length⟩ :=
    rfl
  have free' : ∀ level, 1 ≤ level → ss.embed.at? level = none := fun level le => by
    simp only [Embed.at?, Option.filter_some, beq_iff_eq]
    split <;>
      first
      | rfl
      | omega
  constructor
  · rw [ss.targetsEq, ss.tysEq, List.reverse_cons, ← List.append_assoc,
      frame_append_free ss.embed _ _
        (fun level lo _ => free' level (by simpa only [List.length_singleton] using lo))]
    simp only [List.zipWith, copy, isSlice, ↓reduceIte, List.reverse_cons, Embed.frame,
      List.length_nil, atw, Option.isSome_some, List.map_append, List.map_reverse,
      List.append_assoc, List.append_cancel_left_eq]
    rw [zipWith_copy_refs _ _ ss.restRef
        (by
          have := S.tysLen.trans S.targetsLen.symm
          simp only [ss.tysEq, ss.targetsEq, List.length_cons, Nat.succ.injEq] at this
          exact this),
      Embed.vals_free' fun v member =>
        S.targetsFree v (by simp only [ss.targetsEq, List.mem_cons, member, or_true])]
  · refine eachParam_argAt S ss.embed fun k ty _ v h => ?_
    cases k with
    | zero =>
      have tyAt : S.tys[0]? = some ty := by
        simp only [S.passedTys, List.getElem?_map, h, Option.map_some]
      have vAt : S.entry.targets[0]? = some v := by
        simp only [S.targetsAre, List.getElem?_map, h, Option.map_some]
      simp only [ss.tysEq, ss.targetsEq, List.getElem?_cons_zero, Option.some.injEq] at tyAt vAt
      subst tyAt vAt
      intro elems same
      cases same
      simp only [ss.refsEq, List.getElem?_cons_zero, Embed.val, Embed.path, Embed.offset, atw,
        Embed.shiftSel, List.append_nil, Nat.add_zero, Option.some.injEq, Val.slice.injEq, true_and]
      exact lenEq.symm
    | succ
      k =>
      have tyAt : S.tys[k + 1]? = some ty := by
        simp only [S.passedTys, List.getElem?_map, h, Option.map_some]
      simp only [ss.tysEq, List.getElem?_cons_succ] at tyAt
      obtain ⟨ex, target, rfl⟩ := ss.restRef ty (List.mem_of_getElem? tyAt)
      exact free' _ (by omega)

/-- Outcome of peeling off the leading slice write-back from `S.finalsAre` and `S.writtenR`. This
is proof-only evidence. -/
private structure SliceSplit (S : CallSetup) (ss : SliceSetup S) (low : List Val) (st1 : State) :
    Prop where
  /-- the slice run length equals `ss.sv.len` -/
  lenRun : ((ss.sv.arr.drop ss.sv.start).take ss.sv.len).length = ss.sv.len
  /-- the remaining final values start at level 1 -/
  finalsAt : finalValues S.outB.state (S.tys.drop 1) 1 = some (S.finals.drop 1)
  /-- the remaining write-back runs from `st1` -/
  written : st1.writeBack (S.tys.drop 1) (S.refs.drop 1) (S.finals.drop 1) = some S.st2
  /-- `low` splits into `S.refs.reverse` and `st1.cells` -/
  lowEq : low = S.refs.reverse ++ st1.cells

/-- A post-body `LowWindow` witness splits off the leading slice write-back. -/
private theorem laid_of_slice_split (S : CallSetup) (ss : SliceSetup S) {low : List Val}
    (lowIs : ss.embed.Low S.outB.state low) : ∃ st1, SliceSplit S ss low st1 := by
  have getBelow : State.get ⟨ss.embed.below, [], 0⟩ ss.sv.array = some (.agg ss.sv.arr) :=
    get_above (st := S.st) (above := S.refs.reverse) rfl ss.getA
  obtain ⟨E', arr', lw⟩ := lowIs
  have getBelow' := lw.got
  rw [getBelow, Option.some.injEq, Val.agg.injEq] at getBelow'
  subst getBelow'
  have finalsAre := S.finalsAre
  have writtenR := S.writtenR
  rw [ss.tysEq] at finalsAre writtenR
  simp only [finalValues, Ty.isByRef, Ty.isExclusive, ↓reduceIte,
    show S.outB.state.cellAt 0 = some (.agg E') from lw.cell] at finalsAre
  cases restFinals : finalValues S.outB.state ss.restTys 1 with
  | none => simp [restFinals] at finalsAre
  | some restF =>
    simp only [restFinals, Option.some.injEq] at finalsAre
    have hfin : S.finals = .agg E' :: restF := finalsAre.symm
    rw [hfin, ss.refsEq] at writtenR
    simp only [State.writeBack, Ty.isExclusive, ↓reduceIte] at writtenR
    cases wrote : S.st.writeArg (.slice ss.sv.array ss.sv.start ss.sv.len) (.agg E') <;>
      simp only [wrote, reduceCtorEq] at writtenR
    rename_i st1
    simp only [State.writeArg, ss.getA] at wrote
    have lenN : E'.length = ss.sv.len := by
      by_cases h : E'.length = ss.sv.len
      · exact h
      · rw [ite_eq_right h] at wrote
        cases wrote
    rw [ite_eq_left lenN] at wrote
    have valE' : E'.map ss.embed.val = E' := by
      simpa only [Embed.val, Embed.vals_eq, Val.agg.injEq] using
        Embed.val_free ss.embed _ (S.back.2 (.agg E') (by simp only [hfin, List.mem_cons, true_or]))
    have lenRun : ((ss.sv.arr.drop ss.sv.start).take ss.sv.len).length = ss.sv.len :=
      lw.len.symm.trans lenN
    have lowEq : low = S.refs.reverse ++ st1.cells := by
      have above := set_above (s := ⟨ss.embed.below, [], 0⟩) (above := S.refs.reverse) rfl wrote
      have setLow := lw.set
      rw [valE', lenRun] at setLow
      rw [setLow, Option.some.injEq] at above
      exact congrArg State.cells above
    exact
      ⟨st1,
        ⟨lenRun, by
          simpa only [ss.tysEq, hfin, List.drop_succ_cons, List.drop_zero] using restFinals, by
          simpa only [ss.tysEq, ss.refsEq, hfin, List.drop_succ_cons, List.drop_zero] using
            writtenR,
          lowEq⟩⟩

/-- A `SliceSetup` produces a `Laid` witness via `eval_embed` and slice write-back splitting. -/
private theorem laid_of_slice_setup (S : CallSetup) (ss : SliceSetup S) : ∃ ld, Laid S ld := by
  let small : State := ⟨S.entry.params.reverse ++ S.entry.targets.reverse, S.st.world, 0⟩
  have free' : ∀ level, 1 ≤ level → ss.embed.at? level = none := fun level le => by
    simp only [Embed.at?, Option.filter_some, beq_iff_eq]
    split <;>
      first
      | rfl
      | omega
  obtain ⟨outB', runs, eo⟩ :=
    eval_embed S.ctx ss.embed S.g.body _ small _ S.outB S.movable S.scope (laid_of_slice_fits S ss)
      S.ranB
  obtain ⟨low, cells, lowIs⟩ := eo.ran.holds.cells
  obtain ⟨st1, sp⟩ := laid_of_slice_split S ss lowIs
  obtain ⟨hFrame, hArgs⟩ := laid_of_slice_frame S ss sp.lenRun
  exact
    ⟨⟨ss.embed, 1, st1, outB'⟩,
      ⟨rfl, hFrame, runs, eo.ran, eo.visits, hArgs, by
        simpa only [ss.tysEq, List.length_cons] using
          Nat.succ_le_succ (Nat.zero_le ss.restTys.length),
        free', by simpa only [ss.tysEq, List.drop_succ_cons, List.drop_zero] using ss.restRef,
        fun _ => by
        simp only [ss.tysEq, writeBacks, writesBack, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
          List.drop_succ_cons, List.drop_zero, List.any_cons, Bool.false_or, and_self],
        sp.finalsAt, sp.written, by simpa only [sp.lowEq, List.append_assoc] using cells⟩⟩

private theorem laid_of_slice (S : CallSetup) {t0 : Ty} {restTys : List Ty}
    (tysEq : (refArgs S.g.sig.params S.vals).map (·.1) = .slice true t0 :: restTys)
    (restRef : ∀ ty ∈ restTys, ∃ ex t, ty = .ref ex t) : ∃ ld, Laid S ld := by
  rw [S.tysIs] at tysEq
  obtain ⟨sv0, refsR, refsEq⟩ :=
    cons_of_len_eq_succ (n := restTys.length)
      (S.refsLen.trans (S.tysLen.symm.trans (by simp [tysEq])))
  obtain ⟨T0, targetsR, targetsEq⟩ :=
    cons_of_len_eq_succ (n := restTys.length)
      (S.targetsLen.trans (S.tysLen.symm.trans (by simp [tysEq])))
  obtain ⟨sv, hSlice⟩ :=
    passes_slice
      (S.passesK 0 (.slice true t0) sv0 T0 (by simp only [tysEq, List.getElem?_cons_zero])
        (by simp only [refsEq, List.getElem?_cons_zero])
        (by simp only [targetsEq, List.getElem?_cons_zero]))
  have hRefEq := hSlice.isSlice
  have hRunEq := hSlice.isRun
  subst hRefEq hRunEq
  exact
    laid_of_slice_setup S
      ⟨t0, restTys, refsR, targetsR, sv, tysEq, restRef, refsEq, targetsEq, hSlice.getArr⟩

/-- Post-body write-back run and mid-state equivalence for `runs_of_laid`. This is proof-only
evidence. -/
private structure LaidPost (S : CallSetup) (ld : LaidData) : Prop where
  /-- the mid state's outcome matches `popN` of the embedded body outcome -/
  midSame :
    (Outcome.value S.result
          { S.st with
            cells :=
              (ld.embed.frame S.outB.state.cells).drop S.g.sig.params.length ++ S.refs.reverse ++
                ld.st1.cells
            world := S.outB.state.world }).Same
      (popN S.g.sig.params.length (unretOutcome ld.outB'))
  /-- the write-back sequence runs from the mid state with `S.result` pushed -/
  writeRun :
    let top :=
      S.result :: (ld.embed.frame S.outB.state.cells).drop S.g.sig.params.length ++ S.refs.reverse
    let mid : State :=
      { S.st with
        cells :=
          (ld.embed.frame S.outB.state.cells).drop S.g.sig.params.length ++ S.refs.reverse ++
            ld.st1.cells
        world := S.outB.state.world }
    Runs S.ctx (writeBacks S.count (S.tys.drop ld.j0) ld.j0) (mid.push S.result)
      (.value S.result { mid.push S.result with cells := top ++ S.st2.cells })

/-- The post-body write-back runs from the mid state with `S.result` pushed. -/
private theorem runs_of_laid_writeBack (S : CallSetup) {ld : LaidData} (laid : Laid S ld) :
    let top :=
      S.result :: (ld.embed.frame S.outB.state.cells).drop S.g.sig.params.length ++ S.refs.reverse
    let mid : State :=
      { S.st with
        cells :=
          (ld.embed.frame S.outB.state.cells).drop S.g.sig.params.length ++ S.refs.reverse ++
            ld.st1.cells
        world := S.outB.state.world }
    Runs S.ctx (writeBacks S.count (S.tys.drop ld.j0) ld.j0) (mid.push S.result)
      (.value S.result { mid.push S.result with cells := top ++ S.st2.cells }) := by
  have frameLen : (ld.embed.frame S.outB.state.cells).length = S.g.sig.params.length + S.count := by
    simp only [Embed.frame_length, S.outLen]
  let mid : State :=
    { S.st with
      cells :=
        (ld.embed.frame S.outB.state.cells).drop S.g.sig.params.length ++ S.refs.reverse ++
          ld.st1.cells
      world := S.outB.state.world }
  let top : List Val :=
    S.result :: (ld.embed.frame S.outB.state.cells).drop S.g.sig.params.length ++ S.refs.reverse
  have topLen : top.length = 2 * S.count + 1 := by
    simp only [top, List.cons_append, List.length_cons, List.length_append, List.length_drop,
      frameLen, List.length_reverse, S.refsLen]
    omega
  have finalsAt :
    finalValues ⟨top.take (S.count + 1), [], 0⟩ (S.tys.drop ld.j0) ld.j0 =
      some (S.finals.drop ld.j0) := by
    have mapped :=
      finalValues_map (a := S.outB.state) (b := ⟨top.take (S.count + 1), [], 0⟩) (f := ld.embed.val)
        (S.tys.drop ld.j0) ld.j0 (S.finals.drop ld.j0)
        (fun ty m =>
          match laid.isRef ty m with
          | ⟨_, _, h⟩ => by simp only [h, Ty.isByRef])
        (fun level low high =>
          cellAt_top
            ⟨ld.embed, S.outB.state, S.result, S.refs.reverse, S.g.sig.params.length, S.count⟩
            S.outLen
            (by
              simp only [List.length_drop, S.tysLen] at high
              dsimp only
              omega)
            (laid.free level low))
        laid.finalsAt
    rwa [Embed.vals_free' fun v m => S.back.2 v (List.mem_of_mem_drop m)] at mapped
  have refsAt :
    ∀ (k : Nat) (r : Val),
      (S.refs.drop ld.j0)[k]? = some r →
        (∃ path, r = .ref path) ∧ top[2 * S.count - (ld.j0 + k)]? = some r := by
    intro k r at'
    rw [List.getElem?_drop] at at'
    have lt : ld.j0 + k < S.count := by
      simpa only [S.refsLen] using (List.getElem?_eq_some_iff.mp at').1
    refine
      ⟨?_, by
        rw [getElem_top
            ⟨S.result, (ld.embed.frame S.outB.state.cells).drop S.g.sig.params.length, S.refs,
              S.count⟩
            (by simp only [List.length_drop, frameLen, Nat.add_sub_cancel_left]) S.refsLen lt,
          at']⟩
    have tyAt :=
      List.getElem?_eq_getElem (l := S.tys) (i := ld.j0 + k) (by simpa only [S.tysLen] using lt)
    have tAt :=
      List.getElem?_eq_getElem (l := S.entry.targets) (i := ld.j0 + k)
        (by simpa only [S.targetsLen] using lt)
    obtain ⟨ex, target, eq⟩ := laid.isRef _ (List.mem_of_getElem? (by rwa [List.getElem?_drop]))
    rw [eq] at tyAt
    exact passes_ref (S.passesK (ld.j0 + k) (.ref ex target) r _ tyAt at' tAt)
  exact
    writeBacks_runs (ctx := S.ctx) (count := S.count) (top := top) (v := S.result) rfl
      (S.tys.drop ld.j0) (S.refs.drop ld.j0) (S.finals.drop ld.j0) ld.j0 ld.st1 S.st2
      (mid.push S.result)
      ⟨topLen, by
        have := laid.split
        simp only [List.length_drop, S.tysLen] at this ⊢
        omega, laid.isRef, refsAt⟩
      finalsAt laid.written
      (by simp only [mid, State.push, top, List.cons_append, List.append_assoc])

private theorem runs_of_laid_post (S : CallSetup) {ld : LaidData} (laid : Laid S ld) :
    LaidPost S ld := by
  refine
    ⟨⟨?_, ?_, by
        simpa only [popN_world, unretOutcome, Outcome.value] using laid.ran.holds.world.symm⟩,
      runs_of_laid_writeBack S laid⟩
  · rw [popN_signal]
    have hasResult := S.hasResult
    simp only [unretOutcome, laid.ran.signal]
    cases hsig : S.outB.signal <;>
      simp only [hsig, Signal.result, reduceCtorEq, Option.some.injEq] at hasResult <;>
      subst hasResult <;>
      simp only [Embed.signal, unretSignal, Embed.val_free ld.embed _ S.back.1, Outcome.value]
  · rw [popN_cells]
    simp only [unretOutcome, laid.low, List.append_assoc]
    rw [List.drop_append_of_le_length
        (by
          simpa only [Embed.frame_length, S.outLen] using
            Nat.le_add_right S.g.sig.params.length S.count)]
    simp only [Outcome.value]

/-- The parameter-binding block followed by the transformed body runs to `popN` of `unretOutcome ld.outB'`. -/
private theorem runs_of_laid_params (S : CallSetup)
    (hTransform : TransformSound S.ctx S.transform S.g) {ld : LaidData} (laid : Laid S ld) :
    Runs S.ctx (bindParams S.body' S.count S.g.sig.params S.args 0 0)
      { S.st with cells := (List.zipWith copy S.tys S.entry.targets).reverse ++ ld.embed.below }
      (popN S.g.sig.params.length (unretOutcome ld.outB')) :=
  bindParams_runs ⟨S.ctx, S.body', unretOutcome ld.outB', S.count, S.st.cells, ld.embed, S.refs⟩
    S.g.sig.params S.args S.passed 0 0 S.entry
    { S.st with cells := (List.zipWith copy S.tys S.entry.targets).reverse ++ ld.embed.below }
    laid.args S.entryFound (by rw [S.targetsLen, Nat.zero_add])
    (by
      rw [laid.below, Nat.add_zero,
        List.drop_left'
          (by
            simp only [List.length_reverse, List.length_zipWith, S.tysLen, S.targetsLen,
              Nat.min_self])])
    S.refsLen
    (by
      simp only [laid.below, List.length_append, List.length_reverse, List.length_zipWith, S.tysLen,
        S.targetsLen, S.refsLen, Nat.min_self]
      omega)
    ((body_runs_with (b := ⟨S.ctx, S.g, S.transform, S.body', _, ld.outB'⟩) hTransform S.tail
          laid.runs laid.visits).congr
      ⟨by simp only [laid.frame, List.append_assoc], rfl⟩)

private theorem runs_of_laid (S : CallSetup) (hTransform : TransformSound S.ctx S.transform S.g)
    {ld : LaidData} (laid : Laid S ld) :
    Runs S.ctx
      (bindRefs
        (bindCopies
          (if S.tys.any writesBack then
            .letIn S.g.sig.result (bindParams S.body' S.count S.g.sig.params S.args 0 0)
              (writeBacks S.count S.tys 0)
          else bindParams S.body' S.count S.g.sig.params S.args 0 0)
          S.count S.tys)
        (refArgs S.g.sig.params S.args) 0)
      S.st
      (.value S.result
        { S.st with
          cells := S.st2.cells, world := S.outB.state.world }) := by
  have paramsRun := runs_of_laid_params S hTransform laid
  have post := runs_of_laid_post S laid
  let mid : State :=
    { S.st with
      cells :=
        (ld.embed.frame S.outB.state.cells).drop S.g.sig.params.length ++ S.refs.reverse ++
          ld.st1.cells
      world := S.outB.state.world }
  let top : List Val :=
    S.result :: (ld.embed.frame S.outB.state.cells).drop S.g.sig.params.length ++ S.refs.reverse
  let after : Core.Outcome :=
    (Outcome.value S.result { mid.push S.result with cells := top ++ S.st2.cells }).pop
  have innerRun :
    Runs S.ctx
      (if S.tys.any writesBack then
        .letIn S.g.sig.result (bindParams S.body' S.count S.g.sig.params S.args 0 0)
          (writeBacks S.count S.tys 0)
      else bindParams S.body' S.count S.g.sig.params S.args 0 0)
      { S.st with cells := (List.zipWith copy S.tys S.entry.targets).reverse ++ ld.embed.below }
      after := by
    have run :=
      runs_letIn (ty := S.g.sig.result) (r :=
        ⟨{ S.st with cells := (List.zipWith copy S.tys S.entry.targets).reverse ++ ld.embed.below },
          S.result, mid, .value S.result { mid.push S.result with cells := top ++ S.st2.cells }⟩)
        (paramsRun.same post.midSame) post.writeRun
    rw [(laid.writeBacks S.count).1, (laid.writeBacks S.count).2]
    split
    · exact run
    · rename_i shared
      rw [writeBacks_shared _ _ (by simpa only [Bool.not_eq_true] using shared)] at run
      exact runs_of_letIn_var run
  have copiesRun :=
    bindCopies_runs (count := S.count) (base := S.st) S.tys S.refs S.entry.targets [] []
      { S.st with cells := S.refs.reverse ++ S.st.cells } (by rw [S.tysLen, S.refsLen])
      (by rw [S.targetsLen, S.refsLen]) S.passesK
      (by simp only [List.length_nil, Nat.zero_add, S.refsLen])
      (by simp only [List.nil_append, List.append_nil])
      (innerRun.congr ⟨by simp only [laid.below], rfl⟩)
  have refsRun :=
    bindRefs_runs (refArgs S.g.sig.params S.args) 0 S.refs S.st
      (by simpa only [List.drop_zero] using S.argsR) (copiesRun.congr ⟨rfl, rfl⟩)
  refine refsRun.same ?_
  rw [S.countEq, S.tysLen]
  refine
    ⟨by simp only [popN_signal, after, Outcome.pop, Outcome.value], ?_, by
      simp only [popN_world, after, Outcome.pop, State.pop, Outcome.value, mid, State.push]⟩
  simp only [popN_cells, after, Outcome.pop, State.pop, Outcome.value, top, List.cons_append,
    List.tail_cons, List.drop_drop]
  exact
    (List.drop_left'
        (by
          simp only [List.length_append, List.length_drop, Embed.frame_length, S.outLen,
            List.length_reverse, S.refsLen]
          omega)).symm

/-- Raw unpacked facts from evaluating a call and the callee's `Fn.meaning`, used to construct
`CallSetup`. This is a mix of data and proof. -/
private structure RawCall where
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
  /-- callable signatures in the module -/
  callable : List (String × Sig)
  /-- tail-valued transformed body -/
  body' : Exp
  /-- callee is checked in `ctx.env` -/
  checked : Inline.checked ctx.width callable g
  /-- `g` and its callees are ref-free -/
  free : ∀ sym ∈ g.name :: g.body.callees, RefFree (ctx.env sym)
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

/-- The `CallSetup` assembled from unpacked call evaluation facts. -/
private abbrev RawCall.toSetup (r : RawCall) : CallSetup :=
  let evalR := refArgs_eval r.g.sig.params r.args r.vals r.found
  let entT := entryCells_targets r.g.sig.params r.passed 0 r.entry r.entryFound
  let valsLen := passArgs_length r.passedFound
  let passedTys := (refArgs_passed r.g.sig.params r.vals r.passed r.passedFound).1
  let tys := (refArgs r.g.sig.params r.vals).map (·.1)
  let refs := (refArgs r.g.sig.params r.vals).map (·.2)
  let count := (refArgs r.g.sig.params r.vals).length
  let targetsLen : r.entry.targets.length = count := by
    rw [entT.1, List.length_map, ← List.length_map (f := (·.1)), ← passedTys, List.length_map]
  { ctx := r.ctx, st := r.st, g := r.g, transform := r.transform, args := r.args, vals := r.vals,
    passed := r.passed, tys, refs, entry := r.entry, outB := r.outB, finals := r.finals,
    st2 := r.st2, count, result := r.result, body' := r.body', tail := r.tail, scope := r.scope,
    found := r.found, passedFound := r.passedFound, passedFree := r.passedFree, back := r.back,
    entryFound := r.entryFound, ranB := r.ranB, hasResult := r.hasResult, targetsAre := entT.1,
    paramsLen := entT.2, tysIs := rfl, passedTys, tysLen := by simp [tys, count],
    refsLen := by simp [refs, count], targetsLen,
    targetsFree := fun v member => by
      rw [entT.1, List.mem_map] at member
      obtain ⟨pair, member, rfl⟩ := member
      exact
        r.passedFree pair.2
          (List.mem_of_getElem?
            (refArgs_getElem r.g.sig.params r.passed _ pair.1 pair.2
                (List.getElem?_of_mem member).choose_spec).choose_spec.2),
    passesK := fun k ty rVal tVal tyAt rAt tAt =>
      refArgs_passes (ca := ⟨r.ctx.width, r.st, r.g.sig, r.args, r.vals, r.passed⟩)
        ⟨r.found, r.passes, r.passedFound⟩ (a := ⟨k, ty, rVal, tVal⟩)
        (pair_of_maps (p := (ty, rVal)) tyAt rAt)
        (pair_of_maps (p := (ty, tVal)) (by rwa [← passedTys]) (by rwa [entT.1] at tAt)),
    movable :=
      ⟨fun sym member => r.free sym (.tail _ member), fun visit member =>
        fnVisits_pass (world := r.st.world)
          ⟨r.checked.1, r.checked.2, r.passedFree, fun sym m => r.free sym (.tail _ m)⟩ visit
          (by simpa only [Borrow.NoAlias.fnVisits, r.entryFound] using member)⟩,
    outLen := by
      simpa only [List.length_append, List.length_reverse, entT.2, targetsLen] using
        Exp.eval_length r.ctx r.g.body _ _ r.ranB,
    finalsAre := by
      simpa only [tys,
        ← finalValues_refArgs r.outB.state r.g.sig.params r.vals 0 valsLen.symm] using r.hasFinals,
    writtenR := by
      simpa only [tys, refs,
        ← writeBack_refArgs r.st r.g.sig.params r.vals r.finals valsLen.symm] using r.written,
    argsR := by simpa only [List.map_map] using evalR.1,
    countEq := by simpa only [List.length_map] using congrArg List.length evalR.2 }

/-- **A substitute runs as the call it replaces.** The substitute binds the arguments passed by
reference, the copies of the references' targets and the parameters, which lays out the callee's
entry cells above the arguments, with a slice's target cell the window onto the caller's array,
so the callee's body runs as in the call by `eval_embed`. Its value and final values hold no
reference, so they do not move. The body writes a slice's elements in place, as the call writes
them back first, and the write-back assigns the other final values, which the copies hold,
through the references as the call writes them back. -/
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
  let raw : RawCall :=
    ⟨ctx, st, g, transform, args, vals, passed, entry, outB, result, finals, st2, callable, body',
      checked, free, passes, tail, scope, found, passedFound, passedFree, back, entryFound, ranB,
      hasResult, hasFinals, written⟩
  let S : CallSetup := raw.toSetup
  have sameTys := (refArgs_eval g.sig.params args vals found).2
  have countEq : (refArgs g.sig.params args).length = S.count := S.countEq
  rw [sameTys, countEq]
  rcases refusal_shape false g.sig.params vals shapeOk with allRef | ⟨_, t0, hRest⟩
  · obtain ⟨ld, laid⟩ := laid_of_allRef S allRef
    exact (runs_of_laid S hTransform laid).same ⟨rfl, rfl, rfl⟩ st (State.Same.refl st)
  · obtain ⟨restTys, tysEq, restRef⟩ := hRest
    obtain ⟨ld, laid⟩ := laid_of_slice S tysEq restRef
    exact (runs_of_laid S hTransform laid).same ⟨rfl, rfl, rfl⟩ st (State.Same.refl st)

/-- **The inliner keeps the meaning of a function**, by `statement_of_call`. -/
public theorem statement : Statement :=
  statement_of_call call_statement

end Millipede.Inline
