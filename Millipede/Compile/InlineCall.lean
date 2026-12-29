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
private theorem runs_letIn {ctx : Ctx} {ty : Ty} {bound body : Exp} {mid : RunMid}
    (first : Runs ctx bound mid.start (.value mid.val mid.mid))
    (second : Runs ctx body (mid.mid.push mid.val) mid.out) :
    Runs ctx (.letIn ty bound body) mid.start mid.out.pop := by
  intro st' same
  obtain ⟨o, ran, sameF⟩ := first st'.tick same
  rcases o with ⟨signal, s⟩
  obtain ⟨signalIs, sameS⟩ := sameF
  cases signalIs
  obtain ⟨o', ran', sameO⟩ := second (s.push mid.val) (samePush sameS mid.val)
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

/-- Decomposed witness for `List.mapM` succeeding on a cons list. This is proof-only evidence. -/
private structure MapMCons {α β : Type} (f : α → Option β) (a : α) (as : List α) (vs : List β)
    (v : β) (rest : List β) : Prop where
  /-- evaluating the head produces `v` -/
  head : f a = some v
  /-- mapping over the tail produces `rest` -/
  tail : as.mapM f = some rest
  /-- `vs` is `v :: rest` -/
  eq : vs = v :: rest

/-- A `List.mapM` on a cons list succeeds only when both the head and tail succeed. -/
private theorem mapM_cons_inv {α β : Type} {f : α → Option β} {a : α} {as : List α} {vs : List β}
    (h : (a :: as).mapM f = some vs) : ∃ v rest, MapMCons f a as vs v rest := by
  simp only [List.mapM_cons] at h
  cases ha : f a <;>
    simp only [ha, Option.bind_eq_bind, Option.bind_none, Option.bind_some, reduceCtorEq] at h
  cases has : as.mapM f <;>
    simp only [has, Option.bind_none, Option.bind_some, Option.pure_def, Option.some.injEq,
      reduceCtorEq] at h
  exact ⟨_, _, ha, has, h.symm⟩

/-- Decomposed fields of a `Val.slice` value. This is data. -/
private structure SliceParts where
  /-- the backing array path -/
  array : Path
  /-- the starting index -/
  start : Nat
  /-- the slice length -/
  len : Nat

/-- Converting an existential slice-value proof into a `SliceParts` witness. -/
private theorem sliceParts_of_exists {v : Val} (h : ∃ array start len, v = .slice array start len) :
    ∃ parts : SliceParts, v = .slice parts.array parts.start parts.len := by
  cases v with
  | slice array start len => exact ⟨⟨array, start, len⟩, rfl⟩
  | _ =>
    exfalso
    cases h with
    | intro _ h =>
      cases h with
      | intro _ h =>
        cases h with
        | intro _ h => cases h

/-- A by-reference argument whose shape matches its parameter type satisfies `Passes`. -/
private theorem passes_of {st : State} {ty : Ty} {r t : Val} (byRef : ty.isByRef = true)
    (pass : st.passArg ty r = some t) (shapes : ArgShapes ty r) : Passes st ty r t := by
  cases ty with
  | ref ex target =>
    obtain ⟨path, rfl⟩ := shapes.refs ex target rfl
    exact pass
  | slice ex
    target =>
    obtain ⟨parts, rfl⟩ := sliceParts_of_exists (shapes.slices ex target rfl)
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
    obtain ⟨v, vs', inv⟩ := mapM_cons_inv h
    rw [inv.eq]
    have later := refArgs_eval tys as vs' inv.tail
    simp only [refArgs]
    split <;> simp [inv.head, later.1, later.2]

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
private structure EntryRefInv (step : EntryStep) (entry : EntryCells) (p : Val)
    (later : EntryCells) : Prop where
  /-- the tail parameter list produces `later` starting at `step.next + 1` -/
  found : entryCells step.tys step.vals (step.next + 1) = some later
  /-- `entry` prepends `p` and `step.val` to `later` -/
  eq : entry = ⟨p :: later.params, step.val :: later.targets⟩
  /-- a reference parameter binds a reference to target cell `step.next` -/
  isRef : ∀ ex target, step.ty = .ref ex target → p = .ref ⟨step.next, []⟩
  /-- a slice parameter binds an aggregate target and a whole-cell slice of `step.next` -/
  isSlice :
    ∀ ex target,
      step.ty = .slice ex target →
        ∃ elems, step.val = .agg elems ∧ p = .slice ⟨step.next, []⟩ 0 elems.length

/-- Evaluating `entryCells` on a by-reference head parameter decomposes into a recursive tail
and the expected parameter binding shape. -/
private theorem entryCells_ref_inv {step : EntryStep} {entry : EntryCells}
    (isRef : step.ty.isByRef = true)
    (h : entryCells (step.ty :: step.tys) (step.val :: step.vals) step.next = some entry) :
    ∃ p later, EntryRefInv step entry p later := by
  rcases byRef_cases isRef with ⟨ex, target, hTy⟩ | ⟨ex, target, hTy⟩
  · rw [hTy] at h
    simp only [entryCells, Option.map_eq_some_iff] at h
    obtain ⟨later, found, hEq⟩ := h
    exact
      ⟨_, later,
        ⟨found, hEq.symm, fun _ _ _ => rfl, fun _ _ h' => by
          rw [hTy] at h'
          cases h'⟩⟩
  · rw [hTy] at h
    cases hVal : step.val with
    | agg elems =>
      rw [hVal] at h
      simp only [entryCells, Option.map_eq_some_iff] at h
      obtain ⟨later, found, hEq⟩ := h
      rw [← hVal] at hEq
      exact
        ⟨_, later,
          ⟨found, hEq.symm,
            (fun _ _ h' => by
              rw [hTy] at h'
              cases h'),
            fun _ _ _ => ⟨elems, hVal, rfl⟩⟩⟩
    | _ =>
      rw [hVal] at h
      simp [entryCells] at h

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
    · obtain ⟨_, later, inv⟩ := entryCells_ref_inv (step := ⟨ty, tys, v, vs, next⟩) byRef h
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
private structure CallArgsOk (callArgs : CallArgs) : Prop where
  /-- evaluating `callArgs.args` in `callArgs.st` yields `callArgs.vals` -/
  found : callArgs.args.mapM (Atom.eval callArgs.width callArgs.st.cells) = some callArgs.vals
  /-- the call's arguments satisfy `ArgsPassed` -/
  passes : ArgsPassed callArgs.width callArgs.st callArgs.sig callArgs.args
  /-- passing `callArgs.vals` in `callArgs.st` yields `callArgs.passed` -/
  passedFound : callArgs.st.passArgs callArgs.sig.params callArgs.vals = some callArgs.passed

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
private theorem refArgs_passes {callArgs : CallArgs} (ok : CallArgsOk callArgs) {refArg : RefArgAt}
    (val : (refArgs callArgs.sig.params callArgs.vals)[refArg.k]? = some (refArg.ty, refArg.arg))
    (pass :
      (refArgs callArgs.sig.params callArgs.passed)[refArg.k]? = some (refArg.ty, refArg.target)) :
    Passes callArgs.st refArg.ty refArg.arg refArg.target := by
  obtain ⟨i, tyAt, rAt⟩ := refArgs_getElem _ _ refArg.k refArg.ty refArg.arg val
  refine
    passes_of
      (refArgs_byRef _ callArgs.vals refArg.ty
        (List.mem_map.mpr ⟨_, List.mem_of_getElem? val, rfl⟩))
      ((refArgs_passed _ _ _ ok.passedFound).2 refArg.k refArg.ty refArg.arg refArg.target val pass)
      ⟨fun ex target isRef => by
        rw [isRef] at tyAt
        exact (ok.passes callArgs.vals ok.found).1 i ex target refArg.arg tyAt rAt,
        fun ex target isSlice' => by
        rw [isSlice'] at tyAt
        exact (ok.passes callArgs.vals ok.found).2.1 i ex target refArg.arg tyAt rAt⟩

private theorem paramsRefusal_byValue {refSeen : Bool} {ty : Ty} {tys : List Ty}
    (h : ty.isByRef = false) : paramsRefusal refSeen (ty :: tys) = paramsRefusal refSeen tys := by
  cases ty <;>
    first
    | exact False.elim (Bool.noConfusion h)
    | rfl

/-- Evidence that a by-reference parameter type list starts with one exclusive slice followed by
references. This is proof-only evidence. -/
private structure LeadingSlice (tys : List Ty) (elemTy : Ty) (rest : List Ty) : Prop where
  /-- `tys` begins with an exclusive slice of `elemTy` followed by `rest` -/
  eq : tys = .slice true elemTy :: rest
  /-- every remaining type in `rest` is a reference -/
  restRef : ∀ ty ∈ rest, ∃ ex target, ty = .ref ex target

/-- The types of the parameters passed by reference, when the inliner passes them: references,
after one exclusive slice when no earlier parameter is passed by reference. -/
private theorem refusal_shape {α : Type} :
    ∀ (refSeen : Bool) (tys : List Ty) (xs : List α),
      paramsRefusal refSeen tys = none →
        (∀ ty ∈ (refArgs tys xs).map (·.1), ∃ ex t, ty = .ref ex t) ∨
          (refSeen = false ∧ ∃ t rest, LeadingSlice ((refArgs tys xs).map (·.1)) t rest)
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
        · exact .inr ⟨rfl, target, _, ⟨by simp [refArgs, Ty.isByRef], all⟩⟩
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
    obtain ⟨v, vs', inv⟩ := mapM_cons_inv found
    rw [inv.eq] at runs
    refine
      runs_letIn (mid := ⟨st, v, st, popN more.length out⟩) (runs_value ?_)
        (bindRefs_runs more (k + 1) vs' (st.push v) inv.tail ?_)
    · simp only [Exp.eval, shiftAtom_eval, inv.head, Option.map_some]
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
      refine runs_letIn (mid := ⟨st, t, st, popN tys.length out⟩) (runs_value ?_) next
      simp only [Exp.eval, resolve_deref ref]
      rw [get_above (s := st) (above := done ++ (Val.ref path :: refs).reverse ++ mid)
          (by simp [cells]) here]
      rfl
    · simp only [copy, isSlice, ↓reduceIte] at next ⊢
      exact
        runs_letIn (mid := ⟨st, .unit, st, popN tys.length out⟩)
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

/-- Building an `EachParam` witness from argument evaluation, passing, and per-kind obligations. -/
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
    obtain ⟨v, vs', inv⟩ := mapM_cons_inv found
    rw [inv.eq] at passedFound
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
          eachParam_of tys as vs' later (j + 1) inv.tail rest free.2 byValue fun k ty' a' v' h => by
            have := byRef (k + 1) ty' a' v' (by simpa only [list, List.getElem?_cons_succ] using h)
            rwa [show j + (k + 1) = j + 1 + k by omega] at this
    · simp only [Bool.not_eq_true] at isRef
      simp only [State.passArg, isRef, Option.some.injEq] at one
      subst one
      refine ⟨byValue ty a v j isRef inv.head free.1, ?_⟩
      simp only [isRef, Bool.false_eq_true, ↓reduceIte]
      exact
        eachParam_of tys as vs' later j inv.tail rest free.2 byValue fun k ty' a' v' h =>
          byRef k ty' a' v' (by simpa only [refArgs, isRef, Bool.false_eq_true, ↓reduceIte] using h)
  | [], _ :: _, _, _, _, found, passedFound, _, _, _ => by
    obtain ⟨_, _, inv⟩ := mapM_cons_inv found
    rw [inv.eq] at passedFound
    cases passedFound
  | _ :: _, [], _, _, _, found, passedFound, _, _, _ => by
    cases found
    cases passedFound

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
      obtain ⟨p, entry', inv⟩ := entryCells_ref_inv (step := ⟨ty, tys, v, vs, j⟩) isRef found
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
private structure BindRefStep (bindCtx : BindParamsCtx) (ty : Ty) (v p : Val) (i j : Nat)
    (st : State) : Prop where
  /-- the parameter is passed by reference -/
  isRef : ty.isByRef = true
  /-- `arg` holds for this parameter -/
  arg : ∀ a, ArgAt bindCtx.ctx.width bindCtx.base bindCtx.embed bindCtx.refs ty a v j
  /-- the target index lies below `bindCtx.count` -/
  ltCount : j < bindCtx.count
  /-- dropping `bindCtx.count + i` cells reaches `bindCtx.refs.reverse ++ bindCtx.base` -/
  low : st.cells.drop (bindCtx.count + i) = bindCtx.refs.reverse ++ bindCtx.base
  /-- `bindCtx.refs` has length `bindCtx.count` -/
  refsLen : bindCtx.refs.length = bindCtx.count
  /-- `st.cells` length matches `i + bindCtx.count + bindCtx.embed.below.length` -/
  len : st.cells.length = i + bindCtx.count + bindCtx.embed.below.length
  /-- a reference parameter binds a reference to target cell `j` -/
  isR : ∀ ex target, ty = .ref ex target → p = .ref ⟨j, []⟩
  /-- a slice parameter binds an aggregate target and a whole-cell slice of `j` -/
  isS :
    ∀ ex target, ty = .slice ex target → ∃ elems, v = .agg elems ∧ p = .slice ⟨j, []⟩ 0 elems.length

/-- Evaluating one by-reference parameter expression produces `bindCtx.embed.val p`. -/
private theorem bindParams_evalRef {bindCtx : BindParamsCtx} {ty : Ty} {v p : Val} {i j : Nat}
    {st : State} (step : BindRefStep bindCtx ty v p i j st) :
    (if isSlice ty then Exp.atom (.var (2 * bindCtx.count + i - j - 1))
          else Exp.borrow ty.isExclusive (.var (bindCtx.count + i - j - 1))).eval
        bindCtx.ctx st =
      some (.value (bindCtx.embed.val p) st.tick) := by
  have arg := step.arg .unit
  have ltCount := step.ltCount
  have refsLen := step.refsLen
  have len := step.len
  rcases byRef_cases step.isRef with ⟨ex, target, rfl⟩ | ⟨ex, target, rfl⟩
  · simp only [isSlice, Bool.false_eq_true, ↓reduceIte, ArgAt, Ty.isByRef] at arg ⊢
    rw [step.isR ex target rfl]
    simp only [Exp.eval, Place.resolve,
      ite_eq_left (by omega : bindCtx.count + i - j - 1 < st.cells.length), Option.map_some,
      Embed.val, Embed.path, arg]
    congr 4
    omega
  · obtain ⟨elems, hVal, hP⟩ := step.isS ex target rfl
    subst hVal hP
    simp only [isSlice, ↓reduceIte, ArgAt, Ty.isByRef] at arg ⊢
    simp only [Exp.eval, Atom.eval]
    have hLtRev : bindCtx.count - 1 - j < bindCtx.refs.reverse.length := by
      simp [refsLen]
      omega
    have hLtRefs : bindCtx.count - 1 - j < bindCtx.refs.length := by omega
    rw [show 2 * bindCtx.count + i - j - 1 = (bindCtx.count + i) + (bindCtx.count - 1 - j) by omega,
      ← List.getElem?_drop, step.low, List.getElem?_append_left hLtRev,
      List.getElem?_reverse hLtRefs, refsLen,
      show bindCtx.count - 1 - (bindCtx.count - 1 - j) = j by omega, arg elems rfl]
    rfl

/-- Induction-varying state of `bindParams_runs`: the bound parameter count, target cell index,
remaining entry cells, and current store state. This is data. -/
private structure BindCursor where
  /-- the number of parameters already bound -/
  i : Nat
  /-- the next target cell index for by-reference parameters -/
  j : Nat
  /-- the entry cells for the remaining parameters -/
  entry : EntryCells
  /-- the current store state -/
  st : State

/-- The `let`s of the parameters push the callee's entry cells, moved by `embed`. A reference
parameter, the `j`th passed by reference, borrows its copy, which sits at level `j` above the
cells below the frame; a slice parameter is its argument, `count` bindings below its copy; and
any other parameter is bound to its argument, read in the caller's cells below the arguments
passed by reference and their copies. -/
private theorem bindParams_runs (bindCtx : BindParamsCtx) :
    ∀ (tys : List Ty) (as : List Atom) (passed : List Val) (cursor : BindCursor),
      EachParam (ArgAt bindCtx.ctx.width bindCtx.base bindCtx.embed bindCtx.refs) tys as passed
          cursor.j →
        entryCells tys passed cursor.j = some cursor.entry →
        cursor.j + cursor.entry.targets.length = bindCtx.count →
        cursor.st.cells.drop (bindCtx.count + cursor.i) = bindCtx.refs.reverse ++ bindCtx.base →
        bindCtx.refs.length = bindCtx.count →
        cursor.st.cells.length = cursor.i + bindCtx.count + bindCtx.embed.below.length →
        Runs bindCtx.ctx bindCtx.body
          { cursor.st with
            cells := (cursor.entry.params.map bindCtx.embed.val).reverse ++ cursor.st.cells }
          bindCtx.out →
        Runs bindCtx.ctx (bindParams bindCtx.body bindCtx.count tys as cursor.i cursor.j) cursor.st
          (popN tys.length bindCtx.out)
  | [], [], [], cursor, _, found, _, _, _, _, runs => by
    cases hEq : cursor.entry
    rw [hEq] at found runs
    cases found
    exact runs.congr ⟨rfl, rfl⟩
  | ty :: tys, a :: as, v :: vs, cursor, ⟨arg, args⟩, found, counted, low, refsLen, len, runs => by
    simp only [bindParams]
    have low' :
      ∀ x,
        (cursor.st.push x).cells.drop (bindCtx.count + (cursor.i + 1)) =
          bindCtx.refs.reverse ++ bindCtx.base :=
      fun x => by
      rw [show bindCtx.count + (cursor.i + 1) = (bindCtx.count + cursor.i) + 1 by omega]
      exact low
    have below : cursor.st.cells.drop (2 * bindCtx.count + cursor.i) = bindCtx.base := by
      rw [show 2 * bindCtx.count + cursor.i = (bindCtx.count + cursor.i) + bindCtx.count by omega, ←
        List.drop_drop, low, List.drop_left' (by simp [refsLen])]
    have len' :
      ∀ x,
        (cursor.st.push x).cells.length =
          cursor.i + 1 + bindCtx.count + bindCtx.embed.below.length :=
      fun _ => by
      simp [State.push]
      omega
    by_cases isRef : ty.isByRef
    · simp only [isRef, ↓reduceIte] at args ⊢
      obtain ⟨p, later, inv⟩ := entryCells_ref_inv (step := ⟨ty, tys, v, vs, cursor.j⟩) isRef found
      rw [inv.eq] at counted runs
      simp only [List.length_cons] at counted
      have evalParam :=
        bindParams_evalRef (bindCtx := bindCtx) (ty := ty) (v := v) (p := p) (i := cursor.i) (j :=
          cursor.j) (st := cursor.st)
          ⟨isRef, fun _ => by simpa only [ArgAt, isRef, ↓reduceIte] using arg, by omega, low,
            refsLen, len, inv.isRef, inv.isSlice⟩
      exact
        runs_letIn (mid := ⟨cursor.st, bindCtx.embed.val p, cursor.st, popN tys.length bindCtx.out⟩)
          (runs_value evalParam)
          (bindParams_runs bindCtx tys as vs ⟨cursor.i + 1, cursor.j + 1, later, cursor.st.push _⟩
            args inv.found
            (by
              dsimp only
              omega)
            (low' _) refsLen (len' _) (runs.congr ⟨by simp [State.push], rfl⟩))
    · simp only [Bool.not_eq_true] at isRef
      simp only [isRef, Bool.false_eq_true, ↓reduceIte] at args ⊢
      rw [entryCells_value isRef, Option.map_eq_some_iff] at found
      obtain ⟨later, found', hEq⟩ := found
      rw [← hEq] at counted runs
      simp only [ArgAt, isRef, Bool.false_eq_true, ↓reduceIte] at arg
      exact
        runs_letIn (mid := ⟨cursor.st, v, cursor.st, popN tys.length bindCtx.out⟩)
          (runs_value (by simp [Exp.eval, shiftAtom_eval, below, arg.1]))
          (bindParams_runs bindCtx tys as vs ⟨cursor.i + 1, cursor.j, later, cursor.st.push v⟩ args
            found' counted (low' v) refsLen (len' v)
            (runs.congr ⟨by simp [State.push, Embed.val_free bindCtx.embed v arg.2], rfl⟩))
  | [], _ :: _, _, _, args, _, _, _, _, _, _ | [], [], _ :: _, _, args, _, _, _, _, _, _ | _ :: _,
    [], _, _, args, _, _, _, _, _, _ | _ :: _, _ :: _, [], _, args, _, _, _, _, _, _ => by
    simp [EachParam] at args

/-! ## The write-back after the body -/

private theorem runs_of_same {ctx : Ctx} {e : Exp} {st : State} {out out' : Core.Outcome}
    (ran : e.eval ctx st = some out) (same : out'.Same out) : Runs ctx e st out' := by
  intro st' sameSt
  obtain ⟨o, ran', sameO⟩ := Exp.eval_same sameSt ran
  exact ⟨o, ran', same.trans sameO⟩

/-- A sequence whose first term ends normally runs its second term from where the first ends. -/
private theorem runs_seq {ctx : Ctx} {first second : Exp} {mid : RunMid}
    (one : Runs ctx first mid.start (.value mid.val mid.mid))
    (two : Runs ctx second mid.mid mid.out) : Runs ctx (.seq first second) mid.start mid.out := by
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
private structure AssignSiteOk (site : AssignSite) : Prop where
  /-- `site.dst` holds a reference to `site.path` -/
  refIn : site.st.cells[site.dst]? = some (.ref site.path)
  /-- `site.src` holds `site.val` -/
  copyAt : site.st.cells[site.src]? = some site.val
  /-- `site.st.cells` splits into `site.above` and `site.cur.cells` -/
  cells : site.st.cells = site.above ++ site.cur.cells
  /-- writing `site.val` at `site.path` in `site.cur` yields `site.cur'` -/
  set : site.cur.set site.path site.val = some site.cur'

/-- An assignment of a variable's value through a reference to a place in the cells below writes
them as a write of the place in those cells alone does. -/
private theorem assign_eval {ctx : Ctx} {site : AssignSite} (ok : AssignSiteOk site) :
    (Exp.assign (.deref (.var site.dst)) (.read (.var site.src))).eval ctx site.st =
      some (.value .unit { site.st.tick.tick with cells := site.above ++ site.cur'.cells }) := by
  have read := read_var (ctx := ctx) (st := site.st.tick) ok.copyAt
  simp only [Exp.eval] at read ⊢
  rw [read]
  simp only [Outcome.value]
  rw [resolve_deref (st := site.st.tick.tick) ok.refIn]
  simp only [set_above (s := site.st.tick.tick) ok.cells ok.set, Option.map_some]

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
    omega, fun ty member => at'.isRef ty (.tail _ member), fun k r found => by
    simpa [Nat.add_assoc, Nat.add_comm 1] using at'.refs (k + 1) r found⟩

/-- Context fixed across recursive steps of `writeBacks_runs`. This is data. -/
private structure WriteBackCtx where
  /-- the Core evaluation context -/
  ctx : Ctx
  /-- the total count of by-reference parameters -/
  count : Nat
  /-- the cells above the caller's cells after the body -/
  top : List Val
  /-- the body's return value stored at `top[0]?` -/
  val : Val
  /-- the caller state after all write-backs complete -/
  target : State

/-- Induction-varying position of `writeBacks_runs`: the current by-reference index, caller state
before the remaining write-backs, and full store state. This is data. -/
private structure WriteBackPos where
  /-- the current by-reference parameter index -/
  j : Nat
  /-- the caller state before the remaining write-backs -/
  cur : State
  /-- the full store state before the remaining write-backs -/
  st : State

/-- Preconditions for one exclusive reference write-back assignment in `writeBacks_runs`. This is
proof-only evidence. -/
private structure WriteBackStepOk (wb : WriteBackCtx) (pos : WriteBackPos) (path : Path)
    (final : Val) (cur1 : State) : Prop where
  /-- `wb.top` holds the body value, target copies, and by-reference arguments -/
  topLen : wb.top.length = 2 * wb.count + 1
  /-- the current index lies below `wb.count` -/
  ltCount : pos.j < wb.count
  /-- the copy cell at level `pos.j` holds `final` -/
  copy : (⟨wb.top.take (wb.count + 1), [], 0⟩ : State).cellAt pos.j = some final
  /-- the reference cell at offset `2 * wb.count - pos.j` holds `.ref path` -/
  refAt : wb.top[2 * wb.count - pos.j]? = some (.ref path)
  /-- `pos.st.cells` splits into `wb.top` and `pos.cur.cells` -/
  cells : pos.st.cells = wb.top ++ pos.cur.cells
  /-- writing `final` at `path` in `pos.cur` yields `cur1` -/
  set : pos.cur.set path final = some cur1

/-- Assigning a single exclusive reference's copy back into `pos.cur` runs the generated
assignment expression to `cur1`. -/
private theorem writeBacks_assign_step {wb : WriteBackCtx} {pos : WriteBackPos} {path : Path}
    {final : Val} {cur1 : State} (ok : WriteBackStepOk wb pos path final cur1) :
    Runs wb.ctx (.assign (.deref (.var (2 * wb.count - pos.j))) (.read (.var (wb.count - pos.j))))
      pos.st (.value .unit { pos.st with cells := wb.top ++ cur1.cells }) := by
  have hLen := ok.topLen
  have hLt := ok.ltCount
  have hCopyLt : wb.count - pos.j < wb.top.length := by omega
  have copyAt : pos.st.cells[wb.count - pos.j]? = some final := by
    rw [ok.cells, List.getElem?_append_left hCopyLt, ← ok.copy]
    simp only [State.cellAt, List.length_take, hLen]
    rw [ite_eq_left (by omega), List.getElem?_take, ite_eq_left (by omega)]
    congr 1
    omega
  have hRefLt : 2 * wb.count - pos.j < wb.top.length := by omega
  have refIn : pos.st.cells[2 * wb.count - pos.j]? = some (.ref path) := by
    rw [ok.cells, List.getElem?_append_left hRefLt, ok.refAt]
  exact
    runs_of_same
      (assign_eval (site :=
        ⟨pos.st, pos.cur, cur1, wb.top, 2 * wb.count - pos.j, wb.count - pos.j, path, final⟩)
        ⟨refIn, copyAt, ok.cells, ok.set⟩)
      ⟨rfl, rfl, rfl⟩

/-- The write-back assigns each copy back through its reference, as `State.writeBack` writes the
final values, which the copies hold, back to the places the references name. -/
private theorem writeBacks_runs (wb : WriteBackCtx) (value : wb.top[0]? = some wb.val) :
    ∀ (tys : List Ty) (refs finals : List Val) (pos : WriteBackPos),
      WriteBackAt wb.count wb.top tys refs pos.j →
        finalValues ⟨wb.top.take (wb.count + 1), [], 0⟩ tys pos.j = some finals →
        pos.cur.writeBack tys refs finals = some wb.target →
        pos.st.cells = wb.top ++ pos.cur.cells →
        Runs wb.ctx (writeBacks wb.count tys pos.j) pos.st
          (.value wb.val { pos.st with cells := wb.top ++ wb.target.cells })
  | [], refs, finals, pos, at', found, written, cells => by
    cases found
    cases refs with
    | cons => cases written
    | nil =>
      have hCur : pos.cur = wb.target := Option.some.inj written
      have hCells : { pos.st with cells := wb.top ++ wb.target.cells }.cells = pos.st.cells := by
        rw [← hCur]
        exact cells.symm
      refine runs_of_same (out := .value wb.val pos.st.tick) ?_ ⟨rfl, hCells, rfl⟩
      have hPos : 0 < wb.top.length := by
        rw [at'.length]
        omega
      simp only [writeBacks, Exp.eval, Atom.eval, cells, List.getElem?_append_left hPos, value,
        Option.map_some]
  | ty :: tys, [], finals, _, _, _, written, _ => by cases written
  | ty :: tys, r :: refs, finals, pos, at', found, written, cells => by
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
      exact
        writeBacks_runs wb value tys refs finals ⟨pos.j + 1, pos.cur, pos.st⟩ at'.next found written
          cells
    · -- an exclusive reference: its copy is read and assigned through it
      simp only [↓reduceIte] at found ⊢
      split at found <;> try cases found
      rename_i final finals' copy more
      simp only [State.writeBack, Ty.isExclusive, ↓reduceIte, State.writeArg] at written
      split at written <;> try cases written
      rename_i cur1 set
      exact
        runs_seq (mid :=
          ⟨pos.st, .unit, { pos.st with cells := wb.top ++ cur1.cells },
            .value wb.val { pos.st with cells := wb.top ++ wb.target.cells }⟩)
          (writeBacks_assign_step ⟨at'.length, by omega, copy, refAt, cells, set⟩)
          (writeBacks_runs wb value tys refs finals' ⟨pos.j + 1, cur1, _⟩ at'.next more written rfl)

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
private theorem cellAt_top (frame : TopFrame) {level : Nat}
    (frameLen : frame.frame.cells.length = frame.params + frame.count) (lt : level < frame.count)
    (free : frame.embed.at? level = none) :
    (⟨(frame.value :: (frame.embed.frame frame.frame.cells).drop frame.params ++ frame.rest).take
                (frame.count + 1),
              [], 0⟩ :
            State).cellAt
        level =
      (frame.frame.cellAt level).map frame.embed.val := by
  have hDropLen :
    ((frame.embed.frame frame.frame.cells).drop frame.params).length = frame.count := by
    simp only [List.length_drop, Embed.frame_length, frameLen]
    omega
  have taken :
    (frame.value :: (frame.embed.frame frame.frame.cells).drop frame.params ++ frame.rest).take
        (frame.count + 1) =
      [frame.value] ++ (frame.embed.frame frame.frame.cells).drop frame.params := by
    simp only [List.cons_append, List.take_succ_cons]
    rw [List.take_left' hDropLen]
    rfl
  rw [taken,
    cellAt_above (st := ⟨(frame.embed.frame frame.frame.cells).drop frame.params, [], 0⟩)
      (by
        dsimp only
        omega)]
  have at' :=
    List.getElem?_eq_getElem (l := frame.frame.cells) (i := frame.params + frame.count - 1 - level)
      (by omega)
  simp only [State.cellAt, List.length_drop, Embed.frame_length, frameLen, List.getElem?_drop]
  have idx :
    ∀ x,
      x = frame.params + frame.count - 1 - level →
        (frame.embed.frame frame.frame.cells)[x]? =
          (frame.frame.cells[frame.params + frame.count - 1 - level]?).map frame.embed.val := by
    rintro x rfl
    rw [Embed.frame_getElem frame.embed _ _ _ at', at',
      show frame.frame.cells.length - 1 - (frame.params + frame.count - 1 - level) = level by omega,
      free]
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
private theorem getElem_top (top : TopRefs) {k : Nat} (copiesLen : top.copies.length = top.count)
    (refsLen : top.refs.length = top.count) (lt : k < top.count) :
    (top.value :: top.copies ++ top.refs.reverse)[2 * top.count - k]? = top.refs[k]? := by
  have hLe : (top.value :: top.copies).length ≤ (top.count + 1) + (top.count - 1 - k) := by
    simp only [List.length_cons, copiesLen]
    omega
  rw [show 2 * top.count - k = (top.count + 1) + (top.count - 1 - k) by omega,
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
private theorem body_runs_with {run : BodyRun}
    (hTransform : TransformSound run.ctx run.transform run.g)
    (tail : tailValue (run.transform run.g.body) = some run.body')
    (ran : run.g.body.eval run.ctx run.st = some run.out)
    (vis :
      ∀ visit ∈ Borrow.NoAlias.visits run.ctx run.g.body run.st, passesArgs run.ctx.width visit) :
    Runs run.ctx run.body' run.st (unretOutcome run.out) := by
  obtain ⟨out', ran', same'⟩ := hTransform run.st run.out vis ran
  have tailRan : run.body'.eval run.ctx run.st = some (unretOutcome out') := by
    rw [tailValue_eval run.ctx (run.transform run.g.body) run.body' run.st tail, ran']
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

/-- Core call-site evaluation data and facts shared by `RawCall` and `CallSetup`. This is a mix of
data and proof. -/
private structure CallCore where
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

/-- The common setup for a call-site substitution proof, extending `CallCore` with by-reference
layout, movability, and write-back facts. This is a mix of data and proof. -/
private structure CallSetup extends CallCore where
  /-- types of by-ref parameters -/
  tys : List Ty
  /-- evaluated by-ref arguments -/
  refs : List Val
  /-- number of by-ref parameters -/
  count : Nat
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
references are split off: `laidData.j0` of them, a slice or none, which the window stands for. The
body runs in the caller's store as `laidData.embed` moves it, the substitute binds the slice's
argument as the parameter, and the call writes the slice back first, to `laidData.st1`, from which
it writes back the rest. This is proof-only evidence. -/
private structure Laid (setup : CallSetup) (laidData : LaidData) : Prop where
  /-- the cells below the frame are the arguments passed by reference and the caller's -/
  below : laidData.embed.below = setup.refs.reverse ++ setup.st.cells
  /-- the frame's entry cells in the caller's store are the parameters and the copies -/
  frame :
    laidData.embed.frame (setup.entry.params.reverse ++ setup.entry.targets.reverse) =
      (setup.entry.params.map laidData.embed.val).reverse ++
        (List.zipWith copy setup.tys setup.entry.targets).reverse
  /-- the body runs in the caller's store -/
  runs :
    setup.g.body.eval setup.ctx
        ⟨laidData.embed.frame (setup.entry.params.reverse ++ setup.entry.targets.reverse) ++
            laidData.embed.below,
          setup.st.world, 0⟩ =
      some laidData.outB'
  /-- and its outcome holds the callee's -/
  ran : laidData.embed.Ran setup.outB laidData.outB'
  /-- every call visited in the embedded body run passes valid arguments -/
  visits :
    ∀
      visit ∈
        Borrow.NoAlias.visits setup.ctx setup.g.body
          ⟨laidData.embed.frame (setup.entry.params.reverse ++ setup.entry.targets.reverse) ++
              laidData.embed.below,
            setup.st.world, 0⟩,
      passesArgs setup.ctx.width visit
  /-- the substitute binds the parameters as the callee's entry cells, moved -/
  args :
    EachParam (ArgAt setup.ctx.width setup.st.cells laidData.embed setup.refs) setup.g.sig.params
      setup.args setup.passed 0
  /-- the arguments split off come first -/
  split : laidData.j0 ≤ setup.tys.length
  /-- the window is none of the targets after them -/
  free : ∀ level, laidData.j0 ≤ level → laidData.embed.at? level = none
  /-- the arguments after them are references -/
  isRef : ∀ ty ∈ setup.tys.drop laidData.j0, ∃ ex target, ty = .ref ex target
  /-- the substitute writes back after them -/
  writeBacks :
    ∀ count,
      writeBacks count setup.tys 0 = writeBacks count (setup.tys.drop laidData.j0) laidData.j0 ∧
        setup.tys.any writesBack = (setup.tys.drop laidData.j0).any writesBack
  /-- the final values after them -/
  finalsAt :
    finalValues setup.outB.state (setup.tys.drop laidData.j0) laidData.j0 =
      some (setup.finals.drop laidData.j0)
  /-- the call writes them back from `laidData.st1` -/
  written :
    laidData.st1.writeBack (setup.tys.drop laidData.j0) (setup.refs.drop laidData.j0)
        (setup.finals.drop laidData.j0) =
      some setup.st2
  /-- and the caller's store holds `laidData.st1` below the frame after the body -/
  low :
    laidData.outB'.state.cells =
      laidData.embed.frame setup.outB.state.cells ++ setup.refs.reverse ++ laidData.st1.cells

/-- Every parameter satisfies `ArgAt` when every by-reference parameter does. -/
private theorem eachParam_argAt (setup : CallSetup) (embed : Embed)
    (byRef :
      ∀ (k : Nat) (ty : Ty) (a : Atom) (v : Val),
        (refArgs setup.g.sig.params setup.passed)[k]? = some (ty, v) →
          ArgAt setup.ctx.width setup.st.cells embed setup.refs ty a v k) :
    EachParam (ArgAt setup.ctx.width setup.st.cells embed setup.refs) setup.g.sig.params setup.args
      setup.passed 0 :=
  eachParam_of (any := setup.st) setup.g.sig.params setup.args setup.vals setup.passed 0 setup.found
    setup.passedFound setup.passedFree
    (fun _ty _a _v _j h v f => by
      simp only [ArgAt, h, Bool.false_eq_true, ↓reduceIte, v, f, and_self])
    fun k ty a v h => by simpa only [Nat.zero_add] using byRef k ty a v h

/-- A call whose by-reference parameters are all references yields a `Laid` witness with no
window. -/
private theorem laid_of_allRef (setup : CallSetup)
    (allRef : ∀ ty ∈ (refArgs setup.g.sig.params setup.vals).map (·.1), ∃ ex t, ty = .ref ex t) :
    ∃ laidData, Laid setup laidData := by
  let small : State :=
    ⟨setup.entry.params.reverse ++ setup.entry.targets.reverse, setup.st.world, 0⟩
  rw [setup.tysIs] at allRef
  let embed : Embed := ⟨setup.refs.reverse ++ setup.st.cells, none⟩
  have none' : ∀ level, embed.at? level = none := fun _ => rfl
  have fitsB :
    embed.Fits setup.g.sig.params.length small
      ⟨embed.frame small.cells ++ embed.below, setup.st.world, 0⟩ :=
    ⟨⟨⟨embed.below, rfl, rfl⟩, rfl, rfl⟩, fun v _ => okVal_none rfl v, fun w hw => by cases hw⟩
  obtain ⟨outB', runs, evalOut⟩ :=
    eval_embed setup.ctx embed setup.g.body _ small _ setup.outB setup.movable setup.scope fitsB
      setup.ranB
  obtain ⟨low, cells, lowIs⟩ := evalOut.ran.holds.cells
  simp only [Embed.Low] at lowIs
  refine
    ⟨⟨embed, 0, setup.st, outB'⟩,
      ⟨rfl, ?_, runs, evalOut.ran, evalOut.visits, ?_, Nat.zero_le _, fun level _ => none' level, by
        simpa only [List.drop_zero] using allRef, fun _ => by simp only [List.drop_zero, and_self],
        by simpa only [List.drop_zero] using setup.finalsAre, by
        simpa only [List.drop_zero] using setup.writtenR, by rw [cells, lowIs, List.append_assoc]⟩⟩
  · have whole :=
      frame_append_free embed (setup.entry.params.reverse ++ setup.entry.targets.reverse) []
        (fun _ _ _ => rfl)
    simp only [List.append_nil, Embed.frame] at whole
    rw [whole, zipWith_copy_refs _ _ allRef (setup.tysLen.trans setup.targetsLen.symm),
      List.map_append, List.map_reverse, List.map_reverse, Embed.vals_free' setup.targetsFree]
  · refine eachParam_argAt setup embed fun k ty _ v h => ?_
    have tyAt : setup.tys[k]? = some ty := by
      simp only [setup.passedTys, List.getElem?_map, h, Option.map_some]
    obtain ⟨ex, target, rfl⟩ := allRef ty (List.mem_of_getElem? tyAt)
    exact none' _

/-- Unpacked leading-slice call data for `laid_of_slice_fits` and `laid_of_slice`. This is a mix of
data and proof. -/
private structure SliceSetup (setup : CallSetup) where
  /-- the slice element type -/
  t0 : Ty
  /-- the remaining by-reference parameter types -/
  restTys : List Ty
  /-- the remaining by-reference argument values -/
  refsR : List Val
  /-- the remaining target cell values -/
  targetsR : List Val
  /-- the backing array path, start, length, and elements -/
  view : SliceView
  /-- `setup.tys` begins with the exclusive slice followed by `restTys` -/
  tysEq : setup.tys = .slice true t0 :: restTys
  /-- all remaining by-reference types are references -/
  restRef : ∀ ty ∈ restTys, ∃ ex t, ty = .ref ex t
  /-- `setup.refs` begins with the slice argument followed by `refsR` -/
  refsEq : setup.refs = .slice view.array view.start view.len :: refsR
  /-- `setup.entry.targets` begins with the slice run followed by `targetsR` -/
  targetsEq : setup.entry.targets = .agg ((view.arr.drop view.start).take view.len) :: targetsR
  /-- reading `view.array` in `setup.st` yields `view.arr` -/
  getA : setup.st.get view.array = some (.agg view.arr)

/-- The window embedding constructed for a leading exclusive slice parameter. -/
private abbrev SliceSetup.embed {setup : CallSetup} (slice : SliceSetup setup) : Embed :=
  ⟨setup.refs.reverse ++ setup.st.cells,
    some
      ⟨0, slice.view.array, slice.view.start,
        ((slice.view.arr.drop slice.view.start).take slice.view.len).length⟩⟩

/-- The `Embed.Fine` invariant on the callee's initial entry cells for a leading exclusive slice. -/
private theorem laid_of_slice_fine (setup : CallSetup) (slice : SliceSetup setup) :
    slice.embed.Fine
      ⟨setup.entry.params.reverse ++ setup.entry.targets.reverse, setup.st.world, 0⟩ := by
  let E := (slice.view.arr.drop slice.view.start).take slice.view.len
  have atw : slice.embed.at? 0 = some ⟨0, slice.view.array, slice.view.start, E.length⟩ := rfl
  have free' : ∀ level, 1 ≤ level → slice.embed.at? level = none := fun level le => by
    simp only [Embed.at?, Option.filter_some, beq_iff_eq]
    split <;>
      first
      | rfl
      | omega
  have refsAt :
    ∀ (k : Nat) (ty : Ty) (v : Val),
      (refArgs setup.g.sig.params setup.passed)[k]? = some (ty, v) →
        (k = 0 ∧ ty = .slice true slice.t0 ∧ v = .agg E) ∨
          (1 ≤ k ∧ ∃ ex target, ty = .ref ex target) :=
    fun k ty v h => by
    have tyAt : setup.tys[k]? = some ty := by
      rw [setup.passedTys, List.getElem?_map, h]
      rfl
    have vAt : setup.entry.targets[k]? = some v := by
      rw [setup.targetsAre, List.getElem?_map, h]
      rfl
    cases k with
    | zero =>
      simp only [slice.tysEq, List.getElem?_cons_zero, Option.some.injEq] at tyAt
      simp only [slice.targetsEq, List.getElem?_cons_zero, Option.some.injEq] at vAt
      exact .inl ⟨rfl, tyAt.symm, vAt.symm⟩
    | succ k =>
      simp only [slice.tysEq, List.getElem?_cons_succ] at tyAt
      exact .inr ⟨Nat.succ_le_succ (Nat.zero_le k), slice.restRef ty (List.mem_of_getElem? tyAt)⟩
  intro v member
  simp only [List.mem_append, List.mem_reverse] at member
  rcases member with member | member
  · refine
      params_fine (embed := slice.embed) setup.g.sig.params setup.args setup.passed 0 setup.entry ?_
        setup.entryFound v member
    refine
      eachParam_of (any := setup.st) setup.g.sig.params setup.args setup.vals setup.passed 0
        setup.found setup.passedFound setup.passedFree
        (fun _ty _a _v _j h _ f => by simp only [ParamOk, h, Bool.false_eq_true, ↓reduceIte, f])
        fun k ty _ v h => ?_
    rcases refsAt k ty v h with ⟨rfl, rfl, rfl⟩ | hRef
    · intro elems same
      cases same
      simp only [Embed.okVal, atw, decide_eq_true_eq, Nat.zero_add, Nat.le_refl]
    · have le := hRef.1
      obtain ⟨ex, target, rfl⟩ := hRef.2
      exact free' _ (by omega)
  · exact Embed.okVal_free slice.embed v (setup.targetsFree v member)

/-- The callee's initial entry cells satisfy `Embed.Fits` under a leading exclusive slice
embedding. -/
private theorem laid_of_slice_fits (setup : CallSetup) (slice : SliceSetup setup) :
    slice.embed.Fits setup.g.sig.params.length
      ⟨setup.entry.params.reverse ++ setup.entry.targets.reverse, setup.st.world, 0⟩
      ⟨slice.embed.frame (setup.entry.params.reverse ++ setup.entry.targets.reverse) ++
          slice.embed.below,
        setup.st.world, 0⟩ := by
  let E := (slice.view.arr.drop slice.view.start).take slice.view.len
  have freeE : refFree (.agg E) = true :=
    setup.targetsFree _
      (by
        rw [slice.targetsEq]
        exact .head _)
  have valE : E.map slice.embed.val = E := by
    simpa only [Embed.val, Embed.vals_eq, Val.agg.injEq] using Embed.val_free slice.embed _ freeE
  have getBelow :
    State.get ⟨slice.embed.below, [], 0⟩ slice.view.array = some (.agg slice.view.arr) :=
    get_above (st := setup.st) (above := setup.refs.reverse) rfl slice.getA
  refine ⟨⟨⟨slice.embed.below, rfl, ?_⟩, rfl, rfl⟩, laid_of_slice_fine setup slice, ?_⟩
  · refine ⟨E, slice.view.arr, ⟨?_, rfl, getBelow, ?_, ?_⟩⟩
    · simp only [slice.targetsEq, List.reverse_cons, ← List.append_assoc]
      exact cellAt_last
    · show E.length = 0 ∨ slice.view.start + E.length ≤ slice.view.arr.length
      simp only [E, List.length_take, List.length_drop]
      omega
    · rw [valE, take_drop_self]
      exact State.set_get_self getBelow
  · intro w' hw
    cases hw
    simp only [List.length_append, List.length_reverse, setup.paramsLen, setup.targetsLen]
    have : 0 < setup.count := by
      rw [← setup.tysLen, slice.tysEq]
      exact Nat.zero_lt_succ _
    omega

private theorem cons_of_len_eq_succ {α : Type} {xs : List α} {n : Nat} (h : xs.length = n + 1) :
    ∃ a rest, xs = a :: rest :=
  match xs, h with
  | a :: rest, _ => ⟨a, rest, rfl⟩

/-- Entry frame layout and parameter binding obligations for `laid_of_slice`. -/
private theorem laid_of_slice_frame (setup : CallSetup) (slice : SliceSetup setup)
    (lenEq : ((slice.view.arr.drop slice.view.start).take slice.view.len).length = slice.view.len) :
    slice.embed.frame (setup.entry.params.reverse ++ setup.entry.targets.reverse) =
        (setup.entry.params.map slice.embed.val).reverse ++
          (List.zipWith copy setup.tys setup.entry.targets).reverse ∧
      EachParam (ArgAt setup.ctx.width setup.st.cells slice.embed setup.refs) setup.g.sig.params
        setup.args setup.passed 0 := by
  have atw :
    slice.embed.at? 0 =
      some
        ⟨0, slice.view.array, slice.view.start,
          ((slice.view.arr.drop slice.view.start).take slice.view.len).length⟩ :=
    rfl
  have free' : ∀ level, 1 ≤ level → slice.embed.at? level = none := fun level le => by
    simp only [Embed.at?, Option.filter_some, beq_iff_eq]
    split <;>
      first
      | rfl
      | omega
  constructor
  · rw [slice.targetsEq, slice.tysEq, List.reverse_cons, ← List.append_assoc,
      frame_append_free slice.embed _ _
        (fun level lo _ => free' level (by simpa only [List.length_singleton] using lo))]
    simp only [List.zipWith, copy, isSlice, ↓reduceIte, List.reverse_cons, Embed.frame,
      List.length_nil, atw, Option.isSome_some, List.map_append, List.map_reverse,
      List.append_assoc, List.append_cancel_left_eq]
    rw [zipWith_copy_refs _ _ slice.restRef
        (by
          have := setup.tysLen.trans setup.targetsLen.symm
          simp only [slice.tysEq, slice.targetsEq, List.length_cons, Nat.succ.injEq] at this
          exact this),
      Embed.vals_free' fun v member =>
        setup.targetsFree v (by simp only [slice.targetsEq, List.mem_cons, member, or_true])]
  · refine eachParam_argAt setup slice.embed fun k ty _ v h => ?_
    cases k with
    | zero =>
      have tyAt : setup.tys[0]? = some ty := by
        simp only [setup.passedTys, List.getElem?_map, h, Option.map_some]
      have vAt : setup.entry.targets[0]? = some v := by
        simp only [setup.targetsAre, List.getElem?_map, h, Option.map_some]
      simp only [slice.tysEq, slice.targetsEq, List.getElem?_cons_zero,
        Option.some.injEq] at tyAt vAt
      subst tyAt vAt
      intro elems same
      cases same
      simp only [slice.refsEq, List.getElem?_cons_zero, Embed.val, Embed.path, Embed.offset, atw,
        Embed.shiftSel, List.append_nil, Nat.add_zero, Option.some.injEq, Val.slice.injEq, true_and]
      exact lenEq.symm
    | succ
      k =>
      have tyAt : setup.tys[k + 1]? = some ty := by
        simp only [setup.passedTys, List.getElem?_map, h, Option.map_some]
      simp only [slice.tysEq, List.getElem?_cons_succ] at tyAt
      obtain ⟨ex, target, rfl⟩ := slice.restRef ty (List.mem_of_getElem? tyAt)
      exact free' _ (by omega)

/-- Outcome of peeling off the leading slice write-back from `setup.finalsAre` and
`setup.writtenR`. This is proof-only evidence. -/
private structure SliceSplit (setup : CallSetup) (slice : SliceSetup setup) (low : List Val)
    (st1 : State) : Prop where
  /-- the slice run length equals `slice.view.len` -/
  lenRun : ((slice.view.arr.drop slice.view.start).take slice.view.len).length = slice.view.len
  /-- the remaining final values start at level 1 -/
  finalsAt : finalValues setup.outB.state (setup.tys.drop 1) 1 = some (setup.finals.drop 1)
  /-- the remaining write-back runs from `st1` -/
  written :
    st1.writeBack (setup.tys.drop 1) (setup.refs.drop 1) (setup.finals.drop 1) = some setup.st2
  /-- `low` splits into `setup.refs.reverse` and `st1.cells` -/
  lowEq : low = setup.refs.reverse ++ st1.cells

/-- A post-body `LowWindow` witness splits off the leading slice write-back. -/
private theorem laid_of_slice_split (setup : CallSetup) (slice : SliceSetup setup) {low : List Val}
    (lowIs : slice.embed.Low setup.outB.state low) : ∃ st1, SliceSplit setup slice low st1 := by
  have getBelow :
    State.get ⟨slice.embed.below, [], 0⟩ slice.view.array = some (.agg slice.view.arr) :=
    get_above (st := setup.st) (above := setup.refs.reverse) rfl slice.getA
  obtain ⟨E', arr', win⟩ := lowIs
  have getBelow' := win.got
  rw [getBelow, Option.some.injEq, Val.agg.injEq] at getBelow'
  subst getBelow'
  have finalsAre := setup.finalsAre
  have writtenR := setup.writtenR
  rw [slice.tysEq] at finalsAre writtenR
  simp only [finalValues, Ty.isByRef, Ty.isExclusive, ↓reduceIte,
    show setup.outB.state.cellAt 0 = some (.agg E') from win.cell] at finalsAre
  cases restFinals : finalValues setup.outB.state slice.restTys 1 with
  | none => simp [restFinals] at finalsAre
  | some restF =>
    simp only [restFinals, Option.some.injEq] at finalsAre
    have hfin : setup.finals = .agg E' :: restF := finalsAre.symm
    rw [hfin, slice.refsEq] at writtenR
    simp only [State.writeBack, Ty.isExclusive, ↓reduceIte] at writtenR
    cases wrote :
        setup.st.writeArg (.slice slice.view.array slice.view.start slice.view.len) (.agg E') <;>
      simp only [wrote, reduceCtorEq] at writtenR
    rename_i st1
    simp only [State.writeArg, slice.getA] at wrote
    have lenN : E'.length = slice.view.len := by
      by_cases h : E'.length = slice.view.len
      · exact h
      · rw [ite_eq_right h] at wrote
        cases wrote
    rw [ite_eq_left lenN] at wrote
    have valE' : E'.map slice.embed.val = E' := by
      simpa only [Embed.val, Embed.vals_eq, Val.agg.injEq] using
        Embed.val_free slice.embed _
          (setup.back.2 (.agg E') (by simp only [hfin, List.mem_cons, true_or]))
    have lenRun :
      ((slice.view.arr.drop slice.view.start).take slice.view.len).length = slice.view.len :=
      win.len.symm.trans lenN
    have lowEq : low = setup.refs.reverse ++ st1.cells := by
      have above :=
        set_above (s := ⟨slice.embed.below, [], 0⟩) (above := setup.refs.reverse) rfl wrote
      have setLow := win.set
      rw [valE', lenRun] at setLow
      rw [setLow, Option.some.injEq] at above
      exact congrArg State.cells above
    exact
      ⟨st1,
        ⟨lenRun, by
          simpa only [slice.tysEq, hfin, List.drop_succ_cons, List.drop_zero] using restFinals, by
          simpa only [slice.tysEq, slice.refsEq, hfin, List.drop_succ_cons, List.drop_zero] using
            writtenR,
          lowEq⟩⟩

/-- A `SliceSetup` produces a `Laid` witness via `eval_embed` and slice write-back splitting. -/
private theorem laid_of_slice_setup (setup : CallSetup) (slice : SliceSetup setup) :
    ∃ laidData, Laid setup laidData := by
  let small : State :=
    ⟨setup.entry.params.reverse ++ setup.entry.targets.reverse, setup.st.world, 0⟩
  have free' : ∀ level, 1 ≤ level → slice.embed.at? level = none := fun level le => by
    simp only [Embed.at?, Option.filter_some, beq_iff_eq]
    split <;>
      first
      | rfl
      | omega
  obtain ⟨outB', runs, evalOut⟩ :=
    eval_embed setup.ctx slice.embed setup.g.body _ small _ setup.outB setup.movable setup.scope
      (laid_of_slice_fits setup slice) setup.ranB
  obtain ⟨low, cells, lowIs⟩ := evalOut.ran.holds.cells
  obtain ⟨st1, split⟩ := laid_of_slice_split setup slice lowIs
  obtain ⟨hFrame, hArgs⟩ := laid_of_slice_frame setup slice split.lenRun
  exact
    ⟨⟨slice.embed, 1, st1, outB'⟩,
      ⟨rfl, hFrame, runs, evalOut.ran, evalOut.visits, hArgs, by
        simpa only [slice.tysEq, List.length_cons] using
          Nat.succ_le_succ (Nat.zero_le slice.restTys.length),
        free', by simpa only [slice.tysEq, List.drop_succ_cons, List.drop_zero] using slice.restRef,
        fun _ => by
        simp only [slice.tysEq, writeBacks, writesBack, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add, List.drop_succ_cons, List.drop_zero, List.any_cons, Bool.false_or,
          and_self],
        split.finalsAt, split.written, by simpa only [split.lowEq, List.append_assoc] using cells⟩⟩

/-- A call whose by-reference parameters begin with an exclusive slice followed by references
yields a `Laid` witness. -/
private theorem laid_of_slice (setup : CallSetup) {t0 : Ty} {restTys : List Ty}
    (lead : LeadingSlice ((refArgs setup.g.sig.params setup.vals).map (·.1)) t0 restTys) :
    ∃ laidData, Laid setup laidData := by
  have tysEq := lead.eq
  rw [setup.tysIs] at tysEq
  obtain ⟨sv0, refsR, refsEq⟩ :=
    cons_of_len_eq_succ (n := restTys.length)
      (setup.refsLen.trans (setup.tysLen.symm.trans (by simp [tysEq])))
  obtain ⟨T0, targetsR, targetsEq⟩ :=
    cons_of_len_eq_succ (n := restTys.length)
      (setup.targetsLen.trans (setup.tysLen.symm.trans (by simp [tysEq])))
  obtain ⟨view, hSlice⟩ :=
    passes_slice
      (setup.passesK 0 (.slice true t0) sv0 T0 (by simp only [tysEq, List.getElem?_cons_zero])
        (by simp only [refsEq, List.getElem?_cons_zero])
        (by simp only [targetsEq, List.getElem?_cons_zero]))
  have hRefEq := hSlice.isSlice
  have hRunEq := hSlice.isRun
  subst hRefEq hRunEq
  exact
    laid_of_slice_setup setup
      ⟨t0, restTys, refsR, targetsR, view, tysEq, lead.restRef, refsEq, targetsEq, hSlice.getArr⟩

/-- Post-body write-back run and mid-state equivalence for `runs_of_laid`. This is proof-only
evidence. -/
private structure LaidPost (setup : CallSetup) (laidData : LaidData) : Prop where
  /-- the mid state's outcome matches `popN` of the embedded body outcome -/
  midSame :
    (Outcome.value setup.result
          { setup.st with
            cells :=
              (laidData.embed.frame setup.outB.state.cells).drop setup.g.sig.params.length ++
                setup.refs.reverse ++
                laidData.st1.cells
            world := setup.outB.state.world }).Same
      (popN setup.g.sig.params.length (unretOutcome laidData.outB'))
  /-- the write-back sequence runs from the mid state with `setup.result` pushed -/
  writeRun :
    let top :=
      setup.result ::
          (laidData.embed.frame setup.outB.state.cells).drop setup.g.sig.params.length ++
        setup.refs.reverse
    let mid : State :=
      { setup.st with
        cells :=
          (laidData.embed.frame setup.outB.state.cells).drop setup.g.sig.params.length ++
            setup.refs.reverse ++
            laidData.st1.cells
        world := setup.outB.state.world }
    Runs setup.ctx (writeBacks setup.count (setup.tys.drop laidData.j0) laidData.j0)
      (mid.push setup.result)
      (.value setup.result { mid.push setup.result with cells := top ++ setup.st2.cells })

/-- Reading `finalValues` from the top cells after the body reproduces the remaining final
values. -/
private theorem runs_of_laid_finalsAt (setup : CallSetup) {laidData : LaidData}
    (laid : Laid setup laidData) :
    let top :=
      setup.result ::
          (laidData.embed.frame setup.outB.state.cells).drop setup.g.sig.params.length ++
        setup.refs.reverse
    finalValues ⟨top.take (setup.count + 1), [], 0⟩ (setup.tys.drop laidData.j0) laidData.j0 =
      some (setup.finals.drop laidData.j0) := by
  intro top
  have mapped :=
    finalValues_map (a := setup.outB.state) (b := ⟨top.take (setup.count + 1), [], 0⟩) (f :=
      laidData.embed.val) (setup.tys.drop laidData.j0) laidData.j0 (setup.finals.drop laidData.j0)
      (fun ty m =>
        match laid.isRef ty m with
        | ⟨_, _, h⟩ => by simp only [h, Ty.isByRef])
      (fun level low high =>
        cellAt_top
          ⟨laidData.embed, setup.outB.state, setup.result, setup.refs.reverse,
            setup.g.sig.params.length, setup.count⟩
          setup.outLen
          (by
            simp only [List.length_drop, setup.tysLen] at high
            dsimp only
            omega)
          (laid.free level low))
      laid.finalsAt
  rwa [Embed.vals_free' fun v m => setup.back.2 v (List.mem_of_mem_drop m)] at mapped

/-- Each remaining by-reference argument is a reference stored at the expected offset in `top`. -/
private theorem runs_of_laid_refsAt (setup : CallSetup) {laidData : LaidData}
    (laid : Laid setup laidData) :
    let top :=
      setup.result ::
          (laidData.embed.frame setup.outB.state.cells).drop setup.g.sig.params.length ++
        setup.refs.reverse
    ∀ (k : Nat) (r : Val),
      (setup.refs.drop laidData.j0)[k]? = some r →
        (∃ path, r = .ref path) ∧ top[2 * setup.count - (laidData.j0 + k)]? = some r := by
  intro top k r at'
  have frameLen :
    (laidData.embed.frame setup.outB.state.cells).length =
      setup.g.sig.params.length + setup.count := by
    simp only [Embed.frame_length, setup.outLen]
  rw [List.getElem?_drop] at at'
  have lt : laidData.j0 + k < setup.count := by
    simpa only [setup.refsLen] using (List.getElem?_eq_some_iff.mp at').1
  refine
    ⟨?_, by
      rw [getElem_top
          ⟨setup.result,
            (laidData.embed.frame setup.outB.state.cells).drop setup.g.sig.params.length,
            setup.refs, setup.count⟩
          (by simp only [List.length_drop, frameLen, Nat.add_sub_cancel_left]) setup.refsLen lt,
        at']⟩
  have tyAt :=
    List.getElem?_eq_getElem (l := setup.tys) (i := laidData.j0 + k)
      (by simpa only [setup.tysLen] using lt)
  have tAt :=
    List.getElem?_eq_getElem (l := setup.entry.targets) (i := laidData.j0 + k)
      (by simpa only [setup.targetsLen] using lt)
  obtain ⟨ex, target, eq⟩ := laid.isRef _ (List.mem_of_getElem? (by rwa [List.getElem?_drop]))
  rw [eq] at tyAt
  exact passes_ref (setup.passesK (laidData.j0 + k) (.ref ex target) r _ tyAt at' tAt)

/-- The post-body write-back runs from the mid state with `setup.result` pushed. -/
private theorem runs_of_laid_writeBack (setup : CallSetup) {laidData : LaidData}
    (laid : Laid setup laidData) :
    let top :=
      setup.result ::
          (laidData.embed.frame setup.outB.state.cells).drop setup.g.sig.params.length ++
        setup.refs.reverse
    let mid : State :=
      { setup.st with
        cells :=
          (laidData.embed.frame setup.outB.state.cells).drop setup.g.sig.params.length ++
            setup.refs.reverse ++
            laidData.st1.cells
        world := setup.outB.state.world }
    Runs setup.ctx (writeBacks setup.count (setup.tys.drop laidData.j0) laidData.j0)
      (mid.push setup.result)
      (.value setup.result { mid.push setup.result with cells := top ++ setup.st2.cells }) := by
  have frameLen :
    (laidData.embed.frame setup.outB.state.cells).length =
      setup.g.sig.params.length + setup.count := by
    simp only [Embed.frame_length, setup.outLen]
  let mid : State :=
    { setup.st with
      cells :=
        (laidData.embed.frame setup.outB.state.cells).drop setup.g.sig.params.length ++
          setup.refs.reverse ++
          laidData.st1.cells
      world := setup.outB.state.world }
  let top : List Val :=
    setup.result :: (laidData.embed.frame setup.outB.state.cells).drop setup.g.sig.params.length ++
      setup.refs.reverse
  have topLen : top.length = 2 * setup.count + 1 := by
    simp only [top, List.cons_append, List.length_cons, List.length_append, List.length_drop,
      frameLen, List.length_reverse, setup.refsLen]
    omega
  exact
    writeBacks_runs ⟨setup.ctx, setup.count, top, setup.result, setup.st2⟩ rfl
      (setup.tys.drop laidData.j0) (setup.refs.drop laidData.j0) (setup.finals.drop laidData.j0)
      ⟨laidData.j0, laidData.st1, mid.push setup.result⟩
      ⟨topLen, by
        have := laid.split
        simp only [List.length_drop, setup.tysLen] at this ⊢
        omega, laid.isRef, runs_of_laid_refsAt setup laid⟩
      (runs_of_laid_finalsAt setup laid) laid.written
      (by simp only [mid, State.push, top, List.cons_append, List.append_assoc])

/-- A `Laid` witness yields both mid-state equivalence after the body and the post-body write-back
run. -/
private theorem runs_of_laid_post (setup : CallSetup) {laidData : LaidData}
    (laid : Laid setup laidData) : LaidPost setup laidData := by
  refine
    ⟨⟨?_, ?_, by
        simpa only [popN_world, unretOutcome, Outcome.value] using laid.ran.holds.world.symm⟩,
      runs_of_laid_writeBack setup laid⟩
  · rw [popN_signal]
    have hasResult := setup.hasResult
    simp only [unretOutcome, laid.ran.signal]
    cases hsig : setup.outB.signal <;>
      simp only [hsig, Signal.result, reduceCtorEq, Option.some.injEq] at hasResult <;>
      subst hasResult <;>
      simp only [Embed.signal, unretSignal, Embed.val_free laidData.embed _ setup.back.1,
        Outcome.value]
  · rw [popN_cells]
    simp only [unretOutcome, laid.low, List.append_assoc]
    rw [List.drop_append_of_le_length
        (by
          simpa only [Embed.frame_length, setup.outLen] using
            Nat.le_add_right setup.g.sig.params.length setup.count)]
    simp only [Outcome.value]

/-- The parameter-binding block followed by the transformed body runs to `popN` of
`unretOutcome laidData.outB'`. -/
private theorem runs_of_laid_params (setup : CallSetup)
    (hTransform : TransformSound setup.ctx setup.transform setup.g) {laidData : LaidData}
    (laid : Laid setup laidData) :
    Runs setup.ctx (bindParams setup.body' setup.count setup.g.sig.params setup.args 0 0)
      { setup.st with
        cells := (List.zipWith copy setup.tys setup.entry.targets).reverse ++ laidData.embed.below }
      (popN setup.g.sig.params.length (unretOutcome laidData.outB')) :=
  bindParams_runs
    ⟨setup.ctx, setup.body', unretOutcome laidData.outB', setup.count, setup.st.cells,
      laidData.embed, setup.refs⟩
    setup.g.sig.params setup.args setup.passed
    ⟨0, 0, setup.entry,
      { setup.st with
        cells :=
          (List.zipWith copy setup.tys setup.entry.targets).reverse ++ laidData.embed.below }⟩
    laid.args setup.entryFound (by rw [setup.targetsLen, Nat.zero_add])
    (by
      rw [laid.below, Nat.add_zero,
        List.drop_left'
          (by
            simp only [List.length_reverse, List.length_zipWith, setup.tysLen, setup.targetsLen,
              Nat.min_self])])
    setup.refsLen
    (by
      simp only [laid.below, List.length_append, List.length_reverse, List.length_zipWith,
        setup.tysLen, setup.targetsLen, setup.refsLen, Nat.min_self]
      omega)
    ((body_runs_with (run := ⟨setup.ctx, setup.g, setup.transform, setup.body', _, laidData.outB'⟩)
          hTransform setup.tail laid.runs laid.visits).congr
      ⟨by simp only [laid.frame, List.append_assoc], rfl⟩)

/-- The inner body-and-write-back block runs from the copies-above-below state to the popped
post-write-back outcome. -/
private theorem runs_of_laid_inner (setup : CallSetup)
    (hTransform : TransformSound setup.ctx setup.transform setup.g) {laidData : LaidData}
    (laid : Laid setup laidData) :
    let top :=
      setup.result ::
          (laidData.embed.frame setup.outB.state.cells).drop setup.g.sig.params.length ++
        setup.refs.reverse
    let mid : State :=
      { setup.st with
        cells :=
          (laidData.embed.frame setup.outB.state.cells).drop setup.g.sig.params.length ++
            setup.refs.reverse ++
            laidData.st1.cells
        world := setup.outB.state.world }
    Runs setup.ctx
      (if setup.tys.any writesBack then
        .letIn setup.g.sig.result
          (bindParams setup.body' setup.count setup.g.sig.params setup.args 0 0)
          (writeBacks setup.count setup.tys 0)
      else bindParams setup.body' setup.count setup.g.sig.params setup.args 0 0)
      { setup.st with
        cells := (List.zipWith copy setup.tys setup.entry.targets).reverse ++ laidData.embed.below }
      (Outcome.value setup.result
          { mid.push setup.result with cells := top ++ setup.st2.cells }).pop := by
  intro top mid
  have paramsRun := runs_of_laid_params setup hTransform laid
  have post := runs_of_laid_post setup laid
  have run :=
    runs_letIn (ty := setup.g.sig.result) (mid :=
      ⟨{ setup.st with
          cells :=
            (List.zipWith copy setup.tys setup.entry.targets).reverse ++ laidData.embed.below },
        setup.result, mid,
        .value setup.result { mid.push setup.result with cells := top ++ setup.st2.cells }⟩)
      (paramsRun.same post.midSame) post.writeRun
  rw [(laid.writeBacks setup.count).1, (laid.writeBacks setup.count).2]
  split
  · exact run
  · rename_i shared
    rw [writeBacks_shared _ _ (by simpa only [Bool.not_eq_true] using shared)] at run
    exact runs_of_letIn_var run

/-- A call with a `Laid` witness runs its entire substitute expression to the caller's
post-write-back state. -/
private theorem runs_of_laid (setup : CallSetup)
    (hTransform : TransformSound setup.ctx setup.transform setup.g) {laidData : LaidData}
    (laid : Laid setup laidData) :
    Runs setup.ctx
      (bindRefs
        (bindCopies
          (if setup.tys.any writesBack then
            .letIn setup.g.sig.result
              (bindParams setup.body' setup.count setup.g.sig.params setup.args 0 0)
              (writeBacks setup.count setup.tys 0)
          else bindParams setup.body' setup.count setup.g.sig.params setup.args 0 0)
          setup.count setup.tys)
        (refArgs setup.g.sig.params setup.args) 0)
      setup.st
      (.value setup.result
        { setup.st with
          cells := setup.st2.cells, world := setup.outB.state.world }) := by
  have innerRun := runs_of_laid_inner setup hTransform laid
  have copiesRun :=
    bindCopies_runs (count := setup.count) (base := setup.st) setup.tys setup.refs
      setup.entry.targets [] [] { setup.st with cells := setup.refs.reverse ++ setup.st.cells }
      (by rw [setup.tysLen, setup.refsLen]) (by rw [setup.targetsLen, setup.refsLen]) setup.passesK
      (by simp only [List.length_nil, Nat.zero_add, setup.refsLen])
      (by simp only [List.nil_append, List.append_nil])
      (innerRun.congr ⟨by simp only [laid.below], rfl⟩)
  have refsRun :=
    bindRefs_runs (refArgs setup.g.sig.params setup.args) 0 setup.refs setup.st
      (by simpa only [List.drop_zero] using setup.argsR) (copiesRun.congr ⟨rfl, rfl⟩)
  refine refsRun.same ?_
  rw [setup.countEq, setup.tysLen]
  refine
    ⟨by simp only [popN_signal, Outcome.pop, Outcome.value], ?_, by
      simp only [popN_world, Outcome.pop, State.pop, Outcome.value, State.push]⟩
  simp only [popN_cells, Outcome.pop, State.pop, Outcome.value, List.cons_append, List.tail_cons,
    List.drop_drop]
  exact
    (List.drop_left'
        (by
          simp only [List.length_append, List.length_drop, Embed.frame_length, setup.outLen,
            List.length_reverse, setup.refsLen]
          omega)).symm

/-- Raw unpacked facts from evaluating a call and the callee's `Fn.meaning`, extending `CallCore`
with checking and pre-filtering facts used to construct `CallSetup`. This is a mix of data and
proof. -/
private structure RawCall extends CallCore where
  /-- callable signatures in the module -/
  callable : List (String × Sig)
  /-- callee is checked in `ctx.env` -/
  checked : Inline.checked ctx.width callable g
  /-- `g` and its callees are ref-free -/
  free : ∀ sym ∈ g.name :: g.body.callees, RefFree (ctx.env sym)
  /-- call-site argument passing guarantees -/
  passes : ArgsPassed ctx.width st g.sig args
  /-- final values extracted from `outB.state` -/
  hasFinals : finalValues outB.state g.sig.params 0 = some finals
  /-- write-back produces `st2` -/
  written : st.writeBack g.sig.params vals finals = some st2

/-- The `CallSetup` assembled from unpacked call evaluation facts. -/
private abbrev RawCall.toSetup (raw : RawCall) : CallSetup :=
  let evalR := refArgs_eval raw.g.sig.params raw.args raw.vals raw.found
  let entT := entryCells_targets raw.g.sig.params raw.passed 0 raw.entry raw.entryFound
  let valsLen := passArgs_length raw.passedFound
  let passedTys := (refArgs_passed raw.g.sig.params raw.vals raw.passed raw.passedFound).1
  let tys := (refArgs raw.g.sig.params raw.vals).map (·.1)
  let refs := (refArgs raw.g.sig.params raw.vals).map (·.2)
  let count := (refArgs raw.g.sig.params raw.vals).length
  let targetsLen : raw.entry.targets.length = count := by
    rw [entT.1, List.length_map, ← List.length_map (f := (·.1)), ← passedTys, List.length_map]
  { raw.toCallCore with
    tys, refs, count, targetsAre := entT.1, paramsLen := entT.2, tysIs := rfl, passedTys,
    tysLen := by simp [tys, count], refsLen := by simp [refs, count], targetsLen,
    targetsFree := fun v member => by
      rw [entT.1, List.mem_map] at member
      obtain ⟨pair, member, rfl⟩ := member
      exact
        raw.passedFree pair.2
          (List.mem_of_getElem?
            (refArgs_getElem raw.g.sig.params raw.passed _ pair.1 pair.2
                (List.getElem?_of_mem member).choose_spec).choose_spec.2),
    passesK := fun k ty rVal tVal tyAt rAt tAt =>
      refArgs_passes (callArgs :=
        ⟨raw.ctx.width, raw.st, raw.g.sig, raw.args, raw.vals, raw.passed⟩)
        ⟨raw.found, raw.passes, raw.passedFound⟩ (refArg := ⟨k, ty, rVal, tVal⟩)
        (pair_of_maps (p := (ty, rVal)) tyAt rAt)
        (pair_of_maps (p := (ty, tVal)) (by rwa [← passedTys]) (by rwa [entT.1] at tAt)),
    movable :=
      ⟨fun sym member => raw.free sym (.tail _ member), fun visit member =>
        fnVisits_pass (world := raw.st.world)
          ⟨raw.checked.1, raw.checked.2, raw.passedFree, fun sym m => raw.free sym (.tail _ m)⟩
          visit (by simpa only [Borrow.NoAlias.fnVisits, raw.entryFound] using member)⟩,
    outLen := by
      simpa only [List.length_append, List.length_reverse, entT.2, targetsLen] using
        Exp.eval_length raw.ctx raw.g.body _ _ raw.ranB,
    finalsAre := by
      simpa only [tys,
        ← finalValues_refArgs raw.outB.state raw.g.sig.params raw.vals 0 valsLen.symm] using
        raw.hasFinals,
    writtenR := by
      simpa only [tys, refs,
        ← writeBack_refArgs raw.st raw.g.sig.params raw.vals raw.finals valsLen.symm] using
        raw.written,
    argsR := by simpa only [List.map_map] using evalR.1,
    countEq := by simpa only [List.length_map] using congrArg List.length evalR.2 }

/-- Decomposed witness for a successful `substituteFnWith` invocation. This is proof-only
evidence. -/
private structure SubstituteFnInv (transform : Exp → Exp) (g : Fn) (args : List Atom)
    (e body' : Exp) : Prop where
  /-- the callee's parameters pass `paramsRefusal` -/
  shapeOk : paramsRefusal false g.sig.params = none
  /-- the callee's body is in scope of its parameters -/
  scope : inScope g.sig.params.length g.body = true
  /-- `tailValue` of the transformed body produces `body'` -/
  tail : tailValue (transform g.body) = some body'
  /-- `e` equals the substitute built around `body'` -/
  eq :
    let refs := refArgs g.sig.params args
    let tys := refs.map (·.1)
    let call := bindParams body' refs.length g.sig.params args 0 0
    let body :=
      if tys.any writesBack then .letIn g.sig.result call (writeBacks refs.length tys 0) else call
    e = bindRefs (bindCopies body refs.length tys) refs 0

/-- A successful `substituteFnWith` call guarantees parameter shape, body scope, tail-value
conversion, and the substitute expression's form. -/
private theorem substituteFnWith_inv {transform : Exp → Exp} {g : Fn} {args : List Atom} {e : Exp}
    (h : substituteFnWith transform g args = some e) :
    ∃ body', SubstituteFnInv transform g args e body' := by
  simp only [substituteFnWith, Option.bind_eq_bind] at h
  obtain ⟨_, hGuard, hBody⟩ := Option.bind_eq_some_iff.mp h
  have fits := guard_some hGuard
  simp only [Bool.and_eq_true, beq_iff_eq] at fits
  obtain ⟨shapeOk, scope⟩ := refusal_none fits.2
  cases hTail : tailValue (transform g.body) with
  | none => simp only [hTail, Option.bind_none, reduceCtorEq] at hBody
  | some
    body' =>
    simp only [hTail, Option.bind_some, Option.pure_def, Option.some.injEq] at hBody
    exact ⟨body', shapeOk, scope, hTail, hBody.symm⟩

/-- A substitute runs as the call it replaces. The substitute binds the arguments passed by
reference, the copies of the references' targets and the parameters, which lays out the callee's
entry cells above the arguments, with a slice's target cell the window onto the caller's array,
so the callee's body runs as in the call by `eval_embed`. Its value and final values hold no
reference, so they do not move. The body writes a slice's elements in place, as the call writes
them back first, and the write-back assigns the other final values, which the copies hold,
through the references as the call writes them back. -/
private theorem call_statement : Call.Statement := by
  intro ctx callable transform g checked means free hTransform args e sub st out passes ran
  obtain ⟨body', subInv⟩ := substituteFnWith_inv sub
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
  let core : CallCore :=
    ⟨ctx, st, g, transform, args, vals, passed, entry, outB, result, finals, st2, body',
      subInv.tail, subInv.scope, found, passedFound, passedFree, back, entryFound, ranB, hasResult⟩
  let raw : RawCall := ⟨core, callable, checked, free, passes, hasFinals, written⟩
  let setup : CallSetup := raw.toSetup
  have sameTys := (refArgs_eval g.sig.params args vals found).2
  have countEq : (refArgs g.sig.params args).length = setup.count := setup.countEq
  rw [subInv.eq, sameTys, countEq]
  rcases refusal_shape false g.sig.params vals subInv.shapeOk with allRef | sliceCase
  · obtain ⟨laidData, laid⟩ := laid_of_allRef setup allRef
    exact (runs_of_laid setup hTransform laid).same ⟨rfl, rfl, rfl⟩ st (State.Same.refl st)
  · obtain ⟨t0, restTys, lead⟩ := sliceCase.2
    obtain ⟨laidData, laid⟩ := laid_of_slice setup lead
    exact (runs_of_laid setup hTransform laid).same ⟨rfl, rfl, rfl⟩ st (State.Same.refl st)

/-- The inliner keeps the meaning of a function, by `statement_of_call`. -/
public theorem statement : Statement :=
  statement_of_call call_statement

end Millipede.Inline
