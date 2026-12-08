module

public import Millipede.Compile.InlineFrame

/-!
# A substitute runs as its call

`call_statement` proves `Inline.Call.Statement`, so `statement` proves `Inline.Statement`. The
substitute for a call binds each reference argument, a copy of the value each points at and the
parameters, runs the callee's body and assigns the copies back. The proof follows it in that
order. `bindRefs_runs`, `bindCopies_runs` and `bindParams_runs` show that the bindings push the
values the call passes, laid out as the callee's entry cells above the caller's cells, so the
body runs as the callee does by `eval_raise`. `writeBacks_runs` shows that the assignments after
the body write the final values back as `Core.State.writeBack` does.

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

theorem runs_of_eval {ctx : Ctx} {e : Exp} {st : State} {out : Core.Outcome}
    (ran : e.eval ctx st = some out) : Runs ctx e st out :=
  fun _ same => Exp.eval_same same ran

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

/-! ## Variables and cells above others -/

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

theorem cellAt_above {st : State} {above : List Val} {level : Nat} (lt : level < st.cells.length) :
    ({ st with cells := above ++ st.cells } : State).cellAt level = st.cellAt level := by
  simp only [State.cellAt, List.length_append, ite_eq_left lt, ite_eq_left (by omega : level <
    above.length + st.cells.length)]
  rw [List.getElem?_append_right (by omega)]; congr 1; omega

theorem root_lt {st : State} {path : Path} {v : Val} (h : st.get path = some v) :
    path.root < st.cells.length := by
  simp only [State.get] at h
  split at h
  · rename_i found
    simp only [State.cellAt] at found
    split at found <;> first | assumption | cases found
  · cases h

/-- A path into the cells below reads the same value with more cells above them. -/
theorem get_above {s st : State} {above : List Val} {path : Path} {v : Val}
    (cells : s.cells = above ++ st.cells) (h : st.get path = some v) : s.get path = some v := by
  have same : s.cellAt path.root = st.cellAt path.root := by
    rw [show s.cellAt path.root = ({ st with cells := above ++ st.cells } : State).cellAt path.root
      by simp only [State.cellAt, cells]]
    exact cellAt_above (root_lt h)
  simp only [State.get, same]; exact h

/-- A path into the cells below writes them alike with more cells above them. -/
theorem set_above {s st st' : State} {above : List Val} {path : Path} {v : Val}
    (cells : s.cells = above ++ st.cells) (h : st.set path v = some st') :
    s.set path v = some { s with cells := above ++ st'.cells } := by
  have lt : path.root < st.cells.length := by
    simp only [State.set] at h
    split at h
    · rename_i found
      simp only [State.cellAt] at found
      split at found <;> first | assumption | cases found
    · cases h
  have same : s.cellAt path.root = st.cellAt path.root := by
    rw [show s.cellAt path.root = ({ st with cells := above ++ st.cells } : State).cellAt path.root
      by simp only [State.cellAt, cells]]
    exact cellAt_above lt
  simp only [State.set, same] at h ⊢
  split at h <;> try cases h
  split at h <;> cases h
  simp only [cells, List.length_append, Option.some.injEq, State.mk.injEq, and_true]
  rw [show above.length + st.cells.length - 1 - path.root =
    above.length + (st.cells.length - 1 - path.root) by omega, List.set_append_right _ _ (by omega)]
  simp

/-! ## The bindings before the body -/

/-- The `let`s of the reference arguments, the first under `k` bindings, push the arguments'
values in order. -/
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

/-- The `let`s of the copies push the values the references point at in order. Each copy reads
through the reference `count` bindings down, the next reference after the copies made. -/
theorem bindCopies_runs {ctx : Ctx} {rest : Exp} {out : Core.Outcome} {count : Nat}
    {base : State} :
    ∀ (tys : List Ty) (paths : List Path) (targets copies mid : List Val) (st : State),
      tys.length = paths.length → paths.mapM base.get = some targets →
      copies.length + paths.length = count →
      st.cells = copies ++ (paths.map .ref).reverse ++ mid ++ base.cells →
      Runs ctx rest { st with cells := targets.reverse ++ st.cells } out →
      Runs ctx (bindCopies rest count tys) st (popN tys.length out)
  | [], [], targets, _, _, st, _, found, _, _, runs => by
    cases found; exact runs.congr rfl rfl
  | ty :: tys, path :: paths, targets, copies, mid, st, lengths, found, counted, cells, runs => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at found
    obtain ⟨target, got, targets', rest', rfl⟩ := found
    simp only [List.length_cons, Nat.add_right_cancel_iff] at lengths
    have ref : st.cells[count - 1]? = some (.ref path) := by
      rw [cells, List.map_cons, List.reverse_cons]
      simp only [List.append_assoc, List.length_cons] at counted ⊢
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
      simp only [List.length_reverse, List.length_map]
      rw [show count - 1 - copies.length - paths.length = 0 by omega]; rfl
    refine runs_letIn (runs_value ?_) (bindCopies_runs tys paths targets' (target :: copies)
      (.ref path :: mid) (st.push target) lengths rest' (by simp at counted ⊢; omega)
      (by simp [State.push, cells]) ?_)
    · simp only [Exp.eval, resolve_deref ref]
      rw [get_above (s := st) (above := copies ++ (List.map Val.ref (path :: paths)).reverse ++ mid)
        (by simp [cells]) got]; rfl
    · exact runs.congr (by simp [State.push]) rfl

/-- The arguments a substitute binds as its parameters: no parameter is a slice, and each
parameter passed by value has an argument whose value in the caller's cells `base` is the value
passed, which holds no reference. This is a `Prop`. -/
def ArgsAt (width : Width) (base : List Val) : List Ty → List Atom → List Val → Prop
  | ty :: tys, a :: as, v :: vs =>
    passable ty = true ∧ (ty.isByRef = false → a.eval width base = some v ∧ refFree v = true) ∧
      ArgsAt width base tys as vs
  | [], [], [] => True
  | _, _, _ => False

theorem argsAt_of {width : Width} {base : List Val} {any : State} :
    ∀ (tys : List Ty) (as : List Atom) (vs passed : List Val),
      as.mapM (Atom.eval width base) = some vs → any.passArgs tys vs = some passed →
      (∀ v ∈ passed, refFree v = true) → tys.all passable = true →
      ArgsAt width base tys as passed
  | [], [], vs, passed, found, passedFound, _, _ => by
    simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at found; subst found
    cases passed <;> simp_all [State.passArgs, ArgsAt]
  | ty :: tys, a :: as, vs, passed, found, passedFound, free, all => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at found
    obtain ⟨v, value, vs', more, rfl⟩ := found
    simp only [State.passArgs] at passedFound
    split at passedFound <;> try cases passedFound
    rename_i here later one rest
    simp only [List.all_cons, Bool.and_eq_true] at all
    simp only [List.mem_cons, forall_eq_or_imp] at free
    refine ⟨all.1, fun byValue => ?_, argsAt_of tys as vs' later more rest free.2 all.2⟩
    simp only [State.passArg, byValue, Option.some.injEq] at one
    exact ⟨one ▸ value, one ▸ free.1⟩
  | [], _ :: _, _, _, found, passedFound, _, _ | _ :: _, [], _, _, found, passedFound, _, _ => by
    simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at found
    first
      | (obtain ⟨_, _, _, _, rfl⟩ := found; simp [State.passArgs] at passedFound)
      | (subst found; simp [State.passArgs] at passedFound)

theorem entryCells_value {ty : Ty} {tys : List Ty} {v : Val} {vs : List Val} {next : Nat}
    (byValue : ty.isByRef = false) : entryCells (ty :: tys) (v :: vs) next =
      (entryCells tys vs next).map fun later => ⟨v :: later.params, later.targets⟩ := by
  cases ty <;> simp_all [entryCells, Ty.isByRef]

/-- The `let`s of the parameters push the callee's entry cells, moved up above `m` cells. A
parameter passed by reference, the `j`th, borrows its copy, which sits at level `m + j`, and any
other parameter is bound to its argument, read in the caller's cells below the references and
their copies. -/
theorem bindParams_runs {ctx : Ctx} {body : Exp} {out : Core.Outcome} {count m : Nat}
    {base : List Val} :
    ∀ (tys : List Ty) (as : List Atom) (passed : List Val) (i j : Nat) (entry : EntryCells)
      (st : State),
      ArgsAt ctx.width base tys as passed → entryCells tys passed j = some entry →
      j + entry.targets.length = count →
      st.cells.drop (2 * count + i) = base ∧ st.cells.length = i + count + m →
      Runs ctx body { st with cells := (entry.params.map (liftVal m)).reverse ++ st.cells } out →
      Runs ctx (bindParams body count tys as i j) st (popN tys.length out)
  | [], [], [], _, _, entry, st, _, found, _, _, runs => by
    cases found; exact runs.congr rfl rfl
  | ty :: tys, a :: as, v :: vs, i, j, entry, st, ⟨fits, byValue, args⟩, found, counted, frame,
      runs => by
    simp only [bindParams]
    by_cases byRef : ty.isByRef
    · -- a reference parameter borrows its copy, at level `m + j`
      obtain ⟨exclusive, target, rfl⟩ : ∃ exclusive target, ty = .ref exclusive target := by
        cases ty <;> simp_all [passable, Ty.isByRef]
      simp only [entryCells, Option.map_eq_some_iff] at found
      obtain ⟨later, found', rfl⟩ := found
      simp only [List.length_cons] at counted
      simp only [byRef, ↓reduceIte]
      refine runs_letIn (v := liftVal m (.ref ⟨j, []⟩)) (runs_value ?_)
        (bindParams_runs (m := m) tys as vs (i + 1) (j + 1) later (st.push _) args found'
          (by omega) ⟨by rw [← Nat.add_assoc]; exact frame.1, by simp [State.push]; omega⟩ ?_)
      · simp only [Exp.eval, Place.resolve, ite_eq_left (by omega : count + i - j - 1 <
          st.cells.length), Option.map_some, liftVal, liftPath]
        congr 4; omega
      · exact runs.congr (by simp [State.push]) rfl
    · -- any other parameter is bound to its argument, which does not move
      simp only [Bool.not_eq_true] at byRef
      rw [entryCells_value byRef, Option.map_eq_some_iff] at found
      obtain ⟨later, found', rfl⟩ := found
      obtain ⟨value, free⟩ := byValue byRef
      simp only [byRef, Bool.false_eq_true, ↓reduceIte]
      refine runs_letIn (runs_value ?_)
        (bindParams_runs (m := m) tys as vs (i + 1) j later (st.push v) args found' counted
          ⟨by rw [← Nat.add_assoc]; exact frame.1, by simp [State.push]; omega⟩ ?_)
      · simp only [Exp.eval, shiftAtom_eval, frame.1, value, Option.map_some]
      · exact runs.congr (by simp [State.push, liftVal_free _ _ free]) rfl
  | [], _ :: _, _, _, _, _, _, args, _, _, _, _ | [], [], _ :: _, _, _, _, _, args, _, _, _, _
  | _ :: _, [], _, _, _, _, _, args, _, _, _, _
  | _ :: _, _ :: _, [], _, _, _, _, args, _, _, _, _ =>
    by simp [ArgsAt] at args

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
reference of types `tys` on: above the caller's cells lie `top`, the body's value, the `count`
copies and the `count` references, and the references `refs` are the arguments, each a reference
to a path. This is proof-only evidence. -/
structure WriteBackAt (count : Nat) (top : List Val) (tys : List Ty) (refs : List Val) (j : Nat) :
    Prop where
  /-- `top` holds the value, the copies and the references -/
  length : top.length = 2 * count + 1
  /-- the references from the `j`th on are the last -/
  counted : j + tys.length = count
  /-- every type is passed by reference -/
  byRef : ∀ ty ∈ tys, ty.isByRef = true
  /-- each argument is a reference, kept in `top` -/
  refs : ∀ k r, refs[k]? = some r → (∃ path, r = .ref path) ∧ top[2 * count - (j + k)]? = some r

theorem WriteBackAt.next {count j : Nat} {top refs : List Val} {ty : Ty} {tys : List Ty} {r : Val}
    (at' : WriteBackAt count top (ty :: tys) (r :: refs) j) :
    WriteBackAt count top tys refs (j + 1) :=
  ⟨at'.length, by have := at'.counted; simp at this; omega,
    fun ty member => at'.byRef ty (.tail _ member),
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
    simp only [finalValues, at'.byRef ty (.head _), ↓reduceIte] at found
    simp only [writeBacks]
    split
    · -- an exclusive reference: its copy is read and assigned through it
      rename_i exclusive
      simp only [exclusive, ↓reduceIte] at found
      split at found <;> try cases found
      rename_i final finals' copy more
      simp only [State.writeBack, exclusive, ↓reduceIte, State.writeArg] at written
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
    · rename_i shared
      simp only [shared, Bool.false_eq_true, ↓reduceIte] at found
      simp only [State.writeBack, shared, Bool.false_eq_true, ↓reduceIte] at written
      exact writeBacks_runs value tys refs finals (j + 1) cur cur' s at'.next found written cells

/-! ## The call's arguments, entry cells and final values -/

theorem isByRef_of_exclusive {ty : Ty} (h : ty.isExclusive = true) : ty.isByRef = true := by
  cases ty <;> simp_all [Ty.isExclusive, Ty.isByRef]

/-- The reference arguments evaluate to the values of the reference parameters. -/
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

theorem refArgs_byRef : ∀ (tys : List Ty) (vs : List Val),
    ∀ ty ∈ (refArgs tys vs).map (·.1), ty.isByRef = true
  | [], _ | _ :: _, [] => by simp [refArgs]
  | ty :: tys, v :: vs => by
    simp only [refArgs]
    split <;> simp_all [refArgs_byRef tys vs]

/-- A call writes back only through its reference arguments. -/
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

/-- The final values of a function come only from its reference parameters. -/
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

/-- What the values a call passes give its substitute: the values of the reference parameters
are references to paths that hold the callee's target cells, one for each, the targets are values
passed, and the call has one argument and one entry cell for each parameter. This is proof-only
evidence. -/
structure RefsFound (st : State) (tys : List Ty) (vals passed : List Val) (entry : EntryCells) :
    Prop where
  /-- the reference arguments are references to paths that hold the targets -/
  paths : ∃ paths : List Path, (refArgs tys vals).map (·.2) = paths.map .ref ∧
    paths.mapM st.get = some entry.targets
  /-- one target for each reference parameter -/
  targets : entry.targets.length = (refArgs tys vals).length
  /-- one argument and one entry cell for each parameter -/
  lengths : vals.length = tys.length ∧ entry.params.length = tys.length
  /-- the targets are values passed -/
  passed : ∀ v ∈ entry.targets, v ∈ passed

/-- The values passed for the reference parameters are references, to paths that hold the
callee's target cells, when no parameter is a slice. -/
theorem refs_targets {st : State} : ∀ (tys : List Ty) (vals passed : List Val) (next : Nat)
    (entry : EntryCells), tys.all passable = true →
    (∀ (i : Nat) (exclusive : Bool) (target : Ty) (v : Val),
      tys[i]? = some (.ref exclusive target) →
      vals[i]? = some v → ∃ path, v = .ref path) →
    st.passArgs tys vals = some passed → entryCells tys passed next = some entry →
    RefsFound st tys vals passed entry
  | [], [], [], _, entry, _, _, _, found => by
    simp only [entryCells, Option.some.injEq] at found; subst found
    exact ⟨⟨[], by simp [refArgs]⟩, by simp [refArgs], by simp, by simp⟩
  | ty :: tys, v :: vs, passed, next, entry, all, refs, passedFound, found => by
    simp only [List.all_cons, Bool.and_eq_true] at all
    simp only [State.passArgs] at passedFound
    split at passedFound <;> try cases passedFound
    rename_i here later one rest
    have refs' : ∀ (i : Nat) (exclusive : Bool) (target : Ty) (v : Val),
        tys[i]? = some (.ref exclusive target) → vs[i]? = some v → ∃ path, v = .ref path :=
      fun i exclusive target v isRef found => refs (i + 1) exclusive target v (by simpa using isRef)
        (by simpa using found)
    by_cases byRef : ty.isByRef
    · obtain ⟨exclusive, target, rfl⟩ : ∃ exclusive target, ty = .ref exclusive target := by
        cases ty <;> simp_all [passable, Ty.isByRef]
      obtain ⟨path, rfl⟩ := refs 0 exclusive target v rfl rfl
      simp only [State.passArg, Ty.isByRef] at one
      simp only [entryCells, Option.map_eq_some_iff] at found
      obtain ⟨entry', found', rfl⟩ := found
      obtain ⟨⟨paths, isPaths, got⟩, targets, lengths, passed'⟩ :=
        refs_targets tys vs later (next + 1) entry' all.2 refs' rest found'
      refine ⟨⟨path :: paths, ?_, ?_⟩, by simp [refArgs, Ty.isByRef, targets], by simp [lengths],
        by simpa using fun v member => List.mem_cons_of_mem _ (passed' v member)⟩
      · simp [refArgs, Ty.isByRef, isPaths]
      · simp [one, got]
    · simp only [Bool.not_eq_true] at byRef
      simp only [State.passArg, byRef, Option.some.injEq] at one; subst one
      rw [entryCells_value byRef, Option.map_eq_some_iff] at found
      obtain ⟨entry', found', rfl⟩ := found
      obtain ⟨⟨paths, isPaths, got⟩, targets, lengths, passed'⟩ :=
        refs_targets tys vs later next entry' all.2 refs' rest found'
      exact ⟨⟨paths, by simp [refArgs, byRef, isPaths], got⟩, by simp [refArgs, byRef, targets],
        by simp [lengths], fun v member => .tail _ (passed' v member)⟩
  | [], _ :: _, _, _, _, _, _, h, _ | _ :: _, [], _, _, _, _, _, h, _ => by
    simp [State.passArgs] at h
  | [], [], _ :: _, _, _, _, _, h, _ => by simp [State.passArgs] at h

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
    tys.any (·.isExclusive) = false → writeBacks count tys j = .atom (.var 0)
  | [], _, _ => rfl
  | ty :: tys, j, shared => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at shared
    simp only [writeBacks, shared.1, Bool.false_eq_true, ↓reduceIte]
    exact writeBacks_shared tys (j + 1) shared.2

/-- The cells above the body's value, the targets' cells of a frame moved up, hold the moved
values of the frame's cells, counted from level 0 of the frame. -/
theorem cellAt_top {frame : State} {value : Val} {rest : List Val} {f : Val → Val}
    {params count level : Nat} (frameLen : frame.cells.length = params + count)
    (lt : level < count) :
    (⟨(value :: (frame.cells.drop params).map f ++ rest).take (count + 1), [], 0⟩ : State).cellAt
      level = (frame.cellAt level).map f := by
  have taken : (value :: (frame.cells.drop params).map f ++ rest).take (count + 1) =
      [value] ++ (frame.cells.drop params).map f := by
    simp only [List.cons_append, List.take_succ_cons]
    rw [List.take_left' (by simp [frameLen])]; rfl
  rw [taken, cellAt_above (st := ⟨(frame.cells.drop params).map f, [], 0⟩)
    (by simp [frameLen]; omega)]
  simp only [State.cellAt, List.length_map, List.length_drop, frameLen, List.getElem?_map,
    List.getElem?_drop]
  rw [ite_eq_left (by omega), ite_eq_left (by omega)]; congr 2; omega

/-- The references below the copies are found `2 * count` cells down from the body's value. -/
theorem getElem_top {value : Val} {copies : List Val} {refs : List Val} {count k : Nat}
    (copiesLen : copies.length = count) (refsLen : refs.length = count) (lt : k < count) :
    (value :: copies ++ refs.reverse)[2 * count - k]? = refs[k]? := by
  rw [show 2 * count - k = (count + 1) + (count - 1 - k) by omega,
    List.getElem?_append_right (by simp [copiesLen])]
  simp only [List.length_cons, copiesLen]
  rw [List.getElem?_reverse (by omega), refsLen]
  congr 1; omega

/-! ## The substitute -/

/-- A term that runs to an outcome runs to any outcome with the same signal, cells and world. -/
theorem Runs.same {ctx : Ctx} {e : Exp} {st : State} {a b : Core.Outcome}
    (runs : Runs ctx e st a) (same : b.Same a) : Runs ctx e st b := by
  intro st' sameSt
  obtain ⟨o, ran, sameO⟩ := runs st' sameSt
  exact ⟨o, ran, same.trans sameO⟩

/-- The body with its tail `return`s made values runs higher in the store, ending normally where
the body returned. -/
theorem body_runs {ctx : Ctx} {body body' : Exp} {st : State} {out : Core.Outcome}
    {below : List Val} (tail : tailValue body = some body') (movable : Movable ctx body.callees
      (Borrow.NoAlias.visits ctx body st)) (ran : body.eval ctx st = some out) :
    Runs ctx body' (st.raise below) (unretOutcome (out.raise below)) := by
  intro st' same
  obtain ⟨o, ran', sameO⟩ := Exp.eval_same same (eval_raise ctx below body st out movable ran)
  exact ⟨unretOutcome o, by rw [tailValue_eval ctx body body' st' tail, ran']; rfl,
    congrArg unretSignal sameO.1, sameO.2⟩

/-- **A substitute runs as the call it replaces.** The substitute binds the reference arguments,
the copies of their targets and the parameters, which lays out the callee's entry cells above
the references, so the callee's body runs as in the call, moved up by `eval_raise`. Its value
and final values hold no reference, so they do not move, and the write-back assigns the final
values, which the copies hold, through the references as the call writes them back. -/
theorem call_statement : Call.Statement := by
  intro ctx callable g checked means free args e sub st out passes ran
  -- the substitute's parts
  simp only [substituteFn, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at sub
  obtain ⟨_, fits, body', tail, rfl⟩ := sub
  have fits := guard_some fits
  simp only [Bool.and_eq_true, beq_iff_eq] at fits
  -- the call: the arguments, the values passed, the callee's run and the write-back
  simp only [Exp.eval] at ran
  split at ran <;> try cases ran
  rename_i vals found
  split at ran <;> try cases ran
  rename_i passed passedFound
  split at ran <;> try cases ran
  rename_i r called
  obtain ⟨st2, written, rfl⟩ := Option.map_eq_some_iff.mp ran
  have refsAre := (passes vals found).1
  have passedFree := (passes vals found).2 passed passedFound
  have back := free g.name (.head _) passed st.world r passedFree called
  simp only [Ctx.call, means, Fn.meaning] at called
  split at called <;> try cases called
  rename_i entry entryFound
  split at called <;> try cases called
  rename_i outB ranB
  split at called <;> try cases called
  rename_i result finals hasResult hasFinals
  simp only at written back ⊢
  -- the reference arguments, their targets and the lengths
  obtain ⟨argsR, sameTys⟩ := refArgs_eval g.sig.params args vals found
  obtain ⟨⟨paths, isPaths, got⟩, targetsLen, ⟨valsLen, paramsLen⟩, targetsPassed⟩ :=
    refs_targets g.sig.params vals passed 0 entry fits.2 refsAre passedFound entryFound
  have countEq : (refArgs g.sig.params args).length = (refArgs g.sig.params vals).length := by
    simpa using congrArg List.length sameTys
  have pathsLen : paths.length = (refArgs g.sig.params vals).length := by
    simpa using (congrArg List.length isPaths).symm
  rw [sameTys, countEq]
  rw [isPaths] at argsR
  generalize countIs : (refArgs g.sig.params vals).length = count at *
  generalize tysIs : (refArgs g.sig.params vals).map (·.1) = tys
  have tysLen : tys.length = count := by rw [← tysIs, List.length_map, countIs]
  have byRef : ∀ ty ∈ tys, ty.isByRef = true := tysIs ▸ refArgs_byRef _ _
  have targetsFree : ∀ v ∈ entry.targets, refFree v = true :=
    fun v member => passedFree v (targetsPassed v member)
  -- the callee's body runs above the references and the caller's cells
  let below : List Val := (paths.map .ref).reverse ++ st.cells
  have movable : Movable ctx g.body.callees (Borrow.NoAlias.visits ctx g.body
      { cells := entry.params.reverse ++ entry.targets.reverse, world := st.world, steps := 0 }) :=
    ⟨fun sym member => free sym (.tail _ member), fun visit member => fnVisits_pass
      (world := st.world)
      ⟨checked.1, checked.2, passedFree, fun sym member => free sym (.tail _ member)⟩
      visit (by simp only [Borrow.NoAlias.fnVisits, entryFound]; exact member)⟩
  have outLen := Exp.eval_length ctx g.body _ _ ranB
  simp only [List.length_append, List.length_reverse, paramsLen, targetsLen] at outLen
  have paramsRun := bindParams_runs (body := body') (count := count) (m := below.length)
    g.sig.params args passed 0 0 entry { st with cells := entry.targets.reverse ++ below }
    (argsAt_of (any := st) g.sig.params args vals passed found passedFound passedFree fits.2)
    entryFound (by simp [targetsLen])
    ⟨by simp only [below, ← List.append_assoc]
        exact List.drop_left' (by simp [targetsLen, pathsLen]; omega),
      by simp [below, targetsLen, pathsLen]⟩
    ((body_runs (below := below) tail movable ranB).congr
      (by simp [State.raise, liftVals_free' targetsFree]) rfl)
  -- after the parameters' scopes, the copies hold the final values above the references
  let mid : State :=
    { st with
      cells := (outB.state.cells.drop g.sig.params.length).map (liftVal below.length) ++ below
      world := outB.state.world }
  have midSame : (Outcome.value result mid).Same
      (popN g.sig.params.length (unretOutcome (outB.raise below))) := by
    refine ⟨?_, ?_, by rw [popN_world]; rfl⟩
    · rw [popN_signal]
      obtain ⟨signal, s⟩ := outB
      cases signal <;> simp only [Signal.result, reduceCtorEq, Option.some.injEq] at hasResult <;>
        subst hasResult <;> simp [unretOutcome, Outcome.raise, liftSignal, unretSignal,
          liftVal_free _ _ back.1, Outcome.value]
    · rw [popN_cells]
      simp [mid, unretOutcome, Outcome.raise, State.raise, List.drop_append_of_le_length
        (by simp [outLen] : g.sig.params.length ≤ (outB.state.cells.map _).length), List.map_drop,
        Outcome.value]
  -- the write-back writes the final values back through the references
  let top : List Val := result :: (outB.state.cells.drop g.sig.params.length).map
    (liftVal below.length) ++ (paths.map .ref).reverse
  have topLen : top.length = 2 * count + 1 := by simp [top, outLen, pathsLen]; omega
  have finalsAt : finalValues ⟨top.take (count + 1), [], 0⟩ tys 0 = some finals := by
    have mapped := finalValues_map (a := outB.state) (b := ⟨top.take (count + 1), [], 0⟩)
      (f := liftVal below.length) tys 0 finals byRef
      (fun level _ high => cellAt_top outLen (by omega))
      (by rw [← tysIs, ← finalValues_refArgs _ _ _ _ (by rw [valsLen])]; exact hasFinals)
    rwa [liftVals_free' back.2] at mapped
  have refsAt : ∀ k r, (paths.map Val.ref)[k]? = some r →
      (∃ path, r = .ref path) ∧ top[2 * count - (0 + k)]? = some r := by
    intro k r found
    have lt : k < count := by
      have := (List.getElem?_eq_some_iff.mp found).1; simp [pathsLen] at this; omega
    refine ⟨?_, by rw [Nat.zero_add, getElem_top (by simp [outLen]) (by simp [pathsLen]) lt, found]⟩
    simp only [List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨path, _, rfl⟩ := found
    exact ⟨path, rfl⟩
  have writeRun := writeBacks_runs (ctx := ctx) (count := count) (top := top) (v := result) rfl
    tys (paths.map .ref) finals 0 st st2 (mid.push result)
    ⟨topLen, by simp [tysLen], byRef, refsAt⟩ finalsAt
    (by rw [← isPaths, ← tysIs, ← writeBack_refArgs _ _ _ _ (by rw [valsLen])]; exact written)
    (by simp [mid, State.push, top, below])
  -- the body's value is bound, and is the substitute's when nothing is written back
  let after : Core.Outcome :=
    (Outcome.value result { mid.push result with cells := top ++ st2.cells }).pop
  have innerRun : Runs ctx (if tys.any (·.isExclusive) then .letIn g.sig.result
      (bindParams body' count g.sig.params args 0 0) (writeBacks count tys 0)
      else bindParams body' count g.sig.params args 0 0)
      { st with cells := entry.targets.reverse ++ below } after := by
    have run := runs_letIn (ty := g.sig.result) (paramsRun.same midSame) writeRun
    split
    · exact run
    · rename_i shared
      rw [writeBacks_shared tys 0 (by simpa using shared)] at run
      exact runs_of_letIn_var run
  -- the copies and the references are bound before
  have copiesRun := bindCopies_runs (count := count) (base := st) tys paths entry.targets [] []
    { st with cells := (paths.map .ref).reverse ++ st.cells } (by rw [tysLen, pathsLen]) got
    (by simp [pathsLen]) (by simp) (innerRun.congr (by simp [below]) rfl)
  have refsRun := bindRefs_runs (refArgs g.sig.params args) 0 (paths.map .ref) st
    (by simpa using argsR) (copiesRun.congr (by simp) rfl)
  refine refsRun.same ?_ st (State.Same.refl st)
  rw [countEq, tysLen]
  refine ⟨by simp [popN_signal, after, Outcome.pop, Outcome.value], ?_,
    by simp [popN_world, after, Outcome.pop, Outcome.value, mid, State.push, State.pop]⟩
  have tailCells : (top ++ st2.cells).tail =
      ((outB.state.cells.drop g.sig.params.length).map (liftVal below.length) ++
        (paths.map .ref).reverse) ++ st2.cells := by simp [top]
  simp only [popN_cells, after, Outcome.pop, State.pop, Outcome.value, tailCells, List.drop_drop]
  rw [List.drop_left' (by simp [outLen, pathsLen])]

/-- **The inliner keeps the meaning of a function**, by `statement_of_call`. -/
theorem statement : Statement := statement_of_call call_statement

end Millipede.Inline
