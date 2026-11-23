import Millipede.Compile.Linearize
import Std.Data.HashMap

/-!
# Compiled evaluation of `linearize`

`linearize` keeps the functions made so far in a list and finds an equal function by scanning
it, which takes time quadratic in the number of functions. The compiled code instead keeps them
in an array, with a hash map from each function to its index, so that a call site costs time
proportional to its callee's size. `linearizeFast` is that version, and a `@[csimp]` lemma proves
it equal to `linearize`, so the compiler runs it wherever `linearize` is called, while proofs and
kernel evaluation see the list version.
-/

namespace Millipede.Lin

open Flat (Stmt)

deriving instance Hashable for Flat.Operand
deriving instance Hashable for Flat.BinOp
deriving instance Hashable for Flat.Width
deriving instance Hashable for Flat.Tick
deriving instance Hashable for Flat.ExtArg
deriving instance Hashable for Instr
deriving instance Hashable for Fn

/-- The functions made so far, with the index of each. -/
structure FnTab where
  fns : Array Fn
  idx : Std.HashMap Fn Nat

/-- The table holds the index at which `findFn` finds each function. -/
def FnTab.Good (t : FnTab) : Prop := ∀ fn, t.idx[fn]? = findFn fn t.fns.toList

/-- `addFn` on a table. -/
def addFnT (fn : Fn) (t : FnTab) : Nat × FnTab :=
  match t.idx[fn]? with
  | some g => (g, t)
  | none => (t.fns.size, ⟨t.fns.push fn, t.idx.insert fn t.fns.size⟩)

/-- `linS` on a table. -/
def linT : Stmt → Nat → FnTab → List Instr × FnTab
  | .skip, _, t => ([], t)
  | .seq a b, pc, t =>
    let ra := linT a pc t
    let rb := linT b (pc + Stmt.len a) ra.2
    (ra.1 ++ rb.1, rb.2)
  | .mov x a, _, t => ([.mov x a], t)
  | .bin op x a b, _, t => ([.bin op x a b], t)
  | .load w x a off, _, t => ([.load w x a off], t)
  | .store w a off b, _, t => ([.store w a off b], t)
  | .ite c th el, pc, t =>
    let rt := linT th (pc + 1) t
    let re := linT el (pc + Stmt.len th + 2) rt.2
    ([.jz c (pc + Stmt.len th + 2)] ++ rt.1 ++ [.jmp (pc + Stmt.len th + 2 + Stmt.len el)] ++ re.1,
      re.2)
  | .while pre c body, pc, t =>
    let rp := linT pre pc t
    let rb := linT body (pc + Stmt.len pre + 1) rp.2
    (rp.1 ++ [.jz c (pc + Stmt.len pre + Stmt.len body + 2)] ++ rb.1 ++ [.jmp pc], rb.2)
  | .call name fr body ret args d, _, t =>
    let rb := linT body 0 t
    let r := addFnT ⟨name, fr, rb.1 ++ [.ret], ret⟩ rb.2
    ([.call r.1 args d], r.2)
  | .ext sym nr x args, _, t => ([.ext sym nr x args], t)
  | .tick tk, _, t => ([.tick tk], t)

/-- `linearize` on a table. -/
def linearizeFast (fp : Flat.Prog) (M : Nat) : Prog :=
  let r := linT fp.main 0 ⟨#[], ∅⟩
  { funs := r.2.fns.toList ++ [⟨"main", fp.frame, r.1 ++ [.jmp (Stmt.len fp.main)], []⟩]
    main := r.2.fns.size
    mem := M }

theorem findFn_append (fn f : Fn) : ∀ fs : List Fn,
    findFn fn (fs ++ [f]) = (findFn fn fs).or (if f = fn then some fs.length else none)
  | [] => by simp [findFn]
  | f' :: fs => by
    simp only [List.cons_append, findFn, List.length_cons]
    split
    · rfl
    · rw [findFn_append fn f fs]
      cases findFn fn fs <;> simp only [Option.map_none, Option.map_some, Option.none_or,
        Option.some_or] <;> split <;> rfl

theorem addFnT_spec (fn : Fn) (t : FnTab) (h : t.Good) :
    (addFnT fn t).1 = (addFn fn t.fns.toList).1 ∧
      (addFnT fn t).2.fns.toList = (addFn fn t.fns.toList).2 ∧ (addFnT fn t).2.Good := by
  unfold addFnT addFn
  rw [h fn]
  cases hn : findFn fn t.fns.toList with
  | some g => exact ⟨rfl, rfl, h⟩
  | none =>
    refine ⟨by simp, by simp, fun fn' => ?_⟩
    simp only [Array.toList_push, findFn_append, Std.HashMap.getElem?_insert, beq_iff_eq,
      Array.length_toList]
    by_cases he : fn = fn'
    · subst he; simp [hn]
    · simp only [he, ite_false, h fn', Option.or_none]

theorem linT_spec : ∀ (s : Stmt) (pc : Nat) (t : FnTab), t.Good →
    (linT s pc t).1 = (linS s pc t.fns.toList).1 ∧
      (linT s pc t).2.fns.toList = (linS s pc t.fns.toList).2 ∧ (linT s pc t).2.Good
  | .skip, _, _, h | .mov .., _, _, h | .bin .., _, _, h | .load .., _, _, h
  | .store .., _, _, h | .ext .., _, _, h | .tick _, _, _, h => ⟨rfl, rfl, h⟩
  | .seq a b, pc, t, h => by
    obtain ⟨a1, a2, a3⟩ := linT_spec a pc t h
    obtain ⟨b1, b2, b3⟩ := linT_spec b (pc + Stmt.len a) _ a3
    simp only [linT, linS]
    rw [a1, b1, b2, a2]; exact ⟨rfl, rfl, b3⟩
  | .ite c th el, pc, t, h => by
    obtain ⟨a1, a2, a3⟩ := linT_spec th (pc + 1) t h
    obtain ⟨b1, b2, b3⟩ := linT_spec el (pc + Stmt.len th + 2) _ a3
    simp only [linT, linS]
    rw [a1, b1, b2, a2]; exact ⟨rfl, rfl, b3⟩
  | .while pre c body, pc, t, h => by
    obtain ⟨a1, a2, a3⟩ := linT_spec pre pc t h
    obtain ⟨b1, b2, b3⟩ := linT_spec body (pc + Stmt.len pre + 1) _ a3
    simp only [linT, linS]
    rw [a1, b1, b2, a2]; exact ⟨rfl, rfl, b3⟩
  | .call name fr body ret args d, _, t, h => by
    obtain ⟨a1, a2, a3⟩ := linT_spec body 0 t h
    obtain ⟨b1, b2, b3⟩ := addFnT_spec ⟨name, fr, (linT body 0 t).1 ++ [.ret], ret⟩ _ a3
    simp only [linT, linS]
    rw [a1] at b1 b2 b3 ⊢
    rw [b1, b2, a2]; exact ⟨rfl, rfl, b3⟩

@[csimp] theorem linearize_eq_fast : @linearize = @linearizeFast := by
  funext fp M
  obtain ⟨h1, h2, -⟩ := linT_spec fp.main 0 ⟨#[], ∅⟩ (fun fn => by simp [findFn])
  simp only [linearize, linearizeFast, ← h1, ← h2, Array.length_toList]

end Millipede.Lin
