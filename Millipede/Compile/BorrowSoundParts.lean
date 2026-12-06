module

public import Millipede.Compile.BorrowSoundEntry
public import Millipede.Compile.BorrowSoundLet
public import Millipede.Compile.BorrowSoundBorrow

/-!
# The borrow checker is sound

`statement` proves `Borrow.NoAlias.Statement`: every term keeps the invariant, `keeps_all`, by
induction over the term, so every visit of a run of a checked function is good, from the visit
at entry, which `entry_good` proves. Each constructor is proved in its own file:
`break`, `continue` and `return` by `exit_keeps`, the operations on scalars and lengths by
`keeps_bin`, `keeps_checked`, `keeps_un` and `keeps_len`, the constructions by `keeps_mk`
and `keeps_ctor`, sequences, `if` and `match` on numerals by `seq_keeps`, `ite_keeps` and
`switch_keeps`, loops by `loop_keeps`, atoms by `atom_keeps`, calls and assignments by
`call_keeps` and `assign_keeps`, reads by `read_keeps`, `let` and enum `match` by
`letIn_keeps` and `matchEnum_keeps`, and borrows, double borrows and slices by `borrow_keeps`,
`borrow2_keeps` and `slice_keeps`. `letNoEscape` proves that the value of every `let` points
below the `let`'s own cell.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

mutual
/-- Every term keeps the invariant. -/
theorem keeps_all (ctx : Ctx) : ∀ e, Keeps ctx e
  | .atom a => atom_keeps ctx a
  | .bin op ty l r => keeps_bin ctx op ty l r
  | .checked op ty l r => keeps_checked ctx op ty l r
  | .un op ty a => keeps_un ctx op ty a
  | .len p => keeps_len ctx p
  | .mk ty args => keeps_mk ctx ty args
  | .ctor ty tag a => keeps_ctor ctx ty tag a
  | .read p => read_keeps ctx p
  | .borrow exclusive p => borrow_keeps ctx exclusive p
  | .borrow2 p q => borrow2_keeps ctx p q
  | .slice exclusive p lo hi => slice_keeps ctx exclusive p lo hi
  | .call callee sig args => call_keeps ctx callee sig args
  | .brk => (exit_keeps ctx).1
  | .cont => (exit_keeps ctx).2.1
  | .ret a => (exit_keeps ctx).2.2 a
  | .letIn ty bound body =>
    letIn_keeps ctx ty bound body (keeps_all ctx bound) (keeps_all ctx body)
  | .assign p rhs => assign_keeps ctx p rhs (keeps_all ctx rhs)
  | .seq first second =>
    seq_keeps ctx first second (keeps_all ctx first) (keeps_all ctx second)
  | .ite cond a b => ite_keeps ctx cond a b (keeps_all ctx a) (keeps_all ctx b)
  | .matchEnum scrut arms => matchEnum_keeps ctx scrut arms (keepsArms_all ctx arms)
  | .switch scrut cases arms dflt =>
    switch_keeps ctx scrut cases arms dflt (keepsArms_all ctx arms)
      (keeps_all ctx dflt)
  | .loop ty lo hi limit body => loop_keeps ctx ty lo hi limit body (keeps_all ctx body)
theorem keepsArms_all (ctx : Ctx) : ∀ arms, KeepsArms ctx arms
  | .nil => trivial
  | .cons arm rest => ⟨keeps_all ctx arm, keepsArms_all ctx rest⟩
end

/-- Every visit of a run of a checked function is good. -/
theorem preserved : Preserved := by
  intro ctx callable f args world hprem cv hcv
  unfold fnCVisits at hcv
  cases hentry : entryCells f.sig.params args 0 with
  | none => simp [hentry] at hcv
  | some cells =>
    simp only [hentry] at hcv
    exact (keeps_all ctx f.body _ _ hprem.calleesRefFree
      (entry_good ctx callable f args world hprem hentry)).1 cv hcv

/-- The borrow checker is sound. -/
theorem statement : Statement := statement_of_preserved preserved

/-! ## The value of a `let` -/

theorem visitIterate_mem {α : Type} {f : Nat → State → List α}
    {body : Nat → State → Option Outcome} :
    ∀ {count i : Nat} {s : State} {x : α}, x ∈ visitIterate f body count i s → ∃ i s, x ∈ f i s
  | 0, _, _, _, h => by simp [visitIterate] at h
  | count + 1, i, s, x, h => by
    simp only [visitIterate, List.mem_append] at h
    rcases h with h | h
    · exact ⟨i, s, h⟩
    · split at h <;> first | exact visitIterate_mem h | simp at h

mutual
/-- A term that a run of a term visits calls only functions the term calls. -/
theorem visits_callees (ctx : Ctx) : ∀ (e : Exp) (st : State), ∀ v ∈ visits ctx e st,
    ∀ s ∈ v.exp.callees, s ∈ e.callees
  | .atom _, _, v, h | .bin .., _, v, h | .checked .., _, v, h | .un .., _, v, h
  | .read _, _, v, h | .borrow .., _, v, h | .borrow2 .., _, v, h | .slice .., _, v, h
  | .len _, _, v, h | .mk .., _, v, h | .ctor .., _, v, h | .call .., _, v, h | .brk, _, v, h
  | .cont, _, v, h | .ret _, _, v, h => by simp only [visits, List.mem_singleton] at h; subst h; simp
  | .letIn _ bound body, st, v, h => by
    simp only [visits, List.mem_cons, List.mem_append] at h
    rcases h with (rfl | h) | h
    · simp
    · intro s hs; simp [Exp.callees, visits_callees ctx bound _ v h s hs]
    · split at h
      · intro s hs; simp [Exp.callees, visits_callees ctx body _ v h s hs]
      · simp at h
  | .assign _ rhs, st, v, h => by
    simp only [visits, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · intro s hs; simp [Exp.callees, visits_callees ctx rhs _ v h s hs]
  | .seq a b, st, v, h => by
    simp only [visits, List.mem_cons, List.mem_append] at h
    rcases h with (rfl | h) | h
    · simp
    · intro s hs; simp [Exp.callees, visits_callees ctx a _ v h s hs]
    · split at h
      · intro s hs; simp [Exp.callees, visits_callees ctx b _ v h s hs]
      · simp at h
  | .ite _ a b, st, v, h => by
    simp only [visits, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · split at h
      · intro s hs; simp [Exp.callees, visits_callees ctx a _ v h s hs]
      · intro s hs; simp [Exp.callees, visits_callees ctx b _ v h s hs]
      · simp at h
  | .matchEnum _ arms, st, v, h => by
    simp only [visits, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · repeat' split at h
      all_goals first
        | (intro s hs; simp [Exp.callees, visitArm_callees ctx arms _ _ v h s hs])
        | simp at h
  | .switch _ _ arms dflt, st, v, h => by
    simp only [visits, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · repeat' split at h
      all_goals first
        | (intro s hs; simp [Exp.callees, visitArm_callees ctx arms _ _ v h s hs])
        | (intro s hs; simp [Exp.callees, visits_callees ctx dflt _ v h s hs])
        | simp at h
  | .loop _ _ _ _ body, st, v, h => by
    simp only [visits, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · repeat' split at h
      all_goals first
        | (obtain ⟨i, s', h⟩ := visitIterate_mem h
           intro s hs; simp [Exp.callees, visits_callees ctx body _ v h s hs])
        | simp at h
theorem visitArm_callees (ctx : Ctx) : ∀ (arms : ExpList) (k : Nat) (st : State),
    ∀ v ∈ visitArm ctx arms k st, ∀ s ∈ v.exp.callees, s ∈ arms.callees
  | .nil, _, _, v, h => by simp [visitArm] at h
  | .cons arm rest, k, st, v, h => by
    cases k with
    | zero =>
      intro s hs; simp [ExpList.callees, visits_callees ctx arm _ v (by simpa [visitArm] using h) s hs]
    | succ k =>
      intro s hs
      simp [ExpList.callees, visitArm_callees ctx rest k _ v (by simpa [visitArm] using h) s hs]
end

/-- In a run of a function that passes the checks, under the premises of `Statement`, the value
of every `let` points below the `let`'s own cell, so it holds no reference to the variable the
`let` drops. -/
theorem letNoEscape : ∀ (ctx : Ctx) (callable : List (String × Sig))
    (f : Fn) (args : List Val) (world : World), Premises ctx callable f args →
      ∀ visit ∈ fnVisits ctx f args world, visit.letBelow ctx := by
  intro ctx callable f args world hprem visit hv ty bound body w st' hexp heval
  have hcallees : ∀ s ∈ visit.exp.callees, s ∈ f.body.callees := by
    unfold fnVisits at hv
    split at hv
    · exact visits_callees ctx f.body _ visit hv
    · simp at hv
  obtain ⟨cv, hcv, rfl⟩ := mem_fnCVisits ctx callable f args world visit hv
  have hgood := good_iff.mp (preserved ctx callable f args world hprem cv hcv)
  rw [hexp] at hgood heval hcallees
  have hcalls : CallsRefFree ctx (.letIn ty bound body) :=
    fun s hs => hprem.calleesRefFree s (hcallees s hs)
  exact (letIn_run ⟨keeps_all ctx bound, keeps_all ctx body,
    callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls,
    callsRefFree_of_sub (fun s hs => by simp [Exp.callees, hs]) hcalls⟩ hgood).2.2 w st' heval

/-- In a run of a function that passes the checks, under the premises of `Statement`, every
call passes a reference for each reference parameter, and values without references. -/
theorem callArgs : ∀ (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val)
    (world : World), Premises ctx callable f args → ∀ visit ∈ fnVisits ctx f args world,
      ∀ callee sig as, visit.exp = .call callee sig as →
      ∀ vals, as.mapM (Atom.eval ctx.width visit.state.cells) = some vals →
        (∀ (i : Nat) (ex : Bool) (target : Ty) (v : Val), sig.params[i]? = some (.ref ex target) →
          vals[i]? = some v → ∃ path, v = .ref path) ∧
        ∀ passed, visit.state.passArgs sig.params vals = some passed →
          ∀ v ∈ passed, refFree v = true := by
  intro ctx callable f args world hprem visit hv callee sig as hexp
  obtain ⟨cv, hcv, rfl⟩ := mem_fnCVisits ctx callable f args world visit hv
  have hgood := good_iff.mp (preserved ctx callable f args world hprem cv hcv)
  rw [hexp] at hgood
  exact hgood.callArgs ctx.width

end Millipede.Borrow.NoAlias
