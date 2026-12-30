module

public import Millipede.Compile.BorrowSoundEntry
import Millipede.Compile.BorrowSoundBorrow
import Millipede.Compile.BorrowSoundLet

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
`borrow2_keeps` and `slice_keeps`. `valueNoEscape` proves that the value of every term points
below the term's own cells.
-/

namespace Millipede.Borrow.NoAlias

open Millipede.Core

mutual
/-- Every term keeps the invariant. -/
public theorem keeps_all (ctx : Ctx) : ∀ e, Keeps ctx e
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
  | .letIn ty bound body => letIn_keeps ty (keeps_all ctx bound) (keeps_all ctx body)
  | .assign p rhs => assign_keeps ctx p rhs (keeps_all ctx rhs)
  | .seq first second => seq_keeps ctx first second (keeps_all ctx first) (keeps_all ctx second)
  | .ite cond a b => ite_keeps cond (keeps_all ctx a) (keeps_all ctx b)
  | .matchEnum scrut arms => matchEnum_keeps ctx scrut arms (keepsArms_all ctx arms)
  | .switch scrut cases arms dflt =>
    switch_keeps ⟨scrut, cases⟩ (keepsArms_all ctx arms) (keeps_all ctx dflt)
  | .loop ty lo hi limit body => loop_keeps ⟨ty, lo, hi, limit⟩ (keeps_all ctx body)
/-- Every arm in an expression list keeps the invariant. -/
private theorem keepsArms_all (ctx : Ctx) : ∀ arms, KeepsArms ctx arms
  | .nil => trivial
  | .cons arm rest => ⟨keeps_all ctx arm, keepsArms_all ctx rest⟩
end

/-- Every visit of a run of a checked function is good. -/
private theorem preserved : Preserved := fun ctx callable f args world hprem cv hcv => by
  unfold fnCVisits at hcv
  split at hcv <;>
    first
    | cases hcv
    |
      exact
        (keeps_all ctx f.body _ _ hprem.calleesRefFree
              (entry_good ⟨ctx, callable, f, args, world⟩ hprem ‹_›)).1
          cv hcv

/-- The borrow checker is sound. -/
public theorem statement : Statement :=
  statement_of_preserved preserved

/-! ## The value of a `let` -/

/-- Any element emitted by `visitIterate` comes from some iteration's `f i s`. -/
private theorem visitIterate_mem {α : Type} {f : Nat → State → List α}
    {body : Nat → State → Option Outcome} :
    ∀ {count i : Nat} {s : State} {x : α}, x ∈ visitIterate f body count i s → ∃ i s, x ∈ f i s
  | 0, _, _, _, h => by cases h
  | count + 1, i, s, x, h => by
    simp only [visitIterate, List.mem_append] at h
    rcases h with h | h
    · exact ⟨i, s, h⟩
    · split at h <;>
        first
        | cases h
        | exact visitIterate_mem h

mutual
/-- A term that a run of a term visits calls only functions the term calls. -/
private theorem visits_callees (ctx : Ctx) :
    ∀ (e : Exp) (st : State), ∀ v ∈ visits ctx e st, ∀ s ∈ v.exp.callees, s ∈ e.callees
  | .letIn _ a b, st, v, h | .seq a b, st, v, h => by
    simp only [visits, List.mem_cons, List.mem_append] at h
    rcases h with (rfl | h) | h
    · exact fun _ => id
    · exact fun _ hs => List.mem_append_left _ (visits_callees ctx a _ v h _ hs)
    · split at h <;>
        first
        | exact fun _ hs => List.mem_append_right _ (visits_callees ctx b _ v h _ hs)
        | cases h
  | .ite _ a b, st, v, h => by
    simp only [visits, List.mem_cons] at h
    rcases h with rfl | h
    · exact fun _ => id
    · split at h
      · exact fun _ hs => List.mem_append_left _ (visits_callees ctx a _ v h _ hs)
      · exact fun _ hs => List.mem_append_right _ (visits_callees ctx b _ v h _ hs)
      · cases h
  | .assign _ a, st, v, h => by
    simp only [visits, List.mem_cons] at h
    rcases h with rfl | h
    · exact fun _ => id
    · exact visits_callees ctx a _ v h
  | .loop _ty _lo _hi _limit a, st, v, h => by
    simp only [visits, List.mem_cons] at h
    rcases h with rfl | h
    · exact fun _ => id
    · split at h <;> try cases h
      split at h <;> try cases h
      exact visits_callees ctx a _ v (visitIterate_mem h).choose_spec.choose_spec
  | .matchEnum _ arms, st, v, h => by
    simp only [visits, List.mem_cons] at h
    rcases h with rfl | h
    · exact fun _ => id
    · split at h <;> try cases h
      split at h <;>
        first
        | cases h
        | exact visitArm_callees ctx arms _ _ v h
  | .switch _ _ arms b, st, v, h => by
    simp only [visits, List.mem_cons] at h
    rcases h with rfl | h
    · exact fun _ => id
    · split at h <;> try cases h
      split at h
      · exact fun _ hs => List.mem_append_left _ (visitArm_callees ctx arms _ _ v h _ hs)
      · exact fun _ hs => List.mem_append_right _ (visits_callees ctx b _ v h _ hs)
  | .atom _, _, v, h | .bin .., _, v, h | .checked .., _, v, h | .un .., _, v, h | .read _, _, v,
    h | .borrow .., _, v, h | .borrow2 .., _, v, h | .slice .., _, v, h | .len _, _, v, h | .mk ..,
    _, v, h | .ctor .., _, v, h | .call .., _, v, h | .brk, _, v, h | .cont, _, v, h | .ret _, _, v,
    h => by
    simp only [visits, List.mem_singleton] at h
    subst h
    exact fun _ h => h
/-- A term visited inside a selected arm calls only functions that appear in the arm list. -/
private theorem visitArm_callees (ctx : Ctx) :
    ∀ (arms : ExpList) (k : Nat) (st : State),
      ∀ v ∈ visitArm ctx arms k st, ∀ s ∈ v.exp.callees, s ∈ arms.callees
  | .nil, _, _, v, h => by cases h
  | .cons arm rest, k, st, v, h => by
    cases k <;> simp only [visitArm, ExpList.callees, List.mem_append] at h ⊢
    · exact fun s hs => .inl (visits_callees ctx arm _ v h s hs)
    · exact fun s hs => .inr (visitArm_callees ctx rest _ _ v h s hs)
end

/-- In a run of a function that passes the checks, under the premises of `Statement`, the value
of every term points below the term's own cells, so it holds no reference to the variable that a
`let` or a `match` arm drops. -/
public theorem valueNoEscape :
    ∀ (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val) (world : World),
      Premises ctx callable f args → ∀ visit ∈ fnVisits ctx f args world, visit.valueBelow ctx := by
  intro ctx callable f args world hprem visit hv w st' heval
  have hcallees : ∀ s ∈ visit.exp.callees, s ∈ f.body.callees := by
    unfold fnVisits at hv
    split at hv <;>
      first
      | exact visits_callees ctx f.body _ visit hv
      | simp at hv
  obtain ⟨cv, hcv, rfl⟩ := mem_fnCVisits ⟨ctx, callable, f, args, world⟩ hv
  have hgood := good_iff.mp (preserved ctx callable f args world hprem cv hcv)
  obtain ⟨_, _, post⟩ :=
    post_normal.mp
      ((keeps_all ctx _ _ _ (fun s hs => hprem.calleesRefFree s (hcallees s hs))
            (good_iff.mpr hgood)).2
        _ heval)
  have hd := post.inv.down
  simp only [pointsDown, List.all_eq_true, List.mem_range] at hd
  have htop := hd st'.cells.length (by simp [State.push])
  rw [cellAt_push] at htop
  have hl := post.inv.len
  have hl' : cv.visit.state.cells.length = _ := hgood.inv.len
  simp [State.push, Ghost.value, Ghost.pushed, Ghost.pushVar, Check.Ctx.push] at htop hl
  rwa [show cv.visit.state.cells.length = st'.cells.length by omega]

/-- In a run of a function that passes the checks, under the premises of `Statement`, every
call passes a reference for each reference parameter, a slice for each slice parameter, and
values without references. -/
public theorem callArgs :
    ∀ (ctx : Ctx) (callable : List (String × Sig)) (f : Fn) (args : List Val) (world : World),
      Premises ctx callable f args →
        ∀ visit ∈ fnVisits ctx f args world,
          ∀ callee sig as,
            visit.exp = .call callee sig as →
              ∀ vals,
                as.mapM (Atom.eval ctx.width visit.state.cells) = some vals →
                  (∀ (i : Nat) (ex : Bool) (target : Ty) (v : Val),
                      sig.params[i]? = some (.ref ex target) →
                        vals[i]? = some v → ∃ path, v = .ref path) ∧
                    (∀ (i : Nat) (ex : Bool) (target : Ty) (v : Val),
                      sig.params[i]? = some (.slice ex target) →
                        vals[i]? = some v → ∃ array start len, v = .slice array start len) ∧
                    ∀ passed,
                      visit.state.passArgs sig.params vals = some passed →
                        ∀ v ∈ passed, refFree v = true := by
  intro ctx callable f args world hprem visit hv callee sig as hexp
  obtain ⟨cv, hcv, rfl⟩ := mem_fnCVisits ⟨ctx, callable, f, args, world⟩ hv
  have hgood := good_iff.mp (preserved ctx callable f args world hprem cv hcv)
  rw [hexp] at hgood
  exact Good.callArgs (call := ⟨callee, sig, as⟩) hgood ctx.width

end Millipede.Borrow.NoAlias
