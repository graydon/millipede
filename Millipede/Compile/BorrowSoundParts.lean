module

public import Millipede.Compile.BorrowSoundEntry
public import Millipede.Compile.BorrowSoundLet
public import Millipede.Compile.BorrowSoundRead

/-!
# The borrow checker's guarantee from its parts

`statement_of_parts` proves `Borrow.NoAlias.Statement` from the open statements per constructor
of `Millipede.Compile.BorrowSoundSteps`, using the visit at entry, which `entry_good` proves,
and the arms already proved:
`break`, `continue` and `return` by `exit_keeps`, the operations on scalars and lengths by
`keeps_bin`, `keeps_checked`, `keeps_un` and `keeps_len`, the constructions by `keeps_mk`
and `keeps_ctor`, sequences, `if` and `match` on numerals by `seq_keeps`, `ite_keeps` and
`switch_keeps`, loops by `loop_keeps`, atoms by `atom_keeps`, calls and assignments by
`call_keeps` and `assign_keeps`, reads by `read_keeps`, and `let` and enum `match` by
`letIn_keeps` and `matchEnum_keeps`.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-- The statements that compose into `Preserved.Statement`. This is proof-only evidence. -/
structure Parts : Prop where
  /-- borrows and slices -/
  borrow : Borrows.Statement

mutual
theorem keeps_of_parts (parts : Parts) (ctx : Ctx) : ∀ e, Keeps ctx e
  | .atom a => atom_keeps ctx a
  | .bin op ty l r => keeps_bin ctx op ty l r
  | .checked op ty l r => keeps_checked ctx op ty l r
  | .un op ty a => keeps_un ctx op ty a
  | .len p => keeps_len ctx p
  | .mk ty args => keeps_mk ctx ty args
  | .ctor ty tag a => keeps_ctor ctx ty tag a
  | .read p => read_keeps ctx p
  | .borrow exclusive p => (parts.borrow ctx).1 exclusive p
  | .borrow2 p q => (parts.borrow ctx).2.1 p q
  | .slice exclusive p lo hi => (parts.borrow ctx).2.2 exclusive p lo hi
  | .call callee sig args => call_keeps ctx callee sig args
  | .brk => (exit_keeps ctx).1
  | .cont => (exit_keeps ctx).2.1
  | .ret a => (exit_keeps ctx).2.2 a
  | .letIn ty bound body =>
    letIn_keeps ctx ty bound body (keeps_of_parts parts ctx bound) (keeps_of_parts parts ctx body)
  | .assign p rhs => assign_keeps ctx p rhs (keeps_of_parts parts ctx rhs)
  | .seq first second =>
    seq_keeps ctx first second (keeps_of_parts parts ctx first) (keeps_of_parts parts ctx second)
  | .ite cond a b => ite_keeps ctx cond a b (keeps_of_parts parts ctx a) (keeps_of_parts parts ctx b)
  | .matchEnum scrut arms => matchEnum_keeps ctx scrut arms (keepsArms_of_parts parts ctx arms)
  | .switch scrut cases arms dflt =>
    switch_keeps ctx scrut cases arms dflt (keepsArms_of_parts parts ctx arms)
      (keeps_of_parts parts ctx dflt)
  | .loop ty lo hi limit body => loop_keeps ctx ty lo hi limit body (keeps_of_parts parts ctx body)
theorem keepsArms_of_parts (parts : Parts) (ctx : Ctx) : ∀ arms, KeepsArms ctx arms
  | .nil => trivial
  | .cons arm rest => ⟨keeps_of_parts parts ctx arm, keepsArms_of_parts parts ctx rest⟩
end

/-- Every visit of a run of a checked function is good, given the statements per
constructor. -/
theorem preserved_of_parts (parts : Parts) : Preserved.Statement := by
  intro ctx callable f args world hprem cv hcv
  unfold fnCVisits at hcv
  cases hentry : entryCells f.sig.params args 0 with
  | none => simp [hentry] at hcv
  | some cells =>
    simp only [hentry] at hcv
    exact (keeps_of_parts parts ctx f.body _ _ hprem.calleesRefFree
      (entry_good ctx callable f args world hprem hentry)).1 cv hcv

/-- The borrow checker is sound, given the statements per constructor. -/
theorem statement_of_parts (parts : Parts) : Statement :=
  statement_of_preserved (preserved_of_parts parts)

end Millipede.Borrow.NoAlias
