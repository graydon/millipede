module

public import Millipede.Compile.BorrowSoundPush

/-!
# The borrow checker's guarantee from its parts

`statement_of_parts` proves `Borrow.NoAlias.Statement` from the open statements per constructor
of `Millipede.Compile.BorrowSoundSteps` and `Entry.Statement`, using the arms already proved:
`break`, `continue` and `return` by `exit_keeps`, and the operations on scalars and lengths by
`keeps_bin`, `keeps_checked`, `keeps_un` and `keeps_len`.
-/

@[expose] public section

namespace Millipede.Borrow.NoAlias

open Millipede.Core

/-- The statements that compose into `Preserved.Statement`. This is proof-only evidence. -/
structure Parts : Prop where
  /-- atoms -/
  atom : Atom.Statement
  /-- constructions of structures, arrays and enums -/
  build : Build.Statement
  /-- reads -/
  read : Read.Statement
  /-- borrows and slices -/
  borrow : Borrows.Statement
  /-- calls -/
  call : Call.Statement
  /-- `let` -/
  letIn : LetIn.Statement
  /-- assignments -/
  assign : Assign.Statement
  /-- sequences -/
  seq : Seq.Statement
  /-- `if` -/
  ite : Ite.Statement
  /-- enum `match` -/
  matchEnum : MatchEnum.Statement
  /-- `match` on numerals -/
  switch : Switch.Statement
  /-- loops -/
  loop : Loop.Statement

mutual
theorem keeps_of_parts (parts : Parts) (ctx : Ctx) : ∀ e, Keeps ctx e
  | .atom a => parts.atom ctx a
  | .bin op ty l r => keeps_bin ctx op ty l r
  | .checked op ty l r => keeps_checked ctx op ty l r
  | .un op ty a => keeps_un ctx op ty a
  | .len p => keeps_len ctx p
  | .mk ty args => (parts.build ctx).1 ty args
  | .ctor ty tag a => (parts.build ctx).2 ty tag a
  | .read p => parts.read ctx p
  | .borrow exclusive p => (parts.borrow ctx).1 exclusive p
  | .borrow2 p q => (parts.borrow ctx).2.1 p q
  | .slice exclusive p lo hi => (parts.borrow ctx).2.2 exclusive p lo hi
  | .call callee sig args => parts.call ctx callee sig args
  | .brk => (exit_keeps ctx).1
  | .cont => (exit_keeps ctx).2.1
  | .ret a => (exit_keeps ctx).2.2 a
  | .letIn ty bound body =>
    parts.letIn ctx ty bound body (keeps_of_parts parts ctx bound) (keeps_of_parts parts ctx body)
  | .assign p rhs => parts.assign ctx p rhs (keeps_of_parts parts ctx rhs)
  | .seq first second =>
    parts.seq ctx first second (keeps_of_parts parts ctx first) (keeps_of_parts parts ctx second)
  | .ite cond a b => parts.ite ctx cond a b (keeps_of_parts parts ctx a) (keeps_of_parts parts ctx b)
  | .matchEnum scrut arms => parts.matchEnum ctx scrut arms (keepsArms_of_parts parts ctx arms)
  | .switch scrut cases arms dflt =>
    parts.switch ctx scrut cases arms dflt (keepsArms_of_parts parts ctx arms)
      (keeps_of_parts parts ctx dflt)
  | .loop ty lo hi limit body => parts.loop ctx ty lo hi limit body (keeps_of_parts parts ctx body)
theorem keepsArms_of_parts (parts : Parts) (ctx : Ctx) : ∀ arms, KeepsArms ctx arms
  | .nil => trivial
  | .cons arm rest => ⟨keeps_of_parts parts ctx arm, keepsArms_of_parts parts ctx rest⟩
end

/-- Every visit of a run of a checked function is good, given the statements per constructor
and at entry. -/
theorem preserved_of_parts (parts : Parts) (entry : Entry.Statement) : Preserved.Statement := by
  intro ctx callable f args world hprem cv hcv
  unfold fnCVisits at hcv
  cases hentry : entryCells f.sig.params args 0 with
  | none => simp [hentry] at hcv
  | some cells =>
    simp only [hentry] at hcv
    exact (keeps_of_parts parts ctx f.body _ _ hprem.calleesRefFree
      (entry ctx callable f args world cells hprem hentry)).1 cv hcv

/-- The borrow checker is sound, given the statements per constructor and at entry. -/
theorem statement_of_parts (parts : Parts) (entry : Entry.Statement) : Statement :=
  statement_of_preserved (preserved_of_parts parts entry)

end Millipede.Borrow.NoAlias
