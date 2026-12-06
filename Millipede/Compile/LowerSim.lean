module

public import Millipede.Compile.LowerSimPlace
public import Millipede.Compile.LowerSimValue
public import Millipede.Compile.LowerSimCall
public import Millipede.Compile.LowerSimBind
public import Millipede.Compile.LowerSimControlProofs
public import Millipede.Compile.LowerSimMatch
public import Millipede.Compile.LowerSimFn

/-!
# lower's correctness from its parts

`statement_of_parts` proves `Lower.Statement` from the simulation statements of the Core
constructs, of a whole function and of the borrow checker's soundness, which `Parts` collects.
Every term simulates, `expSim`, by structural induction on the term, each case being the
statement of its construct, or a proved theorem such as `brk_sim`, applied to the simulation of
its parts. `Fn.Statement` turns the simulation of a function's body into the function's realising
its Core meaning.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- The simulation statements `Lower.Statement` is proved from, one for each Core construct and
one for a whole function. This is proof-only evidence. -/
structure Parts : Prop where
  /-- atoms -/
  atom : Atom.Statement
  /-- binary operations -/
  bin : Bin.Statement
  /-- checked operations -/
  checked : Checked.Statement
  /-- unary operations -/
  un : Un.Statement
  /-- reading a place -/
  read : Read.Statement
  /-- borrows -/
  borrow : Borrow.Statement
  /-- double borrows -/
  borrow2 : Borrow2.Statement
  /-- slices -/
  slice : Slice.Statement
  /-- lengths -/
  len : Len.Statement
  /-- structures and arrays -/
  build : Mk.Statement
  /-- enum constructors -/
  ctor : Ctor.Statement
  /-- calls -/
  call : Call.Statement
  /-- `let` -/
  letIn : LetIn.Statement
  /-- assignments -/
  assign : Assign.Statement
  /-- sequences -/
  seq : Seq.Statement
  /-- conditionals -/
  ite : Ite.Statement
  /-- `match` on an enum -/
  matchEnum : MatchEnum.Statement
  /-- `match` on numerals -/
  switch : Switch.Statement
  /-- loops -/
  loop : Loop.Statement
  /-- `return` -/
  ret : Ret.Statement
  /-- a whole function -/
  fn : Fn.Statement
  /-- the borrow checker is sound -/
  noAlias : Borrow.NoAlias.Statement

mutual
/-- Every term simulates, given the statements of the constructs. The proof is by structural
induction on the term, applying the statement of each construct to its parts. -/
theorem expSim (parts : Parts) (width : Width) : (e : Exp) → ExpSim width e
  | .atom a => parts.atom width a
  | .bin op ty lhs rhs => parts.bin width op ty lhs rhs
  | .checked op ty lhs rhs => parts.checked width op ty lhs rhs
  | .un op ty arg => parts.un width op ty arg
  | .read p => parts.read width p
  | .borrow exclusive p => parts.borrow width exclusive p
  | .borrow2 p q => parts.borrow2 width p q
  | .slice exclusive p lo hi => parts.slice width exclusive p lo hi
  | .len p => parts.len width p
  | .mk ty args => parts.build width ty args
  | .ctor ty tag payload => parts.ctor width ty tag payload
  | .call callee sig args => parts.call width callee sig args
  | .letIn ty bound body =>
    parts.letIn width ty bound body (expSim parts width bound) (expSim parts width body)
  | .assign p rhs => parts.assign width p rhs (expSim parts width rhs)
  | .seq first second =>
    parts.seq width first second (expSim parts width first) (expSim parts width second)
  | .ite cond thenBranch elseBranch =>
    parts.ite width cond thenBranch elseBranch (expSim parts width thenBranch)
      (expSim parts width elseBranch)
  | .matchEnum scrut arms => parts.matchEnum width scrut arms (armsSim parts width arms)
  | .switch scrut cases arms dflt =>
    parts.switch width scrut cases arms dflt (armsSim parts width arms) (expSim parts width dflt)
  | .loop ty lo hi limit body => parts.loop width ty lo hi limit body (expSim parts width body)
  | .brk => brk_sim width
  | .cont => cont_sim width
  | .ret a => parts.ret width a
/-- Every arm of a list simulates, given the statements of the constructs. -/
theorem armsSim (parts : Parts) (width : Width) : (arms : ExpList) → ArmsSim width arms
  | .nil => trivial
  | .cons arm rest => ⟨expSim parts width arm, armsSim parts width rest⟩
end

/-- `Lower.Statement` follows from the simulation statements of the constructs and of a whole
function: the body of every function simulates by `expSim`, and `Fn.Statement` makes the
function realise its Core meaning. -/
theorem statement_of_parts (parts : Parts) : Lower.Statement :=
  fun width core flat f flatFn dataAddr free lowered premises =>
    parts.fn parts.noAlias width core flat f flatFn dataAddr free (expSim parts width f.body)
      lowered premises

end Millipede.Lower.Sim
