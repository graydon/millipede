module

public import Millipede.Compile.LowerSimPath
public import Millipede.Compile.LowerSimChecked
public import Millipede.Compile.LowerSimLet
public import Millipede.Compile.LowerSimReturn
public import Millipede.Compile.LowerSimSwitch

/-!
# lower's correctness from its parts

`statement_of_parts` proves `Lower.Statement` from the simulation statements of the Core
constructs, of a whole function and of the borrow checker's soundness, which `Parts` collects.
Every term simulates, `expSim`, by structural induction on the term, each case being the
statement of its construct, or a proved theorem such as `atom_sim`, `seq_sim`, `ret_sim`,
`loop_sim` or `letIn_sim`, applied to the simulation of its parts. `Fn.Statement` turns the
simulation of a function's body
into the function's realising its Core meaning. The constructs still open are stated here: the
places, read, borrowed, sliced or measured at the location `resolvePlace` finds; assignments,
which lower the right side into the place's home; calls, whose callees realise their meanings by
`Callees`; and a whole function, whose `Run` is built at entry.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- Reading a place copies the value at its path to the destination. -/
def Read.Statement : Prop := ∀ width p, ExpSim width (.read p)

/-- A borrow of a place puts the address of its path in the destination. -/
def Borrow.Statement : Prop := ∀ width exclusive p, ExpSim width (.borrow exclusive p)

/-- A double borrow puts the addresses of both paths in the destination. -/
def Borrow2.Statement : Prop := ∀ width p q, ExpSim width (.borrow2 p q)

/-- A slice puts the address of its first element and its length in the destination. -/
def Slice.Statement : Prop := ∀ width exclusive p lo hi, ExpSim width (.slice exclusive p lo hi)

/-- The length of an array or slice place is put in the destination. -/
def Len.Statement : Prop := ∀ width p, ExpSim width (.len p)

/-- An assignment simulates when its right side does. -/
def Assign.Statement : Prop :=
  ∀ width p rhs, ExpSim width rhs → ExpSim width (.assign p rhs)

/-- A call leaves the Core call's result at the destination and its final values in the
arguments' places. -/
def Call.Statement : Prop := ∀ width callee sig args, ExpSim width (.call callee sig args)

/-- A lowered function realises its Core function when its body simulates and the borrow checker
is sound, under the premises of `Lower.Statement`. -/
def Fn.Statement : Prop :=
  Borrow.NoAlias.Statement → ∀ (width : Width) (core : Core.Ctx) (flat : Flat.Ctx width.bits) (f : Core.Fn)
    (flatFn : Flat.Fn) (dataAddr : Nat) (free : Nat → Bool),
    ExpSim width f.body →
    lowerFn width f = .ok flatFn →
    Premises width core flat f flatFn dataAddr free →
    Realises width free f.sig (f.meaning core) (Runs width flat flatFn dataAddr)

/-- The simulation statements `Lower.Statement` is proved from, one for each Core construct and
one for a whole function. This is proof-only evidence. -/
structure Parts : Prop where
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
  /-- a `let`'s value holds no reference to its variable -/
  letEscape : LetEscape.Statement
  /-- assignments -/
  assign : Assign.Statement
  /-- `match` on an enum -/
  matchEnum : MatchEnum.Statement
  /-- a whole function -/
  fn : Fn.Statement
  /-- the borrow checker is sound -/
  noAlias : Borrow.NoAlias.Statement

mutual
/-- Every term simulates, given the statements of the constructs. The proof is by structural
induction on the term, applying the statement of each construct to its parts. -/
theorem expSim (parts : Parts) (width : Width) : (e : Exp) → ExpSim width e
  | .atom a => atom_sim width a
  | .bin op ty lhs rhs => bin_sim width op ty lhs rhs
  | .checked op ty lhs rhs => checked_sim width op ty lhs rhs
  | .un op ty arg => un_sim width op ty arg
  | .read p => parts.read width p
  | .borrow exclusive p => parts.borrow width exclusive p
  | .borrow2 p q => parts.borrow2 width p q
  | .slice exclusive p lo hi => parts.slice width exclusive p lo hi
  | .len p => parts.len width p
  | .mk ty args => parts.build width ty args
  | .ctor ty tag payload => parts.ctor width ty tag payload
  | .call callee sig args => parts.call width callee sig args
  | .letIn _ bound body =>
    letIn_sim width parts.letEscape (expSim parts width bound) (expSim parts width body)
  | .assign p rhs => parts.assign width p rhs (expSim parts width rhs)
  | .seq first second =>
    seq_sim width (expSim parts width first) (expSim parts width second)
  | .ite _ thenBranch elseBranch =>
    ite_sim width (expSim parts width thenBranch) (expSim parts width elseBranch)
  | .matchEnum scrut arms => parts.matchEnum width scrut arms (armsSim parts width arms)
  | .switch scrut cases arms dflt =>
    switch_sim width (armsSim parts width arms) (expSim parts width dflt)
  | .loop _ _ _ _ body => loop_sim width (expSim parts width body)
  | .brk => brk_sim width
  | .cont => cont_sim width
  | .ret a => ret_sim width a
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
