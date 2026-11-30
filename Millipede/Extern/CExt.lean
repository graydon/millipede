module

public import Millipede.Extern.SysCost

@[expose] public section

/-!
# C functions as externs

A C extern is an extern that the program reaches by calling a C function rather than by a system
call. Its meaning is that of every extern: the oracle gives the result word and the bytes the
function writes, and the call is recorded as an event. What sets it apart is what the program
assumes about the function, which `CExt` records. Its cost is a `CostExp`, a bound on the
function's instructions written over the call's word arguments and the lengths of the buffers it
reads, and its stack is the deepest stack the function uses, everything it calls included and
counted from the stack pointer at the call. Both are trusted, and either may be missing, in which
case the program's cost or stack has no bound.

`SysCost.withC` adds the declared costs of the C externs to a table of kernel costs, so a cost
model whose kernel table is extended this way charges each C call its declared cost per event,
as it charges a system call the kernel's work.

## Theorem map

`SysCost.withC_bound_of_none` says that `withC` keeps the bound of every other symbol,
`SysCost.withC_event` that a C call is charged its declared cost, and `SysCost.withC_bounded` that
a C extern has a bound exactly when its declaration gives one.
-/

namespace Millipede

/-- A declared cost, an expression over a C call's event. `word i x` is the `i`-th word argument
and `len j x` the length of the `j`-th buffer the function reads, where `x` is the parameter's
name in the declaration. -/
inductive CostExp where
  /-- the constant `n` -/
  | const (n : Nat)
  /-- the `i`-th word argument, written `x` -/
  | word (i : Nat) (x : String)
  /-- the length of the `j`-th input buffer, written `x.len` -/
  | len (j : Nat) (x : String)
  /-- the sum of two costs -/
  | add (a b : CostExp)
  /-- the product of two costs -/
  | mul (a b : CostExp)
deriving DecidableEq, Repr

namespace CostExp

/-- The value of a cost expression for an event. -/
def eval (e : Event) : CostExp → Nat
  | .const n => n
  | .word i _ => (e.args[i]?.getD 0).toNat
  | .len j _ => (e.bytesIn[j]?.getD []).length
  | .add a b => a.eval e + b.eval e
  | .mul a b => a.eval e * b.eval e

/-- The expression as it is written in the declaration. -/
def text : CostExp → String
  | .const n => toString n
  | .word _ x => x
  | .len _ x => x ++ ".len"
  | .add a b => a.text ++ " + " ++ b.text
  | .mul a b => paren a ++ " * " ++ paren b
where
  /-- A factor of a product, in parentheses when it is a sum. -/
  paren : CostExp → String
    | .add a b => "(" ++ a.text ++ " + " ++ b.text ++ ")"
    | c => c.text

end CostExp

/-- What a program assumes about a C function. This is data, taken from the declaration and
trusted. -/
structure CExt where
  /-- a bound on the function's instructions, or `none` when the declaration gives none -/
  cost : Option CostExp := none
  /-- the function's deepest stack use in bytes, or `none` when the declaration gives none -/
  stack : Option Nat := none
deriving DecidableEq, Repr

/-- The cost for the ledger: the expression, or `unbounded`. -/
def CExt.costText (x : CExt) : String :=
  match x.cost with
  | some c => c.text
  | none => "unbounded"

/-- The stack for the ledger: the bytes, or `unknown`. -/
def CExt.stackText (x : CExt) : String :=
  match x.stack with
  | some n => s!"{n} bytes"
  | none => "unknown"

namespace SysCost

/-- The table `c` with the declared costs of the C externs `cs`, given by symbol. A C extern
without a declared cost has no bound, and every other symbol keeps its bound in `c`. -/
def withC (c : SysCost) (cs : List (String × CExt)) : SysCost where
  bound sym := match cs.lookup sym with
    | some x => x.cost.map fun ce e => ce.eval e
    | none => c.bound sym
  describe sym := match cs.lookup sym with
    | some x => "C function, " ++ x.costText
    | none => c.describe sym

/-- A symbol that is not a C extern of `cs` keeps its bound. -/
theorem withC_bound_of_none {c : SysCost} {cs : List (String × CExt)} {sym : String}
    (h : cs.lookup sym = none) : (c.withC cs).bound sym = c.bound sym := by
  simp [withC, h]

/-- A C call is charged the declared cost of its function. -/
theorem withC_event {c : SysCost} {cs : List (String × CExt)} {e : Event} {x : CExt}
    {ce : CostExp} (h : cs.lookup e.sym = some x) (hc : x.cost = some ce) :
    (c.withC cs).event e = ce.eval e := by
  simp [event, withC, h, hc]

/-- A C extern has a bound exactly when its declaration gives a cost. -/
theorem withC_bounded {c : SysCost} {cs : List (String × CExt)} {sym : String} {x : CExt}
    (h : cs.lookup sym = some x) : (c.withC cs).Bounded sym = x.cost.isSome := by
  simp [Bounded, withC, h]

end SysCost

end Millipede
