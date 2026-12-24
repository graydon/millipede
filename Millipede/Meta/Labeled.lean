module

public import Millipede.Core.Syntax

/-!
# Labels

A value of type `Labeled ℓ T` is a `T` that carries the label `ℓ`, which says who may learn it, or
for an integrity lattice how far it is trusted. A program declares its labels as a Lean type with
an instance of `LabelLattice`, which gives their order, their join and their least element, and
the library declares `Secrecy`, the lattice of two labels `public` and `secret`, with `Secret T`
and `Public T` for its labelled types. `Labeled ℓ T` is `T` itself to Lean, so a labelled value
costs nothing, and the elaborator reads the label from the type as written and erases it before
Core.

`mp def` tracks the label of every expression and refuses a flow to a lower label, and with
`set_option mp.constantTime true` it also refuses a secret branch condition, loop bound, array
index or operand of an operation in `ctVariableLatency`. `declassify e` and `endorse e` give `e`
at the least label. `Millipede/Meta/Label.lean` holds the checker.
-/

@[expose] public section

namespace Millipede

/-- A lattice of labels, which is data the elaborator evaluates while it checks a body: the order,
the join and the least label, whether the labels are of integrity rather than of secrecy, and the
class of the capability that `declassify` or `endorse` requires, if one does. -/
class LabelLattice (L : Type) where
  /-- whether information may flow from the first label to the second -/
  le : L → L → Bool
  /-- the least label above both -/
  join : L → L → L
  /-- the least label, of what every observer may see or what is fully trusted -/
  bot : L
  /-- whether the labels say how far a value is trusted, so that `endorse` lowers them, rather
  than who may learn it, so that `declassify` does -/
  integrity : Bool := false
  /-- the class of the capability token a body passes to `declassify` or `endorse`, if one is
  required -/
  release : Option String := none

/-- A `T` labelled `ℓ`. It is `T` to Lean and to Core, and only the elaborator reads the label. -/
abbrev Labeled {L : Type} (_label : L) (T : Type) : Type :=
  T

/-- The two labels of secrecy. -/
inductive Secrecy where
  /-- what every observer may see -/
  | «public»
  /-- what only the program may see -/
  | secret
  deriving DecidableEq, Repr

/-- `public` flows to everything, and `secret` only to itself. -/
def Secrecy.le : Secrecy → Secrecy → Bool
  | .public, _ => true
  | .secret, .secret => true
  | .secret, .public => false

/-- The join of two labels of secrecy. -/
def Secrecy.join : Secrecy → Secrecy → Secrecy
  | .public, b => b
  | .secret, _ => .secret

instance : LabelLattice Secrecy where
  le := Secrecy.le
  join := Secrecy.join
  bot := .public

/-- A secret `T`. -/
abbrev Secret (T : Type) : Type :=
  Labeled Secrecy.secret T

/-- A public `T`, which is what an unlabelled `T` is too. -/
abbrev Public (T : Type) : Type :=
  Labeled Secrecy.public T

/-- The two labels of integrity. -/
inductive Trust where
  /-- what the program computed or checked -/
  | trusted
  /-- what came from outside unchecked -/
  | untrusted
  deriving DecidableEq, Repr

/-- `trusted` flows to everything, and `untrusted` only to itself. -/
def Trust.le : Trust → Trust → Bool
  | .trusted, _ => true
  | .untrusted, .untrusted => true
  | .untrusted, .trusted => false

/-- The join of two labels of integrity. -/
def Trust.join : Trust → Trust → Trust
  | .trusted, b => b
  | .untrusted, _ => .untrusted

instance : LabelLattice Trust where
  le := Trust.le
  join := Trust.join
  bot := .trusted
  integrity := true

/-- `x` released at the least label of a secrecy lattice. `mp def` reads a call of this function
as `declassify x`, or `declassify (&t) x` with a capability `t` when the lattice names a class. -/
def declassify {T : Type} (x : T) : T :=
  x

/-- `x` trusted at the least label of an integrity lattice, which `mp def` reads as `declassify`
reads its call. -/
def endorse {T : Type} (x : T) : T :=
  x

/-- The operations whose time some target makes depend on their operands, which constant-time
mode refuses on a secret operand: the union of the targets' lists, `Toolchain.variableLatency`,
which `Millipede/Tests/MetaLabels.lean` checks. -/
def ctVariableLatency : List Core.BinOp :=
  [.div, .mod]

end Millipede
