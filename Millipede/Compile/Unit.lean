module

public import Millipede.Compile.Hoist
public import Millipede.Opt.Config

@[expose] public section

/-!
# The compilation unit

The compiler is split where the program becomes plain data, after lowering. The frontend checks
a typed `Program`, runs the Core passes and lowers the result to Flat, and the backend compiles
the Flat program to bytes. A `CompUnit` is what passes between them. It holds no Lean function or
proof, so it can be written to a file and read back by a program that does not load the frontend.

A unit holds the program's name, description and safety theorem, its externs and the size of its
static memory, which the assumption ledger prints, and one section per target. The Core passes
take the target's cost and frame models, so the optimised program, and with it the Flat program,
can differ between targets. A section holds the source program's stack bound and reactor-step
costs under that target's models and the candidates of the section's `Code`.

A candidate is a configuration of Core passes with the Flat program lowered from the source
optimised by it, in the table form of `Flat.hoist`, or the frontend's refusal of that program. The
backend compiles the first candidate it accepts, so the candidates after the first are the fallbacks
to fewer passes, in the order the compiler tries them.
-/

namespace Millipede.Compile

deriving instance DecidableEq for Opt.Config
deriving instance DecidableEq for Except

/-- A lowered program: the Flat program in table form, with each distinct callee once, and the
size in bytes of the data block of the entry function, which holds the program's state. -/
structure Lowered where
  tab : Flat.Tab.Prog
  mainData : Nat
deriving Repr, DecidableEq

/-- The backend's input for one target. Each candidate is a configuration of Core passes with its
lowered program held as a `β`, which is `Except String Lowered` in a unit and a `Thunk` of it
inside the compiler, so that a fallback is lowered only when it is tried. When `wrap` holds, a
refusal is reported as a refusal of the optimised program. -/
structure Code (β : Type) where
  cands : List (Opt.Config × β)
  wrap : Bool
deriving Repr, DecidableEq

/-- The code with every candidate's lowered program computed. -/
def Code.force {α : Type} (c : Code (Thunk α)) : Code α :=
  ⟨c.cands.map fun x => (x.1, x.2.get), c.wrap⟩

end Compile

/-- What a unit holds for one target, named by `target`. `stack` is the source program's stack bound
`p.stackOwn t.frameModel`, and `cost0` and `cost1` bound the instructions of reactor step 0 and of
every later step, `p.stepCost k oracle t.costModel` for the oracle answering 0. -/
structure UnitSec (β : Type) where
  target : String
  stack : Nat
  cost0 : Nat
  cost1 : Nat
  code : Compile.Code β
deriving Repr, DecidableEq

/-- A compilation unit whose candidates are held as `β`. `widths` are the widths of a size in bits
of the targets the program is proved safe for, and `narrow` is the chain of `requires` that keeps
it from the others, empty when it is proved for both. `opt` is the configuration of Core passes
that the frontend was asked for, `externs` the extern symbols the program calls, `cExts` the C
functions among them with the cost and stack each declares, and `mainData` the size in
bytes of the data block of the entry function. -/
structure UnitOf (β : Type) where
  name : String
  desc : String
  safeThm : String
  widths : List Nat
  narrow : String
  externs : List String
  cExts : List (String × CExt)
  mainData : Nat
  opt : Opt.Config
  secs : List (UnitSec β)
deriving Repr, DecidableEq

/-- A compilation unit, which is plain data. -/
abbrev CompUnit := UnitOf (Except String Compile.Lowered)

/-- The unit with every candidate's lowered program computed. -/
def UnitOf.force {α : Type} (u : UnitOf (Thunk α)) : UnitOf α :=
  { u with secs := u.secs.map fun s => { s with code := s.code.force } }

/-- The section of target `t`. -/
def UnitOf.sec? {β : Type} (u : UnitOf β) (t : String) : Option (UnitSec β) :=
  u.secs.find? (·.target == t)

end Millipede
