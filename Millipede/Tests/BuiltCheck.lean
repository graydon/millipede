module

public import Millipede.Link.Built
public import Millipede.Tests.E2EPrograms
meta import Millipede.Link.Built
meta import Millipede.Tests.E2EPrograms

/-!
# The typing claim on compiled examples

The guards below evaluate the part of the claim `Link.Pending.Typed.Statement` that a run decides,
on the source reactors of `countdown`, `bumper` and `multi`: `reactorTyped` checks that each call
of `init` and `step` in the reactor's run gives back a root whose encoding has the root's size.

Seeding a bug in the size the check expects, eight bytes more than the root's, makes
`reactorTyped` fail, as the last guard shows.
-/

namespace Millipede.Tests.BuiltCheck

open Millipede.Core Millipede.Tests.E2E

/-- Run `init` and then `step` of a program's source reactor for at most `fuel` calls, checking
that each call gives back a unit result and a root whose encoding has the root's size and
`slack` more bytes, as a call of the reactor's signature can write it when `slack` is zero. -/
def reactorTypedFrom (program : TestProgram) (slack : Nat) : Nat → String → Val → World → Bool
  | 0, _, _, _ => true
  | fuel + 1, sym, root, world =>
    match program.meaning zeroOracle sym [root] world with
    | some { result := .unit, finals := [root'], world := world' } =>
      let size : Nat := program.entry.root.size .w64 + slack
      ((program.entry.root.encode .w64 root').map (·.length)) == some size &&
        ((Link.Reactor.cutAtExit linuxExits (world'.drop world.length)).2 ||
          reactorTypedFrom program slack fuel program.entry.step root' world')
    | _ => false

/-- Whether each call of the source reactor's run of a program gives back a root whose encoding
has the root's size and `slack` more bytes. -/
def reactorTyped (slack : Nat) (program : TestProgram) : Bool :=
  match program.entry.rootStart .w64 with
  | some root => reactorTypedFrom program slack 10 program.entry.init root []
  | none => false

#guard reactorTyped 0 countdown
#guard reactorTyped 0 bumper
#guard reactorTyped 0 multi

-- a root of a size other than its type's is caught
#guard !reactorTyped 8 multi

end Millipede.Tests.BuiltCheck
