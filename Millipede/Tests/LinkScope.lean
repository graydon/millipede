module

public import Millipede.Link.Built

/-!
# The scope of the theorems of one function and one module

The theorem of one function, `FnBuild.realises`, assumes of the program only that the symbols the
function calls realise their declarations, and the theorem of one module, `UnitBuild.realises`,
only what `UnitLinked` says of the module's own symbols and the declarations it is compiled
against. The guards below pin their statements, so a premise about every symbol of the program
cannot be added unseen: seeding one, such as a hypothesis `∀ sym, program.Realises sym` on
`UnitBuild.realises`, changes the printed statement and fails the guard. The shared modularity
patterns refuse the earlier whole-program premise by name.
-/

open Millipede Millipede.Link

/--
info: Millipede.Link.FnBuild.realises {program : ProgramCode} (claims : FnClaims) (fn : FnBuild program)
  (facts : FnFacts program fn) (callees : ∀ (sym : String), sym ∈ fn.calls → program.Realises sym) :
  program.Realises fn.src.name
-/
#guard_msgs in #check FnBuild.realises

/--
info: Millipede.Link.UnitBuild.realises {program : ProgramCode} (claims : FnClaims) (unit : UnitBuild program)
  (linked : UnitLinked program unit.step) (fn : FnBuild program) : fn ∈ unit.fns → program.Realises fn.src.name
-/
#guard_msgs in #check UnitBuild.realises

/-- The premises `UnitLinked` and `UnitMeans` speak of the module's own functions and the
declarations it is compiled against, and `FnFacts` of the function alone. -/
example (program : ProgramCode) (step : CompileStep) :
    UnitLinked program step ↔
      (Driver.compileUnit X64.linuxToolchain step.imports step.module = .ok step.unit ∧
        step.unit.cImports = [] ∧ program.env.syscalls = X64.linuxToolchain.syscalls ∧
        UnitMeans program step ∧ ∀ decl ∈ step.imports, program.Realises decl.name) :=
  ⟨fun linked => ⟨linked.compiled, linked.noC, linked.syscalls, linked.means, linked.imports⟩,
    fun ⟨compiled, noC, syscalls, means, imports⟩ => ⟨compiled, noC, syscalls, means, imports⟩⟩
