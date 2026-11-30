module

public import Millipede.Object.ModuleSound
public import Millipede.Core.LibProgram

@[expose] public section

/-!
# Soundness for library programs

A library program compiles through its closed program, so each compiler of closed programs is a
compiler of library programs, and its soundness theorem carries over by
`CompileSound.Statement.lib`. The trace in each conclusion is the library program's own.
-/

namespace Millipede

/-- The statement of `compile_sound` for library programs and a compiler `compile` of them. The
trace is the library program's own, in which every call reads its callee from the library, and the
stack and step bounds are those of its closed program. -/
def CompileSound.LibStatement (compile : LibProgram → Target → Except String ByteArray)
    (t : Target) : Prop :=
  ∀ (p : LibProgram) (b : ByteArray), compile p t = .ok b → p.Safe →
    ∃ s₀, t.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle,
        let m := Machine.run t s₀ oracle
        m.NeverStuck ∧
        TraceEq m.trace (p.events oracle) ∧
        m.StackWithin (p.closed.stackBytes t.frameModel) ∧
        m.StepsWithin (p.events oracle) (fun k => p.closed.stepCost k oracle t.costModel)

/-- A sound compiler of closed programs compiles a library program soundly through its closed
program. -/
theorem CompileSound.Statement.lib {compile : Program → Target → Except String ByteArray}
    {t : Target} (h : CompileSound.Statement compile t) :
    CompileSound.LibStatement (fun p => compile p.closed) t := by
  intro p b hc hs
  obtain ⟨s₀, hl, hm⟩ := h p.closed b hc (LibProgram.closed_safe hs)
  refine ⟨s₀, hl, fun oracle => ?_⟩
  have := hm oracle
  rw [LibProgram.closed_events] at this
  exact this

/-- `compile_sound` for library programs. -/
theorem compile_sound_lib : CompileSound.LibStatement (fun p => compile p.closed) x64Linux :=
  compile_sound.lib

/-- `compileWith_sound` for library programs. -/
theorem compileWith_sound_lib (o : Compile.Options) :
    CompileSound.LibStatement (fun p => compileWith o p.closed) x64Linux :=
  (compileWith_sound o).lib

/-- `compileModular_sound` for library programs. -/
theorem compileModular_sound_lib (o : Compile.Options) (modOf : String → String) (top : String)
    (extras : FnTable) :
    CompileSound.LibStatement (fun p => compileModular o modOf top extras p.closed) x64Linux :=
  (compileModular_sound o modOf top extras).lib

end Millipede
