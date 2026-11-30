module

public import Millipede.Top.SoundA64
public import Millipede.Top.Behaviour
public import Millipede.Top.StackTight
public import Millipede.Top.NoCalls
public import Millipede.Top.PathBound

@[expose] public section

/-!
# Consequences of soundness on arm64 Linux

The arm64 instances of the theorems that follow from `compile_sound` on any target: the
behaviour of the example programs, the stack bound of the image, the absence of calls and the
bound on the instructions of a reactor step from a bound on the source's steps.
-/

namespace Millipede

theorem Examples.sound_compile_arm64 : Examples.Sound compile arm64Linux := compile_sound_arm64

theorem Examples.sound_compileWith_arm64 (o : Compile.Options) :
    Examples.Sound (compileWith o) arm64Linux :=
  compileWith_sound_arm64 o

/-- `compile_stack_tight` for arm64 Linux. -/
theorem compile_stack_tight_arm64 : CompileStack.Statement compile arm64Linux :=
  compileWith_stack_of_backend {} a64Backend (a64Backend_laws {}) rfl

/-- `Program.NoCalls.machine` for `compile` on arm64 Linux. -/
theorem Program.NoCalls.arm64 {p : Program} {S : List String} {b : ByteArray}
    (hb : compile p arm64Linux = .ok b) (hs : p.Safe) (hn : p.NoCalls S) :
    ∃ s₀, arm64Linux.fmt.load b.data.toList = some s₀ ∧
      ∀ (oracle : Oracle) (n : Nat), ∀ ev ∈ (Machine.run arm64Linux s₀ oracle).trace n, ev.sym ∉ S :=
  Program.NoCalls.machine compile_sound_arm64 hb hs hn

/-- `CompilePath.Statement` for arm64 Linux and every setting of the options. -/
theorem compileWith_path_arm64 (o : Compile.Options) :
    CompilePath.Statement (compileWith o) arm64Linux :=
  compileWith_path_of_backend o (a64Backend o) (a64Backend_laws o) rfl
    (show arm64Linux.costModel.prim ≤ arm64Linux.costModel.div by decide)

/-- `CompilePath.Statement` for `compile`, which runs every Core pass, on arm64 Linux. -/
theorem compile_path_arm64 : CompilePath.Statement compile arm64Linux := compileWith_path_arm64 {}

end Millipede
