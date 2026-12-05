module

public import Millipede.Top.BuildOne
public import Millipede.Top.Statement
public import Millipede.Top.Sound

@[expose] public section

/-!
# Open statements about the bytes of a program built as one module

Bytes sound for a program (`SoundFor`) bound the machine instructions of reactor step `k` by the
static cost `p.stepCost k oracle t.costModel` and the machine's stack by the source bound
`p.stackOwn t.frameModel`. The statements here are the sharper bounds for the bytes that
`Mod.buildOne` builds, and none of them is proved.

`ModulePath.Statement` says that a bound `B` on the steps that the source semantics takes in each
reactor step carries to the machine, so that the image executes at most `B k` instructions in step
`k`. `ModuleStack.Statement` says that the machine's stack stays within the stack size that the
image asks the kernel for, which is at most the source bound. `BuildOneChecks.Statement` says that
the build refuses a program that the borrow checker rejects or that has a building block without a
certificate of its law, so every program it accepts is well formed and lawful.
-/

namespace Millipede

/-- For a program that built as one module to the bytes `b`, is `Safe`, and whose reactor steps
take at most `B k` steps of the source semantics under x64's cost model for every oracle, the
machine run from the loaded state executes at most `B k` instructions in reactor step `k`. -/
def ModulePath.Statement : Prop :=
  ∀ (p : Program) (b : ByteArray) (B : Nat → Nat), Mod.buildOne {} p x64Linux = .ok b → p.Safe →
    (∀ oracle k, p.stepSteps oracle x64Linux.costModel k ≤ B k) →
    ∃ s₀, x64Linux.fmt.load b.data.toList = some s₀ ∧
      ∀ oracle : Oracle, (Machine.run x64Linux s₀ oracle).StepsWithin (p.events oracle) B

/-- For a program that built as one module to the bytes `b` and is `Safe`, the bytes load to the
initial state of an image whose stack size is at most the source bound, and the machine's stack
stays within that stack size for every oracle. -/
def ModuleStack.Statement : Prop :=
  ∀ (p : Program) (b : ByteArray), Mod.buildOne {} p x64Linux = .ok b → p.Safe →
    ∃ img : Image, x64Linux.fmt.load b.data.toList = some (img.init x64Linux.abi) ∧
      img.stackSize ≤ p.stackOwn x64Linux.frameModel ∧
      ∀ oracle : Oracle, (Machine.run x64Linux (img.init x64Linux.abi) oracle).StackWithin img.stackSize

/-- Every program that `Mod.buildOne` builds is accepted by the borrow checker and is lawful. -/
def BuildOneChecks.Statement : Prop :=
  ∀ (o : Compile.Options) (p : Program) (t : Target) (b : ByteArray),
    Mod.buildOne o p t = .ok b → p.wf = true ∧ p.Lawful

end Millipede
