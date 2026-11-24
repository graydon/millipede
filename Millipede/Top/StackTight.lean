module

public import Millipede.Top.SoundA64

@[expose] public section

/-!
# The stack the image asks for

`compile_sound` bounds the machine's stack by `p.stackBytes t.φ`, which is computed from the
source and charges every frame its Core size. The compiler computes a second bound after register
allocation, the Lin program's `stackBytes`, and writes it into the image as the stack size it asks
the kernel for. `compile_stack_tight` says that the machine's stack stays within that size, and that
the size is at most the source bound.

`CompileStack.Statement compile t` states this for a compiler and a target: for a program that
compiled to the bytes `b` and is `Safe`, there is an image `img` whose initial state the loader
model produces from `b`, whose stack size is at most `p.stackBytes t.φ`, and from whose initial
state the machine keeps its stack within `img.stackSize` bytes for every oracle.

The proof uses the same backend laws as `compile_sound`, which say that the machine keeps its
stack within the image's stack size and that this size is at most the bound of the linearized
program, which the lowering and the Core passes do not raise.
-/

namespace Millipede

/-- The statement of `compile_stack_tight` for a compiler `compile` and a target `t`. -/
def CompileStack.Statement (compile : Program → Target → Except String ByteArray)
    (t : Target) : Prop :=
  ∀ (p : Program) (b : ByteArray), compile p t = .ok b → p.Safe →
    ∃ img : Image, t.fmt.load b.data.toList = some (img.init t.abi) ∧
      img.stackSize ≤ p.stackBytes t.φ ∧
      ∀ ω : Oracle, (Machine.run t (img.init t.abi) ω).StackWithin img.stackSize

/-- `CompileStack.Statement` for every lawful backend. -/
theorem compileWith_stack_of_backend (o : Compile.Options) (B : Backend) (hB : B.Laws)
    (hreg : Backend.of? B.target o = some B) :
    CompileStack.Statement (compileWith o) B.target := by
  intro p b hc hs
  obtain ⟨B', hB', -, q, hq, h⟩ := Compile.compile_spec hc
  rw [hreg] at hB'; cases hB'
  obtain ⟨fp, A, obj, img, hm, hl, hA, hbud, ho, hk, hw⟩ := Compile.bytesOf_spec h
  have hL := checks_lawful hm
  simp only [Compile.checks, Bool.and_eq_true] at hm
  have hH : Flat.MemHyp q := Flat.MemHyp.of_checks hl hm.2 hL (Opt.Sim.safe hq hs)
  obtain ⟨hsz, hrun⟩ := hB.run hl hH hA hbud (Asm.objectsOf_assemble ho) hk
  exact ⟨img, hB.load_write img _ hw, Nat.le_trans hsz (Nat.le_trans
    (Lin.lower_linearize_stackBytes_le B.target.φ hl q.memBytes) (Opt.Sim.stackBytes_le hq)),
    fun ω => (hrun ω).2.2.1⟩

/-- The machine's stack stays within the stack size that the compiled image asks for, which is at
most the source bound `p.stackBytes X64.φ`, for x64 Linux, with no hypotheses. -/
theorem compile_stack_tight : CompileStack.Statement compile x64Linux :=
  compileWith_stack_of_backend {} x64Backend (x64Backend_laws {}) rfl

/-- `compile_stack_tight` for arm64 Linux. -/
theorem compile_stack_tight_arm64 : CompileStack.Statement compile arm64Linux :=
  compileWith_stack_of_backend {} a64Backend (a64Backend_laws {}) rfl

end Millipede
