module

public import Millipede.Top.SoundA64
public import Millipede.Opt.Steps

@[expose] public section

/-!
# Step bounds from the steps a source run takes

`compile_sound` bounds the machine instructions of reactor step `k` by `p.stepCost k ω t.κ`, the
static cost of `init` or `step`, which charges every loop its full count and every branch its
dearer arm. The steps that the source semantics actually takes in step `k`, `p.stepSteps ω t.κ k`,
can be far fewer, and a bound `B` on them can be proved from contracts on the costs of the
functions that the step calls (Millipede/Core/CostContract.lean). `CompilePath.Statement` says
that such a bound carries to the machine: the image of a program whose steps stay within `B`
executes at most `B k` instructions in reactor step `k`. `compile_path` and
`compile_path_arm64` prove it for `compile`, and `compileWith_path` for every setting of the
options.

The image is compiled from the source optimised by the Core passes, and the backend bounds its
instructions by the optimised program's steps. Every pass gives a term that never takes more
steps than its input from the same environment, and keeps the mode in which the step runs or
replaces a step that copies its value, so the optimised program's steps are at most the source's
(`Opt.Config.optimize_pathLe`). The bound needs that a division costs at least another primitive,
because `strength` replaces divisions by shifts and masks, which holds on both targets.
-/

namespace Millipede

/-- For a program that compiled to the bytes `b`, is `Safe`, and whose reactor steps take at most
`B k` steps of the source semantics under the target's cost model for every oracle, the machine
run from the loaded state executes at most `B k` instructions in reactor step `k`. -/
def CompilePath.Statement (compile : Program → Target → Except String ByteArray)
    (t : Target) : Prop :=
  ∀ (p : Program) (b : ByteArray) (B : Nat → Nat), compile p t = .ok b → p.Safe →
    (∀ ω k, p.stepSteps ω t.κ k ≤ B k) →
    ∃ s₀, t.fmt.load b.data.toList = some s₀ ∧
      ∀ ω : Oracle, (Machine.run t s₀ ω).StepsWithin (p.events ω) B

/-- `CompilePath.Statement` for every lawful backend whose cost model charges a division at least
another primitive. The image's instructions in reactor step `k` stay within the steps that the
optimised program takes in that step, by `Backend.Laws.run`, which are at most the source's. -/
theorem compileWith_path_of_backend (o : Compile.Options) (B : Backend) (hB : B.Laws)
    (hreg : Backend.of? B.target o = some B) (hκ : B.target.κ.prim ≤ B.target.κ.div) :
    CompilePath.Statement (compileWith o) B.target := by
  intro p b Bd hc hs hBd
  unfold compileWith at hc
  cases hr : compileRun o p B.target with
  | error => rw [hr] at hc; cases hc
  | ok r =>
    rw [hr] at hc; cases hc
    obtain ⟨bs, c⟩ := r
    have hq := c.optimize_sim B.target.κ B.target.φ p
    obtain ⟨fp, A, obj, img, hm, hl, hA, hbud, ho, hk, hw⟩ :=
      Compile.bytesOf_spec (Compile.compileRun_spec hreg hr).1
    have hL := checks_lawful hm
    simp only [Compile.checks, Bool.and_eq_true] at hm
    have hH := Flat.MemHyp.of_checks hl hm.2 hL (Opt.Sim.safe hq hs)
    refine ⟨_, hB.load_write img _ hw, fun ω => ?_⟩
    obtain ⟨-, -, -, h4⟩ := (hB.run hl hH hA hbud (Asm.objectsOf_assemble ho) hk).2 ω
    rw [← Opt.Sim.events hq ω]
    exact h4.mono fun k => Nat.le_trans (c.optimize_pathLe _ _ hκ p ω k) (hBd ω k)

/-- A bound on the steps that the source semantics takes in each reactor step bounds the
instructions of each reactor step of the image, for x64 and arm64 Linux and every setting of the
options. -/
theorem compileWith_path (o : Compile.Options) :
    CompilePath.Statement (compileWith o) x64Linux ∧
      CompilePath.Statement (compileWith o) arm64Linux :=
  ⟨compileWith_path_of_backend o (x64Backend o) (x64Backend_laws o) rfl
    (show x64Linux.κ.prim ≤ x64Linux.κ.div by decide),
    compileWith_path_of_backend o (a64Backend o) (a64Backend_laws o) rfl
    (show arm64Linux.κ.prim ≤ arm64Linux.κ.div by decide)⟩

/-- `CompilePath.Statement` for `compile`, which runs every Core pass, on x64 Linux. -/
theorem compile_path : CompilePath.Statement compile x64Linux := (compileWith_path {}).1

/-- `CompilePath.Statement` for `compile`, which runs every Core pass, on arm64 Linux. -/
theorem compile_path_arm64 : CompilePath.Statement compile arm64Linux := (compileWith_path {}).2

end Millipede
