module

public import Millipede.Compile.LowerProof
public import Millipede.Compile.LinearizeProof

@[expose] public section

/-!
# The statements of the lowering's two headline theorems

`lowerAccIn.Statement` says that every Flat state that a lowered program reaches while its live
blocks stay apart makes only accesses that Lin allows, inside one live block. `lower_sound.Statement`
says that the lowered program forward-simulates the source program with factor `1`, when every
state it reaches keeps its live blocks apart, and `lowerBoundary.Statement` adds where a related
Flat state stands after each reactor step. Both take the memory refinement's hypotheses as a
predicate `memHyp`, which the theorem that proves them instantiates with `Flat.MemHyp`, because
`MemHyp`'s fields cite the lowering's refinement judgment. The selection's closing lemma
`FwdSimOn.close` gives the hypothesis `hsep` of `lower_sound` from `lowerAccIn`.
-/

namespace Millipede.Flat

/-- Every state that the lowered program `fp` of `p` reaches from a start whose root block has
`p.mainData` bytes, along a run whose every state keeps its live blocks apart, makes only accesses
inside a live block. -/
def lowerAccIn.Statement (memHyp : Program → Prop) : Prop :=
  ∀ (p : Program) (fp : Prog), lower p = .ok fp → memHyp p →
    ∀ (costModel : CostModel) (oracle : Oracle) (start : Start), start.root.size = p.mainData →
      ∀ s, (Flat.sem costModel).ReachOn (·.blocks.Sep) oracle (fp.init start) s → Lin.MemIn s

/-- The lowered program `fp` of `p` forward-simulates `p`'s reactor semantics with factor `1` from
a start whose root block has `p.mainData` bytes, when every state that `fp` reaches keeps its live
blocks apart. -/
def lower_sound.Statement (memHyp : Program → Prop) : Prop :=
  ∀ (p : Program) (fp : Prog), lower p = .ok fp → memHyp p →
    ∀ (oracle : Oracle) (costModel : CostModel) (start : Start), start.root.size = p.mainData →
      (∀ s, Flat.Reach costModel oracle (fp.init start) s → s.blocks.Sep) →
      ∃ sim : FwdSim (p.sem oracle costModel) (Flat.sem costModel) oracle, sim.factor = 1 ∧
        ∃ i, sim.R i 0 (fp.init start)

/-- `lower_sound`'s simulation also says where the lowered program stands at a reactor-step
boundary: a Flat state related to the source after reactor step `k + 1` either has halted or runs
the reactor loop `while 1` with no pending continuation. The cost bound needs this to know that Lin
is then at the loop's test. -/
def lowerBoundary.Statement (memHyp : Program → Prop) : Prop :=
  ∀ (p : Program) (fp : Flat.Prog), Flat.lower p = .ok fp → memHyp p →
    ∀ (oracle : Oracle) (costModel : CostModel) (start : Start), start.root.size = p.mainData →
      (∀ s, Flat.Reach costModel oracle (fp.init start) s → s.blocks.Sep) →
      ∃ sim : FwdSim (p.sem oracle costModel) (Flat.sem costModel) oracle, sim.factor = 1 ∧
        (∃ i, sim.R i 0 (fp.init start)) ∧
        ∀ i k t, sim.R i (k + 1) t → t.world.halted = false →
          ∃ body, t.cur = .while .skip (.imm 1) body ∧ t.kont = []

/-- The boundary statement implies `lower_sound`'s. -/
theorem lowerBoundary.Statement.sound {memHyp : Program → Prop} (h : lowerBoundary.Statement memHyp) :
    Flat.lower_sound.Statement memHyp := by
  intro p fp hl hH oracle costModel start hroot hsep
  obtain ⟨sim, hf, hR, -⟩ := h p fp hl hH oracle costModel start hroot hsep
  exact ⟨sim, hf, hR⟩

end Millipede.Flat
