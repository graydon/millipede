module

public import Millipede.Compile.LowerFinal

@[expose] public section

/-!
# Lowering followed by linearization

The generic simulation `linearize_sim` of a Flat program by its Lin image takes as a hypothesis
that every reachable Flat state makes only accesses inside a live block (`InBounds`).
`lowerInBounds` discharges it for a lowered program that meets `MemHyp` by `Flat.lowerAccIn`, when
every reachable state keeps its live blocks apart.

Composed with `lower`, the reactor semantics of a Core program is then simulated with factor 1 by
its Lin image, whose main block has `p.mainData` bytes (`lower_linearize_sound`). It follows that
the Lin run never gets stuck and has the program's trace.

See doc/design/compiler.md.
-/

namespace Millipede.Lin

/-- The accesses of `lower` stay in live blocks. For a program that meets the hypotheses of the
memory refinement and a start whose root block has `p.mainData` bytes, every Flat state of the
lowered program that keeps its live blocks apart, as every reachable one does by `hsep`, accesses
memory only inside a live block. -/
theorem lowerInBounds (p : Program) (fp : Flat.Prog) (h : Flat.lower p = .ok fp)
    (hH : Flat.MemHyp p) (costModel : CostModel) (oracle : Oracle) (start : Start)
    (hroot : start.root.size = p.mainData)
    (hsep : ∀ s, Flat.Reach costModel oracle (fp.init start) s → s.blocks.Sep) :
    InBounds costModel oracle fp start := by
  intro s ⟨n, hn⟩
  refine Flat.lowerAccIn p fp h hH costModel oracle start hroot s ⟨n, ?_, fun m u _ hu => ?_⟩
  · rw [Flat.run_eq, hn]
  · rw [Flat.run_eq] at hu; cases hu; exact hsep _ ⟨m, rfl⟩

/-- Under the hypotheses of the memory refinement, the reactor semantics of `p` is simulated with
factor 1 by the Lin semantics of `linearize fp p.mainData`, from source state `0` to its initial
state, for every start whose root block has `p.mainData` bytes, when every reachable Flat state
keeps its live blocks apart. -/
theorem lower_linearize_sound (p : Program) (fp : Flat.Prog) (h : Flat.lower p = .ok fp)
    (hH : Flat.MemHyp p) (oracle : Oracle) (costModel : CostModel) (start : Start)
    (hroot : start.root.size = p.mainData)
    (hsep : ∀ s, Flat.Reach costModel oracle (fp.init start) s → s.blocks.Sep) :
    ∃ sim : FwdSim (p.sem oracle costModel) (Lin.sem costModel (linearize fp p.mainData)) oracle,
      sim.factor = 1 ∧ ∃ i, sim.R i (0 : Nat) ((linearize fp p.mainData).init start) := by
  have hB := lowerInBounds p fp h hH costModel oracle start hroot hsep
  obtain ⟨sim₁, hf₁, i₁, hR₁⟩ := Flat.lower_sound p fp h hH oracle costModel start hroot hsep
  refine ⟨sim₁.comp (linearize_sim fp p.mainData oracle costModel start hB), ?_,
    (measure (fp.init start), i₁), fp.init start, hR₁,
    linearize_sim_init fp p.mainData oracle costModel start hB⟩
  show 1 * sim₁.factor = 1
  rw [hf₁]

/-- The Lin run of a lowered program never gets stuck, and in particular never accesses memory
outside its live blocks. -/
theorem lower_linearize_neverStuck (p : Program) (fp : Flat.Prog) (h : Flat.lower p = .ok fp)
    (hH : Flat.MemHyp p) (oracle : Oracle) (costModel : CostModel) (start : Start)
    (hroot : start.root.size = p.mainData)
    (hsep : ∀ s, Flat.Reach costModel oracle (fp.init start) s → s.blocks.Sep) :
    (Lin.sem costModel (linearize fp p.mainData)).NeverStuck oracle
      ((linearize fp p.mainData).init start) := by
  obtain ⟨sim, _, i, hR⟩ := lower_linearize_sound p fp h hH oracle costModel start hroot hsep
  exact sim.neverStuck hR (p.sem_neverStuck oracle costModel oracle 0)

/-- The Lin run of a lowered program has the program's trace. -/
theorem lower_linearize_traceEq (p : Program) (fp : Flat.Prog) (h : Flat.lower p = .ok fp)
    (hH : Flat.MemHyp p) (oracle : Oracle) (costModel : CostModel) (start : Start)
    (hroot : start.root.size = p.mainData)
    (hsep : ∀ s, Flat.Reach costModel oracle (fp.init start) s → s.blocks.Sep) :
    TraceEq ((Lin.sem costModel (linearize fp p.mainData)).traceAt oracle
      ((linearize fp p.mainData).init start)) (p.events oracle) := by
  obtain ⟨sim, _, i, hR⟩ := lower_linearize_sound p fp h hH oracle costModel start hroot hsep
  have h₁ := sim.traceEq (Lin.sem_mono costModel _) hR (p.sem_neverStuck oracle costModel oracle 0)
  rw [Program.sem_traceAt] at h₁
  exact h₁.symm.trans (p.traceEq_traceAfter oracle)

end Millipede.Lin
