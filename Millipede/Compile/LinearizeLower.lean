module

public import Millipede.Compile.LinearizeProof
public import Millipede.Compile.LowerProg

@[expose] public section

/-!
# Lowering followed by linearization

With its data region at an address `D`, the lowering `lower` keeps every Core value in byte memory
at addresses `[D, D + Program.memBytes)`, with the root at `D` and every activation's values above
it, and its Lin image `linearize fp M` has that data region. The generic simulation
`linearize_sim` takes as a hypothesis that every access lies in the region. `lowerInBounds`
discharges it for a lowered program that meets `MemHyp` and a region that fits below `2^64`,
because every byte that `lower`'s code touches lies in the static memory it allocated. The memory
refinement carries this fact, since its runs are bounded, every access of a term is below
`bp + n + e.memNeed`, and the reactor's runs pass through every reachable state.

Composed with `lower`, the reactor semantics of a Core program is then simulated with factor 1 by
its Lin image with the data region `[D, D + p.memBytes)`, given `MemHyp p`. It follows that the Lin
run never gets stuck and has the program's trace.

See doc/design/compiler.md.
-/

namespace Millipede.Lin

section Span
variable {D : UInt64} {M : Nat} {L : Flat.Span} (hlo : L.lo = D.toNat) (hhi : L.hi = D.toNat + M)
include hlo hhi

/-- An access in the span `[D, D + M)` lies in the data region at `D` of `M` bytes. -/
theorem inDataN_of_span {a n : Nat} (h : L.lo ≤ a ∧ a + n ≤ L.hi) (b : UInt64) (hb : b.toNat = a) :
    inDataN D M b n = true := by
  simp only [inDataN, decide_eq_true_eq]; omega

theorem extInData_of_extAccIn {f : Flat.Frame} :
    ∀ (as : List Flat.ExtArg), Flat.ExtAccIn L f as → extInData D M f as = true
  | [], _ => rfl
  | .mem _ _ :: as, h | .outMem _ _ :: as, h | .wordOut _ :: as, h => by
    simp only [extInData, Bool.and_eq_true]
    exact ⟨inDataN_of_span hlo hhi h.1 _ rfl, extInData_of_extAccIn as h.2⟩
  | .word _ :: as, h | .bytes _ :: as, h | .out _ :: as, h =>
    extInData_of_extAccIn (f := f) as h

/-- An access in the span `[D, D + M)` lies in the data region at `D` of `M` bytes. -/
theorem memIn_of_accIn {s : Flat.State} (h : Flat.AccIn L s) : MemIn D M s := by
  obtain ⟨cur, kont, frame, mem, world, clock, blocks⟩ := s
  cases cur with
  | load w x a off => exact inDataN_of_span hlo hhi h _ rfl
  | store w a off b => exact inDataN_of_span hlo hhi h _ rfl
  | ext _ _ _ args _ => exact extInData_of_extAccIn hlo hhi args h
  | _ => simp [MemIn]

end Span

/-- The accesses of `lower` stay in its static memory. For a program that meets the hypotheses of
the memory refinement and a data region at `D` that fits below `2^64`, the Flat code of `lower`
touches only addresses in `[D, D + p.memBytes)`, which hold the root, the next root and the
activations' regions below the watermark. -/
theorem lowerInBounds (p : Program) (fp : Flat.Prog) (h : Flat.lower p = .ok fp)
    (hH : Flat.MemHyp p) (D : UInt64) (hD : D.toNat + p.memBytes < UInt64.size) (costModel : CostModel)
    (oracle : Oracle) (start : Start) : InBounds costModel D oracle fp p.memBytes start := by
  intro s hs
  unfold Flat.lower at h
  split at h
  · cases h
    exact memIn_of_accIn rfl rfl (Flat.lowerProg_accIn p oracle costModel hH D hD start s hs)
  · cases h

/-! ## Composed with `lower` -/

/-- Under the hypotheses of the memory refinement, the reactor semantics of `p` is simulated with
factor 1 by the Lin semantics of `linearize fp p.memBytes` with its data region at `D`, from source
state `0` to its initial state, for every `D` whose region fits below `2^64` and every start whose
root block is that region. -/
theorem lower_linearize_sound (p : Program) (fp : Flat.Prog) (h : Flat.lower p = .ok fp)
    (hH : Flat.MemHyp p) (D : UInt64) (hD : D.toNat + p.memBytes < UInt64.size) (oracle : Oracle)
    (costModel : CostModel) (start : Start) (hroot : start.root.base = D ∧ start.root.size = p.memBytes) :
    ∃ sim : FwdSim (p.sem oracle costModel) (Lin.sem costModel D (linearize fp p.memBytes)) oracle, sim.factor = 1 ∧
      ∃ i, sim.R i (0 : Nat) ((linearize fp p.memBytes).init start) := by
  have hB := lowerInBounds p fp h hH D hD costModel oracle start
  obtain ⟨sim₁, hf₁, i₁, hR₁⟩ := Flat.lower_sound p fp h hH D hD oracle costModel start
  refine ⟨sim₁.comp (linearize_sim fp p.memBytes D oracle costModel start hroot hB), ?_,
    (measure (fp.init start), i₁), fp.init start, hR₁,
    linearize_sim_init fp p.memBytes D oracle costModel start hroot hB⟩
  show 1 * sim₁.factor = 1
  rw [hf₁]

/-- The Lin run of a lowered program never gets stuck, and in particular never accesses memory
outside its data region. -/
theorem lower_linearize_neverStuck (p : Program) (fp : Flat.Prog)
    (h : Flat.lower p = .ok fp) (hH : Flat.MemHyp p) (D : UInt64)
    (hD : D.toNat + p.memBytes < UInt64.size) (oracle : Oracle) (costModel : CostModel) (start : Start)
    (hroot : start.root.base = D ∧ start.root.size = p.memBytes) :
    (Lin.sem costModel D (linearize fp p.memBytes)).NeverStuck oracle ((linearize fp p.memBytes).init start) := by
  obtain ⟨sim, _, i, hR⟩ := lower_linearize_sound p fp h hH D hD oracle costModel start hroot
  exact sim.neverStuck hR (p.sem_neverStuck oracle costModel oracle 0)

/-- The Lin run of a lowered program has the program's trace. -/
theorem lower_linearize_traceEq (p : Program) (fp : Flat.Prog)
    (h : Flat.lower p = .ok fp) (hH : Flat.MemHyp p) (D : UInt64)
    (hD : D.toNat + p.memBytes < UInt64.size) (oracle : Oracle) (costModel : CostModel) (start : Start)
    (hroot : start.root.base = D ∧ start.root.size = p.memBytes) :
    TraceEq ((Lin.sem costModel D (linearize fp p.memBytes)).traceAt oracle
      ((linearize fp p.memBytes).init start)) (p.events oracle) := by
  obtain ⟨sim, _, i, hR⟩ := lower_linearize_sound p fp h hH D hD oracle costModel start hroot
  have h₁ := sim.traceEq (Lin.sem_mono costModel D _) hR (p.sem_neverStuck oracle costModel oracle 0)

  rw [Program.sem_traceAt] at h₁
  exact h₁.symm.trans (p.traceEq_traceAfter oracle)

end Millipede.Lin
