module

public import Millipede.Core.Effects
public import Millipede.Top.Statement

@[expose] public section

/-!
# Capabilities on the machine

`p.NoCalls S` says that no source trace of `p` has an event whose symbol is in `S`. Bytes sound for
the program show only source traces, so the machine never makes such a call either, which
`SoundFor.noCalls` states.
-/

namespace Millipede

/-- Bytes that are sound for a program that calls no symbol of `S` load to a machine run that calls
no symbol of `S`, at every time and under every oracle. -/
theorem SoundFor.noCalls {t : Target} {p : Program} {bs : List UInt8} (hsound : SoundFor t p bs)
    {S : List String} (hn : p.NoCalls S) :
    ∃ s₀, t.fmt.load bs = some s₀ ∧
      ∀ (oracle : Oracle) (n : Nat), ∀ ev ∈ (Machine.run t s₀ oracle).trace n, ev.sym ∉ S := by
  obtain ⟨s₀, hl, h⟩ := hsound
  refine ⟨s₀, hl, fun oracle n ev hm => ?_⟩
  obtain ⟨m, hp⟩ := (h oracle).2.1.1 n
  exact hn oracle m ev (hp.subset hm)

end Millipede
