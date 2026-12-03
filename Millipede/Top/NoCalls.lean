module

public import Millipede.Core.Effects
public import Millipede.Top.Sound

@[expose] public section

/-!
# Capabilities on the machine

`p.NoCalls S` says that no source trace of `p` has an event whose symbol is in `S`. The machine
trace of a compiled program is the source trace, by `compile_sound`, so the machine never makes
such a call either. `SoundFor.noCalls` states this for any bytes sound for the program,
`Program.NoCalls.machine` for any compiler with the statement of `compile_sound`, and
`Program.NoCalls.x64` for `compile` on x64 Linux.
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

/-- A program that calls no symbol of `S` compiles, under a sound compiler, to a binary whose
machine run calls no symbol of `S`, at every time and under every oracle. -/
theorem Program.NoCalls.machine {compile : Program → Target → Except String ByteArray}
    {t : Target} (hc : CompileSound.Statement compile t) {p : Program} {S : List String}
    {b : ByteArray} (hb : compile p t = .ok b) (hs : p.Safe) (hn : p.NoCalls S) :
    ∃ s₀, t.fmt.load b.data.toList = some s₀ ∧
      ∀ (oracle : Oracle) (n : Nat), ∀ ev ∈ (Machine.run t s₀ oracle).trace n, ev.sym ∉ S :=
  SoundFor.noCalls (hc p b hb hs) hn

/-- `Program.NoCalls.machine` for `compile` on x64 Linux. -/
theorem Program.NoCalls.x64 {p : Program} {S : List String} {b : ByteArray}
    (hb : compile p x64Linux = .ok b) (hs : p.Safe) (hn : p.NoCalls S) :
    ∃ s₀, x64Linux.fmt.load b.data.toList = some s₀ ∧
      ∀ (oracle : Oracle) (n : Nat), ∀ ev ∈ (Machine.run x64Linux s₀ oracle).trace n, ev.sym ∉ S :=
  Program.NoCalls.machine compile_sound hb hs hn

end Millipede
