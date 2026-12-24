module

public import Millipede.Target.A64.ReactorRun
public import Millipede.Link.CHeadline

/-!
# The headline theorem of AArch64 Linux for programs that call C

`link_cfacts` proves what the composition needs of the entries of C functions that AArch64 places
in its machine: placing them changes only the machine's list of entries, a step adds at most one
event by `step_events`, the machine finds an entry by its address, and its call of an entry is
Core's extern call by `Compose.a64_ccall`. `Compose.a64_cheadline` is then
`Compose.link_cheadline` for `A64.link`.
-/

@[expose] public section

namespace Millipede.A64

/-- **What AArch64 proves of the entries of C functions in its machine.** -/
theorem link_cfacts : link.CFacts where
  oracle _ _ := rfl
  syscalls _ _ := rfl
  executable _ _ _ _ := rfl
  stepEvents _ _ _ _ _ stepped := step_events stepped
  noC _ _ _ _ below absent := by
    show (Backend.MachEnv.cEntryAt _ _).map _ = none
    rw [Backend.MachEnv.cEntryAt_withC_none _ (wordBits := 64) below absent]
    rfl
  made oracle loaded _ entry member alone below _ _ ofSig := by
    have found := (machEnv oracle loaded).cEntryAt_withC_alone member alone (wordBits := 64) below
    exact
      ⟨⟨entry, found, ofSig⟩, _, by
        show (Backend.MachEnv.cEntryAt _ _).map _ = _; rw [found]; rfl⟩
  ccall := Link.Compose.a64_ccall

end Millipede.A64

namespace Millipede.Link

/-- **The headline theorem of AArch64 Linux for programs that call C**: it is
`Compose.link_cheadline` for `A64.link`, whose machine `reactorSim` proves simulates the source
reactor, and for whose entries of C functions `A64.link_cfacts` proves what the composition
needs. -/
theorem Compose.a64_cheadline : Headline.CStatement A64.link :=
  Compose.link_cheadline A64.link_facts A64.link_cfacts
    (fun h => reactorSim A64.link_facts A64.reactorRun h rfl) rfl

end Millipede.Link
