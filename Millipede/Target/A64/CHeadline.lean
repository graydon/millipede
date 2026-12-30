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

namespace Millipede.A64

/-- AArch64 proves what the composition needs of C function entries in its machine. -/
private theorem link_cfacts : link.CFacts where
  oracle _ _ := rfl
  syscalls _ _ := rfl
  executable oracle loaded addr len := rfl
  stepEvents oracle loaded entries state next stepped := step_events stepped
  noC oracle loaded entries addr below absent := by
    show (Backend.MachEnv.cEntryAt _ _).map _ = none
    rw [Backend.MachEnv.cEntryAt_withC_none _ (wordBits := 64) below absent]
    rfl
  made oracle loaded entries entry member alone below addr sig ofSig := by
    have found :=
      (machEnv oracle loaded).cEntryAt_withC_alone (wordBits := 64) ⟨member, alone, below⟩
    refine ⟨⟨entry, found, ofSig⟩, cCallMeaning oracle entry, ?_⟩
    show (Backend.MachEnv.cEntryAt _ _).map _ = _
    rw [found]
    rfl
  ccall := Link.Compose.a64_ccall

end Millipede.A64

namespace Millipede.Link

/-- The headline theorem of AArch64 Linux for programs that call C instantiates
`Compose.link_cheadline` with `A64.link_facts`, `A64.link_cfacts`, and `A64.reactorRun`. -/
public theorem Compose.a64_cheadline : Headline.CStatement A64.link :=
  Compose.link_cheadline A64.link_facts A64.link_cfacts
    (fun h =>
      reactorSim A64.link_facts A64.reactorRun h ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩)
    ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

end Millipede.Link
