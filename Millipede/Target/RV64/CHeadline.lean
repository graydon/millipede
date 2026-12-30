module

public import Millipede.Target.RV64.ReactorRun
public import Millipede.Link.CHeadline

/-!
# The headline theorem of RISC-V 64 Linux for programs that call C

`link_cfacts` proves what the composition needs of the entries of C functions that RISC-V 64 places
in its machine: placing them changes only the machine's list of entries, a step adds at most one
event by `step_events`, the machine finds an entry by its address, and its call of an entry is
Core's extern call by `Compose.rv64_ccall`. `Compose.rv64_cheadline` is then
`Compose.link_cheadline` for `RV64.link`.
-/

namespace Millipede.RV64

/-- RISC-V 64 satisfies the `LinkTarget.CFacts` obligations for C function entries in its machine.
-/
private theorem link_cfacts : link.CFacts where
  oracle _ _ := rfl
  syscalls _ _ := rfl
  executable oracle loaded _ _ := rfl
  stepEvents oracle loaded _ _ _ stepped := step_events stepped
  noC oracle loaded _ _ below absent := by
    show (Backend.MachEnv.cEntryAt _ _).map _ = none
    rw [Backend.MachEnv.cEntryAt_withC_none _ (wordBits := 64) below absent]
    rfl
  made oracle loaded _ entry member alone below _ _ ofSig := by
    have found :=
      (machEnv oracle loaded).cEntryAt_withC_alone (wordBits := 64) ⟨member, alone, below⟩
    exact
      ⟨⟨entry, found, ofSig⟩, _, by
        show (Backend.MachEnv.cEntryAt _ _).map _ = _
        rw [found]
        rfl⟩
  ccall := Link.Compose.rv64_ccall

end Millipede.RV64

namespace Millipede.Link

/-- The headline theorem of RISC-V 64 Linux for programs that call C follows from
`Compose.link_cheadline` for `RV64.link` using `RV64.link_facts`, `RV64.link_cfacts`, and
`RV64.reactorRun`. -/
public theorem Compose.rv64_cheadline : Headline.CStatement RV64.link :=
  Compose.link_cheadline RV64.link_facts RV64.link_cfacts
    (fun h =>
      reactorSim RV64.link_facts RV64.reactorRun h ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩)
    ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

end Millipede.Link
