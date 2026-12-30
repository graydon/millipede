module

public import Millipede.Target.RV32.ReactorRun
public import Millipede.Link.CHeadline

/-!
# The headline theorem of RISC-V 32 Linux for programs that call C

`link_cfacts` proves what the composition needs of the entries of C functions that RISC-V 32 places
in its machine: placing them changes only the machine's list of entries, a step adds at most one
event by `step_events`, the machine finds an entry by its address, and its call of an entry is
Core's extern call by `Compose.rv32_ccall`. `Compose.rv32_cheadline` is then
`Compose.link_cheadline` for `RV32.link`.
-/

namespace Millipede.RV32

/-- RISC-V 32 satisfies the `LinkTarget.CFacts` obligations for C function entries in its machine.
-/
private theorem link_cfacts : link.CFacts where
  oracle _ _ := rfl
  syscalls _ _ := rfl
  executable oracle loaded _ _ := rfl
  stepEvents oracle loaded _ _ _ stepped := step_events stepped
  noC oracle loaded _ _ below absent := by
    show (Backend.MachEnv.cEntryAt _ _ (wordBits := 32)).map _ = none
    rw [Backend.MachEnv.cEntryAt_withC_none _ (wordBits := 32) below absent]
    rfl
  made oracle loaded _ entry member alone below _ _ ofSig := by
    have found :=
      (machEnv oracle loaded).cEntryAt_withC_alone (wordBits := 32) ⟨member, alone, below⟩
    exact
      ⟨⟨entry, found, ofSig⟩, _, by
        show (Backend.MachEnv.cEntryAt _ _ (wordBits := 32)).map _ = _
        rw [found]
        rfl⟩
  ccall := Link.Compose.rv32_ccall

end Millipede.RV32

namespace Millipede.Link

/-- The headline theorem of RISC-V 32 Linux for programs that call C follows from
`Compose.link_cheadline` for `RV32.link` using `RV32.link_facts`, `RV32.link_cfacts`, and
`RV32.reactorRun`. -/
public theorem Compose.rv32_cheadline : Headline.CStatement RV32.link :=
  Compose.link_cheadline RV32.link_facts RV32.link_cfacts
    (fun h =>
      reactorSim RV32.link_facts RV32.reactorRun h ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩)
    ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

end Millipede.Link
