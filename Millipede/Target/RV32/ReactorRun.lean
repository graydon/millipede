module

public import Millipede.Link.Reactor
public import Millipede.Link.ReactorCall
public import Millipede.Link.Built
public import Millipede.Backend.SelCount
public import Millipede.Target.RV32.LinkFacts
public import Millipede.Target.RV32.SelPatternsEnter
public import Millipede.Target.RV.ReactorRun

/-!
# The RISC-V 32 reactor's run

`RV32.reactorRun` proves `ReactorRun RV32.link` via `RV.reactorRun_of`, and `RV32.reactor_sim` is
`reactorSim RV32.link_facts RV32.reactorRun`.
-/

namespace Millipede.RV32

private theorem target_eq' : target = spec.target := by
  simp only [target, RV.TargetSpec.target, spec, RV.TargetSpec.kit, kit]
  rfl

/-- **The reactor's prologue runs** from a state whose registers but `sp` are undefined. -/
public theorem prologue_state {start : MachState} {T stackLow rb : Nat}
    (sp : start.get .sp = some (BitVec.ofNat 32 T)) (frame : stackLow + reactorStack rb ≤ T)
    (below : T < 2 ^ 32) (writable : start.mem.writable stackLow (T - stackLow) = true) :
    ∃ final regs words,
      target.RunsIn (T - reactorStack rb) T (reactorPrefix rb) start final ∧
        target.Writes regs words start final ∧
        final.get .sp = some (BitVec.ofNat 32 (T - reactorStack rb)) ∧
        (∀ r ∈ target.keptRegs, (final.get r).isSome) ∧
        final.mem.readBytes (T - reactorStack rb) rb = List.replicate rb 0 :=
  RV.prologue_state_of spec target_eq' rfl sp frame below writable

/-- **RISC-V 32 runs its own reactor.** -/
public def reactorRun : Link.ReactorRun link :=
  RV.reactorRun_of lawsSpec target_eq' patterns "riscv32-linux" textLayout reactorInstrs rfl
    (fun _ => true) reactorStack rfl reactorSteps rfl codeLength "RV32.reactorInstrs"
    startState rfl link_facts

/-- **RISC-V 32 simulates the source reactor**, given that the build and the loader place the
reactor and the code of `init` and `step`. -/
public theorem reactor_sim (placed : Link.ReactorCode.Holds link) : Link.ReactorSim link :=
  Link.reactorSim link_facts reactorRun placed

end Millipede.RV32

namespace Millipede.Link

/-- **The headline theorem of RISC-V 32 Linux**, from the theorems of the passes and the proof
that the target's machine simulates the reactor: it is `Compose.link_headline` for `RV32.link`,
whose machine `reactorSim` proves simulates the source reactor. -/
public theorem Compose.rv32_headline : Headline.Statement RV32.linux :=
  Compose.link_headline RV32.link_facts (fun h => reactorSim RV32.link_facts RV32.reactorRun h)

/-- **The machine's call of C on RISC-V 32 is Core's extern call.** The entry the table marks at an
address for a symbol and signature is `CEntry.ofSig` of them, and the target's call of it means
`cCallMeaning`, so `Pending.CCall.of_table` gives the claim. -/
public theorem Compose.rv32_ccall : Pending.CCall.Statement RV32.link :=
  Pending.CCall.of_table (fun env addr => env.cEntryAt addr (wordBits := 32))
    (fun _ _ _ _ made => made) (fun _ _ => rfl)

end Millipede.Link
