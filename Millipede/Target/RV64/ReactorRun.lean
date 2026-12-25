module

public import Millipede.Link.Reactor
public import Millipede.Link.ReactorCall
public import Millipede.Link.Built
public import Millipede.Backend.SelCount
public import Millipede.Target.RV64.LinkFacts
public import Millipede.Target.RV64.SelPatternsEnter
public import Millipede.Target.RV.ReactorRun

/-!
# The RISC-V reactor's run

`RV64.reactorRun` proves `ReactorRun RV64.link` via `RV.reactorRun_of`.
`Compose.rv64_headline` is the headline theorem of RISC-V 64 Linux, `Compose.link_headline` for
`RV64.link` with the simulation `reactorSim` builds from `reactorRun`.
-/

namespace Millipede.RV64

private theorem target_eq' : target = spec.target := by
  simp only [target, RV.TargetSpec.target, spec, RV.TargetSpec.kit, kit]

/-- **The reactor's prologue runs** from a state whose registers but `sp` are undefined. -/
public theorem prologue_state {start : MachState} {T stackLow rb : Nat}
    (sp : start.get .sp = some (BitVec.ofNat 64 T)) (frame : stackLow + reactorStack rb ≤ T)
    (below : T ≤ 2 ^ 47) (writable : start.mem.writable stackLow (T - stackLow) = true) :
    ∃ final regs words,
      target.RunsIn (T - reactorStack rb) T (reactorPrefix rb) start final ∧
        target.Writes regs words start final ∧
        final.get .sp = some (BitVec.ofNat 64 (T - reactorStack rb)) ∧
        (∀ r ∈ target.keptRegs, (final.get r).isSome) ∧
        final.mem.readBytes (T - reactorStack rb) rb = List.replicate rb 0 :=
  RV.prologue_state_of spec target_eq' rfl sp frame (Nat.lt_of_le_of_lt below (by decide)) writable

/-- **RISC-V runs its own reactor.** -/
public def reactorRun : Link.ReactorRun link :=
  RV.reactorRun_of lawsSpec target_eq' patterns "riscv64-linux" textLayout reactorInstrs rfl
    (fun _ => true) reactorStack rfl reactorSteps rfl codeLength
    "RV64.reactorInstrs, run by Millipede.RV64.prologue_state, Millipede.RV64.reactor_enter and Millipede.RV64.reactorRun"
    startState rfl link_facts

end Millipede.RV64

namespace Millipede.Link

/-- **The headline theorem of RISC-V 64 Linux**: it is
`Compose.link_headline` for `RV64.link`, whose machine `reactorSim` proves simulates the source
reactor. -/
public theorem Compose.rv64_headline : Headline.Statement RV64.linux :=
  Compose.link_headline RV64.link_facts (fun h => reactorSim RV64.link_facts RV64.reactorRun h)
    rfl

/-- **The machine's call of C on RISC-V 64 is Core's extern call.** The entry the table marks at an
address for a symbol and signature is `CEntry.ofSig` of them, and the target's call of it means
`cCallMeaning`, so `Pending.CCall.of_table` gives the claim. -/
public theorem Compose.rv64_ccall : Pending.CCall.Statement RV64.link :=
  Pending.CCall.of_table Backend.MachEnv.cEntryAt (fun _ _ _ _ made => made) (fun _ _ => rfl) rfl

end Millipede.Link
