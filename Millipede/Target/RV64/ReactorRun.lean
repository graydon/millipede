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

/-- The RISC-V 64 reactor prologue runs from a state whose registers other than `sp` are undefined
and leaves the root buffer zeroed and all callee-saved registers defined. -/
public theorem prologue_state {start : MachState} {top stackLow rb : Nat}
    (req : RV.PrologueReq (spec := spec) start top stackLow rb) :
    ∃ final, RV.PrologueOut (spec := spec) start final top rb :=
  RV.prologue_state_of spec req

/-- RISC-V 64 runs its own reactor loop. -/
public def reactorRun : Link.ReactorRun link :=
  RV.reactorRun_of lawsSpec patterns (cfg := linkCfg) ⟨rfl, rfl, rfl, link_facts⟩

end Millipede.RV64

namespace Millipede.Link

/-- The headline theorem of RISC-V 64 Linux follows from `Compose.link_headline` for `RV64.link`,
using `reactorSim` to simulate the source reactor. -/
public theorem Compose.rv64_headline : Headline.Statement RV64.linux :=
  Compose.link_headline RV64.link_facts (fun h => reactorSim RV64.link_facts RV64.reactorRun h)

/-- The machine's call of C on RISC-V 64 matches Core's extern call, because every table entry is
built with `CEntry.ofSig` and executed by `cCallMeaning`. -/
public theorem Compose.rv64_ccall : Pending.CCall.Statement RV64.link :=
  Pending.CCall.of_table Backend.MachEnv.cEntryAt (fun _env _addr _sym _sig made => made)
    (fun _ _ => rfl)

end Millipede.Link
