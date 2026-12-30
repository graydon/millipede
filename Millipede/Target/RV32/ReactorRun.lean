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

/-- RISC-V 32 runs its own reactor loop. -/
public def reactorRun : Link.ReactorRun link :=
  RV.reactorRun_of lawsSpec patterns (cfg := linkCfg) ⟨rfl, rfl, rfl, link_facts⟩

/-- RISC-V 32 simulates the source reactor whenever the build and loader place the reactor and the
code of `init` and `step`. -/
public theorem reactor_sim (placed : Link.ReactorCode.Holds link) : Link.ReactorSim link :=
  Link.reactorSim link_facts reactorRun placed ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

end Millipede.RV32

namespace Millipede.Link

/-- The headline theorem of RISC-V 32 Linux follows from `Compose.link_headline` for `RV32.link`,
using `reactorSim` to simulate the source reactor. -/
public theorem Compose.rv32_headline : Headline.Statement RV32.linux :=
  Compose.link_headline RV32.link_facts
    (fun h =>
      reactorSim RV32.link_facts RV32.reactorRun h ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩)
    ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

/-- The machine's call of C on RISC-V 32 matches Core's extern call, because every table entry is
built with `CEntry.ofSig` and executed by `cCallMeaning`. -/
public theorem Compose.rv32_ccall : Pending.CCall.Statement RV32.link :=
  Pending.CCall.of_table (fun env addr => env.cEntryAt addr (wordBits := 32))
    (fun _env _addr _sym _sig made => made) (fun _ _ => rfl)

end Millipede.Link
