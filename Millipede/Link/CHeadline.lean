module

public import Millipede.Link.Built
public import Millipede.Link.CTable

/-!
# The headline theorem for programs that call C

`Compose.link_cheadline` proves `Headline.CStatement` for a Linux target from the claims of the
passes, the target's proof that its machine simulates the reactor, and `LinkTarget.CFacts`, what the
target proves of the entries of C functions placed in its machine. It is `Compose.link_run` for the
run whose machine holds the entries the table makes, and `HeadlineRun.CLinked.of_table` gives that
run what `CLinked` asks: an address no entry is at is no C entry, so no Millipede function is
one, by `Build.cAddress_apart`; each C function a compile calls is among the table's calls, by
`CallSites`, so its entry is at its symbol's address, alone there, by `cEntries_facts`; and the
machine's call of an entry is Core's extern call, by the target's `Pending.CCall.Statement`.
-/

namespace Millipede.Link

/-- What the composition needs of a target's entries of C functions, beyond `LinkTarget.Facts`:
placing entries in a machine keeps its oracle, its system calls and what it fetches from; a step
of a loaded program's machine with entries adds at most one event; an address no entry is at is
no C entry; an entry that `CEntry.ofSig` makes, alone at its address below `2^64`, is the C entry
of its function, whose call means something; and the machine's call of C is Core's extern call.
This is proof-only evidence. -/
public structure LinkTarget.CFacts (L : LinkTarget) : Prop where
  /-- placing entries keeps the oracle -/
  oracle : ∀ env entries, L.oracle (L.withC env entries) = L.oracle env
  /-- and the system calls -/
  syscalls : ∀ env entries, L.syscalls (L.withC env entries) = L.syscalls env
  /-- and what the machine fetches from -/
  executable :
    ∀ env entries addr count,
      L.executable (L.withC env entries) addr count = L.executable env addr count
  /-- a step adds at most one event -/
  stepEvents : ∀ oracle loaded entries, L.StepsAddEvent (L.withC (L.loadEnv oracle loaded) entries)
  /-- an address no entry is at is no C entry -/
  noC :
    ∀ oracle loaded entries addr,
      addr < 2 ^ L.wordBits →
        (∀ entry ∈ entries, entry.addr ≠ addr) →
        L.cCall (L.withC (L.loadEnv oracle loaded) entries) addr = none
  /-- an entry alone at its address is the C entry of its function -/
  made :
    ∀ oracle loaded entries,
      ∀ entry ∈ entries,
        (∀ other ∈ entries, other.addr = entry.addr → other = entry) →
          entry.addr < 2 ^ L.wordBits →
          ∀ sym sig,
            CEntry.ofSig entry.addr sym sig L.width = .ok entry →
              L.cMade (L.withC (L.loadEnv oracle loaded) entries) entry.addr sym sig ∧
                ∃ meaning,
                  L.cCall (L.withC (L.loadEnv oracle loaded) entries) entry.addr = some meaning
  /-- the machine's call of C is Core's extern call -/
  ccall : Pending.CCall.Statement L

/-- Table-linking hypotheses for a run with C calls. The call-site list covers every compile's
extern calls, `cEntries` succeeds for `run.entries`, and the headline assumptions hold. This is
proof-only evidence. -/
public structure CTableRun (L : LinkTarget) (run : HeadlineRun) (calls : List (String × Core.Sig)) :
    Prop where
  /-- every compile's extern calls are listed in `calls` -/
  sites : ∀ steps, Steps L.toolchain run.units steps → CallSites L.toolchain steps calls
  /-- `cEntries` builds `run.entries` from `calls` -/
  table : cEntries (run.built.cAddress L.toolchain run.config) calls L.width = .ok run.entries
  /-- the headline assumptions hold for `run` -/
  assumptions : run.Assumptions L.target

/-- **A run whose machine holds the table's entries has what `CLinked` asks.** The machine is the
loaded program's apart from its calls of C. No symbol a unit declares is at an entry's address,
because each entry is at the address of a call's symbol, by `cEntries_facts`, a C function a unit
calls, by `CallSites`, which the link keeps apart from the units' symbols, by
`Build.cAddress_apart`. Each C function a compile calls is among the table's calls, by
`CallSites`, so it has an entry at its symbol's address, alone there, which the target makes the
C entry of the function at the call's signature. -/
public theorem HeadlineRun.CLinked.of_table {L : LinkTarget} (proved : L.Facts) (cProved : L.CFacts)
    {run : HeadlineRun} {calls : List (String × Core.Sig)} (ctable : CTableRun L run calls) :
    run.CLinked L := by
  have facts := cEntries_facts ctable.table
  -- each call's symbol is a C function a unit calls
  have imported : ∀ site ∈ calls, ∃ unit ∈ run.cUnits ++ run.units, site.1 ∈ unit.cImports := by
    intro site member
    obtain ⟨steps, compiles, -⟩ := ctable.assumptions.compiles.steps
    obtain ⟨step, stepMember, hParts⟩ := ((ctable.sites steps compiles) site).mp member
    obtain ⟨parts, partsOk, hFn⟩ := hParts
    obtain ⟨fn, fnMember, siteMember⟩ := hFn
    obtain ⟨index, found⟩ := List.getElem?_of_mem stepMember
    obtain ⟨parts', stepFacts⟩ := (compiles.compile index step found).compiles.facts
    obtain rfl : parts' = parts := Except.ok.inj (stepFacts.partsOk.symm.trans partsOk)
    refine
      ⟨step.unit, List.mem_append_right _ ?_,
        Driver.cImports_externs stepFacts.cImports
          ⟨fn, fnMember, List.mem_map_of_mem (f := Prod.fst) siteMember⟩⟩
    rw [compiles.units]
    exact List.mem_map_of_mem stepMember
  refine
    ⟨by rw [HeadlineRun.env, cProved.oracle, proved.loadEnv_oracle], by
      rw [HeadlineRun.env, cProved.syscalls, proved.loadEnv_syscalls], fun addr count => by
      rw [HeadlineRun.env, cProved.executable, proved.loadEnv_executable], cProved.stepEvents _ _ _,
      ?_, ?_, ?_, L.width_bits proved.wordBits_eq, ?_⟩
  · -- a declared symbol is not at an entry's address
    intro sym declared addr placed below
    refine cProved.noC _ _ _ addr below fun entry member same => ?_
    obtain ⟨site, siteMember, siteAddr⟩ := facts.placed entry member
    obtain ⟨unit, unitMember, isImport⟩ := imported site siteMember
    exact
      Build.cAddress_apart ctable.assumptions.links run.config sym declared unit unitMember site.1
        isImport addr placed
        (by
          rw [← same]
          exact siteAddr)
  · -- an OS service symbol is not at an entry's address
    intro sym isSvc addr placed below
    refine cProved.noC _ _ _ addr below fun entry member same => ?_
    obtain ⟨site, siteMember, siteAddr⟩ := facts.placed entry member
    obtain ⟨unit, unitMember, isImport⟩ := imported site siteMember
    exact
      Build.cAddress_osApart ctable.assumptions.links run.config sym isSvc unit unitMember site.1
        isImport addr placed
        (by
          rw [← same]
          exact siteAddr)
  · -- a C function a compile calls has its entry
    intro steps compiles step member parts partsOk fn fnMember site siteMember
    have called :=
      ((ctable.sites steps compiles) site).mpr
        ⟨step, member, parts, partsOk, fn, fnMember, siteMember⟩
    obtain ⟨entry, entryMember, entryFacts⟩ := facts.site site called
    obtain ⟨addrIs, below, ofSig⟩ := entryFacts
    rw [L.width_bits proved.wordBits_eq] at below
    exact
      ⟨entry.addr, addrIs,
        cProved.made _ _ _ entry entryMember (facts.unique entry entryMember) below site.1 site.2
          ofSig⟩
  · intro addr sym sig meaning core free made isC
    exact cProved.ccall _ addr sym sig meaning core free (L.width_bits proved.wordBits_eq) made isC

/-- **The headline theorem for programs that call C, of any target**, from the theorems of the
passes, `format`, the target's proof that its machine simulates the reactor and what it proves of
the entries of C functions: it is `Compose.link_run_of` for the run whose machine holds the entries
the table makes, which has what `CLinked` asks by `HeadlineRun.CLinked.of_table`. -/
public theorem Compose.link_cheadline_of {L : LinkTarget} (proved : L.Facts) (format : LinkFormat L)
    (cProved : L.CFacts) (reactorSim : ReactorCode.Holds L → ReactorSim L) :
    Headline.CStatement L := by
  intro meaning cUnits units cSymbols entry built oracle config loaded sourceStart calls entries
    assumptions sites table
  exact
    Compose.link_run_of proved format reactorSim (run :=
      { meaning, units, entry, built, oracle, config, loaded, sourceStart, cUnits, cSymbols,
        entries })
      ⟨assumptions, HeadlineRun.CLinked.of_table proved cProved ⟨sites, table, assumptions⟩⟩

/-- The headline theorem for programs that call C, of a Linux ELF target. -/
public theorem Compose.link_cheadline {L : LinkTarget} (proved : L.Facts)
    (cProved : L.CFacts) (reactorSim : ReactorCode.Holds L → ReactorSim L)
    (elf : IsElfLinux L := by exact ⟨rfl, rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩) :
    Headline.CStatement L :=
  Compose.link_cheadline_of proved (elfLinkFormat proved elf) cProved reactorSim

end Millipede.Link
