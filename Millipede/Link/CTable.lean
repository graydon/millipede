module

public import Millipede.Link.Headline
public import Millipede.Link.Target
public import Millipede.Link.Steps
import Millipede.Object.LinkProofs

/-!
# C functions in the link

A C function is an external symbol of the program: its code is not Millipede's, and Millipede's
linker never parses or relocates a C compiler's objects (`DECISIONS.md` 32 and the design's trust
section). The theorem sees the C functions through the addresses the link gives their symbols,
`Build.cAddress`, and the machine's environment holds, at each such address, the entry
`CEntry.ofSig` makes of the function's signature, so that a call of the address is one step that
makes one extern call, which the oracle answers. The C code itself is never run: that it conforms
to the C convention, `DECISIONS.md` 31, is the trusted assumption the entry encodes, and the ledger
lists it with each function's declared cost and stack.

`cEntries` makes the table of entries from the signatures at which the program calls each C
function, `CallSites`, and refuses a table in which one address would be the entry of two
functions, or of one function at two signatures, since the machine finds an entry by its address
alone. The link refuses a symbol a unit declares at the address of a C function a unit calls, so
no Millipede function sits at a C function's address, `Build.cAddress_apart`.

`Headline.CStatement` is the headline theorem for programs whose units call C, with
`Headline.Statement` the case that calls none. `Compose.link_cheadline` in `Link/CHeadline.lean`
proves it for a target from `LinkTarget.CFacts`, and `Compose.x64_cheadline`,
`Compose.a64_cheadline` and `Compose.rv64_cheadline` for x86-64, AArch64 and RISC-V 64. A C
function reaches `linkUnits` in one of two ways. It is given with its address, `cSymbols`, where
the system places it, or it is the object of a unit that declares nothing, linked in the same
call, which the linker places. Either way `Build.cAddress` reads its address, and the machine model
puts the entry there in place of its code.
-/

namespace Millipede.Link

/-- The entry of the C function `sym` called at `sig`, at the address `addr` gives `sym`, which
must be below `2^64`. -/
@[expose]
public def cEntryOf (addr : String → Option Nat) (site : String × Core.Sig)
    (width : Core.Width := .w64) : Except String CEntry := do
  let some address := addr site.1
    | throw s!"no address for the C function {site.1}"
  unless address < 2 ^ width.bits do
    throw s!"the address of the C function {site.1} is out of range"
  CEntry.ofSig address site.1 site.2 width

/-- The table of C entries for C functions called at signatures: each at the address `addr` gives
its symbol, `CEntry.ofSig` of the signature. It is refused when a symbol has no address, a
signature cannot cross a call, or two calls at one address differ in their symbol or signature,
because the machine finds an entry by its address alone. -/
@[expose]
public def cEntries (addr : String → Option Nat) (calls : List (String × Core.Sig))
    (width : Core.Width := .w64) : Except String (List CEntry) := do
  unless
    calls.all (fun site => calls.all fun other => addr site.1 != addr other.1 || site == other) do
    throw "two C functions, or one at two signatures, have one address"
  calls.mapM (cEntryOf addr · width)

/-- The address of a symbol as a run gives it: where the linker placed it in the built image, or the
address the link gave a C function, plus the load bias of a position independent image. -/
@[expose]
public def Build.cAddress (toolchain : Toolchain) (built : Build) (config : Loader.LoadConfig)
    (sym : String) : Option Nat :=
  let resolved :=
    toolchain.objectFormat.resolveInputs built.objects
      { entry := toolchain.entrySymbol, cSymbols := built.cSymbols }
  (symbolAddress resolved.1 resolved.2 sym).map
    (· + if built.image.positionIndependent then config.loadBias else 0)

/-- The signatures at which a program's functions call C are `calls`: each pair of a C symbol and
a signature that a function of a compile calls, after the Core passes, is in the list, and each
pair in the list is such a call. This is proof-only evidence. -/
@[expose]
public def CallSites (toolchain : Toolchain) (steps : List CompileStep)
    (calls : List (String × Core.Sig)) : Prop :=
  ∀ site,
    site ∈ calls ↔
      ∃ step ∈ steps,
        ∃ parts : Driver.UnitParts toolchain,
          Driver.compileUnitParts toolchain step.imports step.module = .ok parts ∧
            ∃ fn ∈ parts.rewritten.fns, site ∈ Lower.externSites fn.body

/-- **The addresses of the C functions are apart from Millipede's code.** No symbol a unit declares
is at the address a run gives a C function a unit calls, so no Millipede function is a C entry:
the link refuses one that is, before the load bias, which moves both alike. -/
public theorem Build.cAddress_apart {toolchain : Toolchain} {units : List CompiledUnit}
    {entry : ProgramEntry} {cSymbols : List (String × Nat)} {built : Build}
    (links : linkUnits toolchain units entry cSymbols = .ok built) :
    ∀ (config : Loader.LoadConfig),
      ∀ sym ∈ declaredSymbols units,
        ∀ unit ∈ units,
          ∀ c ∈ unit.cImports,
            ∀ addr,
              built.cAddress toolchain config sym = some addr →
                built.cAddress toolchain config c ≠ some addr := by
  obtain ⟨symbols, apart⟩ := linkUnits_apart links
  intro config sym declared unit member c imported addr placed same
  simp only [Build.cAddress, symbols, Option.map_eq_some_iff] at placed same
  obtain ⟨symAddr, symPlaced, rfl⟩ := placed
  obtain ⟨cAddr, cPlaced, shifted⟩ := same
  exact
    apart sym declared unit member c imported symAddr symPlaced
      (by rw [cPlaced, Nat.add_right_cancel shifted])

/-- **The addresses of the C functions are apart from the OS service symbols.** No OS service
symbol of `toolchain` is at the address a run gives a C function a unit calls, so no OS service
stub collides with an external C entry. -/
public theorem Build.cAddress_osApart {toolchain : Toolchain} {units : List CompiledUnit}
    {entry : ProgramEntry} {cSymbols : List (String × Nat)} {built : Build}
    (links : linkUnits toolchain units entry cSymbols = .ok built) :
    ∀ (config : Loader.LoadConfig),
      ∀ sym ∈ serviceSymbols toolchain,
        ∀ unit ∈ units,
          ∀ c ∈ unit.cImports,
            ∀ addr,
              built.cAddress toolchain config sym = some addr →
                built.cAddress toolchain config c ≠ some addr := by
  obtain ⟨symbols, apart⟩ := linkUnits_osApart links
  intro config sym isSvc unit member c imported addr placed same
  simp only [Build.cAddress, symbols, Option.map_eq_some_iff] at placed same
  obtain ⟨symAddr, symPlaced, rfl⟩ := placed
  obtain ⟨cAddr, cPlaced, shifted⟩ := same
  exact
    apart sym isSvc unit member c imported symAddr symPlaced
      (by rw [cPlaced, Nat.add_right_cancel shifted])

/-! ## The table's entries -/

/-- An entry `cEntryOf` makes is at the address of its symbol, below `2^64`, and is the entry
`CEntry.ofSig` makes there. -/
theorem cEntryOf_ok {addr : String → Option Nat} {site : String × Core.Sig} {entry : CEntry}
    {width : Core.Width} (made : cEntryOf addr site width = .ok entry) :
    addr site.1 = some entry.addr ∧
      entry.addr < 2 ^ width.bits ∧ CEntry.ofSig entry.addr site.1 site.2 width = .ok entry := by
  unfold cEntryOf at made
  cases found : addr site.1 with
  | none => simp [found, Bytes.throw_eq_ok] at made
  | some
    address =>
    simp only [found, Bytes.ite_eq_ok, Bytes.bind_eq_ok, Bytes.throw_eq_ok] at made
    obtain ⟨below, ofSig⟩ | ⟨-, _, ⟨⟩, -⟩ := made
    have same : entry.addr = address := by
      simp only [CEntry.ofSig, Bytes.bind_eq_ok, pure, Except.pure, Except.ok.injEq] at ofSig
      obtain ⟨_, -, rfl⟩ := ofSig
      rfl
    subst same
    exact ⟨rfl, below, ofSig⟩

/-- What a table `cEntries` makes holds: each call has an entry at its symbol's address, below
`2^64`, which `CEntry.ofSig` makes there, each entry is at the address of a call's symbol, and
two entries at one address are one. This is proof-only evidence. -/
public structure CEntries.Facts (addr : String → Option Nat) (calls : List (String × Core.Sig))
    (entries : List CEntry) (width : Core.Width := .w64) : Prop where
  /-- each call has its entry -/
  site :
    ∀ site ∈ calls,
      ∃ entry ∈ entries,
        addr site.1 = some entry.addr ∧
          entry.addr < 2 ^ width.bits ∧ CEntry.ofSig entry.addr site.1 site.2 width = .ok entry
  /-- each entry is at the address of a call's symbol -/
  placed : ∀ entry ∈ entries, ∃ site ∈ calls, addr site.1 = some entry.addr
  /-- two entries at one address are one -/
  unique : ∀ entry ∈ entries, ∀ other ∈ entries, other.addr = entry.addr → other = entry

/-- **A table `cEntries` makes has its facts.** Each entry is the image of a call by `cEntryOf`,
by `Linker.mapM_ok_result`, and two calls whose symbols have one address are one call, by the
check of the table, so their entries are one. -/
public theorem cEntries_facts {addr : String → Option Nat} {calls : List (String × Core.Sig)}
    {entries : List CEntry} {width : Core.Width} (made : cEntries addr calls width = .ok entries) :
    CEntries.Facts addr calls entries width := by
  unfold cEntries at made
  simp only [Bytes.bind_eq_ok, Bytes.ite_eq_ok, Bytes.throw_eq_ok] at made
  obtain ⟨distinct, made⟩ | ⟨-, _, ⟨⟩, -⟩ := made
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at distinct
  refine
    ⟨fun site member => ?_, fun entry member => ?_, fun entry member other otherMember same => ?_⟩
  · obtain ⟨entry, entryMember, ok⟩ := Linker.mapM_ok_mem made site member
    exact ⟨entry, entryMember, cEntryOf_ok ok⟩
  · obtain ⟨site, siteMember, ok⟩ := Linker.mapM_ok_result made entry member
    exact ⟨site, siteMember, (cEntryOf_ok ok).1⟩
  · obtain ⟨site, siteMember, ok⟩ := Linker.mapM_ok_result made entry member
    obtain ⟨site', siteMember', ok'⟩ := Linker.mapM_ok_result made other otherMember
    have sameSite : site' = site := by
      rcases distinct site' siteMember' site siteMember with apart | same'
      · exact absurd (by rw [(cEntryOf_ok ok).1, (cEntryOf_ok ok').1, same]) apart
      · exact same'
    subst sameSite
    rw [ok] at ok'
    exact (Except.ok.inj ok').symm

/-- **The headline theorem for programs that call C.** For every program a target compiles one
module at a time and links with C functions, C objects or C functions at given addresses, every
oracle and every way the loader starts the executable, when the machine's environment holds the
entries `cEntries` makes for the signatures at which the program calls C, at the addresses the
link gives the C functions, the machine's run has the four properties of `Headline.Holds` against the
source reactor. The assumption about C is the machine model's: the code of each C function is not
run, and a call of it is one step that makes one extern call, the oracle's answer, with the
buffers of its references and slices read and the answer's bytes written to the exclusive ones;
that the C code does this is its conformance to the C convention, `DECISIONS.md` 31, listed in the
ledger with each function's declared cost and stack. The stack bound and the step bound exist when
the declarations bound them. -/
@[expose]
public def Headline.CStatement (L : LinkTarget) : Prop :=
  ∀ (meaning : Oracle → Core.Env) (cUnits units : List CompiledUnit)
    (cSymbols : List (String × Nat)) (entry : ProgramEntry) (built : Build) (oracle : Oracle)
    (config : Loader.LoadConfig) (loaded : Loader.Loaded) (sourceStart : Reactor.State)
    (calls : List (String × Core.Sig)) (entries : List CEntry),
    Headline.CAssumptions L.target meaning cUnits units cSymbols entry built oracle config loaded
        sourceStart →
      (∀ steps, Steps L.toolchain units steps → CallSites L.toolchain steps calls) →
      cEntries (built.cAddress L.toolchain config) calls L.width = .ok entries →
      Headline.Holds (sourceReactor L.target meaning entry oracle)
        (L.semanticsC oracle loaded entries) sourceStart (L.start loaded)
        (fun state => ((L.regs state L.sp).map BitVec.toNat).getD 0) config.stackTop
        built.stackBound built.stepBound

end Millipede.Link
