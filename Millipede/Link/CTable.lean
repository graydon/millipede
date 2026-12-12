module

public import Millipede.Link.Headline
public import Millipede.Link.Target
public import Millipede.Link.Steps

/-!
# C functions in the link

A C function is an external symbol of the program: its code is not Millipede's, and Millipede's
linker never parses or relocates a C compiler's objects (`DECISIONS.md` 32 and the design's trust
section). The system linker combines Millipede's object with the C objects, as `scripts/test-abi.sh`
does, and that step is trusted. The theorem sees the C functions through a table `cAddr` from C
symbol to the address where the loaded program has its code, which is supplied from outside, the
way a dynamic loader or a final system link supplies it, and two hypotheses about it:

- the machine's environment holds, at each address, the entry `CEntry.ofSig` makes of the function's
  signature (`CLinked`), so that a call of the address is one step that makes one extern call, which
  the oracle answers, and the C code itself is never run: that it conforms to the C convention,
  `DECISIONS.md` 31, is the trusted assumption the entry encodes, and the ledger lists it with each
  function's declared cost and stack;
- the addresses are disjoint from Millipede's placed code (`CApart`), so that `noC` holds of every
  Millipede symbol.

`Headline.CStatement` is the headline theorem under these hypotheses, for programs whose units
call C, with `Headline.Statement` the case that calls none. `CallSites` says at which signatures the
program calls each C function, from the compile's `externSites`, and `Steps.cDefined` is the
link-level fact that, when C objects are among the linked units, the Millipede units' C imports are
defined by them and declared by no Millipede unit.

Today `linkUnits` accepts C functions as units that declare nothing and define the symbols of their
functions, linked in the same call, which stands for the system linker's step: the linker places the
function's bytes, `Build.cAddress` reads where, and the machine model replaces the bytes by the
entry. A link that leaves C symbols unresolved for a loader to supply needs the object linker to take
absolute addresses, which it does not yet.
-/

@[expose] public section

namespace Millipede.Link

/-- The address, before the load bias, that the linker gives the global symbol `sym` of `objects`,
or `none` when the objects do not resolve or define no such symbol. -/
def symbolAddress (objects : List Obj.Object) (opts : Linker.LinkOptions) (sym : String) :
    Option Nat := do
  let resolution ← (Linker.resolve (Linker.imageLayout objects opts) opts.externs 0 []
    objects).toOption
  (resolution.exports.find? fun ex => ex.name == sym).map (·.addr)

/-- The table of C entries for C functions called at signatures: each at the address `addr` gives
its symbol, `CEntry.ofSig` of the signature. It is refused when a symbol has no address or a
signature cannot cross a call. -/
def cEntries (addr : String → Option Nat) (calls : List (String × Core.Sig)) :
    Except String (List CEntry) :=
  calls.mapM fun (sym, sig) => do
    let some address := addr sym
      | throw s!"no address for the C function {sym}"
    CEntry.ofSig address sym sig

/-- The address of a C function as a run gives it: where the linker placed its symbol in the
built image, plus the load bias of a position independent image. -/
def Build.cAddress (toolchain : Toolchain) (built : Build) (config : Loader.LoadConfig)
    (sym : String) : Option Nat :=
  (symbolAddress built.objects { entry := toolchain.entrySymbol } sym).map
    (· + if built.image.positionIndependent then config.loadBias else 0)

/-- The signatures at which a program's functions call C are `calls`: each pair of a C symbol and
a signature that a function of a compile calls, after the Core passes, is in the list, and each
pair in the list is such a call. This is proof-only evidence. -/
def CallSites (toolchain : Toolchain) (steps : List CompileStep) (calls : List (String × Core.Sig)) :
    Prop :=
  ∀ site, site ∈ calls ↔ ∃ step ∈ steps, ∃ parts : Driver.UnitParts toolchain,
    Driver.compileUnitParts toolchain step.imports step.module = .ok parts ∧
      ∃ fn ∈ parts.rewritten.fns, site ∈ Lower.externSites fn.body

/-- **The entries of the machine's C functions are the program's.** A list of entries is the table
`cEntries` gives for the signatures at which the program's units call C, at the addresses `cAddr`
gives the C symbols. This is proof-only evidence. -/
def CLinked (cAddr : String → Option Nat) (calls : List (String × Core.Sig))
    (entries : List CEntry) : Prop :=
  cEntries cAddr calls = .ok entries

/-- **The addresses of the C functions are apart from Millipede's code.** No symbol a unit declares
is at the address of a C function the program calls, so no Millipede function is a C entry. This
is proof-only evidence. -/
def CApart (toolchain : Toolchain) (units : List CompiledUnit) (built : Build)
    (config : Loader.LoadConfig) (cAddr : String → Option Nat)
    (calls : List (String × Core.Sig)) : Prop :=
  ∀ sym ∈ declaredSymbols units, ∀ site ∈ calls, ∀ addr,
    built.cAddress toolchain config sym = some addr → cAddr site.1 ≠ some addr

/-- The assumptions of the headline theorem about a run of a program with C functions: those of
`Headline.Assumptions`, but the linked units are the C units followed by the units of the modules
compiled one at a time. This is proof-only evidence. -/
structure Headline.CAssumptions (target : Target) (meaning : Oracle → Core.Env)
    (cUnits units : List CompiledUnit) (entry : ProgramEntry) (built : Build)
    (oracle : Oracle) (config : Loader.LoadConfig) (loaded : Loader.Loaded)
    (sourceStart : Reactor.State) : Prop where
  /-- the modules are compiled one at a time -/
  compiles : Separate target.toolchain meaning units
  /-- the C units and the modules' units are linked -/
  links : linkUnits target.toolchain (cUnits ++ units) entry = .ok built
  /-- the reactor starts in `sourceStart` -/
  starts : Reactor.start target.toolchain.width entry = some sourceStart
  /-- the program's obligations hold -/
  sources : ∃ program : ProgramSpecs, SourceObligations target.toolchain meaning entry program
  /-- the loader loads the executable -/
  loads : target.toolchain.objectFormat.load config built.executable = .ok loaded
  /-- the loader's stack region holds the stack bound -/
  stackFits : ∀ bound : Nat, built.stackBound = some bound → bound ≤ config.stackSize

/-- **The headline theorem for programs that call C**, which is not proved. For every program a
target compiles one module at a time and links with C units, every oracle, every way the loader
starts the executable, and every table of C addresses that is apart from Millipede's code and
whose entries the machine's environment holds, the machine's run has the four properties of
`Headline.Holds` against the source reactor. The assumption about C is the machine model's: the
code of each C function is not run, and a call of it is one step that makes one extern call, the
oracle's answer, with the buffers of its references and slices read and the answer's bytes written
to the exclusive ones; that the C code does this is its conformance to the C convention,
`DECISIONS.md` 31, listed in the ledger with each function's declared cost and stack. The stack
bound and the step bound exist when the declarations bound them, which for a C function takes its
declared `stack` and `cost`. `doc/claims/link.md` lists what it waits for. -/
def Headline.CStatement (L : LinkTarget) : Prop :=
  ∀ (meaning : Oracle → Core.Env) (cUnits units : List CompiledUnit) (entry : ProgramEntry)
    (built : Build) (oracle : Oracle) (config : Loader.LoadConfig)
    (loaded : Loader.Loaded) (sourceStart : Reactor.State) (calls : List (String × Core.Sig))
    (cAddr : String → Option Nat) (entries : List CEntry),
    Headline.CAssumptions L.target meaning cUnits units entry built oracle config loaded
      sourceStart →
    (∀ steps, Steps L.toolchain units steps → CallSites L.toolchain steps calls) →
    CLinked cAddr calls entries →
    CApart L.toolchain (cUnits ++ units) built config cAddr calls →
      Headline.Holds (sourceReactor L.target meaning entry oracle)
        (L.semanticsC oracle loaded entries) sourceStart (L.start loaded)
        (fun state => ((L.regs state L.sp).map BitVec.toNat).getD 0)
        config.stackTop built.stackBound built.stepBound

end Millipede.Link
