module

public import Millipede.Link.CanonicalRealise
public import Millipede.Link.Fits
public import Millipede.Compile.TypeSoundRefFree
public import Millipede.Link.Modules
public import Millipede.Link.Steps
public import Millipede.Target.Target
public import Millipede.Compile.BorrowSoundCall
public import Millipede.Compile.InlineCall
public import Millipede.Compile.CCallProof
public import Millipede.Link.CostSteps
import Millipede.Compile.LowerSim

/-!
# Composing the functions of a program, one module at a time

`UnitBuild.realises` is the theorem of one module: each of its functions realises its symbol's
declaration, as `ProgramCode.Realises` says, when the declarations the module is compiled against
that are not generic are realised, those of the instances it calls among them. A module calls a
generic function only through an instance of it. It composes the module's functions with `realise_parts`, so the proof about one
function, `FnBuild.realises`, assumes only that the symbols the function calls realise theirs.

To realise a declaration is to have code at the symbol's address that realises the symbol's
canonical meaning within its declared stack and cost, and a Core meaning that gives back what fits
its signature and no reference, and whose calls only append events. Both theorems hold for every
`ProgramCode`, the machine, the placed code, and each symbol's address, stack, cost, signature and
Core meaning.
Their premises speak only of the symbols a function or module calls and of the module's own
functions: of a callee a function assumes only that it realises its declaration, and it concludes
the same of itself, so a module's conclusions discharge the premises of the modules that import
it, as `realise_steps` composes them.

`FnBuild.realises` joins the passes of one function: `Inline.statement` relates the meaning of its
body to the meaning of its body after the inliner, `FnBuild.coreWithin` gives code that realises
the latter within its declared cost, from `Lower.statement` and the target's
`SelectCorrectWithin` by `core_realises_within`, and `realisesCore_canonical` turns the
realisation into one of the canonical meaning. `TypeSound.fn_fits` and `TypeSound.fn_refFree` show that its meaning gives back what
fits its signature and no reference when its callees do. The callees it needs are realised twice:
on the Core side by the canonical environment, by `canonical_realises`, and on the machine by the
code of each callee.

A function charges a callee that declares a cost in the sizes of its arguments that cost at the
static bounds of what its calls pass, `Driver.chargedCost`, when it is less than the declared one.
`FnBuild.coreWithinBy` proves the function's code in the program as the function sees it,
`FnBuild.charged`, where each such callee means only calls within those bounds and costs its
charge, which `ProgramCode.Realises.sized` gives. The function means the same there by
`Core.Fn.meaning_restrict`.

`UnitBuild.fnFacts` gives each function what the compile of its module checked: the checks after
the inliner, and, when the link leaves the unit no C function, no call of C.
-/

@[expose] public section

namespace Millipede.Link

open Millipede.Lower

/-- A Flat meaning that gives fewer outcomes realises what a larger one does. -/
theorem _root_.Millipede.Lower.Realises.flat {width : Core.Width} {free : Nat → Bool}
    {sig : Core.Sig} {core : Core.FnMeaning} {flat flat' : World → List Nat → Memory →
      CallOutcome width.bits → Prop} (sub : ∀ world words mem out, flat world words mem out →
      flat' world words mem out) (realises : Lower.Realises width free sig core flat) :
    Lower.Realises width free sig core flat' :=
  fun conv convOk vals world r words mem fits represents free' called =>
    let ⟨out, ran, rep⟩ := realises conv convOk vals world r words mem fits represents free' called
    ⟨out, sub _ _ _ _ ran, rep⟩

/-! ## Realising within a cost -/

/-- Where a function's code sits and how it is entered: the machine, the code pieces in memory, the
code's address, the stack a call may use below its caller's stack pointer, and whether the
function's result goes through a hidden pointer, which decides the registers its words arrive in.
This is data. -/
structure CodeSite (L : LinkTarget) where
  /-- the machine -/
  env : L.Env
  /-- the code pieces in memory -/
  code : List Backend.CodePiece
  /-- the address of the function's first instruction -/
  addr : Nat
  /-- the stack bytes a call may use, its return address included -/
  need : Nat
  /-- whether the function's result goes through a hidden pointer -/
  hiddenResult : Bool

/-- The code at a site realises `meaning`, as `SelTarget.Realises` says, in at most `cost`
instructions when `cost` is a number. This is a `Prop`. -/
abbrev RealisesWithin {L : LinkTarget} (site : CodeSite L) (cost : Option Nat)
    (meaning : BitVec 64 → Memory → World → List (BitVec 64) → Memory → CallOutcome 64 → Prop) :
    Prop :=
  L.RealisesWithin site.env site.code site.addr site.need site.hiddenResult cost meaning

/-- Code that realises a meaning within a cost realises any meaning that gives fewer outcomes
within it. -/
theorem RealisesWithin.mono {L : LinkTarget} {site : CodeSite L} {cost : Option Nat}
    {weaker stronger :
      BitVec 64 → Memory → World → List (BitVec 64) → Memory → CallOutcome 64 → Prop}
    (sub : ∀ sp mem world args linMem outcome, weaker sp mem world args linMem outcome →
      stronger sp mem world args linMem outcome)
    (within : RealisesWithin site cost stronger) : RealisesWithin site cost weaker :=
  fun entry sp retAddr args linMem hidden outcome codeIn entryOk view defined holds =>
    within entry sp retAddr args linMem hidden outcome codeIn entryOk view defined
      (sub _ _ _ _ _ _ holds)

/-- Realising within a cost is realising. -/
theorem RealisesWithin.realises {L : LinkTarget} {site : CodeSite L} {cost : Option Nat}
    {meaning : BitVec 64 → Memory → World → List (BitVec 64) → Memory → CallOutcome 64 → Prop}
    (within : RealisesWithin site cost meaning) :
    L.Realises site.env site.code site.addr site.need site.hiddenResult meaning :=
  Backend.SelTarget.RealisesWithin.realises _ within

/-- Code that realises a Core meaning realises any meaning that gives fewer results from
arguments without references, which are all a represented call passes. -/
theorem RealisesCore.mono {L : LinkTarget} {env : L.Env} {code : List Backend.CodePiece} {addr need : Nat}
    {cost : Option Nat} {sig : Core.Sig} {smaller larger : Core.FnMeaning}
    (sub : ∀ vals world r, (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
      smaller vals world = some r → larger vals world = some r)
    (realises : RealisesCore L env code addr need cost sig larger) :
    RealisesCore L env code addr need cost sig smaller :=
  fun entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents called =>
  realises entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents (sub _ _ _ (Lower.callView_refFree represents) called)

/-- **Code that realises a symbol's canonical meaning realises its Core meaning.** The converse of
`realisesCore_canonical`: a Core call of represented arguments is a canonical call, by
`canonical_realises`, whose outcome represents the Core result. -/
theorem canonical_realisesCore {L : LinkTarget} {site : CodeSite L} {cost : Option Nat} {core : Core.Env}
    {sigs : String → Option Core.Sig} {sym : String} {sig : Core.Sig}
    (sigOf : sigs sym = some sig) (representable : MeaningRepresentable sig (core sym))
    (kind : site.hiddenResult = Lower.Convention.hiddenOf .w64 sig)
    (appends : ∀ args world r, core sym args world = some r → world <+: r.world)
    (realises : RealisesWithin site cost fun _ _ world args mem outcome =>
      canonicalCalls .w64 core sigs sym world args mem = some outcome) :
    RealisesCore L site.env site.code site.addr site.need cost sig (core sym) := by
  intro entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents called
  obtain ⟨outcome, canonical, outRepresents⟩ :=
    canonical_realises sigOf representable appends (callStack L sp site.need) conv convOk vals
      (L.world entry) result (args.map BitVec.toNat) linMem (fun word member => by
        obtain ⟨arg, -, rfl⟩ := List.mem_map.mp member
        exact arg.isLt) represents (fun a free => by
          -- the call's stack is hidden from the caller's memory, which has no region there
          cases covered : linMem.regions.any fun region => region.contains a
          · rfl
          · have readable : linMem.readable a 1 = true := by
              rw [Memory.readable_one]; exact covered
            have notHidden := (view.readable a readable).2
            simp only [callStack, Bool.or_eq_false_iff] at notHidden free
            rw [notHidden.2] at free
            cases free) called
  rw [map_ofNat_toNat] at canonical
  obtain ⟨steps, final, ran, exit, within, fewer⟩ :=
    realises entry sp retAddr args linMem hidden outcome codeIn (kind ▸ entryOk) view defined
      canonical
  exact ⟨outcome, steps, final, outRepresents, ran, exit, within, fewer⟩

/-- A canonical call of a symbol whose Core meaning gives fewer results is a canonical call of it
with the larger meaning. -/
theorem canonicalCalls_mono {core core' : Core.Env} {sigs : String → Option Core.Sig} {sym : String}
    (sub : ∀ vals world r, core sym vals world = some r → core' sym vals world = some r)
    {world : World} {args : List (BitVec 64)} {mem : Memory} {outcome : CallOutcome 64}
    (called : canonicalCalls .w64 core sigs sym world args mem = some outcome) :
    canonicalCalls .w64 core' sigs sym world args mem = some outcome := by
  simp only [canonicalCalls, bind, Option.bind_eq_some_iff] at called ⊢
  obtain ⟨sig, sigOk, conv, convOk, vals, valsOk, rest⟩ := called
  refine ⟨sig, sigOk, conv, convOk, vals, valsOk, ?_⟩
  split at rest
  · cases rest
  · rename_i represents
    simp only [Option.bind_eq_some_iff] at rest
    obtain ⟨r, called, rest⟩ := rest
    split
    · contradiction
    · rw [Option.bind_eq_some_iff]
      exact ⟨r, sub _ _ _ called, rest⟩

/-- Code that realises a Core meaning within a cost realises a meaning that gives fewer results,
from arguments without references, within a cost no smaller at each of them. -/
theorem RealisesCoreAt.narrow {L : LinkTarget} {env : L.Env} {code : List Backend.CodePiece}
    {addr need : Nat} {cost cost' : List Core.Val → Option Nat} {sig : Core.Sig}
    {meaning meaning' : Core.FnMeaning}
    (narrower : ∀ vals world r, (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
      meaning' vals world = some r →
        meaning vals world = some r ∧ ∀ b', cost' vals = some b' → ∃ b, cost vals = some b ∧ b ≤ b')
    (realises : RealisesCoreAt L env code addr need cost sig meaning) :
    RealisesCoreAt L env code addr need cost' sig meaning' := by
  intro entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents called
  obtain ⟨larger, cheaper⟩ := narrower _ _ _ (Lower.callView_refFree represents) called
  obtain ⟨outcome, steps, final, rep, ran, exit, inside, bounded⟩ :=
    realises entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
      represents larger
  refine ⟨outcome, steps, final, rep, ran, exit, inside, fun b' isSome => ?_⟩
  obtain ⟨b, isB, le⟩ := cheaper b' isSome
  exact Nat.le_trans (bounded b isB) le

/-- A value without references or slices is no reference. -/
theorem isRef_of_refFree {v : Core.Val} (free : Borrow.NoAlias.refFree v = true) :
    v.isRef = false := by
  cases v <;> simp_all [Core.Val.isRef, Borrow.NoAlias.pointsBelow]

/-! ## What the build gives -/

/-- The setting a module's theorem holds in: the machine, the code pieces the loaded memory holds,
and for each symbol its address, the stack a call of it may use, the instructions a call of it
may take, its signature and its Core meaning. This is data. -/
structure ProgramCode (L : LinkTarget) where
  /-- the machine -/
  env : L.Env
  /-- the code pieces the loaded memory holds -/
  code : List Backend.CodePiece
  /-- the address of each symbol -/
  symbolAddr : String → Option Nat
  /-- the stack bytes a call of each symbol may use, its return address included -/
  symbolStack : String → Nat
  /-- the instructions a call of each symbol may take, when its declaration bounds them by a
  number -/
  symbolCost : String → Option Nat
  /-- the instructions a call of each symbol may take in the sizes of its arguments, when its
  declaration bounds them so -/
  symbolSized : String → Option Core.SizeLin
  /-- the signature of each symbol, as its declaration states it -/
  sigs : String → Option Core.Sig
  /-- the Core meaning of each symbol, under the machine's oracle -/
  core : Core.Env

namespace ProgramCode

variable {L : LinkTarget}

/-- The Core context the program's functions are evaluated in. -/
abbrev coreCtx (program : ProgramCode L) : Core.Ctx :=
  { width := .w64, env := program.core, oracle := L.oracle program.env }

/-- The meaning the machine gives a call of a symbol that sits at the entry of a C function: the
call that the machine makes in one step. -/
def cMeaning (program : ProgramCode L) (sym : String) :
    Option (World → List (BitVec 64) → Memory → Option (CallOutcome 64)) :=
  (program.symbolAddr sym).bind (L.cCall program.env)

/-- The call environment of the program: a symbol at the entry of a C function means what the
machine's call of it means, and any other symbol means its canonical meaning. -/
def calls (program : ProgramCode L) : CallEnv 64 := fun sym world args mem =>
  match program.cMeaning sym with
  | some meaning => meaning world args mem
  | none => canonicalCalls .w64 program.core program.sigs sym world args mem

/-- A symbol with a C meaning sits at an address whose entry gives it. -/
theorem cMeaning_some (program : ProgramCode L) {sym : String} {meaning}
    (isC : program.cMeaning sym = some meaning) :
    ∃ addr, program.symbolAddr sym = some addr ∧ L.cCall program.env addr = some meaning := by
  simpa [cMeaning, Option.bind_eq_some_iff] using isC

/-- A symbol that sits at no C entry means its canonical meaning. -/
theorem calls_of_noC (program : ProgramCode L) {sym : String}
    (noC : ∀ addr, program.symbolAddr sym = some addr → L.cCall program.env addr = none) :
    program.calls sym = canonicalCalls .w64 program.core program.sigs sym := by
  funext world args mem
  have : program.cMeaning sym = none := by
    unfold cMeaning
    cases found : program.symbolAddr sym with
    | none => rfl
    | some addr => simp [noC addr found]
  simp [calls, this]

/-- Whether a symbol's result goes through a hidden pointer, as its declared signature says, which
decides the registers a call passes its words in. -/
def hiddenResult (program : ProgramCode L) (sym : String) : Bool :=
  (program.sigs sym).any (Lower.Convention.hiddenOf .w64)

/-- The meaning the canonical environment gives a symbol, as `SelTarget.Realises` takes it. -/
abbrev canonical (program : ProgramCode L) (sym : String) :
    BitVec 64 → Memory → World → List (BitVec 64) → Memory → CallOutcome 64 → Prop :=
  fun _ _ world args mem outcome => program.calls sym world args mem = some outcome

/-- Where the code of a symbol placed at `addr` sits, entered as its declared signature says. -/
abbrev site (program : ProgramCode L) (addr : Nat) (sym : String) : CodeSite L :=
  { env := program.env, code := program.code, addr, need := program.symbolStack sym,
    hiddenResult := program.hiddenResult sym }

/-- The placement of a function whose code is at `addr`, which reaches every symbol where the
program places it. -/
abbrev placementAt (program : ProgramCode L) (addr : Nat) : Backend.Placement :=
  { codeBase := addr, symbolAddr := program.symbolAddr, symbolStack := program.symbolStack,
    code := program.code }

/-- **A symbol realises its declaration**: where it is placed, its code realises its canonical
meaning within its stack and its cost under the convention of its declared signature, no C entry
sits there, and its stack holds its return
address; and its Core meaning gives back what fits its signature and no reference, and only
appends events. This is
proof-only evidence about one symbol. -/
structure Realises (program : ProgramCode L) (sym : String) : Prop where
  /-- its code realises its canonical meaning within its stack and its cost -/
  code : ∀ addr, program.symbolAddr sym = some addr →
    RealisesWithin (program.site addr sym) (program.symbolCost sym) (program.canonical sym)
  /-- no C entry sits at its address -/
  noC : ∀ addr, program.symbolAddr sym = some addr → L.cCall program.env addr = none
  /-- its stack holds its return address -/
  stackRoom : ∀ addr, program.symbolAddr sym = some addr → L.retBytes ≤ program.symbolStack sym
  /-- its Core meaning gives back what fits its signature -/
  typed : ∀ sig, program.sigs sym = some sig → TypeSound.MeaningFits sig (program.core sym)
  /-- its Core meaning only appends events -/
  appends : ∀ args world r, program.core sym args world = some r → world <+: r.world
  /-- its Core meaning gives back no reference when passed none -/
  refFree : Inline.RefFree (program.core sym)
  /-- its code realises its canonical meaning narrowed to calls whose arguments' sizes are within
  one of the static bounds `allowed`, within the most its cost in the sizes of its arguments gives
  at them -/
  sized : ∀ b, program.symbolSized sym = some b → ∀ addr, program.symbolAddr sym = some addr →
    ∀ (allowed : List (List (Option Nat))) (n : Nat),
      (∀ bounds ∈ allowed, ∃ m, b.evalWithin bounds = some m ∧ m ≤ n) →
      RealisesWithin (program.site addr sym) (some n) fun _ _ world args mem outcome =>
        canonicalCalls .w64 (fun _ => (program.core sym).restrict allowed) program.sigs sym world
          args mem = some outcome

/-- **A C function of the program, as the trusted assumption has it.** The machine marks the
function's address as the entry of a C function, whose call is one step that makes one extern
call, which the oracle answers; and that call does what Core's extern call of the function at
`sig` does, up to the bytes above a narrow result, which a caller of C does not read. The
function keeps the C convention, touches only the memory it is passed and returns, because the
machine's step does only that; and it keeps within the stack its declaration states, which holds
at least its return address. This is the assumption of `DECISIONS.md` 31, and it is proof-only
evidence: the machine model gives the entry, and `Pending.CCall.Statement` is the claim that the
model's call agrees with Core's, from which `CFn.of_claim` gives `agrees`. -/
structure CFn (program : ProgramCode L) (sym : String) (sig : Core.Sig) : Prop where
  /-- the machine marks the symbol's address as the C entry of the function at `sig` -/
  made : ∀ addr, program.symbolAddr sym = some addr → L.cMade program.env addr sym sig
  /-- the machine has a C entry at the symbol's address -/
  entry : ∃ meaning, program.cMeaning sym = some meaning
  /-- the machine's call of it realises Core's extern call of it -/
  agrees : ∀ meaning, program.cMeaning sym = some meaning → ∀ free : Nat → Bool,
    Lower.RealisesC .w64 free sig (program.coreCtx.callExtern (.cfn sym) sig)
      fun world words mem out => meaning world (words.map (BitVec.ofNat 64)) mem = some out
  /-- a call may use at least the word of its return address -/
  stackRoom : L.retBytes ≤ program.symbolStack sym

/-- A symbol a function's code may call: a function of the program that realises its declaration,
or a C function. -/
def Callee (program : ProgramCode L) (sym : String) : Prop :=
  program.Realises sym ∨ ∃ sig, program.CFn sym sig

/-- A symbol that realises its declaration has code that realises its canonical meaning, with
the canonical environment of Core's meanings in place of the program's. -/
theorem Realises.codeCanonical {program : ProgramCode L} {sym : String} (realised : program.Realises sym)
    {addr : Nat} (placed : program.symbolAddr sym = some addr) :
    RealisesWithin (program.site addr sym) (program.symbolCost sym)
      fun _ _ world args mem outcome =>
        canonicalCalls .w64 program.core program.sigs sym world args mem = some outcome :=
  (realised.code addr placed).mono fun _ _ world args mem outcome called => by
    simpa [canonical, program.calls_of_noC realised.noC] using called

/-- The program with other Core meanings and costs for its symbols, as a caller that charges a
callee less where it calls it with small arguments sees it. -/
abbrev narrow (program : ProgramCode L) (core : Core.Env) (cost : String → Option Nat) :
    ProgramCode L :=
  { program with core, symbolCost := cost }

/-- A C function of the program is one of the program with other meanings and costs. -/
theorem CFn.narrow {program : ProgramCode L} {sym : String} {sig : Core.Sig}
    (isC : program.CFn sym sig) (core : Core.Env) (cost : String → Option Nat) :
    (program.narrow core cost).CFn sym sig :=
  ⟨isC.made, isC.entry, isC.agrees, isC.stackRoom⟩

/-- A symbol that realises its declaration realises it in the program with a Core meaning for it
that gives fewer results, when its code realises the canonical meaning of that within its cost
there. -/
theorem Realises.narrow {program : ProgramCode L} {sym : String} (realised : program.Realises sym)
    {core : Core.Env} {cost : String → Option Nat}
    (sub : ∀ vals world r, core sym vals world = some r → program.core sym vals world = some r)
    (code : ∀ addr, program.symbolAddr sym = some addr →
      RealisesWithin (program.site addr sym) (cost sym) fun _ _ world args mem outcome =>
        canonicalCalls .w64 core program.sigs sym world args mem = some outcome) :
    (program.narrow core cost).Realises sym where
  code addr found := (code addr found).mono fun _ _ world args mem outcome called => by
    have called : (program.narrow core cost).calls sym world args mem = some outcome := called
    rw [show (program.narrow core cost).calls sym = _ from
      (program.narrow core cost).calls_of_noC realised.noC] at called
    exact called
  noC := realised.noC
  stackRoom := realised.stackRoom
  typed sig found := (realised.typed sig found).mono fun vals world r _ called => sub _ _ _ called
  appends args world r called := realised.appends args world r (sub _ _ _ called)
  refFree passed world r free called := realised.refFree passed world r free (sub _ _ _ called)
  sized b found addr placed allowed n le :=
    (realised.sized b found addr placed allowed n le).mono fun _ _ world args mem outcome called =>
      canonicalCalls_mono (fun vals world r narrowed => by
        obtain ⟨called, within⟩ := Core.FnMeaning.restrict_some narrowed
        simp only [Core.FnMeaning.restrict, within, ↓reduceIte]
        exact sub _ _ _ called) called

end ProgramCode

/-- **The claim that the machine's call of C is Core's extern call.** A C entry that the table
makes from a function's symbol and signature, whose call is one step that makes one extern call
against the oracle, realises Core's extern call of that function at that signature, up to the
bytes above a narrow result: the call reads the memory of its references and slices, the answer's
bytes land on the exclusive ones in order and through the hidden result pointer, the event
records the argument words and the result words are the oracle's. The two agree by construction
from `Lower.cBuffers`, which the target's model and Core's extern call share. It holds of every
target whose C step means `cCallMeaning` of the entry `CEntry.ofSig` makes, by `Pending.CCall.of_ofSig`
from `Lower.Sim.cCallMeaning_realises`. -/
def Pending.CCall.Statement (L : LinkTarget) : Prop :=
  ∀ (env : L.Env) (addr : Nat) (sym : String) (sig : Core.Sig) (meaning)
    (core : Core.Env) (free : Nat → Bool),
    L.cMade env addr sym sig → L.cCall env addr = some meaning →
    Lower.RealisesC .w64 free sig
      (({ width := .w64, env := core, oracle := L.oracle env } : Core.Ctx).callExtern (.cfn sym) sig)
      fun world words mem out => meaning world (words.map (BitVec.ofNat 64)) mem = some out

/-- **The claim holds of a target whose table's entries mean `cCallMeaning`.** When the entry the
table marks at an address for a symbol and signature is `CEntry.ofSig` of them, and the machine's
call of it means `cCallMeaning` against the machine's oracle, the machine's call is Core's extern
call, by `Lower.Sim.cCallMeaning_realises`. -/
theorem Pending.CCall.of_ofSig {L : LinkTarget}
    (means : ∀ env addr sym sig meaning, L.cMade env addr sym sig → L.cCall env addr = some meaning →
      ∃ entry, CEntry.ofSig addr sym sig = .ok entry ∧ meaning = cCallMeaning (L.oracle env) entry) :
    Pending.CCall.Statement L := by
  intro env addr sym sig meaning core free made called
  obtain ⟨entry, ofSig, rfl⟩ := means env addr sym sig meaning made called
  exact Lower.Sim.cCallMeaning_realises (L.oracle env) ofSig core free

/-- **The claim holds of a target that keeps a table of C entries.** When the target marks an
address as a function's C entry exactly when its table holds there the entry `CEntry.ofSig` makes,
and the machine's call of an address means `cCallMeaning` of the table's entry there, the claim
holds by `Pending.CCall.of_ofSig`. Every target's machine keeps such a table. -/
theorem Pending.CCall.of_table {L : LinkTarget} (entryAt : L.Env → Nat → Option CEntry)
    (made : ∀ env addr sym sig, L.cMade env addr sym sig →
      ∃ entry, entryAt env addr = some entry ∧ CEntry.ofSig addr sym sig = .ok entry)
    (call : ∀ env addr, L.cCall env addr = (entryAt env addr).map (cCallMeaning (L.oracle env))) :
    Pending.CCall.Statement L :=
  Pending.CCall.of_ofSig fun env addr sym sig meaning isMade called => by
    obtain ⟨entry, found, ofSig⟩ := made env addr sym sig isMade
    rw [call, found] at called
    cases called
    exact ⟨entry, ofSig, rfl⟩

/-- A C function of the program, from the claim: the machine's entry at the symbol's address is the
table's for the function, and its stack holds its return address. -/
theorem ProgramCode.CFn.of_claim {L : LinkTarget} (claim : Pending.CCall.Statement L)
    (program : ProgramCode L) {sym : String} {sig : Core.Sig}
    (made : ∀ addr, program.symbolAddr sym = some addr → L.cMade program.env addr sym sig)
    (entry : ∃ meaning, program.cMeaning sym = some meaning)
    (room : L.retBytes ≤ program.symbolStack sym) : program.CFn sym sig where
  made := made
  entry := entry
  agrees meaning isC free := by
    obtain ⟨addr, placed, called⟩ := program.cMeaning_some isC
    exact claim program.env addr sym sig meaning program.core free (made addr placed) called
  stackRoom := room

/-- What the build gives for one function of a program: its source and its form after the
inliner, `lower`, the backend and selection, where its code is placed, and the facts about it that
`Inline.Statement`, `Lower.Statement` and the cost claim assume, stated against the program's
placement and meanings. This is a mix: the first nine fields are data, the rest proofs. -/
structure FnBuild {L : LinkTarget} (program : ProgramCode L) where
  /-- the function as its module defines it -/
  src : Core.Fn
  /-- the function after the inliner -/
  core : Core.Fn
  /-- the function after `lower` -/
  flatFn : Flat.Fn
  /-- the function after the backend -/
  allocated : Lin.Fn (Lin.Loc L.Reg)
  /-- the address of its code -/
  addr : Nat
  /-- the bodies the inliner substituted from -/
  inlinable : List Core.Fn
  /-- the signatures its calls are checked at -/
  callable : List (String × Core.Sig)
  /-- its declaration -/
  decl : Core.Decl
  /-- the declarations its declaration was computed from -/
  known : List Core.Decl
  /-- its code is at its symbol's address -/
  placed : program.symbolAddr src.name = some addr
  /-- no C entry sits at its address -/
  noCEntry : L.cCall program.env addr = none
  /-- its signature is its declaration's -/
  sig : program.sigs src.name = some src.sig
  /-- the inliner gave its body -/
  inlined : core = { src with body := Inline.inlineExp inlinable src.body }
  /-- its symbol gives each `inline` function it calls the meaning of that function's body -/
  envMeans : ∀ g ∈ Inline.callees inlinable src, program.core g.name = g.meaning program.coreCtx
  /-- each `inline` function it calls passes the checks, with the signatures of its own calls -/
  inlinableChecked : ∀ g ∈ Inline.callees inlinable src, ∃ calls, Inline.checked .w64 calls g
  /-- it passes the checks as its module defines it -/
  fnChecked : Inline.checked .w64 callable src
  /-- `lower` accepted it -/
  lowered : Lower.lowerFn .w64 core = .ok flatFn
  /-- the stages after `lower` accepted it and its bytes are placed -/
  compiled : FlatCompiled flatFn allocated program.env (program.placementAt addr)
  /-- its data block is aligned in its frame -/
  dataAligned : ∀ sp : BitVec 64, (sp.toNat + L.retBytes) % 16 = 0 →
    L.dataAddrAt (L.frameOf allocated) sp % flatFn.dataAlign = 0
  /-- its data block fits the frame's -/
  dataFits : flatFn.dataBytes ≤ (L.frameOf allocated).dataBytes
  /-- each call of a function is made at the callee's signature -/
  callSigs : ∀ sym sig, (sym, sig) ∈ callSites core.body → program.sigs sym = some sig
  /-- the stack its code needs is within its symbol's -/
  stack : L.stackNeed (program.placementAt addr) allocated ≤ program.symbolStack src.name
  /-- its declaration is computed from its code and the declarations before it -/
  declared : Driver.declare L.toolchain known
    { published := src, core, model := Driver.fnCostModel L.toolchain core, allocated } =
      .ok decl
  /-- its code is no longer than its cost model allows -/
  codeLength : Driver.checkCodeLength L.toolchain
    (Driver.fnCostModel L.toolchain core) core allocated = .ok ()
  /-- its symbol's cost, when it is a number, is at least its declaration's, which is then a
  number -/
  cost : ∀ n, program.symbolCost src.name = some n → ∃ b, decl.bound = some b ∧ b ≤ n
  /-- the symbols of the declarations before it have their declarations' costs -/
  knownCost : ∀ sym d, Core.Decl.find? known sym = some d → program.symbolCost sym = d.bound
  /-- its symbol's cost in the sizes of its arguments, when it has one, is at least its
  declaration's, which then has one -/
  sized : ∀ b, program.symbolSized src.name = some b →
    ∃ b', decl.sizeCost = some b' ∧ ∀ sizes, b'.eval sizes ≤ b.eval sizes
  /-- the symbols of the declarations before it have their declarations' costs in the sizes of
  their arguments -/
  knownSized : ∀ sym d, Core.Decl.find? known sym = some d → program.symbolSized sym = d.sizeCost
  /-- its code calls only the functions its term after the inliner calls, and the C functions it
  names -/
  codeCalls : ∀ sym ∈ Backend.callSyms allocated.code,
    sym ∈ core.body.callees ∨ sym ∈ (externSites core.body).map (·.1)

/-- The functions of the program a function's body calls, after and before the inliner and in the
bodies the inliner substituted, whose declarations its theorem assumes realised. -/
def FnBuild.sourceCalls {L : LinkTarget} {program : ProgramCode L} (fn : FnBuild program) :
    List String :=
  fn.core.body.callees ++ (fn.src.body.callees ++
    (Inline.callees fn.inlinable fn.src).flatMap (·.body.callees))

/-- The symbols a function calls, on the machine and in its body after and before the inliner. -/
def FnBuild.calls {L : LinkTarget} {program : ProgramCode L} (fn : FnBuild program) : List String :=
  Backend.callSyms fn.allocated.code ++ fn.sourceCalls

/-- What the compile of a function's module and the link give one function beyond its build: its
symbol means its body, each C function it calls is one of the program's, after the inliner it
passes the checks, and the machine's model of each system call it makes agrees with Core's. This is proof-only evidence,
which `UnitBuild.fnFacts` proves. -/
structure FnFacts {L : LinkTarget} (program : ProgramCode L) (fn : FnBuild program) : Prop where
  /-- its symbol's meaning is its body's -/
  source : program.core fn.src.name = fn.src.meaning program.coreCtx
  /-- each C function it calls is one of the program's -/
  externs : ∀ sym sig, (sym, sig) ∈ externSites fn.core.body → program.CFn sym sig
  /-- it passes the checks after the inliner -/
  checked : Check.fn .w64 (callSites fn.core.body) fn.core = .ok () ∧
    Borrow.fn .w64 fn.core = .ok ()
  /-- the model of each system call it makes agrees with Core's -/
  syscalls : ∀ number sig, (number, sig) ∈ syscallSites fn.core.body →
    SyscallAgrees .w64 (L.syscalls program.env) number sig

/-! ## One function -/

namespace FnBuild

variable {L : LinkTarget} {program : ProgramCode L}

/-- The symbols a function's code lists as called at a signature whose result goes through a
hidden pointer are those its body after the inliner calls at such a signature. -/
theorem hiddenCalls_eq (fn : FnBuild program) :
    fn.allocated.hiddenCalls = Lower.hiddenCalls .w64 fn.core.body :=
  (runFn_hidden fn.compiled.backend).2.trans (lowerFn_hidden fn.lowered).2

/-- A symbol is listed as called at a signature whose result goes through a hidden pointer when
the body calls it, as a function or as a C function, at such a signature. -/
theorem mem_hiddenCalls {body : Core.Exp} {sym : String} :
    (Lower.hiddenCalls .w64 body).contains sym = true ↔
      (∃ sig, (sym, sig) ∈ callSites body ∧ Lower.Convention.hiddenOf .w64 sig = true) ∨
        ∃ sig, (sym, sig) ∈ externSites body ∧ Lower.Convention.hiddenOf .w64 sig = true := by
  simp [Lower.hiddenCalls, List.mem_map, List.mem_filter]

/-- A symbol that a function's body calls only as a function of the program, which declares its
signature, is listed as called at a signature whose result goes through a hidden pointer exactly
when its declared result does. -/
theorem hiddenCalls_declared (fn : FnBuild program) {sym : String} {sig : Core.Sig}
    (called : (sym, sig) ∈ callSites fn.core.body)
    (notC : ∀ sig', (sym, sig') ∉ externSites fn.core.body) :
    fn.allocated.hiddenCalls.contains sym = program.hiddenResult sym := by
  rw [fn.hiddenCalls_eq, ProgramCode.hiddenResult, fn.callSigs sym sig called, Option.any_some]
  apply Bool.eq_iff_iff.mpr
  rw [mem_hiddenCalls]
  constructor
  · rintro (⟨sig', site, hidden⟩ | ⟨sig', site, -⟩)
    · rwa [Option.some.inj ((fn.callSigs sym sig' site).symm.trans (fn.callSigs sym sig called))]
        at hidden
    · exact absurd site (notC sig')
  · exact fun hidden => .inl ⟨sig, called, hidden⟩

/-- The code of the symbols a function's code calls realises the environment of the program, as
`SelectCorrect` asks, each within its symbol's cost, when each of those symbols realises its
declaration or is a C function, the functions its body calls realise their declarations, and its C
functions are the program's. A C function's meaning is the machine's model of it, which carries
no step count. -/
theorem calleesWithin (proved : L.Facts) (fn : FnBuild program) (core : Core.Env)
    (cost : String → Option Nat)
    (callees : ∀ sym ∈ Backend.callSyms fn.allocated.code, (program.narrow core cost).Callee sym)
    (facts : FnFacts program fn)
    (sources : ∀ sym ∈ fn.sourceCalls, (program.narrow core cost).Realises sym) :
    L.CalleesWithin program.env (program.placementAt fn.addr) (program.narrow core cost).calls cost
      (Backend.callSyms fn.allocated.code) fn.allocated.hiddenCalls where
  hiddenAt _ sym member addr found isC := by
    have found' : program.symbolAddr sym = some addr := found
    -- a symbol the body calls as a function sits at no C entry
    have notCalled : ∀ sig, (sym, sig) ∉ callSites fn.core.body := fun sig site => by
      have noC := (sources sym (List.mem_append_left _ (Driver.mem_callees_of_callSites site))).noC
        addr found'
      rw [noC] at isC; cases isC
    rw [fn.hiddenCalls_eq, mem_hiddenCalls]
    constructor
    · rintro (⟨sig, site, -⟩ | ⟨sig, site, hidden⟩)
      · exact absurd site (notCalled sig)
      rw [proved.cHidden_made _ _ _ _ ((facts.externs _ sig site).made addr found')]
      exact hidden
    · intro hidden
      rcases fn.codeCalls sym member with called | extern
      · obtain ⟨sig, site⟩ := Driver.exists_callSites_of_callees called
        exact absurd site (notCalled sig)
      · obtain ⟨⟨_, sig⟩, site, rfl⟩ := List.mem_map.mp extern
        rw [proved.cHidden_made _ _ _ _ ((facts.externs _ sig site).made addr found')] at hidden
        exact .inr ⟨sig, site, hidden⟩
  realise sym member addr found notC := by
    rcases callees sym member with realised | ⟨sig, -, ⟨meaning, isC⟩, -, -⟩
    · -- a function of the program, which the body calls at its declared signature
      have found' : program.symbolAddr sym = some addr := found
      rcases fn.codeCalls sym member with called | extern
      · obtain ⟨sig, site⟩ := Driver.exists_callSites_of_callees called
        rw [fn.hiddenCalls_declared site fun sig' extern => by
          obtain ⟨_, isC⟩ := (facts.externs sym sig' extern).entry
          obtain ⟨addr', found'', entry⟩ := program.cMeaning_some isC
          rw [realised.noC addr' found''] at entry; cases entry]
        exact realised.code addr found
      · obtain ⟨⟨_, sig⟩, site, rfl⟩ := List.mem_map.mp extern
        obtain ⟨_, isC⟩ := (facts.externs _ sig site).entry
        obtain ⟨addr', found'', entry⟩ := program.cMeaning_some isC
        rw [realised.noC addr' found''] at entry; cases entry
    · have found' : program.symbolAddr sym = some addr := found
      have placed : L.cCall program.env addr = some meaning := by
        simpa [ProgramCode.cMeaning, found'] using isC
      rw [placed] at notC; cases notC
  realiseC sym member addr meaning found isC world args mem outcome called := by
    rcases callees sym member with realised | ⟨sig, -, ⟨meaning', isC'⟩, -, -⟩
    · rw [realised.noC addr found] at isC; cases isC
    · have found' : program.symbolAddr sym = some addr := found
      have same : (program.narrow core cost).cMeaning sym = some meaning := by
        simp [ProgramCode.cMeaning, found', isC]
      simpa [ProgramCode.calls, same] using called
  appends sym member world args mem outcome called := by
    rcases callees sym member with realised | ⟨sig, -, ⟨meaning, isC⟩, -, -⟩
    · rw [ProgramCode.calls_of_noC (program.narrow core cost) realised.noC] at called
      exact canonicalCalls_appends called
    · obtain ⟨addr, -, entry⟩ := program.cMeaning_some isC
      simp only [ProgramCode.calls, isC] at called
      exact proved.cCall_appends _ _ _ entry _ _ _ _ called
  keepsRegions sym member world args mem outcome called := by
    rcases callees sym member with realised | ⟨sig, -, ⟨meaning, isC⟩, -, -⟩
    · rw [ProgramCode.calls_of_noC (program.narrow core cost) realised.noC] at called
      exact canonicalCalls_keepsRegions called
    · obtain ⟨addr, -, entry⟩ := program.cMeaning_some isC
      simp only [ProgramCode.calls, isC] at called
      exact proved.cCall_keepsRegions _ _ _ entry _ _ _ _ called
  stackRoom sym member addr _ _ _ _ found _ := by
    rcases callees sym member with realised | ⟨sig, -, -, -, room⟩
    · exact realised.stackRoom addr found
    · exact room

/-- The code of the symbols a function's code calls realises the environment of the program, as
`SelectCorrect` asks, when each of those symbols realises its declaration or is a C function, the
functions its body calls realise their declarations, and its C functions are the program's. -/
theorem calleesRealise (proved : L.Facts) (fn : FnBuild program)
    (callees : ∀ sym ∈ Backend.callSyms fn.allocated.code, program.Callee sym)
    (facts : FnFacts program fn) (sources : ∀ sym ∈ fn.sourceCalls, program.Realises sym) :
    L.CalleesRealise program.env (program.placementAt fn.addr) program.calls
      (Backend.callSyms fn.allocated.code) fn.allocated.hiddenCalls :=
  (fn.calleesWithin proved program.core program.symbolCost callees facts sources).toRealise

/-- A symbol a function's body calls after the inliner is among the functions its body calls. -/
theorem mem_sourceCalls_of_callSites (fn : FnBuild program) {sym : String} {sig : Core.Sig}
    (member : (sym, sig) ∈ callSites fn.core.body) : sym ∈ fn.sourceCalls :=
  List.mem_append_left _ (Driver.mem_callees_of_callSites member)

/-- Each symbol a function's code calls is a callee, when the functions its body calls realise
their declarations and its C functions are the program's. -/
theorem callee_of_code (fn : FnBuild program) (core : Core.Env) (cost : String → Option Nat)
    (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.sourceCalls, (program.narrow core cost).Realises sym) :
    ∀ sym ∈ fn.calls, (program.narrow core cost).Callee sym := by
  intro sym member
  rcases List.mem_append.mp member with code | source
  · rcases fn.codeCalls sym code with called | extern
    · exact Or.inl (callees sym (List.mem_append_left _ called))
    · obtain ⟨⟨_, sig⟩, site, rfl⟩ := List.mem_map.mp extern
      exact Or.inr ⟨sig, (facts.externs _ sig site).narrow core cost⟩
  · exact Or.inl (callees sym source)

/-- What `Lower.Statement` assumes of a function holds at every entry of its code: its data
block is aligned and lies in the call's stack, its callees are realised by the canonical
environment, the C functions it calls are the program's, and its system calls and checks are as the
build found. -/
theorem coreCompiled (fn : FnBuild program) (core : Core.Env) (cost : String → Option Nat)
    (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.sourceCalls, (program.narrow core cost).Realises sym) :
    CoreCompiled (program.narrow core cost).coreCtx fn.core fn.flatFn fn.allocated program.env
      (program.placementAt fn.addr) (program.narrow core cost).calls where
  lowered := fn.lowered
  compiled := fn.compiled
  premises sp aligned room noWrap := {
    sameWidth := rfl
    sameOracle := rfl
    placed := ⟨fn.dataAligned sp aligned, fun a above below =>
      dataBlock_in_callStack (stackBytes_le_stackNeed L _ fn.allocated) room above
        (by have := fn.dataFits; omega), by
      have := dataBlock_below (stackBytes_le_stackNeed L _ fn.allocated) room noWrap
      have := fn.dataFits
      simp only [Core.Width.w64]; omega⟩
    callees := fun sym sig member =>
      have callee := callees sym (fn.mem_sourceCalls_of_callSites member)
      (canonical_realises (fn.callSigs sym sig member)
        (callee.typed sig (fn.callSigs sym sig member)).representable callee.appends _).flat
        fun world words mem out called => by
          show (program.narrow core cost).calls sym world _ mem = some out
          rw [(program.narrow core cost).calls_of_noC callee.noC]; exact called
    externs := fun sym sig member => by
      obtain ⟨meaning, isC⟩ := (facts.externs sym sig member).entry
      refine fun conv convOk vals world r words mem fits represents free' called => ?_
      obtain ⟨out, ⟨raw, ran, rfl⟩, represents⟩ :=
        (facts.externs sym sig member).agrees meaning isC _ conv convOk vals world r words mem
          fits represents free' called
      refine ⟨_, ⟨raw, ?_, rfl⟩, represents⟩
      have isC' : (program.narrow core cost).cMeaning sym = some meaning := isC
      show (program.narrow core cost).calls sym world _ mem = some raw
      simp only [ProgramCode.calls, isC']
      exact ran
    syscalls := facts.syscalls
    checked := facts.checked
    calleesRefFree := fun sym member =>
      (callees sym (List.mem_append_left _ member)).refFree }

/-- Code that realises a Core meaning within a cost realises it within any larger one. -/
theorem RealisesCoreAt.mono_cost {env : L.Env} {code : List Backend.CodePiece} {addr need : Nat}
    {cost cost' : List Core.Val → Option Nat} {sig : Core.Sig} {meaning : Core.FnMeaning}
    (cheaper : ∀ vals b', cost' vals = some b' → ∃ b, cost vals = some b ∧ b ≤ b')
    (realises : RealisesCoreAt L env code addr need cost sig meaning) :
    RealisesCoreAt L env code addr need cost' sig meaning := by
  intro entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents called
  obtain ⟨outcome, steps, final, rep, ran, exit, inside, bounded⟩ :=
    realises entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
      represents called
  refine ⟨outcome, steps, final, rep, ran, exit, inside, fun b' isSome => ?_⟩
  obtain ⟨b, isB, le⟩ := cheaper vals b' isSome
  exact Nat.le_trans (bounded b isB) le

/-- The callees a function charges in the sizes its calls pass, `Driver.sizedCharge`, each
narrowed to the static bounds of its calls. -/
def narrowing (fn : FnBuild program) : String → Option (List (List (Option Nat))) := fun sym =>
  (Driver.sizedCharge fn.known fn.core sym).map fun _ => fn.core.allowed sym

/-- The cost a function charges each symbol: `Driver.sizedCharge` when it is a number, and the
symbol's cost otherwise. -/
def charges (fn : FnBuild program) : String → Option Nat := fun sym =>
  (Driver.sizedCharge fn.known fn.core sym).or (program.symbolCost sym)

/-- The program as a function sees it when it charges some callees in the sizes it passes them:
their meanings narrowed to its calls' static bounds, and its charges as their costs. -/
abbrev charged (fn : FnBuild program) : ProgramCode L :=
  program.narrow (program.core.restrict fn.narrowing) fn.charges

/-- What a charge in the sizes of the arguments is: the most a callee's cost in them gives at the
bounds of each of the function's calls of it, less than its declared cost. -/
theorem _root_.Millipede.Driver.sizedCharge_some {known : List Core.Decl} {core : Core.Fn}
    {sym : String} {c : Nat} (charged : Driver.sizedCharge known core sym = some c) :
    ∃ callee sized, Core.Decl.find? known sym = some callee ∧ callee.sizeCost = some sized ∧
      c < callee.cost.const ∧
        ∀ bounds ∈ core.allowed sym, ∃ m, sized.evalWithin bounds = some m ∧ m ≤ c := by
  simp only [Driver.sizedCharge, bind, Option.bind_eq_some_iff] at charged
  obtain ⟨callee, found, sized, isSized, each, eachOk, rest⟩ := charged
  by_cases less : each.foldr max 0 < callee.cost.const
  · simp only [less, ↓reduceIte, Option.some.injEq] at rest
    subst rest
    refine ⟨callee, sized, found, isSized, less, fun bounds member => ?_⟩
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem member
    obtain ⟨len, at'⟩ := mapM_some_iff.mp eachOk
    exact ⟨each[i]'(len ▸ lt), at' i lt _,
      Backend.SelTarget.le_foldr_max (List.getElem_mem _)⟩
  · simp [less] at rest

/-- A symbol that realises its declaration realises it as a function that charges it sees it. -/
theorem realises_charged (fn : FnBuild program) {sym : String} (realised : program.Realises sym) :
    fn.charged.Realises sym := by
  refine realised.narrow (fun vals world r called => ?_) (fun addr found => ?_)
  · cases narrowed : fn.narrowing sym with
    | none => simpa [Core.Env.restrict, narrowed] using called
    | some allowed =>
      simp only [Core.Env.restrict, narrowed] at called
      exact (Core.FnMeaning.restrict_some called).1
  · cases charge : Driver.sizedCharge fn.known fn.core sym with
    | none =>
      have same : fn.charges sym = program.symbolCost sym := by simp [charges, charge]
      rw [same]
      exact (realised.codeCanonical found).mono fun _ _ world args mem outcome called =>
        canonicalCalls_mono (fun vals world r narrowed => by
          simpa [Core.Env.restrict, narrowing, charge] using narrowed) called
    | some c =>
      have same : fn.charges sym = some c := by simp [charges, charge]
      rw [same]
      obtain ⟨callee, sized, isCallee, isSized, -, within⟩ := Driver.sizedCharge_some charge
      have symbolSized : program.symbolSized sym = some sized := by
        rw [fn.knownSized sym callee isCallee, isSized]
      exact (realised.sized sized symbolSized addr found (fn.core.allowed sym) c within).mono
        fun _ _ world args mem outcome called =>
          canonicalCalls_mono (fun vals world r narrowed => by
            simpa [Core.Env.restrict, narrowing, charge] using narrowed) called

/-- A function's code realises the meaning of its body after the inliner within `bound` at each
call's arguments, when every callee its code calls has a declaration that bounds a call by a
number and `bound` is at least `machineBound` of the selected code's length, of the bound
`Lin.callBound` finds for the calls against the charges `Driver.chargedCost`, and of
`Lower.tickBoundAt` at the arguments. The code realises the meaning in the program as the function
sees it, `charged`, where it is the same by `Core.Fn.meaning_restrict`, since each call the
function makes passes values within its site's static bounds. -/
theorem coreWithinBy (proved : L.Facts) (fn : FnBuild program) (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.sourceCalls, program.Realises sym) {bound : List Core.Val → Nat}
    {length : Nat} {calls : Lin.CallBound}
    (lengthOk : L.toolchain.codeLength fn.allocated = .ok length)
    (found : ∀ sym ∈ Backend.callSyms fn.allocated.code, ∃ callee,
      Core.Decl.find? fn.known sym = some callee ∧ callee.bound = some callee.cost.const)
    (callsOk : Lin.callBound fn.allocated.code (Driver.chargedCost fn.known fn.core) = some calls)
    (le : ∀ vals, machineBound (Lower.tickBoundAt .w64 fn.core fn.flatFn vals)
      ((Lin.tickSpan fn.allocated.code).getD 0) length calls ≤ bound vals) :
    RealisesCoreAt L program.env (program.placementAt fn.addr).code
      (program.placementAt fn.addr).codeBase (L.stackNeed (program.placementAt fn.addr) fn.allocated)
      (fun vals => some (bound vals)) fn.core.sig (fn.core.meaning program.coreCtx) := by
  have callees' : ∀ sym ∈ fn.sourceCalls, fn.charged.Realises sym := fun sym member =>
    fn.realises_charged (callees sym member)
  have compiled := fn.coreCompiled _ _ facts callees'
  have within := fn.calleesWithin proved _ _ (fun sym member =>
    fn.callee_of_code _ _ facts callees' sym (List.mem_append_left _ member)) facts callees'
  obtain ⟨span, checked⟩ := Driver.checkCodeLength_span fn.codeLength
  simp only [checked, Option.getD_some] at le
  have charged := core_realises_within (bound := bound) proved Lower.statement compiled within
    checked
    (fun sym member => ?_) callsOk (fun vals instrs selected => ?_)
  · -- the meaning is the same where the callees are narrowed
    refine RealisesCoreAt.narrow (fun vals world r free called => ⟨?_, fun b' isSome =>
      ⟨b', isSome, Nat.le_refl _⟩⟩) charged
    exact Core.Fn.meaning_restrict program.coreCtx fn.core _
      (Core.Fn.sitesAgree program.coreCtx fn.core fn.narrowing fun sym allowed isSome => by
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp isSome; rfl)
      (fun v member => isRef_of_refFree (free v member)) called
  · -- each callee's charge is its charge in the sizes or its declared cost
    obtain ⟨callee, isCallee, calleeBound⟩ := found sym member
    cases charge : Driver.sizedCharge fn.known fn.core sym with
    | none =>
      refine ⟨callee.cost.const, ?_, by simp [Driver.chargedCost, charge, Driver.declaredCost,
        isCallee]⟩
      simp only [charges, charge, Option.none_or]
      rw [fn.knownCost sym callee isCallee, calleeBound]
    | some c => exact ⟨c, by simp [charges, charge], by simp [Driver.chargedCost, charge]⟩
  · -- the selected code is no longer than the length the declaration counts
    have := proved.codeLength_ge fn.allocated length instrs lengthOk selected
    refine Nat.le_trans ?_ (le vals)
    simp only [machineBound]
    have := Nat.mul_le_mul_left (((Lower.tickBoundAt .w64 fn.core fn.flatFn vals) + 1) * span + 1)
      (show 2 * instrs.length ≤ 2 * length by omega)
    omega

/-- **A function's code keeps its declared cost.** The code of a function realises the meaning of
its body after the inliner within the instructions its declaration bounds a call by, when that
bound is a number, and within no bound otherwise. The declaration is at least `machineBound` of
`Lower.tickBound`, which is at least `Lower.tickBoundAt` at every call's arguments, so
`coreWithinBy` gives the bound. -/
theorem coreWithin (proved : L.Facts) (fn : FnBuild program) (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.sourceCalls, program.Realises sym) :
    RealisesCore L program.env (program.placementAt fn.addr).code
      (program.placementAt fn.addr).codeBase (L.stackNeed (program.placementAt fn.addr) fn.allocated)
      (program.symbolCost fn.src.name) fn.core.sig (fn.core.meaning program.coreCtx) := by
  cases symbolIs : program.symbolCost fn.src.name with
  | none =>
    exact core_realises proved Lower.statement (fn.coreCompiled _ _ facts callees)
      (fn.calleesWithin proved program.core program.symbolCost (fun sym member =>
        fn.callee_of_code _ _ facts callees sym (List.mem_append_left _ member)) facts
        callees).toRealise
  | some n =>
    obtain ⟨bound, isBound, boundLe⟩ := fn.cost n symbolIs
    obtain ⟨length, flatFn, calls, lengthOk, lowered, found, callsOk, le⟩ :=
      Driver.declare_bound fn.declared isBound
    obtain rfl : flatFn = fn.flatFn := Except.ok.inj (lowered.symm.trans fn.lowered)
    refine RealisesCoreAt.mono_cost (cost := fun _ => some bound)
      (fun _ b' isSome => ⟨bound, rfl, by cases isSome; exact boundLe⟩)
      (coreWithinBy proved fn facts callees lengthOk found callsOk fun vals => ?_)
    exact Nat.le_trans (machineBound_mono _ _ _ (Lower.tickBoundAt_le _ _ _ vals)) le

/-- **A function's code keeps its cost in the sizes of its arguments.** When the declaration of a
function has a bound in the sizes of its arguments, its code realises the meaning of its body after
the inliner within that bound at the sizes of each call's arguments, by `coreWithinBy` with
`Driver.declare_sized`. -/
theorem coreWithinSized (proved : L.Facts) (fn : FnBuild program) (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.sourceCalls, program.Realises sym) {sized : Core.SizeLin}
    (isSized : fn.decl.sizeCost = some sized) :
    RealisesCoreAt L program.env (program.placementAt fn.addr).code
      (program.placementAt fn.addr).codeBase (L.stackNeed (program.placementAt fn.addr) fn.allocated)
      (fun vals => some (sized.eval (vals.map Core.Val.size))) fn.core.sig
      (fn.core.meaning program.coreCtx) := by
  obtain ⟨length, flatFn, calls, lengthOk, lowered, found, callsOk, le⟩ :=
    Driver.declare_sized fn.declared isSized
  obtain rfl : flatFn = fn.flatFn := Except.ok.inj (lowered.symm.trans fn.lowered)
  exact coreWithinBy proved fn facts callees lengthOk found callsOk le

/-- **One function realises its declaration** when the symbols it calls realise theirs.
`core_realises` gives code that realises the meaning of its body after the inliner, which gives
at least the results of its source meaning by `Inline.statement`; `realisesCore_canonical` turns
that into a realisation of its canonical meaning, and `coreWithin` bounds its instructions. Its meaning gives back what fits its signature and no reference when passed none by
`TypeSound.fn_fits` and `TypeSound.fn_refFree`, and only appends events by `Core.Fn.meaning_world`, each from its
callees'. -/
theorem realises (proved : L.Facts) (fn : FnBuild program)
    (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.sourceCalls, program.Realises sym) :
    program.Realises fn.src.name := by
  have sameSig : fn.core.sig = fn.src.sig := by rw [fn.inlined]
  -- a call of its source meaning gives the same result after the inliner
  have inlined : ∀ vals world r, (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
      program.core fn.src.name vals world = some r →
      fn.core.meaning program.coreCtx vals world = some r := by
    intro vals world r free called
    rw [facts.source] at called
    have same := Inline.statement program.coreCtx fn.callable fn.inlinable fn.src vals world r
      ⟨fn.envMeans, fn.inlinableChecked, fn.fnChecked, fun sym member =>
        (callees sym (List.mem_append_right _ (by simpa using member))).refFree⟩ free called
    rw [← fn.inlined] at same
    cases inlinedCall : fn.core.meaning program.coreCtx vals world with
    | none => simp_all
    | some r' => cases r; cases r'; simp_all
  -- the meaning of the body after the inliner gives back what fits and no reference, from its
  -- own checks and what its callees publish
  have premises := TypeSound.FnPremises.mk (ctx := program.coreCtx) (f := fn.core) rfl
    facts.checked.1 facts.checked.2
    (fun sym sig member =>
      (callees sym (fn.mem_sourceCalls_of_callSites member)).typed sig (fn.callSigs sym sig member))
    (fun sym member =>
      (callees sym (List.mem_append_left _ member)).refFree)
  have coreFits := TypeSound.fn_fits premises
  rw [sameSig] at coreFits
  have typed : TypeSound.MeaningFits fn.src.sig (program.core fn.src.name) := coreFits.mono inlined
  -- its meaning only appends events, as its callees' do
  have appends : ∀ args world r, program.core fn.src.name args world = some r →
      world <+: r.world := fun _ _ _ called =>
    Core.Fn.meaning_world (f := fn.src) (fun sym member =>
      (callees sym (List.mem_append_right _ (List.mem_append_left _ member))).appends)
      (by rw [facts.source] at called; exact called)
  have kind : program.hiddenResult fn.src.name = Lower.Convention.hiddenOf .w64 fn.src.sig := by
    simp [ProgramCode.hiddenResult, fn.sig]
  refine ⟨fun addr found => ?_, fun addr found => ?_, fun addr found => ?_,
    fun sig found => ?_, appends, fun passed world r free called =>
      TypeSound.fn_refFree premises passed world r free (inlined passed world r free called),
    fun b isSized addr found allowed n le => ?_⟩
  · -- its code, by the passes, within its declared cost
    have sameAddr : addr = fn.addr := Option.some.inj (found.symm.trans fn.placed)
    subst sameAddr
    have core := fn.coreWithin proved facts callees
    rw [sameSig] at core
    have source := RealisesCore.mono (smaller := program.core fn.src.name) inlined core
    have noC : ∀ addr, program.symbolAddr fn.src.name = some addr →
        L.cCall program.env addr = none := fun addr found' => by
      rw [Option.some.inj (found'.symm.trans fn.placed)]; exact fn.noCEntry
    exact Backend.SelTarget.RealisesWithin.mono_need _ fn.stack
      (RealisesWithin.mono (site := { program.site fn.addr fn.src.name with
          need := L.stackNeed (program.placementAt fn.addr) fn.allocated })
        (fun _ _ world args mem outcome called => by
          simpa [ProgramCode.canonical, program.calls_of_noC noC] using called)
        (kind ▸ realisesCore_canonical fn.sig typed.representable source))
  · rw [Option.some.inj (found.symm.trans fn.placed)]; exact fn.noCEntry
  · refine Nat.le_trans ?_ fn.stack
    have := stackBytes_le_stackNeed L (program.placementAt fn.addr) fn.allocated
    have := proved.retBytes_le
    simp only [Backend.Frame.stackBytes] at *
    omega
  · rw [Option.some.inj (found.symm.trans fn.sig)]
    exact typed
  · -- its code, narrowed to calls within static bounds, within its cost in the sizes there
    have sameAddr : addr = fn.addr := Option.some.inj (found.symm.trans fn.placed)
    subst sameAddr
    obtain ⟨own, isOwn, ownLe⟩ := fn.sized b isSized
    have core := fn.coreWithinSized proved facts callees isOwn
    rw [sameSig] at core
    let narrowed := (program.core fn.src.name).restrict allowed
    have source : RealisesCore L program.env (program.placementAt fn.addr).code
        (program.placementAt fn.addr).codeBase
        (L.stackNeed (program.placementAt fn.addr) fn.allocated) (some n) fn.src.sig narrowed :=
      RealisesCoreAt.narrow (fun vals world r free called => by
        obtain ⟨full, inside⟩ := Core.FnMeaning.restrict_some called
        refine ⟨inlined vals world r free full, fun n' isN => ⟨_, rfl, ?_⟩⟩
        cases isN
        obtain ⟨bounds, member, fits⟩ := List.any_eq_true.mp inside
        obtain ⟨m, isM, mLe⟩ := le bounds member
        exact Nat.le_trans (ownLe _)
          (Nat.le_trans (Core.SizeLin.eval_le_evalWithin fits isM) mLe)) core
    have narrowedFits : TypeSound.MeaningFits fn.src.sig narrowed :=
      typed.mono fun _ _ _ _ called => (Core.FnMeaning.restrict_some called).1
    have canonical := realisesCore_canonical (core := fun _ => narrowed) fn.sig
      narrowedFits.representable source
    rw [← kind] at canonical
    exact Backend.SelTarget.RealisesWithin.mono_need _ fn.stack canonical

end FnBuild

/-! ## One module -/

/-- What the build gives for one module: its compile, what its compile gives up to the object,
and its functions in order, each the module's function and its form after the Core passes, each
calling only functions before it in the module and the declarations the module is compiled
against, and each inlined from the bodies those declarations publish and the `inline` functions
before it. This is a mix: the first two fields and `fns` are data, the rest proofs. -/
structure UnitBuild {L : LinkTarget} (program : ProgramCode L) where
  /-- the module's compile -/
  step : CompileStep
  /-- what its compile gives up to the object -/
  parts : Driver.UnitParts L.toolchain
  /-- the compile up to the object gives it -/
  partsOk : Driver.compileUnitParts L.toolchain step.imports step.module = .ok parts
  /-- the module's functions, in order -/
  fns : List (FnBuild program)
  /-- they are the module's functions that are not generic -/
  srcs : fns.map (·.src) = step.module.fns.filter (·.params.isEmpty)
  /-- each function's form after the Core passes is one of the module after them -/
  cores : ∀ fn ∈ fns, fn.core ∈ parts.rewritten.fns
  /-- each function's body calls only functions before it and declarations of the compile that
  are not generic -/
  calls : ∀ (index : Nat) (fn : FnBuild program), fns[index]? = some fn →
    ∀ sym ∈ fn.sourceCalls,
      (∃ earlier < index, (fns[earlier]?.map (·.src.name)) = some sym) ∨
        ∃ decl ∈ step.known, decl.name = sym ∧ decl.generic = none
  /-- the inliner saw only the published bodies of the imports and the `inline` functions before -/
  inlinable : ∀ (index : Nat) (fn : FnBuild program), fns[index]? = some fn →
    fn.inlinable = Inline.visible step.imports ((fns.take index).map (·.src))

/-- What the Core meanings of a program give one module: the symbol of each of its functions
means the function, and the symbol of each body a declaration of its compile publishes means the
body. This is proof-only evidence about the module's own symbols and the bodies it may inline. -/
structure UnitMeans {L : LinkTarget} (program : ProgramCode L) (step : CompileStep) : Prop where
  /-- each function's symbol means the function -/
  own : ∀ f ∈ step.module.fns, program.core f.name = f.meaning program.coreCtx
  /-- each published body's symbol means the body -/
  published : ∀ decl ∈ step.imports, ∀ body, decl.inlineBody = some body →
    program.core body.name = body.meaning program.coreCtx

/-- What the link gives the theorem of one module, of its own symbols and the declarations it is
compiled against: each C function its functions call is one of the program's, the module's symbols
mean its functions, and each declaration of the compile that is not generic is realised. This is
proof-only evidence. -/
structure UnitLinked {L : LinkTarget} (program : ProgramCode L) (step : CompileStep) : Prop where
  /-- each C function a function of the module calls, after the Core passes, is one of the
  program's -/
  externs : ∀ parts : Driver.UnitParts L.toolchain,
    Driver.compileUnitParts L.toolchain step.imports step.module = .ok parts →
    ∀ fn ∈ parts.rewritten.fns, ∀ sym sig, (sym, sig) ∈ externSites fn.body → program.CFn sym sig
  /-- the machine's system calls are the toolchain's -/
  syscalls : L.syscalls program.env = L.toolchain.syscalls
  /-- the module's symbols mean its functions -/
  means : UnitMeans program step
  /-- each declaration of the compile that is not generic is realised -/
  imports : ∀ decl ∈ step.known, decl.generic = none → program.Realises decl.name

namespace UnitBuild

variable {L : LinkTarget} {program : ProgramCode L}

/-- **What a module's compile and the link give each of its functions**: its symbol means its
body, after the inliner it passes the checks, which the compile checks again, and each C function
it calls is the program's, as the link gives. -/
theorem fnFacts (unit : UnitBuild program) (linked : UnitLinked program unit.step) :
    ∀ fn ∈ unit.fns, FnFacts program fn := by
  intro fn member
  have rewritten := unit.cores fn member
  have own : fn.src ∈ unit.step.module.fns := by
    have := List.mem_map_of_mem (f := (·.src)) member
    rw [unit.srcs] at this
    exact (List.mem_filter.mp this).1
  have checked := Driver.recheckFn_ok (Driver.recheckFns_mem
    (Driver.compileUnitParts_facts unit.partsOk).rechecked fn.core rewritten)
  obtain ⟨checked, agrees⟩ := checked
  exact { source := linked.means.own fn.src own
          syscalls := fun number sig member => by
            rw [linked.syscalls]
            exact Driver.linuxAgrees_sound (agrees number sig member)
          externs := linked.externs unit.parts unit.partsOk fn.core rewritten
          checked := checked }

/-- **The theorem of one module.** Every function of a module realises its declaration when the
declarations the module is compiled against that are not generic are realised. The proof is `realise_parts` over the
module's functions, with the declarations trusted and `FnBuild.realises` as the step of each
function. -/
theorem realises (proved : L.Facts) (unit : UnitBuild program)
    (linked : UnitLinked program unit.step) :
    ∀ fn ∈ unit.fns, program.Realises fn.src.name := by
  let parts : List PartInfo := unit.fns.map fun fn => ⟨fn.src.name, fn.sourceCalls⟩
  have composed := realise_parts (Realises := program.Realises)
    (trusted := fun sym => ∃ decl ∈ unit.step.known, decl.name = sym ∧ decl.generic = none)
    (parts := parts)
    { inOrder := fun index part found sym member => by
        simp only [parts, List.getElem?_map, Option.map_eq_some_iff] at found
        obtain ⟨fn, fnFound, rfl⟩ := found
        rcases unit.calls index fn fnFound sym member with ⟨earlier, lt, defines⟩ | imported
        · exact Or.inr ⟨earlier, lt, by
            simpa [parts, List.getElem?_map, Option.map_map] using defines⟩
        · exact Or.inl imported
      part := fun part member callees => by
        obtain ⟨fn, fnMember, rfl⟩ := List.mem_map.mp member
        exact fn.realises proved (unit.fnFacts linked fn fnMember) callees
      trustedRealise := fun _ ⟨decl, member, named, plain⟩ => named ▸ linked.imports decl member plain }
  exact fun fn member => composed _ (List.mem_map_of_mem member)

end UnitBuild

end Millipede.Link
