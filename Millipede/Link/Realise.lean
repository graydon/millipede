module

public import Millipede.Link.Fits
import Millipede.Compile.TypeSoundRefFree
import Millipede.Link.Modules
public import Millipede.Link.Steps
import Millipede.Target.Target
import Millipede.Compile.InlineCall
import Millipede.Core.SemProofs
public import Millipede.Link.CostSteps

/-!
# Composing the functions of a program, one module at a time

`UnitBuild.realises` is the theorem of one module: each of its functions realises its symbol's
declaration, as `ProgramCode.Realises` says, when the declarations the module is compiled against
that are not generic are realised, those of the instances it calls among them. A module calls a
generic function only through an instance of it. It composes the module's functions with
`realise_parts`, so the proof about one function, `FnBuild.realises`, assumes only that the symbols
the function calls realise theirs.

To realise a declaration is to have code at the symbol's address that realises the symbol's
canonical meaning within its declared stack and cost, and a Core meaning that gives back what fits
its signature and no reference, and whose calls only append events. Both theorems hold for every
`ProgramCode`, the machine, the placed code, and each symbol's address, stack, cost, signature and
Core meaning. Their premises speak only of the symbols a function or module calls and of the
module's own functions: of a callee a function assumes only that it realises its declaration, and it
concludes the same of itself, so a module's conclusions discharge the premises of the modules that
import it, as `realise_steps` composes them.

`FnBuild.realises` joins the passes of one function: `Inline.statement` relates the meaning of its
body to the meaning of its body after the inliner, `FnBuild.coreWithin` gives code that realises
the latter within its declared cost, from `Lower.statement` and the target's `SelectCorrectWithin`
by `core_realises_of_flat_guarded`, and `realisesCore_canonical` turns the realisation into one of the
canonical meaning. `TypeSound.fn_fits` and `TypeSound.fn_refFree` show that its meaning gives back
what fits its signature and no reference when its callees do. The callees it needs are realised
twice: on the Core side by the canonical environment, by `canonical_realises`, and on the machine
by the code of each callee.

A function charges a callee that declares a cost in the sizes of its arguments that cost at the
static bounds of what its calls pass, `Driver.chargedCost`, when it is less than the declared one.
`FnBuild.coreWithinBy` proves the function's code in the program as the function sees it,
`FnBuild.charged`, where each such callee means only calls within those bounds and costs its
charge, which `ProgramCode.Realises.sized` gives. The function means the same there by
`Core.Fn.meaning_restrict`.

`UnitBuild.fnFacts` gives each function what the compile of its module checked: the checks after
the inliner, and, when the link leaves the unit no C function, no call of C.
-/

namespace Millipede.Link

open Millipede.Lower

/-- A Flat meaning that gives fewer outcomes realises what a larger one does. -/
-- readability-allow: binders (public dot-notation method on Lower.Realises)
public theorem _root_.Millipede.Lower.Realises.flat {width : Core.Width} {free : Nat → Bool}
    {sig : Core.Sig} {core : Core.FnMeaning}
    {flat flat' : World → List Nat → Memory → CallOutcome width.bits → Prop}
    (sub : ∀ world words mem out, flat world words mem out → flat' world words mem out)
    (realises : Lower.Realises width free sig core flat) :
    Lower.Realises width free sig core flat' :=
  fun conv convOk vals world result words mem fits repr freeMem called =>
  let ⟨out, ran, rep⟩ := realises conv convOk vals world result words mem fits repr freeMem called
  ⟨out, sub world words mem out ran, rep⟩

/-! ## Realising within a cost -/

/-- Where a function's code sits and how it is entered: the machine, the code pieces in memory, the
code's address, the stack a call may use below its caller's stack pointer, and whether the
function's result goes through a hidden pointer, which decides the registers its words arrive in.
This is data. -/
public structure CodeSite (L : LinkTarget) where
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
public abbrev RealisesWithin {L : LinkTarget} (site : CodeSite L) (cost : Option Nat)
    (meaning :
      BitVec L.wordBits →
        Memory → World → List (BitVec L.wordBits) → Memory → CallOutcome L.wordBits → Prop) :
    Prop :=
  L.RealisesWithin site.env site.code site.addr site.need site.hiddenResult cost meaning

/-- Code that realises a meaning within a cost realises any meaning that gives fewer outcomes
within it. -/
public theorem RealisesWithin.mono {L : LinkTarget} {site : CodeSite L} {cost : Option Nat}
    {weaker stronger :
      BitVec L.wordBits →
        Memory → World → List (BitVec L.wordBits) → Memory → CallOutcome L.wordBits → Prop}
    (sub :
      ∀ sp mem world args linMem outcome,
        weaker sp mem world args linMem outcome → stronger sp mem world args linMem outcome)
    (within : RealisesWithin site cost stronger) : RealisesWithin site cost weaker :=
  fun entry sp ret args linMem hidden out codeIn entryOk view defined holds =>
  within entry sp ret args linMem hidden out codeIn entryOk view defined
    (sub sp (L.mem entry) (L.world entry) args linMem out holds)

/-- Realising within a cost is realising. -/
public theorem RealisesWithin.realises {L : LinkTarget} {site : CodeSite L} {cost : Option Nat}
    {meaning :
      BitVec L.wordBits →
        Memory → World → List (BitVec L.wordBits) → Memory → CallOutcome L.wordBits → Prop}
    (within : RealisesWithin site cost meaning) :
    L.Realises site.env site.code site.addr site.need site.hiddenResult meaning :=
  Backend.SelTarget.RealisesWithin.realises _ within

/-- Code that realises a Core meaning within a cost realises a meaning that gives fewer results,
from arguments without references, within a cost no smaller at each of them. -/
public theorem RealisesCoreAt.narrow {L : LinkTarget} {site : CoreSite L}
    {cost cost' : List Core.Val → Option Nat} {meaning meaning' : Core.FnMeaning}
    (narrower :
      ∀ vals world r,
        (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
          meaning' vals world = some r →
          meaning vals world = some r ∧
            ∀ b', cost' vals = some b' → ∃ b, cost vals = some b ∧ b ≤ b')
    (realises : RealisesCoreAt site cost meaning) : RealisesCoreAt site cost' meaning' := by
  intro entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents called
  obtain ⟨larger, cheaper⟩ :=
    narrower vals (L.world entry) result
      (Lower.callView_refFree ⟨L.width, site.sig, conv, vals, args.map BitVec.toNat, linMem⟩
        represents)
      called
  obtain ⟨outcome, steps, hRun⟩ :=
    realises entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
      represents larger
  obtain ⟨final, hBody⟩ := hRun
  exact
    ⟨outcome, steps, final, hBody.1, hBody.2.1, hBody.2.2.1, hBody.2.2.2.1, fun b' h =>
      let ⟨b, hb, le⟩ := cheaper b' h
      Nat.le_trans (hBody.2.2.2.2 b hb) le⟩

/-- Code that realises a Core meaning realises any meaning that gives fewer results from
arguments without references, which are all a represented call passes. -/
public theorem RealisesCore.mono {L : LinkTarget} {site : CoreSite L} {cost : Option Nat}
    {smaller larger : Core.FnMeaning}
    (sub :
      ∀ vals world r,
        (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
          smaller vals world = some r → larger vals world = some r)
    (realises : RealisesCore site cost larger) : RealisesCore site cost smaller :=
  realises.narrow fun vals world r free called =>
    ⟨sub vals world r free called, fun b h => ⟨b, h, Nat.le_refl b⟩⟩

/-- `castWords h xs` transports `xs` across the width equality `h`. -/
private abbrev castWords {a b : Nat} (h : a = b) (xs : List (BitVec b)) : List (BitVec a) :=
  h.symm ▸ xs

/-- Code that realises a symbol's canonical meaning realises its Core meaning. The converse of
`realisesCore_canonical`: a Core call of represented arguments is a canonical call, by
`canonical_realises`, whose outcome represents the Core result. -/
public theorem canonical_realisesCore {L : LinkTarget} {site : CoreSite L} {cost : Option Nat}
    (symbol : CanonicalSymbol L.width site.sig)
    (appends : ∀ args world r, symbol.core symbol.sym args world = some r → world <+: r.world)
    (realises :
      L.RealisesWithin site.env site.code site.addr site.need
        (Lower.Convention.hiddenOf L.width site.sig) cost fun _ _ world args mem outcome =>
        canonicalCalls L.width symbol.core symbol.sigs symbol.sym world (site.hbits.symm ▸ args)
            mem =
          some (site.hbits.symm ▸ outcome)) :
    RealisesCore site cost (symbol.core symbol.sym) := by
  intro entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents called
  obtain ⟨outcome, canonical, outRepresents⟩ :=
    canonical_realises symbol appends (callStack L sp site.need) conv convOk vals (L.world entry)
      result (args.map BitVec.toNat) linMem
      (by
        rw [site.hbits]
        exact map_toNat_lt args)
      represents
      (fun a free => by
        cases cov : linMem.regions.any (·.contains a)
        · rfl
        · have nh :=
            (view.readable a
                (by
                  rw [Memory.readable_one]
                  exact cov)).2
          simp only [callStack, Bool.or_eq_false_iff] at nh free
          rw [nh.2] at free
          cases free)
      called
  have hcanon :
    canonicalCalls L.width symbol.core symbol.sigs symbol.sym (L.world entry)
        (castWords site.hbits args) linMem =
      some outcome := by
    rw [← cast_map_toNat site.hbits args, map_ofNat_toNat] at canonical
    exact canonical
  have hcanon' :
    canonicalCalls L.width symbol.core symbol.sigs symbol.sym (L.world entry)
        (castWords site.hbits args) linMem =
      some (castOutcome site.hbits.symm (castOutcome site.hbits outcome)) := by
    simpa only [castOutcome, cast_cast_symm site.hbits outcome] using hcanon
  obtain ⟨steps, final, hOut⟩ :=
    realises entry sp retAddr args linMem hidden (castOutcome site.hbits outcome) codeIn entryOk
      view defined hcanon'
  refine
    ⟨castOutcome site.hbits outcome, steps, final, ?_, hOut.1, hOut.2.1, hOut.2.2.1, hOut.2.2.2⟩
  simpa only [castOutcome, cast_cast_symm site.hbits outcome] using outRepresents

/-- A canonical call of a symbol whose Core meaning gives fewer results is a canonical call of it
with the larger meaning. -/
public theorem canonicalCalls_mono {width : Core.Width} (query : CanonicalCallQuery width)
    {core' : Core.Env}
    (sub :
      ∀ vals world r,
        query.core query.sym vals world = some r → core' query.sym vals world = some r)
    {outcome : CallOutcome width.bits}
    (called :
      canonicalCalls width query.core query.sigs query.sym query.world query.args query.mem =
        some outcome) :
    canonicalCalls width core' query.sigs query.sym query.world query.args query.mem =
      some outcome := by
  unfold canonicalCalls at called ⊢
  simp only [bind, Option.bind] at called ⊢
  split at called
  · cases called
  rename_i sig hSig
  dsimp only at called ⊢
  split at called
  · cases called
  rename_i conv hConv
  dsimp only at called ⊢
  split at called
  · cases called
  rename_i vals hVals
  dsimp only at called ⊢
  split at called
  · cases called
  rename_i hRepr
  split at called
  · cases called
  rename_i r hc
  dsimp only at called ⊢
  simp only [hSig, hConv, hVals, hRepr, sub vals query.world r hc]
  exact called

/-- A value without references or slices is no reference. -/
public theorem isRef_of_refFree {v : Core.Val} (free : Borrow.NoAlias.refFree v = true) :
    v.isRef = false := by
  cases v <;>
    first
    | rfl
    | simp [Borrow.NoAlias.refFree, Borrow.NoAlias.pointsBelow] at free

/-! ## What the build gives -/

/-- The setting a module's theorem holds in: the machine, the code pieces the loaded memory holds,
and for each symbol its address, the stack a call of it may use, the instructions a call of it
may take, its signature and its Core meaning. This is data. -/
public structure ProgramCode (L : LinkTarget) where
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
  /-- the word width matches `L.width.bits` -/
  hbits : L.width.bits = L.wordBits
  /-- extra stack headroom added uniformly to every call's stack budget: `0` on Linux, macOS, and
  stack-bounded Windows programs, and `120` on unbounded Windows programs -/
  stackPad : Nat := 0
  /-- whether OS service calls are permitted in compiled functions of this program (`true` on
  Linux, macOS, and unbounded Windows; `false` on stack-bounded Windows programs) -/
  servicesEnabled : Bool := true

namespace ProgramCode

variable {L : LinkTarget}

/-- The Core context the program's functions are evaluated in. -/
public abbrev coreCtx (program : ProgramCode L) : Core.Ctx :=
  { width := L.width, env := program.core, oracle := L.oracle program.env }

/-- The meaning the machine gives a call of a symbol that sits at the entry of a C function: the
call that the machine makes in one step. -/
@[expose]
public def cMeaning (program : ProgramCode L) (sym : String) :
    Option (World → List (BitVec L.wordBits) → Memory → Option (CallOutcome L.wordBits)) :=
  (program.symbolAddr sym).bind (L.cCall program.env)

/-- The call environment of the program: a symbol at the entry of a C function means what the
machine's call of it means, and any other symbol means its canonical meaning. -/
@[expose]
public def calls (program : ProgramCode L) : CallEnv L.wordBits := fun sym world args mem =>
  match program.cMeaning sym with
  | some meaning => meaning world args mem
  | none =>
    program.hbits ▸
      canonicalCalls L.width program.core program.sigs sym world (program.hbits.symm ▸ args) mem

/-- A symbol with a C meaning sits at an address whose entry gives it. -/
public theorem cMeaning_some (program : ProgramCode L) {sym : String} {meaning}
    (isC : program.cMeaning sym = some meaning) :
    ∃ addr, program.symbolAddr sym = some addr ∧ L.cCall program.env addr = some meaning := by
  simpa [cMeaning, Option.bind_eq_some_iff] using isC

/-- A symbol that sits at no C entry means its canonical meaning. -/
public theorem calls_of_noC (program : ProgramCode L) {sym : String}
    (noC : ∀ addr, program.symbolAddr sym = some addr → L.cCall program.env addr = none) :
    program.calls sym = fun world args mem =>
      program.hbits ▸
        canonicalCalls L.width program.core program.sigs sym world (program.hbits.symm ▸ args)
          mem := by
  funext world args mem
  simp only [calls, cMeaning]
  cases h : program.symbolAddr sym <;> simp [h, noC]

/-- A symbol with a C meaning calls that C meaning in `program.calls`. -/
private theorem calls_of_cMeaning (program : ProgramCode L) {sym : String} {meaning}
    (isC : program.cMeaning sym = some meaning) : program.calls sym = meaning := by
  funext world args mem
  simp [calls, isC]

/-- Whether a symbol's result goes through a hidden pointer, as its declared signature says, which
decides the registers a call passes its words in. -/
@[expose]
public def hiddenResult (program : ProgramCode L) (sym : String) : Bool :=
  (program.sigs sym).any (Lower.Convention.hiddenOf L.width)

/-- The meaning the canonical environment gives a symbol, as `SelTarget.Realises` takes it. -/
public abbrev canonical (program : ProgramCode L) (sym : String) :
    BitVec L.wordBits →
      Memory → World → List (BitVec L.wordBits) → Memory → CallOutcome L.wordBits → Prop :=
  fun _ _ world args mem outcome => program.calls sym world args mem = some outcome

/-- Where the code of a symbol placed at `addr` sits, entered as its declared signature says, with
`program.stackPad` bytes of uniform stack headroom included. -/
public abbrev site (program : ProgramCode L) (addr : Nat) (sym : String) : CodeSite L :=
  { env := program.env, code := program.code, addr,
    need := program.symbolStack sym + program.stackPad, hiddenResult := program.hiddenResult sym }

/-- The placement of a function whose code is at `addr`, which reaches every symbol where the
program places it, with unpadded declared stacks. -/
public abbrev placementAt (program : ProgramCode L) (addr : Nat) : Backend.Placement :=
  { codeBase := addr, symbolAddr := program.symbolAddr, symbolStack := program.symbolStack,
    code := program.code }

/-- The machine placement of a function whose code is at `addr`, charging each callee
`program.symbolStack sym + program.stackPad` bytes of stack. -/
public abbrev paddedPlacementAt (program : ProgramCode L) (addr : Nat) : Backend.Placement :=
  { codeBase := addr, symbolAddr := program.symbolAddr,
    symbolStack := fun sym => program.symbolStack sym + program.stackPad, code := program.code }

/-- **A symbol realises its declaration**: where it is placed, its code realises its canonical
meaning within its stack and its cost under the convention of its declared signature, no C entry
sits there, and its stack holds its return address; and its Core meaning gives back what fits its
signature and no reference, and only appends events. This is proof-only evidence about one
symbol. -/
public structure Realises (program : ProgramCode L) (sym : String) : Prop where
  /-- its code realises its canonical meaning within its stack and its cost -/
  code :
    ∀ addr,
      program.symbolAddr sym = some addr →
        RealisesWithin (program.site addr sym) (program.symbolCost sym) (program.canonical sym)
  /-- no C entry sits at its address -/
  noC : ∀ addr, program.symbolAddr sym = some addr → L.cCall program.env addr = none
  /-- its stack holds its return address -/
  stackRoom : ∀ addr, program.symbolAddr sym = some addr → L.retBytes ≤ program.symbolStack sym
  /-- its Core meaning gives back what fits its signature -/
  typed : ∀ sig, program.sigs sym = some sig → TypeSound.MeaningFits sig (program.core sym) L.width
  /-- its Core meaning only appends events -/
  appends : ∀ args world r, program.core sym args world = some r → world <+: r.world
  /-- its Core meaning gives back no reference when passed none -/
  refFree : Inline.RefFree (program.core sym)
  /-- its code realises its canonical meaning narrowed to calls whose arguments' sizes are within
  one of the static bounds `allowed`, within the most its cost in the sizes of its arguments gives
  at them -/
  sized :
    ∀ b,
      program.symbolSized sym = some b →
        ∀ addr,
          program.symbolAddr sym = some addr →
            ∀ (allowed : List (List (Option Nat))) (n : Nat),
              (∀ bounds ∈ allowed, ∃ m, b.evalWithin bounds = some m ∧ m ≤ n) →
                RealisesWithin (program.site addr sym) (some n) fun _ _ world args mem outcome =>
                  canonicalCalls L.width (fun _ => (program.core sym).restrict allowed) program.sigs
                      sym world (program.hbits.symm ▸ args) mem =
                    some (program.hbits.symm ▸ outcome)

/-- **A C function of the program, as the trusted assumption has it.** The machine marks the
function's address as the entry of a C function, whose call is one step that makes one extern
call, which the oracle answers; and that call does what Core's extern call of the function at
`sig` does, up to the bytes above a narrow result, which a caller of C does not read. The
function keeps the C convention, touches only the memory it is passed and returns, because the
machine's step does only that; and it keeps within the stack its declaration states, which holds
at least its return address. This is the assumption of `DECISIONS.md` 31, and it is proof-only
evidence: the machine model gives the entry, and `Pending.CCall.Statement` is the claim that the
model's call agrees with Core's, from which `CFn.of_claim` gives `agrees`. -/
public structure CFn (program : ProgramCode L) (sym : String) (sig : Core.Sig) : Prop where
  /-- the machine marks the symbol's address as the C entry of the function at `sig` -/
  made : ∀ addr, program.symbolAddr sym = some addr → L.cMade program.env addr sym sig
  /-- the machine has a C entry at the symbol's address -/
  entry : ∃ meaning, program.cMeaning sym = some meaning
  /-- the machine's call of it realises Core's extern call of it -/
  agrees :
    ∀ meaning,
      program.cMeaning sym = some meaning →
        ∀ free : Nat → Bool,
          Lower.RealisesC L.width free sig (program.coreCtx.callExtern (.cfn sym) sig)
            fun world words mem out =>
            meaning world (words.map (BitVec.ofNat L.wordBits)) mem = some (program.hbits ▸ out)
  /-- a call may use at least the word of its return address -/
  stackRoom : L.retBytes ≤ program.symbolStack sym

/-- A symbol a function's code may call: a function of the program that realises its declaration,
or a C function. -/
@[expose]
public def Callee (program : ProgramCode L) (sym : String) : Prop :=
  program.Realises sym ∨ ∃ sig, program.CFn sym sig

/-- Inputs for transporting a call-outcome equality across a width equality. This is data. -/
private structure CastEqArgs (a b : Nat) where
  /-- the call function at width `a` -/
  f : World → List (BitVec a) → Memory → Option (CallOutcome a)
  /-- the world at entry -/
  world : World
  /-- the argument words at width `b` -/
  args : List (BitVec b)
  /-- the memory at entry -/
  mem : Memory
  /-- the call outcome at width `b` -/
  out : CallOutcome b

/-- Transporting an `Option (CallOutcome a)` result across `a = b` is equivalent to transporting
the expected outcome back across `b = a`. -/
private theorem cast_eq_iff {a b : Nat} (h : a = b) (q : CastEqArgs a b) :
    (h ▸ q.f q.world (h.symm ▸ q.args) q.mem = some q.out) ↔
      q.f q.world (h.symm ▸ q.args) q.mem = some (h.symm ▸ q.out) := by
  cases h
  rfl

/-- Inputs for transporting a `CallEnv` application across a width equality. This is data. -/
private structure CastCallArgs (a b : Nat) where
  /-- the call environment at width `b` -/
  calls : String → World → List (BitVec b) → Memory → Option (CallOutcome b)
  /-- the called symbol -/
  sym : String
  /-- the world at entry -/
  world : World
  /-- the argument words as natural numbers -/
  words : List Nat
  /-- the memory at entry -/
  mem : Memory
  /-- the call outcome at width `a` -/
  out : CallOutcome a

/-- Applying a width-transported call environment to `words.map (BitVec.ofNat a)` is equivalent
to applying the original environment to `words.map (BitVec.ofNat b)`. -/
private theorem cast_call_app {a b : Nat} (h : a = b) (q : CastCallArgs a b) :
    (h.symm ▸ q.calls) q.sym q.world (q.words.map (BitVec.ofNat a)) q.mem = some q.out ↔
      q.calls q.sym q.world (q.words.map (BitVec.ofNat b)) q.mem = some (h ▸ q.out) := by
  cases h
  rfl

/-- Inputs for transporting a `canonicalCalls` outcome across `width.bits = b`. This is data. -/
private structure CastCanonArgs (width : Core.Width) where
  /-- the Core environment -/
  core : Core.Env
  /-- the signature table -/
  sigs : String → Option Core.Sig
  /-- the called symbol -/
  sym : String
  /-- the world at entry -/
  world : World
  /-- the argument words as natural numbers -/
  words : List Nat
  /-- the memory at entry -/
  mem : Memory
  /-- the canonical outcome at `width.bits` -/
  out : CallOutcome width.bits

/-- A `canonicalCalls` outcome at `width.bits` transports across `width.bits = b`. -/
private theorem cast_canon_app {width : Core.Width} {b : Nat} (h : width.bits = b)
    (q : CastCanonArgs width)
    (called :
      canonicalCalls width q.core q.sigs q.sym q.world (q.words.map (BitVec.ofNat width.bits))
          q.mem =
        some q.out) :
    (h ▸
        canonicalCalls width q.core q.sigs q.sym q.world (h.symm ▸ q.words.map (BitVec.ofNat b))
          q.mem) =
      some (h ▸ q.out) := by
  cases h
  exact called

/-- A symbol sitting at no C entry has `program.canonical` equivalent to `canonicalCalls`. -/
private theorem canonical_eq_of_noC {program : ProgramCode L} {sym : String}
    (noC : ∀ addr, program.symbolAddr sym = some addr → L.cCall program.env addr = none)
    {sp mem world args linMem outcome} :
    program.canonical sym sp mem world args linMem outcome ↔
      canonicalCalls L.width program.core program.sigs sym world (program.hbits.symm ▸ args)
          linMem =
        some (program.hbits.symm ▸ outcome) := by
  simp only [canonical, program.calls_of_noC noC]
  exact
    cast_eq_iff program.hbits
      ⟨canonicalCalls L.width program.core program.sigs sym, world, args, linMem, outcome⟩

/-- A symbol that realises its declaration has code that realises its canonical meaning, with
the canonical environment of Core's meanings in place of the program's. -/
public theorem Realises.codeCanonical {program : ProgramCode L} {sym : String}
    (realised : program.Realises sym) {addr : Nat} (placed : program.symbolAddr sym = some addr) :
    RealisesWithin (program.site addr sym) (program.symbolCost sym)
      fun _ _ world args mem outcome =>
      canonicalCalls L.width program.core program.sigs sym world (program.hbits.symm ▸ args) mem =
        some (program.hbits.symm ▸ outcome) :=
  (realised.code addr placed).mono fun _sp _mem _world _args _linMem _outcome =>
    (canonical_eq_of_noC realised.noC).mpr

/-- The program with other Core meanings and costs for its symbols, as a caller that charges a
callee less where it calls it with small arguments sees it. -/
public abbrev narrow (program : ProgramCode L) (core : Core.Env) (cost : String → Option Nat) :
    ProgramCode L :=
  { program with
    core, symbolCost := cost }

/-- A C function of the program is one of the program with other meanings and costs. -/
public theorem CFn.narrow {program : ProgramCode L} {sym : String} {sig : Core.Sig}
    (isC : program.CFn sym sig) (core : Core.Env) (cost : String → Option Nat) :
    (program.narrow core cost).CFn sym sig :=
  ⟨isC.made, isC.entry, isC.agrees, isC.stackRoom⟩

/-- A symbol that realises its declaration realises it in the program with a Core meaning for it
that gives fewer results, when its code realises the canonical meaning of that within its cost
there. -/
-- readability-allow: binders (public dot-notation method on ProgramCode.Realises)
public theorem Realises.narrow {program : ProgramCode L} {sym : String}
    (realised : program.Realises sym) {core : Core.Env} {cost : String → Option Nat}
    (sub : ∀ vals world r, core sym vals world = some r → program.core sym vals world = some r)
    (code :
      ∀ addr,
        program.symbolAddr sym = some addr →
          RealisesWithin (program.site addr sym) (cost sym) fun _ _ world args mem outcome =>
            canonicalCalls L.width core program.sigs sym world (program.hbits.symm ▸ args) mem =
              some (program.hbits.symm ▸ outcome)) :
    (program.narrow core cost).Realises sym := by
  refine
    { code := fun addr found =>
        (code addr found).mono fun _sp _mem _world _args _linMem _outcome =>
          (canonical_eq_of_noC (program := program.narrow core cost) realised.noC).mp
      noC := realised.noC
      stackRoom := realised.stackRoom
      typed := fun sig found =>
        (realised.typed sig found).mono fun vals world r _free h => sub vals world r h
      appends := fun args world r h => realised.appends args world r (sub args world r h)
      refFree := fun passed world r free h =>
        realised.refFree passed world r free (sub passed world r h)
      sized := fun b found addr placed allowed n le =>
        (realised.sized b found addr placed allowed n le).mono
          fun _sp _mem world args linMem _outcome =>
          canonicalCalls_mono
            ⟨fun _ => (core sym).restrict allowed, program.sigs, sym, world,
              castWords program.hbits args, linMem⟩
            fun vals world r narrowed => by
            obtain ⟨hc, hw⟩ := Core.FnMeaning.restrict_some narrowed
            simp only [Core.FnMeaning.restrict, hw, ↓reduceIte]
            exact sub vals world r hc }

end ProgramCode

/-- **The claim that the machine's call of C is Core's extern call.** A C entry that the table
makes from a function's symbol and signature, whose call is one step that makes one extern call
against the oracle, realises Core's extern call of that function at that signature, up to the
bytes above a narrow result: the call reads the memory of its references and slices, the answer's
bytes land on the exclusive ones in order and through the hidden result pointer, the event
records the argument words and the result words are the oracle's. The two agree by construction
from `Lower.cBuffers`, which the target's model and Core's extern call share. It holds of every
target whose C step means `cCallMeaning` of the entry `CEntry.ofSig` makes, by
`Pending.CCall.of_ofSig` from `Lower.Sim.cCallMeaning_realises`. -/
@[expose]
public def Pending.CCall.Statement (L : LinkTarget) : Prop :=
  ∀ (env : L.Env) (addr : Nat) (sym : String) (sig : Core.Sig) (meaning) (core : Core.Env)
    (free : Nat → Bool) (hbits : L.width.bits = L.wordBits),
    L.cMade env addr sym sig →
      L.cCall env addr = some meaning →
      Lower.RealisesC L.width free sig
        (({ width := L.width, env := core, oracle := L.oracle env } : Core.Ctx).callExtern
          (.cfn sym) sig)
        fun world words mem out =>
        meaning world (words.map (BitVec.ofNat L.wordBits)) mem = some (hbits ▸ out)

/-- **The claim holds of a target whose table's entries mean `cCallMeaning`.** When the entry the
table marks at an address for a symbol and signature is `CEntry.ofSig` of them, and the machine's
call of it means `cCallMeaning` against the machine's oracle, the machine's call is Core's extern
call, by `Lower.Sim.cCallMeaning_realises`. -/
theorem Pending.CCall.of_ofSig {L : LinkTarget}
    (means :
      ∀ env addr sym sig meaning,
        L.cMade env addr sym sig →
          L.cCall env addr = some meaning →
          ∃ entry,
            CEntry.ofSig addr sym sig L.width = .ok entry ∧
              meaning = cCallMeaning (L.oracle env) entry) :
    Pending.CCall.Statement L := fun env addr sym sig meaning core free hbits made called => by
  obtain ⟨entry, ofSig, eq⟩ := means env addr sym sig meaning made called
  subst eq
  have hreal :=
    Lower.Sim.cCallMeaning_realises
      ⟨{ width := L.width, env := core, oracle := L.oracle env }, addr, sym, sig, entry, free⟩ ofSig
  revert hreal
  generalize L.wordBits = wBits at hbits ⊢
  cases hbits
  exact id

/-- **The claim holds of a target that keeps a table of C entries.** When the target marks an
address as a function's C entry exactly when its table holds there the entry `CEntry.ofSig` makes,
and the machine's call of an address means `cCallMeaning` of the table's entry there, the claim
holds by `Pending.CCall.of_ofSig`. Every target's machine keeps such a table. -/
public theorem Pending.CCall.of_table {L : LinkTarget} (entryAt : L.Env → Nat → Option CEntry)
    (made :
      ∀ env addr sym sig,
        L.cMade env addr sym sig →
          ∃ entry, entryAt env addr = some entry ∧ CEntry.ofSig addr sym sig L.width = .ok entry)
    (call : ∀ env addr, L.cCall env addr = (entryAt env addr).map (cCallMeaning (L.oracle env))) :
    Pending.CCall.Statement L :=
  Pending.CCall.of_ofSig fun env addr sym sig meaning isMade called =>
    let ⟨entry, found, ofSig⟩ := made env addr sym sig isMade
    ⟨entry, ofSig, by
      rw [call, found] at called
      exact (Option.some.inj called).symm⟩

/-- Proof-only evidence that a C symbol of `program` has a registered C entry matching `sig`, a
machine C meaning, and stack room for its return address. -/
public structure ProgramCode.CFnPremises {L : LinkTarget} (program : ProgramCode L) (sym : String)
    (sig : Core.Sig) : Prop where
  /-- every placed address of `sym` is registered as a C entry for `sig` -/
  made : ∀ addr, program.symbolAddr sym = some addr → L.cMade program.env addr sym sig
  /-- `sym` has a C meaning in `program` -/
  entry : ∃ meaning, program.cMeaning sym = some meaning
  /-- the symbol's stack budget holds at least the return address -/
  room : L.retBytes ≤ program.symbolStack sym

/-- A C function of the program, from the claim: the machine's entry at the symbol's address is the
table's for the function, and its stack holds its return address. -/
public theorem ProgramCode.CFn.of_claim {L : LinkTarget} (claim : Pending.CCall.Statement L)
    (program : ProgramCode L) {sym : String} {sig : Core.Sig}
    (premises : program.CFnPremises sym sig) : program.CFn sym sig :=
  { made := premises.made
    entry := premises.entry
    stackRoom := premises.room
    agrees := fun meaning isC free =>
      let ⟨addr, placed, called⟩ := program.cMeaning_some isC
      claim program.env addr sym sig meaning program.core free program.hbits
        (premises.made addr placed) called }

/-- Proof-only evidence that `program`'s OS service calls satisfy a world-interval guard `guard`
and that every Core meaning in `program.core` obeys `guard`. -/
public structure ServiceGuardSpec {L : LinkTarget} (program : ProgramCode L)
    (guard : World → World → Prop) : Prop where
  /-- target-level guarded service-call semantics agreement -/
  callsSpec : ServiceCallsSpec L guard
  /-- every Core meaning in `program.core` obeys `guard` -/
  coreGuard : ∀ sym vals w r, program.core sym vals w = some r → guard w r.world

/-- Proof-only evidence that the OS service stubs of `L` are placed in `program`, disjoint from
C entries, fit the stack and cost bounds, and realise `L.serviceCalls` when enabled. Vacuously
satisfied on Linux, where `serviceSymbols L.toolchain = []`. -/
public structure ServiceProgramSpec {L : LinkTarget} (program : ProgramCode L) : Prop where
  /-- target-level service-call semantics agreement under a world-interval guard obeyed by
  `program.core` -/
  guarded : ∃ guard, ServiceGuardSpec program guard
  /-- `program.env` uses `SyscallSpec.linux` -/
  syscalls : L.syscalls program.env = SyscallSpec.linux
  /-- no C entry sits at a service symbol's address -/
  noC :
    ∀ sym ∈ serviceSymbols L.toolchain,
      ∀ addr, program.symbolAddr sym = some addr → L.cCall program.env addr = none
  /-- each service symbol's stack allowance holds at least `L.retBytes` -/
  stackRoom : ∀ sym ∈ serviceSymbols L.toolchain, L.retBytes ≤ program.symbolStack sym
  /-- each service symbol's stack allowance fits within `Driver.cStack` -/
  stackLe : ∀ sym ∈ serviceSymbols L.toolchain, program.symbolStack sym ≤ Driver.cStack
  /-- each service symbol has no size-dependent cost bound -/
  noSized : ∀ sym ∈ serviceSymbols L.toolchain, program.symbolSized sym = none
  /-- when service calls are enabled, calling a service symbol at its placed address realises
  `L.serviceCalls` within its cost and padded stack budget -/
  realises :
    program.servicesEnabled = true →
      ∀ sym ∈ serviceSymbols L.toolchain,
        ∀ addr calls,
          program.symbolAddr sym = some addr →
            L.RealisesWithin program.env program.code addr
              (program.symbolStack sym + program.stackPad) false (program.symbolCost sym)
              fun _ _ world args mem outcome =>
              L.serviceCalls (L.oracle program.env) calls sym world args mem = some outcome

section

variable {L : LinkTarget} {program : ProgramCode L}

/-- Narrowing `program` preserves `ServiceProgramSpec` when the narrowed Core environment refines
`program.core` and the narrowed cost agrees with `program.symbolCost` on every OS service
symbol. -/
private theorem ServiceProgramSpec.narrow (svc : ServiceProgramSpec program) {core : Core.Env}
    {cost : String → Option Nat}
    (hCore : ∀ sym vals w r, core sym vals w = some r → program.core sym vals w = some r)
    (hCost : ∀ sym ∈ serviceSymbols L.toolchain, cost sym = program.symbolCost sym) :
    ServiceProgramSpec (program.narrow core cost)
    where
  guarded :=
    let ⟨guard, gSpec⟩ := svc.guarded
    ⟨guard, gSpec.callsSpec, fun sym vals w r h =>
      gSpec.coreGuard sym vals w r (hCore sym vals w r h)⟩
  syscalls := svc.syscalls
  noC := svc.noC
  stackRoom := svc.stackRoom
  stackLe := svc.stackLe
  noSized := svc.noSized
  realises hEn sym hmem addr calls haddr := by
    change
      L.RealisesWithin program.env program.code addr (program.symbolStack sym + program.stackPad)
        false (cost sym) _
    rw [hCost sym hmem]
    exact svc.realises hEn sym hmem addr calls haddr

/-- Shifting a placement's `symbolStack` by `program.stackPad` preserves `FlatCompiled` because
relocation patching depends only on `codeBase` and `symbolAddr`. -/
private theorem FlatCompiled.padded (proved : L.Facts) {flatFn : Flat.Fn}
    {allocated : Lin.Fn (Lin.Loc L.Reg)} {addr : Nat}
    (comp : FlatCompiled flatFn allocated program.env (program.placementAt addr)) :
    FlatCompiled flatFn allocated program.env (program.paddedPlacementAt addr)
    where
  backend := comp.backend
  emitted := by
    obtain ⟨em⟩ := emittedCode_of comp
    refine ⟨em.instrs, em.asm, em.bytes, em.selected, em.assembled, em.aligned, ?_, em.placed⟩
    rw [proved.patch_eq em.instrs em.asm (program.paddedPlacementAt addr) em.assembled]
    change Backend.patchedBytes (program.placementAt addr) em.asm = some em.bytes
    rw [← proved.patch_eq em.instrs em.asm (program.placementAt addr) em.assembled]
    exact em.patched

end

/-- Every call in `program.calls` appends to `world`. -/
private theorem ProgramCode.calls_appends {L : LinkTarget} (proved : L.Facts)
    (program : ProgramCode L) :
    ∀ sym w args mem out, program.calls sym w args mem = some out → w <+: out.world := by
  intro sym w args mem out hc
  cases hcm : program.cMeaning sym with
  | none =>
    unfold ProgramCode.calls at hc
    rw [hcm] at hc
    rw [ProgramCode.cast_eq_iff program.hbits
        ⟨canonicalCalls L.width program.core program.sigs sym, w, args, mem, out⟩] at hc
    have hap :=
      canonicalCalls_appends ⟨program.core, program.sigs, sym, w, castWords program.hbits args, mem⟩
        hc
    simpa only [cast_outcome_world] using hap
  | some meaning =>
    unfold ProgramCode.calls at hc
    rw [hcm] at hc
    obtain ⟨addr, _, hcc⟩ := program.cMeaning_some hcm
    exact proved.cCall_appends program.env addr meaning hcc w args mem out hc

/-- Every call in `program.serviceCalls` appends to `world` under `ServiceCallsSpec`. -/
private theorem ProgramCode.serviceCalls_appends {L : LinkTarget} (proved : L.Facts)
    {program : ProgramCode L} {guard : World → World → Prop} (spec : ServiceCallsSpec L guard) :
    ∀ sym w args mem out,
      L.serviceCalls (L.oracle program.env) program.calls sym w args mem = some out →
        w <+: out.world := by
  intro sym w args mem out hc
  by_cases hSvc : sym ∈ serviceSymbols L.toolchain
  · exact (spec.appends_regions _ _ sym w args mem out hSvc hc).1
  · rw [spec.nonService _ _ _ hSvc] at hc
    exact program.calls_appends proved sym w args mem out hc

/-- Folding `max` over pointwise padded upper bounds is bounded by the folded base plus `pad`. -/
private theorem foldr_max_map_pad {α : Type} (f g : α → Nat) (pad : Nat) :
    ∀ xs : List α, (∀ x, f x ≤ g x + pad) → (xs.map f).foldr max 0 ≤ (xs.map g).foldr max 0 + pad
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    simp only [List.map_cons, List.foldr_cons]
    have hx := h x
    have hxs := foldr_max_map_pad f g pad xs h
    omega

/-- Adding a constant `pad` to every callee's stack increases `L.stackNeed` by at most `pad`. -/
private theorem stackNeed_padded_le {L : LinkTarget} (program : ProgramCode L) (addr : Nat)
    (fn : Lin.Fn (Lin.Loc L.Reg)) :
    L.stackNeed (program.paddedPlacementAt addr) fn ≤
      L.stackNeed (program.placementAt addr) fn + program.stackPad := by
  simp only [Backend.SelTarget.stackNeed]
  refine Nat.le_trans (Nat.add_le_add_left ?_ _) (Nat.le_of_eq (Nat.add_assoc _ _ _).symm)
  exact foldr_max_map_pad _ _ program.stackPad fn.code fun instr => by cases instr <;> simp

/-- The machine-level call environment of `program`, overlaying `L.serviceCalls` onto
`program.calls`. -/
private def ProgramCode.serviceCalls {L : LinkTarget} (program : ProgramCode L) :
    CallEnv L.wordBits :=
  L.serviceCalls (L.oracle program.env) program.calls

/-- What the build gives for one function of a program: its source and its form after the
inliner, `lower`, the backend and selection, where its code is placed, and the facts about it that
`Inline.Statement`, `Lower.Statement` and the cost claim assume, stated against the program's
placement and meanings. This is a mix: the first nine fields are data, the rest proofs. -/
public structure FnBuild {L : LinkTarget} (program : ProgramCode L) where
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
  inlinableChecked : ∀ g ∈ Inline.callees inlinable src, ∃ calls, Inline.checked L.width calls g
  /-- it passes the checks as its module defines it -/
  fnChecked : Inline.checked L.width callable src
  /-- `lower` accepted it -/
  lowered : Lower.lowerFn L.width core = .ok flatFn
  /-- the stages after `lower` accepted it and its bytes are placed -/
  compiled : FlatCompiled flatFn allocated program.env (program.placementAt addr)
  /-- its data block is aligned in its frame -/
  dataAligned :
    ∀ sp : BitVec L.wordBits,
      (sp.toNat + L.retBytes) % 16 = 0 →
        L.dataAddrAt (L.frameOf allocated) sp % flatFn.dataAlign = 0
  /-- its data block fits the frame's -/
  dataFits : flatFn.dataBytes ≤ (L.frameOf allocated).dataBytes
  /-- each call of a function is made at the callee's signature -/
  callSigs : ∀ sym sig, (sym, sig) ∈ callSites core.body → program.sigs sym = some sig
  /-- the stack its code needs is within its symbol's -/
  stack : L.stackNeed (program.placementAt addr) allocated ≤ program.symbolStack src.name
  /-- its declaration is computed from its code and the declarations before it -/
  declared :
    Driver.declare L.toolchain known
        { published := src, core, model := Driver.fnCostModel L.toolchain core, allocated } =
      .ok decl
  /-- its code is no longer than its cost model allows -/
  codeLength :
    Driver.checkCodeLength L.toolchain (Driver.fnCostModel L.toolchain core) core allocated = .ok ()
  /-- its symbol's cost, when it is a number, is at least its declaration's, which is then a
  number -/
  cost : ∀ n, program.symbolCost src.name = some n → ∃ b, decl.bound = some b ∧ b ≤ n
  /-- the symbols of the declarations before it have their declarations' costs -/
  knownCost : ∀ sym d, Core.Decl.find? known sym = some d → program.symbolCost sym = d.bound
  /-- its symbol's cost in the sizes of its arguments, when it has one, is at least its
  declaration's, which then has one -/
  sized :
    ∀ b,
      program.symbolSized src.name = some b →
        ∃ b', decl.sizeCost = some b' ∧ ∀ sizes, b'.eval sizes ≤ b.eval sizes
  /-- the symbols of the declarations before it have their declarations' costs in the sizes of
  their arguments -/
  knownSized : ∀ sym d, Core.Decl.find? known sym = some d → program.symbolSized sym = d.sizeCost
  /-- its code calls only the functions its term after the inliner calls, the C functions it
  names, and (when OS service calls are enabled) the OS service symbols of `L.toolchain` -/
  codeCalls :
    ∀ sym ∈ Backend.callSyms allocated.code,
      sym ∈ core.body.callees ∨
        sym ∈ (externSites core.body).map (·.1) ∨
        (program.servicesEnabled = true ∧ sym ∈ serviceSymbols L.toolchain)
  /-- no Millipede function called by its body after the inliner is an OS service symbol -/
  calleesNotService : ∀ sym ∈ core.body.callees, sym ∉ serviceSymbols L.toolchain

/-- The functions of the program a function's body calls, after and before the inliner and in the
bodies the inliner substituted, whose declarations its theorem assumes realised. -/
@[expose]
public def FnBuild.sourceCalls {L : LinkTarget} {program : ProgramCode L} (fn : FnBuild program) :
    List String :=
  fn.core.body.callees ++
    (fn.src.body.callees ++ (Inline.callees fn.inlinable fn.src).flatMap (·.body.callees))

/-- The symbols a function calls, on the machine and in its body after and before the inliner. -/
@[expose]
public def FnBuild.calls {L : LinkTarget} {program : ProgramCode L} (fn : FnBuild program) :
    List String :=
  Backend.callSyms fn.allocated.code ++ fn.sourceCalls

/-- What the compile of a function's module and the link give one function beyond its build: its
symbol means its body, each C function it calls is one of the program's, after the inliner it
passes the checks, and the machine's model of each system call it makes agrees with Core's. This is
proof-only evidence, which `UnitBuild.fnFacts` proves. -/
public structure FnFacts {L : LinkTarget} (program : ProgramCode L) (fn : FnBuild program) :
    Prop where
  /-- its symbol's meaning is its body's -/
  source : program.core fn.src.name = fn.src.meaning program.coreCtx
  /-- each C function it calls is one of the program's -/
  externs : ∀ sym sig, (sym, sig) ∈ externSites fn.core.body → program.CFn sym sig
  /-- it passes the checks after the inliner -/
  checked :
    Check.fn L.width (callSites fn.core.body) fn.core = .ok () ∧ Borrow.fn L.width fn.core = .ok ()
  /-- the model of each system call it makes agrees with Core's -/
  syscalls :
    ∀ number sig,
      (number, sig) ∈ syscallSites fn.core.body →
        SyscallAgrees L.width (L.syscalls program.env) number sig
  /-- OS service-call realisation in `program` -/
  services : ServiceProgramSpec program

/-! ## One function -/

namespace FnBuild

variable {L : LinkTarget} {program : ProgramCode L}

/-- The symbols a function's code lists as called at a signature whose result goes through a
hidden pointer are those its body after the inliner calls at such a signature. -/
theorem hiddenCalls_eq (fn : FnBuild program) :
    fn.allocated.hiddenCalls = Lower.hiddenCalls L.width fn.core.body := by
  obtain ⟨servicedFn, hServ, hRun⟩ := fn.compiled.backend_split
  exact
    (runFn_hidden ⟨L.kit.conv, servicedFn, fn.allocated, L.wordBits⟩ hRun).2.trans
      ((serviceLowerFn_hiddenCalls hServ).trans (lowerFn_hidden fn.lowered).2)

/-- A symbol is listed as called at a signature whose result goes through a hidden pointer when
the body calls it, as a function or as a C function, at such a signature. -/
public theorem mem_hiddenCalls {body : Core.Exp} {sym : String} {width : Core.Width} :
    (Lower.hiddenCalls width body).contains sym = true ↔
      (∃ sig, (sym, sig) ∈ callSites body ∧ Lower.Convention.hiddenOf width sig = true) ∨
        ∃ sig, (sym, sig) ∈ externSites body ∧ Lower.Convention.hiddenOf width sig = true := by
  simp [Lower.hiddenCalls, List.mem_map, List.mem_filter]

/-- A symbol that a function's body calls only as a function of the program, which declares its
signature, is listed as called at a signature whose result goes through a hidden pointer exactly
when its declared result does. -/
theorem hiddenCalls_declared (fn : FnBuild program) {sym : String} {sig : Core.Sig}
    (called : (sym, sig) ∈ callSites fn.core.body)
    (notC : ∀ sig', (sym, sig') ∉ externSites fn.core.body) :
    fn.allocated.hiddenCalls.contains sym = program.hiddenResult sym := by
  rw [fn.hiddenCalls_eq, ProgramCode.hiddenResult, fn.callSigs sym sig called, Option.any_some]
  refine Bool.eq_iff_iff.mpr ⟨fun h => ?_, fun h => mem_hiddenCalls.mpr (.inl ⟨sig, called, h⟩)⟩
  rcases mem_hiddenCalls.mp h with ⟨sig', site, hidden⟩ | ⟨sig', site, -⟩
  · rwa [Option.some.inj ((fn.callSigs sym sig' site).symm.trans (fn.callSigs sym sig called))] at
      hidden
  · exact absurd site (notC sig')

/-- A symbol cannot both realise a Millipede declaration and be a C function. -/
private theorem not_realises_of_c {program : ProgramCode L} {sym : String} {sig : Core.Sig}
    (realised : program.Realises sym) (cFn : program.CFn sym sig) : False := by
  obtain ⟨_, isC⟩ := cFn.entry
  obtain ⟨addr, placed, entry⟩ := program.cMeaning_some isC
  rw [realised.noC addr placed] at entry
  cases entry

/-- Inputs for proving a property `P` of a callee's call outcome by case-splitting on Millipede
versus C callees. This is data and proof-only evidence bundled together. -/
private structure CalleeOutcomeCtx (program : ProgramCode L)
    (P : CallOutcome L.wordBits → Prop) where
  /-- narrowed Core environment -/
  core : Core.Env
  /-- narrowed symbol costs -/
  cost : String → Option Nat
  /-- called symbol -/
  sym : String
  /-- world at entry -/
  world : World
  /-- argument words -/
  args : List (BitVec L.wordBits)
  /-- memory at entry -/
  mem : Memory
  /-- returned outcome -/
  outcome : CallOutcome L.wordBits
  /-- `sym` is a Millipede or C callee -/
  callee : (program.narrow core cost).Callee sym
  /-- `calls` produces `outcome` -/
  called : (program.narrow core cost).calls sym world args mem = some outcome
  /-- property holds for canonical Millipede outcomes -/
  ofCanon :
    ∀ {out : CallOutcome L.width.bits},
      canonicalCalls L.width (program.narrow core cost).core program.sigs sym world
            (program.hbits.symm ▸ args) mem =
          some out →
        P (program.hbits ▸ out)
  /-- property holds for C call outcomes -/
  ofC :
    ∀ {addr meaning},
      L.cCall program.env addr = some meaning → meaning world args mem = some outcome → P outcome

/-- A property proved separately for canonical Millipede outcomes and C call outcomes holds of
every callee call outcome. -/
private theorem callee_outcome_prop {P : CallOutcome L.wordBits → Prop}
    (ctx : CalleeOutcomeCtx program P) : P ctx.outcome := by
  rcases ctx.callee with realised | ⟨_, cFn⟩
  · have h := ctx.called
    rw [(program.narrow ctx.core ctx.cost).calls_of_noC realised.noC] at h
    rw [ProgramCode.cast_eq_iff program.hbits
        ⟨canonicalCalls L.width (program.narrow ctx.core ctx.cost).core program.sigs ctx.sym,
          ctx.world, ctx.args, ctx.mem, ctx.outcome⟩] at h
    have hp := ctx.ofCanon h
    rwa [cast_symm_cast] at hp
  · obtain ⟨_, isC⟩ := cFn.entry
    obtain ⟨_, _, entry⟩ := program.cMeaning_some isC
    have hCalled := ctx.called
    rw [(program.narrow ctx.core ctx.cost).calls_of_cMeaning isC] at hCalled
    exact ctx.ofC entry hCalled

/-- Shared context for reasoning about a function's callees in a narrowed program. This is data
and proof-only evidence bundled together. -/
private structure NarrowFnCtx (program : ProgramCode L) where
  /-- the function build -/
  fn : FnBuild program
  /-- narrowed Core environment -/
  core : Core.Env
  /-- narrowed symbol costs -/
  cost : String → Option Nat
  /-- facts about `fn` -/
  facts : FnFacts program fn
  /-- every source callee realises its declaration in the narrowed program -/
  sources : ∀ sym ∈ fn.sourceCalls, (program.narrow core cost).Realises sym
  /-- narrowed Core environment refines `program.core` -/
  coreSub : ∀ sym vals w r, core sym vals w = some r → program.core sym vals w = some r
  /-- `cost` agrees with `program.symbolCost` on every OS service symbol -/
  svcCost : ∀ sym ∈ serviceSymbols L.toolchain, cost sym = program.symbolCost sym

/-- An external C function symbol of `fn` is not an OS service symbol. -/
private theorem extern_not_service (ctx : NarrowFnCtx program) {sym : String} {sig : Core.Sig}
    (site : (sym, sig) ∈ externSites ctx.fn.core.body) : sym ∉ serviceSymbols L.toolchain := by
  intro hSvc
  obtain ⟨_, isC⟩ := (ctx.facts.externs sym sig site).entry
  obtain ⟨addr, placed, hc⟩ := program.cMeaning_some isC
  rw [ctx.facts.services.noC sym hSvc addr placed] at hc
  cases hc

/-- An external C call symbol appears in `fn.allocated.hiddenCalls` if and only if the target marks
its address as hidden-result. -/
private theorem hiddenAt_of_extern (proved : L.Facts) (ctx : NarrowFnCtx program) {sym : String}
    {addr : Nat}
    (hSite :
      sym ∈ Backend.callSyms ctx.fn.allocated.code ∧
        program.symbolAddr sym = some addr ∧ (L.cCall program.env addr).isSome = true) :
    ctx.fn.allocated.hiddenCalls.contains sym = true ↔ L.cHiddenAt program.env addr = true := by
  have member := hSite.1
  have found := hSite.2.1
  have isC := hSite.2.2
  have notCalled : ∀ sig, (sym, sig) ∉ callSites ctx.fn.core.body := fun sig site => by
    rw [(ctx.sources sym (List.mem_append_left _ (Driver.mem_callees_of_callSites site))).noC addr
        found] at isC
    cases isC
  rw [ctx.fn.hiddenCalls_eq, mem_hiddenCalls]
  refine ⟨?_, fun hidden => ?_⟩
  · rintro (⟨_, site, -⟩ | ⟨sig, site, hidden⟩)
    · exact absurd site (notCalled _)
    · rw [proved.cHidden_made program.env addr sym sig
          ((ctx.facts.externs sym sig site).made addr found)]
      exact hidden
  · rcases ctx.fn.codeCalls sym member with called | extern | hSvc
    · exact absurd (Driver.exists_callSites_of_callees called).choose_spec (notCalled _)
    · obtain ⟨pair, site, eq⟩ := List.mem_map.mp extern
      rcases pair with ⟨sym', sig⟩
      dsimp only at eq
      subst eq
      refine .inr ⟨sig, site, ?_⟩
      rw [←
        proved.cHidden_made program.env addr sym' sig
          ((ctx.facts.externs sym' sig site).made addr found)]
      exact hidden
    · rw [ctx.facts.services.noC sym hSvc.2 addr found] at isC
      cases isC

/-- No OS service symbol appears in `ctx.fn.allocated.hiddenCalls`. -/
private theorem service_not_hidden (ctx : NarrowFnCtx program) {sym : String}
    (hSvc : sym ∈ serviceSymbols L.toolchain) :
    ctx.fn.allocated.hiddenCalls.contains sym = false := by
  cases h : ctx.fn.allocated.hiddenCalls.contains sym with
  | false => rfl
  | true =>
    rw [ctx.fn.hiddenCalls_eq, mem_hiddenCalls] at h
    rcases h with ⟨_, site, -⟩ | ⟨sig, site, -⟩
    · exact absurd hSvc (ctx.fn.calleesNotService sym (Driver.mem_callees_of_callSites site))
    · exact absurd hSvc (extern_not_service ctx site)

/-- Every non-service symbol called by `ctx.fn.allocated.code` is a Millipede or C callee. -/
private theorem callee_of_nonService (ctx : NarrowFnCtx program) {sym : String}
    (member : sym ∈ Backend.callSyms ctx.fn.allocated.code)
    (notSvc : sym ∉ serviceSymbols L.toolchain) :
    (program.narrow ctx.core ctx.cost).Callee sym := by
  rcases ctx.fn.codeCalls sym member with called | extern | hSvc
  · exact .inl (ctx.sources sym (List.mem_append_left _ called))
  · obtain ⟨pair, site, eq⟩ := List.mem_map.mp extern
    rcases pair with ⟨sym', sig⟩
    dsimp only at eq
    subst eq
    exact .inr ⟨sig, (ctx.facts.externs sym' sig site).narrow ctx.core ctx.cost⟩
  · exact absurd hSvc.2 notSvc

/-- Non-C callees of `ctx.fn`, both Millipede functions and OS service stubs, realise
`(program.narrow ctx.core ctx.cost).serviceCalls` within `ctx.cost`. -/
private theorem calleesWithin_realise (ctx : NarrowFnCtx program) {sym : String}
    (member : sym ∈ Backend.callSyms ctx.fn.allocated.code) {addr : Nat}
    (found : program.symbolAddr sym = some addr) (notC : L.cCall program.env addr = none) :
    L.RealisesWithin program.env (program.paddedPlacementAt ctx.fn.addr).code addr
      ((program.paddedPlacementAt ctx.fn.addr).symbolStack sym)
      (ctx.fn.allocated.hiddenCalls.contains sym) (ctx.cost sym) fun _ _ world args mem outcome =>
      (program.narrow ctx.core ctx.cost).serviceCalls sym world args mem = some outcome := by
  obtain ⟨_, gSpec⟩ := ctx.facts.services.guarded
  have svcNarrow := ctx.facts.services.narrow ctx.coreSub ctx.svcCost
  rcases ctx.fn.codeCalls sym member with called | extern | ⟨hEn, hSvc⟩
  · obtain ⟨sig, site⟩ := Driver.exists_callSites_of_callees called
    have notSvc := ctx.fn.calleesNotService sym called
    have realised := ctx.sources sym (List.mem_append_left _ called)
    rw [ctx.fn.hiddenCalls_declared site fun sig' ext =>
        not_realises_of_c realised ((ctx.facts.externs sym sig' ext).narrow ctx.core ctx.cost)]
    have hCode := realised.code addr found
    have hNonSvc :=
      gSpec.callsSpec.nonService (L.oracle program.env) (program.narrow ctx.core ctx.cost).calls sym
        notSvc
    simp only [ProgramCode.serviceCalls, hNonSvc]
    exact hCode
  · obtain ⟨pair, site, eq⟩ := List.mem_map.mp extern
    rcases pair with ⟨sym', sig⟩
    dsimp only at eq
    subst eq
    obtain ⟨_, isC⟩ := (ctx.facts.externs sym' sig site).entry
    obtain ⟨addr', found', entry⟩ := program.cMeaning_some isC
    rw [Option.some.inj (found'.symm.trans found), notC] at entry
    cases entry
  · rw [service_not_hidden ctx hSvc]
    exact svcNarrow.realises hEn sym hSvc addr (program.narrow ctx.core ctx.cost).calls found

/-- The code of the symbols a function's code calls realises the machine-level call environment of
the program, as `SelectCorrect` asks, each within its symbol's cost, when each Millipede callee
realises its declaration, its C functions are the program's, and OS service stubs satisfy
`ServiceProgramSpec`. -/
private theorem calleesWithin (proved : L.Facts) (ctx : NarrowFnCtx program) :
    L.CalleesWithin program.env (program.paddedPlacementAt ctx.fn.addr)
      (program.narrow ctx.core ctx.cost).serviceCalls ctx.cost
      (Backend.callSyms ctx.fn.allocated.code) ctx.fn.allocated.hiddenCalls := by
  obtain ⟨_, gSpec⟩ := ctx.facts.services.guarded
  refine
    { hiddenAt := fun _ sym member addr found isC =>
        hiddenAt_of_extern proved ctx ⟨member, found, isC⟩
      realise := fun sym member addr found notC => calleesWithin_realise ctx member found notC
      realiseC := fun sym member addr meaning found isC _ world args mem called => ?_
      appends := fun sym member world args mem out called => ?_
      keepsRegions := fun sym member world args mem out called => ?_
      stackRoom := fun sym member addr _c _s _r _w found _in => ?_ }
  · by_cases hSvc : sym ∈ serviceSymbols L.toolchain
    · rw [ctx.facts.services.noC sym hSvc addr found] at isC
      cases isC
    · rcases callee_of_nonService ctx member hSvc with realised | _
      · rw [realised.noC addr found] at isC
        cases isC
      · rw [ProgramCode.serviceCalls, gSpec.callsSpec.nonService _ _ _ hSvc] at called
        have hc : (program.narrow ctx.core ctx.cost).cMeaning sym = some meaning := by
          rw [ProgramCode.cMeaning, show program.symbolAddr sym = some addr from found,
            Option.bind_some, isC]
        rw [(program.narrow ctx.core ctx.cost).calls_of_cMeaning hc] at called
        exact called
  · by_cases hSvc : sym ∈ serviceSymbols L.toolchain
    · exact (gSpec.callsSpec.appends_regions _ _ sym world args mem out hSvc called).1
    · rw [ProgramCode.serviceCalls, gSpec.callsSpec.nonService _ _ _ hSvc] at called
      exact
        callee_outcome_prop (P := fun o => world <+: o.world)
          ⟨ctx.core, ctx.cost, sym, world, args, mem, out, callee_of_nonService ctx member hSvc,
            called, fun h => by
            rw [cast_outcome_world]
            exact
              canonicalCalls_appends
                ⟨ctx.core, program.sigs, sym, world, castWords program.hbits args, mem⟩ h,
            fun {addr meaning} entry hc =>
            proved.cCall_appends program.env addr meaning entry world args mem out hc⟩
  · by_cases hSvc : sym ∈ serviceSymbols L.toolchain
    · exact (gSpec.callsSpec.appends_regions _ _ sym world args mem out hSvc called).2
    · rw [ProgramCode.serviceCalls, gSpec.callsSpec.nonService _ _ _ hSvc] at called
      exact
        callee_outcome_prop (P := fun o => o.mem.regions = mem.regions)
          ⟨ctx.core, ctx.cost, sym, world, args, mem, out, callee_of_nonService ctx member hSvc,
            called, fun h => by
            rw [cast_outcome_mem]
            exact
              canonicalCalls_keepsRegions
                ⟨ctx.core, program.sigs, sym, world, castWords program.hbits args, mem⟩ h,
            fun {addr meaning} entry hc =>
            proved.cCall_keepsRegions program.env addr meaning entry world args mem out hc⟩
  · by_cases hSvc : sym ∈ serviceSymbols L.toolchain
    · exact Nat.le_trans (ctx.facts.services.stackRoom sym hSvc) (Nat.le_add_right _ _)
    · exact
        Nat.le_trans
          ((callee_of_nonService ctx member hSvc).elim (·.stackRoom addr found) fun ⟨_, cFn⟩ =>
            cFn.stackRoom)
          (Nat.le_add_right _ _)

/-- A symbol a function's body calls after the inliner is among the functions its body calls. -/
theorem mem_sourceCalls_of_callSites (fn : FnBuild program) {sym : String} {sig : Core.Sig}
    (member : (sym, sig) ∈ callSites fn.core.body) : sym ∈ fn.sourceCalls :=
  List.mem_append_left _ (Driver.mem_callees_of_callSites member)

/-- A built function whose source callees realise their declarations satisfies `CoreCompiled`. -/
private theorem coreCompiled (proved : L.Facts) (ctx : NarrowFnCtx program) :
    CoreCompiled program.hbits (program.narrow ctx.core ctx.cost).coreCtx ctx.fn.core ctx.fn.flatFn
      ctx.fn.allocated program.env (program.paddedPlacementAt ctx.fn.addr)
      (program.narrow ctx.core ctx.cost).serviceCalls :=
  { lowered := ctx.fn.lowered
    compiled := ctx.fn.compiled.padded proved
    premises := fun sp aligned room noWrap =>
      { sameWidth := rfl
        sameOracle := rfl
        placed :=
          ⟨ctx.fn.dataAligned sp aligned, fun a above below =>
            dataBlock_in_callStack
              ⟨L.frameOf ctx.fn.allocated, sp,
                L.stackNeed (program.paddedPlacementAt ctx.fn.addr) ctx.fn.allocated,
                stackBytes_le_stackNeed L _ ctx.fn.allocated, room⟩
              above
              (by
                dsimp only
                have := ctx.fn.dataFits
                omega),
            by
            have hBelow :=
              dataBlock_below
                ⟨L.frameOf ctx.fn.allocated, sp,
                  L.stackNeed (program.paddedPlacementAt ctx.fn.addr) ctx.fn.allocated,
                  stackBytes_le_stackNeed L _ ctx.fn.allocated, room⟩
                noWrap
            dsimp only at hBelow
            have := ctx.fn.dataFits
            rw [program.hbits]
            omega⟩
        callees := fun sym sig member =>
          have callee := ctx.sources sym (ctx.fn.mem_sourceCalls_of_callSites member)
          have notSvc := ctx.fn.calleesNotService sym (Driver.mem_callees_of_callSites member)
          (canonical_realises
                ⟨(program.narrow ctx.core ctx.cost).core, program.sigs, sym,
                  ctx.fn.callSigs sym sig member,
                  (callee.typed sig (ctx.fn.callSigs sym sig member)).representable L.width⟩
                callee.appends _).flat
            fun world args mem out called => by
            obtain ⟨_, gSpec⟩ := ctx.facts.services.guarded
            dsimp only
            rw [ProgramCode.cast_call_app program.hbits
                ⟨(program.narrow ctx.core ctx.cost).serviceCalls, sym, world, args, mem, out⟩]
            dsimp only [ProgramCode.serviceCalls]
            rw [gSpec.callsSpec.nonService _ _ _ notSvc,
              (program.narrow ctx.core ctx.cost).calls_of_noC callee.noC]
            exact
              ProgramCode.cast_canon_app program.hbits
                ⟨(program.narrow ctx.core ctx.cost).core, program.sigs, sym, world, args, mem, out⟩
                called
        externs := fun sym sig member =>
          let ⟨meaning, isC⟩ := (ctx.facts.externs sym sig member).entry
          have notSvc := extern_not_service ctx member
          fun conv convOk vals world r words mem fits repr free' called =>
            let ⟨out, hRan, rep⟩ :=
            (ctx.facts.externs sym sig member).agrees meaning isC _ conv convOk vals world r words
              mem fits repr free' called
            let ⟨raw, ran, eq⟩ := hRan
            ⟨out,
            ⟨raw, by
              obtain ⟨_, gSpec⟩ := ctx.facts.services.guarded
              dsimp only
              rw [ProgramCode.cast_call_app program.hbits
                  ⟨(program.narrow ctx.core ctx.cost).serviceCalls, sym, world, words, mem, raw⟩]
              dsimp only [ProgramCode.serviceCalls]
              rw [gSpec.callsSpec.nonService _ _ _ notSvc,
                (program.narrow ctx.core ctx.cost).calls_of_cMeaning isC]
              exact ran, eq⟩,
            rep⟩
        syscalls := ctx.facts.syscalls
        checked := ctx.facts.checked
        calleesRefFree := fun sym member =>
          (ctx.sources sym (List.mem_append_left _ member)).refFree } }

/-- Code that realises a Core meaning within a cost realises it within any larger one. -/
public theorem RealisesCoreAt.mono_cost {site : CoreSite L}
    {cost cost' : List Core.Val → Option Nat} {meaning : Core.FnMeaning}
    (cheaper : ∀ vals b', cost' vals = some b' → ∃ b, cost vals = some b ∧ b ≤ b')
    (realises : RealisesCoreAt site cost meaning) : RealisesCoreAt site cost' meaning :=
  realises.narrow fun vals _ _ _ called => ⟨called, cheaper vals⟩

/-- The callees a function charges in the sizes its calls pass, `Driver.sizedCharge`, each
narrowed to the static bounds of its calls. -/
@[expose]
public def narrowing (fn : FnBuild program) : String → Option (List (List (Option Nat))) :=
  fun sym => (Driver.sizedCharge fn.known fn.core sym).map fun _ => fn.core.allowed sym

/-- The cost a function charges each symbol: `Driver.sizedCharge` when it is a number, and the
symbol's cost otherwise. -/
@[expose]
public def charges (fn : FnBuild program) : String → Option Nat := fun sym =>
  (Driver.sizedCharge fn.known fn.core sym).or (program.symbolCost sym)

/-- The program as a function sees it when it charges some callees in the sizes it passes them:
their meanings narrowed to its calls' static bounds, and its charges as their costs. -/
public abbrev charged (fn : FnBuild program) : ProgramCode L :=
  program.narrow (program.core.restrict fn.narrowing) fn.charges

/-- Proof-only evidence extracted from a successful `Driver.sizedCharge` lookup. -/
public structure SizedChargeFacts (known : List Core.Decl) (core : Core.Fn) (sym : String) (c : Nat)
    (callee : Core.Decl) (sized : Core.SizeLin) : Prop where
  /-- the callee declaration found in `known` -/
  found : Core.Decl.find? known sym = some callee
  /-- the callee declares size cost `sized` -/
  isSized : callee.sizeCost = some sized
  /-- `c` is strictly below the constant cost bound -/
  ltConst : c < callee.cost.const
  /-- every call site's argument bounds evaluate to at most `c` -/
  within : ∀ bounds ∈ core.allowed sym, ∃ m, sized.evalWithin bounds = some m ∧ m ≤ c

/-- What a charge in the sizes of the arguments is: the most a callee's cost in them gives at the
bounds of each of the function's calls of it, less than its declared cost. -/
public theorem _root_.Millipede.Driver.sizedCharge_some {known : List Core.Decl} {core : Core.Fn}
    {sym : String} {c : Nat} (charged : Driver.sizedCharge known core sym = some c) :
    ∃ callee sized, SizedChargeFacts known core sym c callee sized := by
  unfold Driver.sizedCharge at charged
  simp only [bind, Option.bind] at charged
  split at charged
  · cases charged
  rename_i callee found
  dsimp only at charged
  split at charged
  · cases charged
  rename_i sized isSized
  dsimp only at charged
  split at charged
  · cases charged
  rename_i each eachOk
  dsimp only at charged
  split at charged
  · rename_i less
    cases charged
    refine ⟨callee, sized, found, isSized, less, fun bounds member => ?_⟩
    obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem member
    obtain ⟨len, at'⟩ := mapM_some_iff.mp eachOk
    have ltEach : i < each.length := by
      rw [← len]
      exact lt
    exact
      ⟨each[i]'ltEach, at' i lt ltEach, Backend.SelTarget.le_foldr_max (List.getElem_mem ltEach)⟩
  · cases charged

/-- A symbol that realises its declaration realises it as a function that charges it sees it. -/
theorem realises_charged (fn : FnBuild program) {sym : String} (realised : program.Realises sym) :
    fn.charged.Realises sym := by
  refine realised.narrow (fun vals world r called => ?_) fun addr found => ?_
  · cases narrowed : fn.narrowing sym <;> rw [Core.Env.restrict, narrowed] at called
    · exact called
    · exact (Core.FnMeaning.restrict_some called).1
  · cases charge : Driver.sizedCharge fn.known fn.core sym with
    | none =>
      rw [show fn.charges sym = program.symbolCost sym by simp [charges, charge]]
      exact
        (realised.codeCanonical found).mono fun sp mem world args linMem outcome =>
          canonicalCalls_mono
            ⟨program.core.restrict fn.narrowing, program.sigs, sym, world,
              castWords program.hbits args, linMem⟩
            fun vals world r h => by
            dsimp only at h
            rw [Core.Env.restrict, narrowing, charge] at h
            exact h
    | some c =>
      rw [show fn.charges sym = some c by simp [charges, charge]]
      obtain ⟨callee, sized, hcharge⟩ := Driver.sizedCharge_some charge
      exact
        (realised.sized sized (by rw [fn.knownSized sym callee hcharge.found, hcharge.isSized]) addr
              found (fn.core.allowed sym) c hcharge.within).mono
          fun sp mem world args linMem outcome =>
          canonicalCalls_mono
            ⟨program.core.restrict fn.narrowing, program.sigs, sym, world,
              castWords program.hbits args, linMem⟩
            fun vals world r h => by
            dsimp only at h
            rw [Core.Env.restrict, narrowing, charge] at h
            exact h

/-- Proof obligations about a function build and the callees it calls in `program`. This is
proof-only evidence. -/
public structure FnEnv (program : ProgramCode L) (fn : FnBuild program) : Prop where
  /-- the function's own compilation and typing facts -/
  facts : FnFacts program fn
  /-- every source callee of `fn` realises its specification in `program` -/
  callees : ∀ sym ∈ fn.sourceCalls, program.Realises sym

/-- Evidence that `fn`'s compiled code length and call-cost bounds stay within `bound`. This is a
mix of data and proof-only evidence. -/
public structure CoreWithinBound (program : ProgramCode L) (fn : FnBuild program)
    (bound : List Core.Val → Nat) where
  /-- static instruction-length bound reported by `codeLength` -/
  length : Nat
  /-- call-cost bound reported by `Lin.callBound` -/
  calls : Lin.CallBound
  /-- the toolchain's `codeLength` check succeeds with `length` -/
  lengthOk : L.toolchain.codeLength fn.allocated = .ok length
  /-- every called symbol in the allocated code has a constant cost bound in `fn.known` -/
  found :
    ∀ sym ∈ Backend.callSyms fn.allocated.code,
      ∃ callee, Core.Decl.find? fn.known sym = some callee ∧ callee.bound = some callee.cost.const
  /-- `Lin.callBound` succeeds against `Driver.chargedCost` -/
  callsOk : Lin.callBound fn.allocated.code (Driver.chargedCost fn.known fn.core) = some calls
  /-- `machineBound` is at most `bound` at every argument list -/
  le :
    ∀ vals,
      machineBound (Lower.tickBoundAt L.width fn.core fn.flatFn vals)
          ((Lin.tickSpan fn.allocated.code).getD 0) length (L.kit.maxInstrLen fn.allocated) calls ≤
        bound vals

/-- On any OS service symbol, `fn.charges` agrees with `program.symbolCost` because service
symbols carry no sized cost bound. -/
private theorem service_charges_eq (fn : FnBuild program) (svc : ServiceProgramSpec program)
    {sym : String} (hSvc : sym ∈ serviceSymbols L.toolchain) :
    fn.charges sym = program.symbolCost sym := by
  have hNone : Driver.sizedCharge fn.known fn.core sym = none := by
    cases hf : Core.Decl.find? fn.known sym with
    | none => simp [Driver.sizedCharge, hf]
    | some
      d =>
      have hSized : d.sizeCost = none := (fn.knownSized sym d hf).symm.trans (svc.noSized sym hSvc)
      simp [Driver.sizedCharge, hf, hSized]
  simp [charges, hNone]

/-- The inlined body of a function preserves every result of its source meaning on reference-free
arguments. -/
private theorem inlined_meaning (fn : FnBuild program) (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.sourceCalls, program.Realises sym) :
    ∀ vals world r,
      (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
        program.core fn.src.name vals world = some r →
        fn.core.meaning program.coreCtx vals world = some r := by
  intro vals world r free called
  have srcCalled : fn.src.meaning program.coreCtx vals world = some r := by
    rw [← facts.source]
    exact called
  have hstmt :=
    Inline.statement program.coreCtx fn.callable fn.inlinable fn.src vals world r
      ⟨fn.envMeans, fn.inlinableChecked, fn.fnChecked, fun sym member =>
        (callees sym (List.mem_append_right _ (by simpa using member))).refFree⟩
      free srcCalled
  rw [← fn.inlined] at hstmt
  obtain ⟨r', eq, hr'⟩ := Option.map_eq_some_iff.mp hstmt
  cases r
  cases r'
  cases hr'
  exact eq

/-- Restricting a Core environment by `fn.narrowing` refines `program.core`. -/
private theorem restrict_core_sub (fn : FnBuild program) :
    ∀ sym vals w r,
      (program.core.restrict fn.narrowing) sym vals w = some r →
        program.core sym vals w = some r := by
  intro sym vals w r h
  cases hn : fn.narrowing sym <;> rw [Core.Env.restrict, hn] at h
  · exact h
  · exact (Core.FnMeaning.restrict_some h).1

/-- Each callee's charge in `fn.charges` is bounded by `Driver.chargedCost`. -/
private theorem charges_le_chargedCost (fn : FnBuild program) {bound : List Core.Val → Nat}
    (within : CoreWithinBound program fn bound) :
    ∀ sym ∈ Backend.callSyms fn.allocated.code,
      ∃ b, fn.charges sym = some b ∧ b ≤ Driver.chargedCost fn.known fn.core sym := by
  intro sym member
  obtain ⟨callee, isCallee, calleeBound⟩ := within.found sym member
  cases charge : Driver.sizedCharge fn.known fn.core sym with
  | none =>
    exact
      ⟨callee.cost.const, by
        rw [charges, charge, Option.none_or, fn.knownCost sym callee isCallee, calleeBound], by
        simp [Driver.chargedCost, charge, Driver.declaredCost, isCallee]⟩
  | some c => exact ⟨c, by simp [charges, charge], by simp [Driver.chargedCost, charge]⟩

/-- A function's code realises its source Core meaning within `bound` at each call's arguments,
when every callee its code calls has a declaration that bounds a call by a number and `bound` is
at least `machineBound` of the selected code's length, of the bound `Lin.callBound` finds for the
calls against the charges `Driver.chargedCost`, and of `Lower.tickBoundAt` at the arguments. -/
public theorem coreWithinBy (proved : L.Facts) (fn : FnBuild program) (env : FnEnv program fn)
    {bound : List Core.Val → Nat} (within : CoreWithinBound program fn bound) :
    RealisesCoreAt
      { env := program.env, code := (program.paddedPlacementAt fn.addr).code,
        addr := (program.paddedPlacementAt fn.addr).codeBase,
        need := L.stackNeed (program.paddedPlacementAt fn.addr) fn.allocated, sig := fn.core.sig,
        hbits := program.hbits }
      (fun vals => some (bound vals)) (program.core fn.src.name) := by
  obtain ⟨guard, gSpec⟩ := env.facts.services.guarded
  have callees' : ∀ sym ∈ fn.sourceCalls, fn.charged.Realises sym := fun sym m =>
    fn.realises_charged (env.callees sym m)
  obtain ⟨span, checked⟩ := Driver.checkCodeLength_span fn.codeLength
  have hLe := within.le
  simp only [checked, Option.getD_some] at hLe
  let narrowCtx : NarrowFnCtx program :=
    ⟨fn, _, _, env.facts, callees', fn.restrict_core_sub, fun _ hSvc =>
      service_charges_eq fn env.facts.services hSvc⟩
  have hComp := coreCompiled proved narrowCtx
  obtain ⟨em⟩ := emittedCode_of hComp.compiled
  obtain ⟨potential, bounded, entryIs⟩ := Lin.callBound_bounded within.callsOk
  refine
    core_realises_of_flat_guarded Lower.statement
      ⟨fn.charged.coreCtx, fn.core, fn.flatFn, fn.allocated, program.env,
        program.paddedPlacementAt fn.addr, fn.charged.serviceCalls, fun vals => some (bound vals),
        program.core fn.src.name, guard⟩
      ⟨hComp, fun vals world r free called =>
        Core.Fn.meaning_restrict ⟨program.coreCtx, fn.core, vals, world⟩
          (Core.Fn.sitesAgree program.coreCtx fn.core fn.narrowing fun sym allowed h => by
            obtain ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp h
            rw [← eq])
          (fun v m => isRef_of_refFree (free v m))
          (fn.inlined_meaning env.facts env.callees vals world r free called),
        fun vals world r called => gSpec.coreGuard fn.src.name vals world r called⟩
      fun vals entry sp retAddr args linMem hidden out fuel flatCost codeIn entryOk view defined hg
        ran costLe =>
      ?_
  have runs :=
    flat_allocated_runs_guarded proved
      ⟨program.env, fn.charged.serviceCalls, guard, fn.flatFn, fn.allocated, sp, L.mem entry,
        linMem, L.world entry, args, fuel, ⟨out, flatCost⟩,
        ProgramCode.serviceCalls_appends proved gSpec.callsSpec, env.facts.services.syscalls,
        gSpec.callsSpec.guardSub, by
        dsimp only [ProgramCode.serviceCalls]
        rw [env.facts.services.syscalls]
        exact gSpec.callsSpec.implements _ _, hg⟩
      hComp.compiled.backend ran
  obtain ⟨linSteps, linLe, linRun⟩ := tickBounded_of_span checked _ args _ (L.world entry) _ runs
  obtain ⟨steps, final, selFacts⟩ :=
    proved.selectWithin fn.allocated em.instrs em.asm program.env
      (program.paddedPlacementAt fn.addr) em.bytes fn.charged.serviceCalls fn.charges linSteps
      flatCost em.selected em.assembled em.aligned em.patched em.placed
      (calleesWithin proved narrowCtx) entry sp retAddr args linMem hidden out codeIn entryOk view
      defined ⟨fun _ _ => 0, ⟨out, flatCost⟩, linRun, runs.2, rfl, Nat.le_refl _⟩
  refine ⟨steps, final, ⟨selFacts.1, selFacts.2.1, selFacts.2.2.1, fun b hb => ?_⟩⟩
  cases hb
  have hSel :=
    selFacts.2.2.2 _ potential within.calls.perTick 0 (charges_le_chargedCost fn within) bounded
  rw [entryIs] at hSel
  exact
    Nat.le_trans
      (steps_le_machineBound
        ⟨steps, linSteps, flatCost, Lower.tickBoundAt L.width fn.core fn.flatFn vals, span,
          em.instrs.length, L.kit.maxInstrLen fn.allocated, within.calls, hSel, linLe, costLe⟩)
      (Nat.le_trans
        (machineBound_mono_length _ span (L.kit.maxInstrLen fn.allocated) within.calls
          (proved.codeLength_ge fn.allocated within.length em.instrs within.lengthOk em.selected))
        (hLe vals))

/-- **A function's code keeps its declared cost.** The code of a function realises its source
Core meaning within the instructions its declaration bounds a call by, when that bound is a
number, and within no bound otherwise. The declaration is at least `machineBound` of
`Lower.tickBound`, which is at least `Lower.tickBoundAt` at every call's arguments, so
`coreWithinBy` gives the bound. -/
theorem coreWithin (proved : L.Facts) (fn : FnBuild program) (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.sourceCalls, program.Realises sym) :
    RealisesCore
      { env := program.env, code := (program.paddedPlacementAt fn.addr).code,
        addr := (program.paddedPlacementAt fn.addr).codeBase,
        need := L.stackNeed (program.paddedPlacementAt fn.addr) fn.allocated, sig := fn.core.sig,
        hbits := program.hbits }
      (program.symbolCost fn.src.name) (program.core fn.src.name) := by
  cases symbolIs : program.symbolCost fn.src.name with
  | none =>
    obtain ⟨guard, gSpec⟩ := facts.services.guarded
    let narrowCtx : NarrowFnCtx program :=
      ⟨fn, program.core, program.symbolCost, facts, callees, fun _s _v _w _r h => h, fun _ _ => rfl⟩
    exact
      core_realises_guarded proved Lower.statement
        { core := (program.narrow narrowCtx.core narrowCtx.cost).coreCtx
          fn := fn.core
          flatFn := fn.flatFn
          allocated := fn.allocated
          env := program.env
          placement := program.paddedPlacementAt fn.addr
          calls := (program.narrow narrowCtx.core narrowCtx.cost).serviceCalls
          smaller := program.core fn.src.name
          guard := guard
          compiled := coreCompiled proved narrowCtx
          sub := fn.inlined_meaning facts callees
          guardHolds := fun vals w r h => gSpec.coreGuard fn.src.name vals w r h
          callsAppend := ProgramCode.serviceCalls_appends proved gSpec.callsSpec
          syscalls := facts.services.syscalls
          guardSub := gSpec.callsSpec.guardSub
          impl := by
            dsimp only [ProgramCode.serviceCalls]
            rw [facts.services.syscalls]
            exact gSpec.callsSpec.implements _ _
          callees := (calleesWithin proved narrowCtx).toRealise }
  | some n =>
    obtain ⟨bound, isBound, boundLe⟩ := fn.cost n symbolIs
    obtain ⟨length, flatFn, hEx⟩ := Driver.declare_bound ⟨fn.known, _, fn.decl, fn.declared⟩ isBound
    obtain ⟨calls, hbound⟩ := hEx
    obtain rfl : flatFn = fn.flatFn := Except.ok.inj (hbound.lowered.symm.trans fn.lowered)
    exact
      RealisesCoreAt.mono_cost (cost := fun _ => some bound)
        (fun _ b' h =>
          ⟨bound, rfl, by
            cases h
            exact boundLe⟩)
        (coreWithinBy proved fn ⟨facts, callees⟩
          ⟨length, calls, hbound.lengthOk, hbound.calleesBounded, hbound.callsOk, fun vals =>
            Nat.le_trans
              (machineBound_mono ((Lin.tickSpan fn.allocated.code).getD 0) length
                (L.kit.maxInstrLen fn.allocated) calls
                (Lower.tickBoundAt_le L.width fn.core fn.flatFn vals))
              hbound.leBound⟩)

/-- **A function's code keeps its cost in the sizes of its arguments.** When the declaration of a
function has a bound in the sizes of its arguments, its code realises its source Core meaning
within that bound at the sizes of each call's arguments, by `coreWithinBy` with
`Driver.declare_sized`. -/
public theorem coreWithinSized (proved : L.Facts) (fn : FnBuild program) (env : FnEnv program fn)
    {sized : Core.SizeLin} (isSized : fn.decl.sizeCost = some sized) :
    RealisesCoreAt
      { env := program.env, code := (program.paddedPlacementAt fn.addr).code,
        addr := (program.paddedPlacementAt fn.addr).codeBase,
        need := L.stackNeed (program.paddedPlacementAt fn.addr) fn.allocated, sig := fn.core.sig,
        hbits := program.hbits }
      (fun vals => some (sized.eval (vals.map Core.Val.size))) (program.core fn.src.name) := by
  obtain ⟨length, flatFn, hEx⟩ := Driver.declare_sized ⟨fn.known, _, fn.decl, fn.declared⟩ isSized
  obtain ⟨calls, hsized⟩ := hEx
  obtain rfl : flatFn = fn.flatFn := Except.ok.inj (hsized.lowered.symm.trans fn.lowered)
  exact
    coreWithinBy proved fn env
      ⟨length, calls, hsized.lengthOk, hsized.calleesBounded, hsized.callsOk, hsized.leSized⟩

/-- Inputs for converting a `RealisesCore` proof for `fn` into a `RealisesWithin` proof for its
canonical calls. This is data and proof-only evidence bundled together. -/
private structure CoreCanonicalCtx (program : ProgramCode L) where
  /-- the function build -/
  fn : FnBuild program
  /-- the Core meaning realised by `fn` -/
  core : Core.FnMeaning
  /-- optional step cost bound -/
  cost : Option Nat
  /-- placed address of `fn` -/
  addr : Nat
  /-- site hidden-result flag agrees with `fn.src.sig` -/
  kind :
    (program.site fn.addr fn.src.name).hiddenResult = Lower.Convention.hiddenOf L.width fn.src.sig
  /-- `core` returns representable results -/
  rep : MeaningRepresentable fn.src.sig core L.width
  /-- `fn`'s code realises `core` -/
  hcore :
    RealisesCore
      { env := program.env, code := (program.paddedPlacementAt fn.addr).code,
        addr := (program.paddedPlacementAt fn.addr).codeBase,
        need := L.stackNeed (program.paddedPlacementAt fn.addr) fn.allocated, sig := fn.src.sig,
        hbits := program.hbits }
      cost core
  /-- `fn.src.name` resolves to `addr` -/
  found : program.symbolAddr fn.src.name = some addr

/-- A `RealisesCore` proof for a built function yields a `RealisesWithin` proof for its canonical
calls. -/
private theorem realisesWithin_of_core (ctx : CoreCanonicalCtx program) :
    RealisesWithin (program.site ctx.addr ctx.fn.src.name) ctx.cost
      fun _ _ world args mem outcome =>
      canonicalCalls L.width (fun _ => ctx.core) program.sigs ctx.fn.src.name world
          (program.hbits.symm ▸ args) mem =
        some (program.hbits.symm ▸ outcome) := by
  have hAddr : ctx.fn.addr = ctx.addr := Option.some.inj (ctx.fn.placed.symm.trans ctx.found)
  rw [← hAddr]
  have hcanon :=
    realisesCore_canonical ⟨fun _ => ctx.core, program.sigs, ctx.fn.src.name, ctx.fn.sig, ctx.rep⟩
      ctx.hcore
  have hStack :
    L.stackNeed (program.paddedPlacementAt ctx.fn.addr) ctx.fn.allocated ≤
      program.symbolStack ctx.fn.src.name + program.stackPad :=
    Nat.le_trans (stackNeed_padded_le program ctx.fn.addr ctx.fn.allocated)
      (Nat.add_le_add_right ctx.fn.stack _)
  have hneed := Backend.SelTarget.RealisesWithin.mono_need _ hStack hcanon
  have kind := ctx.kind
  dsimp only [ProgramCode.site] at kind
  rw [RealisesWithin, ProgramCode.site, kind]
  exact hneed

/-- Context for proving the size-bounded canonical realisation field of `ProgramCode.Realises`.
This is data and proof-only evidence bundled together. -/
private structure SizedRealiseCtx (program : ProgramCode L) where
  /-- the function build -/
  fn : FnBuild program
  /-- facts about `fn` -/
  facts : FnFacts program fn
  /-- source callees realise their declarations -/
  callees : ∀ sym ∈ fn.sourceCalls, program.Realises sym
  /-- `fn`'s source meaning fits its signature -/
  typed : TypeSound.MeaningFits fn.src.sig (program.core fn.src.name) L.width
  /-- site hidden-result flag agrees with `fn.src.sig` -/
  kind :
    (program.site fn.addr fn.src.name).hiddenResult = Lower.Convention.hiddenOf L.width fn.src.sig

/-- A function with a declared size cost realises its size-restricted canonical meaning within the
evaluated bound. -/
private theorem realises_sized (proved : L.Facts) (ctx : SizedRealiseCtx program) :
    ∀ b,
      program.symbolSized ctx.fn.src.name = some b →
        ∀ addr,
          program.symbolAddr ctx.fn.src.name = some addr →
            ∀ (allowed : List (List (Option Nat))) (n : Nat),
              (∀ bounds ∈ allowed, ∃ m, b.evalWithin bounds = some m ∧ m ≤ n) →
                RealisesWithin (program.site addr ctx.fn.src.name) (some n)
                  fun _ _ world args mem outcome =>
                  canonicalCalls L.width (fun _ => (program.core ctx.fn.src.name).restrict allowed)
                      program.sigs ctx.fn.src.name world (program.hbits.symm ▸ args) mem =
                    some (program.hbits.symm ▸ outcome) := by
  intro b isSized addr found allowed n le
  have sameSig : ctx.fn.core.sig = ctx.fn.src.sig := by rw [ctx.fn.inlined]
  obtain ⟨own, isOwn, ownLe⟩ := ctx.fn.sized b isSized
  have hsized := ctx.fn.coreWithinSized proved ⟨ctx.facts, ctx.callees⟩ isOwn
  rw [sameSig] at hsized
  have narrowed :
    RealisesCore
      { env := program.env, code := (program.paddedPlacementAt ctx.fn.addr).code,
        addr := (program.paddedPlacementAt ctx.fn.addr).codeBase,
        need := L.stackNeed (program.paddedPlacementAt ctx.fn.addr) ctx.fn.allocated,
        sig := ctx.fn.src.sig, hbits := program.hbits }
      (some n) ((program.core ctx.fn.src.name).restrict allowed) := by
    refine hsized.narrow fun vals world r _ h => ?_
    obtain ⟨full, inside⟩ := Core.FnMeaning.restrict_some h
    refine ⟨full, fun b' isN => ?_⟩
    cases isN
    obtain ⟨bounds, member, fits⟩ := List.any_eq_true.mp inside
    obtain ⟨m, isM, mLe⟩ := le bounds member
    exact
      ⟨own.eval (vals.map Core.Val.size), rfl,
        Nat.le_trans (ownLe (vals.map Core.Val.size))
          (Nat.le_trans (Core.SizeLin.eval_le_evalWithin fits isM) mLe)⟩
  exact
    realisesWithin_of_core
      ⟨ctx.fn, (program.core ctx.fn.src.name).restrict allowed, some n, addr, ctx.kind,
        (ctx.typed.mono fun vals world r free h => (Core.FnMeaning.restrict_some h).1).representable
          L.width,
        narrowed, found⟩

/-- **One function realises its declaration** when the symbols it calls realise theirs.
`core_realises_guarded` gives code that realises the meaning of its body after the inliner, which gives
at least the results of its source meaning by `Inline.statement`; `realisesCore_canonical` turns
that into a realisation of its canonical meaning, and `coreWithin` bounds its instructions. Its
meaning gives back what fits its signature and no reference when passed none by `TypeSound.fn_fits`
and `TypeSound.fn_refFree`, and only appends events by `Core.Fn.meaning_world`, each from its
callees'. -/
public theorem realises (proved : L.Facts) (fn : FnBuild program) (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.sourceCalls, program.Realises sym) : program.Realises fn.src.name := by
  have sameSig : fn.core.sig = fn.src.sig := by rw [fn.inlined]
  have inlined := fn.inlined_meaning facts callees
  have premises :=
    TypeSound.FnPremises.mk (ctx := program.coreCtx) (f := fn.core) facts.checked.1 facts.checked.2
      (fun sym sig member =>
        (callees sym (fn.mem_sourceCalls_of_callSites member)).typed sig
          (fn.callSigs sym sig member))
      fun sym member => (callees sym (List.mem_append_left _ member)).refFree
  have coreTyped := TypeSound.fn_fits premises
  rw [sameSig] at coreTyped
  have typed : TypeSound.MeaningFits fn.src.sig (program.core fn.src.name) L.width :=
    coreTyped.mono inlined
  have appends :
    ∀ args world r, program.core fn.src.name args world = some r → world <+: r.world := by
    intro args world r called
    rw [facts.source] at called
    exact
      Core.Fn.meaning_world ⟨program.coreCtx, fn.src, args, world⟩
        (fun sym member =>
          (callees sym (List.mem_append_right _ (List.mem_append_left _ member))).appends)
        called
  have kind :
    (program.site fn.addr fn.src.name).hiddenResult =
      Lower.Convention.hiddenOf L.width fn.src.sig := by
    simp [ProgramCode.hiddenResult, fn.sig]
  have noC :
    ∀ addr, program.symbolAddr fn.src.name = some addr → L.cCall program.env addr = none := by
    intro addr found
    cases fn.placed.symm.trans found
    exact fn.noCEntry
  have coreWithinSrc := fn.coreWithin proved facts callees
  rw [sameSig] at coreWithinSrc
  refine
    { code := fun addr found =>
        RealisesWithin.mono
          (fun sp mem world args linMem outcome => (ProgramCode.canonical_eq_of_noC noC).mp)
          ((realisesWithin_of_core
                ⟨fn, program.core fn.src.name, program.symbolCost fn.src.name, addr, kind,
                  typed.representable L.width, coreWithinSrc, found⟩).mono
            fun sp mem world args linMem outcome =>
            canonicalCalls_mono
              ⟨fun _ => program.core fn.src.name, program.sigs, fn.src.name, world,
                castWords program.hbits args, linMem⟩
              fun vals world r h => h)
      noC := noC
      stackRoom := fun addr found => by
        have hFrame := stackBytes_le_stackNeed L (program.placementAt fn.addr) fn.allocated
        have hRet := proved.retBytes_le
        have hStack := fn.stack
        exact Nat.le_trans (Nat.le_trans hRet (Nat.le_add_left _ _)) (Nat.le_trans hFrame hStack)
      typed := fun sig found => by
        rw [Option.some.inj (found.symm.trans fn.sig)]
        exact typed
      appends := appends
      refFree := fun passed world r free called =>
        TypeSound.fn_refFree premises passed world r free (inlined passed world r free called)
      sized := realises_sized proved ⟨fn, facts, callees, typed, kind⟩ }

end FnBuild

/-! ## One module -/

/-- What the build gives for one module: its compile, what its compile gives up to the object,
and its functions in order, each the module's function and its form after the Core passes, each
calling only functions before it in the module and the declarations the module is compiled
against, and each inlined from the bodies those declarations publish and the `inline` functions
before it. This is a mix: the first two fields and `fns` are data, the rest proofs. -/
public structure UnitBuild {L : LinkTarget} (program : ProgramCode L) where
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
  calls :
    ∀ (index : Nat) (fn : FnBuild program),
      fns[index]? = some fn →
        ∀ sym ∈ fn.sourceCalls,
          (∃ earlier < index, (fns[earlier]?.map (·.src.name)) = some sym) ∨
            ∃ decl ∈ step.known, decl.name = sym ∧ decl.generic = none
  /-- the inliner saw only the published bodies of the imports and the `inline` functions before -/
  inlinable :
    ∀ (index : Nat) (fn : FnBuild program),
      fns[index]? = some fn →
        fn.inlinable = Inline.visible step.imports ((fns.take index).map (·.src))

/-- What the Core meanings of a program give one module: the symbol of each of its functions
means the function, and the symbol of each body a declaration of its compile publishes means the
body. This is proof-only evidence about the module's own symbols and the bodies it may inline. -/
public structure UnitMeans {L : LinkTarget} (program : ProgramCode L) (step : CompileStep) :
    Prop where
  /-- each function's symbol means the function -/
  own : ∀ f ∈ step.module.fns, program.core f.name = f.meaning program.coreCtx
  /-- each published body's symbol means the body -/
  published :
    ∀ decl ∈ step.imports,
      ∀ body, decl.inlineBody = some body → program.core body.name = body.meaning program.coreCtx

/-- What the link gives the theorem of one module, of its own symbols and the declarations it is
compiled against: each C function its functions call is one of the program's, the module's symbols
mean its functions, and each declaration of the compile that is not generic is realised. This is
proof-only evidence. -/
public structure UnitLinked {L : LinkTarget} (program : ProgramCode L) (step : CompileStep) :
    Prop where
  /-- each C function a function of the module calls, after the Core passes, is one of the
  program's -/
  externs :
    ∀ parts : Driver.UnitParts L.toolchain,
      Driver.compileUnitParts L.toolchain step.imports step.module = .ok parts →
        ∀ fn ∈ parts.rewritten.fns,
          ∀ sym sig, (sym, sig) ∈ externSites fn.body → program.CFn sym sig
  /-- the machine's system calls are the toolchain's -/
  syscalls : L.syscalls program.env = L.toolchain.syscalls
  /-- the module's symbols mean its functions -/
  means : UnitMeans program step
  /-- each declaration of the compile that is not generic is realised -/
  imports : ∀ decl ∈ step.known, decl.generic = none → program.Realises decl.name
  /-- OS service-call realisation in `program` -/
  services : ServiceProgramSpec program

namespace UnitBuild

variable {L : LinkTarget} {program : ProgramCode L}

/-- **What a module's compile and the link give each of its functions**: its symbol means its
body, after the inliner it passes the checks, which the compile checks again, and each C function
it calls is the program's, as the link gives. -/
public theorem fnFacts (unit : UnitBuild program) (linked : UnitLinked program unit.step) :
    ∀ fn ∈ unit.fns, FnFacts program fn := by
  intro fn member
  have rewritten := unit.cores fn member
  have inFilter : fn.src ∈ unit.step.module.fns.filter (·.params.isEmpty) := by
    rw [← unit.srcs]
    exact List.mem_map_of_mem (f := FnBuild.src) member
  have own : fn.src ∈ unit.step.module.fns := (List.mem_filter.mp inFilter).1
  obtain ⟨checked, agrees⟩ :=
    Driver.recheckFn_ok
      (Driver.recheckFns_mem (Driver.compileUnitParts_facts unit.partsOk).rechecked fn.core
        rewritten)
  exact
    { source := linked.means.own fn.src own
      syscalls := fun n s m => by
        rw [linked.syscalls]
        exact Driver.linuxAgrees_sound (agrees n s m)
      externs := linked.externs unit.parts unit.partsOk fn.core rewritten
      checked := checked
      services := linked.services }

/-- **The theorem of one module.** Every function of a module realises its declaration when the
declarations the module is compiled against that are not generic are realised. The proof is
`realise_parts` over the module's functions, with the declarations trusted and `FnBuild.realises`
as the step of each function. -/
public theorem realises (proved : L.Facts) (unit : UnitBuild program)
    (linked : UnitLinked program unit.step) : ∀ fn ∈ unit.fns, program.Realises fn.src.name := by
  have composed :=
    realise_parts (Realises := program.Realises) (trusted := fun sym =>
      ∃ decl ∈ unit.step.known, decl.name = sym ∧ decl.generic = none) (parts :=
      unit.fns.map fun fn => ⟨fn.src.name, fn.sourceCalls⟩)
      { inOrder := fun index part found sym member => by
          simp only [List.getElem?_map, Option.map_eq_some_iff] at found
          obtain ⟨fn, fnFound, rfl⟩ := found
          exact
            (unit.calls index fn fnFound sym member).elim
              (fun ⟨e, lt, d⟩ => .inr ⟨e, lt, by simpa [List.getElem?_map, Option.map_map] using d⟩)
              .inl
        part := fun part member callees => by
          obtain ⟨fn, fnMember, rfl⟩ := List.mem_map.mp member
          exact fn.realises proved (unit.fnFacts linked fn fnMember) callees
        trustedRealise := fun sym ⟨decl, member, named, plain⟩ => by
          rw [← named]
          exact linked.imports decl member plain }
  exact fun fn member => composed _ (List.mem_map_of_mem member)

end UnitBuild

end Millipede.Link
