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

namespace Millipede.Link

open Millipede.Lower

/-- A Flat meaning that gives fewer outcomes realises what a larger one does. -/
public theorem _root_.Millipede.Lower.Realises.flat {width : Core.Width} {free : Nat → Bool}
    {sig : Core.Sig} {core : Core.FnMeaning}
    {flat flat' : World → List Nat → Memory → CallOutcome width.bits → Prop}
    (sub : ∀ world words mem out, flat world words mem out → flat' world words mem out)
    (realises : Lower.Realises width free sig core flat) :
    Lower.Realises width free sig core flat' := fun c co v w r ws m f rep fr cal =>
  let ⟨out, ran, rep'⟩ := realises c co v w r ws m f rep fr cal;
  ⟨out, sub _ _ _ _ ran, rep'⟩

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
  fun e sp ret args lm h out ci eo vw df holds =>
  within e sp ret args lm h out ci eo vw df (sub _ _ _ _ _ _ holds)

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
public theorem RealisesCoreAt.narrow {L : LinkTarget} {hbits : L.width.bits = L.wordBits} {env : L.Env}
    {code : List Backend.CodePiece} {addr need : Nat} {cost cost' : List Core.Val → Option Nat}
    {sig : Core.Sig} {meaning meaning' : Core.FnMeaning}
    (narrower :
      ∀ vals world r,
        (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
          meaning' vals world = some r →
          meaning vals world = some r ∧
            ∀ b', cost' vals = some b' → ∃ b, cost vals = some b ∧ b ≤ b')
    (realises : RealisesCoreAt L hbits env code addr need cost sig meaning) :
    RealisesCoreAt L hbits env code addr need cost' sig meaning' :=
  fun entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents called =>
    let ⟨larger, cheaper⟩ := narrower _ _ _ (Lower.callView_refFree represents) called
    let ⟨outcome, steps, final, rep, ran, exit, inside, bounded⟩ :=
    realises entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
      represents larger
    ⟨outcome, steps, final, rep, ran, exit, inside, fun b' h =>
    let ⟨b, hb, le⟩ := cheaper b' h;
    Nat.le_trans (bounded b hb) le⟩

/-- Code that realises a Core meaning realises any meaning that gives fewer results from
arguments without references, which are all a represented call passes. -/
public theorem RealisesCore.mono {L : LinkTarget} {hbits : L.width.bits = L.wordBits} {env : L.Env}
    {code : List Backend.CodePiece} {addr need : Nat} {cost : Option Nat} {sig : Core.Sig}
    {smaller larger : Core.FnMeaning}
    (sub :
      ∀ vals world r,
        (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
          smaller vals world = some r → larger vals world = some r)
    (realises : RealisesCore L hbits env code addr need cost sig larger) :
    RealisesCore L hbits env code addr need cost sig smaller :=
  realises.narrow fun _ _ _ free called => ⟨sub _ _ _ free called, fun _ h => ⟨_, h, Nat.le_refl _⟩⟩

/-- **Code that realises a symbol's canonical meaning realises its Core meaning.** The converse of
`realisesCore_canonical`: a Core call of represented arguments is a canonical call, by
`canonical_realises`, whose outcome represents the Core result. -/
public theorem canonical_realisesCore {L : LinkTarget} (h64 : L.width = .w64)
    {hbits : L.width.bits = L.wordBits} {site : CodeSite L} {cost : Option Nat} {core : Core.Env}
    {sigs : String → Option Core.Sig} {sym : String} {sig : Core.Sig} (sigOf : sigs sym = some sig)
    (representable : MeaningRepresentable sig (core sym) L.width)
    (kind : site.hiddenResult = Lower.Convention.hiddenOf L.width sig)
    (appends : ∀ args world r, core sym args world = some r → world <+: r.world)
    (realises :
      RealisesWithin site cost fun _ _ world args mem outcome =>
        canonicalCalls L.width core sigs sym world (hbits.symm ▸ args) mem =
          some (hbits.symm ▸ outcome)) :
    RealisesCore L hbits site.env site.code site.addr site.need cost sig (core sym) := by
  intro entry sp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents called
  obtain ⟨outcome, canonical, outRepresents⟩ :=
    canonical_realises h64 sigOf representable appends (callStack L sp site.need) conv convOk vals
      (L.world entry) result (args.map BitVec.toNat) linMem
      (by
        rw [hbits]; exact map_toNat_lt args)
      represents
      (fun a free => by
        cases cov : linMem.regions.any (·.contains a)
        · rfl
        · have nh :=
            (view.readable a
                (by
                  rw [Memory.readable_one]; exact cov)).2
          simp only [callStack, Bool.or_eq_false_iff] at nh free; rw [nh.2] at free; cases free)
      called
  have hcanon :
    canonicalCalls L.width core sigs sym (L.world entry) (hbits.symm ▸ args) linMem =
      some outcome := by
    have f :
      ∀ {w : Nat} (h : L.width.bits = w) (xs : List (BitVec w)),
        (xs.map BitVec.toNat).map (BitVec.ofNat L.width.bits) = h.symm ▸ xs →
          canonicalCalls L.width core sigs sym (L.world entry)
              ((xs.map BitVec.toNat).map (BitVec.ofNat L.width.bits)) linMem =
            some outcome →
          canonicalCalls L.width core sigs sym (L.world entry) (h.symm ▸ xs) linMem =
            some outcome := by
      rintro _ rfl xs heq hc; rwa [← heq]
    refine f hbits args ?_ canonical
    have g :
      ∀ {w : Nat} (h : L.width.bits = w) (xs : List (BitVec w)),
        (xs.map BitVec.toNat).map (BitVec.ofNat L.width.bits) = h.symm ▸ xs := by
      rintro _ rfl xs; exact map_ofNat_toNat xs
    exact g hbits args
  have hcanon' :
    canonicalCalls L.width core sigs sym (L.world entry) (hbits.symm ▸ args) linMem =
      some (hbits.symm ▸ (hbits ▸ outcome)) := by
    have g :
      ∀ {w : Nat} (h : L.width.bits = w) (o : CallOutcome L.width.bits), h.symm ▸ (h ▸ o) = o := by
      rintro _ rfl o; rfl
    rwa [g hbits outcome]
  let ⟨steps, final, ran, exit, within, fewer⟩ :=
    realises entry sp retAddr args linMem hidden (hbits ▸ outcome) codeIn (kind ▸ entryOk) view
      defined hcanon'
  have hout :
    Lower.Represents L.width (callStack L sp site.need) sig conv (args.map BitVec.toNat) linMem
      (callView L.width sig conv vals (args.map BitVec.toNat) linMem).spans result
      (hbits.symm ▸ (hbits ▸ outcome)) := by
    have g :
      ∀ {w : Nat} (h : L.width.bits = w) (o : CallOutcome L.width.bits), h.symm ▸ (h ▸ o) = o := by
      rintro _ rfl o; rfl
    rw [g hbits outcome]; exact outRepresents
  exact ⟨hbits ▸ outcome, steps, final, hout, ran, exit, within, fewer⟩

/-- A canonical call of a symbol whose Core meaning gives fewer results is a canonical call of it
with the larger meaning. -/
public theorem canonicalCalls_mono {width : Core.Width} {core core' : Core.Env}
    {sigs : String → Option Core.Sig} {sym : String}
    (sub : ∀ vals world r, core sym vals world = some r → core' sym vals world = some r)
    {world : World} {args : List (BitVec width.bits)} {mem : Memory}
    {outcome : CallOutcome width.bits}
    (called : canonicalCalls width core sigs sym world args mem = some outcome) :
    canonicalCalls width core' sigs sym world args mem = some outcome := by
  simp only [canonicalCalls, bind, Option.bind_eq_some_iff] at called ⊢
  obtain ⟨sig, sigOk, conv, convOk, vals, valsOk, rest⟩ := called
  refine ⟨sig, sigOk, conv, convOk, vals, valsOk, ?_⟩
  split at rest; · cases rest
  split; · contradiction
  · obtain ⟨r, hc, rest⟩ := Option.bind_eq_some_iff.mp rest;
    exact Option.bind_eq_some_iff.mpr ⟨r, sub _ _ _ hc, rest⟩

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

namespace ProgramCode

variable {L : LinkTarget}

/-- The Core context the program's functions are evaluated in. -/
public abbrev coreCtx (program : ProgramCode L) : Core.Ctx :=
  { width := L.width, env := program.core, oracle := L.oracle program.env }

/-- The meaning the machine gives a call of a symbol that sits at the entry of a C function: the
call that the machine makes in one step. -/
@[expose] public def cMeaning (program : ProgramCode L) (sym : String) :
    Option (World → List (BitVec L.wordBits) → Memory → Option (CallOutcome L.wordBits)) :=
  (program.symbolAddr sym).bind (L.cCall program.env)

/-- The call environment of the program: a symbol at the entry of a C function means what the
machine's call of it means, and any other symbol means its canonical meaning. -/
@[expose] public def calls (program : ProgramCode L) : CallEnv L.wordBits := fun sym world args mem =>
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
  funext world args mem; simp only [calls, cMeaning];
  cases h : program.symbolAddr sym <;> simp [h, noC]

private theorem calls_of_cMeaning (program : ProgramCode L) {sym : String} {meaning}
    (isC : program.cMeaning sym = some meaning) : program.calls sym = meaning := by
  funext _ _ _; simp [calls, isC]

/-- Whether a symbol's result goes through a hidden pointer, as its declared signature says, which
decides the registers a call passes its words in. -/
@[expose] public def hiddenResult (program : ProgramCode L) (sym : String) : Bool :=
  (program.sigs sym).any (Lower.Convention.hiddenOf L.width)

/-- The meaning the canonical environment gives a symbol, as `SelTarget.Realises` takes it. -/
public abbrev canonical (program : ProgramCode L) (sym : String) :
    BitVec L.wordBits →
      Memory → World → List (BitVec L.wordBits) → Memory → CallOutcome L.wordBits → Prop :=
  fun _ _ world args mem outcome => program.calls sym world args mem = some outcome

/-- Where the code of a symbol placed at `addr` sits, entered as its declared signature says. -/
public abbrev site (program : ProgramCode L) (addr : Nat) (sym : String) : CodeSite L :=
  { env := program.env, code := program.code, addr, need := program.symbolStack sym,
    hiddenResult := program.hiddenResult sym }

/-- The placement of a function whose code is at `addr`, which reaches every symbol where the
program places it. -/
public abbrev placementAt (program : ProgramCode L) (addr : Nat) : Backend.Placement :=
  { codeBase := addr, symbolAddr := program.symbolAddr, symbolStack := program.symbolStack,
    code := program.code }

/-- **A symbol realises its declaration**: where it is placed, its code realises its canonical
meaning within its stack and its cost under the convention of its declared signature, no C entry
sits there, and its stack holds its return
address; and its Core meaning gives back what fits its signature and no reference, and only
appends events. This is
proof-only evidence about one symbol. -/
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
  typed : ∀ sig, program.sigs sym = some sig → TypeSound.MeaningFits sig (program.core sym)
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
@[expose] public def Callee (program : ProgramCode L) (sym : String) : Prop :=
  program.Realises sym ∨ ∃ sig, program.CFn sym sig

/-- A symbol that realises its declaration has code that realises its canonical meaning, with
the canonical environment of Core's meanings in place of the program's. -/
private theorem cast_eq_iff {a b : Nat} (h : a = b)
    (f : World → List (BitVec a) → Memory → Option (CallOutcome a)) (world : World)
    (args : List (BitVec b)) (mem : Memory) (out : CallOutcome b) :
    (h ▸ f world (h.symm ▸ args) mem = some out) ↔
      f world (h.symm ▸ args) mem = some (h.symm ▸ out) := by
  have :
    ∀ {b'} (h' : a = b') (args : List (BitVec b')) (out : CallOutcome b'),
      (h' ▸ f world (h'.symm ▸ args) mem = some out) ↔
        f world (h'.symm ▸ args) mem = some (h'.symm ▸ out) := by
    rintro _ rfl _ _; rfl
  exact this h args out

private theorem eq_rec_app {α : Nat → Type} {a b : Nat} (h : a = b) (f : String → α a)
    (s : String) : (h ▸ f) s = h ▸ f s := by
  cases h; rfl

private theorem cast_outcome_world {a b : Nat} (h : a = b) (o : CallOutcome a) :
    (h ▸ o).world = o.world := by
  cases h; rfl

private theorem cast_outcome_mem {a b : Nat} (h : a = b) (o : CallOutcome a) :
    (h ▸ o).mem = o.mem := by
  cases h; rfl

public theorem Realises.codeCanonical {program : ProgramCode L} {sym : String}
    (realised : program.Realises sym) {addr : Nat} (placed : program.symbolAddr sym = some addr) :
    RealisesWithin (program.site addr sym) (program.symbolCost sym)
      fun _ _ world args mem outcome =>
      canonicalCalls L.width program.core program.sigs sym world (program.hbits.symm ▸ args) mem =
        some (program.hbits.symm ▸ outcome) :=
  (realised.code addr placed).mono fun _ _ _ _ _ _ h => by
    dsimp only [canonical]; rw [program.calls_of_noC realised.noC, cast_eq_iff]; exact h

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
public theorem Realises.narrow {program : ProgramCode L} {sym : String} (realised : program.Realises sym)
    {core : Core.Env} {cost : String → Option Nat}
    (sub : ∀ vals world r, core sym vals world = some r → program.core sym vals world = some r)
    (code :
      ∀ addr,
        program.symbolAddr sym = some addr →
          RealisesWithin (program.site addr sym) (cost sym) fun _ _ world args mem outcome =>
            canonicalCalls L.width core program.sigs sym world (program.hbits.symm ▸ args) mem =
              some (program.hbits.symm ▸ outcome)) :
    (program.narrow core cost).Realises sym
    where
  code addr found :=
    (code addr found).mono fun _ _ _ _ _ _ called => by
      dsimp only [ProgramCode.canonical] at called
      rw [(program.narrow core cost).calls_of_noC realised.noC, cast_eq_iff] at called; exact called
  noC := realised.noC; stackRoom := realised.stackRoom
  typed sig found := (realised.typed sig found).mono fun _ _ _ _ h => sub _ _ _ h
  appends args world r h := realised.appends args world r (sub _ _ _ h)
  refFree passed world r free h := realised.refFree passed world r free (sub _ _ _ h)
  sized b found addr placed allowed n le :=
    (realised.sized b found addr placed allowed n le).mono fun _ _ _ _ _ _ =>
      canonicalCalls_mono fun _ _ _ narrowed =>
        let ⟨hc, hw⟩ := Core.FnMeaning.restrict_some narrowed
        by
        simp only [Core.FnMeaning.restrict, hw, ↓reduceIte]; exact sub _ _ _ hc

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
@[expose] public def Pending.CCall.Statement (L : LinkTarget) : Prop :=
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
theorem Pending.CCall.of_ofSig {L : LinkTarget} (h64 : L.width = .w64)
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
  have helper :
    ∀ (w : Core.Width) (hw : w = .w64) (hb : w.bits = L.wordBits),
      CEntry.ofSig addr sym sig w = .ok entry →
        Lower.RealisesC w free sig
          (({ width := w, env := core, oracle := L.oracle env } : Core.Ctx).callExtern (.cfn sym)
            sig)
          (fun world words mem out =>
            cCallMeaning (L.oracle env) entry world (words.map (BitVec.ofNat L.wordBits)) mem =
              some (hb ▸ out)) := by
    rintro _ rfl hb hofSig
    have hreal := Lower.Sim.cCallMeaning_realises (L.oracle env) hofSig core free
    have f :
      ∀ {w' : Nat} (h : Core.Width.bits .w64 = w'),
        Lower.RealisesC .w64 free sig
            (({ width := .w64, env := core, oracle := L.oracle env } : Core.Ctx).callExtern
              (.cfn sym) sig)
            (fun world words mem out =>
              cCallMeaning (L.oracle env) entry world (words.map (BitVec.ofNat 64)) mem =
                some out) →
          Lower.RealisesC .w64 free sig
            (({ width := .w64, env := core, oracle := L.oracle env } : Core.Ctx).callExtern
              (.cfn sym) sig)
            (fun world words mem out =>
              cCallMeaning (L.oracle env) entry world (words.map (BitVec.ofNat w')) mem =
                some (h ▸ out)) := by
      rintro _ rfl hr; exact hr
    exact f hb hreal
  exact helper L.width h64 hbits ofSig

/-- **The claim holds of a target that keeps a table of C entries.** When the target marks an
address as a function's C entry exactly when its table holds there the entry `CEntry.ofSig` makes,
and the machine's call of an address means `cCallMeaning` of the table's entry there, the claim
holds by `Pending.CCall.of_ofSig`. Every target's machine keeps such a table. -/
public theorem Pending.CCall.of_table {L : LinkTarget} (entryAt : L.Env → Nat → Option CEntry)
    (made :
      ∀ env addr sym sig,
        L.cMade env addr sym sig →
          ∃ entry, entryAt env addr = some entry ∧ CEntry.ofSig addr sym sig L.width = .ok entry)
    (call : ∀ env addr, L.cCall env addr = (entryAt env addr).map (cCallMeaning (L.oracle env)))
    (h64 : L.width = .w64) : Pending.CCall.Statement L :=
  Pending.CCall.of_ofSig h64 fun env addr sym sig meaning isMade called =>
    let ⟨entry, found, ofSig⟩ := made env addr sym sig isMade
    ⟨entry, ofSig, by
      rw [call, found] at called; exact (Option.some.inj called).symm⟩

/-- A C function of the program, from the claim: the machine's entry at the symbol's address is the
table's for the function, and its stack holds its return address. -/
public theorem ProgramCode.CFn.of_claim {L : LinkTarget} (claim : Pending.CCall.Statement L)
    (program : ProgramCode L) {sym : String} {sig : Core.Sig}
    (made : ∀ addr, program.symbolAddr sym = some addr → L.cMade program.env addr sym sig)
    (entry : ∃ meaning, program.cMeaning sym = some meaning)
    (room : L.retBytes ≤ program.symbolStack sym) : program.CFn sym sig
    where
  made := made; entry := entry; stackRoom := room
  agrees meaning isC free :=
    let ⟨addr, placed, called⟩ := program.cMeaning_some isC
    claim program.env addr sym sig meaning program.core free program.hbits (made addr placed) called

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
  /-- its code calls only the functions its term after the inliner calls, and the C functions it
  names -/
  codeCalls :
    ∀ sym ∈ Backend.callSyms allocated.code,
      sym ∈ core.body.callees ∨ sym ∈ (externSites core.body).map (·.1)

/-- The functions of the program a function's body calls, after and before the inliner and in the
bodies the inliner substituted, whose declarations its theorem assumes realised. -/
@[expose] public def FnBuild.sourceCalls {L : LinkTarget} {program : ProgramCode L} (fn : FnBuild program) :
    List String :=
  fn.core.body.callees ++
    (fn.src.body.callees ++ (Inline.callees fn.inlinable fn.src).flatMap (·.body.callees))

/-- The symbols a function calls, on the machine and in its body after and before the inliner. -/
@[expose] public def FnBuild.calls {L : LinkTarget} {program : ProgramCode L} (fn : FnBuild program) : List String :=
  Backend.callSyms fn.allocated.code ++ fn.sourceCalls

/-- What the compile of a function's module and the link give one function beyond its build: its
symbol means its body, each C function it calls is one of the program's, after the inliner it
passes the checks, and the machine's model of each system call it makes agrees with Core's. This is proof-only evidence,
which `UnitBuild.fnFacts` proves. -/
public structure FnFacts {L : LinkTarget} (program : ProgramCode L) (fn : FnBuild program) : Prop where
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

/-! ## One function -/

namespace FnBuild

variable {L : LinkTarget} {program : ProgramCode L}

/-- The symbols a function's code lists as called at a signature whose result goes through a
hidden pointer are those its body after the inliner calls at such a signature. -/
theorem hiddenCalls_eq (fn : FnBuild program) :
    fn.allocated.hiddenCalls = Lower.hiddenCalls L.width fn.core.body :=
  (runFn_hidden fn.compiled.backend).2.trans (lowerFn_hidden fn.lowered).2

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

private theorem not_realises_of_c {program : ProgramCode L} {sym : String} {sig : Core.Sig}
    (realised : program.Realises sym) (cFn : program.CFn sym sig) : False :=
  let ⟨_, isC⟩ := cFn.entry;
  let ⟨addr, placed, entry⟩ := program.cMeaning_some isC
  by
  rw [realised.noC addr placed] at entry; cases entry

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
      (Backend.callSyms fn.allocated.code) fn.allocated.hiddenCalls
    where
  hiddenAt _ sym member addr found isC := by
    have notCalled : ∀ sig, (sym, sig) ∉ callSites fn.core.body := fun sig site => by
      rw [(sources sym (List.mem_append_left _ (Driver.mem_callees_of_callSites site))).noC addr
          found] at isC;
      cases isC
    rw [fn.hiddenCalls_eq, mem_hiddenCalls]; refine ⟨?_, fun hidden => ?_⟩
    · rintro (⟨_, site, -⟩ | ⟨sig, site, hidden⟩)
      · exact absurd site (notCalled _)
      · exact (proved.cHidden_made _ _ _ _ ((facts.externs _ sig site).made addr found)) ▸ hidden
    · rcases fn.codeCalls sym member with called | extern
      · exact absurd (Driver.exists_callSites_of_callees called).choose_spec (notCalled _)
      · obtain ⟨⟨_, sig⟩, site, rfl⟩ := List.mem_map.mp extern
        exact
          .inr
            ⟨sig, site,
              (proved.cHidden_made _ _ _ _ ((facts.externs _ sig site).made addr found)).symm ▸
                hidden⟩
  realise sym member addr found notC := by
    rcases callees sym member with realised | ⟨_, cFn⟩
    · rcases fn.codeCalls sym member with called | extern
      · obtain ⟨sig, site⟩ := Driver.exists_callSites_of_callees called
        rw [fn.hiddenCalls_declared site fun _ ext =>
            not_realises_of_c realised ((facts.externs sym _ ext).narrow core cost)]
        exact realised.code addr found
      · obtain ⟨⟨_, sig⟩, site, rfl⟩ := List.mem_map.mp extern
        exact (not_realises_of_c realised ((facts.externs _ sig site).narrow core cost)).elim
    · obtain ⟨_, isC⟩ := cFn.entry; obtain ⟨_, found', entry⟩ := program.cMeaning_some isC
      rw [Option.some.inj (found'.symm.trans found), notC] at entry; cases entry
  realiseC sym member addr meaning found isC _ _ _ _ called := by
    rcases callees sym member with realised | _
    · rw [realised.noC addr found] at isC; cases isC
    · exact
        ((program.narrow core cost).calls_of_cMeaning
            (by
              rw [ProgramCode.cMeaning, show program.symbolAddr sym = some addr from found,
                Option.bind_some, isC])) ▸
          called
  appends sym member _ _ _ _ called :=
    (callees sym member).elim
      (fun r => by
        have h := (program.narrow core cost).calls_of_noC r.noC ▸ called
        rw [ProgramCode.cast_eq_iff] at h
        have h' := canonicalCalls_appends h
        rwa [ProgramCode.cast_outcome_world] at h')
      fun ⟨_, c⟩ =>
      let ⟨_, isC⟩ := c.entry;
      let ⟨_, _, e⟩ := program.cMeaning_some isC
      proved.cCall_appends _ _ _ e _ _ _ _
        ((program.narrow core cost).calls_of_cMeaning isC ▸ called)
  keepsRegions sym member _ _ _ _ called :=
    (callees sym member).elim
      (fun r => by
        have h := (program.narrow core cost).calls_of_noC r.noC ▸ called
        rw [ProgramCode.cast_eq_iff] at h
        have h' := canonicalCalls_keepsRegions h
        rwa [ProgramCode.cast_outcome_mem] at h')
      fun ⟨_, c⟩ =>
      let ⟨_, isC⟩ := c.entry;
      let ⟨_, _, e⟩ := program.cMeaning_some isC
      proved.cCall_keepsRegions _ _ _ e _ _ _ _
        ((program.narrow core cost).calls_of_cMeaning isC ▸ called)
  stackRoom sym member addr _ _ _ _ found _ :=
    (callees sym member).elim (·.stackRoom addr found) fun ⟨_, cFn⟩ => cFn.stackRoom

/-- A symbol a function's body calls after the inliner is among the functions its body calls. -/
theorem mem_sourceCalls_of_callSites (fn : FnBuild program) {sym : String} {sig : Core.Sig}
    (member : (sym, sig) ∈ callSites fn.core.body) : sym ∈ fn.sourceCalls :=
  List.mem_append_left _ (Driver.mem_callees_of_callSites member)

/-- Each symbol a function's code calls is a callee, when the functions its body calls realise
their declarations and its C functions are the program's. -/
theorem callee_of_code (fn : FnBuild program) (core : Core.Env) (cost : String → Option Nat)
    (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.sourceCalls, (program.narrow core cost).Realises sym) :
    ∀ sym ∈ fn.calls, (program.narrow core cost).Callee sym := fun sym member =>
  (List.mem_append.mp member).elim
    (fun code =>
      (fn.codeCalls sym code).elim
        (fun called => .inl (callees sym (List.mem_append_left _ called))) fun extern =>
        let ⟨⟨_, sig⟩, site, eq⟩ := List.mem_map.mp extern
        eq ▸ .inr ⟨sig, (facts.externs _ sig site).narrow core cost⟩)
    fun source => .inl (callees sym source)

theorem coreCompiled (fn : FnBuild program) (core : Core.Env) (cost : String → Option Nat)
    (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.sourceCalls, (program.narrow core cost).Realises sym)
    (h64 : L.width = .w64) :
    CoreCompiled program.hbits (program.narrow core cost).coreCtx fn.core fn.flatFn fn.allocated
      program.env (program.placementAt fn.addr) (program.narrow core cost).calls
    where
  lowered := fn.lowered; compiled := fn.compiled
  premises sp aligned room noWrap :=
    { sameWidth := rfl, sameOracle := rfl
      placed :=
        ⟨fn.dataAligned sp aligned, fun a above below =>
          dataBlock_in_callStack (stackBytes_le_stackNeed L _ fn.allocated) room above
            (by
              have := fn.dataFits; omega),
          by
          have := dataBlock_below (stackBytes_le_stackNeed L _ fn.allocated) room noWrap
          have := fn.dataFits; rw [program.hbits]; omega⟩
      callees := fun sym sig member =>
        have callee := callees sym (fn.mem_sourceCalls_of_callSites member)
        (canonical_realises h64 (fn.callSigs sym sig member)
              ((callee.typed sig (fn.callSigs sym sig member)).representable L.width h64)
              callee.appends _).flat
          fun world args mem out called =>
          (show
              ∀ {w} (h : L.width.bits = w)
                (calls : String → World → List (BitVec w) → Memory → Option (CallOutcome w)),
                calls sym =
                    (fun world args mem =>
                      h ▸
                        canonicalCalls L.width (program.narrow core cost).core program.sigs sym
                          world (h.symm ▸ args) mem) →
                  canonicalCalls L.width (program.narrow core cost).core program.sigs sym world
                      (args.map (BitVec.ofNat L.width.bits)) mem =
                    some out →
                  (h.symm ▸ calls) sym world (args.map (BitVec.ofNat L.width.bits)) mem = some out
              from by
              rintro _ rfl calls eq called; dsimp; rw [eq]; exact called)
            program.hbits (program.narrow core cost).calls
            ((program.narrow core cost).calls_of_noC callee.noC) called
      externs := fun sym sig member =>
        let ⟨meaning, isC⟩ := (facts.externs sym sig member).entry
        fun conv convOk vals world r words mem fits repr free' called =>
        let ⟨out, ⟨raw, ran, eq⟩, rep⟩ :=
          (facts.externs sym sig member).agrees meaning isC _ conv convOk vals world r words mem
            fits repr free' called
        ⟨out,
          ⟨raw,
            (show
                ∀ {w} (h : L.width.bits = w)
                  (calls : String → World → List (BitVec w) → Memory → Option (CallOutcome w))
                  (meaning : World → List (BitVec w) → Memory → Option (CallOutcome w)),
                  calls sym = meaning →
                    ∀ raw,
                      meaning world (words.map (.ofNat w)) mem = some (h ▸ raw) →
                        (h.symm ▸ calls) sym world (words.map (BitVec.ofNat L.width.bits)) mem =
                          some raw
                from by
                rintro _ rfl calls meaning heq raw ran; dsimp; rw [heq]; exact ran)
              program.hbits (program.narrow core cost).calls meaning
              ((program.narrow core cost).calls_of_cMeaning isC) raw ran,
            eq⟩,
          rep⟩
      syscalls := facts.syscalls, checked := facts.checked
      calleesRefFree := fun sym member => (callees sym (List.mem_append_left _ member)).refFree }

/-- Code that realises a Core meaning within a cost realises it within any larger one. -/
public theorem RealisesCoreAt.mono_cost {hbits : L.width.bits = L.wordBits} {env : L.Env}
    {code : List Backend.CodePiece} {addr need : Nat} {cost cost' : List Core.Val → Option Nat}
    {sig : Core.Sig} {meaning : Core.FnMeaning}
    (cheaper : ∀ vals b', cost' vals = some b' → ∃ b, cost vals = some b ∧ b ≤ b')
    (realises : RealisesCoreAt L hbits env code addr need cost sig meaning) :
    RealisesCoreAt L hbits env code addr need cost' sig meaning :=
  realises.narrow fun vals _ _ _ called => ⟨called, cheaper vals⟩

/-- The callees a function charges in the sizes its calls pass, `Driver.sizedCharge`, each
narrowed to the static bounds of its calls. -/
@[expose] public def narrowing (fn : FnBuild program) : String → Option (List (List (Option Nat))) := fun sym =>
  (Driver.sizedCharge fn.known fn.core sym).map fun _ => fn.core.allowed sym

/-- The cost a function charges each symbol: `Driver.sizedCharge` when it is a number, and the
symbol's cost otherwise. -/
@[expose] public def charges (fn : FnBuild program) : String → Option Nat := fun sym =>
  (Driver.sizedCharge fn.known fn.core sym).or (program.symbolCost sym)

/-- The program as a function sees it when it charges some callees in the sizes it passes them:
their meanings narrowed to its calls' static bounds, and its charges as their costs. -/
public abbrev charged (fn : FnBuild program) : ProgramCode L :=
  program.narrow (program.core.restrict fn.narrowing) fn.charges

/-- What a charge in the sizes of the arguments is: the most a callee's cost in them gives at the
bounds of each of the function's calls of it, less than its declared cost. -/
public theorem _root_.Millipede.Driver.sizedCharge_some {known : List Core.Decl} {core : Core.Fn}
    {sym : String} {c : Nat} (charged : Driver.sizedCharge known core sym = some c) :
    ∃ callee sized,
      Core.Decl.find? known sym = some callee ∧
        callee.sizeCost = some sized ∧
        c < callee.cost.const ∧
        ∀ bounds ∈ core.allowed sym, ∃ m, sized.evalWithin bounds = some m ∧ m ≤ c := by
  simp only [Driver.sizedCharge, bind, Option.bind_eq_some_iff] at charged
  obtain ⟨callee, found, sized, isSized, each, eachOk, rest⟩ := charged;
  split at rest <;> try contradiction
  rename_i less; cases rest; refine ⟨callee, sized, found, isSized, less, fun bounds member => ?_⟩
  obtain ⟨i, lt, rfl⟩ := List.getElem_of_mem member; obtain ⟨len, at'⟩ := mapM_some_iff.mp eachOk
  exact ⟨each[i]'(len ▸ lt), at' i lt _, Backend.SelTarget.le_foldr_max (List.getElem_mem _)⟩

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
        (realised.codeCanonical found).mono fun _ _ _ _ _ _ =>
          canonicalCalls_mono fun _ _ _ h => by
            rw [Core.Env.restrict, narrowing, charge] at h; exact h
    | some c =>
      rw [show fn.charges sym = some c by simp [charges, charge]]
      obtain ⟨callee, sized, isCallee, isSized, -, within⟩ := Driver.sizedCharge_some charge
      exact
        (realised.sized sized (by rw [fn.knownSized sym callee isCallee, isSized]) addr found
              (fn.core.allowed sym) c within).mono
          fun _ _ _ _ _ _ =>
          canonicalCalls_mono fun _ _ _ h => by
            rw [Core.Env.restrict, narrowing, charge] at h; exact h

/-- A function's code realises the meaning of its body after the inliner within `bound` at each
call's arguments, when every callee its code calls has a declaration that bounds a call by a
number and `bound` is at least `machineBound` of the selected code's length, of the bound
`Lin.callBound` finds for the calls against the charges `Driver.chargedCost`, and of
`Lower.tickBoundAt` at the arguments. The code realises the meaning in the program as the function
sees it, `charged`, where it is the same by `Core.Fn.meaning_restrict`, since each call the
function makes passes values within its site's static bounds. -/
public theorem coreWithinBy (proved : L.Facts) (fn : FnBuild program) (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.sourceCalls, program.Realises sym) {bound : List Core.Val → Nat}
    {length : Nat} {calls : Lin.CallBound}
    (lengthOk : L.toolchain.codeLength fn.allocated = .ok length)
    (found :
      ∀ sym ∈ Backend.callSyms fn.allocated.code,
        ∃ callee,
          Core.Decl.find? fn.known sym = some callee ∧ callee.bound = some callee.cost.const)
    (callsOk : Lin.callBound fn.allocated.code (Driver.chargedCost fn.known fn.core) = some calls)
    (le :
      ∀ vals,
        machineBound (Lower.tickBoundAt L.width fn.core fn.flatFn vals)
            ((Lin.tickSpan fn.allocated.code).getD 0) length calls ≤
          bound vals)
    (h64 : L.width = .w64) :
    RealisesCoreAt L program.hbits program.env (program.placementAt fn.addr).code
      (program.placementAt fn.addr).codeBase
      (L.stackNeed (program.placementAt fn.addr) fn.allocated) (fun vals => some (bound vals))
      fn.core.sig (fn.core.meaning program.coreCtx) := by
  have callees' : ∀ sym ∈ fn.sourceCalls, fn.charged.Realises sym := fun _ m =>
    fn.realises_charged (callees _ m)
  obtain ⟨span, checked⟩ := Driver.checkCodeLength_span fn.codeLength;
  simp only [checked, Option.getD_some] at le
  refine
    RealisesCoreAt.narrow (fun vals _ _ free called => ⟨?_, fun b' h => ⟨b', h, Nat.le_refl _⟩⟩)
      (core_realises_within (bound := bound) proved Lower.statement
        (fn.coreCompiled _ _ facts callees' h64)
        (fn.calleesWithin proved _ _
          (fun sym m => fn.callee_of_code _ _ facts callees' sym (List.mem_append_left _ m)) facts
          callees')
        checked (fun sym member => ?_) callsOk fun vals instrs selected =>
        Nat.le_trans
          (Nat.add_le_add_right
            (Nat.add_le_add_right
              (Nat.mul_le_mul_left _
                (Nat.mul_le_mul_left 2
                  (proved.codeLength_ge fn.allocated length instrs lengthOk selected)))
              _)
            _)
          (le vals))
  · exact
      Core.Fn.meaning_restrict program.coreCtx fn.core _
        (Core.Fn.sitesAgree program.coreCtx fn.core fn.narrowing fun _ _ h =>
          let ⟨_, _, eq⟩ := Option.map_eq_some_iff.mp h;
          eq ▸ rfl)
        (fun v m => isRef_of_refFree (free v m)) called
  · obtain ⟨callee, isCallee, calleeBound⟩ := found sym member
    cases charge : Driver.sizedCharge fn.known fn.core sym with
    | none =>
      exact
        ⟨callee.cost.const, by
          rw [charges, charge, Option.none_or, fn.knownCost sym callee isCallee, calleeBound], by
          simp [Driver.chargedCost, charge, Driver.declaredCost, isCallee]⟩
    | some c => exact ⟨c, by simp [charges, charge], by simp [Driver.chargedCost, charge]⟩

/-- **A function's code keeps its declared cost.** The code of a function realises the meaning of
its body after the inliner within the instructions its declaration bounds a call by, when that
bound is a number, and within no bound otherwise. The declaration is at least `machineBound` of
`Lower.tickBound`, which is at least `Lower.tickBoundAt` at every call's arguments, so
`coreWithinBy` gives the bound. -/
theorem coreWithin (proved : L.Facts) (fn : FnBuild program) (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.sourceCalls, program.Realises sym) (h64 : L.width = .w64) :
    RealisesCore L program.hbits program.env (program.placementAt fn.addr).code
      (program.placementAt fn.addr).codeBase
      (L.stackNeed (program.placementAt fn.addr) fn.allocated) (program.symbolCost fn.src.name)
      fn.core.sig (fn.core.meaning program.coreCtx) := by
  cases symbolIs : program.symbolCost fn.src.name with
  | none =>
    exact
      core_realises proved Lower.statement (fn.coreCompiled _ _ facts callees h64)
        (fn.calleesWithin proved program.core program.symbolCost
            (fun sym m => fn.callee_of_code _ _ facts callees sym (List.mem_append_left _ m)) facts
            callees).toRealise
  | some n =>
    obtain ⟨bound, isBound, boundLe⟩ := fn.cost n symbolIs
    obtain ⟨length, flatFn, calls, lengthOk, lowered, found, callsOk, le⟩ :=
      Driver.declare_bound fn.declared isBound
    obtain rfl : flatFn = fn.flatFn := Except.ok.inj (lowered.symm.trans fn.lowered)
    exact
      RealisesCoreAt.mono_cost (cost := fun _ => some bound)
        (fun _ b' h =>
          ⟨bound, rfl, by
            cases h; exact boundLe⟩)
        (coreWithinBy proved fn facts callees lengthOk found callsOk
          (fun vals => Nat.le_trans (machineBound_mono _ _ _ (Lower.tickBoundAt_le _ _ _ vals)) le)
          h64)

/-- **A function's code keeps its cost in the sizes of its arguments.** When the declaration of a
function has a bound in the sizes of its arguments, its code realises the meaning of its body after
the inliner within that bound at the sizes of each call's arguments, by `coreWithinBy` with
`Driver.declare_sized`. -/
public theorem coreWithinSized (proved : L.Facts) (fn : FnBuild program) (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.sourceCalls, program.Realises sym) {sized : Core.SizeLin}
    (isSized : fn.decl.sizeCost = some sized) (h64 : L.width = .w64) :
    RealisesCoreAt L program.hbits program.env (program.placementAt fn.addr).code
      (program.placementAt fn.addr).codeBase
      (L.stackNeed (program.placementAt fn.addr) fn.allocated)
      (fun vals => some (sized.eval (vals.map Core.Val.size))) fn.core.sig
      (fn.core.meaning program.coreCtx) := by
  obtain ⟨length, flatFn, calls, lengthOk, lowered, found, callsOk, le⟩ :=
    Driver.declare_sized fn.declared isSized
  obtain rfl : flatFn = fn.flatFn := Except.ok.inj (lowered.symm.trans fn.lowered);
  exact coreWithinBy proved fn facts callees lengthOk found callsOk le h64

/-- **One function realises its declaration** when the symbols it calls realise theirs.
`core_realises` gives code that realises the meaning of its body after the inliner, which gives
at least the results of its source meaning by `Inline.statement`; `realisesCore_canonical` turns
that into a realisation of its canonical meaning, and `coreWithin` bounds its instructions. Its meaning gives back what fits its signature and no reference when passed none by
`TypeSound.fn_fits` and `TypeSound.fn_refFree`, and only appends events by `Core.Fn.meaning_world`, each from its
callees'. -/
public theorem realises (proved : L.Facts) (fn : FnBuild program) (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.sourceCalls, program.Realises sym) (h64 : L.width = .w64) :
    program.Realises fn.src.name := by
  have sameSig : fn.core.sig = fn.src.sig := by rw [fn.inlined]
  have inlined :
    ∀ vals world r,
      (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
        program.core fn.src.name vals world = some r →
        fn.core.meaning program.coreCtx vals world = some r := by
    intro vals world r free called
    obtain ⟨r', eq, hr'⟩ :=
      Option.map_eq_some_iff.mp
        (fn.inlined ▸
          Inline.statement program.coreCtx fn.callable fn.inlinable fn.src vals world r
            ⟨fn.envMeans, fn.inlinableChecked, fn.fnChecked, fun sym member =>
              (callees sym (List.mem_append_right _ (by simpa using member))).refFree⟩
            free (facts.source ▸ called))
    cases r; cases r'; cases hr'; exact eq
  have premises :=
    TypeSound.FnPremises.mk (ctx := program.coreCtx) (f := fn.core) h64 (h64 ▸ facts.checked.1)
      (h64 ▸ facts.checked.2)
      (fun sym sig member =>
        (callees sym (fn.mem_sourceCalls_of_callSites member)).typed sig
          (fn.callSigs sym sig member))
      fun sym member => (callees sym (List.mem_append_left _ member)).refFree
  have typed : TypeSound.MeaningFits fn.src.sig (program.core fn.src.name) :=
    (sameSig ▸ TypeSound.fn_fits premises).mono inlined
  have appends : ∀ args world r, program.core fn.src.name args world = some r → world <+: r.world :=
    fun _ _ _ called =>
    Core.Fn.meaning_world (f := fn.src)
      (fun sym member =>
        (callees sym (List.mem_append_right _ (List.mem_append_left _ member))).appends)
      (facts.source ▸ called)
  have kind :
    (program.site fn.addr fn.src.name).hiddenResult =
      Lower.Convention.hiddenOf L.width fn.src.sig := by
    simp [ProgramCode.hiddenResult, fn.sig]
  have noC : ∀ addr, program.symbolAddr fn.src.name = some addr → L.cCall program.env addr = none :=
    fun _ f' => by
    cases fn.placed.symm.trans f'; exact fn.noCEntry
  refine
    ⟨fun addr found => ?_, noC, fun _ _ => by
      have := stackBytes_le_stackNeed L (program.placementAt fn.addr) fn.allocated
      have := proved.retBytes_le; have := fn.stack;
      exact Nat.le_trans (Nat.le_trans ‹_› (Nat.le_add_left _ _)) (Nat.le_trans ‹_› ‹_›),
      fun sig found => Option.some.inj (found.symm.trans fn.sig) ▸ typed, appends,
      fun passed world r free called =>
      TypeSound.fn_refFree premises passed world r free (inlined passed world r free called),
      fun b isSized addr found allowed n le => ?_⟩
  · cases fn.placed.symm.trans found
    exact
      RealisesWithin.mono
        (fun _ _ world args mem outcome h => by
          rw [ProgramCode.canonical, program.calls_of_noC noC, ProgramCode.cast_eq_iff] at h;
          exact h)
        (Backend.SelTarget.RealisesWithin.mono_need _ fn.stack
          (kind.symm ▸
            realisesCore_canonical h64 fn.sig (typed.representable L.width h64)
              (RealisesCore.mono inlined (sameSig ▸ fn.coreWithin proved facts callees h64))))
  · cases fn.placed.symm.trans found; obtain ⟨own, isOwn, ownLe⟩ := fn.sized b isSized
    exact
      Backend.SelTarget.RealisesWithin.mono_need _ fn.stack
        (kind.symm ▸
          realisesCore_canonical h64 (core := fun _ => _) fn.sig
            ((typed.mono fun _ _ _ _ h => (Core.FnMeaning.restrict_some h).1).representable L.width
              h64)
            ((sameSig ▸ fn.coreWithinSized proved facts callees isOwn h64).narrow
              fun vals world r free h =>
              let ⟨full, inside⟩ := Core.FnMeaning.restrict_some h
              ⟨inlined vals world r free full, fun _ isN =>
                ⟨_, rfl, by
                  cases isN; obtain ⟨bounds, member, fits⟩ := List.any_eq_true.mp inside;
                  obtain ⟨m, isM, mLe⟩ := le bounds member
                  exact
                    Nat.le_trans (ownLe _)
                      (Nat.le_trans (Core.SizeLin.eval_le_evalWithin fits isM) mLe)⟩⟩))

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
public structure UnitMeans {L : LinkTarget} (program : ProgramCode L) (step : CompileStep) : Prop where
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
public structure UnitLinked {L : LinkTarget} (program : ProgramCode L) (step : CompileStep) : Prop where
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

namespace UnitBuild

variable {L : LinkTarget} {program : ProgramCode L}

/-- **What a module's compile and the link give each of its functions**: its symbol means its
body, after the inliner it passes the checks, which the compile checks again, and each C function
it calls is the program's, as the link gives. -/
public theorem fnFacts (unit : UnitBuild program) (linked : UnitLinked program unit.step) :
    ∀ fn ∈ unit.fns, FnFacts program fn := fun fn member =>
  have rewritten := unit.cores fn member
  have own : fn.src ∈ unit.step.module.fns :=
    (List.mem_filter.mp (unit.srcs ▸ List.mem_map_of_mem (f := FnBuild.src) member)).1
  let ⟨checked, agrees⟩ :=
    Driver.recheckFn_ok
      (Driver.recheckFns_mem (Driver.compileUnitParts_facts unit.partsOk).rechecked fn.core
        rewritten)
  { source := linked.means.own fn.src own,
    syscalls := fun n s m => linked.syscalls ▸ Driver.linuxAgrees_sound (agrees n s m),
    externs := linked.externs unit.parts unit.partsOk fn.core rewritten, checked }

/-- **The theorem of one module.** Every function of a module realises its declaration when the
declarations the module is compiled against that are not generic are realised. The proof is `realise_parts` over the
module's functions, with the declarations trusted and `FnBuild.realises` as the step of each
function. -/
public theorem realises (proved : L.Facts) (unit : UnitBuild program)
    (linked : UnitLinked program unit.step) (h64 : L.width = .w64) :
    ∀ fn ∈ unit.fns, program.Realises fn.src.name :=
  have composed :=
    realise_parts (Realises := program.Realises) (trusted := fun sym =>
      ∃ decl ∈ unit.step.known, decl.name = sym ∧ decl.generic = none) (parts :=
      unit.fns.map fun fn => ⟨fn.src.name, fn.sourceCalls⟩)
      { inOrder := fun index part found sym member => by
          simp only [List.getElem?_map, Option.map_eq_some_iff] at found;
          obtain ⟨fn, fnFound, rfl⟩ := found
          exact
            (unit.calls index fn fnFound sym member).elim
              (fun ⟨e, lt, d⟩ => .inr ⟨e, lt, by simpa [List.getElem?_map, Option.map_map] using d⟩)
              .inl
        part := fun part member callees => by
          obtain ⟨fn, fnMember, rfl⟩ := List.mem_map.mp member;
          exact fn.realises proved (unit.fnFacts linked fn fnMember) callees h64
        trustedRealise := fun _ ⟨decl, member, named, plain⟩ =>
          named ▸ linked.imports decl member plain }
  fun fn member => composed _ (List.mem_map_of_mem member)

end UnitBuild

end Millipede.Link
