module

public import Millipede.Link.CanonicalRealise
public import Millipede.Link.Modules
public import Millipede.Compile.Driver
public import Millipede.Target.Target

/-!
# Composing the functions of a program, one module at a time

`UnitBuild.realises` is the theorem of one module: the code of each of its functions realises the
canonical meaning of its symbol within its declared stack and cost, when the symbols the module
imports realise theirs. It composes the module's functions with `realise_parts`, so the proof
about one function, `FnBuild.realises`, assumes only that the symbols its code calls realise
theirs. `realise_units` is the link's theorem, which discharges each module's imports by the
theorem of the earlier module that defines them.

Both theorems hold for every `ProgramCode`, the machine, the placed code, and each symbol's
address, stack, cost, signature and Core meaning. A module's theorem assumes nothing of an
imported symbol's meaning but its signature, that its results are representable and that its
calls only append events, and ties only the meanings of its own functions to their bodies.

`FnBuild.realises` joins the passes of one function: `Inline.Statement` relates the meaning of its
body to the meaning of its body after the inliner, `core_realises` gives code that realises the
latter from `Lower.Statement` and `X64.select_correct`, `realisesCore_canonical` turns the
realisation into one of the canonical meaning, and `Pending.Cost.Statement` bounds its
instructions. The callees it needs are realised twice: on the Core side by the canonical
environment, by `canonical_realises`, and on the machine by the code of each callee, which is the
hypothesis of the step.
-/

@[expose] public section

namespace Millipede.Link

open Millipede.Lower

/-! ## Realising within a cost -/

/-- Where a function's code sits: the machine, the code pieces in memory, the code's address and
the stack a call may use below its caller's `rsp`. This is data. -/
structure CodeSite where
  /-- the machine -/
  env : X64.MachEnv
  /-- the code pieces in memory -/
  code : List Backend.CodePiece
  /-- the address of the function's first instruction -/
  addr : Nat
  /-- the stack bytes a call may use, its return address included -/
  need : Nat

/-- The code at a site realises `meaning`, as `X64.Realises` says, in at most `cost` instructions
when `cost` is a number. This is a `Prop`. -/
def RealisesWithin (site : CodeSite) (cost : Option Nat)
    (meaning : BitVec 64 → Memory → World → List (BitVec 64) → Memory → CallOutcome 64 → Prop) :
    Prop :=
  ∀ (entry : X64.MachState) (rsp retAddr : BitVec 64) (args : List (BitVec 64)) (linMem : Memory)
    (hidden : Nat → Bool) (outcome : CallOutcome 64),
    X64.CodeIn site.env entry.mem site.code →
    X64.EntryOk site.addr args retAddr site.need entry rsp →
    Backend.MemView linMem entry.mem (fun a => hidden a || Backend.inRange (rsp.toNat + 8 - site.need) site.need a) →
    (∀ addr, entry.undef addr = false) →
    meaning rsp entry.mem entry.world args linMem outcome →
    ∃ (steps : Nat) (final : X64.MachState), X64.stepN site.env steps entry = some final ∧
      (X64.ExitOk entry rsp retAddr site.need hidden outcome final ∨ X64.ExitedEarly outcome final) ∧
      X64.RspWithin site.env entry steps (rsp.toNat + 8 - site.need) (rsp.toNat + 8) ∧
      ∀ bound, cost = some bound → steps ≤ bound

/-- Realising within a cost is realising. -/
theorem RealisesWithin.realises {site : CodeSite} {cost : Option Nat}
    {meaning : BitVec 64 → Memory → World → List (BitVec 64) → Memory → CallOutcome 64 → Prop}
    (within : RealisesWithin site cost meaning) :
    X64.Realises site.env site.code site.addr site.need meaning :=
  fun entry rsp retAddr args linMem hidden outcome codeIn entryOk view defined holds =>
    let ⟨steps, final, ran, exit, inside, _⟩ :=
      within entry rsp retAddr args linMem hidden outcome codeIn entryOk view defined holds
    ⟨steps, final, ran, exit, inside⟩

/-- Code that realises a Core meaning realises any meaning that gives fewer results. -/
theorem RealisesCore.mono {env : X64.MachEnv} {code : List Backend.CodePiece} {addr need : Nat}
    {cost : Option Nat} {sig : Core.Sig} {smaller larger : Core.FnMeaning}
    (sub : ∀ vals world r, smaller vals world = some r → larger vals world = some r)
    (realises : RealisesCore env code addr need cost sig larger) :
    RealisesCore env code addr need cost sig smaller :=
  fun entry rsp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents called =>
  realises entry rsp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents (sub _ _ _ called)

/-- **Code that realises a symbol's canonical meaning realises its Core meaning.** The converse of
`realisesCore_canonical`: a Core call of represented arguments is a canonical call, by
`canonical_realises`, whose outcome represents the Core result. -/
theorem canonical_realisesCore {site : CodeSite} {cost : Option Nat} {core : Core.Env}
    {sigs : String → Option Core.Sig} {sym : String} {sig : Core.Sig}
    (sigOf : sigs sym = some sig) (representable : MeaningRepresentable sig (core sym))
    (appends : ∀ args world r, core sym args world = some r → world <+: r.world)
    (realises : RealisesWithin site cost fun _ _ world args mem outcome =>
      canonicalCalls .w64 core sigs sym world args mem = some outcome) :
    RealisesCore site.env site.code site.addr site.need cost sig (core sym) := by
  intro entry rsp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents called
  obtain ⟨outcome, canonical, outRepresents⟩ :=
    canonical_realises sigOf representable appends (callStack rsp site.need) conv convOk vals
      entry.world result (args.map BitVec.toNat) linMem (fun word member => by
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
    realises entry rsp retAddr args linMem hidden outcome codeIn entryOk view defined canonical
  exact ⟨outcome, steps, final, outRepresents, ran, exit, within, fewer⟩


/-! ## What the build gives -/

/-- The setting a module's theorem holds in: the machine, the code pieces the loaded memory holds,
and for each symbol its address, the stack a call of it may use, the instructions a call of it
may take, its signature and its Core meaning. This is data. -/
structure ProgramCode where
  /-- the machine -/
  env : X64.MachEnv
  /-- the code pieces the loaded memory holds -/
  code : List Backend.CodePiece
  /-- the address of each symbol -/
  symbolAddr : String → Option Nat
  /-- the stack bytes a call of each symbol may use, its return address included -/
  symbolStack : String → Nat
  /-- the instructions a call of each symbol may take, when its declaration bounds them by a
  number -/
  symbolCost : String → Option Nat
  /-- the signature of each symbol, as its declaration states it -/
  sigs : String → Option Core.Sig
  /-- the Core meaning of each symbol, under the machine's oracle -/
  core : Core.Env

namespace ProgramCode

/-- The Core context the program's functions are evaluated in. -/
abbrev coreCtx (program : ProgramCode) : Core.Ctx :=
  { width := .w64, env := program.core, oracle := program.env.oracle }

/-- The canonical call environment of the program. -/
abbrev calls (program : ProgramCode) : CallEnv 64 :=
  canonicalCalls .w64 program.core program.sigs

/-- The meaning the canonical environment gives a symbol, as `X64.Realises` takes it. -/
abbrev canonical (program : ProgramCode) (sym : String) :
    BitVec 64 → Memory → World → List (BitVec 64) → Memory → CallOutcome 64 → Prop :=
  fun _ _ world args mem outcome => program.calls sym world args mem = some outcome

/-- Where the code of a symbol placed at `addr` sits. -/
abbrev site (program : ProgramCode) (addr : Nat) (sym : String) : CodeSite :=
  { env := program.env, code := program.code, addr, need := program.symbolStack sym }

/-- The placement of a function whose code is at `addr`, which reaches every symbol where the
program places it. -/
abbrev placementAt (program : ProgramCode) (addr : Nat) : Backend.Placement :=
  { codeBase := addr, symbolAddr := program.symbolAddr, symbolStack := program.symbolStack,
    code := program.code }

/-- A symbol realises its declaration: the code at its address realises its canonical meaning
within its stack and its cost. This is a `Prop`. -/
def Realises (program : ProgramCode) (sym : String) : Prop :=
  ∀ addr, program.symbolAddr sym = some addr →
    RealisesWithin (program.site addr sym) (program.symbolCost sym) (program.canonical sym)

/-- What a module's theorem assumes of its setting: no C entry on the machine, room for a return
address in the stack of every placed symbol, and Core meanings whose results are representable
and whose calls only append events. This is proof-only evidence. -/
structure Ok (program : ProgramCode) : Prop where
  /-- the machine has no C entries -/
  noC : ∀ addr, X64.cEntryAt program.env addr = none
  /-- a placed symbol's stack holds its return address -/
  stackRoom : ∀ sym addr, program.symbolAddr sym = some addr → 8 ≤ program.symbolStack sym
  /-- the Core meanings give representable results -/
  typed : ∀ sym sig, program.sigs sym = some sig → MeaningRepresentable sig (program.core sym)
  /-- the Core meanings only append events -/
  appends : ∀ sym args world r, program.core sym args world = some r → world <+: r.world

end ProgramCode

/-- The instructions a declaration bounds a call by, when it bounds them by a number. -/
def _root_.Millipede.Core.Decl.bound (decl : Core.Decl) : Option Nat :=
  if decl.bounded && decl.cost.terms.isEmpty then some decl.cost.const else none

/-- What the build gives for one function of a program: its source and its form after the
inliner, `lower`, the backend and selection, where its code is placed, and the facts about it that
`Inline.Statement`, `Lower.Statement` and the cost claim assume, stated against the program's
placement and meanings. This is a mix: the first eight fields are data, the rest proofs. -/
structure FnBuild (program : ProgramCode) where
  /-- the function as its module defines it -/
  src : Core.Fn
  /-- the function after the inliner -/
  core : Core.Fn
  /-- the function after `lower` -/
  flatFn : Flat.Fn
  /-- the function after the backend -/
  allocated : Lin.Fn (Lin.Loc X64.Reg)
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
  /-- its signature is its declaration's -/
  sig : program.sigs src.name = some src.sig
  /-- its symbol's meaning is its body's -/
  source : program.core src.name = src.meaning program.coreCtx
  /-- the inliner gave its body -/
  inlined : core = { src with body := Inline.inlineExp inlinable src.body }
  /-- what the inliner assumes holds -/
  inlinePremises : Inline.Premises program.coreCtx callable inlinable src
  /-- `lower` accepted it -/
  lowered : Lower.lowerFn .w64 core = .ok flatFn
  /-- the stages after `lower` accepted it and its bytes are placed -/
  compiled : FlatCompiled flatFn allocated program.env (program.placementAt addr)
  /-- its data block is aligned in its frame -/
  dataAligned : ∀ rsp : BitVec 64, (rsp.toNat + 8) % 16 = 0 →
    X64.dataAddrAt (X64.Frame.ofFn allocated) rsp % flatFn.dataAlign = 0
  /-- its data block fits the frame's -/
  dataFits : flatFn.dataBytes ≤ (X64.Frame.ofFn allocated).dataBytes
  /-- each call of a function is made at the callee's signature -/
  callSigs : ∀ sym sig, (sym, sig) ∈ callSites core.body → program.sigs sym = some sig
  /-- it calls no C function -/
  noExterns : externSites core.body = []
  /-- the model of each system call it makes agrees with Core's -/
  syscalls : ∀ number sig, (number, sig) ∈ syscallSites core.body →
    SyscallAgrees .w64 program.env.syscalls number sig
  /-- it passes the checks after the inliner -/
  checked : Check.fn .w64 (callSites core.body) core = .ok () ∧ Borrow.fn .w64 core = .ok ()
  /-- the stack its code needs is its symbol's -/
  stack : X64.stackNeed (program.placementAt addr) allocated = program.symbolStack src.name
  /-- its declaration is computed from its code and the declarations before it -/
  declared : Driver.declare X64.linuxToolchain known
    { published := src, core, model := Driver.fnCostModel X64.linuxToolchain core, allocated } =
      .ok decl
  /-- its code is no longer than its cost model allows -/
  codeLength : Driver.checkCodeLength X64.linuxToolchain
    (Driver.fnCostModel X64.linuxToolchain core) core allocated = .ok ()
  /-- its symbol's cost is its declaration's -/
  cost : program.symbolCost src.name = decl.bound
  /-- the symbols of the declarations before it have their declarations' costs -/
  knownCost : ∀ sym d, Core.Decl.find? known sym = some d → program.symbolCost sym = d.bound

/-- **The claim that a function's code keeps its declared cost.** The code of a function the build
gives, which realises its symbol's canonical meaning when the symbols its code calls realise
theirs within their declared costs, does so in at most the instructions its declaration bounds a
call by. The declaration is `Core.Fn.costBound` of the function after the inliner under the cost
model the widest type it names chooses, with each callee's declared cost in place of its name,
and the build checks that the code is no longer than the model allows for one pass over the
body. -/
def Pending.Cost.Statement : Prop :=
  ∀ (program : ProgramCode) (fn : FnBuild program), program.Ok →
    (∀ sym ∈ Backend.callSyms fn.allocated.code, program.Realises sym) →
    X64.Realises program.env program.code fn.addr (program.symbolStack fn.src.name)
      (program.canonical fn.src.name) →
    RealisesWithin (program.site fn.addr fn.src.name) (program.symbolCost fn.src.name)
      (program.canonical fn.src.name)

/-! ## One function -/

namespace FnBuild

variable {program : ProgramCode}

/-- The code of the symbols a function's code calls realises the canonical environment, as
`X64.select_correct` asks, when each of those symbols realises its declaration. -/
theorem calleesRealise (ok : program.Ok) (fn : FnBuild program)
    (callees : ∀ sym ∈ Backend.callSyms fn.allocated.code, program.Realises sym) :
    X64.CalleesRealise program.env (program.placementAt fn.addr) program.calls
      (Backend.callSyms fn.allocated.code) where
  realise sym member addr found _ := (callees sym member addr found).realises
  realiseC sym _ addr entry _ isC := by rw [ok.noC addr] at isC; cases isC
  appends _ _ _ _ _ _ called := canonicalCalls_appends called
  keepsRegions _ _ _ _ _ _ called := canonicalCalls_keepsRegions called
  stackRoom sym _ addr _ _ _ _ found _ := ok.stackRoom sym addr found

/-- What `Lower.Statement` assumes of a function holds at every entry of its code: its data
block is aligned and lies in the call's stack, its callees are realised by the canonical
environment, it calls no C function, and its system calls and checks are as the build found. -/
theorem coreCompiled (ok : program.Ok) (fn : FnBuild program) :
    CoreCompiled program.coreCtx fn.core fn.flatFn fn.allocated program.env
      (program.placementAt fn.addr) program.calls where
  lowered := fn.lowered
  compiled := fn.compiled
  premises rsp aligned room := {
    sameWidth := rfl
    sameOracle := rfl
    placed := ⟨fn.dataAligned rsp aligned, fun a above below =>
      dataBlock_in_callStack (stackBytes_le_stackNeed _ fn.allocated) room above
        (by have := fn.dataFits; omega)⟩
    callees := fun sym sig member =>
      canonical_realises (fn.callSigs sym sig member) (ok.typed sym sig (fn.callSigs sym sig member))
        (ok.appends sym) _
    externs := fun sym sig member => by rw [fn.noExterns] at member; cases member
    syscalls := fn.syscalls
    checked := fn.checked }

/-- A call of a function's source meaning that gives a result gives the same result in the
meaning of its body after the inliner, by `Inline.Statement`. -/
theorem source_inlined (inline : Inline.Statement) (fn : FnBuild program) {vals : List Core.Val}
    {world : World} {r : Core.CallResult} (called : program.core fn.src.name vals world = some r) :
    fn.core.meaning program.coreCtx vals world = some r := by
  rw [fn.source] at called
  have same := inline program.coreCtx fn.callable fn.inlinable fn.src vals world r
    fn.inlinePremises called
  rw [← fn.inlined] at same
  cases inlinedCall : fn.core.meaning program.coreCtx vals world with
  | none => rw [inlinedCall] at same; cases same
  | some r' =>
    rw [inlinedCall] at same
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at same
    obtain ⟨result, finals, world'⟩ := same
    cases r; cases r'
    simp_all

/-- **One function realises its declaration** when the symbols its code calls realise theirs.
`core_realises` gives code that realises the meaning of its body after the inliner, which gives
at least the results of its source meaning by `source_inlined`; `realisesCore_canonical` turns
that into a realisation of its canonical meaning, and `Pending.Cost.Statement` bounds its
instructions. -/
theorem realises (lower : Lower.Statement) (inline : Inline.Statement)
    (cost : Pending.Cost.Statement) (ok : program.Ok) (fn : FnBuild program)
    (callees : ∀ sym ∈ Backend.callSyms fn.allocated.code, program.Realises sym) :
    program.Realises fn.src.name := by
  intro addr found
  have sameAddr : addr = fn.addr := Option.some.inj (found.symm.trans fn.placed)
  subst sameAddr
  have core := core_realises lower (fn.coreCompiled ok) (fn.calleesRealise ok callees)
  have sameSig : fn.core.sig = fn.src.sig := by rw [fn.inlined]
  rw [sameSig, fn.stack] at core
  have source := RealisesCore.mono (smaller := program.core fn.src.name)
    (fun _ _ _ called => fn.source_inlined inline called) core
  exact cost program fn ok callees (realisesCore_canonical fn.sig (ok.typed _ _ fn.sig) source)

end FnBuild

/-! ## One module, and the link -/

/-- What the build gives for one module: the declarations it was compiled against, and its
functions in order, each of whose code calls only functions before it in the module and the
imports, and each of whose bodies the inliner rewrote from the bodies the imports publish and the
`inline` functions before it. This is a mix: the first two fields are data, the rest proofs. -/
structure UnitBuild (program : ProgramCode) where
  /-- the declarations the module was compiled against -/
  imports : List Core.Decl
  /-- the module's functions, in order -/
  fns : List (FnBuild program)
  /-- each function's code calls a function before it or an import -/
  calls : ∀ (index : Nat) (fn : FnBuild program), fns[index]? = some fn →
    ∀ sym ∈ Backend.callSyms fn.allocated.code,
      (∃ earlier < index, (fns[earlier]?.map (·.src.name)) = some sym) ∨
        ∃ decl ∈ imports, decl.name = sym
  /-- the inliner saw only the published bodies of the imports and the `inline` functions before -/
  inlinable : ∀ (index : Nat) (fn : FnBuild program), fns[index]? = some fn →
    fn.inlinable = Inline.visible imports ((fns.take index).map (·.src))

/-- **The theorem of one module.** Every function of a module realises its declaration when the
symbols the module imports realise theirs. The proof is `realise_parts` over the module's
functions, with the imports trusted and `FnBuild.realises` as the step of each function. -/
theorem UnitBuild.realises (lower : Lower.Statement) (inline : Inline.Statement)
    (cost : Pending.Cost.Statement) {program : ProgramCode} (ok : program.Ok)
    (unit : UnitBuild program)
    (imports : ∀ decl ∈ unit.imports, program.Realises decl.name) :
    ∀ fn ∈ unit.fns, program.Realises fn.src.name := by
  let parts : List PartInfo := unit.fns.map fun fn => ⟨fn.src.name, Backend.callSyms fn.allocated.code⟩
  have composed := realise_parts (Realises := program.Realises)
    (trusted := fun sym => ∃ decl ∈ unit.imports, decl.name = sym) (parts := parts)
    { inOrder := fun index part found sym member => by
        simp only [parts, List.getElem?_map, Option.map_eq_some_iff] at found
        obtain ⟨fn, fnFound, rfl⟩ := found
        rcases unit.calls index fn fnFound sym member with ⟨earlier, lt, defines⟩ | imported
        · exact Or.inr ⟨earlier, lt, by simpa [parts, List.getElem?_map, Option.map_map] using defines⟩
        · exact Or.inl imported
      part := fun part member callees => by
        obtain ⟨fn, _, rfl⟩ := List.mem_map.mp member
        exact fn.realises lower inline cost ok callees
      trustedRealise := fun _ ⟨decl, member, named⟩ => named ▸ imports decl member }
  exact fun fn member => composed _ (List.mem_map_of_mem member)

/-- **The link composes the theorems of the modules.** When each declaration a module imports is
that of a function of an earlier module, every function of every module realises its declaration.
The proof is by induction on a module's position: each import is discharged by the theorem of
the earlier module that defines it. -/
theorem realise_units (lower : Lower.Statement) (inline : Inline.Statement)
    (cost : Pending.Cost.Statement) {program : ProgramCode} (ok : program.Ok)
    {units : List (UnitBuild program)}
    (importsEarlier : ∀ (index : Nat) (unit : UnitBuild program), units[index]? = some unit →
      ∀ decl ∈ unit.imports, ∃ earlier < index, ∃ unit', units[earlier]? = some unit' ∧
        ∃ fn ∈ unit'.fns, fn.src.name = decl.name) :
    ∀ unit ∈ units, ∀ fn ∈ unit.fns, program.Realises fn.src.name := by
  -- every function of a module at a position below `bound` realises its declaration
  have below : ∀ (bound index : Nat) (unit : UnitBuild program), index < bound →
      units[index]? = some unit → ∀ fn ∈ unit.fns, program.Realises fn.src.name := by
    intro bound
    induction bound with
    | zero => intro _ _ lt; omega
    | succ bound ih =>
      intro index unit lt found
      apply unit.realises lower inline cost ok
      intro decl member
      obtain ⟨earlier, lt', unit', found', fn, fnMember, named⟩ :=
        importsEarlier index unit found decl member
      exact named ▸ ih earlier unit' (by omega) found' fn fnMember
  intro unit member
  obtain ⟨index, found⟩ := List.getElem?_of_mem member
  exact below (index + 1) index unit (by omega) found

end Millipede.Link
