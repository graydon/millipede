module

public import Millipede.Link.CanonicalRealise
public import Millipede.Link.Modules
public import Millipede.Link.Steps
public import Millipede.Target.Target
public import Millipede.Compile.BorrowSoundCall

/-!
# Composing the functions of a program, one module at a time

`UnitBuild.realises` is the theorem of one module: each of its functions realises its symbol's
declaration, as `ProgramCode.Realises` says, when the declarations the module is compiled against
are realised. It composes the module's functions with `realise_parts`, so the proof about one
function, `FnBuild.realises`, assumes only that the symbols the function calls realise theirs.

To realise a declaration is to have code at the symbol's address that realises the symbol's
canonical meaning within its declared stack and cost, and a Core meaning whose results are
representable and whose calls only append events. Both theorems hold for every `ProgramCode`, the
machine, the placed code, and each symbol's address, stack, cost, signature and Core meaning.
Their premises speak only of the symbols a function or module calls and of the module's own
functions: of a callee a function assumes only that it realises its declaration, and it concludes
the same of itself, so a module's conclusions discharge the premises of the modules that import
it, as `realise_steps` composes them.

`FnBuild.realises` joins the passes of one function: `Inline.Statement` relates the meaning of its
body to the meaning of its body after the inliner, `core_realises` gives code that realises the
latter from `Lower.Statement` and `X64.select_correct`, `realisesCore_canonical` turns the
realisation into one of the canonical meaning, and `Pending.Cost.Statement` bounds its
instructions. `Pending.Typed.Statement` gives the representable results of its meaning from those
of its callees. The callees it needs are realised twice: on the Core side by the canonical
environment, by `canonical_realises`, and on the machine by the code of each callee.

`UnitBuild.fnFacts` gives each function what the compile of its module checked: the checks after
the inliner, and, when the link leaves the unit no C function, no call of C.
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

/-- Arguments that words and memory represent hold no reference, because each has an
encoding. -/
theorem argsView_refFree {mem : Memory} :
    ∀ {classes : List ParamClass} {tys : List Core.Ty} {vals : List Core.Val} {words : List Nat},
      (argsView .w64 mem classes tys vals words).represents = true →
      ∀ v ∈ vals, Borrow.NoAlias.refFree v = true
  | [], [], [], [], _ | [], [], [], _ :: _, _ => by simp
  | cls :: classes, ty :: tys, v :: vals, words, h => by
    simp only [argsView, Bool.and_eq_true] at h
    refine List.forall_mem_cons.mpr ⟨?_, argsView_refFree h.2⟩
    have here := h.1
    unfold paramView at here
    split at here
    · simp only [beq_iff_eq] at here; subst here; rfl
    all_goals (repeat' split at here) <;>
      first
      | exact Borrow.NoAlias.encode_refFree _ _ _ _ (by assumption)
      | cases here
  | [], [], _ :: _, _, h | [], _ :: _, _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => by simp [argsView] at h

theorem callView_refFree {sig : Core.Sig} {conv : Convention} {vals : List Core.Val}
    {words : List Nat} {mem : Memory} (represents : (callView .w64 sig conv vals words mem).represents = true) :
    ∀ v ∈ vals, Borrow.NoAlias.refFree v = true := by
  simp only [callView, Bool.and_eq_true] at represents
  exact argsView_refFree represents.1.1.2

/-- Code that realises a Core meaning realises any meaning that gives fewer results from
arguments without references, which are all a represented call passes. -/
theorem RealisesCore.mono {env : X64.MachEnv} {code : List Backend.CodePiece} {addr need : Nat}
    {cost : Option Nat} {sig : Core.Sig} {smaller larger : Core.FnMeaning}
    (sub : ∀ vals world r, (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
      smaller vals world = some r → larger vals world = some r)
    (realises : RealisesCore env code addr need cost sig larger) :
    RealisesCore env code addr need cost sig smaller :=
  fun entry rsp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents called =>
  realises entry rsp retAddr args linMem hidden conv vals result codeIn entryOk view defined convOk
    represents (sub _ _ _ (callView_refFree represents) called)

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

/-- **A symbol realises its declaration**: where it is placed, its code realises its canonical
meaning within its stack and its cost, no C entry sits there, and its stack holds its return
address; and its Core meaning gives representable results and only appends events. This is
proof-only evidence about one symbol. -/
structure Realises (program : ProgramCode) (sym : String) : Prop where
  /-- its code realises its canonical meaning within its stack and its cost -/
  code : ∀ addr, program.symbolAddr sym = some addr →
    RealisesWithin (program.site addr sym) (program.symbolCost sym) (program.canonical sym)
  /-- no C entry sits at its address -/
  noC : ∀ addr, program.symbolAddr sym = some addr → X64.cEntryAt program.env addr = none
  /-- its stack holds its return address -/
  stackRoom : ∀ addr, program.symbolAddr sym = some addr → 8 ≤ program.symbolStack sym
  /-- its Core meaning gives representable results -/
  typed : ∀ sig, program.sigs sym = some sig → MeaningRepresentable sig (program.core sym)
  /-- its Core meaning only appends events -/
  appends : ∀ args world r, program.core sym args world = some r → world <+: r.world
  /-- its Core meaning gives back no reference when passed none -/
  refFree : Inline.RefFree (program.core sym)

end ProgramCode

/-- The instructions a declaration bounds a call by, when it bounds them by a number. -/
def _root_.Millipede.Core.Decl.bound (decl : Core.Decl) : Option Nat :=
  if decl.bounded && decl.cost.terms.isEmpty then some decl.cost.const else none

/-- A meaning that gives fewer results than one whose results are representable, from arguments
without references, gives representable results. -/
theorem MeaningRepresentable.mono {sig : Core.Sig} {smaller larger : Core.FnMeaning}
    (sub : ∀ vals world r, (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
      smaller vals world = some r → larger vals world = some r)
    (representable : MeaningRepresentable sig larger) : MeaningRepresentable sig smaller :=
  fun call same ok world r called =>
    representable call same ok world r (sub _ _ _ (callView_refFree ok.represents) called)

/-- What the build gives for one function of a program: its source and its form after the
inliner, `lower`, the backend and selection, where its code is placed, and the facts about it that
`Inline.Statement`, `Lower.Statement` and the cost claim assume, stated against the program's
placement and meanings. This is a mix: the first nine fields are data, the rest proofs. -/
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
  /-- no C entry sits at its address -/
  noCEntry : X64.cEntryAt program.env addr = none
  /-- its signature is its declaration's -/
  sig : program.sigs src.name = some src.sig
  /-- the inliner gave its body -/
  inlined : core = { src with body := Inline.inlineExp inlinable src.body }
  /-- its symbol gives each `inline` function it calls the meaning of that function's body -/
  envMeans : ∀ g ∈ Inline.callees inlinable src, program.core g.name = g.meaning program.coreCtx
  /-- each `inline` function it calls passes the checks -/
  inlinableChecked : ∀ g ∈ Inline.callees inlinable src, Inline.checked .w64 callable g
  /-- it passes the checks as its module defines it -/
  fnChecked : Inline.checked .w64 callable src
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

/-- The symbols a function calls, on the machine and in its body after and before the inliner,
whose declarations its theorem assumes realised. -/
def FnBuild.calls {program : ProgramCode} (fn : FnBuild program) : List String :=
  Backend.callSyms fn.allocated.code ++ (fn.core.body.callees ++ (fn.src.body.callees ++
    (Inline.callees fn.inlinable fn.src).flatMap (·.body.callees)))

/-- What the compile of a function's module and the link give one function beyond its build: its
symbol means its body, it calls no C function, after the inliner it passes the checks, and the
machine's model of each system call it makes agrees with Core's. This is proof-only evidence,
which `UnitBuild.fnFacts` proves. -/
structure FnFacts (program : ProgramCode) (fn : FnBuild program) : Prop where
  /-- its symbol's meaning is its body's -/
  source : program.core fn.src.name = fn.src.meaning program.coreCtx
  /-- it calls no C function -/
  noExterns : externSites fn.core.body = []
  /-- it passes the checks after the inliner -/
  checked : Check.fn .w64 (callSites fn.core.body) fn.core = .ok () ∧
    Borrow.fn .w64 fn.core = .ok ()
  /-- the model of each system call it makes agrees with Core's -/
  syscalls : ∀ number sig, (number, sig) ∈ syscallSites fn.core.body →
    SyscallAgrees .w64 program.env.syscalls number sig

/-- **The claim that a function's code keeps its declared cost.** The code of a function the build
gives, which realises its symbol's canonical meaning when the symbols it calls realise their
declarations, does so in at most the instructions its declaration bounds a call by. The
declaration is `Core.Fn.costBound` of the function after the inliner under the cost model the
widest type it names chooses, with each callee's declared cost in place of its name, and the build
checks that the code is no longer than the model allows for one pass over the body. -/
def Pending.Cost.Statement : Prop :=
  ∀ (program : ProgramCode) (fn : FnBuild program), FnFacts program fn →
    (∀ sym ∈ fn.calls, program.Realises sym) →
    X64.Realises program.env program.code fn.addr (program.symbolStack fn.src.name)
      (program.canonical fn.src.name) →
    RealisesWithin (program.site fn.addr fn.src.name) (program.symbolCost fn.src.name)
      (program.canonical fn.src.name)

/-- **The claim that checked functions give representable results.** A function that passes the
checks, with the signatures of its own calls, gives only results a call can write as its outcome
when the functions it calls do at the signatures it calls them at: evaluation keeps the types the
checks give the body, so final values and the result encode at the sizes of their spans. -/
def Pending.Typed.Statement : Prop :=
  ∀ (ctx : Core.Ctx) (f : Core.Fn), ctx.width = .w64 →
    Check.fn .w64 (callSites f.body) f = .ok () ∧ Borrow.fn .w64 f = .ok () →
    (∀ sym sig, (sym, sig) ∈ callSites f.body → MeaningRepresentable sig (ctx.env sym)) →
    (∀ sym ∈ f.body.callees, Inline.RefFree (ctx.env sym)) →
    MeaningRepresentable f.sig (f.meaning ctx) ∧ Inline.RefFree (f.meaning ctx)

/-- The claims one function's theorem rests on. This is proof-only evidence. -/
structure FnClaims : Prop where
  /-- `lower` keeps meanings -/
  lower : Lower.Statement
  /-- the inliner keeps meanings -/
  inline : Inline.Statement
  /-- code keeps its declared cost -/
  cost : Pending.Cost.Statement
  /-- checked functions give representable results -/
  typed : Pending.Typed.Statement

/-! ## One function -/

namespace FnBuild

variable {program : ProgramCode}

/-- The code of the symbols a function's code calls realises the canonical environment, as
`X64.select_correct` asks, when each of those symbols realises its declaration. -/
theorem calleesRealise (fn : FnBuild program) (callees : ∀ sym ∈ fn.calls, program.Realises sym) :
    X64.CalleesRealise program.env (program.placementAt fn.addr) program.calls
      (Backend.callSyms fn.allocated.code) where
  realise sym member addr found _ :=
    ((callees sym (List.mem_append_left _ member)).code addr found).realises
  realiseC sym member addr entry found isC := by
    rw [(callees sym (List.mem_append_left _ member)).noC addr found] at isC; cases isC
  appends _ _ _ _ _ _ called := canonicalCalls_appends called
  keepsRegions _ _ _ _ _ _ called := canonicalCalls_keepsRegions called
  stackRoom sym member addr _ _ _ _ found _ :=
    (callees sym (List.mem_append_left _ member)).stackRoom addr found

/-- A symbol a function's body calls after the inliner is among the symbols it calls. -/
theorem mem_calls_of_callSites (fn : FnBuild program) {sym : String} {sig : Core.Sig}
    (member : (sym, sig) ∈ callSites fn.core.body) : sym ∈ fn.calls :=
  List.mem_append_right _ (List.mem_append_left _ (Driver.mem_callees_of_callSites member))

/-- What `Lower.Statement` assumes of a function holds at every entry of its code: its data
block is aligned and lies in the call's stack, its callees are realised by the canonical
environment, it calls no C function, and its system calls and checks are as the build found. -/
theorem coreCompiled (fn : FnBuild program) (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.calls, program.Realises sym) :
    CoreCompiled program.coreCtx fn.core fn.flatFn fn.allocated program.env
      (program.placementAt fn.addr) program.calls where
  lowered := fn.lowered
  compiled := fn.compiled
  premises rsp aligned room := {
    sameWidth := rfl
    sameOracle := rfl
    placed := ⟨fn.dataAligned rsp aligned, fun a above below =>
      dataBlock_in_callStack (stackBytes_le_stackNeed _ fn.allocated) room above
        (by have := fn.dataFits; omega), by
      have := dataBlock_below (stackBytes_le_stackNeed _ fn.allocated) room
      have := fn.dataFits
      simp only [Core.Width.w64]; omega⟩
    callees := fun sym sig member =>
      have callee := callees sym (fn.mem_calls_of_callSites member)
      canonical_realises (fn.callSigs sym sig member)
        (callee.typed sig (fn.callSigs sym sig member)) callee.appends _
    externs := fun sym sig member => by rw [facts.noExterns] at member; cases member
    syscalls := facts.syscalls
    checked := facts.checked
    calleesRefFree := fun sym member =>
      (callees sym (List.mem_append_right _ (List.mem_append_left _ member))).refFree }

/-- **One function realises its declaration** when the symbols it calls realise theirs.
`core_realises` gives code that realises the meaning of its body after the inliner, which gives
at least the results of its source meaning by `Inline.Statement`; `realisesCore_canonical` turns
that into a realisation of its canonical meaning, and `Pending.Cost.Statement` bounds its
instructions. Its meaning gives representable results and no reference when passed none by
`Pending.Typed.Statement`, and only appends events by `Core.Fn.meaning_world`, each from its
callees'. -/
theorem realises (claims : FnClaims) (fn : FnBuild program) (facts : FnFacts program fn)
    (callees : ∀ sym ∈ fn.calls, program.Realises sym) :
    program.Realises fn.src.name := by
  have sameSig : fn.core.sig = fn.src.sig := by rw [fn.inlined]
  -- a call of its source meaning gives the same result after the inliner
  have inlined : ∀ vals world r, (∀ v ∈ vals, Borrow.NoAlias.refFree v = true) →
      program.core fn.src.name vals world = some r →
      fn.core.meaning program.coreCtx vals world = some r := by
    intro vals world r free called
    rw [facts.source] at called
    have same := claims.inline program.coreCtx fn.callable fn.inlinable fn.src vals world r
      ⟨fn.envMeans, fn.inlinableChecked, fn.fnChecked, fun sym member =>
        (callees sym (List.mem_append_right _ (List.mem_append_right _
          (by simpa using member)))).refFree⟩ free called
    rw [← fn.inlined] at same
    cases inlinedCall : fn.core.meaning program.coreCtx vals world with
    | none => simp_all
    | some r' => cases r; cases r'; simp_all
  -- the meaning of the body after the inliner gives representable results and no reference
  have coreTyped := claims.typed program.coreCtx fn.core rfl facts.checked
    (fun sym sig member =>
      (callees sym (fn.mem_calls_of_callSites member)).typed sig (fn.callSigs sym sig member))
    (fun sym member => (callees sym (List.mem_append_right _ (List.mem_append_left _ member))).refFree)
  rw [sameSig] at coreTyped
  have typed : MeaningRepresentable fn.src.sig (program.core fn.src.name) :=
    coreTyped.1.mono inlined
  -- its meaning only appends events, as its callees' do
  have appends : ∀ args world r, program.core fn.src.name args world = some r →
      world <+: r.world := fun _ _ _ called =>
    Core.Fn.meaning_world (f := fn.src) (fun sym member =>
      (callees sym (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ member)))).appends)
      (by rw [facts.source] at called; exact called)
  refine ⟨fun addr found => ?_, fun addr found => ?_, fun addr found => ?_,
    fun sig found => ?_, appends, fun passed world r free called =>
      coreTyped.2 passed world r free (inlined passed world r free called)⟩
  · -- its code, by the passes and the cost claim
    have sameAddr : addr = fn.addr := Option.some.inj (found.symm.trans fn.placed)
    subst sameAddr
    have core := core_realises claims.lower (fn.coreCompiled facts callees)
      (fn.calleesRealise callees)
    rw [sameSig, fn.stack] at core
    have source := RealisesCore.mono (smaller := program.core fn.src.name) inlined core
    exact claims.cost program fn facts callees (realisesCore_canonical fn.sig typed source)
  · rw [Option.some.inj (found.symm.trans fn.placed)]; exact fn.noCEntry
  · rw [← fn.stack]
    have := stackBytes_le_stackNeed (program.placementAt fn.addr) fn.allocated
    simp only [Backend.Frame.stackBytes] at this
    omega
  · rw [Option.some.inj (found.symm.trans fn.sig)]
    exact typed

end FnBuild

/-! ## One module -/

/-- What the build gives for one module: its compile, what its compile gives up to the object,
and its functions in order, each the module's function and its form after the Core passes, each
calling only functions before it in the module and the declarations the module is compiled
against, and each inlined from the bodies those declarations publish and the `inline` functions
before it. This is a mix: the first two fields and `fns` are data, the rest proofs. -/
structure UnitBuild (program : ProgramCode) where
  /-- the module's compile -/
  step : CompileStep
  /-- what its compile gives up to the object -/
  parts : Driver.UnitParts X64.linuxToolchain
  /-- the compile up to the object gives it -/
  partsOk : Driver.compileUnitParts X64.linuxToolchain step.imports step.module = .ok parts
  /-- the module's functions, in order -/
  fns : List (FnBuild program)
  /-- they are the module's functions that are not generic -/
  srcs : fns.map (·.src) = step.module.fns.filter (·.params.isEmpty)
  /-- each function's form after the Core passes is one of the module after them -/
  cores : ∀ fn ∈ fns, fn.core ∈ parts.rewritten.fns
  /-- each function calls a function before it, a declaration of the compile or a C function the
  unit lists -/
  calls : ∀ (index : Nat) (fn : FnBuild program), fns[index]? = some fn →
    ∀ sym ∈ fn.calls,
      (∃ earlier < index, (fns[earlier]?.map (·.src.name)) = some sym) ∨
        (∃ decl ∈ step.imports, decl.name = sym) ∨ sym ∈ step.unit.cImports
  /-- the inliner saw only the published bodies of the imports and the `inline` functions before -/
  inlinable : ∀ (index : Nat) (fn : FnBuild program), fns[index]? = some fn →
    fn.inlinable = Inline.visible step.imports ((fns.take index).map (·.src))

/-- What the Core meanings of a program give one module: the symbol of each of its functions
means the function, and the symbol of each body a declaration of its compile publishes means the
body. This is proof-only evidence about the module's own symbols and the bodies it may inline. -/
structure UnitMeans (program : ProgramCode) (step : CompileStep) : Prop where
  /-- each function's symbol means the function -/
  own : ∀ f ∈ step.module.fns, program.core f.name = f.meaning program.coreCtx
  /-- each published body's symbol means the body -/
  published : ∀ decl ∈ step.imports, ∀ body, decl.inlineBody = some body →
    program.core body.name = body.meaning program.coreCtx

/-- What the link gives the theorem of one module, of its own symbols and the declarations it is
compiled against: the module compiles to its unit, the unit calls no C function, the module's
symbols mean its functions, and each declaration of the compile is realised. This is proof-only
evidence. -/
structure UnitLinked (program : ProgramCode) (step : CompileStep) : Prop where
  /-- the module compiles to its unit -/
  compiled : Driver.compileUnit X64.linuxToolchain step.imports step.module = .ok step.unit
  /-- the unit calls no C function -/
  noC : step.unit.cImports = []
  /-- the machine's system calls are the toolchain's -/
  syscalls : program.env.syscalls = X64.linuxToolchain.syscalls
  /-- the module's symbols mean its functions -/
  means : UnitMeans program step
  /-- each declaration of the compile is realised -/
  imports : ∀ decl ∈ step.imports, program.Realises decl.name

namespace UnitBuild

variable {program : ProgramCode}

/-- **What a module's compile and the link give each of its functions**: its symbol means its
body, after the inliner it passes the checks, which the compile checks again, and it calls no C
function, because the unit lists none. -/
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
          noExterns := Driver.compileUnit_cImports linked.compiled unit.partsOk linked.noC fn.core
            rewritten
          checked := checked }

/-- **The theorem of one module.** Every function of a module realises its declaration when the
declarations the module is compiled against are realised. The proof is `realise_parts` over the
module's functions, with the declarations trusted and `FnBuild.realises` as the step of each
function. -/
theorem realises (claims : FnClaims) (unit : UnitBuild program)
    (linked : UnitLinked program unit.step) :
    ∀ fn ∈ unit.fns, program.Realises fn.src.name := by
  let parts : List PartInfo := unit.fns.map fun fn => ⟨fn.src.name, fn.calls⟩
  have composed := realise_parts (Realises := program.Realises)
    (trusted := fun sym => ∃ decl ∈ unit.step.imports, decl.name = sym) (parts := parts)
    { inOrder := fun index part found sym member => by
        simp only [parts, List.getElem?_map, Option.map_eq_some_iff] at found
        obtain ⟨fn, fnFound, rfl⟩ := found
        rcases unit.calls index fn fnFound sym member with
          ⟨earlier, lt, defines⟩ | imported | listed
        · exact Or.inr ⟨earlier, lt, by
            simpa [parts, List.getElem?_map, Option.map_map] using defines⟩
        · exact Or.inl imported
        · rw [linked.noC] at listed; cases listed
      part := fun part member callees => by
        obtain ⟨fn, fnMember, rfl⟩ := List.mem_map.mp member
        exact fn.realises claims (unit.fnFacts linked fn fnMember) callees
      trustedRealise := fun _ ⟨decl, member, named⟩ => named ▸ linked.imports decl member }
  exact fun fn member => composed _ (List.mem_map_of_mem member)

end UnitBuild

end Millipede.Link
