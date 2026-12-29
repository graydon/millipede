module

public import Millipede.Link.Determined

/-!
# The canonical environment realises, and is realised

The functions of a program are composed in the canonical call environment, `canonicalCalls`.
This file proves the two facts that composition needs of it, one for each side of a call.

`canonical_realises` is the caller's side: the canonical environment realises the Core meaning
of every callee whose results are representable and whose calls only append events, as
`Lower.Statement` assumes of a function's callees. `realisesCore_canonical` is the callee's side:
code that realises a Core meaning, as `RealisesCore` says, realises the canonical meaning of its
symbol, as `SelTarget.Realises` asks of a callee in `SelTarget.CalleesRealise`. Both rest on
`canonical_represents` and `represents_agree`.
-/

namespace Millipede.Link

open Millipede.Lower

/-- A Core meaning of a function of signature `sig` gives only results that a call can write as
its outcome: whatever it gives back for a well-formed call is `Representable`. This is a `Prop`. -/
@[expose]
public def MeaningRepresentable (sig : Core.Sig) (meaning : Core.FnMeaning)
    (width : Core.Width := .w64) : Prop :=
  ∀ call : CallSite,
    call.sig = sig →
      call.Ok width →
      ∀ (world : World) (r : Core.CallResult),
        meaning call.vals world = some r → Representable call r width

/-- The class of a parameter passed as a word gives the parameter type's size. -/
public theorem ParamClass.ofTy_word {width : Core.Width} {index : Nat} {ty : Core.Ty} {bytes : Nat}
    (h : ParamClass.ofTy width index ty = .ok (.word bytes)) : bytes = ty.size width := by
  unfold ParamClass.ofTy at h
  dsimp only at h
  split at h
  · cases h
  · injection h with h
    split at h <;> cases h
    rfl
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h
    · cases h
    · split at h
      · cases h
        rfl
      · cases h

/-- Every word class the convention gives a list of parameters has its parameter type's size. -/
theorem paramClasses_word_sizes {width : Core.Width} :
    ∀ {index : Nat} {tys : List Core.Ty} {classes : List ParamClass},
      paramClasses width index tys = .ok classes →
        ∀ bytes ty, (ParamClass.word bytes, ty) ∈ classes.zip tys → bytes = ty.size width
  | _, [], classes, h, bytes, ty, member => by
    simp only [paramClasses, Except.ok.injEq] at h
    subst h
    cases member
  | index, ty :: tys, classes, h, bytes, ty', member => by
    obtain ⟨cls, tail, consOk⟩ := paramClasses_cons h
    rw [consOk.eq] at member
    rcases List.mem_cons.mp member with same | later
    · simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ParamClass.ofTy_word consOk.headOk
    · exact paramClasses_word_sizes consOk.tailOk bytes ty' later

/-- Numbers below a machine word made words and read back are the numbers. -/
theorem map_toNat_ofNat {wordBits : Nat} :
    ∀ {words : List Nat},
      (∀ word ∈ words, word < 2 ^ wordBits) →
        (words.map (BitVec.ofNat wordBits)).map BitVec.toNat = words
  | [], _ => rfl
  | word :: _, small => by
    simp only [List.map_cons, List.cons.injEq, BitVec.toNat_ofNat]
    exact
      ⟨Nat.mod_eq_of_lt (small word List.mem_cons_self),
        map_toNat_ofNat fun w m => small w (List.mem_cons_of_mem _ m)⟩

/-- A call of the canonical environment that gives an outcome: the symbol's signature and its
convention, the Core arguments its words represent, and the Core result whose canonical outcome
it is. This is proof-only evidence. -/
structure CanonicalCall (core : Core.Env) (sigs : String → Option Core.Sig) (sym : String)
    (world : World) (call : CallSite) (width : Core.Width := .w64)
    (outcome : CallOutcome width.bits) : Prop where
  /-- the symbol's signature is the call's -/
  sig : sigs sym = some call.sig
  /-- the call is well formed -/
  ok : call.Ok width
  /-- the Core result of the call -/
  result :
    ∃ r,
      core sym call.vals world = some r ∧
        world <+: r.world ∧
        canonicalOutcome width call.sig call.conv call.words call.mem (call.view width).spans r =
          some outcome

/-- The signature, calling convention, and decoded Core arguments of a successful canonical call.
This is data. -/
private structure CanonicalCallArgs where
  /-- the callee's signature -/
  sig : Core.Sig
  /-- the calling convention for `sig` -/
  conv : Convention
  /-- the decoded Core argument values -/
  vals : List Core.Val

/-- Inputs for a `canonicalCalls` query. This is data. -/
private structure CanonicalQuery (width : Core.Width) where
  /-- the Core environment -/
  core : Core.Env
  /-- the signature table -/
  sigs : String → Option Core.Sig
  /-- the called symbol -/
  sym : String
  /-- the world at entry -/
  world : World
  /-- the argument words -/
  args : List (BitVec width.bits)
  /-- the memory at entry -/
  mem : Memory
  /-- the returned canonical outcome -/
  outcome : CallOutcome width.bits

/-- What a call of the canonical environment that gives an outcome is. -/
private theorem canonicalCalls_call {width : Core.Width} (q : CanonicalQuery width)
    (called : canonicalCalls width q.core q.sigs q.sym q.world q.args q.mem = some q.outcome) :
    ∃ parsed : CanonicalCallArgs,
      CanonicalCall q.core q.sigs q.sym q.world
        ⟨parsed.sig, parsed.conv, q.args.map BitVec.toNat, q.mem, parsed.vals⟩ width q.outcome := by
  simp only [canonicalCalls, bind, Option.bind_eq_some_iff] at called
  obtain ⟨sig, sigOk, afterSig⟩ := called
  obtain ⟨conv, convOk, afterConv⟩ := afterSig
  obtain ⟨vals, -, afterDecode⟩ := afterConv
  have convIs : Convention.ofSig width sig = .ok conv := by
    revert convOk
    cases Convention.ofSig width sig <;> simp [Except.toOption]
  split at afterDecode
  · cases afterDecode
  · rename_i represents
    simp only [Option.bind_eq_some_iff] at afterDecode
    obtain ⟨r, hCore, afterCore⟩ := afterDecode
    split at afterCore
    · cases afterCore
    · rename_i extending
      refine
        ⟨⟨sig, conv, vals⟩, sigOk, ⟨convIs, map_toNat_lt q.args, by simpa using represents⟩, r,
          hCore, by simpa [List.isPrefixOf_iff_prefix] using extending, afterCore⟩

/-- A symbol in a Core environment together with its declared signature and proof that its meaning
produces representable outcomes. This is a mix: the first three fields are data, and the last two
are proof-only evidence. -/
public structure CanonicalSymbol (width : Core.Width) (sig : Core.Sig) where
  /-- the Core function environment -/
  core : Core.Env
  /-- the declared signature table -/
  sigs : String → Option Core.Sig
  /-- the symbol name -/
  sym : String
  /-- `sigs` maps `sym` to `sig` -/
  sigOf : sigs sym = some sig
  /-- every well-formed call of `core sym` yields a representable outcome -/
  representable : MeaningRepresentable sig (core sym) width

/-- The canonical environment realises the Core meanings. For a symbol whose signature is `sig`
and whose Core meaning gives representable results and only appends events, the meaning the
canonical environment gives the symbol realises its Core meaning, for every free stack, as
`Lower.Realises` says. The canonical call reads the arguments back, by
`decodeArgs_of_represents`, runs the Core meaning and builds its outcome, which represents the
result by `canonical_represents`. -/
public theorem canonical_realises {width : Core.Width} {sig : Core.Sig}
    (symbol : CanonicalSymbol width sig)
    (appends : ∀ args world r, symbol.core symbol.sym args world = some r → world <+: r.world)
    (free : Nat → Bool) :
    Lower.Realises width free sig (symbol.core symbol.sym) fun world words mem out =>
      canonicalCalls width symbol.core symbol.sigs symbol.sym world
          (words.map (BitVec.ofNat width.bits)) mem =
        some out := by
  intro conv convOk vals world r words mem small represents _ called
  let call : CallSite := ⟨sig, conv, words, mem, vals⟩
  have ok : call.Ok width := ⟨convOk, small, represents⟩
  have repr := symbol.representable call rfl ok world r called
  obtain ⟨writes⟩ := repr.writes ok
  obtain ⟨results, outcomeIs, -⟩ := canonicalOutcome_eq ⟨call, r, ok, repr⟩ writes.finalsOk
  refine ⟨_, ?_, canonical_represents ⟨call, r, ok, repr⟩ free outcomeIs⟩
  have decoded : decodeArgs width mem conv.params sig.params (paramWords conv words) = some vals :=
    decodeArgs_of_represents (paramClasses_word_sizes (Convention.ofSig_ok convOk).1)
      (call.view_facts represents).2.1
  have extending : world.isPrefixOf r.world = true := by
    simpa [List.isPrefixOf_iff_prefix] using appends vals world r called
  simp only [canonicalCalls, symbol.sigOf, convOk, Except.toOption, map_toNat_ofNat small, decoded,
    bind, Option.bind_some]
  simp only [CallSite.view] at represents outcomeIs
  simp only [represents, called, extending, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.bind_some]
  exact outcomeIs

/-- `castWords h xs` transports the bitvector list `xs` across the width equality `h`. -/
private def castWords {a b : Nat} (h : a = b) (xs : List (BitVec a)) : List (BitVec b) :=
  h ▸ xs

/-- Agreement between two call outcomes on world, results, memory regions, and bytes outside the
call stack. This is data and proof-only evidence bundled together. -/
private structure OutcomeAgrees (L : LinkTarget) where
  /-- the entry machine state -/
  entry : L.State
  /-- the final machine state -/
  final : L.State
  /-- the entry stack pointer -/
  sp : BitVec L.wordBits
  /-- the return address -/
  retAddr : BitVec L.wordBits
  /-- the call's stack need -/
  need : Nat
  /-- the hidden address predicate -/
  hidden : Nat → Bool
  /-- the source outcome -/
  outcome' : CallOutcome L.wordBits
  /-- the target outcome -/
  outcome : CallOutcome L.wordBits
  /-- the two outcomes record the same world -/
  worldEq : outcome'.world = outcome.world
  /-- the two outcomes return the same result words -/
  resultsEq : outcome'.results = outcome.results
  /-- the two outcomes have the same memory regions -/
  regionsEq : outcome'.mem.regions = outcome.mem.regions
  /-- the two outcomes agree on every byte outside the call stack -/
  bytesEq :
    ∀ addr, callStack L sp need addr = false → outcome'.mem.bytes addr = outcome.mem.bytes addr

/-- An `ExitOk` or `ExitedEarly` proof transfers from `agree.outcome'` to `agree.outcome`. -/
private theorem exit_of_agree {L : LinkTarget} (agree : OutcomeAgrees L)
    (exit :
      L.ExitOk agree.entry agree.sp agree.retAddr agree.need agree.hidden agree.outcome'
          agree.final ∨
        L.ExitedEarly agree.outcome' agree.final) :
    L.ExitOk agree.entry agree.sp agree.retAddr agree.need agree.hidden agree.outcome agree.final ∨
      L.ExitedEarly agree.outcome agree.final := by
  rcases exit with returned | ended
  · refine
      Or.inl
        { returned with
          results := fun i lt lt' => by
            have :=
              returned.results i
                (by
                  rw [agree.resultsEq]
                  exact lt)
                lt'
            simpa [agree.resultsEq] using this
          world := returned.world.trans agree.worldEq
          mem := fun a outside => by
            rw [returned.mem a outside]
            split
            · rfl
            · exact agree.bytesEq a outside
          readable := fun a readable =>
            returned.readable a (by simpa [Memory.readable, agree.regionsEq] using readable)
          writable := fun a writable =>
            returned.writable a (by simpa [Memory.writable, agree.regionsEq] using writable) }
  · refine Or.inr { ended with eventsPrefix := ?_ }
    rw [← agree.worldEq]
    exact ended.eventsPrefix

/-- Named fields of the conjunction returned by `RealisesCoreAt`. This is proof-only evidence. -/
private structure CoreRunWitness (L : LinkTarget) (hbits : L.width.bits = L.wordBits) (env : L.Env)
    (entry final : L.State) (sp retAddr : BitVec L.wordBits) (need steps : Nat)
    (hidden : Nat → Bool) (linMem : Memory) (sig : Core.Sig) (conv : Convention)
    (args : List (BitVec L.wordBits)) (vals : List Core.Val) (r : Core.CallResult)
    (cost : Option Nat) (outcome' : CallOutcome L.wordBits) : Prop where
  /-- the run outcome represents `r` -/
  represents :
    Lower.Represents L.width (callStack L sp need) sig conv (args.map BitVec.toNat) linMem
      (callView L.width sig conv vals (args.map BitVec.toNat) linMem).spans r (hbits ▸ outcome')
  /-- the machine steps from `entry` to `final` -/
  stepped : L.stepN env steps entry = some final
  /-- the run exits cleanly or early -/
  exit : L.ExitOk entry sp retAddr need hidden outcome' final ∨ L.ExitedEarly outcome' final
  /-- the stack pointer stays within the call stack -/
  within : L.SpWithin env entry steps (sp.toNat + L.retBytes - need) (sp.toNat + L.retBytes)
  /-- when `cost` is present, `steps` stays within it -/
  stepsLe : ∀ bound, cost = some bound → steps ≤ bound

/-- Code that realises a Core meaning realises its symbol's canonical meaning. Code at
`site.addr` that realises, as `RealisesCore` says, the meaning the Core environment gives
`symbol.sym`, whose signature is `site.sig` and whose results are representable, realises the
meaning the canonical environment gives `symbol.sym`, as `SelTarget.Realises` asks of a callee. A
canonical call is a Core call of represented arguments, whose result the code's run represents, and
`represents_agree` shows that the run's outcome and the canonical one agree wherever the exit can
see. -/
public theorem realisesCore_canonical {L : LinkTarget} {site : CoreSite L} {cost : Option Nat}
    (symbol : CanonicalSymbol L.width site.sig)
    (realises : RealisesCore site cost (symbol.core symbol.sym)) :
    L.RealisesWithin site.env site.code site.addr site.need
      (Lower.Convention.hiddenOf L.width site.sig) cost fun _ _ world args mem outcome =>
      canonicalCalls L.width symbol.core symbol.sigs symbol.sym world (site.hbits ▸ args) mem =
        some (site.hbits ▸ outcome) := by
  intro entry sp retAddr args linMem hidden outcome codeIn entryOk view defined called
  obtain ⟨parsed, canonical⟩ :=
    canonicalCalls_call
      ⟨symbol.core, symbol.sigs, symbol.sym, L.world entry, castWords site.hbits.symm args, linMem,
        castOutcome site.hbits.symm outcome⟩
      called
  rcases parsed with ⟨sig', conv, vals⟩
  have sameSig : sig' = site.sig := Option.some.inj (canonical.sig.symm.trans symbol.sigOf)
  subst sameSig
  obtain ⟨r, coreCalled, hRes⟩ := canonical.result
  have outcomeIs := hRes.2
  let call : CallSite :=
    ⟨site.sig, conv, (castWords site.hbits.symm args).map BitVec.toNat, linMem, vals⟩
  have repr := symbol.representable call rfl canonical.ok (L.world entry) r coreCalled
  have reprs :
    (callView L.width site.sig conv vals (args.map BitVec.toNat) linMem).represents = true := by
    have := canonical.ok.represents
    simpa only [CallSite.view, castWords, cast_map_toNat site.hbits args] using this
  have hCoreEx :=
    realises entry sp retAddr args linMem hidden conv vals r codeIn entryOk view defined
      canonical.ok.conv reprs coreCalled
  obtain ⟨outcome', steps, hStep⟩ := hCoreEx
  obtain ⟨final, hCore⟩ := hStep
  have coreRun :
    CoreRunWitness L site.hbits site.env entry final sp retAddr site.need steps hidden linMem
      site.sig conv args vals r cost outcome' :=
    ⟨hCore.1, hCore.2.1, hCore.2.2.1, hCore.2.2.2.1, hCore.2.2.2.2⟩
  have represents' :
    Lower.Represents L.width (callStack L sp site.need) site.sig conv
      ((castWords site.hbits.symm args).map BitVec.toNat) linMem (call.view L.width).spans r
      (castOutcome site.hbits.symm outcome') := by
    dsimp only [call, CallSite.view, castWords, castOutcome]
    rw [cast_map_toNat site.hbits args]
    exact coreRun.represents
  have hAgree := represents_agree ⟨canonical.ok, repr, outcomeIs, represents'⟩
  let agree : OutcomeAgrees L :=
    { entry := entry, final := final, sp := sp, retAddr := retAddr, need := site.need,
      hidden := hidden, outcome' := outcome', outcome := outcome,
      worldEq := by simpa only [castOutcome, cast_outcome_world] using hAgree.1,
      resultsEq := cast_outcome_results_inj site.hbits hAgree.2.1,
      regionsEq := by simpa only [castOutcome, cast_outcome_mem] using hAgree.2.2.1,
      bytesEq := fun addr h => by
        simpa only [castOutcome, cast_outcome_mem] using hAgree.2.2.2 addr h }
  exact
    ⟨steps, final, coreRun.stepped, exit_of_agree agree coreRun.exit, coreRun.within,
      coreRun.stepsLe⟩

end Millipede.Link
