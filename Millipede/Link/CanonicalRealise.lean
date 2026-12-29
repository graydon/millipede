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
    obtain ⟨cls, rest, consOk⟩ := paramClasses_cons h
    have clsOk := consOk.headOk
    obtain ⟨restOk, rfl⟩ := consOk.tail
    rcases List.mem_cons.mp member with same | later
    · simp only [Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ParamClass.ofTy_word clsOk
    · exact paramClasses_word_sizes restOk bytes ty' later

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

/-- What a call of the canonical environment that gives an outcome is. -/
private theorem canonicalCalls_call {width : Core.Width} {core : Core.Env}
    {sigs : String → Option Core.Sig} :
    ∀ {sym : String} {world : World} {args : List (BitVec width.bits)} {mem : Memory}
      {outcome : CallOutcome width.bits},
      canonicalCalls width core sigs sym world args mem = some outcome →
        ∃ parsed : CanonicalCallArgs,
          CanonicalCall core sigs sym world
            ⟨parsed.sig, parsed.conv, args.map BitVec.toNat, mem, parsed.vals⟩ width outcome := by
  intro sym world args mem outcome called
  simp only [canonicalCalls, bind, Option.bind_eq_some_iff] at called
  obtain ⟨sig, sigOk, rest⟩ := called
  obtain ⟨conv, convOk, rest⟩ := rest
  obtain ⟨vals, -, rest⟩ := rest
  have convIs : Convention.ofSig width sig = .ok conv := by
    revert convOk
    cases Convention.ofSig width sig <;> simp [Except.toOption]
  split at rest
  · cases rest
  · rename_i represents
    simp only [Option.bind_eq_some_iff] at rest
    obtain ⟨r, called, rest⟩ := rest
    split at rest
    · cases rest
    · rename_i extending
      refine
        ⟨⟨sig, conv, vals⟩, sigOk, ⟨convIs, map_toNat_lt args, by simpa using represents⟩, r,
          called, by simpa [List.isPrefixOf_iff_prefix] using extending, rest⟩

/-- **The canonical environment realises the Core meanings.** For a symbol whose signature is
`sig` and whose Core meaning gives representable results and only appends events, the meaning
the canonical environment gives the symbol realises its Core meaning, for every free stack, as
`Lower.Realises` says. The canonical call reads the arguments back, by
`decodeArgs_of_represents`, runs the Core meaning and builds its outcome, which represents the
result by `canonical_represents`. -/
public theorem canonical_realises {width : Core.Width} {core : Core.Env}
    {sigs : String → Option Core.Sig} {sym : String} {sig : Core.Sig} :
    sigs sym = some sig →
      MeaningRepresentable sig (core sym) width →
      (∀ args world r, core sym args world = some r → world <+: r.world) →
      ∀ free : Nat → Bool,
        Lower.Realises width free sig (core sym) fun world words mem out =>
          canonicalCalls width core sigs sym world (words.map (BitVec.ofNat width.bits)) mem =
            some out := by
  intro sigOf representable appends free
  intro conv convOk vals world r words mem small represents _ called
  let call : CallSite := ⟨sig, conv, words, mem, vals⟩
  have ok : call.Ok width := ⟨convOk, small, represents⟩
  have repr := representable call rfl ok world r called
  obtain ⟨writes⟩ := repr.writes ok
  obtain ⟨results, outcomeIs, -⟩ := canonicalOutcome_eq ok repr writes.finalsOk
  refine ⟨_, ?_, canonical_represents ok repr free outcomeIs⟩
  -- the canonical call reads the arguments back and runs the Core meaning
  have decoded : decodeArgs width mem conv.params sig.params (paramWords conv words) = some vals :=
    decodeArgs_of_represents (paramClasses_word_sizes (Convention.ofSig_ok convOk).1)
      (call.view_facts represents).2.1
  have extending : world.isPrefixOf r.world = true := by
    simpa [List.isPrefixOf_iff_prefix] using appends vals world r called
  simp only [canonicalCalls, sigOf, convOk, Except.toOption, map_toNat_ofNat small, decoded, bind,
    Option.bind_some]
  simp only [CallSite.view] at represents outcomeIs
  simp only [represents, called, extending, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    Option.bind_some]
  exact outcomeIs

/-- Transport a list of bitvectors across a width equality. -/
private def castWords {a b : Nat} (h : a = b) (xs : List (BitVec a)) : List (BitVec b) :=
  h ▸ xs

/-- Transfer an `ExitOk` or `ExitedEarly` proof from `outcome'` to `outcome` when their worlds,
results, regions, and bytes outside the call stack agree. -/
private theorem exit_of_agree {L : LinkTarget} {entry final : L.State}
    {sp retAddr : BitVec L.wordBits} {need : Nat} {hidden : Nat → Bool}
    {outcome' outcome : CallOutcome L.wordBits} :
    outcome'.world = outcome.world →
      outcome'.results = outcome.results →
      outcome'.mem.regions = outcome.mem.regions →
      (∀ addr,
        callStack L sp need addr = false → outcome'.mem.bytes addr = outcome.mem.bytes addr) →
      (L.ExitOk entry sp retAddr need hidden outcome' final ∨ L.ExitedEarly outcome' final) →
      (L.ExitOk entry sp retAddr need hidden outcome final ∨ L.ExitedEarly outcome final) := by
  intro world' results' regions' bytes' exit
  rcases exit with returned | ended
  · refine
      Or.inl
        { returned with
          results := fun i lt lt' => by
            have :=
              returned.results i
                (by
                  rw [results']
                  exact lt)
                lt'
            simpa [results'] using this
          world := returned.world.trans world'
          mem := fun a outside => by
            rw [returned.mem a outside]
            split
            · rfl
            · exact bytes' a outside
          readable := fun a readable =>
            returned.readable a (by simpa [Memory.readable, regions'] using readable)
          writable := fun a writable =>
            returned.writable a (by simpa [Memory.writable, regions'] using writable) }
  · refine Or.inr { ended with eventsPrefix := ?_ }
    rw [← world']
    exact ended.eventsPrefix

/-- **Code that realises a Core meaning realises its symbol's canonical meaning.** Code at `addr`
that realises, as `RealisesCore` says, the meaning the Core environment gives `sym`, whose
signature is `sig` and whose results are representable, realises the meaning the canonical
environment gives `sym`, as `SelTarget.Realises` asks of a callee. A canonical call is a Core call of
represented arguments, whose result the code's run represents, and `represents_agree` shows that
the run's outcome and the canonical one agree wherever the exit can see. -/
public theorem realisesCore_canonical {L : LinkTarget} {hbits : L.width.bits = L.wordBits} :
    ∀ {env : L.Env} {code : List Backend.CodePiece} {addr need : Nat} {cost : Option Nat}
      {core : Core.Env} {sigs : String → Option Core.Sig} {sym : String} {sig : Core.Sig},
      sigs sym = some sig →
        MeaningRepresentable sig (core sym) L.width →
        RealisesCore L hbits env code addr need cost sig (core sym) →
        L.RealisesWithin env code addr need (Lower.Convention.hiddenOf L.width sig) cost
          fun _ _ world args mem outcome =>
          canonicalCalls L.width core sigs sym world (hbits ▸ args) mem =
            some (hbits ▸ outcome) := by
  intro env code addr need cost core sigs sym sig sigOf representable realises
  intro entry sp retAddr args linMem hidden outcome codeIn entryOk view defined called
  obtain ⟨parsed, canonical⟩ := canonicalCalls_call called
  rcases parsed with ⟨sig', conv, vals⟩
  have sameSig : sig' = sig := Option.some.inj (canonical.sig.symm.trans sigOf)
  subst sameSig
  obtain ⟨r, coreCalled, restRes⟩ := canonical.result
  have outcomeIs := restRes.2
  let call : CallSite := ⟨sig', conv, (castWords hbits.symm args).map BitVec.toNat, linMem, vals⟩
  have repr := representable call rfl canonical.ok (L.world entry) r coreCalled
  have reprs :
    (callView L.width sig' conv vals (args.map BitVec.toNat) linMem).represents = true := by
    have := canonical.ok.represents
    simpa only [CallSite.view, castWords, cast_map_toNat hbits args] using this
  have coreOut :=
    realises entry sp retAddr args linMem hidden conv vals r codeIn entryOk view defined
      canonical.ok.conv reprs coreCalled
  obtain ⟨outcome', steps, restOut⟩ := coreOut
  obtain ⟨final, represents, restOut⟩ := restOut
  obtain ⟨ran, exit, restOut⟩ := restOut
  obtain ⟨within, stepsLe⟩ := restOut
  have represents' :
    Lower.Represents L.width (callStack L sp need) sig' conv
      ((castWords hbits.symm args).map BitVec.toNat) linMem (call.view L.width).spans r
      (castOutcome hbits.symm outcome') := by
    dsimp only [call, CallSite.view, castWords, castOutcome]
    rwa [cast_map_toNat hbits args]
  obtain ⟨world, results, restAgree⟩ := represents_agree canonical.ok repr outcomeIs represents'
  obtain ⟨regions, bytes⟩ := restAgree
  have world' : outcome'.world = outcome.world := by
    simpa only [castOutcome, cast_outcome_world] using world
  have results' : outcome'.results = outcome.results := cast_outcome_results_inj hbits results
  have regions' : outcome'.mem.regions = outcome.mem.regions := by
    simpa only [castOutcome, cast_outcome_mem] using regions
  have bytes' :
    ∀ addr, callStack L sp need addr = false → outcome'.mem.bytes addr = outcome.mem.bytes addr :=
    fun addr h => by simpa only [castOutcome, cast_outcome_mem] using bytes addr h
  exact ⟨steps, final, ran, exit_of_agree world' results' regions' bytes' exit, within, stepsLe⟩

end Millipede.Link
