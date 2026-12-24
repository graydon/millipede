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
@[expose] public def MeaningRepresentable (sig : Core.Sig) (meaning : Core.FnMeaning) (width : Core.Width := .w64) :
    Prop :=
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
  · injection h with h; split at h <;> cases h; rfl
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h
    · cases h
    · split at h
      · cases h; rfl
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
    obtain ⟨cls, rest, clsOk, restOk, rfl⟩ := paramClasses_cons h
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

/-- What a call of the canonical environment that gives an outcome is. -/
theorem canonicalCalls_call {width : Core.Width} {core : Core.Env} {sigs : String → Option Core.Sig}
    {sym : String} {world : World} {args : List (BitVec width.bits)} {mem : Memory}
    {outcome : CallOutcome width.bits}
    (called : canonicalCalls width core sigs sym world args mem = some outcome) :
    ∃ sig conv vals,
      CanonicalCall core sigs sym world ⟨sig, conv, args.map BitVec.toNat, mem, vals⟩ width
        outcome := by
  simp only [canonicalCalls, bind, Option.bind_eq_some_iff] at called
  obtain ⟨sig, sigOk, conv, convOk, vals, -, rest⟩ := called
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
        ⟨sig, conv, vals, sigOk, ⟨convIs, map_toNat_lt args, by simpa using represents⟩, r, called,
          by simpa [List.isPrefixOf_iff_prefix] using extending, rest⟩

/-- **The canonical environment realises the Core meanings.** For a symbol whose signature is
`sig` and whose Core meaning gives representable results and only appends events, the meaning
the canonical environment gives the symbol realises its Core meaning, for every free stack, as
`Lower.Realises` says. The canonical call reads the arguments back, by
`decodeArgs_of_represents`, runs the Core meaning and builds its outcome, which represents the
result by `canonical_represents`. -/
public theorem canonical_realises {width : Core.Width} (h64 : width = .w64) {core : Core.Env}
    {sigs : String → Option Core.Sig} {sym : String} {sig : Core.Sig} (sigOf : sigs sym = some sig)
    (representable : MeaningRepresentable sig (core sym) width)
    (appends : ∀ args world r, core sym args world = some r → world <+: r.world)
    (free : Nat → Bool) :
    Lower.Realises width free sig (core sym) fun world words mem out =>
      canonicalCalls width core sigs sym world (words.map (BitVec.ofNat width.bits)) mem =
        some out := by
  subst h64
  intro conv convOk vals world r words mem small represents _ called
  let call : CallSite := ⟨sig, conv, words, mem, vals⟩
  have ok : call.Ok .w64 := ⟨convOk, small, represents⟩
  have repr := representable call rfl ok world r called
  obtain ⟨writes⟩ := repr.writes ok
  obtain ⟨results, outcomeIs, -⟩ := canonicalOutcome_eq ok repr writes.finalsOk
  refine ⟨_, ?_, canonical_represents rfl ok repr free outcomeIs⟩
  -- the canonical call reads the arguments back and runs the Core meaning
  have decoded : decodeArgs .w64 mem conv.params sig.params (paramWords conv words) = some vals :=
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

/-- **Code that realises a Core meaning realises its symbol's canonical meaning.** Code at `addr`
that realises, as `RealisesCore` says, the meaning the Core environment gives `sym`, whose
signature is `sig` and whose results are representable, realises the meaning the canonical
environment gives `sym`, as `SelTarget.Realises` asks of a callee. A canonical call is a Core call of
represented arguments, whose result the code's run represents, and `represents_agree` shows that
the run's outcome and the canonical one agree wherever the exit can see. -/
public theorem realisesCore_canonical {L : LinkTarget} (h64 : L.width = .w64)
    {hbits : L.width.bits = L.wordBits} {env : L.Env} {code : List Backend.CodePiece}
    {addr need : Nat} {cost : Option Nat} {core : Core.Env} {sigs : String → Option Core.Sig}
    {sym : String} {sig : Core.Sig} (sigOf : sigs sym = some sig)
    (representable : MeaningRepresentable sig (core sym) L.width)
    (realises : RealisesCore L hbits env code addr need cost sig (core sym)) :
    L.RealisesWithin env code addr need (Lower.Convention.hiddenOf L.width sig) cost
      fun _ _ world args mem outcome =>
      canonicalCalls L.width core sigs sym world (hbits ▸ args) mem = some (hbits ▸ outcome) := by
  intro entry sp retAddr args linMem hidden outcome codeIn entryOk view defined called
  obtain ⟨sig', conv, vals, canonical⟩ := canonicalCalls_call called
  have sameSig : sig' = sig := Option.some.inj (canonical.sig.symm.trans sigOf)
  subst sameSig
  obtain ⟨r, coreCalled, -, outcomeIs⟩ := canonical.result
  let call : CallSite := ⟨sig', conv, (hbits.symm ▸ args).map BitVec.toNat, linMem, vals⟩
  have repr := representable call rfl canonical.ok (L.world entry) r coreCalled
  have hmap :
    ∀ {w : Nat} (h : L.width.bits = w) (xs : List (BitVec w)),
      (h.symm ▸ xs).map BitVec.toNat = xs.map BitVec.toNat := by
    rintro _ rfl xs; rfl
  have reprs :
    (callView L.width sig' conv vals (args.map BitVec.toNat) linMem).represents = true := by
    have := canonical.ok.represents
    simp only [CallSite.view, hmap hbits args] at this
    exact this
  obtain ⟨outcome', steps, final, represents, ran, exit, within, stepsLe⟩ :=
    realises entry sp retAddr args linMem hidden conv vals r codeIn entryOk view defined
      canonical.ok.conv reprs coreCalled
  have represents' :
    Lower.Represents L.width (callStack L sp need) sig' conv ((hbits.symm ▸ args).map BitVec.toNat)
      linMem (call.view L.width).spans r (hbits.symm ▸ outcome') := by
    have hrep :
      ∀ {w : Nat} (h : L.width.bits = w) (xs : List (BitVec w)) (o : CallOutcome w),
        Lower.Represents L.width (callStack L sp need) sig' conv (xs.map BitVec.toNat) linMem
            (callView L.width sig' conv vals (xs.map BitVec.toNat) linMem).spans r (h.symm ▸ o) →
          Lower.Represents L.width (callStack L sp need) sig' conv ((h.symm ▸ xs).map BitVec.toNat)
            linMem (callView L.width sig' conv vals ((h.symm ▸ xs).map BitVec.toNat) linMem).spans r
            (h.symm ▸ o) := by
      rintro _ rfl xs o hr; exact hr
    exact hrep hbits args outcome' represents
  obtain ⟨world, results, regions, bytes⟩ :=
    represents_agree h64 canonical.ok repr outcomeIs represents'
  have world' : outcome'.world = outcome.world := by
    have f :
      ∀ {w : Nat} (h : L.width.bits = w) {o1 o2 : CallOutcome w},
        (h.symm ▸ o1).world = (h.symm ▸ o2).world → o1.world = o2.world := by
      rintro _ rfl _ _ e; exact e
    exact f hbits world
  have results' : outcome'.results = outcome.results := by
    have f :
      ∀ {w : Nat} (h : L.width.bits = w) {o1 o2 : CallOutcome w},
        (h.symm ▸ o1).results = (h.symm ▸ o2).results →
          (o1.results : List (BitVec w)) = o2.results := by
      rintro _ rfl _ _ e; exact e
    exact f hbits results
  have regions' : outcome'.mem.regions = outcome.mem.regions := by
    have f :
      ∀ {w : Nat} (h : L.width.bits = w) {o1 o2 : CallOutcome w},
        (h.symm ▸ o1).mem.regions = (h.symm ▸ o2).mem.regions →
          o1.mem.regions = o2.mem.regions := by
      rintro _ rfl _ _ e; exact e
    exact f hbits regions
  have bytes' :
    ∀ addr,
      callStack L sp need addr = false → outcome'.mem.bytes addr = outcome.mem.bytes addr := by
    have f :
      ∀ {w : Nat} (h : L.width.bits = w) {o1 o2 : CallOutcome w},
        (∀ a,
            callStack L sp need a = false → (h.symm ▸ o1).mem.bytes a = (h.symm ▸ o2).mem.bytes a) →
          ∀ a, callStack L sp need a = false → o1.mem.bytes a = o2.mem.bytes a := by
      rintro _ rfl _ _ e; exact e
    exact f hbits bytes
  refine ⟨steps, final, ran, ?_, within, stepsLe⟩
  rcases exit with returned | ended
  · refine
      Or.inl
        { returned with
          results := fun i lt lt' => by
            have :=
              returned.results i
                (by
                  rw [results']; exact lt)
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
  · exact Or.inr { ended with eventsPrefix := world' ▸ ended.eventsPrefix }

end Millipede.Link
