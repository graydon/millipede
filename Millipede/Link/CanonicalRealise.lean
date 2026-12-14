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

@[expose] public section

namespace Millipede.Link

open Millipede.Lower

/-- A Core meaning of a function of signature `sig` gives only results that a call can write as
its outcome: whatever it gives back for a well-formed call is `Representable`. This is a `Prop`. -/
def MeaningRepresentable (sig : Core.Sig) (meaning : Core.FnMeaning) : Prop :=
  ∀ call : CallSite, call.sig = sig → call.Ok → ∀ (world : World) (r : Core.CallResult),
    meaning call.vals world = some r → Representable call r

/-- The class of a parameter passed as a word gives the parameter type's size. -/
theorem ParamClass.ofTy_word {width : Core.Width} {index : Nat} {ty : Core.Ty} {bytes : Nat}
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

/-- Machine words read back as numbers and made words again are the words. -/
theorem map_ofNat_toNat (args : List (BitVec 64)) :
    (args.map BitVec.toNat).map (BitVec.ofNat 64) = args := by
  simp only [List.map_map]
  conv => rhs; rw [← List.map_id args]
  exact List.map_congr_left fun arg _ => by simp

/-- Numbers below a machine word made words and read back are the numbers. -/
theorem map_toNat_ofNat {words : List Nat} (small : ∀ word ∈ words, word < 2 ^ 64) :
    (words.map (BitVec.ofNat 64)).map BitVec.toNat = words := by
  simp only [List.map_map]
  conv => rhs; rw [← List.map_id words]
  exact List.map_congr_left fun word member => by
    simp [Nat.mod_eq_of_lt (small word member)]

/-- A call of the canonical environment that gives an outcome: the symbol's signature and its
convention, the Core arguments its words represent, and the Core result whose canonical outcome
it is. This is proof-only evidence. -/
structure CanonicalCall (core : Core.Env) (sigs : String → Option Core.Sig) (sym : String)
    (world : World) (call : CallSite) (outcome : CallOutcome 64) : Prop where
  /-- the symbol's signature is the call's -/
  sig : sigs sym = some call.sig
  /-- the call is well formed -/
  ok : call.Ok
  /-- the Core result of the call -/
  result : ∃ r, core sym call.vals world = some r ∧ world <+: r.world ∧
    canonicalOutcome .w64 call.sig call.conv call.words call.mem call.view.spans r = some outcome

/-- What a call of the canonical environment that gives an outcome is. -/
theorem canonicalCalls_call {core : Core.Env} {sigs : String → Option Core.Sig} {sym : String}
    {world : World} {args : List (BitVec 64)} {mem : Memory} {outcome : CallOutcome 64}
    (called : canonicalCalls .w64 core sigs sym world args mem = some outcome) :
    ∃ sig conv vals, CanonicalCall core sigs sym world ⟨sig, conv, args.map BitVec.toNat, mem, vals⟩
      outcome := by
  simp only [canonicalCalls, bind, Option.bind_eq_some_iff] at called
  obtain ⟨sig, sigOk, conv, convOk, vals, -, rest⟩ := called
  have convIs : Convention.ofSig .w64 sig = .ok conv := by
    revert convOk
    cases Convention.ofSig .w64 sig <;> simp [Except.toOption]
  split at rest
  · cases rest
  · rename_i represents
    simp only [Option.bind_eq_some_iff] at rest
    obtain ⟨r, called, rest⟩ := rest
    split at rest
    · cases rest
    · rename_i extending
      refine ⟨sig, conv, vals, sigOk, ⟨convIs, fun word member => ?_, by simpa using represents⟩,
        r, called, by simpa [List.isPrefixOf_iff_prefix] using extending, rest⟩
      obtain ⟨arg, -, rfl⟩ := List.mem_map.mp member
      exact arg.isLt

/-- **The canonical environment realises the Core meanings.** For a symbol whose signature is
`sig` and whose Core meaning gives representable results and only appends events, the meaning
the canonical environment gives the symbol realises its Core meaning, for every free stack, as
`Lower.Realises` says. The canonical call reads the arguments back, by
`decodeArgs_of_represents`, runs the Core meaning and builds its outcome, which represents the
result by `canonical_represents`. -/
theorem canonical_realises {core : Core.Env} {sigs : String → Option Core.Sig} {sym : String}
    {sig : Core.Sig} (sigOf : sigs sym = some sig) (representable : MeaningRepresentable sig (core sym))
    (appends : ∀ args world r, core sym args world = some r → world <+: r.world)
    (free : Nat → Bool) :
    Lower.Realises .w64 free sig (core sym) fun world words mem out =>
      canonicalCalls .w64 core sigs sym world (words.map (BitVec.ofNat 64)) mem = some out := by
  intro conv convOk vals world r words mem small represents _ called
  let call : CallSite := ⟨sig, conv, words, mem, vals⟩
  have ok : call.Ok := ⟨convOk, small, represents⟩
  have repr := representable call rfl ok world r called
  obtain ⟨writes⟩ := repr.writes ok
  obtain ⟨results, outcomeIs, -⟩ := canonicalOutcome_eq ok repr writes.finalsOk
  refine ⟨_, ?_, canonical_represents ok repr free outcomeIs⟩
  -- the canonical call reads the arguments back and runs the Core meaning
  have decoded : decodeArgs .w64 mem conv.params sig.params (paramWords conv words) = some vals :=
    decodeArgs_of_represents (paramClasses_word_sizes (Convention.ofSig_ok convOk).1)
      (call.view_facts represents).2.1
  have extending : world.isPrefixOf r.world = true := by
    simpa [List.isPrefixOf_iff_prefix] using appends vals world r called
  simp only [canonicalCalls, sigOf, convOk, Except.toOption, map_toNat_ofNat small, decoded,
    bind, Option.bind_some]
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
theorem realisesCore_canonical {L : LinkTarget} {env : L.Env} {code : List Backend.CodePiece} {addr need : Nat}
    {cost : Option Nat} {core : Core.Env} {sigs : String → Option Core.Sig} {sym : String}
    {sig : Core.Sig} (sigOf : sigs sym = some sig) (representable : MeaningRepresentable sig (core sym))
    (realises : RealisesCore L env code addr need cost sig (core sym)) :
    L.RealisesWithin env code addr need (Lower.Convention.hiddenOf .w64 sig) cost
      fun _ _ world args mem outcome =>
        canonicalCalls .w64 core sigs sym world args mem = some outcome := by
  intro entry sp retAddr args linMem hidden outcome codeIn entryOk view defined called
  obtain ⟨sig', conv, vals, canonical⟩ := canonicalCalls_call called
  have sameSig : sig' = sig := Option.some.inj (canonical.sig.symm.trans sigOf)
  subst sameSig
  obtain ⟨r, coreCalled, -, outcomeIs⟩ := canonical.result
  let call : CallSite := ⟨sig', conv, args.map BitVec.toNat, linMem, vals⟩
  have repr := representable call rfl canonical.ok (L.world entry) r coreCalled
  obtain ⟨outcome', steps, final, represents, ran, exit, within, stepsLe⟩ :=
    realises entry sp retAddr args linMem hidden conv vals r codeIn entryOk view defined
      canonical.ok.conv canonical.ok.represents coreCalled
  obtain ⟨world, results, regions, bytes⟩ := represents_agree canonical.ok repr outcomeIs represents
  refine ⟨steps, final, ran, ?_, within, stepsLe⟩
  rcases exit with returned | ended
  · -- the exit shows only what the two outcomes agree on
    refine Or.inl { returned with
      results := fun i lt lt' => by
        have := returned.results i (by rw [results]; exact lt) lt'
        simpa [results] using this
      world := returned.world.trans world
      mem := fun a outside => by
        rw [returned.mem a outside]
        split
        · rfl
        · exact bytes a outside
      readable := fun a readable => returned.readable a (by
        simpa [Memory.readable, regions] using readable)
      writable := fun a writable => returned.writable a (by
        simpa [Memory.writable, regions] using writable) }
  · exact Or.inr { ended with eventsPrefix := world ▸ ended.eventsPrefix }

end Millipede.Link
