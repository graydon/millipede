module

public import Millipede.Link.CanonicalRealise
public import Millipede.Link.Modules
public import Millipede.Compile.Driver
public import Millipede.Target.Target

/-!
# Composing the functions of a program

`realise_program` proves that the code of every function of a program realises the canonical
meaning of its symbol within its declared stack and cost. It composes the functions with
`realise_parts`, in link order, so the proof about one function assumes only that the symbols its
code calls realise theirs, and `FnBuild.realises` is that proof for one function.

`FnBuild.realises` joins the passes of one function: `Inline.Statement` relates its source meaning
to the meaning of its inlined body, `core_realises` gives code that realises that meaning from
`Lower.Statement` and `X64.select_correct`, `realisesCore_canonical` turns the realisation into one
of the canonical meaning, and `Pending.Cost.Statement` bounds its instructions. The callees it
needs are realised twice: on the Core side by the canonical environment, by `canonical_realises`,
and on the machine by the code of each callee, which is the hypothesis of the step.

What the build gives for each function is `FnBuild`, and what it gives for the whole program,
the machine, the placed code and the symbols' addresses, stacks, costs and source meanings, is
`ProgramCode`.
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
  code : List X64.CodePiece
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
    X64.MemView linMem entry.mem (fun a => hidden a || X64.inRange (rsp.toNat + 8 - site.need) site.need a) →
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
theorem RealisesCore.mono {env : X64.MachEnv} {code : List X64.CodePiece} {addr need : Nat}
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

end Millipede.Link
