module

public import Millipede.Compile.LowerSimBytes

/-!
# Flat-statement Hoare logic with explicit write-footprints

This module provides a compositional Hoare calculus for `Flat.Stmt` over `Reaches`, tracking
explicit slot write-footprints, memory modification, and cost increments in `FramePreserved`.
Straight-line register blocks discharge both reachability and frame preservation in one call via
`FlatSpec.of_isPure`, while counted `Flat` loops discharge in one call via `FlatSpec.loopCount`.

`Footprint` and `FramePreserved` track unmodified slots, `dataAddr`, `mem`, `world`, and `cost`,
bridging directly to `OnlyFresh` via `FramePreserved.toOnlyFresh` and
`OnlyFresh.toFramePreserved`, and preserving operand evaluation via `FramePreserved.eval_eq`.
`execPure`, `isPure`, `runPure`, and `pureWrites` evaluate straight-line register blocks.
`FlatRun` and `FlatSpec` package Hoare triples with sequencing, branching, consequence, framing,
pure-block lifting, and counted-loop rules.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
-- Shared word width and Flat execution context across Hoare rules.
variable {w : Nat}

/-! ## Frame slot and operand helpers -/

/-- Reading back the slot just written to a frame returns the written value. -/
public theorem set_slots_self {f : Flat.Frame w} {s : Nat} {v : Word w} :
    (f.set s v).slots s = v := by simp [Frame.set_slots]

/-- Reading any distinct slot from a frame after a write preserves its previous value. -/
public theorem set_slots_ne {f : Flat.Frame w} {s k : Nat} {v : Word w} (h : k ≠ s) :
    (f.set s v).slots k = f.slots k := by simp [Frame.set_slots, h]

/-- Two frames that agree on every slot mentioned in `op` evaluate `op` identically. -/
private theorem operand_eval_congr {f₁ f₂ : Flat.Frame w} (op : Flat.Operand)
    (h : ∀ m ∈ operandSlots op, f₁.slots m = f₂.slots m) : op.eval f₁ = op.eval f₂ := by
  cases op with
  | imm _ => rfl
  | slot k => exact h k (by simp [operandSlots])

/-- Updating a slot distinct from every slot in `operandSlots op` preserves `op.eval`. -/
public theorem operand_eval_set_ne {f : Flat.Frame w} {op : Flat.Operand} {k : Nat} {v : Word w}
    (hne : ∀ m ∈ operandSlots op, m ≠ k) : op.eval (f.set k v) = op.eval f :=
  operand_eval_congr op fun m hm => set_slots_ne (hne m hm)

/-- Updating a slot at or above an operand's slot bound preserves `op.eval`. -/
public theorem operand_eval_set_ge {f : Flat.Frame w} {op : Flat.Operand} {n k : Nat} {v : Word w}
    (hbel : ∀ m ∈ operandSlots op, m < n) (hge : n ≤ k) : op.eval (f.set k v) = op.eval f :=
  operand_eval_set_ne fun m hm => Nat.ne_of_lt (Nat.lt_of_lt_of_le (hbel m hm) hge)

/-- Updating a slot absent from `operandSlots op` preserves `op.eval`. -/
public theorem operand_eval_set_not_mem {f : Flat.Frame w} {op : Flat.Operand} {k : Nat}
    {v : Word w} (hnot : k ∉ operandSlots op) : op.eval (f.set k v) = op.eval f :=
  operand_eval_set_ne fun _ hm heq => by
    subst heq
    exact hnot hm

/-! ## Explicit write-footprints and frame preservation -/

/-- Write-footprint specifying which slots and whether memory may be modified by a `Flat` step.
This is data. -/
public structure Footprint where
  /-- predicate identifying slot indices that may be overwritten -/
  slots : Nat → Prop
  /-- whether memory writes are permitted -/
  memMod : Bool := false

/-- Footprint permitting writes only to fresh temporary slots at or above `n`. -/
@[expose]
public def Footprint.fresh (n : Nat) : Footprint :=
  ⟨fun k => n ≤ k, false⟩

/-- Footprint permitting writes to one destination slot `dst` and fresh slots at or above `n`. -/
@[expose]
public def Footprint.slot (n dst : Nat) : Footprint :=
  ⟨fun k => k = dst ∨ n ≤ k, false⟩

/-- Footprint permitting writes to two destination slots `(dstLo, dstHi)` and fresh slots at or
above `n`. -/
@[expose]
public def Footprint.pair (n dstLo dstHi : Nat) : Footprint :=
  ⟨fun k => k = dstLo ∨ k = dstHi ∨ n ≤ k, false⟩

/-- Inclusion order between two write-footprints. This is proof-only evidence. -/
public structure Footprint.Le (fp₁ fp₂ : Footprint) : Prop where
  /-- every slot writable in `fp₁` is writable in `fp₂` -/
  slots : ∀ k, fp₁.slots k → fp₂.slots k
  /-- memory writability in `fp₁` implies memory writability in `fp₂` -/
  mem : fp₁.memMod = true → fp₂.memMod = true

/-- Reflexivity of `Footprint.Le`. -/
private theorem Footprint.Le.refl (fp : Footprint) : fp.Le fp :=
  ⟨fun _ h => h, id⟩

/-- Preservation of unmodified Flat state components across an execution step. `fp` describes the
permitted slot and memory writes, and `costDelta` records the exact cost increment. This is
proof-only evidence. -/
public structure FramePreserved (fp : Footprint) (costDelta : Nat) (st st' : Flat.State w) :
    Prop where
  /-- every slot outside `fp.slots` keeps its original word -/
  slots : ∀ k, ¬fp.slots k → st'.frame.slots k = st.frame.slots k
  /-- frame data address is unchanged -/
  dataAddr : st'.frame.dataAddr = st.frame.dataAddr
  /-- memory is unchanged whenever `fp.memMod = false` -/
  mem : fp.memMod = false → st'.mem = st.mem
  /-- external world is unchanged -/
  world : st'.world = st.world
  /-- cost increases by `costDelta` -/
  cost : st'.cost = st.cost + costDelta

/-- Reflexivity of `FramePreserved` with zero cost delta. -/
private theorem FramePreserved.refl (fp : Footprint) (st : Flat.State w) :
    FramePreserved fp 0 st st :=
  ⟨fun _ _ => rfl, rfl, fun _ => rfl, rfl, rfl⟩

/-- Transitivity of `FramePreserved` on the same footprint, summing cost increments. -/
private theorem FramePreserved.trans {fp : Footprint} {d₁ d₂ : Nat} {st₀ st₁ st₂ : Flat.State w}
    (h₁ : FramePreserved fp d₁ st₀ st₁) (h₂ : FramePreserved fp d₂ st₁ st₂) :
    FramePreserved fp (d₁ + d₂) st₀ st₂ :=
  ⟨fun k hk => (h₂.slots k hk).trans (h₁.slots k hk), h₂.dataAddr.trans h₁.dataAddr, fun hm =>
    (h₂.mem hm).trans (h₁.mem hm), h₂.world.trans h₁.world, by rw [h₂.cost, h₁.cost, Nat.add_assoc]⟩

/-- Weakens the write-footprint or rewrites the cost delta of a `FramePreserved` witness. -/
public theorem FramePreserved.mono {fp₁ fp₂ : Footprint} {d₁ d₂ : Nat} {st st' : Flat.State w}
    (h : FramePreserved fp₁ d₁ st st') (hLe : fp₁.Le fp₂) (hCost : d₁ = d₂) :
    FramePreserved fp₂ d₂ st st' :=
  ⟨fun k hk => h.slots k (fun h1 => hk (hLe.slots k h1)), h.dataAddr, fun hm =>
    h.mem
      (by
        cases h1 : fp₁.memMod
        · rfl
        · have h2 := hLe.mem h1
          rw [hm] at h2
          cases h2),
    h.world, by rw [← hCost, h.cost]⟩

/-- Writing a slot inside `fp.slots` preserves all other state components. -/
private theorem FramePreserved.set {fp : Footprint} {st : Flat.State w} {dst : Nat} {v : Word w}
    (hMod : fp.slots dst) : FramePreserved fp 0 st { st with frame := st.frame.set dst v } :=
  ⟨fun _ hk =>
    set_slots_ne fun heq => by
      subst heq
      exact hk hMod,
    rfl, fun _ => rfl, rfl, rfl⟩

/-- Charging `n` cost ticks preserves every slot, `dataAddr`, memory, and world. -/
private theorem FramePreserved.tick {fp : Footprint} (st : Flat.State w) (n : Nat) :
    FramePreserved fp n st { st with cost := st.cost + n } :=
  ⟨fun _ _ => rfl, rfl, fun _ => rfl, rfl, rfl⟩

/-- Any operand whose slots lie outside `fp.slots` evaluates identically before and after a
`FramePreserved` transition. -/
public theorem FramePreserved.eval_eq {fp : Footprint} {d : Nat} {st st' : Flat.State w}
    (h : FramePreserved fp d st st') {op : Flat.Operand}
    (hDisj : ∀ m ∈ operandSlots op, ¬fp.slots m) : op.eval st'.frame = op.eval st.frame :=
  operand_eval_congr op fun m hm => h.slots m (hDisj m hm)

/-- Bridges a fresh-slot zero-cost `FramePreserved` witness directly into `OnlyFresh`. -/
public theorem FramePreserved.toOnlyFresh {alloc : Alloc} {st st' : Flat.State w}
    (h : FramePreserved (Footprint.fresh alloc.nextSlot) 0 st st') : OnlyFresh alloc st st' :=
  ⟨fun k hk =>
    h.slots k
      (by
        simp only [Footprint.fresh]
        omega),
    h.dataAddr, h.mem rfl, h.world, by simpa using h.cost⟩

/-- Bridges an `OnlyFresh` witness into `FramePreserved` on `Footprint.fresh alloc.nextSlot`. -/
public theorem OnlyFresh.toFramePreserved {alloc : Alloc} {st st' : Flat.State w}
    (h : OnlyFresh alloc st st') : FramePreserved (Footprint.fresh alloc.nextSlot) 0 st st' :=
  ⟨fun k hk =>
    h.slots k
      (by
        simp only [Footprint.fresh] at hk
        omega),
    h.dataAddr, fun _ => h.mem, h.world, by simpa using h.cost⟩

/-! ## Pure straight-line register execution -/

/-- Runs a straight-line register-only `Flat.Stmt` on a frame. -/
@[expose]
public def execPure (fr : Flat.Frame w) : Flat.Stmt → Option (Flat.Frame w)
  | .skip => some fr
  | .mov dst src => some (fr.set dst (src.eval fr))
  | .bin dst op lhs rhs => some (fr.set dst (op.eval (lhs.eval fr) (rhs.eval fr)))
  | .frameAddr dst off => some (fr.set dst (BitVec.ofNat w (fr.dataAddr + off)))
  | .seq first second => (execPure fr first).bind (execPure · second)
  | _ => none

/-- Lists the slot indices written by a straight-line register-only `Flat.Stmt`. -/
@[expose]
public def pureWrites : Flat.Stmt → List Nat
  | .mov dst _ => [dst]
  | .bin dst _ _ _ => [dst]
  | .frameAddr dst _ => [dst]
  | .seq first second => pureWrites first ++ pureWrites second
  | _ => []

/-- Checks whether a `Flat.Stmt` is a straight-line register-only block executable by `runPure`. -/
@[expose]
public def isPure : Flat.Stmt → Bool
  | .skip | .mov _ _ | .bin _ _ _ _ | .frameAddr _ _ => true
  | .seq first second => isPure first && isPure second
  | _ => false

/-- Executes a straight-line register-only `Flat.Stmt` directly on a frame, leaving non-pure
statements unchanged. -/
@[expose]
public def runPure (fr : Flat.Frame w) : Flat.Stmt → Flat.Frame w
  | .skip => fr
  | .mov dst src => fr.set dst (src.eval fr)
  | .bin dst op lhs rhs => fr.set dst (op.eval (lhs.eval fr) (rhs.eval fr))
  | .frameAddr dst off => fr.set dst (BitVec.ofNat w (fr.dataAddr + off))
  | .seq first second => runPure (runPure fr first) second
  | _ => fr

/-- A statement accepted by `isPure` always succeeds under `execPure` and yields `runPure`. -/
private theorem execPure_of_isPure {fr : Flat.Frame w} {code : Flat.Stmt}
    (hp : isPure code = true) : execPure fr code = some (runPure fr code) := by
  induction code generalizing fr with
  | skip
  | mov
  | bin
  | frameAddr => rfl
  | seq first second ihFirst
    ihSecond =>
    simp only [isPure, Bool.and_eq_true] at hp
    simp only [execPure, runPure, ihFirst hp.1, Option.bind_some, ihSecond hp.2]
  | load
  | store
  | call
  | syscall
  | ite
  | block
  | loop
  | br
  | ret
  | tick => cases hp

/-- Any successful `execPure` run yields a `Reaches` derivation updating only the frame. -/
public theorem Reaches.of_execPure {ctx : Flat.Ctx w} {code : Flat.Stmt} {st : Flat.State w}
    {fr' : Flat.Frame w} (h : execPure st.frame code = some fr') :
    Reaches ctx code st { st with frame := fr' } := by
  induction code generalizing st fr' with
  | skip =>
    cases h
    exact Reaches.skip st
  | mov dst src =>
    cases h
    exact Reaches.mov st dst src
  | bin dst op lhs rhs =>
    cases h
    exact Reaches.bin st dst op lhs rhs
  | frameAddr dst off =>
    cases h
    exact Reaches.frameAddr st dst off
  | seq first second ihFirst ihSecond =>
    simp only [execPure] at h
    cases hFirst : execPure st.frame first with
    | none => simp [hFirst] at h
    | some frMid =>
      simp only [hFirst, Option.bind_some] at h
      exact Reaches.seq (ihFirst hFirst) (ihSecond (st := { st with frame := frMid }) h)
  | load
  | store
  | call
  | syscall
  | ite
  | block
  | loop
  | br
  | ret
  | tick => cases h

/-- Straight-line register execution preserves `dataAddr`. -/
private theorem execPure_dataAddr {fr fr' : Flat.Frame w} {code : Flat.Stmt}
    (h : execPure fr code = some fr') : fr'.dataAddr = fr.dataAddr := by
  induction code generalizing fr fr' with
  | skip
  | mov
  | bin
  | frameAddr =>
    cases h
    rfl
  | seq first second ihFirst ihSecond =>
    simp only [execPure] at h
    cases hFirst : execPure fr first with
    | none => simp [hFirst] at h
    | some frMid =>
      simp only [hFirst, Option.bind_some] at h
      rw [ihSecond h, ihFirst hFirst]
  | load
  | store
  | call
  | syscall
  | ite
  | block
  | loop
  | br
  | ret
  | tick => cases h

/-- Straight-line register execution preserves any slot absent from `pureWrites`. -/
private theorem execPure_slots {fr fr' : Flat.Frame w} {code : Flat.Stmt} {k : Nat}
    (h : execPure fr code = some fr') (hk : k ∉ pureWrites code) : fr'.slots k = fr.slots k := by
  induction code generalizing fr fr' with
  | skip =>
    cases h
    rfl
  | mov
  | bin
  | frameAddr =>
    cases h
    simp only [pureWrites, List.mem_singleton] at hk
    exact set_slots_ne hk
  | seq first second ihFirst ihSecond =>
    simp only [execPure] at h
    simp only [pureWrites, List.mem_append, not_or] at hk
    cases hFirst : execPure fr first with
    | none => simp [hFirst] at h
    | some frMid =>
      simp only [hFirst, Option.bind_some] at h
      rw [ihSecond h hk.2, ihFirst hFirst hk.1]
  | load
  | store
  | call
  | syscall
  | ite
  | block
  | loop
  | br
  | ret
  | tick => cases h

/-- Any successful `execPure` whose writes lie in `fp.slots` satisfies `FramePreserved`. -/
private theorem FramePreserved.of_execPure {fp : Footprint} {st : Flat.State w} {fr' : Flat.Frame w}
    {code : Flat.Stmt} (h : execPure st.frame code = some fr')
    (hw : ∀ d ∈ pureWrites code, fp.slots d) : FramePreserved fp 0 st { st with frame := fr' } :=
  ⟨fun k hk => execPure_slots h fun hmem => hk (hw k hmem), execPure_dataAddr h, fun _ => rfl, rfl,
    rfl⟩

/-- Any statement with `isPure code = true` reaches `runPure st.frame code`. -/
public theorem Reaches.of_isPure {ctx : Flat.Ctx w} {code : Flat.Stmt} {st : Flat.State w}
    (hp : isPure code = true) : Reaches ctx code st { st with frame := runPure st.frame code } :=
  Reaches.of_execPure (execPure_of_isPure hp)

/-- Any statement with `isPure code = true` whose writes lie in `fp.slots` satisfies
`FramePreserved`. -/
public theorem FramePreserved.of_isPure {fp : Footprint} {code : Flat.Stmt} {st : Flat.State w}
    (hp : isPure code = true) (hw : ∀ d ∈ pureWrites code, fp.slots d) :
    FramePreserved fp 0 st { st with frame := runPure st.frame code } :=
  FramePreserved.of_execPure (execPure_of_isPure hp) hw

/-! ## Hoare triples for Flat statements -/

/-- Execution outcome witnessing a `FlatSpec` transition from `st` to `st'`. This is proof-only
evidence. -/
public structure FlatRun (ctx : Flat.Ctx w) (fp : Footprint) (costDelta : Nat) (code : Flat.Stmt)
    (Q : Flat.State w → Prop) (st st' : Flat.State w) : Prop where
  /-- the statement reaches `st'` from `st` -/
  reach : Reaches ctx code st st'
  /-- unmodified state components are preserved according to `fp` and `costDelta` -/
  frame : FramePreserved fp costDelta st st'
  /-- the postcondition holds at `st'` -/
  post : Q st'

/-- Total-correctness Hoare triple for a Flat statement `code` with write-footprint `fp` and exact
cost increment `costDelta`. -/
@[expose]
public def FlatSpec (ctx : Flat.Ctx w) (fp : Footprint) (costDelta : Nat) (P : Flat.State w → Prop)
    (code : Flat.Stmt) (Q : Flat.State w → Prop) : Prop :=
  ∀ st, P st → ∃ st', FlatRun ctx fp costDelta code Q st st'

-- Shared context and footprint for Hoare combinators.
section Combinators

-- Shared Flat context and footprint for `FlatSpec` rules.
variable {ctx : Flat.Ctx w} {fp : Footprint}

/-- Hoare rule for `.skip`. -/
public theorem FlatSpec.skip {P : Flat.State w → Prop} : FlatSpec ctx fp 0 P .skip P := fun st hP =>
  ⟨st, Reaches.skip st, FramePreserved.refl fp st, hP⟩

/-- Hoare rule for `.tick n`. -/
public theorem FlatSpec.tick {n : Nat} {Q : Flat.State w → Prop} :
    FlatSpec ctx fp n (fun st => Q { st with cost := st.cost + n }) (.tick n) Q := fun st hQ =>
  ⟨_, Reaches.tick st n, FramePreserved.tick st n, hQ⟩

/-- Hoare sequencing rule over `seqs (s :: ss)`. -/
public theorem FlatSpec.seqs_cons {d₁ d₂ : Nat} {P M Q : Flat.State w → Prop} {s : Flat.Stmt}
    {ss : List Flat.Stmt} (h₁ : FlatSpec ctx fp d₁ P s M) (h₂ : FlatSpec ctx fp d₂ M (seqs ss) Q) :
    FlatSpec ctx fp (d₁ + d₂) P (seqs (s :: ss)) Q := by
  intro st hP
  obtain ⟨mid, r₁⟩ := h₁ st hP
  obtain ⟨st', r₂⟩ := h₂ mid r₁.post
  exact ⟨st', Reaches.seqs_cons r₁.reach r₂.reach, r₁.frame.trans r₂.frame, r₂.post⟩

/-- Hoare sequencing rule over `seqs (xs ++ ys)`. -/
public theorem FlatSpec.seqs_append {d₁ d₂ : Nat} {P M Q : Flat.State w → Prop}
    {xs ys : List Flat.Stmt} (h₁ : FlatSpec ctx fp d₁ P (seqs xs) M)
    (h₂ : FlatSpec ctx fp d₂ M (seqs ys) Q) : FlatSpec ctx fp (d₁ + d₂) P (seqs (xs ++ ys)) Q := by
  intro st hP
  obtain ⟨mid, r₁⟩ := h₁ st hP
  obtain ⟨st', r₂⟩ := h₂ mid r₁.post
  exact ⟨st', Reaches.seqs_append r₁.reach r₂.reach, r₁.frame.trans r₂.frame, r₂.post⟩

/-- Hoare conditional rule over `.ite`, dispatching on whether `cond` evaluates to zero. -/
public theorem FlatSpec.ite {d : Nat} {cond : Flat.Operand} {a b : Flat.Stmt}
    {P Q : Flat.State w → Prop}
    (hTrue : FlatSpec ctx fp d (fun st => P st ∧ cond.eval st.frame ≠ 0) a Q)
    (hFalse : FlatSpec ctx fp d (fun st => P st ∧ cond.eval st.frame = 0) b Q) :
    FlatSpec ctx fp d P (.ite cond a b) Q := by
  intro st hP
  by_cases hZero : cond.eval st.frame = 0
  · obtain ⟨st', r⟩ := hFalse st ⟨hP, hZero⟩
    exact ⟨st', Reaches.ite_false hZero r.reach, r.frame, r.post⟩
  · obtain ⟨st', r⟩ := hTrue st ⟨hP, hZero⟩
    exact ⟨st', Reaches.ite_true hZero r.reach, r.frame, r.post⟩

/-- Consequence rule strengthening the precondition and weakening the postcondition. -/
public theorem FlatSpec.conseq {d : Nat} {P P' Q Q' : Flat.State w → Prop} {code : Flat.Stmt}
    (hSpec : FlatSpec ctx fp d P code Q) (hPre : ∀ st, P' st → P st) (hPost : ∀ st, Q st → Q' st) :
    FlatSpec ctx fp d P' code Q' := by
  intro st hP'
  obtain ⟨st', r⟩ := hSpec st (hPre st hP')
  exact ⟨st', r.reach, r.frame, hPost st' r.post⟩

/-- Widens the write-footprint of a `FlatSpec`. -/
public theorem FlatSpec.weaken {fp₁ fp₂ : Footprint} {d : Nat} {P Q : Flat.State w → Prop}
    {code : Flat.Stmt} (hSpec : FlatSpec ctx fp₁ d P code Q) (hLe : fp₁.Le fp₂) :
    FlatSpec ctx fp₂ d P code Q := by
  intro st hP
  obtain ⟨st', r⟩ := hSpec st hP
  exact ⟨st', r.reach, r.frame.mono hLe rfl, r.post⟩

/-- Rewrites the cost delta of a `FlatSpec`. -/
public theorem FlatSpec.castCost {d₁ d₂ : Nat} {P Q : Flat.State w → Prop} {code : Flat.Stmt}
    (hSpec : FlatSpec ctx fp d₁ P code Q) (hCost : d₁ = d₂) : FlatSpec ctx fp d₂ P code Q := by
  subst hCost
  exact hSpec

/-- Frame rule conjoining any state invariant `R` preserved by `FramePreserved fp d`. -/
public theorem FlatSpec.frame {d : Nat} {P Q R : Flat.State w → Prop} {code : Flat.Stmt}
    (hSpec : FlatSpec ctx fp d P code Q)
    (hPres : ∀ st st', FramePreserved fp d st st' → R st → R st') :
    FlatSpec ctx fp d (fun st => P st ∧ R st) code (fun st => Q st ∧ R st) := by
  intro st hPR
  obtain ⟨st', r⟩ := hSpec st hPR.1
  exact ⟨st', r.reach, r.frame, r.post, hPres st st' r.frame hPR.2⟩

/-- Lifts a straight-line register block accepted by `isPure` into a zero-cost `FlatSpec`. -/
public theorem FlatSpec.of_isPure {P Q : Flat.State w → Prop} {code : Flat.Stmt}
    (hp : isPure code = true) (hw : ∀ d ∈ pureWrites code, fp.slots d)
    (hPost : ∀ st, P st → Q { st with frame := runPure st.frame code }) :
    FlatSpec ctx fp 0 P code Q := fun st hP =>
  ⟨_, Reaches.of_isPure hp, FramePreserved.of_isPure hp hw, hPost st hP⟩

end Combinators

/-! ## Counted loop rule -/

/-- Specification of a canonical counted `Flat` loop that increments `cnt` from `0` to `count`.
This is data. -/
public structure LoopCountSpec (w : Nat) where
  /-- Flat execution context -/
  ctx : Flat.Ctx w
  /-- write-footprint covering the loop body, `cnt`, and `test` -/
  fp : Footprint
  /-- cost charged by each iteration of `body` -/
  bodyCost : Nat
  /-- loop-counter slot index -/
  cnt : Nat
  /-- loop-guard comparison slot index -/
  test : Nat
  /-- total number of iterations -/
  count : Nat
  /-- loop body statements executed between the exit check and counter increment -/
  body : List Flat.Stmt
  /-- loop invariant parameterized by iteration index `0 ≤ i ≤ count` -/
  inv : Nat → Flat.State w → Prop

/-- Canonical counted-loop `Flat.Stmt` associated with a `LoopCountSpec`. -/
@[expose]
public def LoopCountSpec.stmt (spec : LoopCountSpec w) : Flat.Stmt :=
  .block
    (.loop
      (seqs
        ([.bin spec.test .ult (.slot spec.cnt) (.imm spec.count),
            .ite (.slot spec.test) .skip (.br 1)] ++
          spec.body ++
          [.bin spec.cnt .add (.slot spec.cnt) (.imm 1), .br 0])))

/-- Proof obligations for `FlatSpec.loopCount`. This is proof-only evidence. -/
public structure LoopCountReq (spec : LoopCountSpec w) : Prop where
  /-- counter and guard slots are distinct -/
  cntNeTest : spec.cnt ≠ spec.test
  /-- counter slot is in the write-footprint -/
  cntMod : spec.fp.slots spec.cnt
  /-- guard slot is in the write-footprint -/
  testMod : spec.fp.slots spec.test
  /-- iteration count fits in `w`-bit unsigned arithmetic -/
  countLt : spec.count < 2 ^ w
  /-- updating `test` or `cnt` preserves `spec.inv` -/
  invIndep :
    ∀ i st k v,
      i ≤ spec.count →
        (k = spec.test ∨ k = spec.cnt) →
        spec.inv i st → spec.inv i { st with frame := st.frame.set k v }
  /-- each iteration advances `spec.inv i` to `spec.inv (i + 1)` while preserving `cnt` -/
  step :
    ∀ i,
      i < spec.count →
        FlatSpec spec.ctx spec.fp spec.bodyCost
          (fun st => spec.inv i st ∧ st.frame.slots spec.cnt = BitVec.ofNat w i) (seqs spec.body)
          (fun st => spec.inv (i + 1) st ∧ st.frame.slots spec.cnt = BitVec.ofNat w i)

/-- Internal loop invariant bundling frame preservation, user invariant, and counter value at
iteration `i`. This is proof-only evidence. -/
private structure LoopStepInv (spec : LoopCountSpec w) (st₀ : Flat.State w) (i : Nat)
    (cur : Flat.State w) : Prop where
  /-- cumulative frame preservation from the loop entry state `st₀` -/
  frame : FramePreserved spec.fp (i * spec.bodyCost) st₀ cur
  /-- user loop invariant at iteration `i` -/
  inv : spec.inv i cur
  /-- counter slot equals `i` -/
  cnt : cur.frame.slots spec.cnt = BitVec.ofNat w i

/-- Single continuing iteration of a `LoopCountSpec` loop when `i < spec.count`. -/
private theorem loopCount_step_iter {spec : LoopCountSpec w} (req : LoopCountReq spec)
    {st₀ cur : Flat.State w} {i : Nat} (hi : i < spec.count) (hInv : LoopStepInv spec st₀ i cur) :
    ∃ next,
      Ends spec.ctx
          (seqs
            ([.bin spec.test .ult (.slot spec.cnt) (.imm spec.count),
                .ite (.slot spec.test) .skip (.br 1)] ++
              spec.body ++
              [.bin spec.cnt .add (.slot spec.cnt) (.imm 1), .br 0]))
          cur (.branch 0 next) ∧
        LoopStepInv spec st₀ (i + 1) next := by
  have hiLt : i < 2 ^ w := Nat.lt_trans hi req.countLt
  have hCountLt := req.countLt
  have hOneLt : 1 < 2 ^ w := by omega
  let s0 : Flat.State w :=
    { cur with
      frame :=
        cur.frame.set spec.test
          (Flat.BinOp.ult.eval (cur.frame.slots spec.cnt) (BitVec.ofNat w spec.count)) }
  have hTestNe0 : (Flat.Operand.slot spec.test).eval s0.frame ≠ 0 := fun h0 => by
    have hNat := congrArg BitVec.toNat h0
    simp [s0, Flat.Operand.eval, hInv.cnt, Flat.BinOp.eval, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hiLt, Nat.mod_eq_of_lt req.countLt, hi, Nat.mod_eq_of_lt hOneLt] at hNat
  have hFp0 : FramePreserved spec.fp (i * spec.bodyCost) st₀ s0 := by
    simpa only [Nat.add_zero] using hInv.frame.trans (FramePreserved.set req.testMod)
  obtain ⟨sBody, rBody⟩ :=
    req.step i hi s0
      ⟨req.invIndep i cur spec.test _ (Nat.le_of_lt hi) (.inl rfl) hInv.inv,
        (set_slots_ne req.cntNeTest).trans hInv.cnt⟩
  let next : Flat.State w :=
    { sBody with
      frame :=
        sBody.frame.set spec.cnt
          (Flat.BinOp.add.eval (sBody.frame.slots spec.cnt) (BitVec.ofNat w 1)) }
  have hAdd :
    Flat.BinOp.add.eval (sBody.frame.slots spec.cnt) (BitVec.ofNat w 1) =
      BitVec.ofNat w (i + 1) := by
    rw [rBody.post.2]
    exact
      BitVec.eq_of_toNat_eq
        (by
          simp [Flat.BinOp.eval, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hiLt,
            Nat.mod_eq_of_lt hOneLt])
  have hGuard :
    Reaches spec.ctx
      (seqs
        [.bin spec.test .ult (.slot spec.cnt) (.imm spec.count),
          .ite (.slot spec.test) .skip (.br 1)])
      cur s0 :=
    Reaches.seqs_cons (ss := [_])
      (Reaches.bin cur spec.test .ult (.slot spec.cnt) (.imm spec.count))
      (Reaches.ite_true hTestNe0 (Reaches.skip s0))
  have hTail :
    Ends spec.ctx (seqs [.bin spec.cnt .add (.slot spec.cnt) (.imm 1), .br 0]) sBody
      (.branch 0 next) :=
    Ends.seqs_cons (Reaches.bin sBody spec.cnt .add (.slot spec.cnt) (.imm 1))
      (by simpa [seqs, next, Flat.Operand.eval] using Ends.br next 0)
  have hFpNext : FramePreserved spec.fp ((i + 1) * spec.bodyCost) st₀ next :=
    ((hFp0.trans rBody.frame).trans (FramePreserved.set req.cntMod)).mono (.refl _)
      (by rw [Nat.add_zero, Nat.add_mul, Nat.one_mul])
  exact
    ⟨next, by
      simpa [List.append_assoc] using
        Ends.seqs_append hGuard (Ends.seqs_append rBody.reach hTail (by simp)) (by simp),
      hFpNext, req.invIndep (i + 1) sBody spec.cnt _ hi (.inr rfl) rBody.post.1,
      set_slots_self.trans hAdd⟩

/-- Exiting iteration of a `LoopCountSpec` loop when `i = spec.count`. -/
private theorem loopCount_exit_iter {spec : LoopCountSpec w} (req : LoopCountReq spec)
    {st₀ cur : Flat.State w} (hInv : LoopStepInv spec st₀ spec.count cur) :
    ∃ st',
      Ends spec.ctx
          (seqs
            ([.bin spec.test .ult (.slot spec.cnt) (.imm spec.count),
                .ite (.slot spec.test) .skip (.br 1)] ++
              spec.body ++
              [.bin spec.cnt .add (.slot spec.cnt) (.imm 1), .br 0]))
          cur (.branch 1 st') ∧
        LoopStepInv spec st₀ spec.count st' := by
  let s0 : Flat.State w :=
    { cur with
      frame :=
        cur.frame.set spec.test
          (Flat.BinOp.ult.eval (cur.frame.slots spec.cnt) (BitVec.ofNat w spec.count)) }
  have hTest0 : (Flat.Operand.slot spec.test).eval s0.frame = 0 := by
    simp only [s0, Flat.Operand.eval, set_slots_self, hInv.cnt, Flat.BinOp.eval, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt req.countLt, Nat.lt_irrefl, ↓reduceIte]
  have hFp0 : FramePreserved spec.fp (spec.count * spec.bodyCost) st₀ s0 := by
    simpa only [Nat.add_zero] using hInv.frame.trans (FramePreserved.set req.testMod)
  exact
    ⟨s0,
      Ends.seqs_cons (Reaches.bin cur spec.test .ult (.slot spec.cnt) (.imm spec.count))
        (Ends.seqs_stop (Ends.ite_false hTest0 (Ends.br s0 1)) (fun _ => nofun)),
      hFp0, req.invIndep spec.count cur spec.test _ (Nat.le_refl _) (.inl rfl) hInv.inv,
      (set_slots_ne req.cntNeTest).trans hInv.cnt⟩

/-- Hoare rule for a canonical counted loop executing `spec.body` for `spec.count` iterations. -/
public theorem FlatSpec.loopCount {spec : LoopCountSpec w} (req : LoopCountReq spec) :
    FlatSpec spec.ctx spec.fp (spec.count * spec.bodyCost)
      (fun st => spec.inv 0 st ∧ st.frame.slots spec.cnt = 0) spec.stmt
      (fun st => spec.inv spec.count st ∧ st.frame.slots spec.cnt = BitVec.ofNat w spec.count) := by
  intro st₀ hInit
  let bodyStmt :=
    seqs
      ([.bin spec.test .ult (.slot spec.cnt) (.imm spec.count),
          .ite (.slot spec.test) .skip (.br 1)] ++
        spec.body ++
        [.bin spec.cnt .add (.slot spec.cnt) (.imm 1), .br 0])
  obtain ⟨out, hLoopEnds, hDone⟩ :=
    Ends.loop (ctx := spec.ctx) (body := bodyStmt) (LoopStepInv spec st₀)
      (fun out => ∃ st', out = .branch 1 st' ∧ LoopStepInv spec st₀ spec.count st') spec.count
      (fun i cur hi hInv => by
        by_cases hlt : i < spec.count
        · exact Or.inl ⟨hlt, loopCount_step_iter req hlt hInv⟩
        · have heq : i = spec.count := by omega
          subst heq
          obtain ⟨st', hEnd, hInv'⟩ := loopCount_exit_iter req hInv
          exact Or.inr ⟨.branch 1 st', hEnd, fun _ => nofun, st', rfl, hInv'⟩)
      0 st₀ (Nat.zero_le _) ⟨by simpa using FramePreserved.refl spec.fp st₀, hInit.1, hInit.2⟩
  obtain ⟨st', rfl, hInvEnd⟩ := hDone
  exact ⟨st', (Ends.block hLoopEnds).2, hInvEnd.frame, hInvEnd.inv, hInvEnd.cnt⟩

end Millipede.Lower.Sim
