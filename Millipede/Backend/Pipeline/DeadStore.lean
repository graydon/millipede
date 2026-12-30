module

public import Millipede.Compile.LinSem
public import Millipede.Backend.LinStep
import Millipede.Backend.Pipeline.Opt

/-!
# Dropping dead stores

`dropDeadStores` replaces a store by `tick 0` when a later store of the same width, address operand
and offset writes the same bytes before anything reads memory or changes the address. Between the
two only stores, ticks and the instructions `mov`, `bin` and `frameAddr` of other destinations may
run. A `tick 0` charges nothing and selects to no instruction, so the code keeps its indices and
labels. An inline callee that returns a structure zero-initialises the structure's slot and then
stores every field, and this pass drops the zeroing stores.

`dropDeadStoresFn_runs` says that what a function returns, the function with its dead stores
dropped returns too. The runs agree but for memory, which differs only in bytes that a store still
ahead overwrites, `Agree`, and `step_agree` keeps that through one step.
-/

namespace Millipede.Backend

open Millipede.Lin
open Millipede.Flat (Width)

/-- The code from an index whose instruction is `instr` is `instr` and the code after it. -/
private theorem drop_of_get {L : Type} {code : List (Instr L)} {pc : Nat} {instr : Instr L}
    (h : code[pc]? = some instr) : code.drop pc = instr :: code.drop (pc + 1) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.drop_eq_getElem_cons lt, eq]

variable {L : Type} [DecidableEq L]

/-- Whether the code `rest` stores `width` bytes through `addr` at `offset` before any instruction
reads memory, jumps, calls or sets the location `addr` reads. -/
@[expose]
public def overwritten (width : Width) (addr : Operand L) (offset : Nat) : List (Instr L) → Bool
  | [] => false
  | instr :: rest =>
    match instr with
    | .store width' addr' offset' _ =>
      decide (width' = width ∧ addr' = addr ∧ offset' = offset) ||
        overwritten width addr offset rest
    | .mov dst _ | .bin dst _ _ _ | .frameAddr dst _ =>
      decide (addr ≠ .loc dst) && overwritten width addr offset rest
    | .tick _ | .label _ => overwritten width addr offset rest
    | _ => false

/-- The instruction `instr` followed by `rest`, with a store `overwritten` finds replaced by
`tick 0`. -/
public def dropStore (rest : List (Instr L)) (instr : Instr L) : Instr L :=
  match instr with
  | .store width addr offset src =>
    if overwritten width addr offset rest then .tick 0 else .store width addr offset src
  | _ => instr

/-- The code with every dead store replaced by `tick 0`. -/
public def dropDeadStores : List (Instr L) → List (Instr L)
  | [] => []
  | instr :: rest => dropStore rest instr :: dropDeadStores rest

/-- The function with every dead store of its code replaced by `tick 0`. -/
@[expose]
public def dropDeadStoresFn (fn : Fn L) : Fn L :=
  { fn with code := Backend.dropDeadStores fn.code }

/-- The instruction at an index of the new code is the old one, perhaps dropped. -/
private theorem dropDeadStores_get (code : List (Instr L)) (pc : Nat) :
    (dropDeadStores code)[pc]? = code[pc]?.map (dropStore (code.drop (pc + 1))) := by
  induction code generalizing pc with
  | nil => simp [dropDeadStores]
  | cons instr rest ih => cases pc <;> simp [dropDeadStores, ih]

/-- Dropping stores keeps every label where it was. -/
private theorem dropDeadStores_labels (code : List (Instr L)) (l : Nat) :
    findLabel (dropDeadStores code) l = findLabel code l := by
  refine findLabel_congr ?_ l
  induction code with
  | nil => rfl
  | cons instr rest
    ih =>
    simp only [dropDeadStores, List.map_cons, ih, List.cons.injEq, and_true]
    cases instr with
    | store =>
      simp only [dropStore]
      split <;> rfl
    | _ => rfl

/-! ## The simulation -/

section Simulation

variable {width : Nat}

/-- A future store together with its access width, base address operand, and constant offset. This
is data. -/
public structure PendingStore (L : Type) where
  /-- byte width of the overwriting store -/
  w : Width
  /-- address operand of the overwriting store -/
  addr : Operand L
  /-- byte offset of the overwriting store -/
  offset : Nat

/-- Evidence that store `s` overwrites byte `a` ahead of index `pc` under valuation `vals`. This
is proof-only evidence. -/
public structure PendingAt (code : List (Instr L)) (pc : Nat) (vals : L → Word width) (a : Nat)
    (s : PendingStore L) : Prop where
  /-- `s` overwrites ahead of `pc` without intervening reads or address updates -/
  over : overwritten s.w s.addr s.offset (code.drop pc) = true
  /-- byte `a` is at or after the store's start address -/
  lo : effectiveAddr (Operand.eval vals s.addr) s.offset ≤ a
  /-- byte `a` is strictly before the store's end address -/
  hi : a < effectiveAddr (Operand.eval vals s.addr) s.offset + s.w.bytes

/-- The byte at `a` lies under a store still ahead of the index `pc`, under the valuation `vals`,
which writes it before anything reads it. -/
@[expose]
public def Pending (code : List (Instr L)) (pc : Nat) (vals : L → Word width) (a : Nat) : Prop :=
  ∃ s : PendingStore L, PendingAt code pc vals a s

/-- The state `new` of the new code agrees with the state `old` of the old code: they differ only
in bytes of memory that are pending. This is proof-only evidence. -/
public structure Agree (code : List (Instr L)) (old new : State L width) : Prop where
  /-- the same index -/
  pc : new.pc = old.pc
  /-- the same valuation -/
  vals : new.vals = old.vals
  /-- the same events -/
  world : new.world = old.world
  /-- the same cost -/
  cost : new.cost = old.cost
  /-- the same count of calls -/
  calls : new.calls = old.calls
  /-- the memories have the same regions -/
  regions : new.mem.regions = old.mem.regions
  /-- a byte that differs is pending -/
  bytes : ∀ a, new.mem.bytes a ≠ old.mem.bytes a → Pending code old.pc old.vals a

/-- A state agrees with itself. -/
public theorem Agree.refl (code : List (Instr L)) (state : State L width) :
    Agree code state state :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => absurd rfl h⟩

/-- States that agree where nothing is pending are equal. -/
public theorem Agree.eq {code : List (Instr L)} {old new : State L width}
    (agree : Agree code old new) (none : ∀ a, ¬Pending code old.pc old.vals a) : new = old := by
  have bytes : new.mem.bytes = old.mem.bytes :=
    funext fun a => Classical.byContradiction fun h => none a (agree.bytes a h)
  cases old
  cases new
  simp only [State.mk.injEq]
  refine ⟨agree.pc, agree.vals, ?_, agree.world, agree.cost, agree.calls⟩
  cases ‹Memory›
  cases ‹Memory›
  simp only [Memory.mk.injEq]
  exact ⟨bytes, agree.regions⟩

/-- What a step of the new code reaches agrees with what the old code reaches. -/
private abbrev ConfigAgree (code : List (Instr L)) : Config L width → Config L width → Prop :=
  Opt.ConfigRel (Agree code)

/-- A step that sets a location other than an address keeps a pending byte pending. -/
private theorem pending_next {code : List (Instr L)} {pc a : Nat} {vals vals' : L → Word width}
    (keeps :
      ∀ w addr offset,
        overwritten w addr offset (code.drop pc) = true →
          overwritten w addr offset (code.drop (pc + 1)) = true ∧
            Operand.eval vals' addr = Operand.eval vals addr)
    (pending : Pending code pc vals a) : Pending code (pc + 1) vals' a := by
  obtain ⟨s, p⟩ := pending
  obtain ⟨over', same⟩ := keeps s.w s.addr s.offset p.over
  refine ⟨s, over', ?_, ?_⟩
  · rw [same]
    exact p.lo
  · rw [same]
    exact p.hi

/-- A step that writes no memory and keeps the addresses of the stores ahead keeps agreement. -/
public theorem Agree.next {code : List (Instr L)} {old new : State L width}
    (agree : Agree code old new) {vals : L → Word width}
    (keeps :
      ∀ w addr offset,
        overwritten w addr offset (code.drop old.pc) = true →
          overwritten w addr offset (code.drop (old.pc + 1)) = true ∧
            Operand.eval vals addr = Operand.eval old.vals addr) :
    Agree code
      { old with
        pc := old.pc + 1, vals }
      { new with
        pc := new.pc + 1, vals } :=
  ⟨by simp [agree.pc], rfl, agree.world, agree.cost, agree.calls, agree.regions, fun a h =>
    pending_next keeps (agree.bytes a h)⟩

/-- Context for checking one step of `dropDeadStores`. This is a mix: `setting`, `code`, `old`,
`new`, and `config` are data, while `agree` and `stepped` are proofs. -/
private structure DeadStepCtx (L : Type) [DecidableEq L] (width : Nat) where
  /-- execution setting -/
  setting : Setting L width
  /-- original code -/
  code : List (Instr L)
  /-- state of the original code -/
  old : State L width
  /-- state of the rewritten code -/
  new : State L width
  /-- resulting configuration of the original code -/
  config : Config L width
  /-- `new` agrees with `old` on all non-pending bytes -/
  agree : Agree code old new
  /-- the original code steps to `config` -/
  stepped : step setting code old = some config

/-- Helper for `step_agree` at a `store` instruction. -/
private theorem step_agree_store (ctx : DeadStepCtx L width) {s : PendingStore L} {src : Operand L}
    (hi : ctx.code[ctx.old.pc]? = some (.store s.w s.addr s.offset src))
    (hj :
      (dropDeadStores ctx.code)[ctx.new.pc]? =
        some (dropStore (ctx.code.drop (ctx.old.pc + 1)) (.store s.w s.addr s.offset src))) :
    ∃ config',
      step ctx.setting (dropDeadStores ctx.code) ctx.new = some config' ∧
        ConfigAgree ctx.code ctx.config config' := by
  have h := ctx.stepped
  rw [step_store ctx.setting hi] at h
  simp only [storeWord] at h
  split at h
  · rename_i writable
    simp only [Option.map_some, Option.some.injEq] at h
    rw [← h]
    let base := effectiveAddr (Operand.eval ctx.old.vals s.addr) s.offset
    have differs :
      ∀ (newMem : Memory) a,
        (∀ a, ¬(base ≤ a ∧ a < base + s.w.bytes) → newMem.bytes a = ctx.new.mem.bytes a) →
          (∀ a,
            (base ≤ a ∧ a < base + s.w.bytes) →
              newMem.bytes a ≠
                (ctx.old.mem.writeNat base s.w.bytes (Operand.eval ctx.old.vals src).toNat).bytes
                  a →
              Pending ctx.code (ctx.old.pc + 1) ctx.old.vals a) →
          newMem.bytes a ≠
            (ctx.old.mem.writeNat base s.w.bytes (Operand.eval ctx.old.vals src).toNat).bytes a →
          Pending ctx.code (ctx.old.pc + 1) ctx.old.vals a := by
      intro newMem a outside inside ne
      by_cases range : base ≤ a ∧ a < base + s.w.bytes
      · exact inside a range ne
      · rw [outside a range, Memory.writeNat_bytes_apart _ _ (by omega)] at ne
        obtain ⟨s', p⟩ := ctx.agree.bytes a ne
        have over := p.over
        rw [drop_of_get hi] at over
        simp only [overwritten, Bool.or_eq_true, decide_eq_true_eq] at over
        rcases over with ⟨hw, ha, ho⟩ | over
        · simp only [base, hw, ha, ho] at range
          exact absurd ⟨p.lo, p.hi⟩ range
        · exact ⟨s', over, p.lo, p.hi⟩
    simp only [dropStore] at hj
    split at hj
    · exact
        ⟨_, step_tick ctx.setting hj, by simp only [ctx.agree.pc], ctx.agree.vals, ctx.agree.world,
          by simp only [ctx.agree.cost, Nat.add_zero], ctx.agree.calls, by
          simp only [ctx.agree.regions, Memory.writeNat, Memory.writeBytes], fun a ne =>
          differs ctx.new.mem a (fun _ _ => rfl) (fun _ r _ => ⟨s, ‹_›, r.1, r.2⟩) ne⟩
    · rw [step_store ctx.setting hj, storeWord, ctx.agree.vals,
        (Memory.access_of_regions ctx.agree.regions _ _).2]
      simp only [writable, ↓reduceIte, Option.map_some]
      exact
        ⟨_, rfl, by simp only [ctx.agree.pc], rfl, ctx.agree.world, ctx.agree.cost, ctx.agree.calls,
          by simp only [ctx.agree.regions, Memory.writeNat, Memory.writeBytes], fun a ne =>
          differs _ a (fun _ r => Memory.writeNat_bytes_apart _ _ (by omega))
            (fun _ r ne' => absurd (Memory.writeNat_bytes_inside _ _ r) ne') ne⟩
  · cases h

/-- One step of the new code follows one step of the old code from agreeing states. -/
private theorem step_agree (ctx : DeadStepCtx L width) :
    ∃ config',
      step ctx.setting (dropDeadStores ctx.code) ctx.new = some config' ∧
        ConfigAgree ctx.code ctx.config config' := by
  have h := ctx.stepped
  cases hi : ctx.code[ctx.old.pc]? with
  | none =>
    rw [step_none ctx.setting hi] at h
    cases h
  | some
    instr =>
    have hj :
      (dropDeadStores ctx.code)[ctx.new.pc]? =
        some (dropStore (ctx.code.drop (ctx.old.pc + 1)) instr) := by
      rw [ctx.agree.pc, dropDeadStores_get, hi]
      rfl
    cases instr
    case store w addr offset src => exact step_agree_store ctx (s := ⟨w, addr, offset⟩) hi hj
    case mov dst _ | bin dst op lhs rhs | frameAddr dst
      _ =>
      rw [Opt.step_pureDef ctx.setting hi rfl] at h
      rw [← Option.some.inj h]
      refine ⟨_, Opt.step_pureDef ctx.setting hj rfl, ?_⟩
      simp only [State.next, ConfigAgree, ctx.agree.vals]
      refine ctx.agree.next fun w addr offset over => ?_
      rw [drop_of_get hi] at over
      simp only [overwritten, Bool.and_eq_true, decide_eq_true_eq] at over
      exact ⟨over.2, Opt.FactMap.eval_setVal_ne _ _ over.1⟩
    case tick _ | label
      _ =>
      first
      | ( rw [step_tick ctx.setting hi] at h
          rw [← Option.some.inj h]
          refine ⟨_, step_tick ctx.setting hj, ?_⟩)
      | ( rw [step_label ctx.setting hi] at h
          rw [← Option.some.inj h]
          refine ⟨_, step_label ctx.setting hj, ?_⟩)
      exact
        ⟨by simp only [ctx.agree.pc], ctx.agree.vals, ctx.agree.world, by
          simp only [ctx.agree.cost], ctx.agree.calls, ctx.agree.regions, fun a ne =>
          pending_next
            (fun _ _ _ over => by
              rw [drop_of_get hi] at over
              exact ⟨over, rfl⟩)
            (ctx.agree.bytes a ne)⟩
    all_goals
      have hEq : ctx.new = ctx.old :=
        ctx.agree.eq fun _ ⟨_, p⟩ => by
          have over := p.over
          rw [drop_of_get hi] at over
          cases over
      refine
        ⟨ctx.config, ?_, by
          cases ctx.config <;>
            first
            | exact Agree.refl _ _
            | rfl⟩
      rw [← ctx.stepped, hEq]
      exact
        step_congr ctx.setting
          (by
            rw [← hEq, hj, hEq, hi]
            rfl)
          (dropDeadStores_labels ctx.code)

/-- The function `fn'` returns, on words of `width` bits, whatever `fn` returns on the same call
and setting. -/
@[expose]
public def Keeps (width : Nat) (fn fn' : Fn L) : Prop :=
  ∀ (setting : Setting L width) (call : CallInputs width) (out : Returned width),
    fn.Runs setting call.args call.mem call.world out →
      fn'.Runs setting call.args call.mem call.world out

/-- What a function returns, it returns with its dead stores dropped. -/
public theorem dropDeadStoresFn_runs (fn : Fn L) : Keeps width fn (dropDeadStoresFn fn) := by
  intro setting call out ⟨⟨steps, ran⟩, results⟩
  obtain ⟨state, hentry, ran⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨config, ran, left⟩ := Option.map_eq_some_iff.mp ran
  cases config with
  | running _ => cases left
  | returned
    out' =>
    let sim : Opt.CfgSim L L width :=
      { srcSetting := setting, dstSetting := setting, srcCode := fn.code,
        dstCode := dropDeadStores fn.code, Inv := Agree fn.code,
        stepSim := fun old new cfg agree hs =>
          Opt.CfgSim.stepOne (step_agree ⟨setting, fn.code, old, new, cfg, agree, hs⟩) }
    obtain ⟨steps', ran'⟩ := sim.runSteps_returned (Agree.refl _ _) ran
    refine ⟨⟨steps', ?_⟩, results⟩
    rw [Fn.run,
      show Fn.entry setting (dropDeadStoresFn fn) call.args call.mem call.world = some state from
        hentry]
    simp only [Option.bind_some, dropDeadStoresFn,
      show runSteps setting (dropDeadStores fn.code) steps' (.running state) = some (.returned out')
          from ran',
      Option.map_some, left]

end Simulation

end Millipede.Backend
