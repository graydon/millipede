module

public import Millipede.Compile.LinSem
public import Millipede.Backend.LinStep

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

/-- A future store description: access width, base address operand, and constant offset. This is
data. -/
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
  have hpc := agree.pc
  have hvals := agree.vals
  have hworld := agree.world
  have hcost := agree.cost
  have hcalls := agree.calls
  have hreg := agree.regions
  cases old with
  | mk pc vals mem world cost calls =>
    cases new with
    | mk pc' vals' mem' world' cost' calls' =>
      cases mem
      cases mem'
      dsimp only at hpc hvals hworld hcost hcalls hreg bytes
      subst hpc hvals hworld hcost hcalls hreg bytes
      rfl

/-- What a step of the new code reaches agrees with what the old code reaches. -/
private def ConfigAgree (code : List (Instr L)) : Config L width → Config L width → Prop
  | .running old, .running new => Agree code old new
  | .returned out, .returned out' => out' = out
  | _, _ => False

/-- Code position, valuation, and byte address for a pending-store query. This is data. -/
private structure PendingQuery (L : Type) (width : Nat) where
  /-- instruction sequence -/
  code : List (Instr L)
  /-- current program counter -/
  pc : Nat
  /-- current slot valuation -/
  vals : L → Word width
  /-- memory byte address being checked -/
  addr : Nat

/-- A step past a store keeps a pending byte pending, unless the store writes it. -/
private theorem pending_store (q : PendingQuery L width) {s : PendingStore L} {src : Operand L}
    (hi : q.code[q.pc]? = some (.store s.w s.addr s.offset src))
    (pending : Pending q.code q.pc q.vals q.addr)
    (outside :
      ¬(effectiveAddr (Operand.eval q.vals s.addr) s.offset ≤ q.addr ∧
          q.addr < effectiveAddr (Operand.eval q.vals s.addr) s.offset + s.w.bytes)) :
    Pending q.code (q.pc + 1) q.vals q.addr := by
  obtain ⟨s', p⟩ := pending
  have over := p.over
  rw [drop_of_get hi] at over
  simp only [overwritten, Bool.or_eq_true, decide_eq_true_eq] at over
  rcases over with ⟨hw, ha, ho⟩ | over
  · rw [hw, ha, ho] at outside
    exact absurd ⟨p.lo, p.hi⟩ outside
  · exact ⟨s', ⟨over, p.lo, p.hi⟩⟩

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
  refine ⟨s, ⟨over', ?_, ?_⟩⟩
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

/-- A code index together with the instruction located there. This is a mix: `code`, `pc`, and
`instr` are data, and `atPc` is a proof. -/
private structure CodePos (L : Type) where
  /-- instruction sequence -/
  code : List (Instr L)
  /-- instruction index -/
  pc : Nat
  /-- instruction at `pc` -/
  instr : Instr L
  /-- `instr` sits at index `pc` of `code` -/
  atPc : code[pc]? = some instr

/-- An instruction that sets `dst` keeps the addresses of the stores ahead, which do not read it. -/
private theorem keeps_setVal (pos : CodePos L) {dst : L} (vals : L → Word width)
    (value : Word width)
    (shape :
      ∀ w addr offset rest,
        overwritten w addr offset (pos.instr :: rest) =
          (decide (addr ≠ .loc dst) && overwritten w addr offset rest)) :
    ∀ w addr offset,
      overwritten w addr offset (pos.code.drop pos.pc) = true →
        overwritten w addr offset (pos.code.drop (pos.pc + 1)) = true ∧
          Operand.eval (setVal vals dst value) addr = Operand.eval vals addr := by
  intro w addr offset over
  rw [drop_of_get pos.atPc, shape] at over
  simp only [Bool.and_eq_true, decide_eq_true_eq] at over
  refine ⟨over.2, ?_⟩
  cases addr with
  | imm => rfl
  | loc l =>
    simp only [Operand.eval, setVal, ite_eq_right_iff]
    exact fun e => absurd (congrArg Operand.loc e) over.1

/-- Helper for `step_agree` at a `store` instruction. -/
private theorem step_agree_store (ctx : DeadStepCtx L width) {s : PendingStore L} {src : Operand L}
    (hi : ctx.code[ctx.old.pc]? = some (.store s.w s.addr s.offset src))
    (hj :
      (dropDeadStores ctx.code)[ctx.new.pc]? =
        some (dropStore (ctx.code.drop (ctx.old.pc + 1)) (.store s.w s.addr s.offset src))) :
    ∃ config',
      step ctx.setting (dropDeadStores ctx.code) ctx.new = some config' ∧
        ConfigAgree ctx.code ctx.config config' := by
  cases ctx with
  | mk setting code old new config agree
    h =>
    dsimp only at hi hj ⊢
    rw [step_store setting hi] at h
    simp only [storeWord] at h
    split at h
    · rename_i writable
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      have differs :
        ∀ (newMem : Memory) a,
          (∀ a,
              ¬(effectiveAddr (Operand.eval old.vals s.addr) s.offset ≤ a ∧
                    a < effectiveAddr (Operand.eval old.vals s.addr) s.offset + s.w.bytes) →
                newMem.bytes a = new.mem.bytes a) →
            (∀ a,
              (effectiveAddr (Operand.eval old.vals s.addr) s.offset ≤ a ∧
                  a < effectiveAddr (Operand.eval old.vals s.addr) s.offset + s.w.bytes) →
                newMem.bytes a ≠
                  (old.mem.writeNat (effectiveAddr (Operand.eval old.vals s.addr) s.offset)
                        s.w.bytes (Operand.eval old.vals src).toNat).bytes
                    a →
                Pending code (old.pc + 1) old.vals a) →
            newMem.bytes a ≠
              (old.mem.writeNat (effectiveAddr (Operand.eval old.vals s.addr) s.offset) s.w.bytes
                    (Operand.eval old.vals src).toNat).bytes
                a →
            Pending code (old.pc + 1) old.vals a := by
        intro newMem a outside inside ne
        by_cases range :
          effectiveAddr (Operand.eval old.vals s.addr) s.offset ≤ a ∧
            a < effectiveAddr (Operand.eval old.vals s.addr) s.offset + s.w.bytes
        · exact inside a range ne
        · rw [outside a range, Memory.writeNat_bytes_apart _ _ (by omega)] at ne
          exact pending_store ⟨code, old.pc, old.vals, a⟩ hi (agree.bytes a ne) range
      simp only [dropStore] at hj
      split at hj
      · rename_i dead
        refine ⟨_, step_tick setting hj, ?_⟩
        exact
          ⟨by simp only [agree.pc], agree.vals, agree.world, by
            simp only [agree.cost, Nat.add_zero], agree.calls, by
            simp only [agree.regions, Memory.writeNat, Memory.writeBytes], fun a ne =>
            differs new.mem a (fun _ _ => rfl) (fun a range _ => ⟨s, ⟨dead, range.1, range.2⟩⟩) ne⟩
      · rw [step_store setting hj, storeWord, agree.vals,
          (Memory.access_of_regions agree.regions _ _).2]
        simp only [writable, ↓reduceIte, Option.map_some]
        refine
          ⟨_, rfl, by simp only [agree.pc], rfl, agree.world, agree.cost, agree.calls, by
            simp only [agree.regions, Memory.writeNat, Memory.writeBytes], fun a ne =>
            differs _ a (fun a range => Memory.writeNat_bytes_apart _ _ (by omega))
              (fun a range ne' => absurd (Memory.writeNat_bytes_inside _ _ range) ne') ne⟩
    · cases h

/-- Helper for `step_agree` at instructions that clear all pending stores and stay unchanged. -/
private theorem step_agree_quiet (ctx : DeadStepCtx L width) {instr : Instr L}
    (hi : ctx.code[ctx.old.pc]? = some instr)
    (quiet : ∀ w addr offset rest, overwritten w addr offset (instr :: rest) = false)
    (keep : ∀ rest, dropStore rest instr = instr) :
    ∃ config',
      step ctx.setting (dropDeadStores ctx.code) ctx.new = some config' ∧
        ConfigAgree ctx.code ctx.config config' := by
  have hj :
    (dropDeadStores ctx.code)[ctx.new.pc]? =
      some (dropStore (ctx.code.drop (ctx.old.pc + 1)) instr) := by
    rw [ctx.agree.pc, dropDeadStores_get, hi]
    rfl
  have hEq : ctx.new = ctx.old :=
    ctx.agree.eq fun a ⟨s, p⟩ => by
      have over := p.over
      rw [drop_of_get hi, quiet] at over
      cases over
  refine ⟨ctx.config, ?_, ?_⟩
  · rw [← ctx.stepped, hEq]
    exact step_congr ctx.setting (by rw [← hEq, hj, hEq, hi, keep]) (dropDeadStores_labels ctx.code)
  · cases ctx.config with
    | running => exact Agree.refl _ _
    | returned => rfl

/-- Preconditions for a single-slot value-defining step in `step_agree`. This is proof-only
evidence. -/
private structure SetValStepOk (ctx : DeadStepCtx L width) (instr : Instr L) (dst : L)
    (val : Word width) : Prop where
  /-- `instr` sits at `ctx.old.pc` in `ctx.code` -/
  atOld : ctx.code[ctx.old.pc]? = some instr
  /-- the original code writes `val` to `dst` and advances `pc` -/
  oldStep : step ctx.setting ctx.code ctx.old = some (ctx.old.next (setVal ctx.old.vals dst val))
  /-- the rewritten code writes `val` to `dst` and advances `pc` -/
  newStep :
    step ctx.setting (dropDeadStores ctx.code) ctx.new =
      some (ctx.new.next (setVal ctx.new.vals dst val))
  /-- `overwritten` passes through `instr` whenever `addr ≠ .loc dst` -/
  shape :
    ∀ w addr offset rest,
      overwritten w addr offset (instr :: rest) =
        (decide (addr ≠ .loc dst) && overwritten w addr offset rest)

/-- Helper for `step_agree` at value-defining instructions that write one slot `dst`. -/
private theorem step_agree_setVal (ctx : DeadStepCtx L width) {instr : Instr L} {dst : L}
    {val : Word width} (ok : SetValStepOk ctx instr dst val) :
    ∃ config',
      step ctx.setting (dropDeadStores ctx.code) ctx.new = some config' ∧
        ConfigAgree ctx.code ctx.config config' := by
  cases ctx with
  | mk setting code old new config agree
    h =>
    have hOld := ok.oldStep
    have hNew := ok.newStep
    have hAt := ok.atOld
    have hSh := ok.shape
    dsimp only at hOld hNew hAt hSh ⊢
    rw [hOld] at h
    cases h
    refine ⟨_, hNew, ?_⟩
    simp only [State.next, ConfigAgree, agree.vals]
    exact agree.next (keeps_setVal ⟨code, old.pc, instr, hAt⟩ old.vals val hSh)

/-- One step of the new code follows one step of the old code from agreeing states. -/
private theorem step_agree (ctx : DeadStepCtx L width) :
    ∃ config',
      step ctx.setting (dropDeadStores ctx.code) ctx.new = some config' ∧
        ConfigAgree ctx.code ctx.config config' := by
  cases ctx with
  | mk setting code old new config agree h =>
    dsimp only at ⊢
    cases hi : code[old.pc]? with
    | none =>
      rw [step_none setting hi] at h
      cases h
    | some
      instr =>
      have hj :
        (dropDeadStores code)[new.pc]? = some (dropStore (code.drop (old.pc + 1)) instr) := by
        rw [agree.pc, dropDeadStores_get, hi]
        rfl
      cases instr
      case store w addr offset src =>
        exact
          step_agree_store ⟨setting, code, old, new, config, agree, h⟩ (s := ⟨w, addr, offset⟩) hi
            hj
      case mov dst src =>
        exact
          step_agree_setVal ⟨setting, code, old, new, config, agree, h⟩
            ⟨hi, step_mov setting hi, by
              rw [← agree.vals]
              exact step_mov setting hj, fun w a o r => rfl⟩
      case bin dst op lhs rhs =>
        exact
          step_agree_setVal ⟨setting, code, old, new, config, agree, h⟩
            ⟨hi, step_bin setting hi, by
              rw [← agree.vals]
              exact step_bin setting hj, fun w a o r => rfl⟩
      case frameAddr dst offset =>
        exact
          step_agree_setVal ⟨setting, code, old, new, config, agree, h⟩
            ⟨hi, step_frameAddr setting hi, step_frameAddr setting hj, fun w a o r => rfl⟩
      case tick n | label
        _ =>
        first
        | ( rw [step_tick setting hi] at h
            cases h
            refine ⟨_, step_tick setting hj, ?_⟩)
        | ( rw [step_label setting hi] at h
            cases h
            refine ⟨_, step_label setting hj, ?_⟩)
        exact
          ⟨by simp only [agree.pc], agree.vals, agree.world, by simp only [agree.cost], agree.calls,
            agree.regions, fun a ne =>
            pending_next
              (fun w addr offset over => by
                rw [drop_of_get hi] at over
                exact ⟨over, rfl⟩)
              (agree.bytes a ne)⟩
      all_goals
        exact
          step_agree_quiet ⟨setting, code, old, new, config, agree, h⟩ hi (fun w a o r => rfl)
            (fun _ => rfl)

/-- Every run of the old code that returns is followed by the new code from agreeing states to the
same return. -/
private theorem runSteps_agree (setting : Setting L width) (code : List (Instr L))
    (out : Returned width) (steps : Nat) :
    ∀ old new : State L width,
      Agree code old new →
        runSteps setting code steps (.running old) = some (.returned out) →
        runSteps setting (dropDeadStores code) steps (.running new) = some (.returned out) := by
  induction steps with
  | zero =>
    intro _ _ _ h
    cases h
  | succ steps ih =>
    intro old new agree h
    simp only [runSteps] at h ⊢
    split at h
    · cases h
    · rename_i config stepped
      obtain ⟨config', stepped', agrees⟩ :=
        step_agree ⟨setting, code, old, new, config, agree, stepped⟩
      rw [stepped']
      cases config with
      | running _ =>
        cases config' with
        | running _ => exact ih _ _ agrees h
        | returned _ => cases agrees
      | returned _ =>
        cases config' with
        | running _ => cases agrees
        | returned _ =>
          cases agrees
          simp only [runSteps_returned] at h ⊢
          exact h

/-- The function `fn'` returns, on words of `width` bits, whatever `fn` returns on the same call
and setting. -/
@[expose]
public def Keeps (width : Nat) (fn fn' : Fn L) : Prop :=
  ∀ (setting : Setting L width) (call : CallInputs width) (out : Returned width),
    fn.Runs setting call.args call.mem call.world out →
      fn'.Runs setting call.args call.mem call.world out

/-- What a function returns, it returns with its dead stores dropped. -/
public theorem dropDeadStoresFn_runs (fn : Fn L) : Keeps width fn (dropDeadStoresFn fn) := by
  intro setting call out runs
  obtain ⟨⟨steps, ran⟩, results⟩ := runs
  refine ⟨⟨steps, ?_⟩, results⟩
  simp only [Fn.run, Fn.entry, dropDeadStoresFn] at ran ⊢
  cases hentry : enterFrame call.mem setting.dataAddr fn.dataBytes <;>
    simp only [hentry, Option.bind_none, Option.bind_some, reduceCtorEq] at ran ⊢
  cases hvals : setVals (setting.junk 0) fn.params call.args <;>
    simp only [hvals, Option.map_none, Option.map_some, Option.bind_none, Option.bind_some,
      reduceCtorEq] at ran ⊢
  obtain ⟨config, ran, left⟩ := Option.map_eq_some_iff.mp ran
  cases config with
  | running _ => cases left
  | returned out' =>
    rw [runSteps_agree setting fn.code out' steps _ _ (Agree.refl _ _) ran]
    simpa using left

end Simulation

end Millipede.Backend
