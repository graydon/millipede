module

public import Millipede.Compile.LinSem
import Millipede.Backend.LinStep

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
@[expose] public def overwritten (width : Width) (addr : Operand L) (offset : Nat) : List (Instr L) → Bool
  | [] => false
  | instr :: rest =>
    match instr with
    | .store width' addr' offset' _ =>
      decide (width' = width ∧ addr' = addr ∧ offset' = offset) ||
        overwritten width addr offset rest
    | .mov dst _ | .bin dst _ _ _ | .frameAddr dst _ =>
      decide (addr ≠ .loc dst) && overwritten width addr offset rest
    | .tick _ => overwritten width addr offset rest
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
@[expose] public def dropDeadStoresFn (fn : Fn L) : Fn L :=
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
      simp only [dropStore]; split <;> rfl
    | _ => rfl

/-! ## The simulation -/

section Simulation

variable {width : Nat}

/-- The byte at `a` lies under a store still ahead of the index `pc`, under the valuation `vals`,
which writes it before anything reads it. -/
@[expose] public def Pending (code : List (Instr L)) (pc : Nat) (vals : L → Word width) (a : Nat) : Prop :=
  ∃ (w : Width) (addr : Operand L) (offset : Nat),
    overwritten w addr offset (code.drop pc) = true ∧
      effectiveAddr (Operand.eval vals addr) offset ≤ a ∧
      a < effectiveAddr (Operand.eval vals addr) offset + w.bytes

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
public theorem Agree.refl (code : List (Instr L)) (state : State L width) : Agree code state state :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => absurd rfl h⟩

/-- States that agree where nothing is pending are equal. -/
public theorem Agree.eq {code : List (Instr L)} {old new : State L width} (agree : Agree code old new)
    (none : ∀ a, ¬Pending code old.pc old.vals a) : new = old := by
  have bytes : new.mem.bytes = old.mem.bytes :=
    funext fun a => Classical.byContradiction fun h => none a (agree.bytes a h)
  cases old with
  | mk pc vals mem world cost calls =>
    cases new with
    | mk pc' vals' mem' world' cost' calls' =>
      cases mem; cases mem'
      obtain ⟨hpc, hvals, hworld, hcost, hcalls, hreg, -⟩ := agree
      dsimp only at hpc hvals hworld hcost hcalls hreg bytes
      subst hpc hvals hworld hcost hcalls hreg bytes
      rfl

/-- Bytes outside a write keep their value. -/
private theorem writeNat_outside (mem : Memory) {addr count value a : Nat}
    (outside : ¬(addr ≤ a ∧ a < addr + count)) :
    (mem.writeNat addr count value).bytes a = mem.bytes a := by
  simp [Memory.writeNat, Memory.writeBytes, Memory.natBytes, outside]

/-- Two memories written with the same value agree on the bytes written. -/
private theorem writeNat_inside (mem mem' : Memory) {addr count value a : Nat}
    (inside : addr ≤ a ∧ a < addr + count) :
    (mem.writeNat addr count value).bytes a = (mem'.writeNat addr count value).bytes a := by
  simp [Memory.writeNat, Memory.writeBytes, Memory.natBytes, inside]

/-- Whether bytes may be written depends only on the regions. -/
private theorem writable_regions {mem mem' : Memory} (regions : mem'.regions = mem.regions)
    (addr count : Nat) : mem'.writable addr count = mem.writable addr count := by
  simp [Memory.writable, regions]

/-- What a step of the new code reaches agrees with what the old code reaches. -/
private def ConfigAgree (code : List (Instr L)) : Config L width → Config L width → Prop
  | .running old, .running new => Agree code old new
  | .returned out, .returned out' => out' = out
  | _, _ => False

/-- A step past a store keeps a pending byte pending, unless the store writes it. -/
private theorem pending_store {code : List (Instr L)} {pc : Nat} {vals : L → Word width} {w : Width}
    {addr src : Operand L} {offset a : Nat} (hi : code[pc]? = some (.store w addr offset src))
    (pending : Pending code pc vals a)
    (outside :
      ¬(effectiveAddr (Operand.eval vals addr) offset ≤ a ∧
          a < effectiveAddr (Operand.eval vals addr) offset + w.bytes)) :
    Pending code (pc + 1) vals a := by
  obtain ⟨w', addr', offset', over, lo, hi'⟩ := pending
  rw [drop_of_get hi] at over
  simp only [overwritten, Bool.or_eq_true, decide_eq_true_eq] at over
  rcases over with ⟨rfl, rfl, rfl⟩ | over
  · exact absurd ⟨lo, hi'⟩ outside
  · exact ⟨w', addr', offset', over, lo, hi'⟩

/-- A step that sets a location other than an address keeps a pending byte pending. -/
private theorem pending_next {code : List (Instr L)} {pc : Nat} {vals vals' : L → Word width} {a : Nat}
    (keeps :
      ∀ w addr offset,
        overwritten w addr offset (code.drop pc) = true →
          overwritten w addr offset (code.drop (pc + 1)) = true ∧
            Operand.eval vals' addr = Operand.eval vals addr)
    (pending : Pending code pc vals a) : Pending code (pc + 1) vals' a := by
  obtain ⟨w, addr, offset, over, lo, hi⟩ := pending
  obtain ⟨over', same⟩ := keeps w addr offset over
  exact
    ⟨w, addr, offset, over', by
      rw [same]; exact lo, by
      rw [same]; exact hi⟩

/-- A step that writes no memory and keeps the addresses of the stores ahead keeps agreement. -/
public theorem Agree.next {code : List (Instr L)} {old new : State L width} (agree : Agree code old new)
    {vals : L → Word width}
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

/-- An instruction that sets `dst` keeps the addresses of the stores ahead, which do not read it. -/
private theorem keeps_setVal {code : List (Instr L)} {pc : Nat} {instr : Instr L} {dst : L}
    (hi : code[pc]? = some instr) (vals : L → Word width) (value : Word width)
    (shape :
      ∀ w addr offset rest,
        overwritten w addr offset (instr :: rest) =
          (decide (addr ≠ .loc dst) && overwritten w addr offset rest)) :
    ∀ w addr offset,
      overwritten w addr offset (code.drop pc) = true →
        overwritten w addr offset (code.drop (pc + 1)) = true ∧
          Operand.eval (setVal vals dst value) addr = Operand.eval vals addr := by
  intro w addr offset over
  rw [drop_of_get hi, shape] at over
  simp only [Bool.and_eq_true, decide_eq_true_eq] at over
  refine ⟨over.2, ?_⟩
  cases addr with
  | imm => rfl
  | loc l =>
    simp only [Operand.eval, setVal, ite_eq_right_iff]
    exact fun e => absurd (congrArg Operand.loc e) over.1

/-- **One step of the new code follows one step of the old code** from agreeing states. -/
private theorem step_agree (setting : Setting L width) (code : List (Instr L)) {old new : State L width}
    (agree : Agree code old new) {config : Config L width}
    (h : step setting code old = some config) :
    ∃ config',
      step setting (dropDeadStores code) new = some config' ∧ ConfigAgree code config config' := by
  cases hi : code[old.pc]? with
  | none =>
    rw [step_none setting hi] at h; cases h
  | some
    instr =>
    have hj : (dropDeadStores code)[new.pc]? = some (dropStore (code.drop (old.pc + 1)) instr) := by
      rw [agree.pc, dropDeadStores_get, hi]; rfl
    -- an instruction ahead of which no store is pending runs alike from equal states
    have alike :
      (∀ w addr offset rest, overwritten w addr offset (instr :: rest) = false) →
        (∀ rest, dropStore rest instr = instr) →
        ∃ config',
          step setting (dropDeadStores code) new = some config' ∧
            ConfigAgree code config config' := by
      intro quiet keep
      obtain rfl :=
        agree.eq fun a ⟨w, addr, offset, over, _⟩ => by
          rw [drop_of_get hi, quiet] at over; cases over
      refine ⟨config, ?_, ?_⟩
      · rw [← h]
        exact step_congr setting (by rw [hj, hi, keep]) (dropDeadStores_labels code)
      · cases config with
        | running => exact Agree.refl _ _
        | returned => rfl
    -- an instruction that sets a single destination and leaves memory unchanged
    have stepSet :
      ∀ {dst} {val : Word width},
        step setting code old = some (old.next (setVal old.vals dst val)) →
          step setting (dropDeadStores code) new = some (new.next (setVal new.vals dst val)) →
          (∀ w addr offset rest,
            overwritten w addr offset (instr :: rest) =
              (decide (addr ≠ .loc dst) && overwritten w addr offset rest)) →
          ∃ config',
            step setting (dropDeadStores code) new = some config' ∧
              ConfigAgree code config config' := by
      intro dst val hold hnew shape
      rw [hold] at h; cases h
      refine ⟨_, hnew, ?_⟩
      simp only [State.next, ConfigAgree, agree.vals]
      exact agree.next (keeps_setVal hi old.vals _ shape)
    cases instr
    case store w addr offset src =>
      rw [step_store setting hi] at h
      simp only [storeWord] at h
      split at h
      · rename_i writable
        simp only [Option.map_some, Option.some.injEq] at h
        subst h
        -- a byte that now differs is one the store wrote, or one pending before it
        have differs :
          ∀ (newMem : Memory) a,
            (∀ a,
                ¬(effectiveAddr (Operand.eval old.vals addr) offset ≤ a ∧
                      a < effectiveAddr (Operand.eval old.vals addr) offset + w.bytes) →
                  newMem.bytes a = new.mem.bytes a) →
              (∀ a,
                (effectiveAddr (Operand.eval old.vals addr) offset ≤ a ∧
                    a < effectiveAddr (Operand.eval old.vals addr) offset + w.bytes) →
                  newMem.bytes a ≠
                    (old.mem.writeNat (effectiveAddr (Operand.eval old.vals addr) offset) w.bytes
                          (Operand.eval old.vals src).toNat).bytes
                      a →
                  Pending code (old.pc + 1) old.vals a) →
              newMem.bytes a ≠
                (old.mem.writeNat (effectiveAddr (Operand.eval old.vals addr) offset) w.bytes
                      (Operand.eval old.vals src).toNat).bytes
                  a →
              Pending code (old.pc + 1) old.vals a := by
          intro newMem a outside inside ne
          by_cases range :
            effectiveAddr (Operand.eval old.vals addr) offset ≤ a ∧
              a < effectiveAddr (Operand.eval old.vals addr) offset + w.bytes
          · exact inside a range ne
          · rw [outside a range, writeNat_outside _ range] at ne
            exact pending_store hi (agree.bytes a ne) range
        simp only [dropStore] at hj
        split at hj
        · -- the store is dead: the new code ticks, and the bytes it skips are pending
          rename_i dead
          refine ⟨_, step_tick setting hj, ?_⟩
          exact
            ⟨by simp only [agree.pc], agree.vals, agree.world, by
              simp only [agree.cost, Nat.add_zero], agree.calls, by
              simp only [agree.regions, Memory.writeNat, Memory.writeBytes], fun a ne =>
              differs new.mem a (fun _ _ => rfl) (fun a range _ => ⟨w, addr, offset, dead, range⟩)
                ne⟩
        · -- the store is live: both codes write the same bytes
          rw [step_store setting hj, storeWord, agree.vals, writable_regions agree.regions]
          simp only [writable, ↓reduceIte, Option.map_some]
          refine
            ⟨_, rfl, by simp only [agree.pc], rfl, agree.world, agree.cost, agree.calls, by
              simp only [agree.regions, Memory.writeNat, Memory.writeBytes], fun a ne =>
              differs _ a (fun a range => writeNat_outside _ range)
                (fun a range ne' => absurd (writeNat_inside _ _ range) ne') ne⟩
      · cases h
    case mov dst src =>
      exact
        stepSet (step_mov setting hi)
          (by
            rw [← agree.vals]; exact step_mov setting hj)
          fun _ _ _ _ => rfl
    case bin dst op lhs rhs =>
      exact
        stepSet (step_bin setting hi)
          (by
            rw [← agree.vals]; exact step_bin setting hj)
          fun _ _ _ _ => rfl
    case frameAddr dst offset =>
      exact stepSet (step_frameAddr setting hi) (step_frameAddr setting hj) fun _ _ _ _ => rfl
    case tick n =>
      rw [step_tick setting hi] at h
      cases h
      refine ⟨_, step_tick setting hj, ?_⟩
      exact
        ⟨by simp only [agree.pc], agree.vals, agree.world, by simp only [agree.cost], agree.calls,
          agree.regions, fun a ne =>
          pending_next
            (fun w addr offset over => by
              rw [drop_of_get hi] at over; exact ⟨over, rfl⟩)
            (agree.bytes a ne)⟩
    all_goals exact alike (fun _ _ _ _ => rfl) (fun _ => rfl)

/-- **Every run of the old code that returns is followed by the new code**, from agreeing states,
to the same return. -/
private theorem runSteps_agree (setting : Setting L width) (code : List (Instr L)) (out : Returned width)
    (steps : Nat) :
    ∀ old new : State L width,
      Agree code old new →
        runSteps setting code steps (.running old) = some (.returned out) →
        runSteps setting (dropDeadStores code) steps (.running new) = some (.returned out) := by
  induction steps with
  | zero =>
    intro _ _ _ h; cases h
  | succ steps ih =>
    intro old new agree h
    simp only [runSteps] at h ⊢
    split at h
    · cases h
    · rename_i config stepped
      obtain ⟨config', stepped', agrees⟩ := step_agree setting code agree stepped
      rw [stepped']
      cases config <;> cases config' <;>
        first
        | (cases agrees; done)
        | exact ih _ _ agrees h
        | (cases agrees; simp only [runSteps_returned] at h ⊢; exact h)

/-- **What a function returns, it returns with its dead stores dropped.** -/
public theorem dropDeadStoresFn_runs (fn : Fn L) (setting : Setting L width) (call : CallInputs width)
    (out : Returned width) (runs : fn.Runs setting call.args call.mem call.world out) :
    (dropDeadStoresFn fn).Runs setting call.args call.mem call.world out := by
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
