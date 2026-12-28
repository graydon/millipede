module

public import Millipede.Backend.LinStep
public import Millipede.Backend.Pipeline.Opt

/-!
# Padding code with `tick 0`

A pass that inserts instructions is checked in two parts: the code with a `tick 0` where each new
instruction will go, which runs as the old code does, and then the new code against that padded
code, index by index. This module gives the first part, for any pass.

`Padded code padded` says that `padded` is `code` with some `tick 0` inserted. `unpad` finds the
padded code of a new code: it lines the new code up with the old and puts a `tick 0` where a new
instruction matches none. `padded_keeps` says that the padded function returns what the function
returns: a run of the padded code takes the same steps with the inserted `tick 0` among them, which
charge nothing and only move on. Its step is `step_same`, which says that one instruction run from
two states that agree on what it reads leaves states that agree on what they agreed on and on what
it writes. The index-by-index check of a pass uses `step_same` too.
-/

namespace Millipede.Backend

open Millipede.Lin

/-- The code `padded` is the code `code` with some `tick 0` inserted. This is a `Prop`. -/
public inductive Padded : List (Instr Nat) → List (Instr Nat) → Prop where
  /-- the empty code -/
  | nil : Padded [] []
  /-- an instruction of both codes -/
  |
  keep {code padded : List (Instr Nat)} (instr : Instr Nat) :
    Padded code padded → Padded (instr :: code) (instr :: padded)
  /-- an inserted `tick 0` -/
  | pad {code padded : List (Instr Nat)} : Padded code padded → Padded code (.tick 0 :: padded)

/-- The code `code` with a `tick 0` at each place of `code'` whose instruction does not match the
next one of `code` by `fits`, or `none` when `code'` runs out first. -/
public def unpad (fits : Instr Nat → Instr Nat → Bool) :
    List (Instr Nat) → List (Instr Nat) → Option (List (Instr Nat))
  | [], rest' => some (rest'.map fun _ => .tick 0)
  | _ :: _, [] => none
  | instr :: rest, instr' :: rest' =>
    if fits instr instr' then (unpad fits rest rest').map (instr :: ·)
    else (unpad fits (instr :: rest) rest').map (.tick 0 :: ·)

/-- What `unpad` gives is the old code padded, as long as the new code. -/
public theorem unpad_padded {fits : Instr Nat → Instr Nat → Bool} :
    ∀ {code code' padded : List (Instr Nat)},
      unpad fits code code' = some padded → Padded code padded ∧ padded.length = code'.length
  | [], code', padded, h => by
    simp only [unpad, Option.some.injEq] at h
    subst h
    refine ⟨?_, by simp⟩
    induction code' with
    | nil => exact .nil
    | cons _ _ ih => exact .pad ih
  | _ :: _, [], _, h => by simp [unpad] at h
  | instr :: rest, instr' :: rest', padded, h => by
    simp only [unpad] at h
    split at h <;> obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h <;>
      obtain ⟨pad, len⟩ := unpad_padded hp
    · exact ⟨.keep instr pad, by simp [len]⟩
    · exact ⟨.pad pad, by simp [len]⟩

/-- An instruction of the old code is the next one of the padded code after some `tick 0`. -/
private theorem Padded.cons_inv {code padded : List (Instr Nat)} (pad : Padded code padded) :
    ∀ {instr : Instr Nat} {rest : List (Instr Nat)},
      code = instr :: rest →
        ∃ (n : Nat) (rest' : List (Instr Nat)),
          padded = List.replicate n (.tick 0) ++ instr :: rest' ∧ Padded rest rest' := by
  induction pad with
  | nil =>
    intro _ _ h; cases h
  | keep instr pad _ =>
    intro _ _ h
    cases h
    exact ⟨0, _, rfl, pad⟩
  | pad _ ih =>
    intro _ _ h
    obtain ⟨n, rest', rfl, pad'⟩ := ih h
    exact ⟨n + 1, rest', by simp [List.replicate_succ], pad'⟩

/-- A label the old code finds is found in the padded code where the rest of the codes are padded
alike. -/
public theorem Padded.findLabel {code padded : List (Instr Nat)} (pad : Padded code padded) {l p : Nat}
    (found : findLabel code l = some p) :
    ∃ j, Lin.findLabel padded l = some j ∧ Padded (code.drop p) (padded.drop j) := by
  induction pad generalizing p with
  | nil => simp [Lin.findLabel] at found
  | keep instr pad ih =>
    rw [findLabel_cons] at found ⊢
    split at found
    · rename_i isLabel
      cases found
      exact ⟨0, by simp [isLabel], .keep instr pad⟩
    · rename_i notLabel
      obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨j, hj, rest⟩ := ih hq
      exact ⟨j + 1, by simp [notLabel, hj], by simpa using rest⟩
  | pad _ ih =>
    obtain ⟨j, hj, rest⟩ := ih found
    exact ⟨j + 1, by simp [findLabel_cons, labelOf, hj], by simpa using rest⟩

/-! ## One instruction run from two states -/

section Step

variable {width : Nat}

/-- An operand whose locations two valuations agree on has the same word under both. -/
public theorem Operand.eval_agree {vals vals' : Nat → Word width} {op : Operand Nat}
    (agree : ∀ x ∈ operandLocs op, vals' x = vals x) :
    Operand.eval vals' op = Operand.eval vals op := by
  cases op <;> simp_all [Operand.eval, operandLocs]

/-- Operands whose locations two valuations agree on have the same words under both. -/
public theorem Operand.evalList_agree {vals vals' : Nat → Word width} {ops : List (Operand Nat)}
    (agree : ∀ x ∈ ops.flatMap operandLocs, vals' x = vals x) :
    Operand.evalList vals' ops = Operand.evalList vals ops := by
  simp only [Operand.evalList, List.map_inj_left]
  intro op mem
  exact Operand.eval_agree fun x hx => agree x (List.mem_flatMap.mpr ⟨op, mem, hx⟩)

/-- `setVals` succeeds only on lists of the same length. -/
public theorem setVals_lengths :
    ∀ {vals after : Nat → Word width} {dsts : List Nat} {values : List (Word width)},
      setVals vals dsts values = some after → dsts.length = values.length
  | _, _, [], [], _ => rfl
  | _, _, [], _ :: _, h | _, _, _ :: _, [], h => by cases h
  | _, _, _ :: _, _ :: _, h => congrArg Nat.succ (setVals_lengths h)

/-- Setting the same words in two valuations keeps them agreeing where they agreed, and makes them
agree on the destinations. -/
public theorem setVals_agree {vals vals' after after' : Nat → Word width} {dsts : List Nat}
    {values : List (Word width)} (h : setVals vals dsts values = some after)
    (h' : setVals vals' dsts values = some after') :
    ∀ x, (vals' x = vals x ∨ x ∈ dsts) → after' x = after x := by
  induction dsts generalizing vals vals' values with
  | nil => cases values <;> simp_all [setVals]
  | cons dst dsts ih =>
    cases values with
    | nil => simp [setVals] at h
    | cons value values =>
      simp only [setVals] at h h'
      intro x hx
      refine ih h h' x ?_
      by_cases hd : x = dst
      · subst hd; left; simp only [setVal, ↓reduceIte]
      · simp only [List.mem_cons, hd, false_or] at hx
        rcases hx with same | mem
        · left; simp only [setVal, hd, ↓reduceIte, same]
        · right; exact mem

/-- Two configurations that one instruction leaves from two states: the same return, or running
states that differ from each other only in index and valuation, agree on `agree`, and are both
after the instruction or both at a label mapped by `f`. This is a `Prop`. -/
@[expose] public def StepsAlikeWith (f : Nat → Nat) (code code' : List (Instr Nat)) (pc pc' : Nat)
    (agree : Nat → Prop) : Config Nat width → Config Nat width → Prop
  | .returned out, .returned out' => out' = out
  | .running state, .running state' =>
    state' =
        { state with
          pc := state'.pc, vals := state'.vals } ∧
      (∀ x, agree x → state'.vals x = state.vals x) ∧
      ((state.pc = pc + 1 ∧ state'.pc = pc' + 1) ∨
        ∃ l, Lin.findLabel code l = some state.pc ∧ Lin.findLabel code' (f l) = some state'.pc)
  | _, _ => False

/-- Two configurations that one instruction leaves from two states: the same return, or running
states that differ from each other only in index and valuation, agree on `agree`, and are both
after the instruction or both at a label. This is a `Prop`. -/
@[expose] public def StepsAlike (code code' : List (Instr Nat)) (pc pc' : Nat) (agree : Nat → Prop) :
    Config Nat width → Config Nat width → Prop
  | .returned out, .returned out' => out' = out
  | .running state, .running state' =>
    state' =
        { state with
          pc := state'.pc, vals := state'.vals } ∧
      (∀ x, agree x → state'.vals x = state.vals x) ∧
      ((state.pc = pc + 1 ∧ state'.pc = pc' + 1) ∨
        ∃ l, Lin.findLabel code l = some state.pc ∧ Lin.findLabel code' l = some state'.pc)
  | _, _ => False

/-- The same instruction (up to label renaming `f`) at the index of each of two states, which
differ only in index and valuation and agree on what the instruction reads. -/
public structure RenamedInstr (f : Nat → Nat) (code code' : List (Instr Nat))
    (state state' : State Nat width) (instr : Instr Nat) : Prop where
  /-- the instruction of the first code -/
  old : code[state.pc]? = some instr
  /-- the renamed instruction of the second code -/
  new : code'[state'.pc]? = some (mapInstrLabels f instr)
  /-- the states differ only in index and valuation -/
  rest :
    state' =
      { state with
        pc := state'.pc, vals := state'.vals }
  /-- the states agree on what the instruction reads -/
  reads : ∀ x ∈ usesOf instr, state'.vals x = state.vals x
  /-- the second code has every label the instruction may jump to -/
  labels :
    ∀ l p,
      (match instr with
      | .jmp t | .jnz _ t | .jcmp _ _ _ t => l = t
      | _ => False) →
        Lin.findLabel code l = some p → ∃ p', Lin.findLabel code' (f l) = some p'

/-- The same instruction at the index of each of two states, which differ only in index and
valuation and agree on what the instruction reads. This is proof-only evidence. -/
public structure SameInstr (code code' : List (Instr Nat)) (state state' : State Nat width)
    (instr : Instr Nat) : Prop where
  /-- the instruction of the first code -/
  old : code[state.pc]? = some instr
  /-- the instruction of the second code -/
  new : code'[state'.pc]? = some instr
  /-- the states differ only in index and valuation -/
  rest :
    state' =
      { state with
        pc := state'.pc, vals := state'.vals }
  /-- the states agree on what the instruction reads -/
  reads : ∀ x ∈ usesOf instr, state'.vals x = state.vals x
  /-- the second code has every label the first has -/
  labels : ∀ l p, Lin.findLabel code l = some p → ∃ p', Lin.findLabel code' l = some p'

/-- **One instruction (up to label renaming `f`) run from two states that agree on what it reads
leaves states alike**. -/
public theorem step_renamed (f : Nat → Nat) (setting : Setting Nat width)
    {code code' : List (Instr Nat)} {state state' : State Nat width} {instr : Instr Nat}
    (same : RenamedInstr f code code' state state' instr) {config : Config Nat width}
    (h : step setting code state = some config) :
    ∃ config',
      step setting code' state' = some config' ∧
        StepsAlikeWith f code code' state.pc state'.pc
          (fun x => state'.vals x = state.vals x ∨ x ∈ defsOf instr) config config' := by
  obtain ⟨old, new, rest, reads, labels⟩ := same
  -- every operand the instruction reads has the same word in both states
  have ev :
    ∀ op : Operand Nat,
      (∀ x ∈ operandLocs op, x ∈ usesOf instr) →
        Operand.eval state'.vals op = Operand.eval state.vals op :=
    fun op sub => Operand.eval_agree fun x hx => reads x (sub x hx)
  have evs :
    ∀ ops : List (Operand Nat),
      (∀ x ∈ ops.flatMap operandLocs, x ∈ usesOf instr) →
        Operand.evalList state'.vals ops = Operand.evalList state.vals ops :=
    fun ops sub => Operand.evalList_agree fun x hx => reads x (sub x hx)
  -- a jump of the old code to a label is one of the new code to the renamed label
  have jump :
    ∀ l config,
      defsOf instr = [] →
        (match instr with
        | .jmp t | .jnz _ t | .jcmp _ _ _ t => l = t
        | _ => False) →
        state.jump code l = some config →
        ∃ config',
          state'.jump code' (f l) = some config' ∧
            StepsAlikeWith f code code' state.pc state'.pc
              (fun x => state'.vals x = state.vals x ∨ x ∈ defsOf instr) config config' := by
    intro l config nodefs hl hj
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp hj
    obtain ⟨p', hp'⟩ := labels l p hl hp
    refine ⟨.running { state' with pc := p' }, by simp only [State.jump, hp', Option.map_some], ?_⟩
    refine ⟨by rw [rest], fun x hx => ?_, Or.inr ⟨l, hp, hp'⟩⟩
    rcases hx with hx | hx
    · exact hx
    · simp only [nodefs, List.not_mem_nil] at hx
  -- an instruction that goes on to the next one
  have next :
    ∀ (vals : Nat → Word width) (vals' : Nat → Word width),
      (∀ x, (state'.vals x = state.vals x ∨ x ∈ defsOf instr) → vals' x = vals x) →
        StepsAlikeWith f code code' state.pc state'.pc
          (fun x => state'.vals x = state.vals x ∨ x ∈ defsOf instr) (state.next vals)
          (state'.next vals') :=
    fun _ _ agree => ⟨by rw [rest], agree, Or.inl ⟨rfl, rfl⟩⟩
  -- setting one destination keeps the agreement
  have set1 :
    ∀ (dst : Nat) (value : Word width),
      defsOf instr = [dst] →
        ∀ x,
          (state'.vals x = state.vals x ∨ x ∈ defsOf instr) →
            setVal state'.vals dst value x = setVal state.vals dst value x := by
    intro dst value defs x hx
    rw [defs] at hx
    simp only [setVal]
    split
    · rfl
    · rename_i hd
      rcases hx with hx | hx
      · exact hx
      · exact absurd (List.mem_singleton.mp hx) hd
  have mem' : state'.mem = state.mem := by rw [rest]
  have world' : state'.world = state.world := by rw [rest]
  have cost' : state'.cost = state.cost := by rw [rest]
  have calls' : state'.calls = state.calls := by rw [rest]
  -- an instruction that writes nothing keeps the agreement
  have nodef :
    defsOf instr = [] →
      ∀ x, (state'.vals x = state.vals x ∨ x ∈ defsOf instr) → state'.vals x = state.vals x := by
    intro nodefs x hx
    rcases hx with hx | hx
    · exact hx
    · simp only [nodefs, List.not_mem_nil] at hx
  cases instr with
  | mov dst src =>
    rw [step_mov setting old] at h; cases h
    refine ⟨_, step_mov setting new, ?_⟩
    rw [ev src fun _ hx => hx]
    exact next _ _ (set1 dst _ rfl)
  | bin dst op lhs rhs =>
    rw [step_bin setting old] at h; cases h
    refine ⟨_, step_bin setting new, ?_⟩
    rw [ev lhs (fun _ => List.mem_append_left _), ev rhs (fun _ => List.mem_append_right _)]
    exact next _ _ (set1 dst _ rfl)
  | frameAddr dst offset =>
    rw [step_frameAddr setting old] at h; cases h
    exact ⟨_, step_frameAddr setting new, next _ _ (set1 dst _ rfl)⟩
  | load dst w addr offset =>
    rw [step_load setting old] at h
    obtain ⟨value, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [step_load setting new, ev addr fun _ hx => hx, mem', hv, Option.map_some]
    exact ⟨_, rfl, next _ _ (set1 dst _ rfl)⟩
  | store w addr offset src =>
    rw [step_store setting old] at h
    obtain ⟨mem, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [step_store setting new, ev addr (fun _ => List.mem_append_left _),
      ev src (fun _ => List.mem_append_right _), mem', hm, Option.map_some]
    exact ⟨_, rfl, by rw [world', cost', calls'], nodef rfl, Or.inl ⟨rfl, rfl⟩⟩
  | loadIdx dst w base index scale offset =>
    rw [step_loadIdx setting old] at h
    obtain ⟨value, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [step_loadIdx setting new, ev base (fun _ => List.mem_append_left _),
      ev index (fun _ => List.mem_append_right _), mem', hv, Option.map_some]
    exact ⟨_, rfl, next _ _ (set1 dst _ rfl)⟩
  | storeIdx w base index scale offset src =>
    rw [step_storeIdx setting old] at h
    obtain ⟨mem, hm, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [step_storeIdx setting new,
      ev base (fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx)),
      ev index (fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx)),
      ev src (fun _ => List.mem_append_right _), mem', hm, Option.map_some]
    exact ⟨_, rfl, by rw [world', cost', calls'], nodef rfl, Or.inl ⟨rfl, rfl⟩⟩
  | call sym args dsts =>
    rw [step_call setting old] at h
    obtain ⟨outcome, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vals, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨vals', hv'⟩ :=
      setVals_isSome
        (fun l => if setting.clobbered l then setting.junk (state.calls + 1) l else state'.vals l)
        dsts outcome.results (setVals_lengths hv)
    rw [step_call setting new, evs args fun _ hx => hx, world', mem', ho, Option.bind_some, calls',
      hv', Option.map_some]
    exact
      ⟨_, rfl, by rw [cost'], fun x hx =>
        setVals_agree hv hv' x (hx.imp (fun h => by simp only [h]) id), Or.inl ⟨rfl, rfl⟩⟩
  | syscall args dst =>
    rw [step_syscall setting old] at h
    obtain ⟨outcome, ho, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨vals, hv, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨vals', hv'⟩ := setVals_isSome state'.vals [dst] outcome.results (setVals_lengths hv)
    rw [step_syscall setting new, evs args fun _ hx => hx, world', mem', ho, Option.bind_some, hv',
      Option.map_some]
    exact ⟨_, rfl, by rw [cost', calls'], fun x hx => setVals_agree hv hv' x hx, Or.inl ⟨rfl, rfl⟩⟩
  | label l =>
    rw [step_label setting old] at h; cases h
    exact ⟨_, step_label setting new, next _ _ (nodef rfl)⟩
  | jmp l =>
    rw [step_jmp setting old] at h
    rw [step_jmp setting new]
    exact jump l _ rfl rfl h
  | jnz cond l =>
    rw [step_jnz setting old] at h
    rw [step_jnz setting new, ev cond fun _ hx => hx]
    by_cases c : Operand.eval state.vals cond = 0
    · simp only [c, ne_eq, not_true_eq_false, ↓reduceIte] at h ⊢
      cases h; exact ⟨_, rfl, next _ _ (nodef rfl)⟩
    · simp only [c, ne_eq, not_false_eq_true, ↓reduceIte] at h ⊢; exact jump l _ rfl rfl h
  | jcmp cmp lhs rhs l =>
    rw [step_jcmp setting old] at h
    rw [step_jcmp setting new, ev lhs (fun _ => List.mem_append_left _),
      ev rhs (fun _ => List.mem_append_right _)]
    by_cases c : cmp.eval (Operand.eval state.vals lhs) (Operand.eval state.vals rhs)
    · simp only [c, ↓reduceIte] at h ⊢; exact jump l _ rfl rfl h
    · simp only [c] at h ⊢; cases h; exact ⟨_, rfl, next _ _ (nodef rfl)⟩
  | ret vals =>
    rw [step_ret setting old] at h; cases h
    refine ⟨_, step_ret setting new, ?_⟩
    rw [evs vals fun _ hx => hx, rest]
    rfl
  | tick n =>
    rw [step_tick setting old] at h; cases h
    exact ⟨_, step_tick setting new, by rw [rest], nodef rfl, Or.inl ⟨rfl, rfl⟩⟩

/-- **One instruction run from two states that agree on what it reads leaves states alike**: the
same return, or states that agree where the old ones agreed and on what the instruction writes,
both after it or both at the same label. -/
public theorem step_same (setting : Setting Nat width) {code code' : List (Instr Nat)}
    {state state' : State Nat width} {instr : Instr Nat}
    (same : SameInstr code code' state state' instr) {config : Config Nat width}
    (h : step setting code state = some config) :
    ∃ config',
      step setting code' state' = some config' ∧
        StepsAlike code code' state.pc state'.pc
          (fun x => state'.vals x = state.vals x ∨ x ∈ defsOf instr) config config' := by
  simpa [StepsAlike, StepsAlikeWith] using
    step_renamed id setting
      ⟨same.old, by simpa using same.new, same.rest, same.reads, fun l p _ hp => same.labels l p hp⟩
      h

end Step

/-! ## Keeping what a function returns -/

section Keeps

variable {width : Nat}

/-- A function's entry state is at index 0. -/
private theorem Fn.entry_pc {setting : Setting Nat width} {fn : Fn Nat} {args : List (Word width)}
    {mem : Memory} {world : World} {state : State Nat width}
    (h : fn.entry setting args mem world = some state) : state.pc = 0 := by
  unfold Lin.Fn.entry at h
  obtain ⟨entryMem, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨vals, -, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl

/-- **A function keeps what it returns with new code** when every run of its code from a state at
index 0 that returns has a run of the new code from the same state that returns the same. The
entry and the return leave the frame the same way for both codes. -/
public theorem keeps_of_runSteps {fn : Fn Nat} {code' : List (Instr Nat)}
    (sim :
      ∀ (setting : Setting Nat width) (state : State Nat width) (steps : Nat)
        (out : Returned width),
        state.pc = 0 →
          runSteps setting fn.code steps (.running state) = some (.returned out) →
          ∃ steps', runSteps setting code' steps' (.running state) = some (.returned out)) :
    Opt.Keeps width fn (Opt.withCode fn code') :=
  Opt.keeps_of_runSteps sim

/-- Running `n` instructions `tick 0` only moves on. -/
private theorem runSteps_ticks (setting : Setting Nat width) {code : List (Instr Nat)} :
    ∀ (n : Nat) (state : State Nat width),
      (∀ i < n, code[state.pc + i]? = some (.tick 0)) →
        runSteps setting code n (.running state) = some (.running { state with pc := state.pc + n })
  | 0, state, _ => by simp [runSteps]
  | n + 1, state, ticks => by
    simp only [runSteps, step_tick setting (by simpa using ticks 0 (by omega)), Nat.add_zero]
    have rest :=
      runSteps_ticks setting n { state with pc := state.pc + 1 } fun i lt => by
        simpa [Nat.add_assoc, Nat.add_comm 1] using ticks (i + 1) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm 1] using rest

/-- The instruction at an index of a code, past some inserted `tick 0` in the padded code. This is
proof-only evidence. -/
public structure PadsBefore (padded : List (Instr Nat)) (j n : Nat) (instr : Instr Nat) : Prop where
  /-- the inserted instructions -/
  ticks : ∀ i < n, padded[j + i]? = some (.tick 0)
  /-- the instruction after them -/
  at_ : padded[j + n]? = some instr

/-- Where the old code is at an instruction, the padded code reaches it past some `tick 0`, and
the rest of the codes after it are padded alike. -/
public theorem Padded.at_ {code padded : List (Instr Nat)} {p j : Nat} {instr : Instr Nat}
    (pad : Padded (code.drop p) (padded.drop j)) (h : code[p]? = some instr) :
    ∃ n, PadsBefore padded j n instr ∧ Padded (code.drop (p + 1)) (padded.drop (j + n + 1)) := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h
  have split : code.drop p = instr :: code.drop (p + 1) := by rw [List.drop_eq_getElem_cons lt, eq]
  obtain ⟨n, rest', hrest, pad'⟩ := pad.cons_inv split
  have get : ∀ i, padded[j + i]? = (List.replicate n (Instr.tick 0) ++ instr :: rest')[i]? := by
    intro i; rw [← hrest, List.getElem?_drop]
  refine ⟨n, ⟨fun i lt => ?_, ?_⟩, ?_⟩
  · rw [get,
      List.getElem?_append_left
        (by
          rw [List.length_replicate]; exact lt),
      List.getElem?_replicate, ite_eq_left (by omega)]
  · rw [get,
      List.getElem?_append_right
        (by
          rw [List.length_replicate]; exact Nat.le_refl _),
      List.length_replicate, Nat.sub_self]
    rfl
  · have dropN : (padded.drop j).drop (n + 1) = rest' := by
      rw [hrest, ← List.drop_drop, List.drop_left' (List.length_replicate ..)]; rfl
    rw [Nat.add_assoc j n 1, ← List.drop_drop (l := padded), dropN]
    exact pad'

/-- **A run of the old code that returns has a run of the padded code that returns the same**,
from the same state at the index of the padded code where the rest of the codes are padded alike.
Each old step is the padded code's steps over the `tick 0` before it and then the same step. -/
private theorem runSteps_padded (setting : Setting Nat width) {code padded : List (Instr Nat)}
    (pad : Padded code padded) {out : Returned width} :
    ∀ (steps : Nat) (state : State Nat width) (j : Nat),
      Padded (code.drop state.pc) (padded.drop j) →
        runSteps setting code steps (.running state) = some (.returned out) →
        ∃ steps',
          runSteps setting padded steps' (.running { state with pc := j }) = some (.returned out)
  | 0, _, _, _, h => by simp [runSteps] at h
  | steps + 1, state, j, rest, h => by
    simp only [runSteps] at h
    cases hstep : step setting code state with
    | none => simp [hstep] at h
    | some config =>
      rw [hstep] at h
      cases hc : code[state.pc]? with
      | none => simp [step_none setting hc] at hstep
      | some instr =>
        -- the padded code passes its `tick 0` and runs the same instruction
        obtain ⟨n, pads, rest'⟩ := rest.at_ hc
        have ticks := runSteps_ticks setting n { state with pc := j } pads.ticks
        have same : SameInstr code padded state { state with pc := j + n } instr :=
          ⟨hc, pads.at_, rfl, fun _ _ => rfl, fun l p hp =>
            (pad.findLabel hp).imp fun _ found => found.1⟩
        obtain ⟨config', hstep', alike⟩ := step_same setting same hstep
        cases config with
        | returned returned =>
          cases config' with
          | running _ => cases alike
          | returned returned' =>
            cases alike
            simp only [runSteps_returned, Option.some.injEq, Config.returned.injEq] at h
            subst h
            exact
              ⟨n + 1, by
                rw [runSteps_add, ticks]; simp only [Option.bind_some, runSteps, hstep']⟩
        | running next =>
          cases config' with
          | returned _ => cases alike
          | running next' =>
            obtain ⟨hrest, agree, moved⟩ := alike
            have vals : next'.vals = next.vals := funext fun x => agree x (Or.inl rfl)
            -- the rest of the codes are padded alike after the step
            have rest'' : Padded (code.drop next.pc) (padded.drop next'.pc) := by
              rcases moved with ⟨fall, fall'⟩ | ⟨l, found, found'⟩
              · rw [fall, fall']; exact rest'
              · obtain ⟨j', hj', padded'⟩ := pad.findLabel found
                rw [found'] at hj'
                cases hj'
                exact padded'
            obtain ⟨steps', h'⟩ := runSteps_padded setting pad steps next next'.pc rest'' h
            refine ⟨n + 1 + steps', ?_⟩
            rw [runSteps_add, runSteps_add, ticks]
            simp only [Option.bind_some, runSteps, hstep']
            rw [hrest, vals]
            exact h'

/-- **Padding a function's code keeps what it returns.** -/
public theorem padded_keeps (fn : Fn Nat) {padded : List (Instr Nat)} (pad : Padded fn.code padded) :
    Opt.Keeps width fn (Opt.withCode fn padded) :=
  keeps_of_runSteps fun setting state steps _ pc h => by
    obtain ⟨steps', h'⟩ := runSteps_padded setting pad steps state 0 (by simpa [pc] using pad) h
    exact ⟨steps', by simpa [← pc] using h'⟩

end Keeps

end Millipede.Backend
