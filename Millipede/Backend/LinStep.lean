module

public import Millipede.Backend.Liveness

/-!
# One step of Lin, instruction by instruction

The checkers of the branch pass and of register allocation are proved by simulations that look at
one step of Lin at a time. This file states what `Millipede.Lin.step` does for each kind of
instruction, as one rewriting lemma per instruction, and how `findLabel` depends only on the
labels a code defines. The proofs of the checkers rewrite with these lemmas instead of unfolding
`step`.
-/

@[expose] public section

namespace Millipede.Backend

open Millipede.Lin

/-! ## Labels -/

/-- The label an instruction defines, if it is a label. -/
def labelOf {L : Type} : Instr L → Option Nat
  | .label l => some l
  | _ => none

/-- `findLabel` looks at one instruction at a time, and only at the label it defines. -/
theorem findLabel_cons {L : Type} (instr : Instr L) (code : List (Instr L)) (l : Nat) :
    findLabel (instr :: code) l =
      if labelOf instr = some l then some 0 else (findLabel code l).map (· + 1) := by
  cases instr <;> simp [findLabel, labelOf]

/-- Two codes that define the same labels at the same indices find every label at the same
index. -/
theorem findLabel_congr {L M : Type} {code : List (Instr L)} {code' : List (Instr M)}
    (agree : code.map labelOf = code'.map labelOf) (l : Nat) :
    findLabel code l = findLabel code' l := by
  induction code generalizing code' with
  | nil => cases code' <;> simp_all [findLabel]
  | cons instr rest ih =>
    cases code' with
    | nil => simp at agree
    | cons instr' rest' =>
      simp only [List.map_cons, List.cons.injEq] at agree
      simp [findLabel_cons, agree.1, ih agree.2]

/-- A label that `findLabel` finds is a label instruction at that index. -/
theorem findLabel_get {L : Type} {code : List (Instr L)} {l pc : Nat}
    (found : findLabel code l = some pc) : code[pc]? = some (.label l) := by
  induction code generalizing pc with
  | nil => simp [findLabel] at found
  | cons instr code ih =>
    rw [findLabel_cons] at found
    split at found
    · cases instr <;> simp_all [labelOf]
      subst found; rfl
    · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp found
      simpa using ih hq

/-! ## Valuations -/

section Vals

variable {L : Type} [DecidableEq L] {width : Nat}

/-- `setVals` succeeds exactly when the lists have the same length. -/
theorem setVals_isSome (vals : L → Word width) (dsts : List L) (values : List (Word width))
    (len : dsts.length = values.length) : ∃ vals', setVals vals dsts values = some vals' := by
  induction dsts generalizing vals values with
  | nil => cases values <;> simp_all [setVals]
  | cons dst dsts ih =>
    cases values with
    | nil => simp at len
    | cons value values => exact ih _ _ (by simpa using len)

/-- `setVals` leaves a location that is not a destination as it was. -/
theorem setVals_other {vals vals' : L → Word width} {dsts : List L} {values : List (Word width)}
    (h : setVals vals dsts values = some vals') {l : L} (notDst : l ∉ dsts) : vals' l = vals l := by
  induction dsts generalizing vals values with
  | nil => cases values <;> simp_all [setVals]
  | cons dst dsts ih =>
    cases values with
    | nil => simp [setVals] at h
    | cons value values =>
      simp only [List.mem_cons, not_or] at notDst
      rw [ih h notDst.2]
      simp [setVal, notDst.1]

/-- Setting the images of distinct destinations under a renaming sets each image to the word the
destination itself gets. -/
theorem setVals_map {M : Type} [DecidableEq M] (rename : L → M) {vals : L → Word width}
    {vals' : L → Word width} {mvals mvals' : M → Word width} {dsts : List L}
    {values : List (Word width)} (h : setVals vals dsts values = some vals')
    (h' : setVals mvals (dsts.map rename) values = some mvals')
    (distinct : (dsts.map rename).Nodup) {l : L} (mem : l ∈ dsts) : mvals' (rename l) = vals' l := by
  induction dsts generalizing vals mvals values with
  | nil => simp at mem
  | cons dst dsts ih =>
    cases values with
    | nil => simp [setVals] at h
    | cons value values =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at distinct
      simp only [List.map_cons, setVals] at h h'
      by_cases hl : l ∈ dsts
      · exact ih h h' distinct.2 hl
      · have hld : l = dst := by simpa [hl] using mem
        subst hld
        have notImage : rename l ∉ dsts.map rename := by
          simp only [List.mem_map, not_exists, not_and]
          exact fun x hx => fun e => distinct.1 x hx e
        rw [setVals_other h' notImage, setVals_other h hl]
        simp [setVal]

end Vals

/-! ## One step per instruction -/

section Step

variable {L : Type} [DecidableEq L] {width : Nat} (setting : Setting L width)
  {code : List (Instr L)} {state : State L width}

/-- A step past the end of the code is stuck. -/
theorem step_none (h : code[state.pc]? = none) : step setting code state = none := by
  simp [step, h]

/-- A `mov` sets its destination to the word of its source. -/
theorem step_mov {dst : L} {src : Operand L} (h : code[state.pc]? = some (.mov dst src)) :
    step setting code state = some (state.next (setVal state.vals dst (Operand.eval state.vals src))) := by
  simp [step, h]

/-- A `bin` sets its destination to the operation on the words of its operands. -/
theorem step_bin {dst : L} {op : Flat.BinOp} {lhs rhs : Operand L}
    (h : code[state.pc]? = some (.bin dst op lhs rhs)) :
    step setting code state = some (state.next (setVal state.vals dst
      (op.eval (Operand.eval state.vals lhs) (Operand.eval state.vals rhs)))) := by
  simp [step, h]

/-- A `frameAddr` sets its destination to an address in the frame's data block. -/
theorem step_frameAddr {dst : L} {offset : Nat} (h : code[state.pc]? = some (.frameAddr dst offset)) :
    step setting code state = some (state.next (setVal state.vals dst
      (BitVec.ofNat width (setting.dataAddr + offset)))) := by
  simp [step, h]

/-- A `load` sets its destination to the word it reads, and is stuck when it cannot read. -/
theorem step_load {dst : L} {w : Flat.Width} {addr : Operand L} {offset : Nat}
    (h : code[state.pc]? = some (.load dst w addr offset)) :
    step setting code state =
      (loadWord width state.mem w.bytes (effectiveAddr (Operand.eval state.vals addr) offset)).map
        fun value => state.next (setVal state.vals dst value) := by
  simp [step, h]

/-- A `store` writes memory, and is stuck when it cannot write. -/
theorem step_store {w : Flat.Width} {addr src : Operand L} {offset : Nat}
    (h : code[state.pc]? = some (.store w addr offset src)) :
    step setting code state =
      (storeWord state.mem w.bytes (effectiveAddr (Operand.eval state.vals addr) offset)
        (Operand.eval state.vals src)).map
        fun mem => .running { state with pc := state.pc + 1, mem } := by
  simp [step, h]

/-- A `call` runs the callee, destroys the clobbered locations and sets its destinations to the
results. -/
theorem step_call {sym : String} {args : List (Operand L)} {dsts : List L}
    (h : code[state.pc]? = some (.call sym args dsts)) :
    step setting code state =
      (setting.calls sym state.world (Operand.evalList state.vals args) state.mem).bind
        fun outcome =>
          (setVals (fun l => if setting.clobbered l then setting.junk (state.calls + 1) l
              else state.vals l) dsts outcome.results).map fun vals =>
            .running { state with pc := state.pc + 1, vals, mem := outcome.mem,
                                  world := outcome.world, calls := state.calls + 1 } := by
  simp only [step, h]
  cases setting.calls sym state.world (Operand.evalList state.vals args) state.mem <;> rfl

/-- A `syscall` makes the system call and sets its destination to the result. -/
theorem step_syscall {args : List (Operand L)} {dst : L}
    (h : code[state.pc]? = some (.syscall args dst)) :
    step setting code state =
      (setting.syscalls.perform setting.oracle state.world state.mem
          (Operand.evalList state.vals args)).bind fun outcome =>
        (setVals state.vals [dst] outcome.results).map fun vals =>
          .running { state with pc := state.pc + 1, vals, mem := outcome.mem,
                                world := outcome.world, calls := state.calls + 1 } := by
  simp only [step, h]
  cases setting.syscalls.perform setting.oracle state.world state.mem
    (Operand.evalList state.vals args) <;> rfl

/-- A `label` does nothing. -/
theorem step_label {l : Nat} (h : code[state.pc]? = some (.label l)) :
    step setting code state = some (state.next state.vals) := by
  simp [step, h]

/-- A `tick` charges its cost. -/
theorem step_tick {n : Nat} (h : code[state.pc]? = some (.tick n)) :
    step setting code state =
      some (.running { state with pc := state.pc + 1, cost := state.cost + n }) := by
  simp [step, h]

/-- A `jmp` jumps to its label. -/
theorem step_jmp {l : Nat} (h : code[state.pc]? = some (.jmp l)) :
    step setting code state = state.jump code l := by
  simp [step, h]

/-- A `jnz` jumps when its operand is not zero and goes on otherwise. -/
theorem step_jnz {cond : Operand L} {l : Nat} (h : code[state.pc]? = some (.jnz cond l)) :
    step setting code state =
      if Operand.eval state.vals cond ≠ 0 then state.jump code l
      else some (state.next state.vals) := by
  simp [step, h]

/-- A `jcmp` jumps when its comparison holds and goes on otherwise. -/
theorem step_jcmp {cmp : Cmp} {lhs rhs : Operand L} {l : Nat}
    (h : code[state.pc]? = some (.jcmp cmp lhs rhs l)) :
    step setting code state =
      if cmp.eval (Operand.eval state.vals lhs) (Operand.eval state.vals rhs) then
        state.jump code l
      else some (state.next state.vals) := by
  simp [step, h]

/-- A `ret` returns the words of its operands, the memory, the world and the cost. -/
theorem step_ret {vals : List (Operand L)} (h : code[state.pc]? = some (.ret vals)) :
    step setting code state =
      some (.returned { outcome := { results := Operand.evalList state.vals vals,
                                     mem := state.mem, world := state.world },
                        cost := state.cost }) := by
  simp [step, h]

/-- One step depends on the code only through the instruction at the index and the labels. -/
theorem step_congr {code' : List (Instr L)} (same : code[state.pc]? = code'[state.pc]?)
    (labels : ∀ l, findLabel code l = findLabel code' l) :
    step setting code state = step setting code' state := by
  unfold step
  rw [same]
  cases code'[state.pc]? with
  | none => rfl
  | some instr => cases instr <;> simp [State.jump, labels]

/-- A step that keeps running goes to the next instruction or to a label. -/
theorem step_pc {state' : State L width} (h : step setting code state = some (.running state')) :
    state'.pc = state.pc + 1 ∨ ∃ l, findLabel code l = some state'.pc := by
  -- every instruction but a jump continues at the next index
  have jump : ∀ l, state.jump code l = some (.running state') →
      ∃ l, findLabel code l = some state'.pc := by
    intro l hj
    simp only [State.jump, Option.map_eq_some_iff, Config.running.injEq] at hj
    obtain ⟨pc, hpc, rfl⟩ := hj
    exact ⟨l, hpc⟩
  have next : ∀ vals, state.next vals = .running state' → state'.pc = state.pc + 1 := by
    intro vals hn
    simp only [State.next, Config.running.injEq] at hn
    subst hn; rfl
  cases hi : code[state.pc]? with
  | none => simp [step_none setting hi] at h
  | some instr =>
    cases instr with
    | mov => rw [step_mov setting hi] at h; exact .inl (next _ (Option.some.inj h))
    | bin => rw [step_bin setting hi] at h; exact .inl (next _ (Option.some.inj h))
    | frameAddr => rw [step_frameAddr setting hi] at h; exact .inl (next _ (Option.some.inj h))
    | load =>
      rw [step_load setting hi, Option.map_eq_some_iff] at h
      obtain ⟨_, _, hn⟩ := h; exact .inl (next _ hn)
    | store =>
      rw [step_store setting hi, Option.map_eq_some_iff] at h
      obtain ⟨_, _, hn⟩ := h; cases hn; exact .inl rfl
    | call =>
      rw [step_call setting hi, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨_, _, hn⟩ := h; cases hn; exact .inl rfl
    | syscall =>
      rw [step_syscall setting hi, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, h⟩ := h
      rw [Option.map_eq_some_iff] at h
      obtain ⟨_, _, hn⟩ := h; cases hn; exact .inl rfl
    | label => rw [step_label setting hi] at h; exact .inl (next _ (Option.some.inj h))
    | tick => rw [step_tick setting hi] at h; cases h; exact .inl rfl
    | jmp => rw [step_jmp setting hi] at h; exact .inr (jump _ h)
    | jnz =>
      rw [step_jnz setting hi] at h
      split at h
      · exact .inr (jump _ h)
      · exact .inl (next _ (Option.some.inj h))
    | jcmp =>
      rw [step_jcmp setting hi] at h
      split at h
      · exact .inr (jump _ h)
      · exact .inl (next _ (Option.some.inj h))
    | ret => rw [step_ret setting hi] at h; cases h

end Step

end Millipede.Backend
