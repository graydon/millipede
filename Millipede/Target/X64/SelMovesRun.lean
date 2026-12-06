module

public import Millipede.Target.X64.SelSim
public import Millipede.Target.X64.SelMoves

/-!
# Running moves on the machine

A pattern is mostly straight-line code, and `codeSteps_straight` runs a straight-line piece of
the selected instructions as `execStraight` gives it. `movesCode_regs` proves that the code of a
sequence of moves between registers and immediates runs on the machine as `execMoves` says, so
with `parallelMove_correct` a parallel move between registers is correct on the machine.
-/

@[expose] public section

namespace Millipede.X64

/-- Whether an instruction is plain and is neither a label, a jump, a call, a system call nor a
return, so it runs as `execPlain` gives it and falls through. -/
def Instr.isStraight : Instr → Bool
  | .label _ | .jmp _ | .jcc _ _ | .call _ | .ret | .syscall => false
  | _ => true

/-- Run straight-line instructions one after another, leaving `rip` as it is. -/
def execStraight : List Instr → MachState → Option MachState
  | [], state => some state
  | instr :: rest, state => (execPlain state state.rip instr).bind (execStraight rest)

theorem execStraight_append (first second : List Instr) (state : MachState) :
    execStraight (first ++ second) state = (execStraight first state).bind (execStraight second) := by
  induction first generalizing state with
  | nil => rfl
  | cons instr rest ih =>
    simp only [List.cons_append, execStraight]
    cases execPlain state state.rip instr <;> simp [ih]

/-- A straight-line piece of a list of instructions runs in `stepCode` from its first index to
the index after it, as `execStraight` gives, when `rsp` is in `[low, high]` before each of its
instructions. -/
theorem codeSteps_straight (code : List Instr) (low high : Nat) :
    ∀ (piece : List Instr) (start : Nat) (state final : MachState),
      (∀ instr ∈ piece, instr.isStraight = true) →
      (∀ i (h : i < piece.length), code[start + i]? = some piece[i]) →
      (∀ k st, k < piece.length → execStraight (piece.take k) state = some st →
        ∃ r, st.regs .rsp = some r ∧ low ≤ r.toNat ∧ r.toNat ≤ high) →
      execStraight piece state = some final →
      CodeStepsIn code low high start state (start + piece.length) final := by
  intro piece
  induction piece with
  | nil =>
    intro start state final _ _ _ ran
    simp only [execStraight, Option.some.injEq] at ran
    subst ran; exact .refl _ _
  | cons instr rest ih =>
    intro start state final straight at_ within ran
    simp only [execStraight] at ran
    cases hexec : execPlain state state.rip instr with
    | none => simp [hexec] at ran
    | some next =>
      rw [hexec] at ran
      have hget : code[start]? = some instr := by
        have := at_ 0 (by simp); rwa [List.getElem_cons_zero, Nat.add_zero] at this
      have hstep : stepCode code start state = some { pc := start + 1, state := next } := by
        have hs := straight instr (by simp)
        cases instr <;> simp_all [stepCode, Instr.isStraight]
      refine .step _ _ _ _ _ (within 0 state (by simp) rfl) hstep ?_
      have := ih (start + 1) next final (fun i hi => straight i (by simp [hi]))
        (fun i h => by
          have := at_ (i + 1) (by simp; omega)
          rw [List.getElem_cons_succ] at this
          rwa [Nat.add_assoc, Nat.add_comm 1 i])
        (fun k st hk ran' => within (k + 1) st (by simp; omega)
          (by simp only [List.take_succ_cons, execStraight, hexec, Option.bind_some]; exact ran'))
        (by simpa using ran)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this

/-- Whether every spot a move names is a register other than `scratch`. -/
def Move.inRegs (scratch : Reg) (move : Move) : Bool :=
  (match move.dst with | .reg r => r != scratch | .mem _ => false) &&
    match move.src with
    | .loc (.reg r) => r != scratch
    | .loc (.mem _) => false
    | .imm _ => true

/-- The machine's registers hold a store's words: every register of `regs` is defined and holds
the store's word. -/
def RegsHold (state : MachState) (store : Spot → BitVec 64) (regs : List Reg) : Prop :=
  ∀ r ∈ regs, state.regs r = some (store (.reg r))

/-- The register a move writes, if it writes one. -/
def Move.dstReg (move : Move) : List Reg :=
  match move.dst with
  | .reg r => [r]
  | .mem _ => []

/-- Every register a move of the sequence reads is in `regs` or written by an earlier move. -/
def SourcesKnown (regs : List Reg) : List Move → Prop
  | [] => True
  | move :: rest => (∀ r, move.src = .loc (.reg r) → r ∈ regs) ∧
      SourcesKnown (regs ++ move.dstReg) rest

/-- One move into a register from a defined register or an immediate runs as at most one `mov`,
after which the register holds the source's word and nothing else changed. -/
theorem moveTo_reg_run (scratch d : Reg) (src : Src) (state : MachState)
    (store : Spot → BitVec 64)
    (srcHeld : ∀ r, src = .loc (.reg r) → state.regs r = some (store (.reg r)))
    (notMem : ∀ m, src ≠ .loc (.mem m)) :
    ∃ st', execStraight (moveTo scratch (.reg d) src) state = some st' ∧
      (∀ r, st'.regs r = if r = d then some (src.eval store) else state.regs r) ∧
      st'.mem = state.mem ∧ st'.flags = state.flags := by
  cases src with
  | imm value =>
    refine ⟨{ state.setReg d (BitVec.ofNat 64 (wordOf value)) with rip := state.rip }, ?_, ?_, rfl, rfl⟩
    · simp [moveTo, execStraight, execPlain]
    · intro r
      have : BitVec.ofNat 64 (value % 18446744073709551616) = BitVec.ofNat 64 value := by
        apply BitVec.eq_of_toNat_eq; simp
      simp [MachState.setReg, Src.eval, wordOf, this]
  | loc spot =>
    cases spot with
    | mem m => exact absurd rfl (notMem m)
    | reg s =>
      have hs := srcHeld s rfl
      by_cases same : d = s
      · subst same
        refine ⟨state, by simp [moveTo, execStraight], fun r => ?_, rfl, rfl⟩
        by_cases e : r = d
        · subst e; simp [hs, Src.eval]
        · simp [e]
      · refine ⟨{ state.setReg d (store (.reg s)) with rip := state.rip }, ?_, ?_, rfl, rfl⟩
        · simp [moveTo, same, execStraight, execPlain, hs]
        · intro r; simp [MachState.setReg, Src.eval]

/-- **Moves between registers run as `execMoves` says.** The code of a sequence of moves whose
spots are registers other than the scratch register, each reading registers that hold the store's
words or that an earlier move wrote, runs straight through. Afterwards every such register and
every register a move writes holds the word `execMoves` gives, and the memory, the flags and
every register no move writes are unchanged. -/
theorem movesCode_regs (scratch : Reg) :
    ∀ (seq : List Move) (state : MachState) (store : Spot → BitVec 64) (regs : List Reg),
      (∀ move ∈ seq, move.inRegs scratch = true) → SourcesKnown regs seq →
      RegsHold state store regs →
      ∃ final, execStraight (movesCode scratch seq) state = some final ∧
        RegsHold final (execMoves store seq) (regs ++ seq.flatMap Move.dstReg) ∧
        final.mem = state.mem ∧ final.flags = state.flags ∧
        (∀ r, (∀ move ∈ seq, r ∉ move.dstReg) → final.regs r = state.regs r) := by
  intro seq
  induction seq with
  | nil =>
    intro state store regs _ _ hold
    exact ⟨state, rfl, by simpa [execMoves] using hold, rfl, rfl, fun _ _ => rfl⟩
  | cons move rest ih =>
    intro state store regs inRegs known hold
    obtain ⟨srcKnown, restKnown⟩ := known
    have hmove := inRegs move (by simp)
    -- the first move runs as one `mov` or none, and gives a state that holds the next store
    obtain ⟨d, hd⟩ : ∃ d, move.dst = .reg d := by
      cases hdst : move.dst with
      | reg d => exact ⟨d, rfl⟩
      | mem _ => simp [Move.inRegs, hdst] at hmove
    obtain ⟨st', runFirst, regsFirst, memFirst, flagsFirst⟩ :=
      moveTo_reg_run scratch d move.src state store (fun r hr => by
        have := srcKnown r hr; exact hold r this) (by
          intro m hm; simp [Move.inRegs, hd, hm] at hmove)
    have hold' : RegsHold st' (move.exec store) (regs ++ move.dstReg) := by
      intro r hr
      rw [regsFirst]
      simp only [Move.dstReg, hd, List.mem_append, List.mem_singleton] at hr
      by_cases same : r = d
      · subst same; simp [Move.exec, hd]
      · simp only [same, ite_false, Move.exec, hd, Spot.reg.injEq]
        exact hold r (hr.resolve_right same)
    obtain ⟨final, runRest, holdRest, memRest, flagsRest, keepRest⟩ :=
      ih st' (move.exec store) (regs ++ move.dstReg) (fun m hm => inRegs m (by simp [hm]))
        restKnown hold'
    refine ⟨final, ?_, ?_, by rw [memRest, memFirst], by rw [flagsRest, flagsFirst], ?_⟩
    · simp only [movesCode, List.flatMap_cons, execStraight_append] at runRest ⊢
      rw [hd, runFirst]; exact runRest
    · intro r hr
      apply holdRest
      simp only [List.flatMap_cons, List.mem_append] at hr ⊢
      rcases hr with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · intro r notDst
      rw [keepRest r (fun m hm => notDst m (by simp [hm])), regsFirst]
      have : r ≠ d := fun e => notDst move (by simp) (by simp [Move.dstReg, hd, e])
      simp [this]

end Millipede.X64
