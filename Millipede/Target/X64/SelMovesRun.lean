module

public import Millipede.Target.X64.SelSim
public import Millipede.Target.X64.Patterns

/-!
# Running straight-line code

A pattern is mostly straight-line code, and `codeSteps_straight` runs a straight-line piece of
the selected instructions as `execStraight` gives it.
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

end Millipede.X64
