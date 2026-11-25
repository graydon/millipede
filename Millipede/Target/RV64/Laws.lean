module

public import Millipede.Target.RV64.Exec

@[expose] public section

/-!
# Laws of the RV64 ISA model

This module proves the laws of execution that the shared ISA interface asks for, while the laws of
the encoder and decoder are in `Decode.lean`. Since `exec` is a function, execution is
deterministic by construction.

Memory changes only through stores to writable memory, and the trace only grows, provided the
system-call handler behaves the same way. The frame lemmas say that an instruction changes only
the register it names as its destination, that only a store touches memory, and that every
instruction except a jump or branch continues at `pc + 4`. There are no flags, so a comparison
writes its result to a register. The module then states the frame law of the interface over the
locations `Loc` of the register file, and proves the values that instruction selection relies on
for the shifts, the comparisons and unsigned division.
-/

namespace Millipede.RV64

/-! ## What an instruction writes -/

/-- A destination register, which is written unless it is `x0`. -/
def zw (d : Reg) : List Reg := if d = 0 then [] else [d]

/-- The registers an instruction may write other than through `ecall`. -/
def Instr.writes : Instr → List Reg
  | .lui d _ | .auipc d _ | .opImm _ d _ _ | .shImm _ d _ _ | .addiw d _ _ | .op _ d _ _
  | .mop _ d _ _ | .load _ _ d _ _ | .jal d _ | .jalr d _ _ => zw d
  | .store .. | .branch .. | .ecall => []

/-- Whether the instruction stores to memory. -/
def Instr.stores : Instr → Bool
  | .store .. => true
  | _ => false

/-- Whether the instruction transfers control other than by falling through. -/
def Instr.branches : Instr → Bool
  | .jal .. | .jalr .. | .branch .. => true
  | _ => false

/-- Whether the instruction is the system call `ecall`. -/
def Instr.isTrap : Instr → Bool
  | .ecall => true
  | _ => false

/-- Unfold one successful `exec` into equations about the new state. -/
local macro "exec_cases" h:ident : tactic => `(tactic| (
  simp only [exec, State.jump_eq_some, State.goto, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some,
    Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at $h:ident
  obtain ⟨-, $h:ident⟩ := $h:ident
  first
    | subst $h:ident
    | (obtain ⟨_, $h:ident⟩ := $h:ident; subst $h:ident)
    | (obtain ⟨_, _, e⟩ := $h:ident; subst e)))

/-! ## Memory access -/

/-- Execution respects memory permissions and only extends the trace, given a system-call
handler that does the same. -/
theorem exec_respects (trap : State → Option State) (i : Instr) (n : Nat) (s s' : State)
    (ht : ∀ t t', trap t = some t' → t.Respects t') (h : exec trap i n s = some s') :
    s.Respects s' := by
  cases i <;> exec_cases h
  all_goals refine ⟨?_, ?_⟩
  all_goals first
    | exact Memory.Frame.refl _
    | exact List.prefix_refl _
    | exact Memory.writeWord_frame ‹_›
    | (rename_i ht0; exact (ht _ _ ht0).1)
    | (rename_i ht0; exact (ht _ _ ht0).2)

/-! ## Frame lemmas -/

/-- An instruction other than `ecall` changes no register outside `i.writes`. -/
theorem exec_x {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (h : exec trap i n s = some s') :
    ∀ k, k ∉ i.writes → s'.regs.x k = s.regs.x k := by
  intro k hk
  cases i <;> simp only [Instr.isTrap, Bool.true_eq_false] at hi <;> exec_cases h <;>
    simp_all [Instr.writes, zw, Regs.set_x] <;> grind

/-- An instruction other than `ecall` does not touch the world. -/
theorem exec_world {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (h : exec trap i n s = some s') : s'.world = s.world := by
  cases i <;> simp only [Instr.isTrap, Bool.true_eq_false] at hi <;> exec_cases h <;> simp_all

/-- Among the instructions other than `ecall`, only a store changes memory. -/
theorem exec_mem {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (hs : i.stores = false) (h : exec trap i n s = some s') :
    s'.mem = s.mem := by
  cases i <;> simp only [Instr.isTrap, Instr.stores, Bool.true_eq_false] at hi hs <;>
    exec_cases h <;> simp_all

/-- Every instruction that does not jump or branch, `ecall` included, continues at `pc + 4`. -/
theorem exec_pc {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hb : i.branches = false) (h : exec trap i n s = some s') : s'.regs.pc = s.regs.pc + 4 := by
  cases i <;> simp only [Instr.branches, Bool.true_eq_false] at hb <;> exec_cases h <;> simp_all

/-! ## The frame law of the ISA interface

The locations `Loc` of the register file are the 32 register numbers and `pc`. The location of
`x0` reads the stored value, which no instruction changes. `Instr.regWrites` names the locations
an instruction writes, and `Instr.memWrites` the bytes it stores to, computed from the registers
before it. -/

/-- The locations of the RV64 register file. -/
inductive Loc where
  | x (k : Reg)
  | pc
deriving DecidableEq, Repr

/-- Read a location. -/
def Loc.get (r : Regs) : Loc → UInt64
  | .x k => r.x k
  | .pc => r.pc

/-- The locations cover the register file, so two register files that agree on every location
are equal. -/
theorem regs_ext {r r' : Regs} (h : ∀ l, Loc.get r l = Loc.get r' l) : r = r' := by
  obtain ⟨g, p⟩ := r
  obtain ⟨g', p'⟩ := r'
  have hg : g = g' := funext fun k => h (.x k)
  have hp : p = p' := h .pc
  subst hg hp; rfl

/-- The locations an instruction may write, which are `pc` and its `writes`. -/
def Instr.regWrites (i : Instr) : List Loc := .pc :: i.writes.map Loc.x

/-- The memory range an instruction may store to, given the registers before it. -/
def Instr.memWrites (i : Instr) (_n : Nat) (r : Regs) : List (UInt64 × Nat) :=
  match i with
  | .store wd _ a imm => [(r.get a + sext imm, wd.bytes)]
  | _ => []

/-- An instruction other than `ecall` changes no location outside `regWrites`. -/
theorem exec_regs {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (h : exec trap i n s = some s') :
    ∀ l, l ∉ i.regWrites → Loc.get s'.regs l = Loc.get s.regs l := by
  intro l hl
  cases l with
  | x k => exact exec_x hi h k fun hk => hl (by simp [Instr.regWrites, hk])
  | pc => exact absurd (by simp [Instr.regWrites]) hl

/-- An instruction other than `ecall` changes only the bytes in `memWrites`. -/
theorem exec_bytes {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (h : exec trap i n s = some s') (a : UInt64)
    (ha : ∀ w ∈ i.memWrites n s.regs, ¬ Memory.InRange w.1 w.2 a) :
    s'.mem.bytes a = s.mem.bytes a := by
  cases hst : i.stores
  · rw [exec_mem hi hst h]
  · cases i <;> simp only [Instr.stores, Bool.false_eq_true] at hst
    simp only [Instr.memWrites, List.mem_singleton, forall_eq] at ha
    exec_cases h
    exact Memory.writeWord_outside (by assumption) ha

/-- The system call's memory and world are the handler's. -/
theorem exec_trap {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = true) (h : exec trap i n s = some s') :
    ∃ t, trap s = some t ∧ s'.mem = t.mem ∧ s'.world = t.world := by
  cases i <;> simp only [Instr.isTrap, Bool.false_eq_true] at hi
  exec_cases h
  rename_i ht0
  exact ⟨_, ht0, rfl, rfl⟩

/-! ## Primitive lowerings

These are the 64-bit values that instruction selection relies on. `sll` and `srl` are `UInt64`
shifts that take the amount modulo 64, as Lin does, `sltu` gives `1` or `0` for `a < b`, and
`divu` and `remu` are `UInt64` division and remainder except that `divu` by zero gives all ones,
so a selector must guard a division whose divisor may be zero. -/

theorem eval_sll (a b : UInt64) : AluOp.sll.eval a b = a <<< b := by
  apply UInt64.toBitVec_inj.mp
  simp [AluOp.eval, UInt64.toBitVec_shiftLeft]

theorem eval_srl (a b : UInt64) : AluOp.srl.eval a b = a >>> b := by
  apply UInt64.toBitVec_inj.mp
  simp [AluOp.eval, UInt64.toBitVec_shiftRight]

theorem eval_sltu (a b : UInt64) : AluOp.sltu.eval a b = if a < b then 1 else 0 := rfl

theorem eval_divu {a b : UInt64} (hb : b ≠ 0) : MulOp.divu.eval a b = a / b := by
  simp [MulOp.eval, hb]

theorem eval_remu (a b : UInt64) : MulOp.remu.eval a b = a % b := rfl

end Millipede.RV64
