module

public import Millipede.Target.Thumb.Exec

@[expose] public section

/-!
# Laws of the Thumb-2 ISA model

This module proves the laws of execution that the shared ISA interface asks for, while the laws of
the encoder and decoder are in `Decode.lean`. Memory changes only through stores to writable
memory, and the trace only grows, provided the system-call handler behaves the same way. An
instruction other than `svc` changes only the register and flags it names, only a store touches
memory, and no instruction other than `svc` touches the world.

The locations `Loc` of the register file are the sixteen registers, `pc` and the flags. The
interface reads each location as a `UInt64`: a register or `pc` zero-extended, and the flags as
the word `N·8 + Z·4 + C·2 + V`.
-/

namespace Millipede.Thumb

/-- The locations of the Thumb register file. -/
inductive Loc where
  | r (k : Reg)
  | pc
  | flags
deriving DecidableEq, Repr

/-- The flags as a word, `N·8 + Z·4 + C·2 + V`. -/
def Flags.word (f : Flags) : UInt64 :=
  (if f.n then 8 else 0) + (if f.z then 4 else 0) + (if f.c then 2 else 0) + (if f.v then 1 else 0)

theorem Flags.word_inj {f f' : Flags} (h : f.word = f'.word) : f = f' := by
  obtain ⟨a, b, c, d⟩ := f
  obtain ⟨a', b', c', d'⟩ := f'
  revert h
  revert a b c d a' b' c' d'
  decide

/-- Read a location. -/
def Loc.get (r : Regs) : Loc → UInt64
  | .r k => (r.r k).toUInt64
  | .pc => r.pc.toUInt64
  | .flags => r.fl.word

theorem toUInt64_inj {a b : UInt32} (h : a.toUInt64 = b.toUInt64) : a = b := by
  have := congrArg UInt64.toNat h
  simp only [UInt32.toNat_toUInt64] at this
  exact UInt32.toNat_inj.mp this

/-- The locations cover the register file, so two register files that agree on every location
are equal. -/
theorem regs_ext {r r' : Regs} (h : ∀ l, Loc.get r l = Loc.get r' l) : r = r' := by
  obtain ⟨g, p, f⟩ := r
  obtain ⟨g', p', f'⟩ := r'
  have hg : g = g' := funext fun k => toUInt64_inj (h (.r k))
  have hp : p = p' := toUInt64_inj (h .pc)
  have hf : f = f' := Flags.word_inj (h .flags)
  subst hg hp hf; rfl

/-- The flags location when `s` holds. -/
def flw (s : Bool) : List Loc := if s then [.flags] else []

@[simp] theorem mem_flw (l : Loc) (s : Bool) : l ∈ flw s ↔ s = true ∧ l = .flags := by
  cases s <;> simp [flw]

/-- The locations other than `pc` an instruction may write other than through `svc`. -/
def Instr.writes : Instr → List Loc
  | .dpImm _ s d _ _ | .dpReg _ s d _ _ | .movImm s d _ | .shImm _ s d _ _ | .shReg _ s d _ _
  | .mul s d _ _ => .r d :: flw s
  | .addw _ d _ _ | .movw _ d _ | .div _ d _ _ => [.r d]
  | .cmpImm .. | .cmpReg .. => [.flags]
  | .ldst ld _ t _ _ | .ldstReg ld _ t _ _ _ => if ld then [.r t] else []
  | .bl _ => [.r Reg.lr]
  | .b _ | .bcond .. | .bx _ | .svc => []

/-- The locations an instruction may write, which are `pc` and its `writes`. -/
def Instr.regWrites (i : Instr) : List Loc := .pc :: i.writes

/-- Whether the instruction stores to memory. -/
def Instr.stores : Instr → Bool
  | .ldst ld .. | .ldstReg ld .. => !ld
  | _ => false

/-- Whether the instruction is the system call `svc`. -/
def Instr.isTrap : Instr → Bool
  | .svc => true
  | _ => false

/-- The memory range an instruction may store to, given the registers before it. -/
def Instr.memWrites (i : Instr) (_n : Nat) (r : Regs) : List (UInt64 × Nat) :=
  match i with
  | .ldst false wd _ n imm => [(addr (r.get n + UInt32.ofNat imm.toNat), wd.bytes)]
  | .ldstReg false wd _ n m sh => [(addr (r.get n + (r.get m <<< UInt32.ofNat sh.toNat)), wd.bytes)]
  | _ => []

/-- Unfold one successful `exec` into equations about the new state. -/
local macro "exec_cases" h:ident : tactic => `(tactic| (
  simp only [exec, State.goto, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some,
    Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at $h:ident
  obtain ⟨-, $h:ident⟩ := $h:ident
  repeat' (first
    | contradiction
    | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at $h:ident)
    | subst $h:ident
    | (obtain ⟨_, _, e⟩ := $h:ident; subst e)
    | (split at $h:ident)
    | (obtain ⟨_, $h:ident⟩ := $h:ident))))

/-- Execution respects memory permissions and only extends the trace, given a system-call
handler that does the same. -/
theorem exec_respects (trap : State → Option State) (i : Instr) (n : Nat) (s s' : State)
    (ht : ∀ t t', trap t = some t' → t.Respects t') (h : exec trap i n s = some s') :
    s.Respects s' := by
  cases i <;> exec_cases h
  all_goals first
    | exact ⟨Memory.Frame.refl _, List.prefix_refl _⟩
    | exact ⟨Memory.writeWord_frame ‹_›, List.prefix_refl _⟩
    | (rename_i ht0; exact ⟨(ht _ _ ht0).1, (ht _ _ ht0).2⟩)

theorem get_pcw (R : Regs) (a : UInt32) {l : Loc} (hl : l ≠ .pc) :
    Loc.get ⟨R.r, a, R.fl⟩ l = Loc.get R l := by
  cases l <;> first | rfl | exact absurd rfl hl

theorem get_pcfl (R : Regs) (a : UInt32) (f : Flags) {l : Loc} (hl : l ≠ .pc)
    (hf : l ≠ .flags) : Loc.get ⟨R.r, a, f⟩ l = Loc.get R l := by
  cases l <;> first | rfl | exact absurd rfl hl | exact absurd rfl hf

theorem get_set (r : Regs) (d : Reg) (v : UInt32) {l : Loc} (hl : l ≠ .r d) :
    Loc.get (r.set d v) l = Loc.get r l := by
  cases l with
  | r k => simp only [Loc.get, Regs.set_r, show k ≠ d from fun e => hl (e ▸ rfl), ite_false]
  | _ => rfl

theorem get_wr (r : Regs) (d : Reg) (v : UInt32) (sf : Bool) (f : Flags) {l : Loc}
    (hl : l ≠ .r d) (hf : ¬ (sf = true ∧ l = .flags)) : Loc.get (r.wr d v sf f) l = Loc.get r l := by
  cases l with
  | flags => cases sf <;> simp_all [Loc.get, Regs.wr]
  | _ => exact get_set r d v hl

/-- An instruction other than `svc` changes no location outside `regWrites`. -/
theorem exec_regs {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (h : exec trap i n s = some s') :
    ∀ l, l ∉ i.regWrites → Loc.get s'.regs l = Loc.get s.regs l := by
  intro l hl
  simp only [Instr.regWrites, List.mem_cons, not_or] at hl
  obtain ⟨hpc, hw⟩ := hl
  cases i <;> simp only [Instr.isTrap, Bool.true_eq_false] at hi <;> exec_cases h <;>
    simp only [Instr.writes] at hw <;> (try (split at hw <;> try contradiction)) <;>
    simp only [mem_flw, List.mem_cons, List.not_mem_nil, or_false, not_or] at hw <;>
    (try obtain ⟨_, _⟩ := hw) <;>
    simp (disch := assumption) only [get_pcw _ _ hpc, get_pcfl _ _ _ hpc, get_wr, get_set]

/-- An instruction other than `svc` does not touch the world. -/
theorem exec_world {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (h : exec trap i n s = some s') : s'.world = s.world := by
  cases i <;> simp only [Instr.isTrap, Bool.true_eq_false] at hi <;> exec_cases h <;> rfl

/-- Among the instructions other than `svc`, only a store changes memory. -/
theorem exec_mem {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (hs : i.stores = false) (h : exec trap i n s = some s') :
    s'.mem = s.mem := by
  cases i <;> simp only [Instr.isTrap, Instr.stores, Bool.true_eq_false] at hi hs <;>
    exec_cases h <;> simp_all

/-- An instruction other than `svc` changes only the bytes in `memWrites`. -/
theorem exec_bytes {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (h : exec trap i n s = some s') (a : UInt64)
    (ha : ∀ w ∈ i.memWrites n s.regs, ¬ Memory.InRange w.1 w.2 a) :
    s'.mem.bytes a = s.mem.bytes a := by
  cases hst : i.stores
  · rw [exec_mem hi hst h]
  · cases i <;> simp only [Instr.stores, Bool.false_eq_true] at hst
    case ldst ld _ _ _ _ =>
      obtain rfl : ld = false := by simpa using hst
      simp only [Instr.memWrites, List.mem_singleton, forall_eq] at ha
      exec_cases h
      exact Memory.writeWord_outside (by assumption) ha
    case ldstReg ld _ _ _ _ _ =>
      obtain rfl : ld = false := by simpa using hst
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

end Millipede.Thumb
