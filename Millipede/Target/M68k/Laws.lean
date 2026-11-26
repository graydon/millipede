module

public import Millipede.Target.M68k.Exec

@[expose] public section

/-!
# Laws of the 68020 ISA model

This module proves the laws of execution that the shared ISA interface asks for, while the laws of
the encoder and decoder are in `Decode.lean`. Memory changes only through stores to writable
memory, and the trace only grows, provided the system-call handler behaves the same way. An
instruction other than `trap #0` changes only the registers and condition codes it names, only a
move to memory and the instructions that push on the stack touch memory, and no instruction other
than `trap #0` touches the world.

The locations `Loc` of the register file are the data and address registers, `pc` and the
condition codes. The interface reads each location as a `UInt64`: a register or `pc`
zero-extended, and the condition codes as the word `X·16 + N·8 + Z·4 + V·2 + C`, which is the
layout of the 68020's condition code register.
-/

namespace Millipede.M68k

/-- The locations of the register file. -/
inductive Loc where
  | d (k : Reg)
  | a (k : Reg)
  | pc
  | ccr
deriving DecidableEq, Repr

/-- The condition codes as a word, `X·16 + N·8 + Z·4 + V·2 + C`. -/
def Flags.word (f : Flags) : UInt64 :=
  (if f.x then 16 else 0) + (if f.n then 8 else 0) + (if f.z then 4 else 0) +
    (if f.v then 2 else 0) + (if f.c then 1 else 0)

theorem Flags.word_inj {f f' : Flags} (h : f.word = f'.word) : f = f' := by
  obtain ⟨a, b, c, d, e⟩ := f
  obtain ⟨a', b', c', d', e'⟩ := f'
  revert h
  revert a b c d e a' b' c' d' e'
  decide

/-- Read a location. -/
def Loc.get (r : Regs) : Loc → UInt64
  | .d k => (r.d k).toUInt64
  | .a k => (r.a k).toUInt64
  | .pc => r.pc.toUInt64
  | .ccr => r.ccr.word

theorem toUInt64_inj {a b : UInt32} (h : a.toUInt64 = b.toUInt64) : a = b := by
  have := congrArg UInt64.toNat h
  simp only [UInt32.toNat_toUInt64] at this
  exact UInt32.toNat_inj.mp this

/-- The locations cover the register file, so two register files that agree on every location
are equal. -/
theorem regs_ext {r r' : Regs} (h : ∀ l, Loc.get r l = Loc.get r' l) : r = r' := by
  obtain ⟨d, a, p, f⟩ := r
  obtain ⟨d', a', p', f'⟩ := r'
  have hd : d = d' := funext fun k => toUInt64_inj (h (.d k))
  have ha : a = a' := funext fun k => toUInt64_inj (h (.a k))
  have hp : p = p' := toUInt64_inj (h .pc)
  have hf : f = f' := Flags.word_inj (h .ccr)
  subst hd ha hp hf; rfl

/-- The locations other than `pc` an instruction may write other than through `trap #0`. -/
def Instr.writes : Instr → List Loc
  | .move _ _ (.dr n) => [.d n, .ccr]
  | .move .. | .tst .. => [.ccr]
  | .movea _ _ a | .lea _ a => [.a a]
  | .moveq d _ | .alu _ _ d | .aluImm _ _ d | .addx _ _ d | .neg d | .not d | .swap d
  | .shImm _ _ d | .shReg _ _ d | .mul _ _ d | .divu _ d | .ext _ d | .addq _ _ (.dr d) =>
    [.d d, .ccr]
  | .addq _ _ (.ar n) => [.a n]
  | .scc _ d => [.d d]
  | .bsr _ | .jsr _ | .rts => [.a 7]
  | .link a _ | .unlk a => [.a a, .a 7]
  | _ => []

/-- The locations an instruction may write, which are `pc` and its `writes`. -/
def Instr.regWrites (i : Instr) : List Loc := .pc :: i.writes

/-- Whether the instruction is the system call `trap #0`. -/
def Instr.isTrap : Instr → Bool
  | .trap => true
  | _ => false

/-- The memory ranges an instruction may store to, given the registers before it: the
destination of a move to memory, and the long below `a7` that `bsr`, `jsr` and `link` push. -/
def Instr.memWrites (i : Instr) (_n : Nat) (r : Regs) : List (UInt64 × Nat) :=
  match i with
  | .move sz _ dst => match dst.addr r with
    | some a => [(addr a, sz.bytes)]
    | none => []
  | .bsr _ | .jsr _ | .link .. => [(addr (r.a 7 - 4), 4)]
  | _ => []

theorem writeBE_frame {m m' : Memory} {a : UInt64} {n : Nat} {v : UInt32}
    (h : writeBE m a n v = some m') : m.Frame m' := Memory.writeWord_frame h

theorem writeBE_outside {m m' : Memory} {a b : UInt64} {n : Nat} {v : UInt32}
    (h : writeBE m a n v = some m') (hb : ¬ Memory.InRange a n b) : m'.bytes b = m.bytes b :=
  Memory.writeWord_outside h hb

/-- Unfold one successful `exec` into equations about the new state. -/
local macro "exec_cases" h:ident : tactic => `(tactic| (
  simp only [exec, push, State.goto, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some,
    Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq] at $h:ident
  obtain ⟨-, $h:ident⟩ := $h:ident
  repeat' (first
    | contradiction
    | (simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.some.injEq,
        Option.ite_none_left_eq_some, Option.ite_none_right_eq_some] at $h:ident)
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
    | exact ⟨writeBE_frame ‹_›, List.prefix_refl _⟩
    | (rename_i ht0; exact ⟨(ht _ _ ht0).1, (ht _ _ ht0).2⟩)

theorem get_ccr (R : Regs) (f : Flags) {l : Loc} (hl : l ≠ .ccr) :
    Loc.get { R with ccr := f } l = Loc.get R l := by
  cases l <;> first | rfl | exact absurd rfl hl

theorem get_pcw (R : Regs) (a : UInt32) {l : Loc} (hl : l ≠ .pc) :
    Loc.get ⟨R.d, R.a, a, R.ccr⟩ l = Loc.get R l := by
  cases l <;> first | rfl | exact absurd rfl hl

theorem get_pcf (R : Regs) (a : UInt32) (f : Flags) {l : Loc} (hl : l ≠ .pc) (hf : l ≠ .ccr) :
    Loc.get ⟨R.d, R.a, a, f⟩ l = Loc.get R l := by
  cases l <;> first | rfl | exact absurd rfl hl | exact absurd rfl hf

theorem get_setD (r : Regs) (k : Reg) (v : UInt32) {l : Loc} (hl : l ≠ .d k) :
    Loc.get (r.setD k v) l = Loc.get r l := by
  cases l with
  | d j => simp only [Loc.get, Regs.setD, show j ≠ k from fun e => hl (e ▸ rfl), ite_false]
  | _ => rfl

theorem get_setA (r : Regs) (k : Reg) (v : UInt32) {l : Loc} (hl : l ≠ .a k) :
    Loc.get (r.setA k v) l = Loc.get r l := by
  cases l with
  | a j => simp only [Loc.get, Regs.setA, show j ≠ k from fun e => hl (e ▸ rfl), ite_false]
  | _ => rfl

theorem get_wrD (r : Regs) (k : Reg) (v : UInt32) (f : Flags) {l : Loc} (hl : l ≠ .d k)
    (hf : l ≠ .ccr) : Loc.get (r.wrD k v f) l = Loc.get r l := by
  rw [Regs.wrD, get_ccr _ _ hf, get_setD _ _ _ hl]

theorem get_wrOpt (r : Regs) (k : Reg) (v : Option UInt32) (f : Flags) {l : Loc} (hl : l ≠ .d k)
    (hf : l ≠ .ccr) : Loc.get (r.wrOpt k v f) l = Loc.get r l := by
  cases v <;> simp only [Regs.wrOpt, get_ccr _ _ hf, get_setD _ _ _ hl]

/-- An instruction other than `trap #0` changes no location outside `regWrites`. -/
theorem exec_regs {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (h : exec trap i n s = some s') :
    ∀ l, l ∉ i.regWrites → Loc.get s'.regs l = Loc.get s.regs l := by
  intro l hl
  simp only [Instr.regWrites, List.mem_cons, not_or] at hl
  obtain ⟨hpc, hw⟩ := hl
  cases i <;> simp only [Instr.isTrap, Bool.true_eq_false] at hi <;> exec_cases h <;>
    simp only [Instr.writes] at hw <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hw <;>
    (try obtain ⟨_, _⟩ := hw) <;>
    simp (disch := assumption) only [get_pcw _ _ hpc, get_pcf _ _ _ hpc,
      get_wrD, get_wrOpt, get_setD, get_setA]

/-- An instruction other than `trap #0` does not touch the world. -/
theorem exec_world {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (h : exec trap i n s = some s') : s'.world = s.world := by
  cases i <;> simp only [Instr.isTrap, Bool.true_eq_false] at hi <;> exec_cases h <;> rfl

/-- An instruction other than `trap #0` changes only the bytes in `memWrites`. -/
theorem exec_bytes {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = false) (h : exec trap i n s = some s') (a : UInt64)
    (ha : ∀ w ∈ i.memWrites n s.regs, ¬ Memory.InRange w.1 w.2 a) :
    s'.mem.bytes a = s.mem.bytes a := by
  cases i <;> simp only [Instr.isTrap, Bool.true_eq_false] at hi <;> exec_cases h <;>
    simp_all [Instr.memWrites] <;> exact writeBE_outside ‹_› (by simp_all)

/-- The system call's memory and world are the handler's. -/
theorem exec_trap {trap : State → Option State} {i : Instr} {n : Nat} {s s' : State}
    (hi : i.isTrap = true) (h : exec trap i n s = some s') :
    ∃ t, trap s = some t ∧ s'.mem = t.mem ∧ s'.world = t.world := by
  cases i <;> simp only [Instr.isTrap, Bool.false_eq_true] at hi
  exec_cases h
  rename_i ht0
  exact ⟨_, ht0, rfl, rfl⟩

end Millipede.M68k
