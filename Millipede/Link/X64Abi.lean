module

public import Millipede.Top.Compile
public import Millipede.Target.SelRun
public import Millipede.Target.X64.AbiLaws

@[expose] public section

/-!
# The x64 calling contract of one function

A function that another module calls is entered by the System V call: the first six argument words
are in `rdi rsi rdx rcx r8 r9` and any further ones in the stack above the return address, in
order, the return address is at `[rsp]` and `rsp + 8` is a multiple of 16. The
function returns to that address with `rsp` raised by 8, with `rbx rbp r12 r13 r14 r15` as they
were, with its result words in `rax rdx`, and with memory changed only in the data it may write and
the stack below the return address.

A signature `Sig` gives the numbers a caller and the linker need: the argument and result words, the
stack bytes the call may use with its return address, the data ranges the callee may write as a function of the argument words, and a bound on the
instructions the call executes. The bound is a function of the call's entry, the same inputs a
meaning reads, because a function's running time depends on its input. A signature's precondition
`pre` is a condition on the same inputs, and the contract covers only the entries that meet it. A
meaning `Meaning` is what the call computes at the level of words: from the oracle, the argument
words, the bytes of memory and the world at entry, the result words, the bytes of
memory and the world at return. `Spec Ctx sg m F` says that the code at address `m` meets signature
`sg` with meaning `F` in every memory that satisfies `Ctx`, which is how a module states what the
rest of the image must hold, such as the code of the functions it calls.

A signature also says which argument words the callee reads, and a caller need only put those in
their registers.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Reg Regs)

/-- The registers of argument words 0 to 5. -/
def argRegs : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- The registers of result words 0 and 1. -/
def resRegs : List Reg := [.rax, .rdx]

/-- The registers a callee keeps, besides `rsp`. -/
def savedRegs : List Reg := [.rbx, .r12, .r13, .r14, .r15, .rbp]

/-- The register of argument word `i`. -/
def argReg (i : Nat) : Reg := argRegs.getD i .rax

/-- The address of argument word `i`, for `6 ≤ i`, at the entry of a call whose `rsp` is `sp`. The
words past the six argument registers lie in order just above the return address, so word 6 is at
`sp + 8`. -/
def stackArg (sp : UInt64) (i : Nat) : UInt64 := sp + 8 + UInt64.ofNat (8 * (i - 6))

/-- The register of result word `i`. -/
def resReg (i : Nat) : Reg := resRegs.getD i .rax

/-- A bound on the instructions a call executes, from the oracle, the argument words, the bytes of
memory and the world at entry. -/
abbrev Cost := Oracle → List UInt64 → (UInt64 → UInt8) → World → Nat

/-- A condition on a call's entry, from the oracle, the argument words, the bytes of memory and the
world at entry. -/
abbrev EntryCond := Oracle → List UInt64 → (UInt64 → UInt8) → World → Prop

/-- The signature of a function under the contract (data). `data` gives the address ranges that the
callee may write, as a function of the argument words, such as the bytes an `&mut` argument or the
result pointer lends and the module's own statics, and `shared` the ranges that the caller lends it
only to read, such as the referent of a `&` argument. -/
structure Sig where
  args : Nat
  rets : Nat
  /-- the bytes of stack that the call, its callees included, may use, counted from the caller's
  `rsp` before the call, so that the return address is the first 8 of them -/
  stack : Nat
  /-- the address ranges the callee may write, as a function of the argument words -/
  data : List UInt64 → List (UInt64 × Nat)
  /-- a bound on the instructions the call executes, as a function of its entry -/
  cost : Cost
  /-- whether the callee reads argument word `i`: a caller need not pass a word the callee does not
  read, as a compiled caller moves into the argument registers only the words live at the callee's
  entry -/
  reads : Nat → Bool := fun _ => true
  /-- the entries the contract covers: the callee promises nothing of an entry outside them, so a
  caller must establish this condition at each call -/
  pre : EntryCond := fun _ _ _ _ => True
  /-- the address ranges the caller lends the callee only to read, as a function of the argument
  words; a caller may lend read-only memory there -/
  shared : List UInt64 → List (UInt64 × Nat) := fun _ => []

/-- A signature fits the registers: at most six argument words and at most two result words. -/
def Sig.Fits (sg : Sig) : Prop := sg.args ≤ 6 ∧ sg.rets ≤ 2

/-- What a call computes. -/
structure Outcome where
  rets : List UInt64
  bytes : UInt64 → UInt8
  world : World

/-- Outcome `o` with the bytes outside the address ranges `lent` as they are in `h`. -/
def Outcome.keep (o : Outcome) (lent : List (UInt64 × Nat)) (h : UInt64 → UInt8) : Outcome :=
  { o with bytes := fun y => if lent.any (fun r => (y - r.1).toNat < r.2) then o.bytes y else h y }

/-- The meaning of a function at the level of words: from the oracle, the argument words, the bytes
of memory and the world at entry, its outcome. -/
abbrev Meaning := Oracle → List UInt64 → (UInt64 → UInt8) → World → Outcome

/-- The bytes the callee owns, the data it may write. Their contents at return are the
meaning's. -/
def Sig.Owned (sg : Sig) (args : List UInt64) (a : UInt64) : Prop :=
  ∃ r ∈ sg.data args, Memory.InRange r.1 r.2 a

/-- The stack bytes below the return address at `sp` that the call may use, which are its stack
less the 8 bytes of the return address. Their contents at return are unspecified. -/
def Sig.Scratch (sg : Sig) (sp a : UInt64) : Prop :=
  Memory.InRange (sp - UInt64.ofNat (sg.stack - 8)) (sg.stack - 8) a

/-- Byte `a` lies in a range that the caller lends the callee only to read. -/
def Sig.Shared (sg : Sig) (args : List UInt64) (a : UInt64) : Prop :=
  ∃ r ∈ sg.shared args, Memory.InRange r.1 r.2 a

/-- What the entry of a call with argument words `args` at machine state `s` gives of the memory
the caller lends: every shared byte is readable, none is a byte the callee may write, none lies in
the call's stack bytes or its return address, and every lent byte, shared or owned, lies below
`2^47`, so that the callee reaches it at a canonical address. A shared byte need not be writable,
so a C caller may lend read-only memory, and lent memory may lie on either side of the stack, as
the heap and the statics lie below it and a caller's frame above. This is proof-only evidence. -/
structure LentPre (sg : Sig) (args : List UInt64) (s : MState Regs) : Prop where
  /-- every shared byte is readable -/
  readable : ∀ a, sg.Shared args a → s.mem.readable a = true
  /-- no shared byte is owned -/
  apart : ∀ a, sg.Shared args a → ¬ sg.Owned args a
  /-- no shared byte is a stack byte of the call or a byte of its return address -/
  window : ∀ a, sg.Shared args a →
    ¬ sg.Scratch (s.regs.gpr .rsp) a ∧ ¬ Memory.InRange (s.regs.gpr .rsp) 8 a
  /-- every shared or owned byte lies below `2^47` -/
  canon : ∀ a, sg.Shared args a ∨ sg.Owned args a → a.toNat < 2 ^ 47

/-- A call that lends no shared range and whose owned bytes lie below `2^47` meets `LentPre`. -/
theorem LentPre.of_noShared {sg : Sig} {args : List UInt64} {s : MState Regs}
    (hs : sg.shared args = []) (hown : ∀ a, sg.Owned args a → a.toNat < 2 ^ 47) :
    LentPre sg args s where
  readable a ha := by obtain ⟨r, hr, -⟩ := ha; simp [hs] at hr
  apart a ha := by obtain ⟨r, hr, -⟩ := ha; simp [hs] at hr
  window a ha := by obtain ⟨r, hr, -⟩ := ha; simp [hs] at hr
  canon a ha := ha.elim (fun ⟨r, hr, _⟩ => by simp [hs] at hr) (hown a)

/-- Machine state `s` is at the entry of a call of the code at `m` with signature `sg` and
argument words `args`. -/
structure Pre (sg : Sig) (m : UInt64) (args : List UInt64) (s : MState Regs) : Prop where
  pc : s.regs.rip = m
  align : (s.regs.gpr .rsp).toNat % 16 = 8
  len : args.length = sg.args
  /-- the register of each of the first six argument words that the callee reads holds the word -/
  argv : ∀ i (h : i < args.length), i < 6 → sg.reads i = true → s.regs.gpr (argReg i) = args[i]
  /-- each further argument word that the callee reads is in the stack at `stackArg` -/
  stackv : ∀ i (h : i < args.length), 6 ≤ i → sg.reads i = true →
    s.mem.readWord (stackArg (s.regs.gpr .rsp) i) 8 = some args[i]
  /-- the further argument words end below `2^47` -/
  stackTop : (s.regs.gpr .rsp).toNat + 8 + 8 * (sg.args - 6) ≤ 2 ^ 47
  /-- the callee owns no byte of the further argument words, so it returns with them as they were -/
  stackApart : ∀ a, Memory.InRange (s.regs.gpr .rsp + 8) (8 * (sg.args - 6)) a → ¬ sg.Owned args a
  /-- the return address is readable at `[rsp]` -/
  ret : ∃ ra, s.mem.readWord (s.regs.gpr .rsp) 8 = some ra
  /-- the return address is writable, as it is in the stack that the caller's `call` pushed it
  onto -/
  retW : ∀ i, i < 8 → s.mem.writable (s.regs.gpr .rsp + UInt64.ofNat i) = true
  /-- the stack bytes do not wrap, and the return address lies below `2^47`, the top of a Linux
  process's user addresses -/
  top : sg.stack ≤ (s.regs.gpr .rsp).toNat + 8 ∧ (s.regs.gpr .rsp).toNat + 8 ≤ 2 ^ 47
  /-- the owned and the stack bytes are readable and writable -/
  rw : ∀ a, sg.Owned args a ∨ sg.Scratch (s.regs.gpr .rsp) a →
    s.mem.readable a = true ∧ s.mem.writable a = true
  /-- the stack bytes are not owned -/
  apart : ∀ a, sg.Scratch (s.regs.gpr .rsp) a → ¬ sg.Owned args a
  /-- the return address is neither owned nor stack -/
  retApart : ∀ i, i < 8 → ¬ sg.Owned args (s.regs.gpr .rsp + UInt64.ofNat i) ∧
    ¬ sg.Scratch (s.regs.gpr .rsp) (s.regs.gpr .rsp + UInt64.ofNat i)
  running : s.world.halted = false
  /-- the memory the caller lends is placed as `LentPre` says -/
  lent : LentPre sg args s

/-- A call of at most six argument words has none in the stack, so the stack parts of `Pre` hold
at every entry whose return address ends below `2^47`. -/
theorem stackPre_of_six {sg : Sig} {args : List UInt64} {s : MState Regs}
    (hlen : args.length = sg.args) (h6 : sg.args ≤ 6) (htop : (s.regs.gpr .rsp).toNat + 8 ≤ 2 ^ 47) :
    (∀ i (h : i < args.length), 6 ≤ i → sg.reads i = true →
      s.mem.readWord (stackArg (s.regs.gpr .rsp) i) 8 = some args[i]) ∧
    (s.regs.gpr .rsp).toNat + 8 + 8 * (sg.args - 6) ≤ 2 ^ 47 ∧
    (∀ a, Memory.InRange (s.regs.gpr .rsp + 8) (8 * (sg.args - 6)) a → ¬ sg.Owned args a) :=
  ⟨fun i h h6' _ => absurd h (by omega), by omega,
    fun a ha => absurd ha (by unfold Memory.InRange; omega)⟩

/-- State `s'` is the return of the call entered at `s` with argument words `args`, with outcome
`o`. -/
structure Post (sg : Sig) (args : List UInt64) (s s' : MState Regs) (o : Outcome) : Prop where
  pc : s.mem.readWord (s.regs.gpr .rsp) 8 = some s'.regs.rip
  sp : s'.regs.gpr .rsp = s.regs.gpr .rsp + 8
  saved : ∀ r ∈ savedRegs, s'.regs.gpr r = s.regs.gpr r
  len : o.rets.length = sg.rets
  rets : ∀ i (h : i < o.rets.length), s'.regs.gpr (resReg i) = o.rets[i]
  frame : Memory.Frame s.mem s'.mem
  owned : ∀ a, sg.Owned args a → s'.mem.bytes a = o.bytes a
  other : ∀ a, ¬ sg.Owned args a → ¬ sg.Scratch (s.regs.gpr .rsp) a →
    s'.mem.bytes a = s.mem.bytes a
  world : s'.world = o.world

/-- The x64 Linux machine as a `Sem`, whose state is the machine state and the instructions
executed. -/
abbrev msem : Sem := Asm.msem Millipede.X64.isa Millipede.X64.linux

/-- The code at `m` meets signature `sg` with meaning `F` in memories that satisfy `Ctx`. From every
entry state that meets the signature's precondition, the machine runs without getting stuck, with
`rsp` at every state of the run, the last included, at most `sg.stack` bytes below the caller's
`rsp` before the call, so that the return address counts as Lin counts it, to a state within the
instructions that `sg.cost` gives for that entry. That state is the return with the meaning's
outcome or, when the meaning's world has halted, a halted state with that world. -/
def Spec (Ctx : Memory → Prop) (sg : Sig) (m : UInt64) (F : Meaning) : Prop :=
  ∀ (oracle : Oracle) (args : List UInt64) (s : MState Regs), Ctx s.mem → Pre sg m args s →
    sg.pre oracle args s.mem.bytes s.world →
    let o := F oracle args s.mem.bytes s.world
    ∃ n s' c, msem.run oracle (s, 0) n = some (s', c) ∧
      c ≤ sg.cost oracle args s.mem.bytes s.world ∧
      (∀ i, i ≤ n → ∃ t, msem.run oracle (s, 0) i = some t ∧
        (s.regs.gpr .rsp + 8 - t.1.regs.gpr .rsp).toNat ≤ sg.stack) ∧
      (if o.world.halted then s'.world = o.world else Post sg args s s' o)

/-- A relation between a call's entry and what it returns: from the oracle, the argument words, the
bytes of memory and the world at entry, an outcome and a clock in ticks. -/
abbrev Answers := Oracle → List UInt64 → (UInt64 → UInt8) → World → Outcome → Nat → Prop

/-- The code at `m` computes what `R` answers within `cg` instructions more than the answer's clock,
in memories that satisfy `Ctx`. From every entry state that meets the signature's precondition and
every outcome and clock that `R` relates to the entry, the machine runs as `Spec` asks, with the
outcome and with the clock plus `cg` as the bound. -/
def Meets (Ctx : Memory → Prop) (sg : Sig) (m : UInt64) (R : Answers) (cg : Nat) : Prop :=
  ∀ (oracle : Oracle) (args : List UInt64) (s : MState Regs) (o : Outcome) (clk : Nat), Ctx s.mem →
    Pre sg m args s → sg.pre oracle args s.mem.bytes s.world →
    R oracle args s.mem.bytes s.world o clk →
    ∃ n s' c, msem.run oracle (s, 0) n = some (s', c) ∧ c ≤ clk + cg ∧
      (∀ i, i ≤ n → ∃ t, msem.run oracle (s, 0) i = some t ∧
        (s.regs.gpr .rsp + 8 - t.1.regs.gpr .rsp).toNat ≤ sg.stack) ∧
      (if o.world.halted then s'.world = o.world else Post sg args s s' o)

open Classical in
/-- An outcome and a clock that `R` relates to the entry, when there is one. -/
noncomputable def answerOf (R : Answers) (oracle : Oracle) (vs : List UInt64)
    (h : UInt64 → UInt8) (w : World) : Outcome × Nat :=
  if hx : ∃ p : Outcome × Nat, R oracle vs h w p.1 p.2 then Classical.choose hx else (⟨[], h, w⟩, 0)

theorem answerOf_spec {R : Answers} {oracle : Oracle} {vs : List UInt64}
    {h : UInt64 → UInt8} {w : World} (hx : ∃ o clk, R oracle vs h w o clk) :
    R oracle vs h w (answerOf R oracle vs h w).1 (answerOf R oracle vs h w).2 := by
  have hx' : ∃ p : Outcome × Nat, R oracle vs h w p.1 p.2 :=
    let ⟨o, c, hr⟩ := hx; ⟨(o, c), hr⟩
  simp only [answerOf, hx', ↓reduceDIte]
  exact Classical.choose_spec hx'

/-- The meaning that `R` answers. -/
noncomputable def Answers.mean (R : Answers) : Meaning :=
  fun oracle vs h w => (answerOf R oracle vs h w).1

/-- The bound of `cg` instructions more than the clock that `R` answers. -/
noncomputable def Answers.cost (R : Answers) (cg : Nat) : Cost :=
  fun oracle vs h w => (answerOf R oracle vs h w).2 + cg

/-- `R` answers every entry of a call of signature `sg` at `m` in a `Ctx` memory that meets the
signature's precondition. -/
def Answers.Total (R : Answers) (Ctx : Memory → Prop) (sg : Sig) (m : UInt64) : Prop :=
  ∀ oracle args (s : MState Regs), Ctx s.mem → Pre sg m args s →
    sg.pre oracle args s.mem.bytes s.world →
    ∃ o clk, R oracle args s.mem.bytes s.world o clk

/-- Code that computes what `R` answers meets the contract with `R`'s meaning, when `R` answers
every entry and the signature's bound is `R`'s clock plus `cg`. -/
theorem Meets.spec {Ctx : Memory → Prop} {sg : Sig} {m : UInt64} {R : Answers} {cg : Nat}
    (h : Meets Ctx sg m R cg) (hc : sg.cost = R.cost cg) (ht : R.Total Ctx sg m) :
    Spec Ctx sg m R.mean := by
  intro oracle args s hs hp hpre
  obtain ⟨n, s', c, hr, hle, hst, hpost⟩ :=
    h oracle args s _ _ hs hp hpre (answerOf_spec (ht oracle args s hs hp hpre))
  exact ⟨n, s', c, hr, by rw [hc]; exact hle, hst, hpost⟩

/-- A memory property survives the stores of a call. -/
def Stable (Ctx : Memory → Prop) : Prop := ∀ m m', Memory.Frame m m' → Ctx m → Ctx m'

/-- Programs loaded in a memory without pages both writable and executable stay loaded through
stores. -/
theorem stable_loaded (P : Asm.Prog Millipede.X64.arch) (symTab : String → Option UInt64) :
    Stable fun m => P.Loaded symTab m ∧ m.WxorX :=
  fun _ _ hF ⟨hL, hw⟩ => ⟨Sel.loaded_frame hL hw hF, hF.wxorx hw⟩

theorem Stable.and {C D : Memory → Prop} (hC : Stable C) (hD : Stable D) :
    Stable fun m => C m ∧ D m :=
  fun m m' hF ⟨h1, h2⟩ => ⟨hC m m' hF h1, hD m m' hF h2⟩

end Millipede.Comp.X64
