module

public import Millipede.Top.Compile
public import Millipede.Target.SelRun
public import Millipede.Target.X64.AbiFoot

@[expose] public section

/-!
# The x64 calling contract of one function

A function that another module calls is entered by the System V call: the argument words are in
`rdi rsi rdx rcx r8 r9`, the return address is at `[rsp]`, `rsp + 8` is a multiple of 16, and
the region base, the address of the scratch memory the callee may use, is in `r15`. The function
returns to that address with `rsp` raised by 8, with `rbx rbp r12 r13 r14 r15` as they were, with
its result words in `rax rdx`, and with memory changed only in its scratch memory, the data it
may write and the stack below the return address.

A signature `Sig` gives the numbers a caller and the linker need: the argument and result words, the
stack bytes the call may use with its return address, the bytes of scratch memory from the region
base, the data ranges the callee may write as a function of the argument words, and a bound on the
instructions the call executes. The bound is a function of the call's entry, the same inputs a
meaning reads, because a function's running time depends on its input. A signature's precondition
`pre` is a condition on the same inputs, and the contract covers only the entries that meet it. A
meaning `Meaning` is what the call computes at the level of words: from the oracle, the region base,
the argument words, the bytes of memory and the world at entry, the result words, the bytes of
memory and the world at return. `Spec Ctx sg m F` says that the code at address `m` meets signature
`sg` with meaning `F` in every memory that satisfies `Ctx`, which is how a module states what the
rest of the image must hold, such as the code of the functions it calls.

The compiler passes the region base as a hidden argument word after the parameters, so the signature
of a compiled function says so with `Base.arg`, and the contract then reads the base from that
argument word. A signature also says which argument words the callee reads, and a caller need only
put those in their registers. C calls such a function through an entry stub, which supplies the base
and whose contract takes no base from its caller.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Reg Regs)

/-- The registers of argument words 0 to 5. -/
def argRegs : List Reg := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- The registers of result words 0 and 1. -/
def resRegs : List Reg := [.rax, .rdx]

/-- The registers a callee keeps, besides `rsp`. -/
def savedRegs : List Reg := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- The register of argument word `i`. -/
def argReg (i : Nat) : Reg := argRegs.getD i .rax

/-- The register of result word `i`. -/
def resReg (i : Nat) : Reg := resRegs.getD i .rax

/-- Where a callee finds the region base: in `r15`, or in the register of an argument word. -/
inductive Base where
  | r15
  | arg (i : Nat)
deriving DecidableEq, Repr

/-- A bound on the instructions a call executes, from the oracle, the region base, the argument
words, the bytes of memory and the world at entry. -/
abbrev Cost := Oracle → UInt64 → List UInt64 → (UInt64 → UInt8) → World → Nat

/-- A condition on a call's entry, from the oracle, the region base, the argument words, the bytes
of memory and the world at entry. -/
abbrev EntryCond := Oracle → UInt64 → List UInt64 → (UInt64 → UInt8) → World → Prop

/-- The signature of a function under the contract. `data` gives the address ranges outside the
scratch memory that the callee may write, as a function of the argument words, such as the bytes
an `&mut` argument lends and the module's own statics. -/
structure Sig where
  args : Nat
  rets : Nat
  /-- the bytes of stack that the call, its callees included, may use, counted from the caller's
  `rsp` before the call, so that the return address is the first 8 of them -/
  stack : Nat
  /-- the bytes of scratch memory from the region base that the call may use -/
  memNeed : Nat
  data : List UInt64 → List (UInt64 × Nat)
  /-- a bound on the instructions the call executes, as a function of its entry -/
  cost : Cost
  base : Base := .r15
  /-- address ranges that lie below the call's stack bytes at every entry, as a function of the
  region base, such as the module's statics or the region from the base: Linux maps an
  executable's data below the stack of every thread -/
  low : UInt64 → List (UInt64 × Nat) := fun _ => []
  /-- whether the callee reads argument word `i`: a caller need not pass a word the callee does not
  read, as a compiled caller moves into the argument registers only the words live at the callee's
  entry -/
  reads : Nat → Bool := fun _ => true
  /-- the entries the contract covers: the callee promises nothing of an entry outside them, so a
  caller must establish this condition at each call -/
  pre : EntryCond := fun _ _ _ _ _ => True

/-- A signature fits the registers: at most six argument words and at most two result words. -/
def Sig.Fits (sg : Sig) : Prop := sg.args ≤ 6 ∧ sg.rets ≤ 2

/-- What a call computes. -/
structure Outcome where
  rets : List UInt64
  bytes : UInt64 → UInt8
  world : World

/-- Outcome `o` with the bytes outside the `M` bytes from `b` as they are in `h`. -/
def Outcome.keep (o : Outcome) (b : UInt64) (M : Nat) (h : UInt64 → UInt8) : Outcome :=
  { o with bytes := fun y => if (y - b).toNat < M then o.bytes y else h y }

/-- The meaning of a function at the level of words: from the oracle, the region base, the
argument words, the bytes of memory and the world at entry, its outcome. -/
abbrev Meaning := Oracle → UInt64 → List UInt64 → (UInt64 → UInt8) → World → Outcome

/-- The region base of a call entered in registers `r` with argument words `args`. A base in an
argument word is that word, which its register holds when the callee reads it. -/
def Sig.baseOf (sg : Sig) (r : Regs) (args : List UInt64) : UInt64 :=
  match sg.base with
  | .r15 => r.gpr .r15
  | .arg i => args.getD i 0

/-- The bytes the callee owns: its scratch memory and the data it may write. Their contents at
return are the meaning's. -/
def Sig.Owned (sg : Sig) (base : UInt64) (args : List UInt64) (a : UInt64) : Prop :=
  Memory.InRange base sg.memNeed a ∨ ∃ r ∈ sg.data args, Memory.InRange r.1 r.2 a

/-- The stack bytes below the return address at `sp` that the call may use, which are its stack
less the 8 bytes of the return address. Their contents at return are unspecified. -/
def Sig.Scratch (sg : Sig) (sp a : UInt64) : Prop :=
  Memory.InRange (sp - UInt64.ofNat (sg.stack - 8)) (sg.stack - 8) a

/-- Machine state `s` is at the entry of a call of the code at `m` with signature `sg` and
argument words `args`. -/
structure Pre (sg : Sig) (m : UInt64) (args : List UInt64) (s : MState Regs) : Prop where
  pc : s.regs.rip = m
  align : (s.regs.gpr .rsp).toNat % 16 = 8
  len : args.length = sg.args
  /-- the register of each argument word that the callee reads holds the word -/
  argv : ∀ i (h : i < args.length), sg.reads i = true → s.regs.gpr (argReg i) = args[i]
  /-- the return address is readable at `[rsp]` -/
  ret : ∃ ra, s.mem.readWord (s.regs.gpr .rsp) 8 = some ra
  /-- the return address is writable, as it is in the stack that the caller's `call` pushed it
  onto -/
  retW : ∀ i, i < 8 → s.mem.writable (s.regs.gpr .rsp + UInt64.ofNat i) = true
  /-- the stack bytes do not wrap, and the return address lies below `2^47`, the top of a Linux
  process's user addresses -/
  top : sg.stack ≤ (s.regs.gpr .rsp).toNat + 8 ∧ (s.regs.gpr .rsp).toNat + 8 ≤ 2 ^ 47
  /-- the ranges `sg.low` of the region base lie below the stack bytes -/
  low : ∀ r ∈ sg.low (sg.baseOf s.regs args), r.1.toNat + r.2 + sg.stack ≤ (s.regs.gpr .rsp).toNat + 8
  /-- the owned and the stack bytes are readable and writable -/
  rw : ∀ a, sg.Owned (sg.baseOf s.regs args) args a ∨ sg.Scratch (s.regs.gpr .rsp) a →
    s.mem.readable a = true ∧ s.mem.writable a = true
  /-- the stack bytes are not owned -/
  apart : ∀ a, sg.Scratch (s.regs.gpr .rsp) a → ¬ sg.Owned (sg.baseOf s.regs args) args a
  /-- the return address is neither owned nor stack -/
  retApart : ∀ i, i < 8 → ¬ sg.Owned (sg.baseOf s.regs args) args (s.regs.gpr .rsp + UInt64.ofNat i) ∧
    ¬ sg.Scratch (s.regs.gpr .rsp) (s.regs.gpr .rsp + UInt64.ofNat i)
  running : s.world.halted = false

/-- State `s'` is the return of the call entered at `s` with argument words `args`, with outcome
`o`. -/
structure Post (sg : Sig) (args : List UInt64) (s s' : MState Regs) (o : Outcome) : Prop where
  pc : s.mem.readWord (s.regs.gpr .rsp) 8 = some s'.regs.rip
  sp : s'.regs.gpr .rsp = s.regs.gpr .rsp + 8
  saved : ∀ r ∈ savedRegs, s'.regs.gpr r = s.regs.gpr r
  len : o.rets.length = sg.rets
  rets : ∀ i (h : i < o.rets.length), s'.regs.gpr (resReg i) = o.rets[i]
  frame : Memory.Frame s.mem s'.mem
  owned : ∀ a, sg.Owned (sg.baseOf s.regs args) args a → s'.mem.bytes a = o.bytes a
  other : ∀ a, ¬ sg.Owned (sg.baseOf s.regs args) args a → ¬ sg.Scratch (s.regs.gpr .rsp) a →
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
    sg.pre oracle (sg.baseOf s.regs args) args s.mem.bytes s.world →
    let o := F oracle (sg.baseOf s.regs args) args s.mem.bytes s.world
    ∃ n s' c, msem.run oracle (s, 0) n = some (s', c) ∧
      c ≤ sg.cost oracle (sg.baseOf s.regs args) args s.mem.bytes s.world ∧
      (∀ i, i ≤ n → ∃ t, msem.run oracle (s, 0) i = some t ∧
        (s.regs.gpr .rsp + 8 - t.1.regs.gpr .rsp).toNat ≤ sg.stack) ∧
      (if o.world.halted then s'.world = o.world else Post sg args s s' o)

/-- A relation between a call's entry and what it returns: from the oracle, the region base, the
argument words, the bytes of memory and the world at entry, an outcome and a clock in ticks. -/
abbrev Answers := Oracle → UInt64 → List UInt64 → (UInt64 → UInt8) → World → Outcome → Nat → Prop

/-- The code at `m` computes what `R` answers within `cg` instructions more than the answer's clock,
in memories that satisfy `Ctx`. From every entry state that meets the signature's precondition and
every outcome and clock that `R` relates to the entry, the machine runs as `Spec` asks, with the
outcome and with the clock plus `cg` as the bound. -/
def Meets (Ctx : Memory → Prop) (sg : Sig) (m : UInt64) (R : Answers) (cg : Nat) : Prop :=
  ∀ (oracle : Oracle) (args : List UInt64) (s : MState Regs) (o : Outcome) (clk : Nat), Ctx s.mem →
    Pre sg m args s → sg.pre oracle (sg.baseOf s.regs args) args s.mem.bytes s.world →
    R oracle (sg.baseOf s.regs args) args s.mem.bytes s.world o clk →
    ∃ n s' c, msem.run oracle (s, 0) n = some (s', c) ∧ c ≤ clk + cg ∧
      (∀ i, i ≤ n → ∃ t, msem.run oracle (s, 0) i = some t ∧
        (s.regs.gpr .rsp + 8 - t.1.regs.gpr .rsp).toNat ≤ sg.stack) ∧
      (if o.world.halted then s'.world = o.world else Post sg args s s' o)

open Classical in
/-- An outcome and a clock that `R` relates to the entry, when there is one. -/
noncomputable def answerOf (R : Answers) (oracle : Oracle) (b : UInt64) (vs : List UInt64)
    (h : UInt64 → UInt8) (w : World) : Outcome × Nat :=
  if hx : ∃ p : Outcome × Nat, R oracle b vs h w p.1 p.2 then Classical.choose hx else (⟨[], h, w⟩, 0)

theorem answerOf_spec {R : Answers} {oracle : Oracle} {b : UInt64} {vs : List UInt64}
    {h : UInt64 → UInt8} {w : World} (hx : ∃ o clk, R oracle b vs h w o clk) :
    R oracle b vs h w (answerOf R oracle b vs h w).1 (answerOf R oracle b vs h w).2 := by
  have hx' : ∃ p : Outcome × Nat, R oracle b vs h w p.1 p.2 :=
    let ⟨o, c, hr⟩ := hx; ⟨(o, c), hr⟩
  simp only [answerOf, hx', ↓reduceDIte]
  exact Classical.choose_spec hx'

/-- The meaning that `R` answers. -/
noncomputable def Answers.mean (R : Answers) : Meaning :=
  fun oracle b vs h w => (answerOf R oracle b vs h w).1

/-- The bound of `cg` instructions more than the clock that `R` answers. -/
noncomputable def Answers.cost (R : Answers) (cg : Nat) : Cost :=
  fun oracle b vs h w => (answerOf R oracle b vs h w).2 + cg

/-- `R` answers every entry of a call of signature `sg` at `m` in a `Ctx` memory that meets the
signature's precondition. -/
def Answers.Total (R : Answers) (Ctx : Memory → Prop) (sg : Sig) (m : UInt64) : Prop :=
  ∀ oracle args (s : MState Regs), Ctx s.mem → Pre sg m args s →
    sg.pre oracle (sg.baseOf s.regs args) args s.mem.bytes s.world →
    ∃ o clk, R oracle (sg.baseOf s.regs args) args s.mem.bytes s.world o clk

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

/-- A meet of a contract holds in every smaller context. -/
theorem Spec.mono_ctx {Ctx Ctx' : Memory → Prop} {sg : Sig} {m : UInt64} {F : Meaning}
    (h : Spec Ctx sg m F) (hc : ∀ x, Ctx' x → Ctx x) : Spec Ctx' sg m F :=
  fun oracle args s hs hp => h oracle args s (hc _ hs) hp

/-- Programs loaded in a memory without pages both writable and executable stay loaded through
stores. -/
theorem stable_loaded (P : Asm.Prog Millipede.X64.arch) (symTab : String → Option UInt64) :
    Stable fun m => P.Loaded symTab m ∧ m.WxorX :=
  fun _ _ hF ⟨hL, hw⟩ => ⟨Sel.loaded_frame hL hw hF, hF.wxorx hw⟩

/-- A memory property survives narrowing write permission to any set of addresses. The context
of a linked image, which asks that the code be loaded and that no page be both writable and
executable, has this property, because narrowing keeps every byte and every read and execute
permission and only takes write permission away. -/
def Restricts (Ctx : Memory → Prop) : Prop := ∀ m W, Ctx m → Ctx (m.restrict W)

/-- The context of a linked image survives narrowing write permission. -/
theorem restricts_loaded (P : Asm.Prog Millipede.X64.arch) (symTab : String → Option UInt64) :
    Restricts fun m => P.Loaded symTab m ∧ m.WxorX := by
  intro m W ⟨hL, hwx⟩
  have hn := Memory.restrict_narrow m W
  refine ⟨⟨fun f hf => ?_, fun d hd => ?_⟩, Memory.restrict_wx hwx W⟩
  · intro a ha
    obtain ⟨bs, h2, h3⟩ := hL.1 f hf a ha
    exact ⟨bs, h2, hn.codeAt a bs h3⟩
  · obtain ⟨a, h1, h2, h3⟩ := hL.2 d hd
    refine ⟨a, h1, by rw [hn.read]; exact h2, fun i hi => ?_⟩
    simp only [Memory.restrict_writable, h3 i hi, Bool.false_and]

theorem Stable.and {C D : Memory → Prop} (hC : Stable C) (hD : Stable D) :
    Stable fun m => C m ∧ D m :=
  fun m m' hF ⟨h1, h2⟩ => ⟨hC m m' hF h1, hD m m' hF h2⟩

end Millipede.Comp.X64
