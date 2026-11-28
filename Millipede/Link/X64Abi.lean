module

public import Millipede.Top.Compile
public import Millipede.Target.SelRun

@[expose] public section

/-!
# The x64 calling contract of one function

A function that another module calls is entered by the System V call: the argument words are in
`rdi rsi rdx rcx r8 r9`, the return address is at `[rsp]`, `rsp + 8` is a multiple of 16, and
the region base, the address of the scratch memory the callee may use, is in `r15`. The function
returns to that address with `rsp` raised by 8, with `rbx rbp r12 r13 r14 r15` as they were, with
its result words in `rax rdx`, and with memory changed only in its scratch memory, the data it
may write and the stack below the return address.

A signature `Sig` gives the numbers a caller and the linker need: the argument and result words,
the stack bytes the call may use, the bytes of scratch memory from the region base, the data
ranges the callee may write as a function of the argument words, and a bound on the instructions
the call executes. A meaning `Meaning` is what the call computes at the level of words: from the
oracle, the region base, the argument words, the bytes of memory and the world at entry, the
result words, the bytes of memory and the world at return. `Spec Ctx sg m F` says that the code at
address `m` meets signature `sg` with meaning `F` in every memory that satisfies `Ctx`, which is how
a module states what the rest of the image must hold, such as the code of the functions it calls.

While the compiler still passes the region base as a hidden argument word after the parameters,
a signature may say so with `Base.arg`, and the contract then reads the base from that argument
register.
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

/-- The signature of a function under the contract. `data` gives the address ranges outside the
scratch memory that the callee may write, as a function of the argument words, such as the bytes
an `&mut` argument lends and the module's own statics. -/
structure Sig where
  args : Nat
  rets : Nat
  /-- the bytes below the return address that the call, its callees included, may use -/
  stack : Nat
  /-- the bytes of scratch memory from the region base that the call may use -/
  memNeed : Nat
  data : List UInt64 → List (UInt64 × Nat)
  /-- a bound on the instructions the call executes -/
  cost : Nat
  base : Base := .r15

/-- A signature fits the registers: at most six argument words and at most two result words. -/
def Sig.Fits (sg : Sig) : Prop := sg.args ≤ 6 ∧ sg.rets ≤ 2

/-- What a call computes. -/
structure Outcome where
  rets : List UInt64
  bytes : UInt64 → UInt8
  world : World

/-- The meaning of a function at the level of words: from the oracle, the region base, the
argument words, the bytes of memory and the world at entry, its outcome. -/
abbrev Meaning := Oracle → UInt64 → List UInt64 → (UInt64 → UInt8) → World → Outcome

/-- The region base of a call entered in registers `r`. -/
def Sig.baseOf (sg : Sig) (r : Regs) : UInt64 :=
  match sg.base with
  | .r15 => r.gpr .r15
  | .arg i => r.gpr (argReg i)

/-- The bytes the callee owns: its scratch memory and the data it may write. Their contents at
return are the meaning's. -/
def Sig.Owned (sg : Sig) (base : UInt64) (args : List UInt64) (a : UInt64) : Prop :=
  Memory.InRange base sg.memNeed a ∨ ∃ r ∈ sg.data args, Memory.InRange r.1 r.2 a

/-- The stack bytes below the return address at `sp` that the call may use. Their contents at
return are unspecified. -/
def Sig.Scratch (sg : Sig) (sp a : UInt64) : Prop :=
  Memory.InRange (sp - UInt64.ofNat sg.stack) sg.stack a

/-- Machine state `s` is at the entry of a call of the code at `m` with signature `sg` and
argument words `args`. -/
structure Pre (sg : Sig) (m : UInt64) (args : List UInt64) (s : MState Regs) : Prop where
  pc : s.regs.rip = m
  align : (s.regs.gpr .rsp).toNat % 16 = 8
  len : args.length = sg.args
  argv : ∀ i (h : i < args.length), s.regs.gpr (argReg i) = args[i]
  /-- the return address is readable at `[rsp]` -/
  ret : ∃ ra, s.mem.readWord (s.regs.gpr .rsp) 8 = some ra
  /-- the owned and the stack bytes are readable and writable -/
  rw : ∀ a, sg.Owned (sg.baseOf s.regs) args a ∨ sg.Scratch (s.regs.gpr .rsp) a →
    s.mem.readable a = true ∧ s.mem.writable a = true
  /-- the stack bytes are not owned -/
  apart : ∀ a, sg.Scratch (s.regs.gpr .rsp) a → ¬ sg.Owned (sg.baseOf s.regs) args a
  /-- the return address is neither owned nor stack -/
  retApart : ∀ i, i < 8 → ¬ sg.Owned (sg.baseOf s.regs) args (s.regs.gpr .rsp + UInt64.ofNat i) ∧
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
  owned : ∀ a, sg.Owned (sg.baseOf s.regs) args a → s'.mem.bytes a = o.bytes a
  other : ∀ a, ¬ sg.Owned (sg.baseOf s.regs) args a → ¬ sg.Scratch (s.regs.gpr .rsp) a →
    s'.mem.bytes a = s.mem.bytes a
  world : s'.world = o.world

/-- The x64 Linux machine as a `Sem`, whose state is the machine state and the instructions
executed. -/
abbrev msem : Sem := Asm.msem Millipede.X64.isa Millipede.X64.linux

/-- The code at `m` meets signature `sg` with meaning `F` in memories that satisfy `Ctx`. From
every entry state, the machine runs without getting stuck, with `rsp` at most `sg.stack` bytes
below its entry value, to a state within `sg.cost` instructions. That state is the return with
the meaning's outcome or, when the meaning's world has halted, a halted state with that world. -/
def Spec (Ctx : Memory → Prop) (sg : Sig) (m : UInt64) (F : Meaning) : Prop :=
  ∀ (ω : Oracle) (args : List UInt64) (s : MState Regs), Ctx s.mem → Pre sg m args s →
    let o := F ω (sg.baseOf s.regs) args s.mem.bytes s.world
    ∃ n s' c, msem.run ω (s, 0) n = some (s', c) ∧ c ≤ sg.cost ∧
      (∀ i, i < n → ∃ t, msem.run ω (s, 0) i = some t ∧
        (s.regs.gpr .rsp - t.1.regs.gpr .rsp).toNat ≤ sg.stack) ∧
      (if o.world.halted then s'.world = o.world else Post sg args s s' o)

/-- A memory property survives the stores of a call. -/
def Stable (Ctx : Memory → Prop) : Prop := ∀ m m', Memory.Frame m m' → Ctx m → Ctx m'

/-- A meet of a contract holds in every smaller context. -/
theorem Spec.mono_ctx {Ctx Ctx' : Memory → Prop} {sg : Sig} {m : UInt64} {F : Meaning}
    (h : Spec Ctx sg m F) (hc : ∀ x, Ctx' x → Ctx x) : Spec Ctx' sg m F :=
  fun ω args s hs hp => h ω args s (hc _ hs) hp

/-- Programs loaded in a memory without pages both writable and executable stay loaded through
stores. -/
theorem stable_loaded (P : Asm.Prog Millipede.X64.arch) (σ : String → Option UInt64) :
    Stable fun m => P.Loaded σ m ∧ m.WxorX :=
  fun _ _ hF ⟨hL, hw⟩ => ⟨Sel.loaded_frame hL hw hF, hF.wxorx hw⟩

theorem Stable.and {C D : Memory → Prop} (hC : Stable C) (hD : Stable D) :
    Stable fun m => C m ∧ D m :=
  fun m m' hF ⟨h1, h2⟩ => ⟨hC m m' hF h1, hD m m' hF h2⟩

end Millipede.Comp.X64
