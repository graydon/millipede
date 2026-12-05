module

public import Millipede.Link.OpenLin
public import Millipede.Object.ModuleSplit
public import Millipede.Object.ModuleLink
public import Millipede.Object.PruneSel
public import Millipede.Top.Compile
public import Millipede.Target.X64.AbiFoot

@[expose] public section

/-!
# The vocabulary of linked x64 modules

A module is a selected assembly program together with the functions it imports and the functions
it exports, each named and given a signature and a meaning. `Holds` says that a function meets its
contract at the address the symbol assignment gives it, and `EntrySound` says that the entry module,
whose imports hold, runs the source reactor from the loader's `Start`. `loaded_sub` and
`restricts_loaded` give the properties of the context of a linked image that the link proofs use.
-/

namespace Millipede.Comp.X64

open Millipede.X64 (Reg Regs)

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

/-- A function a module imports or exports: its symbol, signature and meaning, and the part of its
bound that a caller's budget pays instead of the caller's clock. -/
structure Export where
  name : String
  sig : Sig
  mean : Meaning
  /-- the instructions of the bound beyond the callee's own clock: a compiled function's entry
  sequence, its save stores, the potential its entry certifies and the moves of its returned
  words, which the potential that the callee's signature records pays in its caller's budget -/
  over : Nat := 0

/-- A module: its selected code, its imports and its exports. -/
structure Module where
  asm : Asm.Prog Millipede.X64.arch
  imps : List Export
  exps : List Export

/-- Function `e` meets its contract in memories that satisfy `Ctx` at the address that `symTab`
gives its symbol, when it gives one. A link that leaves a function out gives its symbol no
address, so the function holds there vacuously and no code calls it. -/
def Holds (symTab : String → Option UInt64) (Ctx : Memory → Prop) (e : Export) : Prop :=
  ∀ a, symTab e.name = some a → Spec Ctx e.sig a e.mean

/-- A program is loaded wherever `P` is when each of its functions whose symbol `symTab` assigns is
a function of `P` and its data are among those of `P`. A function whose symbol has no address
needs no code. -/
theorem loaded_sub {A : Asm.Arch} {P Q : Asm.Prog A} {symTab : String → Option UInt64} {m : Memory}
    (h : P.Loaded symTab m) (hf : ∀ f ∈ Q.funs, ∀ a, symTab f.name = some a → f ∈ P.funs)
    (hd : ∀ d ∈ Q.data, d ∈ P.data) : Q.Loaded symTab m :=
  ⟨fun f hq a ha => h.1 f (hf f hq a ha) a ha, fun d hq => h.2 d (hd d hq)⟩

/-- The loader's start for the entry module `E` with entry symbol `entry` and a stack of `stack`
bytes: the world is empty, the registers are Linux's at entry, the stack region of words below
the stack top is mapped and zero, and `E`'s zero-initialised regions are in place below it. -/
structure Start (E : Module) (symTab : String → Option UInt64) (entry : String) (stack : Nat)
    (s₀ : MState Regs) : Prop where
  world : s₀.world = World.init
  regs : ∃ a, symTab entry = some a ∧
    s₀.regs = Millipede.X64.linux.entryRegs a Millipede.X64.linux.stackTop
  region : ∃ lo N, Sel.Region s₀.mem lo N ∧ (∀ k, k < N → Sel.word s₀.mem lo k = 0) ∧
    Sel.wa lo N = Millipede.X64.linux.stackTop ∧ stack ≤ 8 * N ∧
    ∀ b ∈ E.asm.bss, ∀ D, symTab b.1 = some D → D.toNat + b.2 ≤ lo
  bss : E.asm.BssAt symTab s₀.mem
  /-- two functions of `E` with different names and code of positive size lie at different
  addresses -/
  distinct : ∀ f ∈ E.asm.funs, ∀ g ∈ E.asm.funs, f.name ≠ g.name →
    0 < Asm.seqSize Millipede.X64.arch f.code → 0 < Asm.seqSize Millipede.X64.arch g.code →
    ∀ a b, symTab f.name = some a → symTab g.name = some b → a ≠ b

/-- The entry module `E` runs program `p`: under every symbol assignment and every context that keeps
its code loaded, if its imports meet their contracts, then from every start the machine never gets
stuck, produces the source's events, keeps its stack within the source's bound and runs each reactor
step within the source's bound. -/
def EntrySound (p : Program) (E : Module) (entry : String) (stack : Nat) : Prop :=
  ∀ (symTab : String → Option UInt64) (Ctx : Memory → Prop), Stable Ctx →
    (∀ m, Ctx m → E.asm.Loaded symTab m ∧ m.WxorX) → (∀ e ∈ E.imps, Holds symTab Ctx e) →
    ∀ s₀ : MState Regs, Ctx s₀.mem → Start E symTab entry stack s₀ → ∀ oracle : Oracle,
      let m := Machine.run x64Linux s₀ oracle
      m.NeverStuck ∧ TraceEq m.trace (p.events oracle) ∧ m.StackWithin (p.stackOwn x64Linux.frameModel) ∧
        m.StepsWithin (p.events oracle) (fun k => p.stepCost k oracle x64Linux.costModel)

/-- The symbol assignment of the link of `objs` with entry `entry` and stack `sz`. -/
abbrev linkSyms (objs : List Obj) (entry : String) (sz : Nat) : String → Option UInt64 :=
  Link.defAddr (Link.layout (Link.Config.x64Linux entry sz) objs) objs

/-! ## The contract of each function of a selected program -/

/-- Frame `f` holds argument word `j` of `vs` in location `k + L[j]`, where `L` lists the
caller-saved locations of the argument registers, as the allocator pins parameters under the
standard convention. -/
def ArgsAt (k : Nat) (vs : List UInt64) (f : Flat.Frame) : Prop :=
  ∀ j (h : j < vs.length), f (k + Compile.x64Args.getD j 0) = vs[j]

/-- The start of a run from heap `h` whose stack oracle is `so` and whose root block is `root`. -/
def rootStart (h : Flat.Heap) (so : StackOracle) (root : Millipede.Block) : Millipede.Start := ⟨so, h, root⟩

end Millipede.Comp.X64
