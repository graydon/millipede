module

public import Millipede.Link.CCall
public import Millipede.Link.X64Link

@[expose] public section

/-!
# What the system linker does, and soundness with C calls

A program that calls C functions is written as a relocatable object, which the system linker links
with the C code into an executable. Millipede does not model that executable, so what the system
linker and the loader do with the object is an assumption, `SysLink`. `CSoundFrom` is what it
means for a process started from such an object to run as its source program, with each C call
one event whose cost is the cost the C function declares. `init16_of_start` reads the backend's
starting state off the loader's start, with a stack region that ends at a multiple of 16.
-/

namespace Millipede.Comp.X64

/-- What the system linker and the loader do with an object file that holds the assembly of the
selected program `A`, with entry symbol `entry` and stack size `stack`, when they start a process in
the machine state `s₀`. This is proof-only evidence and a trusted assumption, because Millipede does
not model the executable that the system linker writes. The symbol assignment `symTab` is where the
system linker placed each of `A`'s symbols and each C function, and `Ctx` holds of every memory the
process can reach. -/
structure SysLink (A : Asm.Prog Millipede.X64.arch) (entry : String) (stack : Nat)
    (symTab : String → Option UInt64) (Ctx : Memory → Prop)
    (s₀ : MState Millipede.X64.Regs) : Prop where
  /-- the stores of the process keep the memories `Ctx` describes -/
  stable : Stable Ctx
  /-- every memory of `Ctx` holds `A`'s code and data, relocated to the addresses of `symTab`, and
  has no page both writable and executable -/
  loaded : ∀ m, Ctx m → A.Loaded symTab m ∧ m.WxorX
  /-- the starting memory is one of `Ctx` -/
  init : Ctx s₀.mem
  /-- the process starts at `entry` with a zeroed stack of `stack` bytes and the world's start -/
  start : Start ⟨A, [], []⟩ symTab entry stack s₀

/-- From the start state `s₀`, the machine runs as program `p`, whose compiled Lin program is
`P'`, with each C call of `P'` one event. For every oracle of the machine there is a source oracle
under which the machine never gets stuck, its trace collapses onto the source's events with each C
call's own system calls folded into the call's event, its stack stays within the source's bound,
and each reactor step runs within the source's cost plus the declared cost of its C calls. -/
def CSoundFrom (p : Program) (P' : Lin.Prog) (s₀ : MState Millipede.X64.Regs) : Prop :=
  ∀ oracle : Oracle,
    let m := Machine.run x64Linux s₀ oracle
    let cSyms := (cFns p.cExts P').map CFn.sym
    let costModel := { x64Linux.costModel with sys := x64Linux.costModel.sys.withC p.cExts }
    ∃ oracle' : Oracle,
      m.NeverStuck ∧ CTraceEq cSyms m.trace (p.events oracle') ∧
      m.StackWithin (p.stackOwn x64Linux.frameModel) ∧
      ∃ marks : Nat → Nat, marks 0 = 0 ∧ ∀ k, marks k ≤ marks (k + 1) ∧
        CCollapse cSyms (m.trace (marks (k + 1))) (p.events oracle' k) ∧
        m.instrs (marks (k + 1)) - m.instrs (marks k) ≤
          p.stepCost k oracle' x64Linux.costModel +
            (costModel.sys.trace (p.events oracle' k) -
              costModel.sys.trace (eventsBefore p oracle' k))

/-- The loader's start of a selected program `A` of `P` is an `Init` state whose stack region ends
at a multiple of 16, when the entry symbol names `A`'s function of `P`'s entry, the stack holds
`P`'s bound and the names of `A`'s functions of `P` are distinct. The stack region ends at Linux's
stack top, which is a multiple of 16. -/
theorem init16_of_start {k c : Nat} {P : Lin.Prog} {A : Asm.Prog Millipede.X64.arch}
    {symTab : String → Option UInt64} {entry : String} {sz : Nat} {s₀ : MState Millipede.X64.Regs}
    (hld : A.Loaded symTab s₀.mem ∧ s₀.mem.WxorX) (hen : ∃ f, A.funs[P.main]? = some f ∧ f.name = entry)
    (hsz : P.stackBytes (Millipede.X64.frameModel.words k c) ≤ sz)
    (hnd : ((A.funs.take P.funs.length).map (·.name)).Nodup)
    (hS : Start ⟨A, [], []⟩ symTab entry sz s₀) :
    ∃ lo N, Millipede.X64.Init k c P A symTab lo N s₀ ∧ (lo + 8 * N) % 16 = 0 := by
  obtain ⟨lo, N, hI⟩ := init_of_start (k := k) (c := c) hld hen hsz hnd hS
  refine ⟨lo, N, hI, ?_⟩
  have h1 : (Sel.wa lo N).toNat = lo + 8 * N := by
    have := hI.region.top; simp only [Sel.wa, UInt64.toNat_ofNat']; omega
  have h2 : Sel.wa lo N = Millipede.X64.linux.stackTop := by
    obtain ⟨a, -, hr⟩ := hS.regs
    rw [← hI.sp, hr]; rfl
  rw [h2] at h1; rw [← h1]; rfl

end Millipede.Comp.X64
