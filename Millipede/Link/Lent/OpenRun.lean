module

public import Millipede.Link.OpenRun
public import Millipede.Link.ModuleOf
public import Millipede.Target.X64.Lent.Foot

@[expose] public section

/-!
# What the open run of a module's code entered with lent memory gives

An outside caller may enter a function of a compiled module with lent memory. The open run then
starts from `extLinL`, the entry state `extLin` with the lent blocks added. This module states
what that run gives as two statements, which `Lent/OpenDrive` proves over the relation `LentRel`
and the one-step simulation `lentStep`.

`OCallExtFootL.Statement` runs an outside caller's call along the open run to the end that `ExtEnd`
describes, from the entry state with write permission kept only on the footprint `footL`. The
run is assumed to write no byte of a range lent read-only, as the export's contract guarantees, so
the narrowed machine never faults, and every byte outside the footprint keeps its entry value.
`OCallSepL.Statement` says that every state of that open run keeps its blocks apart, which is how the machine's placement of the blocks meets the premise of the
export's contract.
-/

namespace Millipede.Comp.X64

open Millipede.X64 Sel

/-- The open run's entry for an outside caller's call of `g` from machine state `m₀` with frame
`fr`, as `extLin` gives it, with the blocks `lent` lent. -/
noncomputable abbrev extLinL (k c : Nat) (mb : Sel.Flags) (lf : RegAlloc.LiveFn) (P : Lin.Prog)
    (A : Asm.Prog arch) (symTab : String → Option UInt64) (lo N g : Nat) (oracle : Oracle)
    (m₀ : State) (fr : Flat.Frame) (lent : List Block) : Lin.State :=
  let s := extLin k c mb lf P A symTab lo N g oracle m₀ fr
  { s with blocks := { s.blocks with lent := lent } }

/-- An outside caller's call of function `g` from an
`ExtEntry` state `m₀` that lends the blocks `lent`, the ranges `sh` read-only and `wr` writable,
runs along the open run from `extLinL` to the end that `ExtEnd` describes, when the context holds
`m₀`'s memory with write permission kept only on the footprint, every state before the end
satisfies `OInv` and writes no byte of `sh`. Every byte outside the footprint then keeps its entry
value. -/
def OCallExtFootL.Statement : Prop :=
  ∀ {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
    {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn} {Ctx : Memory → Prop}
    {es : List Export} {costModel : CostModel} {Ct : Sel.Cert} {avoid : UInt64 → Bool} {g : Nat}
    {m₀ : State} {sh wr : List (UInt64 × Nat)} {lent : List Block},
    OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word m₀.mem lo (N - 1))
      (fun x => m₀.regs.gpr (keptReg x))) avoid →
    ∀ {fn : Lin.Fn}, P.funs[g]? = some fn → ∀ {v : Int}, Ct g 0 = some v → ∀ {oracle : Oracle},
    ExtEntry k c mb P A symTab lo N g m₀ → Ctx (m₀.mem.restrict (footL lo N wr)) →
    LentEntry lo N sh wr m₀.mem lent →
    ∀ {fr : Flat.Frame}, (∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x)) →
    ∀ {d : Nat} {s : Lin.State},
    (∀ n x, n < d → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) n = some x → OInv k c P es g oracle x) →
    WritesApartWhile costModel P (es.map (Export.imp k)) oracle
      (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) sh d →
    (osem costModel P (es.map (Export.imp k))).run oracle
      (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) d = some s →
    (s.world.halted = true ∨
      ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret) →
    ∃ e t, M.run oracle (m₀, 0) e = some t ∧
      (t.2 : Int) ≤ ((entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) + v + s.clock + 8 ∧
      RunAll oracle (OSp k c P es g lo N) (m₀, 0) e ∧
      ExtEnd k c mb P lo N g (word m₀.mem lo (N - 1)) (fun x => m₀.regs.gpr (keptReg x)) s t.1 ∧
      (∀ a, footL lo N wr a = false → t.1.mem.bytes a = m₀.mem.bytes a) ∧
      Sel.RunBefore (A := arch) linux oracle (OwnOr P A symTab avoid) (m₀, 0) e

/-- Every state of the open run from `extLinL` keeps its
blocks apart when every state before it satisfies `OInv` and writes no byte of a range lent
read-only, and the context holds `m₀`'s memory with write permission kept only on the footprint.
When the state also satisfies `OInv` and calls an import in a running world, its blocks stay apart
after the push of any block within the import's stack. -/
def OCallSepL.Statement : Prop :=
  ∀ {k c : Nat} {mb : Sel.Flags} {P : Lin.Prog} {A : Asm.Prog arch}
    {symTab : String → Option UInt64} {lo N : Nat} {lf : RegAlloc.LiveFn} {Ctx : Memory → Prop}
    {es : List Export} {costModel : CostModel} {Ct : Sel.Cert} {avoid : UInt64 → Bool} {g : Nat}
    {m₀ : State} {sh wr : List (UInt64 × Nat)} {lent : List Block},
    OpenHyp k c mb P A symTab lo N lf Ctx es costModel Ct (.ext g (word m₀.mem lo (N - 1))
      (fun x => m₀.regs.gpr (keptReg x))) avoid →
    ∀ {fn : Lin.Fn}, P.funs[g]? = some fn → ∀ {v : Int}, Ct g 0 = some v → ∀ {oracle : Oracle},
    ExtEntry k c mb P A symTab lo N g m₀ → Ctx (m₀.mem.restrict (footL lo N wr)) →
    LentEntry lo N sh wr m₀.mem lent →
    ∀ {fr : Flat.Frame}, (∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true →
      x < k + c ∧ fr x = m₀.regs.gpr (loc k x)) →
    ∀ {n : Nat} {s : Lin.State},
    (∀ n' x, n' < n → (osem costModel P (es.map (Export.imp k))).run oracle
      (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) n' = some x → OInv k c P es g oracle x) →
    WritesApartWhile costModel P (es.map (Export.imp k)) oracle
      (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) sh n →
    (osem costModel P (es.map (Export.imp k))).run oracle
      (extLinL k c mb lf P A symTab lo N g oracle m₀ fr lent) n = some s →
    s.blocks.Sep ∧ (odepth (frameModel.words k c) P (es.map (Export.imp k)) s ≤ openBound k c P es g →
      s.world.halted = false → ∀ im args d, impAt P (es.map (Export.imp k)) s = some (im, args, d) →
      ∀ dr, dr ≤ im.stack → (s.blocks.push dr).Sep)

end Millipede.Comp.X64
