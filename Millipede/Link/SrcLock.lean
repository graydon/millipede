module

public import Millipede.Link.LinkShape
public import Millipede.Link.SrcStub

@[expose] public section

/-!
# One call of an export through the passes after linearization

A module runs its linearized functions through the passes that end in register allocation, and its
contract is stated on the allocated view `Part.viewM`, where an export starts in a frame that holds
its argument words in their pinned locations (`ArgsAt`). The source proof runs the export in the
view before the passes, where the export starts in the frame `abiFrame` of the same words. The
passes are proved sound for the whole program from its initial state, by the allocator's `Lock`,
and this module states the claim that one open call of an export is kept by them.

`AllocCall.Statement` is that claim, which is open: no relation of the passes exists between the
entry states of one call, because each pass's relation is proved only for states that the whole
program reaches from its initial state.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- A compiled module's view before the passes, with a data region of `m` bytes: its linearized
functions after the imports' stubs, which have the frames of the imports before allocation. This
is data. -/
def Part.viewPre (P : Part) (m : Nat) : Lin.Prog :=
  { Mod.view P.base (Mod.stubAt (P.out.imports.toArray[·]?) (·.frame0)) P.s.lin with mem := m }

/-- The passes keep one open call of an export: when the open call of export `j` of a compiled
module, in the view before the passes, ends from the frame `abiFrame vs` of its argument words `vs`
and every call of an import it makes meets the import's precondition, then from every frame that
holds `vs` in their pinned locations the open call in the allocated view ends with the same
returned words, memory and world, no later, and every call of an import it makes meets the
import's precondition too. Open: it needs a per-call version of each pass's simulation. -/
def AllocCall.Statement : Prop :=
  ∀ (P : Part) (M : Nat) (I : List Imp) (j : Nat) (fn : Lin.Fn) (D : UInt64) (oracle : Oracle)
    (vs : List UInt64) (h : Heap) (w : World) (o : Outcome) (clk : Nat),
    P.Compiled → P.passes.p[j]? = some fn → P.exported j fn = true → I.length = P.base →
    OReturns Millipede.X64.costModel D (P.viewPre M) I oracle (P.base + j) (abiFrame vs) h w o clk →
    CallsMeet Millipede.X64.costModel D (P.viewPre M) I oracle (linEntry (P.base + j) (abiFrame vs) h w) →
    ∀ f : Frame, ArgsAt P.k vs f →
      ∃ clk', clk' ≤ clk ∧ OReturns Millipede.X64.costModel D (P.viewM M) I oracle (P.base + j) f h w o clk' ∧
        CallsMeet Millipede.X64.costModel D (P.viewM M) I oracle (linEntry (P.base + j) f h w)

end Millipede.Comp.X64
