module

public import Millipede.Link.SrcLock
public import Millipede.Link.LinkCalls

@[expose] public section

/-!
# The source precondition gives an export's domain, from two open claims

An export's domain `Part.Dom` asks that the open call of the export in the module's allocated view
ends from a frame holding its argument words in their pinned locations, and that every call of an
import it makes meets the import's precondition. This module splits that goal at the passes that
end in register allocation. Before the passes the export starts in the frame `abiFrame` of its C
argument words, and `ExportCall.Statement` is the open claim that the open call there ends and
meets its imports' preconditions from every entry that meets the source precondition `SrcPre`,
with imports from which allocation moves the arguments to give the module's imports.
`Part.allocCall` (SrcLock.lean) carries one such call through the passes when every pair of the
export's entry map pins one of its argument words, and `AllocEntry.Statement` is the open claim
that it does.

Theorem map:
- `cArgWords_length_le`: C's argument words of the parameters are at most the parameters' words.
- `srcPreDom_of`: `ExportCall.Statement` and `AllocEntry.Statement` give `SrcPreDom.Statement`, by
  `argsAt_exists` for a frame holding the words, which fit the six argument registers,
  `Part.allocCall` for the passes and `Part.dom_of_ends` for the domain.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- An export's open call before the passes ends and meets its imports' preconditions from every
entry that meets its source precondition: under the hypotheses of `SrcPreDom.Statement`, export
`j` is the module's own exported function `fn`, and some imports of the view before the passes,
from which allocation moves the import arguments to give the imports `I` of the allocated view,
make the open call of `fn` in that view end from the frame `abiFrame` of its C argument words
followed by the region base, with every call of an import meeting the import's precondition.
Open: it needs a simulation of the export's Core body by its Flat and Lin code in the open
semantics from such an entry, of which one call of a hoisted function in the closed linearized
table program is proved (`MSim.linReturns`), the imports before allocation that the allocated
imports move from, and at each call of an import the importer's own proof that the arguments meet
the callee's `SrcPre`, from which `ImpsFromSrc` gives the import's precondition. -/
def ExportCall.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (p : Program)
    (parts : List Part) (P : Part) (src : ExportSrc) (j : Nat) (sg : Mod.Sig) (D : UInt64) (M : Nat)
    (I : List Imp),
    Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts) → P ∈ parts → P.Compiled →
    extras.get? src.fn.name = some src.fn → src.SlotWords → src.ReqSafe →
    P.out.exports[j]? = some sg → sg.source = src.fn.name →
    D.toNat + M < 2 ^ 64 → ImpsFromSrc D M I → I.length = P.base → src.words ≤ 5 →
    ∀ oracle (ws : List UInt64) (base : UInt64) h w, SrcPre src D M (base.toNat, sg.memNeed) ws h →
      ∃ fn : Lin.Fn, P.passes.p[j]? = some fn ∧ P.exported j fn = true ∧
      ∃ Ipre : List Imp, Ipre.length = P.base ∧ Alloc.ImpsMoved (P.viewPre M) P.passes.maps Ipre I ∧
      ∃ (out : Outcome) (clk : Nat),
        OReturns Millipede.X64.costModel D (P.viewPre M) Ipre oracle (P.base + j)
          (abiFrame (cArgWords src.kinds ws ++ [base])) h w out clk ∧
        CallsMeet Millipede.X64.costModel D (P.viewPre M) Ipre oracle
          (linEntry (P.base + j) (abiFrame (cArgWords src.kinds ws ++ [base])) h w)

/-- Every pair of the allocation's entry map of an export pins one of its C argument words: under
the hypotheses of `SrcPreDom.Statement` on the module and the export, and for C argument words
`ws` that meet `SrcPre`, every pair of the map at the entry of the export's own function is an
`EntryPin` of `cArgWords` of `ws` and the region base after them. Open: the module check
`Mod.cCallable` asks it only of the pairs whose location is live at the entry, and it asks it only
of the exports that get a C stub. -/
def AllocEntry.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (p : Program)
    (parts : List Part) (P : Part) (src : ExportSrc) (j : Nat) (sg : Mod.Sig),
    Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts) → P ∈ parts → P.Compiled →
    extras.get? src.fn.name = some src.fn → src.SlotWords →
    P.out.exports[j]? = some sg → sg.source = src.fn.name →
    ∀ (D : UInt64) (M : Nat) (ws : List UInt64) (base : UInt64) h,
      SrcPre src D M (base.toNat, sg.memNeed) ws h →
      ∀ pr ∈ RegAlloc.mapOf P.passes.maps (P.base + j) 0, EntryPin P.k (cArgWords src.kinds ws).length pr

/-- C's argument words of parameters of kinds `ks` are at most as many as the parameters' words. -/
theorem cArgWords_length_le : ∀ (ks : List ParamKind) (ws : List UInt64),
    (cArgWords ks ws).length ≤ (ks.map ParamKind.words).sum
  | [], _ => by simp [cArgWords]
  | k :: ks, ws => by
    have := cArgWords_length_le ks (ws.drop k.words)
    simp only [cArgWords, List.length_append, List.length_take, List.map_cons, List.sum_cons]
    omega

/-- The source precondition of an export gives its domain, when its open call before the passes
ends and meets its imports' preconditions from such an entry (`ExportCall.Statement`) and the
allocation's entry map of the export pins its C argument words (`AllocEntry.Statement`). The C
argument words and the region base fit the six argument registers, so some frame holds them in
their pinned locations (`argsAt_exists`). The passes carry the open call to that frame
(`Part.allocCall`), and `Part.dom_of_ends` turns its end into the domain. -/
theorem srcPreDom_of (hcall : ExportCall.Statement) (hentry : AllocEntry.Statement) :
    SrcPreDom.Statement := by
  intro o modOf top extras p parts P src j sg D M I hsplit hP hC hx hslot hreq hexp hsrc hD hI hlen
    hwords oracle b ws base h w hpre
  -- the open call before the passes
  obtain ⟨fn, hfn, -, Ipre, hlenPre, hmoved, out, clk, hO, hM⟩ :=
    hcall o modOf top extras p parts P src j sg D M I hsplit hP hC hx hslot hreq hexp hsrc hD hI hlen
      hwords oracle ws base h w hpre
  -- a frame that holds the words in their pinned locations
  have hl : (cArgWords src.kinds ws ++ [base]).length ≤ 6 := by
    have := cArgWords_length_le src.kinds ws
    simp only [List.length_append, List.length_singleton]
    unfold ExportSrc.words at hwords
    omega
  obtain ⟨f, hf⟩ := argsAt_exists P.k _ hl
  -- the passes keep the call, and its end is the domain
  have hpin := hentry o modOf top extras p parts P src j sg hsplit hP hC hx hslot hexp hsrc D M ws base h hpre
  obtain ⟨clk', -, ⟨n, s, hn, -, -, -, hend⟩, hM'⟩ :=
    Part.allocCall (I' := I) hC hfn hlenPre hmoved (by simp)
      (by simpa using hpin) hO hM f hf
  refine Part.dom_of_ends hf hn ?_ hM'
  rcases hend with hh | ⟨fn', hst, hf', hi, -⟩
  · exact Or.inl hh
  · exact Or.inr ⟨fn', hst, hf', hi⟩

end Millipede.Comp.X64
