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
meets its imports' preconditions from every entry that meets the source precondition `SrcPre`.
`AllocCall.Statement` (SrcLock.lean) carries one such call through the passes.

Theorem map:
- `cArgWords_length_le`: C's argument words of the parameters are at most the parameters' words.
- `srcPreDom_of`: `ExportCall.Statement` and `AllocCall.Statement` give `SrcPreDom.Statement`, by
  `argsAt_exists` for a frame holding the words, which fit the six argument registers, and
  `Part.dom_of_ends` for the domain.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- An export's open call before the passes ends and meets its imports' preconditions from every
entry that meets its source precondition: under the hypotheses of `SrcPreDom.Statement`, export
`j` is the module's own exported function `fn`, and the open call of it in the view before the
passes, from the frame `abiFrame` of its C argument words followed by the region base, ends and
every call of an import that it makes meets the import's precondition. Open: it needs a simulation
of the export's Core body by its Flat and Lin code in the open semantics from such an entry, of
which one call of a hoisted function in the closed linearized table program is proved
(`MSim.linReturns`), and at each call of an import the importer's own proof that the arguments meet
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
      ∃ fn : Lin.Fn, P.passes.p[j]? = some fn ∧ P.exported j fn = true ∧ ∃ (out : Outcome) (clk : Nat),
        OReturns Millipede.X64.costModel D (P.viewPre M) I oracle (P.base + j)
          (abiFrame (cArgWords src.kinds ws ++ [base])) h w out clk ∧
        CallsMeet Millipede.X64.costModel D (P.viewPre M) I oracle
          (linEntry (P.base + j) (abiFrame (cArgWords src.kinds ws ++ [base])) h w)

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
passes keep one such call (`AllocCall.Statement`). The C argument words and the region base fit
the six argument registers, so some frame holds them in their pinned locations (`argsAt_exists`);
the passes give the open call from that frame, and `Part.dom_of_ends` turns its end into the
domain. -/
theorem srcPreDom_of (hcall : ExportCall.Statement) (halloc : AllocCall.Statement) :
    SrcPreDom.Statement := by
  intro o modOf top extras p parts P src j sg D M I hsplit hP hC hx hslot hreq hexp hsrc hD hI hlen
    hwords oracle b ws base h w hpre
  -- the open call before the passes
  obtain ⟨fn, hfn, hex, out, clk, hO, hM⟩ :=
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
  obtain ⟨clk', -, ⟨n, s, hn, -, -, -, hend⟩, hM'⟩ :=
    halloc P M I j fn D oracle _ h w out clk hC hfn hex hlen hO hM f hf
  refine Part.dom_of_ends hf hn ?_ hM'
  rcases hend with hh | ⟨fn', hst, hf', hi, -⟩
  · exact Or.inl hh
  · exact Or.inr ⟨fn', hst, hf', hi⟩

end Millipede.Comp.X64
