module

public import Millipede.Link.SrcDom
public import Millipede.Link.SrcLin

@[expose] public section

/-!
# An export's open call from an open Flat run of its body

The open call of an export in a module's view before the passes ends and meets its imports'
preconditions when an open Flat run of the export's body does. The open Flat run (`onextN`) runs a
call of an import in one step by the import's meaning, as the open Lin semantics does, and the
lift `Lin.call_oreturns` and `Lin.call_callsMeet` carries such a run to the Lin call of the
function that holds the body. `OpenLower.Statement` is the open claim that this Flat run exists
for every entry that meets the source precondition, and `exportRun_of` derives
`ExportRun.Statement` (SrcDom.lean) from it.

Theorem map:
- `Part.passesFn`: an export of a compiled module has a function after the passes, from
  `Mod.expsOf_get`.
- `exportRun_of`: `OpenLower.Statement` gives `ExportRun.Statement`, by `Lin.call_oreturns` for the
  end of the call and `Lin.call_callsMeet` for its calls of imports.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The open Flat run from `s₀` reaches, after `n` steps, the end of a call whose pending return
writes the operands `ops` into frame `saved` at slot `d`, with the data region of `mem` bytes at
`D`. This is proof-only evidence. -/
structure OpenEndsAt (costModel : CostModel) (D : UInt64) (mem : Nat) (imps : String → Option Imp)
    (oracle : Oracle) (s₀ : Flat.State) (ops : List Operand) (d : Nat) (saved : Frame) (n : Nat) :
    Prop where
  /-- every state before the end makes its memory access, if any, inside the data region -/
  inData : ∀ m, m < n → Lin.MemIn D mem (onextN costModel D imps oracle m s₀)
  /-- the run has halted, or it has finished the body with only the pending return left -/
  ends : (onextN costModel D imps oracle n s₀).world.halted = true ∨
    ((onextN costModel D imps oracle n s₀).cur = .skip ∧
      (onextN costModel D imps oracle n s₀).kont = [.ret ops d saved])
  /-- every call of an import before the end, in a running world, meets the import's precondition -/
  callsMeet : ∀ i (im : Imp) (args : List Operand) (d' : Nat), i < n →
    (onextN costModel D imps oracle i s₀).world.halted = false →
    impCall imps (onextN costModel D imps oracle i s₀) = some (im, args, d') →
    im.pre oracle D (args.map (Operand.eval (onextN costModel D imps oracle i s₀).frame))
      (onextN costModel D imps oracle i s₀).mem (onextN costModel D imps oracle i s₀).world

/-- Every export of a compiled module has a function after the passes at its own number, read from
the signature that the compile records for it (`Mod.expsOf_get`). -/
theorem Part.passesFn {P : Part} (hC : P.Compiled) {j : Nat} {sg : Mod.Sig}
    (hexp : P.out.exports[j]? = some sg) : ∃ fn : Lin.Fn, P.passes.p[j]? = some fn := by
  rw [hC.run.exports] at hexp
  obtain ⟨-, -, fp, -, -, hfp, -⟩ := Mod.expsOf_get hexp
  exact ⟨fp, hfp⟩

/-- The open lowering of an export: under the hypotheses of `ExportRun.Statement`, from every entry
that meets the source precondition, the export's function after the passes is exported, and the
module's view before the passes holds the export's Flat
body `body` compiled as function `P.base + j`, it has a self-jump, its calls of imports call the
imports of a name map `imps` (`Lin.ImpsMatch`) that agrees with `impsBefore`, and the open Flat run
of `body` from the frame `abiFrame` of the C argument words and the region base ends inside the
data region with every call of an import meeting the import's precondition (`OpenEndsAt`).
Open: the compile facts about the view do not follow from the compile with today's definitions.
`P.exported j fn` asks that the function returns at most two words and has a cost certificate entry,
which the compile does not give every export. `Lin.EntryCode` asks `Lin.Compiled`, whose `Agrees`
matches every function that hoisting adds for the body's callees, imports included, with the view's
function of the same number. The view renumbers the module's functions by the split and holds a stub
for each import, whose code is not the import's linearized body, so `Agrees` needs a variant that
skips the imports and follows the split's renumbering, as `Lin.ImpsMatch` does for the call targets.
The run itself needs the lowering's
simulation over the open Flat semantics. The simulation `MSim` and its case lemmas are stated over
the closed run `nextN` with the clock advanced by exactly the Core step count, while an open import
call advances the clock by the import's cost and leaves other scratch bytes, so the run needs a
variant of `MSim` without the exact clock, proved over `onextN`, whose call case for an import uses
`ImpSrc.exec_post`. That call case also needs the importer's proof that the call's arguments meet
the callee's `SrcPre` (B4), from which `ImpSrc.exec_post` gives the import's precondition. -/
def OpenLower.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (p : Program)
    (parts : List Part) (P : Part) (src : ExportSrc) (j : Nat) (sg : Mod.Sig) (D : UInt64) (M : Nat)
    (I : List Imp),
    Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts) → P ∈ parts → P.Compiled →
    extras.get? src.fn.name = some src.fn → extras.Coh → src.SlotWords → src.ReqSafe →
    P.out.exports[j]? = some sg → sg.name = src.fn.name →
    D.toNat + M < 2 ^ 64 → ImpsFromSrc D M I → ImpsReadSig P.out.imports I → I.length = P.base →
    src.words ≤ 5 →
    ∀ oracle (ws : List UInt64) (base : UInt64) h w, SrcPre src D M (base.toNat, sg.memNeed) ws h →
      ∀ fn : Lin.Fn, P.passes.p[j]? = some fn → P.exported j fn = true ∧
      ∃ (lfn : Lin.Fn) (body : Stmt) (imps : String → Option Imp) (jf jpc d : Nat) (saved : Frame),
        Lin.EntryCode (P.viewPre M) (P.base + j) lfn body ∧
        Lin.CodeAt (P.viewPre M) jf jpc [.jmp jpc] ∧
        Lin.ImpsMatch (P.viewPre M) imps (impsBefore P.passes.maps I) ∧
        ∃ n, OpenEndsAt Millipede.X64.costModel D (P.viewPre M).mem imps oracle
          (Lin.callState body lfn.ret d saved (abiFrame (cArgWords src.kinds ws ++ [base])) h w)
          lfn.ret d saved n

/-- The open lowering of an export gives its open call before the passes: the open Flat run of its
body that `OpenLower.Statement` provides lifts to the open Lin call of the function that holds the
body, which ends (`Lin.call_oreturns`) and whose calls of imports meet their preconditions
(`Lin.call_callsMeet`). -/
theorem exportRun_of (hlow : OpenLower.Statement) : ExportRun.Statement := by
  intro o modOf top extras p parts P src j sg D M I hsplit hP hC hx hcoh hslot hreq hexp hsrc hD hI
    hread hlen hwords oracle ws base h w hpre
  -- the export's function after the passes, which the recorded signature names
  obtain ⟨fn, hfn⟩ := Part.passesFn hC hexp
  obtain ⟨hex, lfn, body, imps, jf, jpc, d, saved, E, hJ, hM, n, hrun⟩ :=
    hlow o modOf top extras p parts P src j sg D M I hsplit hP hC hx hcoh hslot hreq hexp hsrc hD hI
      hread hlen hwords oracle ws base h w hpre fn hfn
  exact ⟨fn, hfn, hex, _, _,
    Lin.call_oreturns hM E hJ d saved _ h w n hrun.inData hrun.ends,
    Lin.call_callsMeet hM E hJ d saved _ h w n hrun.inData hrun.ends hrun.callsMeet⟩

end Millipede.Comp.X64
