module

public import Millipede.Link.SrcDom
public import Millipede.Link.SrcLin
public import Millipede.Link.OpenRenum

@[expose] public section

/-!
# An export's open call from an open Flat run of its body

The open call of an export in a module's view before the passes ends and meets its imports'
preconditions when an open Flat run of the export's body does. The open Flat run (`onextN`) runs a
call of an import in one step by the import's meaning, as the open Lin semantics does. The body is
compiled into a Lin program `Q` numbered as the whole program's table, which the view renumbers
into (`OpenRenum`, OpenRenum.lean), and the lift `Lin.call_oreturns` and `Lin.call_callsMeet`
carries the Flat run to the Lin call in `Q` of the function that holds the body.
`OpenLower.Statement` is the open claim that `Q` and this Flat run exist for every entry that meets
the source precondition, and `exportRun_of` derives `ExportRun.Statement` (SrcDom.lean) from it.

Theorem map:
- `Part.passesFn`: an export of a compiled module has a function after the passes, from
  `Mod.expsOf_get`.
- `Part.exported_of`: an export that passes its stub's check `Mod.cCallable` is exported, from the
  name, potential and result count that `expsOf_name_pot` and `Mod.expsOf_get` read off its
  signature.
- `exportRun_of`: `OpenLower.Statement` gives `ExportRun.Statement`, by `Lin.call_oreturns` for the
  end of the call in `Q` and `Lin.call_callsMeet` for its calls of imports, carried to the view by
  `OpenRenum.oreturns` and `OpenRenum.callsMeet`.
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

/-- The signature that a module compile records for its own function `j` carries the function's
name and the potential that the certificate gives its entry. -/
theorem expsOf_name_pot {base : Nat} {own : List Lin.Fn} {mems : List Nat} {ps : Mod.Passes}
    {N : Sel.Cert} {j : Nat} {sg : Mod.Sig} (h : (Mod.expsOf base own mems ps N)[j]? = some sg) :
    ∃ fo, own[j]? = some fo ∧ sg.name = fo.name ∧ sg.pot = (N (base + j) 0).map (Mod.sigPot sg.rets) := by
  simp only [Mod.expsOf, List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at h
  cases h1 : own[j]? <;> cases h2 : ps.q[j]? <;> cases h3 : ps.p[j]? <;>
    simp [List.zip, List.getElem?_zipWith, h1, h2, h3] at h
  subst h
  exact ⟨_, rfl, rfl, by rw [Nat.add_comm]⟩

/-- An export of a compiled module that C may call through an entry stub is exported: the stub's
check `Mod.cCallable` asks that its signature names another function than the entry function, has
a potential and records at most two result words, and the compile records the function's own name,
its certificate's potential and its result count in that signature. The entry function, which
comes last in the module that holds it, is named `entrySym`. -/
theorem Part.exported_of {P : Part} (hC : P.Compiled) {j q : Nat} {wordsOnly : Bool} {sg : Mod.Sig}
    {fn : Lin.Fn} (hexp : P.out.exports[j]? = some sg) (hstub : Mod.cCallable P.k q wordsOnly sg = true)
    (hfn : P.passes.p[j]? = some fn) : P.exported j fn = true := by
  have hsg := hexp
  rw [hC.run.exports] at hsg
  obtain ⟨-, -, fp, -, -, hfp, -, -, hrets, -, -⟩ := Mod.expsOf_get hsg
  obtain ⟨fo, hfo, hname, hpot⟩ := expsOf_name_pot hsg
  rw [hfn] at hfp; cases hfp
  simp only [Mod.cCallable, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at hstub
  obtain ⟨⟨⟨⟨⟨⟨hne, hcert⟩, -⟩, hle⟩, -⟩, -⟩, -⟩ := hstub
  have L := hC.facts.lengths
  simp only [Part.exported, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · -- the last function of a module that holds the entry is the entry function
    by_cases htop : P.s.top.isSome = true
    · refine Or.inr fun hj => hne ?_
      obtain ⟨⟨mn, fr, form⟩, ht⟩ := Option.isSome_iff_exists.1 htop
      have hl : P.s.lin.length = P.s.fns.length + 1 := by simp [Mod.Src.lin, ht]
      have hj' : j = P.s.fns.length := by omega
      subst hj'
      rw [hname]
      simp [Mod.Src.lin, ht] at hfo
      first | (rw [← hfo]; rfl) | (subst hfo; rfl) | simp_all [Mod.Src.lin]
    · exact Or.inl (by simpa using htop)
  · rw [hpot] at hcert
    simpa [Sel.Cert] using hcert

/-- The open lowering of an export: under the hypotheses of `ExportRun.Statement`, the module's
view before the passes renumbers into a Lin program `Q` with imports `J` (`OpenRenum`) that keeps
the export's function, and `Q` holds the export's Flat body `body` compiled at the export's new
number (`Lin.EntryCode`) and a self-jump, its calls of imports call the imports of a name map `imps`
(`Lin.ImpsMatch`), and the open Flat run of `body` from the frame `abiFrame` of the C argument words
and the region base ends inside the data region with every call of an import meeting the import's
precondition (`OpenEndsAt`).
The facts about `Q` stand for a compile fact that is not proved. `Q` is the whole program's table
linearized, where the lowering's facts about the body hold and whose imports are real functions,
plus a self-jump, which a module without the entry function lacks. That the view renumbers into `Q`
asks to follow the module's functions through private copies and the split's numbering.
`Lin.ImpsMatch` asks that every compiled call in `Q` of a callee name calls an import exactly when
that name's import map says so, but `Lin.Compiled` matches functions by code and not by name, and a
callee name can stand for several functions that hoisting tells apart. The run itself needs the
lowering's simulation over the open Flat semantics. The simulation `MSim` and its case lemmas are
stated over the closed run `nextN` with the clock advanced by exactly the Core step count, while an
open import call advances the clock by the import's cost and leaves other scratch bytes, so the run
needs a variant of `MSim` without the exact clock, proved over `onextN`, whose call case for an
import uses `ImpSrc.exec_post`. That call case also needs the importer's proof that the call's
arguments meet the callee's `SrcPre` (B4), from which `ImpSrc.exec_post` gives the import's
precondition. -/
def OpenLower.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (p : Program)
    (parts : List Part) (P : Part) (src : ExportSrc) (j : Nat) (sg : Mod.Sig) (D : UInt64) (M : Nat)
    (I : List Imp),
    Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts) → P ∈ parts → P.Compiled →
    extras.get? src.fn.name = some src.fn → extras.Coh → src.SlotWords → src.ReqSafe →
    P.out.exports[j]? = some sg → sg.name = src.fn.name →
    Mod.cCallable P.k (Mod.argWordsAt P.s.words P.base (P.base + j) - FR)
      (P.s.wordFns.contains sg.name) sg = true →
    D.toNat + M < 2 ^ 64 → ImpsFromSrc D M I → ImpsReadSig P.out.imports I → I.length = P.base →
    src.words ≤ 5 →
    ∀ oracle (ws : List UInt64) (base : UInt64) h w, SrcPre src D M (base.toNat, sg.memNeed) ws h →
      ∃ (Q : Lin.Prog) (J : ImpMap) (renumbering : Nat → Nat) (keep : Nat → Bool),
        OpenRenum (P.viewPre M) Q (Imp.ofList (impsBefore P.passes.maps I)) J renumbering keep ∧
        keep (P.base + j) = true ∧
      ∃ (lfn : Lin.Fn) (body : Stmt) (imps : String → Option Imp) (jf jpc d : Nat) (saved : Frame),
        Lin.EntryCode Q (renumbering (P.base + j)) lfn body ∧ Lin.CodeAt Q jf jpc [.jmp jpc] ∧
        Lin.ImpsMatch Q imps J ∧
        ∃ n, OpenEndsAt Millipede.X64.costModel D Q.mem imps oracle
          (Lin.callState body lfn.ret d saved (abiFrame (cArgWords src.kinds ws ++ [base])) h w)
          lfn.ret d saved n

/-- The open lowering of an export gives its open call before the passes. The open Flat run of its
body that `OpenLower.Statement` provides lifts to the open Lin call in `Q` of the function that
holds the body, which ends (`Lin.call_oreturns`) and whose calls of imports meet their
preconditions (`Lin.call_callsMeet`), and the renumbering carries both back to the view
(`OpenRenum.oreturns`, `OpenRenum.callsMeet`). The export is exported because its stub's check
holds (`Part.exported_of`). -/
theorem exportRun_of (hlow : OpenLower.Statement) : ExportRun.Statement := by
  intro o modOf top extras p parts P src j sg D M I hsplit hP hC hx hcoh hslot hreq hexp hsrc hstub hD
    hI hread hlen hwords oracle ws base h w hpre
  -- the export's function after the passes, which the recorded signature names
  obtain ⟨fn, hfn⟩ := Part.passesFn hC hexp
  obtain ⟨Q, J, renumbering, keep, R, hk, lfn, body, imps, jf, jpc, d, saved, E, hJ, hM, n, hrun⟩ :=
    hlow o modOf top extras p parts P src j sg D M I hsplit hP hC hx hcoh hslot hreq hexp hsrc hstub hD
      hI hread hlen hwords oracle ws base h w hpre
  -- the call in `Q`, carried back to the view
  have hk0 : Lin.Kept keep (linEntry (P.base + j) (abiFrame (cArgWords src.kinds ws ++ [base])) h w) :=
    ⟨hk, by simp [linEntry]⟩
  exact ⟨fn, hfn, Part.exported_of hC hexp hstub hfn, _, _,
    R.oreturns hk (Lin.call_oreturns hM E hJ d saved _ h w n hrun.inData hrun.ends),
    R.callsMeet hk0 (Lin.call_callsMeet hM E hJ d saved _ h w n hrun.inData hrun.ends hrun.callsMeet)⟩

end Millipede.Comp.X64
