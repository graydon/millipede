module

public import Millipede.Link.SrcLock
public import Millipede.Link.LinkCalls
public import Millipede.Link.SrcWords
public import Millipede.Link.SrcImps

@[expose] public section

/-!
# Facts for the safety precondition's domain of an export

An export's domain `Part.Dom` asks that the open call of the export in the module's allocated view
ends from a frame holding its argument words in their pinned locations, and that every call of an
import it makes meets the import's precondition. This module splits that goal at the passes that
end in register allocation. Before the passes the export starts in the frame `abiFrame` of its C
argument words, with the module's imports seen before allocation (`impsBefore`, SrcImps.lean),
from which allocation moves the arguments to give the module's imports. `exportRun` and
`srcPreDom` (SrcOpenLower.lean) prove the call there and the domain, and this module holds the
facts about imports, entry maps and argument words that they use.
`Part.allocCall` (SrcLock.lean) carries one such call through the passes when every pair of the
export's entry map pins one of its argument words. The module check that gives the export a C entry
stub asks that every pair pins one of the word parameters the stub assumes, and `exportWords`
(SrcWords.lean) shows that the module records for the export the argument words of a call of its
Core function, which are as many as the stub assumes.

Theorem map:
- `cArgWords_length_le`: C's argument words of the parameters are at most the parameters' words.
- `Part.allocEntry`: every pair of the entry map of an export with a C stub is a pin, from the
  stub's check `Mod.cCallable` and the recorded signature (`Mod.expsOf_get`).
- `paramWords_length_all` and `callOps_slotWords`: a call of a function whose parameters are all
  word parameters passes `FR` fixed words and one word per parameter.
- `SafePre.cArgWords_length`: a slot-word export entered under `SafePre` has one C word per parameter.
- `ImpsFromSrc` states what an import is: the compiled export of the added function its signature
  names.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- Every import `g` of a module whose frames start at slot `k`, whose signature is `sigs[g]`, is
the compiled export of the added function of `extras` that the signature names, in a program whose
data region is the `M` bytes at `D`. Its precondition follows from that function's safety
precondition and its outcome is one the function gives (`ImpSrc`), every pair of the signature's
entry map pins one of the function's word parameters or the region base, and the function has at
most five parameters, as the exporting module's check `Mod.cCallable` of its C entry stub gives.
This is proof-only evidence. -/
def ImpsFromSrc (k : Nat) (D : UInt64) (M : Nat) (extras : FnTable) (sigs : List Mod.Sig)
    (I : List Imp) : Prop :=
  ∀ (g : Nat) (im : Imp) (sg : Mod.Sig), I[g]? = some im → sigs[g]? = some sg →
    ∃ (src : ExportSrc) (need : Nat), extras.get? sg.name = some src.fn ∧ ImpSrc k D M src need im ∧
      (∀ p ∈ sg.entry, EntryPin k src.fn.params.length p) ∧ src.fn.params.length ≤ 5

/-- A call passes one word for each parameter from the `j`th on when every one of them is a word
parameter. -/
theorem paramWords_length_all (wp : Nat → Bool) : ∀ (ps : List Ty) (j : Nat),
    (∀ i, i < ps.length → wp (j + i) = true) → (paramWords wp ps j).length = ps.length
  | [], _, _ => rfl
  | _ :: ts, j, h => by
    have ih := paramWords_length_all wp ts (j + 1) fun i hi => by
      have := h (i + 1) (by simp; omega); rwa [show j + (i + 1) = j + 1 + i by omega] at this
    have h0 := h 0 (by simp)
    simp only [Nat.add_zero] at h0
    simp [paramWords, ih, h0]

/-- A call of a function whose parameters are all kept in frame slots passes the fixed words `FR`
and one word per parameter. -/
theorem callOps_slotWords {src : ExportSrc} (hslot : src.SlotWords) :
    (callOps src.fn.body.wordParam src.fn.params).length = FR + src.fn.params.length := by
  rw [callOps_length, slotsIn_paramLocs]
  rw [paramWords_length_all _ _ 0 fun i hi => by simpa using hslot.inSlots i hi]

/-- Every pair of the allocation's entry map of an export that gets a C entry stub pins one of its
`q` word parameters or the region base, where `q` is the number of word parameters the stub
assumes. The signature that the compile records for the export holds the entry map
(`Mod.expsOf_get`), and the check `Mod.cCallable` that gives the export its stub asks that every
pair of that map is such a pin. -/
theorem Part.allocEntry {P : Part} (C : P.Compiled) {j q : Nat} {wordsOnly : Bool} {sg : Mod.Sig}
    (hexp : P.out.exports[j]? = some sg) (hstub : Mod.cCallable P.k q wordsOnly sg = true) :
    ∀ pr ∈ RegAlloc.mapOf P.passes.maps (P.base + j) 0, EntryPin P.k q pr := by
  have hsg := hexp
  rw [C.run.exports] at hsg
  obtain ⟨-, -, -, -, -, -, -, -, -, hentry, -⟩ := Mod.expsOf_get hsg
  rw [← hentry]
  intro ⟨y, x⟩ hp
  simp only [Mod.cCallable, Bool.and_eq_true, List.all_eq_true] at hstub
  have hpin := hstub.1.2 _ hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpin
  unfold EntryPin
  simpa [and_assoc] using hpin

/-- An export whose parameters are words kept in frame slots, entered under its safety
precondition, has one C argument word per parameter: the denoted arguments give at least one word
per parameter (`KindsFit.length_le`), and C's words are the first of them (`cArgWords_all`). -/
theorem SafePre.cArgWords_length {src : ExportSrc} {D : UInt64} {M : Nat} {oracle : Oracle}
    {ws : List UInt64} {h : Heap} {w : World} (pre : SafePre src D M oracle ws h w) (slots : src.SlotWords) :
    (cArgWords src.kinds ws).length = src.fn.params.length := by
  have hlen : src.kinds.length = src.fn.params.length := by rw [slots.byValue]; simp [wordKinds]
  have h1 : ∀ k ∈ src.kinds, k.words = 1 := by
    rw [slots.byValue]; intro k hk; simp [wordKinds] at hk; rw [← hk.2]; rfl
  obtain ⟨env, hd, -⟩ := pre.entry
  have hfit := (ArgsDenote.kindsFit env _ _ hd).length_le
  have hws : src.fn.params.length ≤ ws.length := by simp at hfit; omega
  rw [cArgWords_all _ _ h1]
  simp only [List.length_reverse, List.length_take]
  omega

/-- C's argument words of parameters of kinds `ks` are at most as many as the parameters' words. -/
theorem cArgWords_length_le : ∀ (ks : List ParamKind) (ws : List UInt64),
    (cArgWords ks ws).length ≤ (ks.map ParamKind.words).sum
  | [], _ => by simp [cArgWords]
  | k :: ks, ws => by
    have := cArgWords_length_le ks (ws.drop k.words)
    simp only [cArgWords, List.length_append, List.length_take, List.map_cons, List.sum_cons]
    omega

end Millipede.Comp.X64
