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
- `Mod.cCallable_pins`: a function with a C stub has fewer argument words than argument registers,
  and its entry map pins them.
- `ExportSite.Ok` states the facts of an exporting module's own compile, and `ExportSite.Ok.pins`
  derives from them, by `Mod.cCallable_pins`, `exportWords` and `callOps_slotWords`, that a
  slot-word export has at most five parameters, each of its entry map's pairs pinned.
- `ImpsFromSrc` states what an import is: the compiled export of the added function its signature
  names, with its exporter's `ExportSite.Ok`; `ImpsFromSrc.pins` reads off the pins.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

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

/-- A function with a C entry stub has fewer argument words than x64 has argument registers, and
every pair of its signature's entry map pins one of those words or the region base, because the
stub's check `Mod.cCallable` asks both. -/
theorem Mod.cCallable_pins {k q : Nat} {wordsOnly : Bool} {sg : Mod.Sig}
    (hstub : Mod.cCallable k q wordsOnly sg = true) :
    (∀ pr ∈ sg.entry, EntryPin k q pr) ∧ q < Compile.x64Args.length := by
  simp only [Mod.cCallable, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hstub
  refine ⟨fun ⟨y, x⟩ hp => ?_, hstub.1.1.2⟩
  have hpin := hstub.1.2 _ hp
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hpin
  unfold EntryPin
  simpa [and_assoc] using hpin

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
  exact (Mod.cCallable_pins hstub).1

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

/-- An export of a module compiled on its own (data): the driver's inputs `o`, `modOf`, `top`,
`extras` and source program `p`, the modules `parts` it splits `p` into, the module `part` among
them, and the number `j` and signature `sig` of the export. -/
structure ExportSite where
  /-- the compile options -/
  o : Compile.Options
  /-- the module of each function -/
  modOf : String → String
  /-- the entry function's name -/
  top : String
  /-- the added functions, which hold the export's Core function -/
  extras : FnTable
  /-- the source program the module is compiled from -/
  p : Program
  /-- the modules the driver splits `p` into -/
  parts : List Part
  /-- the module that holds the export -/
  part : Part
  /-- the export's number among the module's exports -/
  j : Nat
  /-- the signature the module records for the export -/
  sig : Mod.Sig

/-- The export at `x` is the compiled export, with a C entry stub, of the added function `src.fn`,
in a module whose frames start at slot `k`, and its signature's entry map is `entry`. These are
the facts of the exporting module's own compile that an importer relies on. This is proof-only
evidence. -/
structure ExportSite.Ok (x : ExportSite) (k : Nat) (src : ExportSrc) (entry : RegAlloc.LocMap) :
    Prop where
  /-- the driver splits `x.p` into the modules `x.parts` -/
  split : Mod.driverSplit x.o x.modOf x.top x.extras x.p x64Linux = .ok (srcsOf x.parts)
  /-- the module is one of them -/
  mem : x.part ∈ x.parts
  /-- the module is compiled -/
  compiled : x.part.Compiled
  /-- its frames start at slot `k` -/
  slot : x.part.k = k
  /-- `src.fn` is an added function of the driver -/
  get : x.extras.get? src.fn.name = some src.fn
  /-- the added functions are coherent -/
  coh : x.extras.Coh
  /-- the module records `x.sig` for its `j`th export -/
  exp : x.part.out.exports[x.j]? = some x.sig
  /-- the export is named by `src.fn` -/
  name : x.sig.name = src.fn.name
  /-- the export's entry map is `entry` -/
  entry : x.sig.entry = entry
  /-- the export gets a C entry stub -/
  stub : Mod.cCallable x.part.k (Mod.argWordsAt x.part.s.words x.part.base (x.part.base + x.j) - FR)
    (x.part.s.wordFns.contains x.sig.name) x.sig = true

/-- A slot-word function exported with a C entry stub has at most five parameters, and every pair
of its entry map pins one of its parameters or the region base. The stub's check gives both for
its argument words (`Mod.cCallable_pins`), which are one per parameter: the module records the
words of a call of the Core function (`exportWords`), and such a call passes `FR` fixed words and
one per parameter (`callOps_slotWords`). -/
theorem ExportSite.Ok.pins {x : ExportSite} {k : Nat} {src : ExportSrc} {entry : RegAlloc.LocMap}
    (h : x.Ok k src entry) (hslot : src.SlotWords) :
    (∀ pr ∈ entry, EntryPin k src.fn.params.length pr) ∧ src.fn.params.length ≤ 5 := by
  have hq := Mod.cCallable_pins h.stub
  rw [exportWords h.split h.mem h.compiled h.get h.coh h.exp h.name, callOps_slotWords hslot,
    Nat.add_sub_cancel_left, h.entry, h.slot] at hq
  exact ⟨hq.1, by have := hq.2; simp [Compile.x64Args] at this; omega⟩

/-- Every import `g` of a module whose frames start at slot `k`, whose signature is `sigs[g]`, is
the compiled export of the added function of `extras` that the signature names, in a program whose
data region is the `M` bytes at `D`. Its precondition follows from that function's safety
precondition and its outcome is one the function gives (`ImpSrc`), and it is an export with a C
entry stub of a module compiled on its own whose entry map is the signature's (`ExportSite.Ok`).
This is proof-only evidence. -/
def ImpsFromSrc (k : Nat) (D : UInt64) (M : Nat) (extras : FnTable) (sigs : List Mod.Sig)
    (I : List Imp) : Prop :=
  ∀ (g : Nat) (im : Imp) (sg : Mod.Sig), I[g]? = some im → sigs[g]? = some sg →
    ∃ (src : ExportSrc) (need : Nat), extras.get? sg.name = some src.fn ∧ ImpSrc k D M src need im ∧
      ∃ x : ExportSite, x.Ok k src sg.entry

/-- An import of `ImpsFromSrc` has at most five parameters, and every pair of its signature's entry
map pins one of them or the region base, by `ExportSite.Ok.pins`. -/
theorem ImpsFromSrc.pins {k : Nat} {D : UInt64} {M : Nat} {extras : FnTable} {sigs : List Mod.Sig}
    {I : List Imp} (hI : ImpsFromSrc k D M extras sigs I) {g : Nat} {im : Imp} {sg : Mod.Sig}
    (hg : I[g]? = some im) (hs : sigs[g]? = some sg) :
    ∃ (src : ExportSrc) (need : Nat), extras.get? sg.name = some src.fn ∧ ImpSrc k D M src need im ∧
      (∀ p ∈ sg.entry, EntryPin k src.fn.params.length p) ∧ src.fn.params.length ≤ 5 := by
  obtain ⟨src, need, hx, hsrc, x, hx'⟩ := hI g im sg hg hs
  exact ⟨src, need, hx, hsrc, hx'.pins hsrc.slot⟩

end Millipede.Comp.X64
