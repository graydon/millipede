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
export's entry map pins one of its argument words. The module check that gives the export a C entry
stub asks that every pair pins one of the word parameters the stub assumes, and
`ExportWords.Statement` is the open claim that the module records for the export the argument words
of a call of its Core function, which are as many as the stub assumes.

Theorem map:
- `cArgWords_length_le`: C's argument words of the parameters are at most the parameters' words.
- `Part.allocEntry`: every pair of the entry map of an export with a C stub is a pin, from the
  stub's check `Mod.cCallable` and the recorded signature (`Mod.expsOf_get`).
- `paramWords_length_all` and `callOps_slotWords`: a call of a function whose parameters are all
  word parameters passes `FR` fixed words and one word per parameter.
- `SrcPre.cArgWords_length`: a slot-word export entered under `SrcPre` has one C word per parameter.
- `srcPreDom_of`: `ExportCall.Statement` and `ExportWords.Statement` give `SrcPreDom.Statement`, by
  `argsAt_exists` for a frame holding the words, which fit the six argument registers,
  `Part.allocEntry`, `callOps_slotWords` and `SrcPre.cArgWords_length` for the pins, `Part.allocCall` for the passes and
  `Part.dom_of_ends` for the domain.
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
    P.out.exports[j]? = some sg → sg.name = src.fn.name →
    D.toNat + M < 2 ^ 64 → ImpsFromSrc D M I → I.length = P.base → src.words ≤ 5 →
    ∀ oracle (ws : List UInt64) (base : UInt64) h w, SrcPre src D M (base.toNat, sg.memNeed) ws h →
      ∃ fn : Lin.Fn, P.passes.p[j]? = some fn ∧ P.exported j fn = true ∧
      ∃ Ipre : List Imp, Ipre.length = P.base ∧ Alloc.ImpsMoved (P.viewPre M) P.passes.maps Ipre I ∧
      ∃ (out : Outcome) (clk : Nat),
        OReturns Millipede.X64.costModel D (P.viewPre M) Ipre oracle (P.base + j)
          (abiFrame (cArgWords src.kinds ws ++ [base])) h w out clk ∧
        CallsMeet Millipede.X64.costModel D (P.viewPre M) Ipre oracle
          (linEntry (P.base + j) (abiFrame (cArgWords src.kinds ws ++ [base])) h w)

/-- The module records for an export's function the argument words of a call of the export's Core
function: under the hypotheses of `SrcPreDom.Statement` on the module and the export, whose
function is the extra itself and not an instance or private copy of it, they are the words of
`callOps` of that function. `extrasHoist` gives them to the function that the table lowering adds
for the Core function, under that function's name, and `callOps_slotWords` counts them. Open: it
needs the private copies (`Mod.privatize`) and the driver's split (`Mod.split`, a loop over the
modules in `Except`) to keep that function's name and word count as the module's function `j`, and
the table's function of that name to be the only one, which `Tab.nameFns` gives only when no
other name with a `#` suffix collides with it; no check of the compile asks names to be distinct
within a module. -/
def ExportWords.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (p : Program)
    (parts : List Part) (P : Part) (src : ExportSrc) (j : Nat) (sg : Mod.Sig),
    Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts) → P ∈ parts → P.Compiled →
    extras.get? src.fn.name = some src.fn → src.SlotWords →
    P.out.exports[j]? = some sg → sg.name = src.fn.name →
    Mod.argWordsAt P.s.words P.base (P.base + j) = (callOps src.fn.body.wordParam src.fn.params).length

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

/-- An export whose parameters are words kept in frame slots, entered under its source
precondition, has one C argument word per parameter: the denoted arguments give at least one word
per parameter (`KindsFit.length_le`), and C's words are the first of them (`cArgWords_all`). -/
theorem SrcPre.cArgWords_length {src : ExportSrc} {D : UInt64} {M : Nat} {scratch : Nat × Nat}
    {ws : List UInt64} {h : Heap} (pre : SrcPre src D M scratch ws h) (slots : src.SlotWords) :
    (cArgWords src.kinds ws).length = src.fn.params.length := by
  have hlen : src.kinds.length = src.fn.params.length := by rw [slots.byValue]; simp [wordKinds]
  have h1 : ∀ k ∈ src.kinds, k.words = 1 := by
    rw [slots.byValue]; intro k hk; simp [wordKinds] at hk; rw [← hk.2]; rfl
  obtain ⟨env, hd⟩ := pre.denotes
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

/-- The source precondition of an export gives its domain, when its open call before the passes
ends and meets its imports' preconditions from such an entry (`ExportCall.Statement`) and its stub
assumes as many word parameters as it has (`ExportWords.Statement`). The stub's check makes every
pair of the allocation's entry map a pin of the C argument words (`Part.allocEntry`). The C
argument words and the region base fit the six argument registers, so some frame holds them in
their pinned locations (`argsAt_exists`). The passes carry the open call to that frame
(`Part.allocCall`), and `Part.dom_of_ends` turns its end into the domain. -/
theorem srcPreDom_of (hcall : ExportCall.Statement) (hq : ExportWords.Statement) :
    SrcPreDom.Statement := by
  intro o modOf top extras p parts P src j sg D M I hsplit hP hC hx hslot hreq hexp hsrc hstub hD hI
    hlen hwords oracle b ws base h w hpre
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
  have hpin := Part.allocEntry hC hexp hstub
  rw [hq o modOf top extras p parts P src j sg hsplit hP hC hx hslot hexp hsrc,
    callOps_slotWords hslot, Nat.add_sub_cancel_left, ← hpre.cArgWords_length hslot] at hpin
  obtain ⟨clk', -, ⟨n, s, hn, -, -, -, hend⟩, hM'⟩ :=
    Part.allocCall (I' := I) hC hfn hlenPre hmoved (by simp)
      (by simpa using hpin) hO hM f hf
  refine Part.dom_of_ends hf hn ?_ hM'
  rcases hend with hh | ⟨fn', hst, hf', hi, -⟩
  · exact Or.inl hh
  · exact Or.inr ⟨fn', hst, hf', hi⟩

end Millipede.Comp.X64
