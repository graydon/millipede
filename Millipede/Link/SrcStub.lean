module

public import Millipede.Link.SrcEntry

@[expose] public section

/-!
# The entry frame that the C argument words give an export

C calls an export through its entry stub, which puts the region base in the argument register after
the function's word parameters and jumps to the function. Under the standard convention the
register allocator pins argument word `i` to slot `FR + i` and the word after the last parameter to
slot `BP`, so before allocation the export starts in the frame `abiFrame vs` of its C argument words
`vs`. A Core function lists its parameters last first, and the lowering keeps the last parameter of
that list in slot `FR`, so the first source parameter, which C passes first, lands where the body
reads it. The compiled code adds nothing else at the entry: it stores no parameter into the
callee's region and drops no word, so the export's lowered body finds its parameters only when
every parameter is a one-word parameter kept in a frame slot.

Theorem map:
- `abiFrame_export`: the frame of the words `sw.reverse ++ [base]` is the entry frame
  `exportFrame base sw` that `ExportEntry.mhyp` starts from.
- `cArgWords_all`: when every parameter takes one word, C's words are the parameters' words reversed.
- `slotWords_all`: when every parameter is a one-word parameter kept in a slot, the slot words are
  the argument words.
- `StubPlaced_all`: when every parameter is kept in a slot, the stub has nothing to place.
- `cEntry_all`: the four together for an export whose parameters are all one-word slot parameters.
- `SafePre.cEntry`: the same for an export whose parameters are words kept in frame slots
  (`ExportSrc.SlotWords`), entered under its safety precondition, from `cEntry_all` and
  `KindsFit.length_le`.
- `ExportPrologue.Statement` is the open claim for every other export, which needs entry code that
  the compiler does not emit.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The frame in which an export starts before register allocation when C calls it with argument
words `vs`, the last of them the region base: the base in slot `BP`, zeros in the other fixed slots,
and word `i` in slot `FR + i`, as the allocator's pins and entry zeros put them. This is data. -/
def abiFrame (vs : List UInt64) : Frame :=
  Frame.ofList (vs.getLastD 0 :: (List.replicate (FR - 1) 0 ++ vs.dropLast))

/-- The frame of the C words `sw.reverse ++ [base]` is the entry frame `exportFrame base sw`, so C
passes the slot words of an export last first, followed by the region base. -/
theorem abiFrame_export (base : UInt64) (sw : List UInt64) :
    abiFrame (sw.reverse ++ [base]) = exportFrame base sw := by
  simp [abiFrame, exportFrame]

/-- When every parameter takes one argument word, C's argument words are the first words of the
parameters, one per parameter, in reverse order. -/
theorem cArgWords_all : ∀ (ks : List ParamKind) (ws : List UInt64), (∀ k ∈ ks, k.words = 1) →
    cArgWords ks ws = (ws.take ks.length).reverse
  | [], _, _ => by simp [cArgWords]
  | k :: ks, ws, h1 => by
    -- the head parameter's one word goes last, after C's words of the rest
    have ih := cArgWords_all ks (ws.drop 1) fun k' hk' => h1 k' (List.mem_cons_of_mem _ hk')
    cases ws <;> simp_all [cArgWords]

/-- When every parameter from number `j` is kept in a frame slot and takes one argument word, and
there are enough words, the slot words are the first words, one per parameter. -/
theorem slotWords_all (wp : Nat → Bool) :
    ∀ (ks : List ParamKind) (ws : List UInt64) (j : Nat),
      (∀ i, i < ks.length → wp (j + i) = true) → (∀ k ∈ ks, k.words = 1) → ks.length ≤ ws.length →
      slotWords wp ks ws j = ws.take ks.length
  | [], _, _, _, _, _ => by simp [slotWords]
  | k :: ks, ws, j, hw, h1, hl => by
    -- the head parameter's word, then the rest from the next word
    obtain ⟨w, ws, rfl⟩ : ∃ w ws', ws = w :: ws' := by
      cases ws with
      | nil => simp at hl
      | cons w ws' => exact ⟨w, ws', rfl⟩
    have hk : k.words = 1 := h1 k List.mem_cons_self
    have ih := slotWords_all wp ks ws (j + 1)
      (fun i hi => by have := hw (i + 1) (by simp; omega); rwa [Nat.add_assoc, Nat.add_comm 1 i])
      (fun k' hk' => h1 k' (List.mem_cons_of_mem _ hk')) (by simp at hl; omega)
    have h0 : wp j = true := by simpa using hw 0 (by simp)
    simp [slotWords, h0, hk, ih]

/-- When every parameter from number `j` is kept in a frame slot, `StubPlaced` holds of any memory,
because there is no parameter the stub must place. -/
theorem StubPlaced_all (h : Heap) (bp : Nat) (wp : Nat → Bool) :
    ∀ (ps : List Ty) (ks : List ParamKind) (ws : List UInt64) (o j : Nat),
      (∀ i, i < ps.length → wp (j + i) = true) → StubPlaced h bp wp ps ks ws o j
  | [], _, _, _, _, _ => by simp [StubPlaced]
  | _ :: _, [], _, _, _, _ => by simp [StubPlaced]
  | t :: ts, k :: ks, ws, o, j, hw => by
    refine ⟨fun hf => ?_, StubPlaced_all h bp wp ts ks _ _ _ fun i hi => ?_⟩
    · have h0 : wp j = true := by simpa using hw 0 (by simp)
      simp [h0] at hf
    · have := hw (i + 1) (by simp; omega); rwa [Nat.add_assoc, Nat.add_comm 1 i]

/-- An export whose parameters are all one-word parameters kept in frame slots, called by C with
the argument words `cArgWords` of the parameters' words `ws` and then the region base `base`,
starts in the entry frame of `ExportEntry.mhyp` with the slot words of `ws`, and the stub has
placed every parameter it must. C's words are `ws` reversed (`cArgWords_all`), the frame follows
from `abiFrame_export` and `slotWords_all`, the placement from `StubPlaced_all`. -/
theorem cEntry_all (src : ExportSrc) (wp : Nat → Bool) (ws : List UInt64) (base : UInt64) (h : Heap)
    (hw : ∀ i, i < src.fn.params.length → wp i = true) (h1 : ∀ k ∈ src.kinds, k.words = 1)
    (hlen : src.kinds.length = src.fn.params.length) (hws : src.fn.params.length ≤ ws.length) :
    abiFrame (cArgWords src.kinds ws ++ [base]) =
        exportFrame base (slotWords wp src.kinds (ws.take src.words) 0) ∧
      StubPlaced h base.toNat wp src.fn.params src.kinds (ws.take src.words) 0 0 := by
  refine ⟨?_, StubPlaced_all h _ wp _ _ _ 0 0 fun i hi => by simpa using hw i hi⟩
  -- every parameter takes one word, so `src.words` is the number of parameters
  have hwords : src.words = src.kinds.length := by
    unfold ExportSrc.words
    have : src.kinds.map ParamKind.words = src.kinds.map fun _ => 1 := List.map_congr_left h1
    have key : ∀ l : List ParamKind, (l.map fun _ => (1 : Nat)).sum = l.length := fun l => by
      induction l with
      | nil => rfl
      | cons _ _ ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
    rw [this, key]
  rw [cArgWords_all _ _ h1, slotWords_all wp src.kinds _ 0 (fun i hi => by simpa using hw i (by omega)) h1
      (by simp; omega), abiFrame_export]
  simp [hwords, hlen, List.take_take]

/-- Parameters whose kinds fit the argument words take at least one word each, so there are at least
as many words as parameters. -/
theorem KindsFit.length_le : ∀ {ps : List Ty} {ks : List ParamKind} {ws : List UInt64},
    KindsFit ps ks ws → ps.length ≤ ws.length
  | [], _, _, _ => by simp
  | _ :: _, [], _, h => by simp [KindsFit] at h
  | _ :: _, k :: _, ws, h => by
    have ih := KindsFit.length_le h.2
    have hk : 1 ≤ k.words := by cases k <;> simp [ParamKind.words]
    simp only [List.length_drop, List.length_cons] at ih ⊢
    have := h.1
    omega

/-- An export whose parameters are words kept in frame slots, entered under its safety
precondition with the parameters' words `ws` and called by C with their C argument words and then
the region base `base`, starts in the entry frame of `ExportEntry.mhyp`, and the stub has placed
every parameter it must. The denoted arguments give at least one word per parameter
(`KindsFit.length_le`), and `cEntry_all` does the rest. -/
theorem SafePre.cEntry {src : ExportSrc} {D : UInt64} {M : Nat} {oracle : Oracle}
    {ws : List UInt64} {h : Heap} {w : World} (pre : SafePre src D M oracle ws h w) (slots : src.SlotWords)
    (base : UInt64) (h' : Heap) :
    abiFrame (cArgWords src.kinds ws ++ [base]) =
        exportFrame base (slotWords src.fn.body.wordParam src.kinds (ws.take src.words) 0) ∧
      StubPlaced h' base.toNat src.fn.body.wordParam src.fn.params src.kinds (ws.take src.words) 0 0 := by
  have hlen : src.kinds.length = src.fn.params.length := by rw [slots.byValue]; simp [wordKinds]
  have h1 : ∀ k ∈ src.kinds, k.words = 1 := by
    rw [slots.byValue]; intro k hk; simp [wordKinds] at hk; rw [← hk.2]; rfl
  -- the denoted arguments have a word for each parameter
  obtain ⟨env, hd, -⟩ := pre.entry
  have hfit := (ArgsDenote.kindsFit env _ _ hd).length_le
  have hws : src.fn.params.length ≤ ws.length := by simp at hfit; omega
  exact cEntry_all src _ ws base h' slots.inSlots h1 hlen hws

/-- Every export, whatever its parameters' kinds, has entry code that takes the C argument words of
the parameters' words `ws`, followed by the region base `base`, from the frame `abiFrame` to the
entry frame of `ExportEntry.mhyp`, and places in the callee's region the parameters that `wp` does
not keep in slots, leaving every byte outside the region's parameter bytes as it was. The compiled
code has no such entry code: a slice's count word is not dropped and no parameter is stored into
the callee's region, so `SafePre.cEntry` covers only one-word slot parameters. A module still emits a
C entry stub for an export with a by-value parameter kept in memory, one that the body addresses,
that is not a one-word scalar or that comes after the ninth, and a C call through that stub does not
give the function the parameter. -/
def ExportPrologue.Statement : Prop :=
  ∀ (src : ExportSrc) (wp : Nat → Bool), ∃ code : Stmt,
    ∀ (costModel : CostModel) (D : UInt64) (oracle : Oracle) (ws : List UInt64) (base : UInt64)
      (h : Heap) (w : World) (c : Nat) (k : List Kont),
      KindsFit src.fn.params src.kinds ws → w.halted = false →
      ∃ h' c', Reach costModel D oracle ⟨code, k, abiFrame (cArgWords src.kinds ws ++ [base]), h, w, c⟩
          ⟨.skip, k, exportFrame base (slotWords wp src.kinds ws 0), h', w, c'⟩ ∧
        StubPlaced h' base.toNat wp src.fn.params src.kinds ws 0 0 ∧
        ∀ a : UInt64, (a.toNat < base.toNat ∨ base.toNat + kindFrame src.fn.params src.kinds ≤ a.toNat) →
          h' a = h a

end Millipede.Comp.X64
