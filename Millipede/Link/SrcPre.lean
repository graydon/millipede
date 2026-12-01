module

public import Millipede.Link.LinkSource
public import Millipede.Compile.LowerCalls

@[expose] public section

/-!
# The source-level precondition of an export

A C caller sees an export of a compiled module as a function of machine words. This module states
which Core values those words and the bytes of memory denote, and from that the precondition a
caller can check: every argument denotes a value, the values meet the source function's
`requires`, the bytes that `&mut` arguments lend are apart from every other argument's, and every
lent range ends at or below the callee's scratch memory, where the callee's frame starts.

Each parameter has a kind, which says how its value arrives. A word parameter is a scalar of one or
eight bytes passed in one argument word, which holds the value zero-extended. A reference `&` or
`&mut` is one argument word holding the address of the value's bytes. A slice is two argument
words, the address of its first cell and the number of cells it views. A reference or a slice
denotes a value only when its bytes lie inside the program's data region and its address is aligned
for the referent's type, so an argument with a wild pointer denotes nothing.

Theorem map:
- `ParamDenotes.not_wild` and `ArgsDenote.not_wild`: no value is denoted through a wild pointer.
- `decode?_eq_some`, `decode?_isSome`: the noncomputable decode returns a denoted environment, and
  it returns one exactly when one exists.
- `ParamDenotes.slotRel`: a word parameter's denoted value is the one the lowering's frame relation
  `SlotRel` reads from the slot that holds the word (from `wordsRel_one`).
- `refDenotes_iff_varRel` (from `rd_getD`) and `ParamDenotes.ref_varRel`: a reference's denoted
  value is the one the lowering's memory relation `VarRel` reads at the address, and a callee slot
  that holds the address meets `PtrOk`.
- `sliceDenotes_iff_varRel` and `ParamDenotes.slice_varRel`: the same for a slice, read at its
  extent.
- `SrcPre.scratch_disj`: every lent range is apart from the callee's scratch memory.
- `SrcPre.safePre`: under `ReqSafe`, the source precondition gives the safety precondition
  `SafePre`, which is all that a caller's Core call promises about its callee.
- `ExportSrc.SlotWords.refRanges_nil`: an export whose parameters are all words lends no range.
- `SrcPreDom.Statement` is the open goal that the safety precondition implies the export's domain
  `Part.Dom`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- How a parameter of an export arrives in its argument words. This is data. -/
inductive ParamKind where
  /-- a scalar of one or eight bytes, zero-extended in one word -/
  | word
  /-- a reference, one word holding the address; `writable` says whether it is `&mut` -/
  | ref (writable : Bool)
  /-- a slice, the address of its first cell and the number of cells it views; `writable` says whether
  it is `&mut` -/
  | slice (writable : Bool)
deriving DecidableEq, Repr

/-- The number of argument words a parameter of this kind takes. -/
def ParamKind.words : ParamKind → Nat
  | .word => 1
  | .ref _ => 1
  | .slice _ => 2

/-- Whether the callee may write through a parameter of this kind. -/
def ParamKind.isMut : ParamKind → Bool
  | .word => false
  | .ref m => m
  | .slice m => m

/-- The bytes a slice of `len` cells of type `t` views: `len` cells of its element shape, and none
when `t` is not a `Slots` type. -/
def sliceBytes (t : Ty) (len : Nat) : Nat :=
  match t.data.shape with
  | .slots _ sh => len * sh.size
  | _ => 0

/-- The byte range `[address, address + size)` that a reference or slice parameter of type `t`
lends, read from its argument words, and `none` for a word parameter. -/
def ParamKind.range (t : Ty) : ParamKind → List UInt64 → Option (Nat × Nat)
  | .ref _, [a] => some (a.toNat, t.size)
  | .slice _, [a, n] => some (a.toNat, sliceBytes t n.toNat)
  | _, _ => none

/-- The `n` bytes at address `a` lie inside the data region of `M` bytes at `D`. -/
def RangeIn (D : UInt64) (M : Nat) (a n : Nat) : Prop := D.toNat ≤ a ∧ a + n ≤ D.toNat + M

instance (D : UInt64) (M a n : Nat) : Decidable (RangeIn D M a n) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- An address is aligned for type `t` when it is a multiple of the type's alignment. -/
def Aligned (t : Ty) (a : Nat) : Prop := a % max t.align 1 = 0

instance (t : Ty) (a : Nat) : Decidable (Aligned t a) := inferInstanceAs (Decidable (_ = _))

/-- A parameter is wild when the range it lends leaves the data region or its address is
misaligned for its type. A word parameter is never wild. -/
def ParamKind.Wild (D : UInt64) (M : Nat) (t : Ty) (k : ParamKind) (ws : List UInt64) : Prop :=
  match k.range t ws with
  | some (a, n) => ¬ (RangeIn D M a n ∧ Aligned t a)
  | none => False

/-- The value `v` of type `t` is represented by the `t.size` bytes of memory `h` at address `A`. -/
def RefDenotes (h : Heap) (t : Ty) (A : Nat) (v : t.carrier) : Prop :=
  ∃ B, Data.reprBytes v B ∧ rd h A t.size = B

/-- The `Slots` value `v` of type `t` views `len` cells, and the bytes of memory `h` from `A` are
the first `sliceBytes t len` bytes of a representation of it. -/
def SliceDenotes (h : Heap) (t : Ty) (A len : Nat) (v : t.carrier) : Prop :=
  ViewOK t v (sliceBytes t len) ∧
    ∃ B, Data.reprBytes v B ∧ rd h A (sliceBytes t len) = B.take (sliceBytes t len)

/-- The Core value `v` of type `t` that a parameter of kind `k` denotes from its argument words `ws`
and memory `h`, in a program whose data region is the `M` bytes at `D`. A word parameter denotes
the value its word represents, as `WordRel` reads it. A reference or slice denotes the value its
bytes represent, when its range lies in the region and its address is aligned. -/
def ParamDenotes (D : UInt64) (M : Nat) (h : Heap) (t : Ty) :
    ParamKind → List UInt64 → t.carrier → Prop
  | .word, [w], v => t.wordTy = true ∧ WordRel t v w
  | .ref _, [a], v => RangeIn D M a.toNat t.size ∧ Aligned t a.toNat ∧ RefDenotes h t a.toNat v
  | .slice _, [a, n], v => RangeIn D M a.toNat (sliceBytes t n.toNat) ∧ Aligned t a.toNat ∧
      SliceDenotes h t a.toNat n.toNat v
  | _, _, _ => False

/-- No value is denoted through a wild parameter. -/
theorem ParamDenotes.not_wild {D : UInt64} {M : Nat} {h : Heap} {t : Ty} {k : ParamKind}
    {ws : List UInt64} {v : t.carrier} (hd : ParamDenotes D M h t k ws v) : ¬ k.Wild D M t ws := by
  unfold ParamKind.Wild
  match k, ws, hd with
  | .ref _, [_], hd => simpa [ParamKind.range] using ⟨hd.1, hd.2.1⟩
  | .slice _, [_, _], hd => simpa [ParamKind.range] using ⟨hd.1, hd.2.1⟩
  | .word, [_], _ => simp [ParamKind.range]

/-- The environment `env` of parameters `ps` with kinds `ks` that the argument words `ws` and memory
`h` denote: each parameter in turn takes its kind's number of words from the front of `ws`, and
they use up `ws`. -/
def ArgsDenote (D : UInt64) (M : Nat) (h : Heap) :
    {ps : List Ty} → Env ps → List ParamKind → List UInt64 → Prop
  | _, .nil, [], ws => ws = []
  | _, .cons (t := t) v env, k :: ks, ws =>
      ParamDenotes D M h t k (ws.take k.words) v ∧ ArgsDenote D M h env ks (ws.drop k.words)
  | _, _, _, _ => False

/-- The byte ranges that the reference and slice parameters lend, in parameter order, each with
whether it is `&mut`. -/
def refRanges : List Ty → List ParamKind → List UInt64 → List (Nat × Nat × Bool)
  | t :: ts, k :: ks, ws =>
      ((k.range t (ws.take k.words)).map fun r => (r.1, r.2, k.isMut)).toList ++
        refRanges ts ks (ws.drop k.words)
  | _, _, _ => []

/-- Some parameter is wild. -/
def ArgsWild (D : UInt64) (M : Nat) : List Ty → List ParamKind → List UInt64 → Prop
  | t :: ts, k :: ks, ws => k.Wild D M t (ws.take k.words) ∨ ArgsWild D M ts ks (ws.drop k.words)
  | _, _, _ => False

/-- No environment is denoted when some parameter is wild. -/
theorem ArgsDenote.not_wild {D : UInt64} {M : Nat} {h : Heap} :
    ∀ {ps : List Ty} {env : Env ps} {ks : List ParamKind} {ws : List UInt64},
      ArgsDenote D M h env ks ws → ¬ ArgsWild D M ps ks ws
  | _, .nil, [], _, _ => by simp [ArgsWild]
  | _, .cons _ _, _ :: _, _, hd => by
    simp only [ArgsWild, not_or]
    exact ⟨hd.1.not_wild, ArgsDenote.not_wild hd.2⟩
  | _, .nil, _ :: _, _, hd => hd.elim
  | _, .cons _ _, [], _, hd => hd.elim

/-- The decode of the arguments: an environment they denote, chosen, and `none` when there is none.
It is noncomputable, because `Data.repr` is a relation. -/
noncomputable def decode? (D : UInt64) (M : Nat) (h : Heap) (ps : List Ty) (ks : List ParamKind)
    (ws : List UInt64) : Option (Env ps) :=
  open Classical in
  if hx : ∃ env : Env ps, ArgsDenote D M h env ks ws then some (Classical.choose hx) else none

/-- The decode returns only denoted environments. -/
theorem decode?_eq_some {D : UInt64} {M : Nat} {h : Heap} {ps : List Ty} {ks : List ParamKind}
    {ws : List UInt64} {env : Env ps} (he : decode? D M h ps ks ws = some env) :
    ArgsDenote D M h env ks ws := by
  unfold decode? at he
  split at he
  · cases he; exact Classical.choose_spec ‹_›
  · cases he

/-- The decode succeeds exactly when some environment is denoted. -/
theorem decode?_isSome {D : UInt64} {M : Nat} {h : Heap} {ps : List Ty} {ks : List ParamKind}
    {ws : List UInt64} :
    (decode? D M h ps ks ws).isSome = true ↔ ∃ env : Env ps, ArgsDenote D M h env ks ws := by
  unfold decode?
  split <;> simp_all

/-! ## Agreement with the lowering's relations -/

/-- Byte `i` of the `n` bytes read at `a`. -/
theorem rd_getD (h : Heap) : ∀ (a n i : Nat), i < n → (rd h a n).getD i 0 = h (UInt64.ofNat (a + i))
  | _, 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | a, n + 1, 0, _ => by simp [rd]
  | a, n + 1, i + 1, hi => by
    simp only [rd, List.getD_cons_succ]
    rw [rd_getD h (a + 1) n i (by omega), show a + 1 + i = a + (i + 1) by omega]

/-- A word parameter's denoted value is what the lowering's frame relation reads from the slot that
holds the word. -/
theorem ParamDenotes.slotRel {D : UInt64} {M : Nat} {h : Heap} {t : Ty} {w : UInt64}
    {v : t.carrier} (hd : ParamDenotes D M h t .word [w] v) {f : Frame} {k o : Nat} (s : SI)
    (hk : FR ≤ k) (hf : f k = w) : SlotRel f t v s (.slot o k 1) := by
  obtain ⟨hw, hr⟩ := hd
  refine ⟨hk, Ty.wordTy_slotTy hw, (Ty.wordTy_slotN hw).symm, (wordsRel_one (Ty.wordTy_slotN hw)).2 ?_⟩
  rw [hf]; exact hr

/-- A value is represented at address `A` exactly when the lowering's memory relation holds of a
variable stored at `A` with no hole, extent or split. -/
theorem refDenotes_iff_varRel {h : Heap} {t : Ty} {A : Nat} {v : t.carrier} :
    RefDenotes h t A v ↔ VarRel h t v ⟨A, none, none, none⟩ := by
  constructor
  · rintro ⟨B, hB, rfl⟩
    refine ⟨_, hB, fun i hi _ => ?_, fun e he => by cases he⟩
    rw [rd_getD h A t.size i (by simpa using hi)]; rfl
  · rintro ⟨B, hB, hm, -⟩
    refine ⟨B, hB, List.ext_getElem (by rw [rd_length, Data.reprBytes_length hB]) fun i h1 h2 => ?_⟩
    have := hm i (by simpa using h1) (by simp [SI.inHole])
    have hr := rd_getD h A t.size i (by simpa using h1)
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.getD_some] at hr this
    rw [hr, ← this]; rfl

/-- A reference parameter's denoted value is what the lowering's memory relation reads at its
address, and a callee's slot at offset `o` from `bp` that holds the address meets `PtrOk`. -/
theorem ParamDenotes.ref_varRel {D : UInt64} {M : Nat} {h : Heap} {t : Ty} {writable : Bool}
    {a : UInt64} {v : t.carrier} (hd : ParamDenotes D M h t (.ref writable) [a] v) {bp o : Nat}
    (hp : decodeLE (rd h (bp + o) 8) = a) :
    VarRel h t v ⟨a.toNat, none, none, none⟩ ∧ PtrOk h bp (.ref o) ⟨a.toNat, none, none, none⟩ :=
  ⟨refDenotes_iff_varRel.1 hd.2.2, by simp [PtrOk, hp]⟩

/-- A view's extent lies inside its value's bytes. -/
theorem ViewOK.le_size {t : Ty} {v : t.carrier} {e : Nat} (hv : ViewOK t v e) : e ≤ t.size := by
  obtain ⟨cnt, len, sh, hs, hle, rfl, -⟩ := hv
  show len * sh.size ≤ t.data.shape.size
  rw [hs]; exact Nat.mul_le_mul_right _ hle

/-- A slice's bytes are denoted exactly when the lowering's memory relation holds of a view stored at
`A` whose extent is the slice's `sliceBytes t len` bytes, with no hole or split. -/
theorem sliceDenotes_iff_varRel {h : Heap} {t : Ty} {A len : Nat} {v : t.carrier} :
    SliceDenotes h t A len v ↔ VarRel h t v ⟨A, none, some (sliceBytes t len), none⟩ := by
  constructor
  · rintro ⟨hv, B, hB, hr⟩
    have hle := ViewOK.le_size hv
    refine ⟨B, hB, fun i hi _ => ?_, fun e he _ => by cases he; exact hv⟩
    have hi' : i < sliceBytes t len := by
      simp only [SI.sz, SI.lim] at hi; omega
    have h1 := rd_getD h A (sliceBytes t len) i hi'
    rw [hr] at h1
    simp only [SI.at]
    rw [← h1]
    simp [List.getD_eq_getElem?_getD, hi']
  · rintro ⟨B, hB, hm, hview⟩
    have hv := hview _ rfl rfl
    have hle := ViewOK.le_size hv
    have hBl : B.length = t.size := Data.reprBytes_length hB
    refine ⟨hv, B, hB, Flat.rd_of_getD (by simp only [List.length_take]; omega) fun i hi => ?_⟩
    have := hm i (by simp only [SI.sz, SI.lim]; omega) (by simp [SI.inHole])
    simp only [SI.at] at this
    rw [this]
    simp [List.getD_eq_getElem?_getD, hi]

/-- A slice parameter's denoted value is what the lowering's memory relation reads at its address
as a view of extent `sliceBytes t n`, and a callee's slot at offset `o` from `bp` that holds the
address meets `PtrOk`. The cell count `n` is not read by the lowering: it fixes the extent. -/
theorem ParamDenotes.slice_varRel {D : UInt64} {M : Nat} {h : Heap} {t : Ty} {writable : Bool}
    {a n : UInt64} {v : t.carrier} (hd : ParamDenotes D M h t (.slice writable) [a, n] v) {bp o : Nat}
    (hp : decodeLE (rd h (bp + o) 8) = a) :
    VarRel h t v ⟨a.toNat, none, some (sliceBytes t n.toNat), none⟩ ∧
      PtrOk h bp (.ref o) ⟨a.toNat, none, some (sliceBytes t n.toNat), none⟩ :=
  ⟨sliceDenotes_iff_varRel.1 hd.2.2, by simp [PtrOk, hp]⟩

/-! ## The source-level precondition -/

/-- The source of an export: the Core function it compiles, how each of its parameters arrives, and
the precondition its callers establish. This is a mix: `fn` and `kinds` are data and `requires` is a
proposition. -/
structure ExportSrc where
  /-- the Core function, whose name is the export's `Sig.source` -/
  fn : FnDef
  /-- the kind of each parameter, in the order of `fn.params` -/
  kinds : List ParamKind
  /-- the source precondition on the parameters -/
  requires : Env fn.params → Prop

/-- The number of argument words the export's parameters take. -/
def ExportSrc.words (src : ExportSrc) : Nat := (src.kinds.map ParamKind.words).sum

/-- The C argument words of parameters of kinds `ks` whose words `ws` follow the order of
`fn.params`. A Core function lists its parameters last first, so C, which passes them in source
order, passes the words of the last parameter in the list first, and each parameter's own words in
their order. This is data. -/
def cArgWords : List ParamKind → List UInt64 → List UInt64
  | [], _ => []
  | k :: ks, ws => cArgWords ks (ws.drop k.words) ++ ws.take k.words

/-- The function's obligations hold from every entry that meets its precondition, which is what
`mp def` proves of a function with `requires`. -/
def ExportSrc.ReqSafe (src : ExportSrc) : Prop :=
  ∀ oracle env w, src.requires env → src.fn.body.safe oracle .nil env w

/-- The kinds of parameters `ps` all passed by value: every one is `word`. This is data. -/
def wordKinds (ps : List Ty) : List ParamKind := ps.map fun _ => .word

/-- Every parameter of the export arrives by value in one word that its function keeps in a frame
slot. A module lowers each export as the callee of a by-value call, so its kinds are `wordKinds`,
and the entry stub only adds the region base after the word parameters, so a parameter that the
function keeps in memory would not be placed there. This is proof-only evidence. -/
structure ExportSrc.SlotWords (src : ExportSrc) : Prop where
  /-- every parameter has kind `word` -/
  byValue : src.kinds = wordKinds src.fn.params
  /-- the function keeps every parameter in a frame slot -/
  inSlots : ∀ i, i < src.fn.params.length → src.fn.body.wordParam i = true

/-- Each `&mut` range is apart from every other lent range. -/
def MutDisjoint (rs : List (Nat × Nat × Bool)) : Prop :=
  ∀ (i j a n b m : Nat) (mb : Bool), i ≠ j → rs[i]? = some (a, n, true) → rs[j]? = some (b, m, mb) → Disj a n b m

/-- The precondition a caller establishes for an export with source `src`, called with argument
words `vs` and memory `h` in a program whose data region is the `M` bytes at `D`, where the callee's
own scratch memory is the range `scratch`. It reads the first `src.words` words, in the order of `fn.params`. This is proof-only
evidence. -/
structure SrcPre (src : ExportSrc) (D : UInt64) (M : Nat) (scratch : Nat × Nat)
    (vs : List UInt64) (h : Heap) : Prop where
  /-- the arguments denote an environment, so no parameter is wild -/
  denotes : ∃ env : Env src.fn.params, ArgsDenote D M h env src.kinds (vs.take src.words)
  /-- every environment they denote meets the source precondition -/
  requires : ∀ env : Env src.fn.params, ArgsDenote D M h env src.kinds (vs.take src.words) → src.requires env
  /-- the `&mut` ranges are apart from each other and from every other lent range -/
  disjoint : MutDisjoint (refRanges src.fn.params src.kinds (vs.take src.words))
  /-- every lent range ends at or below the start of the callee's scratch memory, because the
  callee's frame lies at that start and the lowering keeps a reference's referent below its frame -/
  below : ∀ r ∈ refRanges src.fn.params src.kinds (vs.take src.words), r.1 + r.2.1 ≤ scratch.1

/-- Every lent range of an export entered under its source precondition is apart from the callee's
scratch memory, since it ends where the scratch memory starts. -/
theorem SrcPre.scratch_disj {src : ExportSrc} {D : UInt64} {M : Nat} {scratch : Nat × Nat}
    {vs : List UInt64} {h : Heap} (pre : SrcPre src D M scratch vs h) :
    ∀ r ∈ refRanges src.fn.params src.kinds (vs.take src.words), Disj r.1 r.2.1 scratch.1 scratch.2 :=
  fun r hr => Or.inl (pre.below r hr)

/-- The safety precondition of an export with source `src`, called with argument words `vs` and
memory `h` in world `w`, with the oracle `oracle`, in a program whose data region is the `M` bytes
at `D`: the arguments denote an environment from which the export's body is safe. A Core call of a
function promises its callee exactly this, because the call keeps the callee's body but not its
`requires`, so an importing module can establish it at each call of an import from the environment
its call passes. This is proof-only evidence. -/
structure SafePre (src : ExportSrc) (D : UInt64) (M : Nat) (oracle : Oracle) (vs : List UInt64)
    (h : Heap) (w : World) : Prop where
  /-- the arguments denote an environment, so no parameter is wild, and the body is safe from it -/
  entry : ∃ env : Env src.fn.params, ArgsDenote D M h env src.kinds (vs.take src.words) ∧
    src.fn.body.safe oracle .nil env w

/-- The source precondition of a function whose obligations follow from its `requires` gives its
safety precondition, with any oracle and world. -/
theorem SrcPre.safePre {src : ExportSrc} {D : UInt64} {M : Nat} {scratch : Nat × Nat}
    {vs : List UInt64} {h : Heap} (hreq : src.ReqSafe) (pre : SrcPre src D M scratch vs h)
    (oracle : Oracle) (w : World) : SafePre src D M oracle vs h w :=
  let ⟨env, hd⟩ := pre.denotes
  ⟨env, hd, hreq oracle env w (pre.requires env hd)⟩

/-- An export whose parameters are all words lends no range, whatever its argument words. -/
theorem ExportSrc.SlotWords.refRanges_nil {src : ExportSrc} (slots : src.SlotWords)
    (vs : List UInt64) : refRanges src.fn.params src.kinds vs = [] := by
  rw [slots.byValue]
  generalize src.fn.params = ps
  induction ps generalizing vs with
  | nil => rfl
  | cons t ts ih => simp only [wordKinds, List.map_cons, refRanges, ParamKind.range] at ih ⊢; simp [ih]

/-- Whether an export with source `src` returns its result in words. The lowering computes the
result into the callee's frame slots, and returns them, when the body can produce it in word mode
at the callee's first free slot; otherwise it leaves the result in memory. -/
def ExportSrc.retsWords (src : ExportSrc) : Bool :=
  src.fn.body.Conf (.word (callFrame src.fn.body).firstFree)

/-- The outcome `out` of a call of an export with source `src`, whose scratch memory starts at
`base`, holds the value `v` where the lowering's return convention puts it. An export that returns
words returns the little-endian chunks of bytes that represent `v`, one word per slot of the result
type. Any other export returns no words and leaves the bytes of `v` in memory just above its
parameters' bytes, at `base + (callFrame src.fn.body).paramBytes`, where its caller reads them. This
is proof-only evidence. -/
def ExportSrc.RetAt (src : ExportSrc) (base : Nat) (v : src.fn.ret.carrier) (out : Outcome) : Prop :=
  if src.retsWords then out.rets.length = src.fn.ret.slotN ∧ WordsRel src.fn.ret v (Frame.ofList out.rets) 0
  else out.rets = [] ∧ Data.reprBytes v (rd out.bytes (base + (callFrame src.fn.body).paramBytes) src.fn.ret.size)

/-- The outcome `out` of a call of an export with source `src` is the result of its Core function
from the environment `env` and the world `w`, when the call starts with memory `h` and its scratch
memory is the range `scratch`. The outcome's world is the Core result's world. When that world is
running, the outcome holds the Core value where the return convention puts it (`ExportSrc.RetAt`),
and the call changes no byte outside its scratch memory. This is proof-only evidence. -/
structure CoreAnswers (src : ExportSrc) (scratch : Nat × Nat) (oracle : Oracle) (env : Env src.fn.params)
    (h : Heap) (w : World) (out : Outcome) : Prop where
  /-- the outcome's world is the Core result's world -/
  world : out.world = (src.fn.body.denote oracle .nil env w).2
  /-- a running call leaves the Core value where the return convention puts it -/
  rets : out.world.halted = false → src.RetAt scratch.1 (src.fn.body.denote oracle .nil env w).1 out
  /-- the call keeps every byte outside its scratch memory -/
  keeps : ∀ a : UInt64, (a.toNat < scratch.1 ∨ scratch.1 + scratch.2 ≤ a.toNat) → out.bytes a = h a

/-- Import `im` of a module whose frames start at slot `k` is a compiled export with source `src`
and memory need `need`, in a program whose data region is the `M` bytes at `D`. Its precondition
holds wherever its safety precondition `SafePre` does, which an importer can establish from its
own Core call, and from an entry whose environment the words denote and make the body safe, its
outcome is one that its Core function gives (`CoreAnswers`). The safety precondition reads the
parameters' words `ws` in the order of `fn.params`. A call passes them in C's order, `cArgWords`,
followed by the region base `base`, from which the import's scratch memory of `need` bytes starts,
and it holds these C words in the argument registers of a frame `vs` (`ArgsAt`), which is the
frame the import reads. This is the contract a module relies on for each import; the importing
module proves the safety precondition at each call and the link discharges the rest from the
callee's own compile. This is proof-only evidence. -/
structure ImpSrc (k : Nat) (D : UInt64) (M : Nat) (src : ExportSrc) (need : Nat) (im : Imp) : Prop where
  /-- every parameter of the import is a word kept in a frame slot -/
  slot : src.SlotWords
  /-- the import's precondition holds wherever the safety precondition does -/
  pre : ∀ oracle (ws : List UInt64) (base : UInt64) h w (vs : List UInt64),
    SafePre src D M oracle ws h w → ArgsAt k (cArgWords src.kinds ws ++ [base]) (Flat.Frame.ofList vs) →
    im.pre oracle D vs h w
  /-- the import's outcome from a running entry is the Core function's result from an environment
  the words denote and from which the body is safe -/
  core : ∀ oracle (ws : List UInt64) (base : UInt64) h w (vs : List UInt64) (env : Env src.fn.params),
    ArgsAt k (cArgWords src.kinds ws ++ [base]) (Flat.Frame.ofList vs) →
    ArgsDenote D M h env src.kinds (ws.take src.words) → src.fn.body.safe oracle .nil env w →
    w.halted = false →
    CoreAnswers src (base.toNat, need) oracle env h w (im.mean oracle D vs h w)

/-- Every import of a module whose frames start at slot `k` is a compiled export of some source
(`ImpSrc`), in a program whose data region is the `M` bytes at `D`. -/
def ImpsFromSrc (k : Nat) (D : UInt64) (M : Nat) (I : List Imp) : Prop :=
  ∀ (g : Nat) (im : Imp), I[g]? = some im → ∃ src : ExportSrc, ∃ need : Nat, ImpSrc k D M src need im

/-- Two argument lists hold the same words at the locations that the entry map `E` assigns. -/
def LocsAgree (E : RegAlloc.LocMap) (vs vs' : List UInt64) : Prop :=
  ∀ p ∈ E, Flat.Frame.ofList vs p.2 = Flat.Frame.ofList vs' p.2

/-- An import reads its argument words only at the locations of the entry map `E` and returns `n`
words when it leaves the world running, so its meaning, cost and precondition agree on argument
lists that agree at those locations. This is proof-only evidence. -/
structure Imp.ReadsAt (E : RegAlloc.LocMap) (n : Nat) (im : Imp) : Prop where
  /-- the meaning reads only the words at the locations of `E` -/
  mean : ∀ oracle D vs vs' h w, LocsAgree E vs vs' → im.mean oracle D vs h w = im.mean oracle D vs' h w
  /-- the cost reads only the words at the locations of `E` -/
  cost : ∀ oracle D vs vs' h w, LocsAgree E vs vs' → im.cost oracle D vs h w = im.cost oracle D vs' h w
  /-- the precondition reads only the words at the locations of `E` -/
  pre : ∀ oracle D vs vs' h w, LocsAgree E vs vs' → im.pre oracle D vs h w → im.pre oracle D vs' h w
  /-- a call from a running world that meets the precondition and leaves the world running returns
  `n` words -/
  rets : ∀ oracle D vs h w, w.halted = false → im.pre oracle D vs h w →
    (im.mean oracle D vs h w).world.halted = false → (im.mean oracle D vs h w).rets.length = n

/-- Each import reads its argument words at the locations of the entry map of its signature in
`sigs` and returns as many words as the signature records. This is proof-only. -/
def ImpsReadSig (sigs : List Mod.Sig) (I : List Imp) : Prop :=
  ∀ (g : Nat) (im : Imp) (sg : Mod.Sig), I[g]? = some im → sigs[g]? = some sg → im.ReadsAt sg.entry sg.rets

/-- The facts about an export's body that the lowering's hypotheses need and that no check of the
driver gives for an added function: the borrow checker accepts it, which gives the block rule and
the borrow discipline, and its building blocks carry their certificates, which makes them lawful.
This is proof-only evidence. -/
structure ExportBody (src : ExportSrc) : Prop where
  /-- the borrow checker accepts the body -/
  wf : src.fn.body.wf = true
  /-- the body's building blocks carry their certificates -/
  certified : src.fn.body.certified = true

/-- The region base `base` of a call of the export `src` leaves room for the callee's frame, its
result and the memory its body needs, for parameters that are all words inside the data region of `M` bytes at `D`. The lowered body
addresses that memory from `base`, and a Lin access outside the data region gets stuck, so no call
from a base without room ends. This is proof-only evidence. -/
def BaseRoom (src : ExportSrc) (D : UInt64) (M : Nat) (base : UInt64) : Prop :=
  D.toNat ≤ base.toNat ∧
    base.toNat + (ctxSize src.fn.params + src.fn.ret.size) + src.fn.body.memNeed ≤ D.toNat + M

/-- The goal of the per-module source proof: an export of a compiled module ends and meets its
imports' preconditions from every entry that meets its safety precondition `SafePre`, when each
import is a compiled export whose precondition follows from its safety precondition and whose outcome is one its Core function gives (`ImpsFromSrc`). The
module comes from the driver's split of a program with function table `extras`, and its export `j`
is the function of `extras` itself, not an instance or private copy of it, which would share its
source name and may take other parameters. The functions of `extras` are coherent (`FnTable.Coh`),
so the table lowering adds the export's function from its own body. No check of the compile decides coherence, because it equates Core bodies and a body's call
with reference arguments carries its callee's `requires` as a proposition, which has no decidable
equality. A caller whose function meets its obligations under its `requires` gets the safety
precondition from the source precondition (`SrcPre.safePre`). The safety precondition reads the
parameters' words `ws` in the order of `fn.params`, and the export's domain reads the argument words in C's order, `cArgWords`, followed by
the region base `base`, from which the export's scratch memory of its memory need starts. It is
stated for an export whose parameters are words kept in frame slots (`ExportSrc.SlotWords`), the
only exports whose entry stub gives the function its parameters, with at most five parameter
words, because C passes six words in registers and the last of them is the region base. C calls the
export through its entry stub, so the module check `Mod.cCallable` that gives the export a stub
holds of it, with the number of word parameters that the stub assumes. The module's imports are
the exports `imps` that the link gives it, one per imported function, each of which can stand for
its import's signature (`ImpShape`), as the link establishes of every compiled export. Such an
import reads its argument words where its signature's entry map puts them (`impsReadSig_of`,
SrcImps.lean), so allocation moves them from imports of the view before the passes. The export's
body passes the borrow checker and carries its certificates (`ExportBody`), and the region base
leaves room for the export's frame and memory need inside the data region (`BaseRoom`), because the
body addresses that memory from the base and an access outside the data region does not run.
`srcPreDom_of` (SrcDom.lean) reduces it to the open call before the passes (`ExportRun.Statement`),
with the export's number of argument words
(`exportWords`) and the passes' keeping of one call (`Part.allocCall`). -/
def SrcPreDom.Statement : Prop :=
  ∀ (o : Compile.Options) (modOf : String → String) (top : String) (extras : FnTable) (p : Program)
    (parts : List Part) (P : Part) (src : ExportSrc) (j : Nat) (sg : Mod.Sig) (D : UInt64) (M : Nat)
    (imps : List Export),
    Mod.driverSplit o modOf top extras p x64Linux = .ok (srcsOf parts) → P ∈ parts → P.Compiled →
    extras.get? src.fn.name = some src.fn → extras.Coh → src.SlotWords → ExportBody src →
    P.out.exports[j]? = some sg → sg.name = src.fn.name →
    Mod.cCallable P.k (Mod.argWordsAt P.s.words P.base (P.base + j) - FR)
      (P.s.wordFns.contains sg.name) sg = true →
    D.toNat + M < 2 ^ 64 → ImpsFromSrc P.k D M (imps.map (Export.imp P.k)) →
    (∀ g e, imps[g]? = some e → ImpShape D M P.k (Compile.x64C P.o) P.out g e) → imps.length = P.base →
    src.words ≤ 5 →
    ∀ oracle b (ws : List UInt64) (base : UInt64) h w, SafePre src D M oracle ws h w →
      BaseRoom src D M base →
      P.Dom D M (imps.map (Export.imp P.k)) j oracle b (cArgWords src.kinds ws ++ [base]) h w

end Millipede.Comp.X64
