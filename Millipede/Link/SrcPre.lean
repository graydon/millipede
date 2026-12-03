module

public import Millipede.Link.ModuleReturns
public import Millipede.Compile.LowerCalls

@[expose] public section

/-!
# The source-level precondition of an export

A C caller sees an export of a compiled module as a function of machine words. This module states
which Core values those words and the bytes of memory denote, and from that the precondition a
caller can check: every argument denotes a value, the values meet the source function's
`requires`, and the bytes that `&mut` arguments lend are apart from every other argument's.

Each parameter has a kind, which says how its value arrives. A word parameter is a scalar of one or
eight bytes passed in one argument word, which holds the value zero-extended. A reference `&` or
`&mut` is one argument word holding the address of the value's bytes. A slice is two argument
words, the address of its first cell and the number of cells it views. A reference or a slice
denotes a value only when its address is aligned for the referent's type, so an argument with a
misaligned pointer denotes nothing. A compiled module exports only functions whose parameters and
result are words (`ExportSrc.SlotWords`).

Theorem map:
- `ParamDenotes.not_wild` and `ArgsDenote.not_wild`: no value is denoted through a misaligned
  pointer.
- `decode?_eq_some`, `decode?_isSome`: the noncomputable decode returns a denoted environment, and
  it returns one exactly when one exists.
- `ParamDenotes.slotRel`: a word parameter's denoted value is the one the lowering's frame relation
  `SlotRel` reads from the slot that holds the word (from `wordsRel_one`).
- `refDenotes_iff_varRel` (from `rd_getD`) and `ParamDenotes.ref_varRel`: a reference's denoted
  value is the one the lowering's memory relation `VarRel` reads at the address, and a callee slot
  that holds the address meets `PtrOk`.
- `sliceDenotes_iff_varRel` and `ParamDenotes.slice_varRel`: the same for a slice, read at its
  extent.
- `SrcPre.safePre`: under `ReqSafe`, the source precondition gives the safety precondition
  `SafePre`, which is all that a caller's Core call promises about its callee.
- `ExportSrc.SlotWords.refRanges_nil`: an export whose parameters are all words lends no range.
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

/-- An address is aligned for type `t` when it is a multiple of the type's alignment. -/
def Aligned (t : Ty) (a : Nat) : Prop := a % max t.align 1 = 0

instance (t : Ty) (a : Nat) : Decidable (Aligned t a) := inferInstanceAs (Decidable (_ = _))

/-- A parameter is wild when the address of the range it lends is misaligned for its type. A word
parameter is never wild. -/
def ParamKind.Wild (t : Ty) (k : ParamKind) (ws : List UInt64) : Prop :=
  match k.range t ws with
  | some (a, _) => ¬ Aligned t a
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
and memory `h`. A word parameter denotes the value its word represents, as `WordRel` reads it. A
reference or slice denotes the value its bytes represent, when its address is aligned. -/
def ParamDenotes (h : Heap) (t : Ty) :
    ParamKind → List UInt64 → t.carrier → Prop
  | .word, [w], v => t.wordTy = true ∧ WordRel t v w
  | .ref _, [a], v => Aligned t a.toNat ∧ RefDenotes h t a.toNat v
  | .slice _, [a, n], v => Aligned t a.toNat ∧ SliceDenotes h t a.toNat n.toNat v
  | _, _, _ => False

/-- No value is denoted through a wild parameter. -/
theorem ParamDenotes.not_wild {h : Heap} {t : Ty} {k : ParamKind}
    {ws : List UInt64} {v : t.carrier} (hd : ParamDenotes h t k ws v) : ¬ k.Wild t ws := by
  unfold ParamKind.Wild
  match k, ws, hd with
  | .ref _, [_], hd => simpa [ParamKind.range] using hd.1
  | .slice _, [_, _], hd => simpa [ParamKind.range] using hd.1
  | .word, [_], _ => simp [ParamKind.range]

/-- The environment `env` of parameters `ps` with kinds `ks` that the argument words `ws` and memory
`h` denote: each parameter in turn takes its kind's number of words from the front of `ws`, and
they use up `ws`. -/
def ArgsDenote (h : Heap) :
    {ps : List Ty} → Env ps → List ParamKind → List UInt64 → Prop
  | _, .nil, [], ws => ws = []
  | _, .cons (t := t) v env, k :: ks, ws =>
      ParamDenotes h t k (ws.take k.words) v ∧ ArgsDenote h env ks (ws.drop k.words)
  | _, _, _, _ => False

/-- The byte ranges that the reference and slice parameters lend, in parameter order, each with
whether it is `&mut`. -/
def refRanges : List Ty → List ParamKind → List UInt64 → List (Nat × Nat × Bool)
  | t :: ts, k :: ks, ws =>
      ((k.range t (ws.take k.words)).map fun r => (r.1, r.2, k.isMut)).toList ++
        refRanges ts ks (ws.drop k.words)
  | _, _, _ => []

/-- Some parameter is wild. -/
def ArgsWild : List Ty → List ParamKind → List UInt64 → Prop
  | t :: ts, k :: ks, ws => k.Wild t (ws.take k.words) ∨ ArgsWild ts ks (ws.drop k.words)
  | _, _, _ => False

/-- Every parameter has its argument words: one kind per parameter, and as many words as each kind
reads. -/
def KindsFit : List Ty → List ParamKind → List UInt64 → Prop
  | [], [], _ => True
  | _ :: ts, k :: ks, ws => k.words ≤ ws.length ∧ KindsFit ts ks (ws.drop k.words)
  | _, _, _ => False

/-- Denoted arguments have one kind per parameter and the words each kind reads. -/
theorem ArgsDenote.kindsFit {h : Heap} :
    ∀ {ps : List Ty} (env : Env ps) (ks : List ParamKind) (ws : List UInt64),
      ArgsDenote h env ks ws → KindsFit ps ks ws
  | _, .nil, [], _, _ => trivial
  | _, .nil, _ :: _, _, hd => by simp [ArgsDenote] at hd
  | _, .cons _ _, [], _, hd => by simp [ArgsDenote] at hd
  | _, .cons (t := t) v env, k :: ks, ws, hd => by
    refine ⟨?_, ArgsDenote.kindsFit env ks _ hd.2⟩
    have h1 := hd.1
    cases k <;> rcases ws with _ | ⟨w1, _ | ⟨w2, ws⟩⟩ <;>
      simp_all [ParamDenotes, ParamKind.words]

/-- Parameters whose kinds fit their words take at most those words, and have one kind each. -/
theorem KindsFit.length_le : ∀ {ps : List Ty} {ks : List ParamKind} {ws : List UInt64},
    KindsFit ps ks ws → ks.length = ps.length ∧ (ks.map ParamKind.words).sum ≤ ws.length
  | [], [], _, _ => by simp
  | _ :: _, k :: _, ws, ⟨h1, h2⟩ => by
    have := KindsFit.length_le h2
    simp only [List.length_drop] at this
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega
  | [], _ :: _, _, h => h.elim
  | _ :: _, [], _, h => h.elim

/-- No environment is denoted when some parameter is wild. -/
theorem ArgsDenote.not_wild {h : Heap} :
    ∀ {ps : List Ty} {env : Env ps} {ks : List ParamKind} {ws : List UInt64},
      ArgsDenote h env ks ws → ¬ ArgsWild ps ks ws
  | _, .nil, [], _, _ => by simp [ArgsWild]
  | _, .cons _ _, _ :: _, _, hd => by
    simp only [ArgsWild, not_or]
    exact ⟨hd.1.not_wild, ArgsDenote.not_wild hd.2⟩
  | _, .nil, _ :: _, _, hd => hd.elim
  | _, .cons _ _, [], _, hd => hd.elim

/-- The decode of the arguments: an environment they denote, chosen, and `none` when there is none.
It is noncomputable, because `Data.repr` is a relation. -/
noncomputable def decode? (h : Heap) (ps : List Ty) (ks : List ParamKind)
    (ws : List UInt64) : Option (Env ps) :=
  open Classical in
  if hx : ∃ env : Env ps, ArgsDenote h env ks ws then some (Classical.choose hx) else none

/-- The decode returns only denoted environments. -/
theorem decode?_eq_some {h : Heap} {ps : List Ty} {ks : List ParamKind}
    {ws : List UInt64} {env : Env ps} (he : decode? h ps ks ws = some env) :
    ArgsDenote h env ks ws := by
  unfold decode? at he
  split at he
  · cases he; exact Classical.choose_spec ‹_›
  · cases he

/-- The decode succeeds exactly when some environment is denoted. -/
theorem decode?_isSome {h : Heap} {ps : List Ty} {ks : List ParamKind}
    {ws : List UInt64} :
    (decode? h ps ks ws).isSome = true ↔ ∃ env : Env ps, ArgsDenote h env ks ws := by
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
theorem ParamDenotes.slotRel {h : Heap} {t : Ty} {w : UInt64}
    {v : t.carrier} (hd : ParamDenotes h t .word [w] v) {f : Frame} {k o : Nat} (s : SI)
    (hk : FR ≤ k) (hf : f k = w) : SlotRel f t v s (.slot o k 1) := by
  obtain ⟨hw, hr⟩ := hd
  refine ⟨hk, Ty.wordTy_slotTy hw, (Ty.wordTy_slotN hw).symm, (wordsRel_one (Ty.wordTy_slotN hw)).2 ?_⟩
  rw [hf]; exact hr

/-- A value is represented at address `A` exactly when the lowering's memory relation holds of a
variable stored at `A` with no hole, extent or split. -/
theorem refDenotes_iff_varRel {h : Heap} {t : Ty} {A : Nat} {v : t.carrier} :
    RefDenotes h t A v ↔ VarRel h t v ⟨A, none, none⟩ := by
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
theorem ParamDenotes.ref_varRel {h : Heap} {t : Ty} {writable : Bool}
    {a : UInt64} {v : t.carrier} (hd : ParamDenotes h t (.ref writable) [a] v) {bp o : Nat}
    (hp : decodeLE (rd h (bp + o) 8) = a) :
    VarRel h t v ⟨a.toNat, none, none⟩ ∧ PtrOk h bp (.ref o) ⟨a.toNat, none, none⟩ :=
  ⟨refDenotes_iff_varRel.1 hd.2, by simp [PtrOk, hp]⟩

/-- A view's extent lies inside its value's bytes. -/
theorem ViewOK.le_size {t : Ty} {v : t.carrier} {e : Nat} (hv : ViewOK t v e) : e ≤ t.size := by
  obtain ⟨cnt, len, sh, hs, hle, rfl, -⟩ := hv
  show len * sh.size ≤ t.data.shape.size
  rw [hs]; exact Nat.mul_le_mul_right _ hle

/-- A slice's bytes are denoted exactly when the lowering's memory relation holds of a view stored at
`A` whose extent is the slice's `sliceBytes t len` bytes, with no hole or split. -/
theorem sliceDenotes_iff_varRel {h : Heap} {t : Ty} {A len : Nat} {v : t.carrier} :
    SliceDenotes h t A len v ↔ VarRel h t v ⟨A, none, some (sliceBytes t len)⟩ := by
  constructor
  · rintro ⟨hv, B, hB, hr⟩
    have hle := ViewOK.le_size hv
    refine ⟨B, hB, fun i hi _ => ?_, fun e he => by cases he; exact hv⟩
    have hi' : i < sliceBytes t len := by
      simp only [SI.sz, SI.lim] at hi; omega
    have h1 := rd_getD h A (sliceBytes t len) i hi'
    rw [hr] at h1
    simp only [SI.at]
    rw [← h1]
    simp [List.getD_eq_getElem?_getD, hi']
  · rintro ⟨B, hB, hm, hview⟩
    have hv := hview _ rfl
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
theorem ParamDenotes.slice_varRel {h : Heap} {t : Ty} {writable : Bool}
    {a n : UInt64} {v : t.carrier} (hd : ParamDenotes h t (.slice writable) [a, n] v) {bp o : Nat}
    (hp : decodeLE (rd h (bp + o) 8) = a) :
    VarRel h t v ⟨a.toNat, none, some (sliceBytes t n.toNat)⟩ ∧
      PtrOk h bp (.ref o) ⟨a.toNat, none, some (sliceBytes t n.toNat)⟩ :=
  ⟨sliceDenotes_iff_varRel.1 hd.2, by simp [PtrOk, hp]⟩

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
slot, and the function returns its result in words. A C caller passes and receives words only, so
a module exports only such functions, and the lowering of a function entered from its own block
needs both facts. This is proof-only evidence. -/
structure ExportSrc.SlotWords (src : ExportSrc) : Prop where
  /-- every parameter has kind `word` -/
  byValue : src.kinds = wordKinds src.fn.params
  /-- the function keeps every parameter in a frame slot -/
  inSlots : ∀ i, i < src.fn.params.length → src.fn.body.wordParam i = true
  /-- the function returns its result in words -/
  wordRet : src.fn.body.wordRet = true

/-- Each `&mut` range is apart from every other lent range. -/
def MutDisjoint (rs : List (Nat × Nat × Bool)) : Prop :=
  ∀ (i j a n b m : Nat) (mb : Bool), i ≠ j → rs[i]? = some (a, n, true) → rs[j]? = some (b, m, mb) → Disj a n b m

/-- The precondition a caller establishes for an export with source `src`, called with argument
words `vs` and memory `h`. It reads the first `src.words` words, in the order of `fn.params`. This
is proof-only evidence. -/
structure SrcPre (src : ExportSrc) (vs : List UInt64) (h : Heap) : Prop where
  /-- the arguments denote an environment, so no parameter is wild -/
  denotes : ∃ env : Env src.fn.params, ArgsDenote h env src.kinds (vs.take src.words)
  /-- every environment they denote meets the source precondition -/
  requires : ∀ env : Env src.fn.params, ArgsDenote h env src.kinds (vs.take src.words) → src.requires env
  /-- the `&mut` ranges are apart from each other and from every other lent range -/
  disjoint : MutDisjoint (refRanges src.fn.params src.kinds (vs.take src.words))

/-- The safety precondition of an export with source `src`, called with argument words `vs` and
memory `h` in world `w`, with the oracle `oracle`: the arguments denote an environment from which
the export's body is safe. A Core call of a function promises its callee exactly this, because the
call keeps the callee's body but not its `requires`, so an importing module can establish it at
each call of an import from the environment its call passes. This is proof-only evidence. -/
structure SafePre (src : ExportSrc) (oracle : Oracle) (vs : List UInt64) (h : Heap) (w : World) :
    Prop where
  /-- the arguments denote an environment, so no parameter is wild, and the body is safe from it -/
  entry : ∃ env : Env src.fn.params, ArgsDenote h env src.kinds (vs.take src.words) ∧
    src.fn.body.safe oracle .nil env w

/-- The source precondition of a function whose obligations follow from its `requires` gives its
safety precondition, with any oracle and world. -/
theorem SrcPre.safePre {src : ExportSrc} {vs : List UInt64} {h : Heap} (hreq : src.ReqSafe)
    (pre : SrcPre src vs h) (oracle : Oracle) (w : World) : SafePre src oracle vs h w :=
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

/-- The outcome `out` of a call of an export with source `src` holds the value `v` in its returned
words: the little-endian chunks of bytes that represent `v`, one word per slot of the result type.
This is proof-only evidence. -/
def ExportSrc.RetAt (src : ExportSrc) (v : src.fn.ret.carrier) (out : Outcome) : Prop :=
  out.rets.length = src.fn.ret.slotN ∧ WordsRel src.fn.ret v (Frame.ofList out.rets) 0

/-- The outcome `out` of a call of an export with source `src` is the result of its Core function
from the environment `env` and the world `w`, when the call starts with memory `h`. The outcome's
world is the Core result's world. When that world is running, the outcome returns the Core value in
words (`ExportSrc.RetAt`) and its bytes are those at entry, because the function writes only its
own stack, which its caller does not observe. This is proof-only evidence. -/
structure CoreAnswers (src : ExportSrc) (oracle : Oracle) (env : Env src.fn.params)
    (h : Heap) (w : World) (out : Outcome) : Prop where
  /-- the outcome's world is the Core result's world -/
  world : out.world = (src.fn.body.denote oracle .nil env w).2
  /-- a running call returns the Core value in words -/
  rets : out.world.halted = false → src.RetAt (src.fn.body.denote oracle .nil env w).1 out
  /-- a running call leaves every byte as it was at entry -/
  keeps : out.world.halted = false → ∀ a : UInt64, out.bytes a = h a

/-- The outcome of import `im`, a compiled export with source `src` in a module whose frames start
at slot `k`, is the result of `src`'s Core function. This holds for every running entry whose words
denote an environment from which the body is safe, called with the C argument words in the
argument registers of the frame `vs`. This is proof-only evidence. -/
def ImpCore (k : Nat) (src : ExportSrc) (im : Imp) : Prop :=
  ∀ oracle (ws : List UInt64) h w (vs : List UInt64) (env : Env src.fn.params),
    ArgsAt k (cArgWords src.kinds ws) (Flat.Frame.ofList vs) →
    ArgsDenote h env src.kinds (ws.take src.words) → src.fn.body.safe oracle .nil env w →
    w.halted = false →
    CoreAnswers src oracle env h w (im.mean oracle vs h w)

/-- The cost of the import `im`, a compiled export with source `src` in a module whose frames start
at slot `k`, is within the steps that `src`'s Core body takes under the x64 cost model, on every
entry from which `ImpCore` gives its outcome. A Core call of the function charges these steps on
top of the call's own charge, so the importer's step bound covers each call of the import. This is
proof-only evidence. -/
def ImpCost (k : Nat) (src : ExportSrc) (im : Imp) : Prop :=
  ∀ oracle (ws : List UInt64) h w (vs : List UInt64) (env : Env src.fn.params),
    ArgsAt k (cArgWords src.kinds ws) (Flat.Frame.ofList vs) →
    ArgsDenote h env src.kinds (ws.take src.words) → src.fn.body.safe oracle .nil env w →
    im.cost oracle vs h w ≤
      (src.fn.body.exec oracle .nil Millipede.X64.costModel .nil .copy env w).steps

/-- Import `im` of a module whose frames start at slot `k` is a compiled export with source `src`.
Its precondition holds wherever its safety precondition `SafePre` does, which an importer can
establish from its own Core call, and from an entry whose environment the words denote and make
the body safe, its outcome is one that its Core function gives (`CoreAnswers`). The safety
precondition reads the parameters' words `ws` in the order of `fn.params`. A call passes them in
C's order, `cArgWords`, in the argument registers of a frame `vs` (`ArgsAt`), which is the frame
the import reads. The importing module proves the safety precondition at each call and the link
discharges the rest from the callee's own compile. This is proof-only evidence. -/
structure ImpSrc (k : Nat) (src : ExportSrc) (im : Imp) : Prop where
  /-- every parameter of the import is a word kept in a frame slot, and its result is words -/
  slot : src.SlotWords
  /-- the import's precondition holds wherever the safety precondition does -/
  pre : ∀ oracle (ws : List UInt64) h w (vs : List UInt64),
    SafePre src oracle ws h w →
    ArgsAt k (cArgWords src.kinds ws) (Flat.Frame.ofList vs) → im.pre oracle vs h w
  /-- the import's outcome from a running entry is the Core function's result from an environment
  the words denote and from which the body is safe -/
  core : ImpCore k src im
  /-- the import costs at most the steps of its Core function's body -/
  cost : ImpCost k src im

/-- Two argument lists hold the same words at the locations that the entry map `E` assigns. -/
def LocsAgree (E : RegAlloc.LocMap) (vs vs' : List UInt64) : Prop :=
  ∀ p ∈ E, Flat.Frame.ofList vs p.2 = Flat.Frame.ofList vs' p.2

/-- An import reads its argument words only at the locations of the entry map `E` and returns `n`
words when it leaves the world running, so its meaning, cost and precondition agree on argument
lists that agree at those locations. This is proof-only evidence. -/
structure Imp.ReadsAt (E : RegAlloc.LocMap) (n : Nat) (im : Imp) : Prop where
  /-- the meaning reads only the words at the locations of `E` -/
  mean : ∀ oracle vs vs' h w, LocsAgree E vs vs' → im.mean oracle vs h w = im.mean oracle vs' h w
  /-- the cost reads only the words at the locations of `E` -/
  cost : ∀ oracle vs vs' h w, LocsAgree E vs vs' → im.cost oracle vs h w = im.cost oracle vs' h w
  /-- the precondition reads only the words at the locations of `E` -/
  pre : ∀ oracle vs vs' h w, LocsAgree E vs vs' → im.pre oracle vs h w → im.pre oracle vs' h w
  /-- a call from a running world that meets the precondition and leaves the world running returns
  `n` words -/
  rets : ∀ oracle vs h w, w.halted = false → im.pre oracle vs h w →
    (im.mean oracle vs h w).world.halted = false → (im.mean oracle vs h w).rets.length = n

/-- Each import reads its argument words at the locations of the entry map of its signature in
`sigs` and returns as many words as the signature records. This is proof-only. -/
def ImpsReadSig (sigs : List Mod.Sig) (I : List Imp) : Prop :=
  ∀ (g : Nat) (im : Imp) (sg : Mod.Sig), I[g]? = some im → sigs[g]? = some sg → im.ReadsAt sg.entry sg.rets

/-- The facts about an export's body that the lowering's hypotheses need, which the driver's check
`Mod.extrasChecked` gives for every added function: the borrow checker accepts it, which gives the block rule and
the borrow discipline, and its building blocks carry their certificates, which makes them lawful.
This is proof-only evidence. -/
structure ExportBody (src : ExportSrc) : Prop where
  /-- the borrow checker accepts the body -/
  wf : src.fn.body.wf = true
  /-- the body's building blocks carry their certificates -/
  certified : src.fn.body.certified = true

end Millipede.Comp.X64
