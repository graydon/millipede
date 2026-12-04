module

public import Millipede.Link.SrcPre

@[expose] public section

/-!
# The calling convention of an export with references and results in memory

An export's convention says how a C caller passes its parameters and receives its result, and what
its call may do to memory. A parameter is a word, a reference or a slice (`ParamKind`). A function
with a `&mut` parameter hands back the parameter's final value as part of its Core result, which is
a pair of the declared result and a tuple of the `&mut` values, so the convention splits the Core
result into the declared result, which the caller receives, and the final values, which the callee
leaves in place at the addresses the caller lent. The declared result comes back in at most two
words, or through a hidden first argument word that holds the address of a range the caller lends
for it (`RetWay`).

The contract of a call (`CoreAnswersC`) has four parts. The outcome's world is the Core world. In a
running world the declared result is in the returned words, or the returned word is the result
address and the bytes there represent the result. Each `&mut` range then holds its parameter's final
value, and every byte outside the writable lent ranges keeps its value. The precondition asks that no
lent range wraps past the top of the address space, because the compiled code reaches a referent
only through a block of memory, and a block does not wrap. The bytes represent a value
by `Data.reprBytes`, which leaves the padding of a type unconstrained, so a result with padding
returned through memory meets the contract whatever its padding bytes hold. The callee's stack lies
below the caller's stack pointer and is not among the bytes an outcome reports.

An import's contract `ImpSrcC` also says that the export's parameters can cross a module boundary
(`ExportSrc.ParamsFit`): each parameter passed by value is a word that the function keeps in a frame
slot, and no reference parameter has a `Slots` type, so that a caller lends exactly the type's
bytes.

An export whose parameters are words and whose result comes back in words is the special case
`ExportConv.ofWords`, and every import that meets the word-only contract `ImpSrc` meets this one.

Theorem map:
- `mutParams_wordKinds` and `ExportConv.ofWords_lent`: a word-only export has no `&mut` parameter
  and lends no range.
- `CoreAnswers.toConv`, from `mutParams_wordKinds`: the word-only answer is the general one.
- `ImpSrc.toConv`: a word-only import contract is a general one, from `CoreAnswers.toConv`, and
  `ImpSrcC.toWords` is the converse for an export of the word convention (`ExportConv.Words`).
- `SrcPreC.safePre`: under `ReqSafe` the source precondition gives the safety precondition.
- `ExportConv.retsDet_ptr`: the returned words of a result in memory are fixed by the result's
  address, so a padded result in memory needs no canonical type.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The convention of an export: its source, the declared result type `res`, the types `outs` of its
`&mut` parameters in parameter order, how the Core result splits into the declared result and their
final values, and how the declared result comes back. This is data. -/
structure ExportConv where
  /-- the Core function, the kinds of its parameters and its precondition -/
  src : ExportSrc
  /-- the declared result type -/
  res : Ty
  /-- the types of the `&mut` parameters, in parameter order -/
  outs : List Ty
  /-- the declared result and the `&mut` parameters' final values of a Core result -/
  split : src.fn.ret.carrier → res.carrier × (Ty.tup outs).carrier
  /-- how the declared result comes back -/
  way : RetWay

/-- The convention of an export whose parameters are words and whose result comes back in words:
the declared result is the whole Core result and there is no `&mut` parameter. -/
def ExportConv.ofWords (src : ExportSrc) : ExportConv where
  src := src
  res := src.fn.ret
  outs := []
  split v := (v, ())
  way := .words

/-- The convention of an export of a function with reference parameters, whose Core result is the
pair of the declared result `r` and the tuple of the `&mut` parameters' final values of types `os`.
-/
def ExportConv.ofRef (src : ExportSrc) {r : Ty} {os : List Ty}
    (hret : src.fn.ret = .pair r (.tup os)) (way : RetWay) : ExportConv where
  src := src
  res := r
  outs := os
  split v := cast (congrArg Ty.carrier hret) v
  way := way

/-- The number of argument words the export takes: its parameters' words, and one more for the
result's address when the result comes back through memory. -/
def ExportConv.words (x : ExportConv) : Nat :=
  x.src.words + match x.way with | .words => 0 | .ptr => 1 | .none => 0

/-- The C argument words of a call with parameter words `ws` in the order of `fn.params` and result
address `rp`: the result's address first when the result comes back through memory, then the
parameters' words in C's order. This is data. -/
def ExportConv.cArgs (x : ExportConv) (ws : List UInt64) (rp : UInt64) : List UInt64 :=
  match x.way with
  | .words => cArgWords x.src.kinds ws
  | .ptr => rp :: cArgWords x.src.kinds ws
  | .none => cArgWords x.src.kinds ws

/-- The range a result in memory occupies at address `rp`, writable, and none for a result in
words. -/
def ExportConv.resRange (x : ExportConv) (rp : UInt64) : List (Nat × Nat × Bool) :=
  match x.way with
  | .words => []
  | .ptr => [(rp.toNat, x.res.size, true)]
  | .none => []

/-- The ranges a call lends its callee, each with whether the callee may write it: the ranges of
the reference and slice parameters, then the result's range. -/
def ExportConv.lent (x : ExportConv) (ws : List UInt64) (rp : UInt64) : List (Nat × Nat × Bool) :=
  refRanges x.src.fn.params x.src.kinds ws ++ x.resRange rp

/-- The `&mut` parameters among parameters `ps` of kinds `ks` with words `ws`: the type, kind and
words of each, in parameter order. -/
def mutParams : List Ty → List ParamKind → List UInt64 → List (Ty × ParamKind × List UInt64)
  | t :: ts, k :: ks, ws =>
      (if k.isMut then [(t, k, ws.take k.words)] else []) ++ mutParams ts ks (ws.drop k.words)
  | _, _, _ => []

/-- Memory `h` holds the values `vs` of types `os` at the `&mut` parameters `ms`, one value per
parameter in order, each as its kind denotes it. -/
def OutsDenote (h : Heap) : List (Ty × ParamKind × List UInt64) → (os : List Ty) → (Ty.tup os).carrier → Prop
  | [], [], _ => True
  | (_, k, ws) :: ms, t :: os, vs => ParamDenotes h t k ws vs.1 ∧ OutsDenote h ms os vs.2
  | _, _, _ => False

/-- The outcome `out` of a call with result address `rp` holds the declared result `v`: in its
returned words, as the one returned word `rp` with the bytes at `rp` representing `v`, or, for a
result without bytes, as no returned word. This is
proof-only evidence. -/
def ExportConv.RetAt (x : ExportConv) (v : x.res.carrier) (rp : UInt64) (out : Outcome) : Prop :=
  match x.way with
  | .words => out.rets.length = x.res.slotN ∧ WordsRel x.res v (Frame.ofList out.rets) 0
  | .ptr => out.rets = [rp] ∧ RefDenotes out.bytes x.res rp.toNat v
  | .none => out.rets = []

/-- The outcome `out` of a call of an export with convention `x` is the result of its Core function
from the environment `env` and world `w`, when the call starts with memory `h`, parameter words `ws`
in the order of `fn.params` and result address `rp`. The outcome's world is the Core world. When that
world is running, the outcome holds the declared result, each `&mut` parameter holds its final value,
and every byte outside the writable lent ranges keeps its value. This is proof-only evidence. -/
structure CoreAnswersC (x : ExportConv) (oracle : Oracle) (env : Env x.src.fn.params)
    (ws : List UInt64) (rp : UInt64) (h : Heap) (w : World) (out : Outcome) : Prop where
  /-- the outcome's world is the Core result's world -/
  world : out.world = (x.src.fn.body.denote oracle .nil env w).2
  /-- a running call holds the declared result -/
  rets : out.world.halted = false →
    x.RetAt (x.split (x.src.fn.body.denote oracle .nil env w).1).1 rp out
  /-- a running call leaves each `&mut` parameter's final value at its range -/
  writes : out.world.halted = false →
    OutsDenote out.bytes (mutParams x.src.fn.params x.src.kinds ws) x.outs
      (x.split (x.src.fn.body.denote oracle .nil env w).1).2
  /-- a running call keeps every byte outside the writable lent ranges -/
  keeps : out.world.halted = false → ∀ a : UInt64,
    (∀ b n, (b, n, true) ∈ x.lent ws rp → ¬ InR b n a.toNat) → out.bytes a = h a

/-- The precondition a caller establishes for an export with convention `x`, called with parameter
words `vs`, result address `rp` and memory `h`. It reads the first `src.words` words. This is
proof-only evidence. -/
structure SrcPreC (x : ExportConv) (vs : List UInt64) (rp : UInt64) (h : Heap) : Prop where
  /-- the arguments denote an environment -/
  denotes : ∃ env : Env x.src.fn.params, ArgsDenote h env x.src.kinds (vs.take x.src.words)
  /-- every environment they denote meets the source precondition -/
  requires : ∀ env : Env x.src.fn.params, ArgsDenote h env x.src.kinds (vs.take x.src.words) →
    x.src.requires env
  /-- the writable lent ranges are apart from each other and from every other lent range -/
  disjoint : MutDisjoint (x.lent (vs.take x.src.words) rp)
  /-- no lent range runs past the top of the address space -/
  noWrap : ∀ b n m, (b, n, m) ∈ x.lent (vs.take x.src.words) rp → b + n ≤ 2 ^ 64
  /-- a result in memory has an address aligned for its type -/
  resAligned : x.way = .ptr → Aligned x.res rp.toNat

/-- The safety precondition of an export with convention `x`: the arguments denote an environment
from which the body is safe, the writable lent ranges are apart, no lent range wraps past the top of
the address space, and a result address is aligned. A Core call promises its callee the first, its
borrow rules the second, the blocks that hold its places the third, and the importer's own frame
the fourth. This is proof-only evidence. -/
structure SafePreC (x : ExportConv) (oracle : Oracle) (vs : List UInt64) (rp : UInt64) (h : Heap)
    (w : World) : Prop where
  /-- the arguments denote an environment from which the body is safe -/
  entry : ∃ env : Env x.src.fn.params, ArgsDenote h env x.src.kinds (vs.take x.src.words) ∧
    x.src.fn.body.safe oracle .nil env w
  /-- the writable lent ranges are apart from each other and from every other lent range -/
  disjoint : MutDisjoint (x.lent (vs.take x.src.words) rp)
  /-- no lent range runs past the top of the address space -/
  noWrap : ∀ b n m, (b, n, m) ∈ x.lent (vs.take x.src.words) rp → b + n ≤ 2 ^ 64
  /-- a result in memory has an address aligned for its type -/
  resAligned : x.way = .ptr → Aligned x.res rp.toNat

/-- The source precondition of a function whose obligations follow from its `requires` gives its
safety precondition, with any oracle and world. -/
theorem SrcPreC.safePre {x : ExportConv} {vs : List UInt64} {rp : UInt64} {h : Heap}
    (hreq : x.src.ReqSafe) (pre : SrcPreC x vs rp h) (oracle : Oracle) (w : World) :
    SafePreC x oracle vs rp h w :=
  let ⟨env, hd⟩ := pre.denotes
  ⟨⟨env, hd, hreq oracle env w (pre.requires env hd)⟩, pre.disjoint, pre.noWrap, pre.resAligned⟩

/-- The entries from which an import's contract speaks: the C argument words are in the argument
registers of frame `vs`, the parameter words denote `env`, the writable lent ranges are apart, no
lent range wraps, a result address is aligned, and the body is safe. This is proof-only evidence. -/
structure ConvEntry (k : Nat) (x : ExportConv) (oracle : Oracle) (ws : List UInt64) (rp : UInt64)
    (h : Heap) (w : World) (vs : List UInt64) (env : Env x.src.fn.params) : Prop where
  /-- the frame holds the C argument words in the argument registers -/
  args : ArgsAt k (x.cArgs ws rp) (Flat.Frame.ofList vs)
  /-- the parameter words denote the environment -/
  denotes : ArgsDenote h env x.src.kinds (ws.take x.src.words)
  /-- the writable lent ranges are apart -/
  disjoint : MutDisjoint (x.lent (ws.take x.src.words) rp)
  /-- no lent range runs past the top of the address space -/
  noWrap : ∀ b n m, (b, n, m) ∈ x.lent (ws.take x.src.words) rp → b + n ≤ 2 ^ 64
  /-- a result in memory has an aligned address -/
  resAligned : x.way = .ptr → Aligned x.res rp.toNat
  /-- the body is safe from the environment -/
  safe : x.src.fn.body.safe oracle .nil env w

/-- The outcome of import `im` from every running entry is the Core function's result. This is
proof-only evidence. -/
def ImpCoreC (k : Nat) (x : ExportConv) (im : Imp) : Prop :=
  ∀ oracle (ws : List UInt64) (rp : UInt64) h w (vs : List UInt64) (env : Env x.src.fn.params),
    ConvEntry k x oracle ws rp h w vs env → w.halted = false →
    CoreAnswersC x oracle env (ws.take x.src.words) rp h w (im.mean oracle vs h w)

/-- The cost of import `im` from every entry is within the steps of its Core body under the x64
cost model, run in the mode that hands the `&mut` parameters back in place when there are any.
This is proof-only evidence. -/
def ImpCostC (k : Nat) (x : ExportConv) (im : Imp) : Prop :=
  ∀ oracle (ws : List UInt64) (rp : UInt64) h w (vs : List UInt64) (env : Env x.src.fn.params),
    ConvEntry k x oracle ws rp h w vs env →
    im.cost oracle vs h w ≤
      (x.src.fn.body.exec oracle .nil Millipede.X64.costModel .nil (Hb.of !x.outs.isEmpty) env w).steps

/-- The parameters of an export can cross a module boundary. Every parameter passed by value is a
word that the function keeps in a frame slot, so a caller passes its value and not the address of a
copy. No reference parameter has a `Slots` type, because a call may pass such a parameter a slice
view, which covers fewer bytes than the type's size, while a C caller lends the whole type. The
module front refuses an export that breaks the second field. This is proof-only evidence. -/
structure ExportSrc.ParamsFit (src : ExportSrc) : Prop where
  /-- every parameter passed by value is kept in a frame slot -/
  ownSlots : ∀ j, src.kinds[j]? = some .word → src.fn.body.wordParam j = true
  /-- no reference parameter has a `Slots` type -/
  refsWhole : ∀ (j : Nat) (t : Ty) (w : Bool), src.kinds[j]? = some (.ref w) → src.fn.params[j]? = some t →
    ∀ (cnt : Nat) (sh : Shape), t.data.shape ≠ .slots cnt sh

/-- Import `im` of a module whose frames start at slot `k` is a compiled export with convention
`x`: its parameters can cross a module boundary, its precondition holds wherever the safety
precondition does, its outcome is the Core result, and it costs at most the Core steps. This is
proof-only evidence. -/
structure ImpSrcC (k : Nat) (x : ExportConv) (im : Imp) : Prop where
  /-- the export's parameters can cross a module boundary -/
  fit : x.src.ParamsFit
  /-- the import's precondition holds wherever the safety precondition does -/
  pre : ∀ oracle (ws : List UInt64) (rp : UInt64) h w (vs : List UInt64),
    SafePreC x oracle ws rp h w → ArgsAt k (x.cArgs ws rp) (Flat.Frame.ofList vs) →
    im.pre oracle vs h w
  /-- the import's outcome from a running entry is the Core result -/
  core : ImpCoreC k x im
  /-- the import costs at most the steps of its Core body -/
  cost : ImpCostC k x im

/-! ## Word-only exports -/

/-- Parameters that are all words have no `&mut` parameter. -/
theorem mutParams_wordKinds : ∀ (ps : List Ty) (ws : List UInt64), mutParams ps (wordKinds ps) ws = []
  | [], _ => rfl
  | _ :: ts, ws => by
    simp only [wordKinds, List.map_cons, mutParams, ParamKind.isMut, Bool.false_eq_true, ↓reduceIte,
      List.nil_append]
    exact mutParams_wordKinds ts _

/-- A word-only export lends no range. -/
theorem ExportConv.ofWords_lent {src : ExportSrc} (slots : src.SlotWords) (ws : List UInt64)
    (rp : UInt64) : (ExportConv.ofWords src).lent ws rp = [] := by
  simp [ExportConv.lent, ExportConv.resRange, ExportConv.ofWords, slots.refRanges_nil]

/-- The answer of a word-only export is the general answer of its word-only convention: there is no
`&mut` parameter to write and no lent range, so every byte is kept. -/
theorem CoreAnswers.toConv {src : ExportSrc} (slots : src.SlotWords) {oracle : Oracle}
    {env : Env src.fn.params} {h : Heap} {w : World} {out : Outcome} (ws : List UInt64) (rp : UInt64)
    (K : CoreAnswers src oracle env h w out) :
    CoreAnswersC (.ofWords src) oracle env ws rp h w out where
  world := K.world
  rets hr := K.rets hr
  writes _ := by
    show OutsDenote _ (mutParams src.fn.params src.kinds ws) [] _
    rw [slots.byValue, mutParams_wordKinds]; trivial
  keeps hr a _ := K.keeps hr a

/-- A word-only import contract is a contract of the word-only convention. -/
theorem ImpSrc.toConv {k : Nat} {src : ExportSrc} {im : Imp} (hI : ImpSrc k src im) :
    ImpSrcC k (.ofWords src) im where
  fit := ⟨fun j hk => hI.slot.inSlots j (by
      obtain ⟨hl, -⟩ := List.getElem?_eq_some_iff.1 hk
      rwa [show (ExportConv.ofWords src).src = src from rfl, hI.slot.byValue, wordKinds, List.length_map] at hl),
    fun j t w hk _ => by
      have hk' := hI.slot.byValue ▸ hk
      simp only [wordKinds, List.getElem?_map] at hk'
      cases hj : src.fn.params[j]? <;> simp [hj] at hk'⟩
  pre oracle ws _ h w vs hpre hA :=
    hI.pre oracle ws h w vs (let ⟨env, hd, hs⟩ := hpre.entry; ⟨env, hd, hs⟩) hA
  core oracle ws rp h w vs env E hw :=
    (hI.core oracle ws h w vs env E.args E.denotes E.safe hw).toConv hI.slot _ rp
  cost oracle ws _ h w vs env E := hI.cost oracle ws h w vs env E.args E.denotes E.safe

/-- An export uses the word convention: the convention is `ExportConv.ofWords` of its source,
every parameter is a word in a frame slot, the function returns its result in words, and the result
type is canonical, so the value it returns fixes its returned words. A caller that calls by value
needs this of the export it calls. This is proof-only evidence. -/
structure ExportConv.Words (x : ExportConv) : Prop where
  /-- the convention is the word convention of its source -/
  eq : x = .ofWords x.src
  /-- every parameter is a word in a frame slot, and the result comes back in words -/
  slot : x.src.SlotWords
  /-- the result type is canonical -/
  canon : Data.Canonical x.src.fn.ret.carrier

/-- An import contract of the word convention is a word-only import contract, the converse of
`ImpSrc.toConv`. The word convention lends no range, so the safety precondition of the general
contract is the word-only one, every byte is kept, and the declared result is the whole Core
result, which the cost model runs without handing back `&mut` parameters. -/
theorem ImpSrcC.toWords {k : Nat} {src : ExportSrc} {im : Imp} (slots : src.SlotWords)
    (hC : ImpSrcC k (.ofWords src) im) : ImpSrc k src im := by
  -- the word convention lends no range, so its side conditions on ranges hold
  have hl : ∀ ws rp, (ExportConv.ofWords src).lent ws rp = [] := ExportConv.ofWords_lent slots
  have side : ∀ ws rp, MutDisjoint ((ExportConv.ofWords src).lent ws rp) ∧
      (∀ b n m, (b, n, m) ∈ (ExportConv.ofWords src).lent ws rp → b + n ≤ 2 ^ 64) ∧
      ((ExportConv.ofWords src).way = .ptr → Aligned (ExportConv.ofWords src).res rp.toNat) :=
    fun ws rp => ⟨by rw [hl]; exact List.Pairwise.nil, by simp [hl], fun h => nomatch h⟩
  refine ⟨slots, fun oracle ws h w vs hpre hA => ?_, fun oracle ws h w vs env hA hd hsafe hw => ?_,
    fun oracle ws h w vs env hA hd hsafe => ?_⟩
  · -- the precondition
    obtain ⟨d, n, a⟩ := side (ws.take src.words) 0
    exact hC.pre oracle ws 0 h w vs ⟨hpre.entry, d, n, a⟩ hA
  · -- the outcome: the word convention's answer is the word-only answer
    obtain ⟨d, n, a⟩ := side (ws.take src.words) 0
    have K := hC.core oracle ws 0 h w vs env ⟨hA, hd, d, n, a, hsafe⟩ hw
    exact ⟨K.world, K.rets, fun hr y => K.keeps hr y (by simp [hl])⟩
  · -- the cost: without `&mut` parameters the cost model copies results
    obtain ⟨d, n, a⟩ := side (ws.take src.words) 0
    exact hC.cost oracle ws 0 h w vs env ⟨hA, hd, d, n, a, hsafe⟩

/-! ## Results in memory -/

/-- The returned words of a result in memory are fixed by the result's address: two outcomes that
both hold a value there return the one word `rp`. A type with padding fixes no returned words when
its value comes back in words, so a padded result comes back through memory. -/
theorem ExportConv.retsDet_ptr {x : ExportConv} (hw : x.way = .ptr) {v v' : x.res.carrier}
    {rp : UInt64} {out out' : Outcome} (h : x.RetAt v rp out) (h' : x.RetAt v' rp out') :
    out.rets = out'.rets := by
  unfold ExportConv.RetAt at h h'
  rw [hw] at h h'
  exact h.1.trans h'.1.symm

end Millipede.Comp.X64
