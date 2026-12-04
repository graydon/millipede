module

public import Millipede.Compile.RefDef
public import Millipede.Compile.LowerSound

@[expose] public section

/-!
# The code of a function with reference parameters, run from its own block

A function with reference parameters that a C caller or another module enters runs the code that
each of its call sites makes for it: the callee sets `BP` to its own block, runs its body in the
tail mode `callTl`, which hands every `&mut` parameter back in place, and then returns its result.
A result of one or two words is loaded into the scratch slots from `RX`. Any other result with
bytes goes through a result pointer, which the caller passes in slot `FR` before the parameters'
words: the callee saves the pointer, runs its body, copies the result's bytes through the pointer
and returns the pointer in `RA`. `refRootCode` is that code for a `RefDef`.
`lowerRefEntry.Statement` says what it does when it runs from the root block of a start, with the
referents of its reference parameters and its result range in blocks that the caller lends: it
returns the declared result, each `&mut` referent then holds the parameter's final value, every
other byte of the lent blocks keeps its value, and the slots that hold the referents' addresses still
hold them. `Flat.lowerRefEntry` proves it.

The facts at the entry are `RefRootEntry`. Every owned parameter is a word, a reference parameter's
word is the address of its referent, and the referents and the result range lie in the lent blocks
with every writable range apart from every other range. A reference parameter is a whole value or a
slice, and the extent `ext j` of
parameter `j` is `none` for a whole value and the bytes of the viewed cells for a slice, which a
C caller passes as a cell count beside the address. The body uses a slice only through its
elements, so the bytes past its extent belong to others.
-/

namespace Millipede.Flat

/-- The code of a reference function as its call sites make it: `.block BP`, then the body in its
tail mode, either inside `sretBody`, which copies the result through the result pointer, or followed
by the load of a word result into the scratch slots from `RX`. -/
def refRootCode (d : RefDef) : Stmt :=
  let code := lowerM d.body d.tl ⟨d.frame.paramLocs, d.frame.paramBytes + d.ret.size, d.frame.paramBytes⟩
  .seq (.block BP)
    (if resPtr d.ret then
      sretBody ((callOpsR d.ret d.params).length - FR - 1) (d.frame.paramBytes - 8) d.frame.paramBytes
        d.ret.size code
     else if refWordRet d.ret then
      .seq code (ldSlots (scalarWidth d.ret.size) RX (.slot BP) d.frame.paramBytes d.ret.slotN)
     else code)

/-- The frame that holds the parameters' words when the entry frame is `G`: `G` itself, or, when
the result goes through the result pointer in slot `FR`, `G` with the parameters' words moved down
from `FR + 1` to `FR`, as the callee's code moves them. -/
def _root_.Millipede.RefDef.argFrame (d : RefDef) (G : Frame) : Frame :=
  if resPtr d.ret then shiftFrame ((callOpsR d.ret d.params).length - FR - 1) G else G

/-- The bytes that the referent of a reference parameter of type `t` spans: all `t.size` bytes of
a whole value when the extent `e` is `none`, and the first `e` of them for a slice, whose extent is
the bytes of the cells it views. -/
def viewBytes (t : Ty) (e : Option Nat) : Nat := (SI.mk 0 none e).sz t

/-- The address ranges of the referents of the reference parameters, each with whether it is
`&mut`, read from the parameter words in frame `G`, where the last parameter's word is in slot
`FR` as `callOpsR` lays them out. Parameter number `j`, counted from the first, has the extent
`ext j`. -/
def _root_.Millipede.RModes.refRanges (G : Frame) (ext : Nat → Option Nat) (j : Nat) :
    {ps os : List Ty} → RModes ps os → List (Nat × Nat × Bool)
  | _, _, .nil => []
  | _, _, .own m => m.refRanges G ext (j + 1)
  | _, _, .shr (t := t) (ps := ts) m =>
    ((G (FR + ts.length)).toNat, viewBytes t (ext j), false) :: m.refRanges G ext (j + 1)
  | _, _, .mut (t := t) (ps := ts) m =>
    ((G (FR + ts.length)).toNat, viewBytes t (ext j), true) :: m.refRanges G ext (j + 1)

/-- The frame slots that hold the addresses of the referents of the `&mut` parameters, where the
last parameter's word is in slot `FR` as `callOpsR` lays them out. -/
def _root_.Millipede.RModes.mutSlots : {ps os : List Ty} → RModes ps os → List Nat
  | _, _, .nil => []
  | _, _, .own m => m.mutSlots
  | _, _, .shr m => m.mutSlots
  | _, _, .mut (ps := ts) m => (FR + ts.length) :: m.mutSlots

/-- The frame `G` and memory `h` hold the parameters `env`, counted from parameter number `j`: an
owned parameter's value is the word in its frame slot, and a reference parameter's slot holds the
address of its referent, whose bytes within the extent represent the parameter's value. A slice's
value is a view of its extent. -/
def _root_.Millipede.RModes.ParamsAt (G : Frame) (h : Heap) (ext : Nat → Option Nat) (j : Nat) :
    {ps os : List Ty} → RModes ps os → Env ps → Prop
  | _, _, .nil, .nil => True
  | _, _, .own (t := t) (ps := ts) m, .cons v env =>
    WordRel t v (G (FR + ts.length)) ∧ m.ParamsAt G h ext (j + 1) env
  | _, _, .shr (t := t) (ps := ts) m, .cons v env =>
    VarRel h t v ⟨(G (FR + ts.length)).toNat, none, ext j⟩ ∧ m.ParamsAt G h ext (j + 1) env
  | _, _, .mut (t := t) (ps := ts) m, .cons v env =>
    VarRel h t v ⟨(G (FR + ts.length)).toNat, none, ext j⟩ ∧ m.ParamsAt G h ext (j + 1) env

/-- Memory `h` holds the final values `vs` of the `&mut` parameters at their referents, whose
addresses are in the frame `G`: the bytes within each referent's extent are the first bytes of a
representation of the parameter's final value. -/
def _root_.Millipede.RModes.OutsAt (G : Frame) (h : Heap) (ext : Nat → Option Nat) (j : Nat) :
    {ps os : List Ty} → RModes ps os → (Ty.tup os).carrier → Prop
  | _, _, .nil, _ => True
  | _, _, .own m, vs => m.OutsAt G h ext (j + 1) vs
  | _, _, .shr m, vs => m.OutsAt G h ext (j + 1) vs
  | _, _, .mut (t := t) (ps := ts) m, vs =>
    (∃ B, Data.reprBytes vs.1 B ∧
      rd h (G (FR + ts.length)).toNat (viewBytes t (ext j)) = B.take (viewBytes t (ext j))) ∧
      m.OutsAt G h ext (j + 1) vs.2

/-- The block state of a run from the root block of `start` that may also reach the blocks `lent`.
-/
def Blocks.lending (start : Start) (lent : List Block) : Blocks := { Blocks.start start with lent := lent }

/-- The result range of the reference function `d` entered with frame `G`, writable: the `d.ret.size`
bytes at the result pointer in slot `FR` when the result goes through it, and none otherwise. -/
def _root_.Millipede.RefDef.resRange (d : RefDef) (G : Frame) : List (Nat × Nat × Bool) :=
  if resPtr d.ret then [((G FR).toNat, d.ret.size, true)] else []

/-- The ranges that a caller lends the reference function `d` entered with frame `G`, each with
whether the function may write it: the referents of the reference parameters, whose extents are
`ext`, then the result range. -/
def _root_.Millipede.RefDef.lentRanges (d : RefDef) (G : Frame) (ext : Nat → Option Nat) :
    List (Nat × Nat × Bool) :=
  d.modes.refRanges (d.argFrame G) ext 0 ++ d.resRange G

/-- The facts at the entry of the reference function `d` run from the root block of `start`, with
the blocks `lent` lent by the caller, the extents `ext` of the reference parameters, frame `G`,
environment `env` and world `w`. This is proof-only
evidence. -/
structure RefRootEntry (run : RunSetting) (d : RefDef) (start : Start) (lent : List Block)
    (ext : Nat → Option Nat) (env : Env d.params) (G : Frame) (w : World) : Prop where
  /-- every owned parameter is passed as a word in a frame slot -/
  ownWords : ∀ j, d.modes.kinds[j]? = some .own → d.body.wordParam j = true
  /-- the body can hand back its `&mut` parameters in place -/
  conf : d.body.Conf d.tl = true
  /-- the memory lowering accepts the body -/
  memOk : d.body.memOk = true
  /-- the run's hooks fit the body's calls, reference calls included -/
  hookOk : d.body.HookOkR run
  /-- the body writes only its owned and `&mut` parameters -/
  restr : d.body.Restr d.selfArgs.modeW
  /-- the body's building blocks are lawful -/
  lawful : d.body.Lawful
  /-- the body obeys the borrow rules -/
  frozen : d.body.Frozen
  /-- the body is safe from this environment and world -/
  safe : d.body.safe run.oracle .nil env w
  /-- the program has not halted -/
  notHalted : w.halted = false
  /-- the root block is the function's own block -/
  size : start.root.size = d.frame.data
  /-- the root block and the lent blocks are apart and do not wrap -/
  sep : (Blocks.lending start lent).Sep
  /-- every referent and the result range lie each in one lent block -/
  covers : ∀ a n m, (a, n, m) ∈ d.lentRanges G ext →
    ∃ blk ∈ lent, blk.base.toNat ≤ a ∧ a + n ≤ blk.base.toNat + blk.size
  /-- every writable range is apart from every other range -/
  mutApart : (d.lentRanges G ext).Pairwise fun x y => (x.2.2 || y.2.2) = true → Disj x.1 x.2.1 y.1 y.2.1
  /-- the body uses each slice parameter only through its elements -/
  views : ∀ j e, ext j = some e → d.body.VSafe j d.tl = true
  /-- the frame and memory hold the parameters -/
  params : d.modes.ParamsAt (d.argFrame G) start.heap ext 0 env

/-- The run of a reference function from its own block: a reference function `d`, entered at its
code `refRootCode d` with the root block of `start` as its own block and the facts `RefRootEntry`,
runs while the live blocks stay apart to a state in the Core run's world at most the Core run's
steps later. Unless that world has halted, the state is back at the continuation and holds the
result: its words in the scratch slots from `RX` when the result is one or two words, and
otherwise, when it has bytes, its bytes at the result pointer, which is also in `RA`. Each `&mut`
referent holds the parameter's final value, every byte of a lent block outside the writable
lent ranges is unchanged, and the slots of the referents' addresses still hold them. -/
def lowerRefEntry.Statement : Prop :=
  ∀ (run : RunSetting) (d : RefDef) (start : Start) (lent : List Block) (ext : Nat → Option Nat)
    (env : Env d.params) (G : Frame) (w : World) (k : List Kont) (c : Nat),
    RefRootEntry run d start lent ext env G w →
    let out := d.body.exec run.oracle .nil run.costModel .nil (Hb.of !d.outs.isEmpty) env w
    ReachLG run ⟨refRootCode d, k, G, start.heap, w, c, Blocks.lending start lent⟩ fun s' =>
      s'.world = out.world ∧ s'.clock ≤ c + out.steps ∧
      (out.world.halted = true ∨
        (s'.cur = .skip ∧ s'.kont = k ∧
          (refWordRet d.ret = true → WordsRel d.ret out.val.1 s'.frame RX) ∧
          (resPtr d.ret = true → s'.frame RA = G FR ∧
            Data.reprBytes out.val.1 (rd s'.mem (G FR).toNat d.ret.size)) ∧
          d.modes.OutsAt (d.argFrame G) s'.mem ext 0 out.val.2 ∧
          (∀ a, InLive (Blocks.lending start lent) a → ¬ InR start.root.base.toNat start.root.size a →
            (∀ b n, (b, n, true) ∈ d.lentRanges G ext → ¬ InR b n a) →
            s'.mem (UInt64.ofNat a) = start.heap (UInt64.ofNat a)) ∧
          s'.blocks.lent = lent ∧
          ∀ x ∈ d.modes.mutSlots, s'.frame x = d.argFrame G x))

end Millipede.Flat
