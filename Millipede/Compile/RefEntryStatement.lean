module

public import Millipede.Compile.RefDef
public import Millipede.Compile.LowerSound

@[expose] public section

/-!
# The code of a function with reference parameters, run from its own block

A function with reference parameters that a C caller or another module enters runs the code that
each of its call sites makes for it: the callee sets `BP` to its own block, runs its body in the
tail mode `callTl`, which hands every `&mut` parameter back in place, and loads its result into the
scratch slots from `RX` when the result is one or two words. `refRootCode` is that code for a
`RefDef`. `lowerRefEntry.Statement` says what it does when it runs from the root block of a start,
with the referents of its reference parameters in blocks that the caller lends: it returns the
declared result as words, each `&mut` referent then holds the parameter's final value, and every
other byte of the lent blocks keeps its value. `Flat.lowerRefEntry` proves it.

The facts at the entry are `RefRootEntry`. Every owned parameter is a word, a reference parameter's
word is the address of its referent, and the referents lie in the lent blocks with every `&mut`
referent apart from every other referent. The statement covers results without a result pointer
(`resPtr` false). A reference parameter is a whole value or a slice, and the extent `ext j` of
parameter `j` is `none` for a whole value and the bytes of the viewed cells for a slice, which a
C caller passes as a cell count beside the address. The body uses a slice only through its
elements, so the bytes past its extent belong to others.
-/

namespace Millipede.Flat

/-- The code of a reference function as its call sites make it, when its result has no result
pointer: `.block BP`, the body in its tail mode, and the load of a word result into the scratch
slots from `RX`. -/
def refRootCode (d : RefDef) : Stmt :=
  let code := lowerM d.body d.tl ⟨d.frame.paramLocs, d.frame.paramBytes + d.ret.size, d.frame.paramBytes⟩
  .seq (.block BP)
    (if refWordRet d.ret then .seq code (ldSlots (scalarWidth d.ret.size) RX (.slot BP) d.frame.paramBytes d.ret.slotN)
     else code)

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

/-- The facts at the entry of the reference function `d` run from the root block of `start`, with
the blocks `lent` lent by the caller, the extents `ext` of the reference parameters, frame `G`,
environment `env` and world `w`. This is proof-only
evidence. -/
structure RefRootEntry (run : RunSetting) (d : RefDef) (start : Start) (lent : List Block)
    (ext : Nat → Option Nat) (env : Env d.params) (G : Frame) (w : World) : Prop where
  /-- every owned parameter is passed as a word in a frame slot -/
  ownWords : ∀ j, d.modes.kinds[j]? = some .own → d.body.wordParam j = true
  /-- the result has no result pointer -/
  noResPtr : resPtr d.ret = false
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
  /-- every referent lies in one lent block -/
  covers : ∀ a n m, (a, n, m) ∈ d.modes.refRanges G ext 0 →
    ∃ blk ∈ lent, blk.base.toNat ≤ a ∧ a + n ≤ blk.base.toNat + blk.size
  /-- every `&mut` referent is apart from every other referent -/
  mutApart : (d.modes.refRanges G ext 0).Pairwise fun x y => (x.2.2 || y.2.2) = true → Disj x.1 x.2.1 y.1 y.2.1
  /-- the body uses each slice parameter only through its elements -/
  views : ∀ j e, ext j = some e → d.body.VSafe j d.tl = true
  /-- the frame and memory hold the parameters -/
  params : d.modes.ParamsAt G start.heap ext 0 env

/-- The run of a reference function from its own block: a reference function `d` whose result has
no result pointer, entered at its code `refRootCode d` with the root block of `start` as its own
block and the facts `RefRootEntry`, runs while the live blocks stay apart to a state in the Core
run's world at most the Core run's steps later. Unless that world has halted, the state is back
at the continuation, the result's words are in the scratch slots from `RX` when the result is one
or two words, each `&mut` referent holds the parameter's final value, and every byte of a lent
block outside the `&mut` referents is unchanged. -/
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
          d.modes.OutsAt G s'.mem ext 0 out.val.2 ∧
          (∀ a, InLive (Blocks.lending start lent) a → ¬ InR start.root.base.toNat start.root.size a →
            (∀ b n, (b, n, true) ∈ d.modes.refRanges G ext 0 → ¬ InR b n a) →
            s'.mem (UInt64.ofNat a) = start.heap (UInt64.ofNat a)) ∧
          s'.blocks.lent = lent))

end Millipede.Flat
