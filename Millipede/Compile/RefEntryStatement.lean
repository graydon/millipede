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
other byte outside the function's own block keeps its value.

The facts at the entry are `RefRootEntry`. Every owned parameter is a word, a reference parameter's
word is the address of its referent, and the referents lie in the lent blocks with every `&mut`
referent apart from every other referent. The statement covers results without a result pointer
(`resPtr` false) and reference parameters passed as addresses of whole values.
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

/-- The address ranges of the referents of the reference parameters, each with whether it is
`&mut`, read from the parameter words in frame `G`, where the last parameter's word is in slot
`FR` as `callOpsR` lays them out. -/
def _root_.Millipede.RModes.refRanges (G : Frame) : {ps os : List Ty} → RModes ps os → List (Nat × Nat × Bool)
  | _, _, .nil => []
  | _, _, .own m => m.refRanges G
  | _, _, .shr (t := t) (ps := ts) m => ((G (FR + ts.length)).toNat, t.size, false) :: m.refRanges G
  | _, _, .mut (t := t) (ps := ts) m => ((G (FR + ts.length)).toNat, t.size, true) :: m.refRanges G

/-- The frame `G` and memory `h` hold the parameters `env`: an owned parameter's value is the word
in its frame slot, and a reference parameter's slot holds the address of bytes that represent its
value. -/
def _root_.Millipede.RModes.ParamsAt (G : Frame) (h : Heap) : {ps os : List Ty} → RModes ps os → Env ps → Prop
  | _, _, .nil, .nil => True
  | _, _, .own (t := t) (ps := ts) m, .cons v env => WordRel t v (G (FR + ts.length)) ∧ m.ParamsAt G h env
  | _, _, .shr (t := t) (ps := ts) m, .cons v env =>
    (∃ B, Data.reprBytes v B ∧ rd h (G (FR + ts.length)).toNat t.size = B) ∧ m.ParamsAt G h env
  | _, _, .mut (t := t) (ps := ts) m, .cons v env =>
    (∃ B, Data.reprBytes v B ∧ rd h (G (FR + ts.length)).toNat t.size = B) ∧ m.ParamsAt G h env

/-- Memory `h` holds the final values `vs` of the `&mut` parameters at their referents, whose
addresses are in the frame `G`. -/
def _root_.Millipede.RModes.OutsAt (G : Frame) (h : Heap) : {ps os : List Ty} → RModes ps os → (Ty.tup os).carrier → Prop
  | _, _, .nil, _ => True
  | _, _, .own m, vs => m.OutsAt G h vs
  | _, _, .shr m, vs => m.OutsAt G h vs
  | _, _, .mut (t := t) (ps := ts) m, vs =>
    (∃ B, Data.reprBytes vs.1 B ∧ rd h (G (FR + ts.length)).toNat t.size = B) ∧ m.OutsAt G h vs.2

/-- The block state of a run from the root block of `start` that may also reach the blocks `lent`.
-/
def Blocks.lending (start : Start) (lent : List Block) : Blocks := { Blocks.start start with lent := lent }

/-- The facts at the entry of the reference function `d` run from the root block of `start`, with
the blocks `lent` lent by the caller, frame `G`, environment `env` and world `w`. This is proof-only
evidence. -/
structure RefRootEntry (run : RunSetting) (d : RefDef) (start : Start) (lent : List Block)
    (env : Env d.params) (G : Frame) (w : World) : Prop where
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
  covers : ∀ a n m, (a, n, m) ∈ d.modes.refRanges G → (Blocks.lending start lent).Covers a (a + n)
  /-- every `&mut` referent is apart from every other referent -/
  mutApart : ∀ (i j a n b m : Nat) (mb : Bool), i ≠ j → (d.modes.refRanges G)[i]? = some (a, n, true) →
    (d.modes.refRanges G)[j]? = some (b, m, mb) → Disj a n b m
  /-- the frame and memory hold the parameters -/
  params : d.modes.ParamsAt G start.heap env

/-- The run of a reference function from its own block: a reference function `d` whose result has
no result pointer, entered at its code `refRootCode d` with the root block of `start` as its own
block and the facts `RefRootEntry`, runs while the live blocks stay apart to a state in the Core
run's world at most the Core run's steps later. Unless that world has halted, the state is back
at the continuation, the result's words are in the scratch slots from `RX` when the result is one
or two words, each `&mut` referent holds the parameter's final value, and every byte outside the
root block and the `&mut` referents is unchanged. -/
def lowerRefEntry.Statement : Prop :=
  ∀ (run : RunSetting) (d : RefDef) (start : Start) (lent : List Block) (env : Env d.params)
    (G : Frame) (w : World) (k : List Kont) (c : Nat),
    RefRootEntry run d start lent env G w →
    let out := d.body.exec run.oracle .nil run.costModel .nil (Hb.of !d.outs.isEmpty) env w
    ReachLG run ⟨refRootCode d, k, G, start.heap, w, c, Blocks.lending start lent⟩ fun s' =>
      s'.world = out.world ∧ s'.clock ≤ c + out.steps ∧
      (out.world.halted = true ∨
        (s'.cur = .skip ∧ s'.kont = k ∧
          (refWordRet d.ret = true → WordsRel d.ret out.val.1 s'.frame RX) ∧
          d.modes.OutsAt G s'.mem out.val.2 ∧
          (∀ a, a < 2 ^ 64 → ¬ InR start.root.base.toNat start.root.size a →
            (∀ b n, (b, n, true) ∈ d.modes.refRanges G → ¬ InR b n a) →
            s'.mem (UInt64.ofNat a) = start.heap (UInt64.ofNat a)) ∧
          s'.blocks.lent = lent))

end Millipede.Flat
