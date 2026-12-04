module

public import Millipede.Link.Statements
public import Millipede.Compile.LowerPadCanon

@[expose] public section

/-!
# The exit stores of an export by value through the result pointer

An export whose parameters are words and whose result comes back through the result pointer is
compiled as the callee of a plain call: it saves the pointer, runs its body and copies the
result through the pointer, which it returns in `RA`. The module front appends the stores that zero
the result's padding through `RA`, so the export leaves the encoding of its result in its caller's
memory. `PadExitVal.Statement` says what that code does, and it is open: it needs a run of the
plain callee's `sretBody` from its own block, which only reference callees have
(`sretBody_sim`), and then the store lemmas of `padExit_end`.
-/

namespace Millipede.Flat

/-- The code of an export by value whose result goes through the result pointer: the callee code
that a plain call makes, then the stores that zero the result's padding through `RA`. -/
def valExportCode {ps : List Ty} {r : Ty} (body : Exp [] ps r) : Stmt :=
  .seq (.block BP)
    (.seq (sretBody ps.length ((callFrame body).paramBytes - 8) (callFrame body).paramBytes r.size
        (lowerM body (calleeTm body) (calleeCode body)))
      (seqAll (padStores (Shape.padBits r.data.shape) (.slot RA))))

/-- The facts at the entry of an export by value `body` whose result goes through the result
pointer, run from the root block of `start` with the blocks `lent` lent by the caller, frame `G`
holding the result pointer in slot `FR` and the parameters' words after it, environment `env` and
world `w`. This is proof-only evidence. -/
structure ValSretEntry (run : RunSetting) {ps : List Ty} {r : Ty} (body : Exp [] ps r) (start : Start)
    (lent : List Block) (env : Env ps) (G : Frame) (w : World) : Prop where
  /-- every parameter is passed as a word in a frame slot -/
  words : ∀ j, body.wordParam j = true ∨ ps.length ≤ j
  /-- the result goes through the result pointer -/
  sret : body.wordRet = false
  /-- the memory lowering accepts the body -/
  memOk : body.memOk = true
  /-- the run's hooks fit the body's calls -/
  hookOk : body.HookOk run
  /-- the body writes only its parameters -/
  restr : body.Restr (allW ps)
  /-- the body's building blocks are lawful -/
  lawful : body.Lawful
  /-- the body obeys the borrow rules -/
  frozen : body.Frozen
  /-- the body is safe from this environment and world -/
  safe : body.safe run.oracle .nil env w
  /-- the program has not halted -/
  notHalted : w.halted = false
  /-- the root block is the function's own block -/
  size : start.root.size = (callFrame body).data
  /-- the root block and the lent blocks are apart and do not wrap -/
  sep : (Blocks.lending start lent).Sep
  /-- the result range lies in one lent block -/
  covers : ∃ blk ∈ lent, blk.base.toNat ≤ (G FR).toNat ∧
    (G FR).toNat + r.size ≤ blk.base.toNat + blk.size
  /-- the frame holds the parameters' words after the result pointer -/
  frame : EnvWords (shiftFrame ps.length G) env

/-- The export by value `valExportCode body`, entered with the facts `ValSretEntry`, runs while the
live blocks stay apart to a state in the Core run's world at most the Core run's steps later.
Unless that world has halted, the state is back at the continuation, the result pointer is in `RA`,
the result range represents the result and holds its encoding when the result type is built with
padding at fixed offsets, and every byte of a lent block outside the result range is unchanged.
Open: it needs a run of the plain callee's `sretBody` from its own block. -/
def PadExitVal.Statement : Prop :=
  ∀ (run : RunSetting) {ps : List Ty} {r : Ty} (body : Exp [] ps r) (start : Start) (lent : List Block)
    (env : Env ps) (G : Frame) (w : World) (k : List Kont) (c : Nat),
    ValSretEntry run body start lent env G w →
    let out := body.exec run.oracle .nil run.costModel .nil (calleeTm body).hb env w
    ReachLG run ⟨valExportCode body, k, G, start.heap, w, c, Blocks.lending start lent⟩ fun s' =>
      s'.world = out.world ∧ s'.clock ≤ c + out.steps ∧
      (out.world.halted = true ∨
        (s'.cur = .skip ∧ s'.kont = k ∧ s'.frame RA = G FR ∧
          Data.reprBytes out.val (rd s'.mem (G FR).toNat r.size) ∧
          (r.Built → r.data.shape.padStatic = true → rd s'.mem (G FR).toNat r.size = Data.encodeBytes out.val) ∧
          (∀ a, InLive (Blocks.lending start lent) a → ¬ InR start.root.base.toNat start.root.size a →
            ¬ InR (G FR).toNat r.size a → s'.mem (UInt64.ofNat a) = start.heap (UInt64.ofNat a)) ∧
          s'.blocks.lent = lent))

end Millipede.Flat
