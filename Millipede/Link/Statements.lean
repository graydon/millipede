module

public import Millipede.Target.X64.ExtEntry
public import Millipede.Target.SelCases
public import Millipede.Compile.LowerSound
public import Millipede.Compile.LowerCalls

@[expose] public section

/-!
# The open statements of the link proof under the final calling convention

The link proof relies on one fact stated here, so that the modules that cite it need not import its
proof, and proved in Millipede/Link/SrcRoot.lean. `Flat.lowerEntry.Statement` says that the lowering
of a function whose parameters and result are words, run from the root block of a start as its own
block, reaches the Core result.
-/

namespace Millipede.Flat

/-- The frame `G` holds the words of the parameters `env`, the last parameter's in slot `FR`,
as a call's `callOpsB` lays them out. -/
def EnvWords (G : Frame) : {ps : List Ty} → Env ps → Prop
  | _, .nil => True
  | _, .cons (t := t) (varTypes := ts) v env => WordRel t v (G (FR + ts.length)) ∧ EnvWords G env

/-- The frame shape of a function `body` whose own block starts at `base` and whose parameters are
all words: each parameter in a frame slot, with its reserved bytes in the block. -/
def rootShape {ps : List Ty} {r : Ty} (body : Exp [] ps r) (base : Nat) : FrameShape :=
  { locations := paramLocs body.wordParam ps 0 0
    slotInfo := paramS body.wordParam base ps 0 0 0
    writable := allW ps
    frameBase := base
    frameBytes := (callFrame body).paramBytes + r.size }

/-- The Flat code of a function `body` that returns words, as `calleeOf` builds it. -/
def rootCode {ps : List Ty} {r : Ty} (body : Exp [] ps r) : Stmt :=
  .seq (.block BP) (lowerM body (calleeTm body) (calleeCode body))

/-- The facts at the entry of function `body` run from the root block of `start` with frame `G`,
memory `start.heap`, environment `env` and world `w`. This is proof-only evidence. -/
structure RootEntry (run : RunSetting) {ps : List Ty} {r : Ty} (body : Exp [] ps r) (start : Start)
    (env : Env ps) (G : Frame) (w : World) : Prop where
  /-- every parameter is passed as a word in a frame slot -/
  words : ∀ j, body.wordParam j = true ∨ ps.length ≤ j
  /-- the result is returned as words -/
  wordRet : body.wordRet = true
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
  /-- the root block does not wrap -/
  noWrap : start.root.base.toNat + start.root.size < 2 ^ 64
  /-- the frame holds the parameters' words -/
  frame : EnvWords G env

/-- The lowering of one function run from the root block: a function `body` whose parameters are
all words and whose result is words, entered at its code `rootCode body` with the root block of
`start` as its own block and its parameters' words in its frame, runs while the live blocks stay
apart to a state where it has returned the Core result `exec` as words in its first free slots,
or halted in `exec`'s world. -/
def lowerEntry.Statement : Prop :=
  ∀ (run : RunSetting) {ps : List Ty} {r : Ty} (body : Exp [] ps r) (start : Start) (env : Env ps)
    (G : Frame) (w : World) (k : List Kont) (c : Nat),
    RootEntry run body start env G w →
    ReachLG run ⟨rootCode body, k, G, start.heap, w, c, Blocks.start start⟩
      (MPost ⟨lowerM body (calleeTm body) (calleeCode body), k, G.set BP start.root.base, start.heap,
          w, c, Blocks.any⟩ (Blocks.start start) k
        (TQ (calleeTm body) start.root.base.toNat (callFrame body).paramBytes
          (rootShape body start.root.base.toNat).locations
          (rootShape body start.root.base.toNat).slotInfo r)
        (Prot start.root.base.toNat (rootShape body start.root.base.toNat).frameBytes
          start.root.size (callFrame body).paramBytes ((calleeTm body).dsz r) ps
          (rootShape body start.root.base.toNat).slotInfo (allW ps))
        (body.exec run.oracle .nil run.costModel .nil (calleeTm body).hb env w)
        (SProt (rootShape body start.root.base.toNat).locations (allW ps)))

end Millipede.Flat
