module

public import Millipede.Target.X64.ExtEntry
public import Millipede.Target.SelCases
public import Millipede.Compile.LowerSound
public import Millipede.Compile.LowerCalls

@[expose] public section

/-!
# The open statements of the link proof under the final calling convention

The link proof composes modules that each call the others by the C ABI. It rests on two facts that
are stated here, so that the modules that cite them need not import their proofs, and proved in
Millipede/Link/X64Call.lean and SrcRoot.lean.

- `X64.CallExt.Statement`: a function of the selected program entered by an outside caller runs
  along its Lin run, which starts from the function's own block placed by `Conv.startOf` at
  `extRootWord`, with the stack oracle of the machine run from the entry, to the end `ExtEnd`.
- `Flat.lowerEntry.Statement`: the lowering of a function whose parameters and result are words,
  run from the root block of a start as its own block, reaches the Core result.

Each statement is checked on a concrete instance where its parts are decidable.
-/

namespace Millipede.X64

open Sel

/-- A call of function `g` of the selected program under the standard convention from outside the
program. From an `ExtEntry` state, whenever the Lin run of `g` from a frame that agrees with the
location registers on every location live at `g`'s entry, the bytes of memory and the world, and
the start rooted at `g`'s own block at word `extRootWord` with the stack oracle of the program's
machine run from the entry, reaches `ret` with nothing suspended or halts, the machine runs to the
end that `ExtEnd` describes. Every state of the run is within the stack bound, and the machine
executes at most `g`'s entry sequence, the certified potential of `g`'s entry, the Lin clock and
eight more instructions. -/
def CallExt.Statement : Prop :=
  ∀ (k c : Nat) (mb : Sel.Flags) (lf : RegAlloc.LiveFn) (P : Lin.Prog) (A : Asm.Prog arch)
    (symTab : String → Option UInt64) (lo N g : Nat) (fn : Lin.Fn) (costModel : CostModel)
    (Ct : Sel.Cert) (v : Int) (oracle : Oracle) (m₀ : State) (fr : Flat.Frame) (d : Nat)
    (s : Lin.State) (cy : Nat),
    KC k c → SelectedWith k c mb lf P A → P.Wf → (∀ g, Sel.HasCode P g) →
    Sel.budgetOk (counts k c mb (lf.live P)) costModel P Ct = true →
    P.funs[g]? = some fn → (Lin.needs (frameModel.words k c) P.funs).getD g 0 ≤ 8 * N →
    Ct g 0 = some v → ExtEntry k c mb P A symTab lo N g m₀ →
    (∀ x, RegAlloc.Live.liveIn (lf.live P) g 0 x = true → x < k + c ∧ fr x = m₀.regs.gpr (loc k x)) →
    let ra := word m₀.mem lo (N - 1)
    let regs := fun x => m₀.regs.gpr (keptReg x)
    let C := conv k c mb {} (.ext g ra regs) lf
    (Lin.sem costModel P).run oracle ⟨g, 0, fr, [], m₀.mem.bytes, m₀.world, 0,
        Blocks.start (C.startOf P lo g (Sel.ownRun linux C P A symTab oracle m₀).oracle m₀.mem.bytes
          (extRootWord k c P g N))⟩ d = some s →
    (s.world.halted = true ∨ ∃ fn, s.stack = [] ∧ P.funs[s.fn]? = some fn ∧ fn.code[s.pc]? = some .ret) →
    ∃ e t, M.run oracle (m₀, cy) e = some t ∧
      (t.2 : Int) ≤ cy + ((entryIs (abiW k c fn) (saveBase k c fn) (Sel.abiSaveList k P fn)).length) + v + s.clock + 8 ∧
      RunAll oracle (SpBound C P lo N) (m₀, cy) e ∧
      ExtEnd k c mb P lo N g ra regs s t.1

/-- An export of 24 data bytes and an 8-location frame, called from outside a program whose entry
is another function. -/
def extDemo : Lin.Prog :=
  { funs := [{ name := "main", frame := 0, code := [.ret], ret := [] },
             { name := "x", frame := 8, code := [.ret], ret := [], data := 24 }], main := 0 }

/-- The export's frame ends just below the saved frame-pointer word `N - 2` of a 64-word window,
and its block of 24 bytes, at word `extRootWord + dataOff`, lies inside that frame. -/
example : extRootWord 3 2 extDemo 1 64 + abiW 3 2 (calleeFn extDemo 1) = 62 ∧
    8 * (extRootWord 3 2 extDemo 1 64 + dataOff 3 2 (calleeFn extDemo 1)) + 24 ≤
      8 * (extRootWord 3 2 extDemo 1 64 + abiW 3 2 (calleeFn extDemo 1)) := by decide

/-- The start rooted at the export has the export's block as its root block, at the frame's data
words, with its `below` at the frame word. -/
example (so : StackOracle) (h : Flat.Heap) :
    ((conv 3 2 {}).startOf extDemo 0 1 so h (extRootWord 3 2 extDemo 1 64)).root =
      ⟨Sel.wa 0 (extRootWord 3 2 extDemo 1 64 + dataOff 3 2 (calleeFn extDemo 1)), 24,
        Sel.wa 0 (extRootWord 3 2 extDemo 1 64)⟩ := rfl

end Millipede.X64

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
