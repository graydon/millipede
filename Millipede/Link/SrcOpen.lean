module

public import Millipede.Link.SrcRet
public import Millipede.Link.FlatOpen

@[expose] public section

/-!
# One call of an import in the open semantics

A module's open semantics, in Lin and in Flat, runs a call of an import in one step, which writes
the meaning's result words to the caller's destination slots and takes the memory and the world
from the meaning's outcome. When the import is a compiled export of some source (`ImpSrc`) and the
call's argument words meet the source precondition, that outcome leaves the caller where a call of
the callee's Core function leaves it: the world is the Core result's world, no byte outside the
callee's scratch memory changes, and the Core value is where the lowering's return convention puts
it. This is the fact the call case of a simulation of the importer's Core body needs about an
import call.

Theorem map:
- `ExportSrc.RetAt.writes`: an outcome that holds a value by the return convention, written to a
  frame from slot `d`, holds the value in the frame's slots from `d` when the export returns words,
  and leaves the frame as it was otherwise, from `Frame.writes_at` and `Frame.writes_out`.
- `ImpSrc.exec_post`: a call of such an import meets the import's precondition and its outcome
  meets `ImpCallPost`, from `ImpSrc.pre`, `ImpSrc.core` and
  `ExportSrc.RetAt.writes`.
-/

namespace Millipede.Comp.X64

open Millipede.Flat

/-- The caller's frame `f'` after the call of an export with source `src` that returned the words of
outcome `out` into slots from `d` of frame `f`, and memory `bytes`, hold the value `v` where the
caller reads it: the result's slots from `d` when the export returns words, every slot outside them
unchanged, and otherwise the same frame and the value's bytes just above the parameters of the
callee's region at `base`. This is proof-only evidence. -/
def ExportSrc.ResultIn (src : ExportSrc) (base d : Nat) (v : src.fn.ret.carrier) (f f' : Frame)
    (bytes : Heap) : Prop :=
  if src.retsWords then
    WordsRel src.fn.ret v f' d ∧ ∀ x, (x < d ∨ d + src.fn.ret.slotN ≤ x) → f' x = f x
  else f' = f ∧ Data.reprBytes v (rd bytes (base + (callFrame src.fn.body).paramBytes) src.fn.ret.size)

/-- An outcome that holds value `v` by the return convention, with its words written into frame `f`
from slot `d`, leaves the value where the caller reads it (`ExportSrc.ResultIn`). -/
theorem ExportSrc.RetAt.writes {src : ExportSrc} {base : Nat} {v : src.fn.ret.carrier} {out : Outcome}
    (hr : src.RetAt base v out) (f : Frame) (d : Nat) :
    src.ResultIn base d v f (f.writes d out.rets) out.bytes := by
  unfold ExportSrc.RetAt at hr
  unfold ExportSrc.ResultIn
  by_cases hc : src.retsWords = true
  · -- words: slot `d + j` of the written frame is word `j` of the outcome
    simp only [hc, ite_true] at hr ⊢
    obtain ⟨hl, B, hB, hW⟩ := hr
    refine ⟨⟨B, hB, wordsAt_iff.2 fun j hj => ?_⟩, fun x hx => Frame.writes_out _ _ _ _ (by rw [hl]; exact hx)⟩
    rw [Frame.writes_at _ _ _ _ (by rw [hl]; exact hj)]
    have := wordsAt_iff.1 hW j hj
    rw [Nat.zero_add] at this
    rw [← this]; rfl
  · -- memory: no words are written
    simp only [hc, Bool.false_eq_true, ite_false] at hr ⊢
    obtain ⟨hn, hb⟩ := hr
    rw [hn]
    exact ⟨rfl, hb⟩

/-- The outcome `out` of a call of an import with source `src`, made from frame `f`, memory `h` and
world `w` with argument words that meet the source precondition and denote the environment `env`,
leaves the caller where a call of the Core function does once a step writes the outcome's result
words to `f` from slot `d` and takes its memory and world, as both the open Lin step `Imp.exec`
and the open Flat step `Imp.flatExec` do. This is proof-only evidence. -/
structure ImpCallPost (src : ExportSrc) (base need : Nat) (oracle : Oracle) (env : Env src.fn.params)
    (d : Nat) (f : Frame) (h : Heap) (w : World) (out : Outcome) : Prop where
  /-- the world is the Core result's world -/
  world : out.world = (src.fn.body.denote oracle .nil env w).2
  /-- no byte outside the callee's scratch memory changes -/
  keeps : ∀ a : UInt64, (a.toNat < base ∨ base + need ≤ a.toNat) → out.bytes a = h a
  /-- in a running world, the Core value is where the caller reads it -/
  result : out.world.halted = false →
    src.ResultIn base d (src.fn.body.denote oracle .nil env w).1 f (f.writes d out.rets) out.bytes

/-- A call of an import that is a compiled export with source `src`, made from frame `f`, memory
`h` and a running world `w` with argument words that are C's order of words `ws` meeting the source
precondition, followed by the region base, meets the import's precondition, and the import's
outcome leaves the caller where a call of the Core function from an environment the words denote
does (`ImpCallPost`). The import's contract gives the precondition (`ImpSrc.pre`) and the outcome
(`ImpSrc.core`), and `ExportSrc.RetAt.writes` reads the result in the written frame. -/
theorem ImpSrc.exec_post {D : UInt64} {M : Nat} {src : ExportSrc} {need : Nat} {im : Imp}
    (hI : ImpSrc D M src need im) (oracle : Oracle) {f : Frame} {h : Heap} {w : World}
    (hw : w.halted = false) {args : List Operand} {ws : List UInt64} {base : UInt64}
    (hargs : args.map (Operand.eval f) = cArgWords src.kinds ws ++ [base])
    (hpre : SrcPre src D M (base.toNat, need) ws h) {env : Env src.fn.params}
    (henv : ArgsDenote D M h env src.kinds (ws.take src.words)) (d : Nat) :
    im.pre oracle D (args.map (Operand.eval f)) h w ∧
      ImpCallPost src base.toNat need oracle env d f h w (im.mean oracle D (args.map (Operand.eval f)) h w) := by
  have hc := hI.core oracle ws base h w env hpre henv hw
  rw [← hargs] at hc
  refine ⟨hargs ▸ hI.pre oracle ws base h w hpre, ⟨hc.world, hc.keeps, ?_⟩⟩
  intro hrun
  exact (hc.rets hrun).writes f d
