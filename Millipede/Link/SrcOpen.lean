module

public import Millipede.Link.SrcRet

@[expose] public section

/-!
# One call of an import in the open semantics

A module's open semantics runs a call of an import in one step, which writes the meaning's result
words to the caller's destination slots and takes the memory and the world from the meaning's
outcome. When the import is a compiled export of some source (`ImpSrc`) and the call's argument
words meet the source precondition, that step leaves the caller where a call of the callee's Core
function leaves it: the world is the Core result's world, no byte outside the callee's scratch
memory changes, and the Core value is where the lowering's return convention puts it. This is the
fact the call case of a simulation of the importer's Core body needs about an import call.

Theorem map:
- `ExportSrc.RetAt.writes`: an outcome that holds a value by the return convention, written to a
  frame from slot `d`, holds the value in the frame's slots from `d` when the export returns words,
  and leaves the frame as it was otherwise, from `Frame.writes_at` and `Frame.writes_out`.
- `ImpSrc.exec_post`: the open step of a call of such an import meets the import's precondition
  and ends in a state meeting `ImpCallPost`, from `ImpSrc.pre`, `ImpSrc.core` and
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

/-- The state `s'` after a call of an import with source `src` from state `s`, whose argument words
meet the source precondition and denote the environment `env`, is where a call of the Core function
leaves the caller. This is proof-only evidence. -/
structure ImpCallPost (src : ExportSrc) (base need : Nat) (oracle : Oracle) (env : Env src.fn.params)
    (d : Nat) (s s' : Lin.State) : Prop where
  /-- the call steps past the call instruction in the same function and stack -/
  next : s'.fn = s.fn ∧ s'.pc = s.pc + 1 ∧ s'.stack = s.stack
  /-- the world is the Core result's world -/
  world : s'.world = (src.fn.body.denote oracle .nil env s.world).2
  /-- no byte outside the callee's scratch memory changes -/
  keeps : ∀ a : UInt64, (a.toNat < base ∨ base + need ≤ a.toNat) → s'.mem a = s.mem a
  /-- in a running world, the Core value is where the caller reads it -/
  result : s'.world.halted = false →
    src.ResultIn base d (src.fn.body.denote oracle .nil env s.world).1 s.frame s'.frame s'.mem

/-- A call of an import that is a compiled export with source `src`, made in a running state `s`
with argument words that are C's order of words `ws` meeting the source precondition, followed by
the region base, meets the import's precondition, and its open step `Imp.exec` ends in a state
where a call of the Core function from an environment the words denote leaves the caller
(`ImpCallPost`). The import's contract gives the precondition (`ImpSrc.pre`) and the outcome
(`ImpSrc.core`), and `ExportSrc.RetAt.writes` reads the result in the written frame. -/
theorem ImpSrc.exec_post {D : UInt64} {M : Nat} {src : ExportSrc} {need : Nat} {im : Imp}
    (hI : ImpSrc D M src need im) (oracle : Oracle) {s : Lin.State} (hw : s.world.halted = false)
    {args : List Operand} {ws : List UInt64} {base : UInt64}
    (hargs : args.map (Operand.eval s.frame) = cArgWords src.kinds ws ++ [base])
    (hpre : SrcPre src D M (base.toNat, need) ws s.mem) {env : Env src.fn.params}
    (henv : ArgsDenote D M s.mem env src.kinds (ws.take src.words)) (d : Nat) :
    im.pre oracle D (args.map (Operand.eval s.frame)) s.mem s.world ∧
      ImpCallPost src base.toNat need oracle env d s (im.exec D oracle args d s) := by
  have hc := hI.core oracle ws base s.mem s.world env hpre henv hw
  rw [← hargs] at hc
  refine ⟨hargs ▸ hI.pre oracle ws base s.mem s.world hpre, ⟨⟨rfl, rfl, rfl⟩, hc.world, hc.keeps, ?_⟩⟩
  intro hrun
  exact (hc.rets hrun).writes s.frame d
