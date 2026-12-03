module

public import Millipede.Link.FlatOpen
public import Millipede.Link.LinkShape

@[expose] public section

/-!
# A placement of an export's blocks from its stack bound

An export's domain asks for some placement of its blocks under which the open run keeps them apart
(`OApartWhile`). This file builds one from the export's stack bound. The stack oracle `zeroGap`
places each callee's block directly below its caller's `below` and puts the callee's own `below` at
its base, so the blocks of a run fill the stack downward from the root with no gaps. Every state of
an open run then has its non-root blocks within its stack depth below the root, and the depth stays
within the entry function's bound (`odepth_le`), which a compiled export keeps within
`Mod.maxStack`, so a root at `Mod.maxStack` leaves room for every block.

Theorem map:
- `ZInv.step`: one step of the open run keeps the blocks chained below the root (`ZChain`) when the
  next state's depth is within the root's address.
- `zinv_run` gives `oapart_zeroGap`: from an entry whose bound is within the root's address, every
  state of the open run keeps its blocks apart, also after the push of an import's block within the
  import's stack.
- `Part.placement`: an export of a compiled module has a placement whose open run keeps its blocks
  apart, from `Part.sig_stack_le`.
-/

namespace Millipede.Comp.X64

open Lin (State Act Instr)
open Flat (Operand Frame Heap)
open Millipede.Mod (viewP)

/-- The stack oracle with gap and drop zero: each callee's block lies directly below its caller's
`below`, and the callee's own `below` is its base. -/
def zeroGap : StackOracle := fun _ => ⟨0, fun _ => 0, 0⟩

/-- The data bytes of function `f` of `P`, the size of the block that a call of `f` places. -/
def dataOf (P : Lin.Prog) (f : Nat) : Nat := (P.funs[f]?.map (·.data)).getD 0

/-- The frame bytes of the functions `fs` of `P` together. -/
def fbSum (frameModel : FrameModel) (P : Lin.Prog) (fs : List Nat) : Nat :=
  (fs.map (P.frameBytes frameModel)).sum

/-- The live blocks `bs`, innermost first, of the activations of the functions `fs` of `P`, placed
by `zeroGap` below a root block at address `top` that ends at or below `hi`. Each block but the root
holds its function's data bytes and ends at its caller's `below`, its `below` is its base, and the
stack below the root down to its `below` is within the frame bytes of its activation and the ones
it is called from. This is proof-only evidence. -/
def ZChain (frameModel : FrameModel) (P : Lin.Prog) (top hi : Nat) : List Block → List Nat → Prop
  | [x], [_] => x.below = x.base ∧ x.base.toNat = top ∧ top + x.size ≤ hi
  | x :: y :: bs, f :: g :: fs => x.size = dataOf P f ∧ x.below = x.base ∧
      x.base.toNat + x.size = y.below.toNat ∧ top ≤ x.below.toNat + fbSum frameModel P (f :: g :: fs) ∧
      ZChain frameModel P top hi (y :: bs) (g :: fs)
  | _, _ => False

/-- The innermost block of a chain has the stack from its `below` up to the root within the frame
bytes of the activations. -/
theorem ZChain.head {frameModel : FrameModel} {P : Lin.Prog} {top hi : Nat} {x : Block} :
    ∀ {bs : List Block} {fs : List Nat}, ZChain frameModel P top hi (x :: bs) fs →
      top ≤ x.below.toNat + fbSum frameModel P fs
  | [], [_], h => by rw [h.1, h.2.1]; omega
  | _ :: _, _ :: _ :: _, h => h.2.2.2.1
  | [], [], h | [], _ :: _ :: _, h | _ :: _, [], h | _ :: _, [_], h => h.elim

/-- The blocks of a chain are nested in the stack `[0, hi)`. -/
theorem ZChain.nested {frameModel : FrameModel} {P : Lin.Prog} {top hi : Nat} :
    ∀ {bs : List Block} {fs : List Nat}, ZChain frameModel P top hi bs fs → NestedList 0 hi bs
  | [_], [_], h => ⟨Nat.le_of_eq (congrArg UInt64.toNat h.1), Nat.zero_le _, by rw [h.2.1]; exact h.2.2⟩
  | _ :: _ :: _, _ :: _ :: _, h => ⟨Nat.le_of_eq (congrArg UInt64.toNat h.2.1), Nat.zero_le _, Nat.le_of_eq h.2.2.1,
      ZChain.nested h.2.2.2.2⟩
  | [], _, h | [_], [], h | [_], _ :: _ :: _, h | _ :: _ :: _, [], h | _ :: _ :: _, [_], h => h.elim

/-- The block state of `s` is placed by `zeroGap`, lends no block, and chains its live blocks
below the root at `top` for the activations of `s`. This is proof-only evidence. -/
def ZInv (frameModel : FrameModel) (P : Lin.Prog) (top hi : Nat) (s : State) : Prop :=
  s.blocks.oracle = zeroGap ∧ s.blocks.lent = [] ∧
    ZChain frameModel P top hi s.blocks.live (s.fn :: s.stack.map (·.fn))

/-- A state's depth is the frame bytes of its activations. -/
theorem depth_eq_fbSum (frameModel : FrameModel) (P : Lin.Prog) (s : State) :
    s.depth frameModel P = fbSum frameModel P (s.fn :: s.stack.map (·.fn)) := by
  simp [Lin.State.depth, fbSum, List.map_map, Function.comp_def]

/-- A function's data bytes are within its frame bytes. -/
theorem dataOf_le (frameModel : FrameModel) (P : Lin.Prog) (f : Nat) :
    dataOf P f ≤ P.frameBytes frameModel f := by
  unfold dataOf Lin.Prog.frameBytes
  cases P.funs[f]? with
  | none => simp
  | some fn => have := fn.data_le_dataW; simp only [Option.map_some, Option.getD_some]; omega

/-- Subtracting a number at most `a` from `a` does not wrap. -/
theorem toNat_sub_ofNat {a : UInt64} {n : Nat} (h : n ≤ a.toNat) :
    (a - UInt64.ofNat n).toNat = a.toNat - n := by
  have := a.toNat_lt
  have hn : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hn]; exact h), hn]

/-- One step of the open run keeps the blocks chained below the root, when the next state's stack
depth is within the root's address. A call places the callee's block directly below the caller's
`below`, which the depth leaves room for, and a return drops the innermost block. -/
theorem ZInv.step {costModel : CostModel} {frameModel : FrameModel} {P : Lin.Prog} {I : List Imp}
    {oracle : Oracle} {top hi : Nat} {s s' : State} (hs : ZInv frameModel P top hi s)
    (h : ostep costModel P I oracle s = some s') (hd : s'.depth frameModel P ≤ top) :
    ZInv frameModel P top hi s' := by
  unfold ostep at h
  split at h
  · cases h; exact hs
  · split at h
    · -- a call of an import counts a call and keeps the blocks
      cases h; exact hs
    · unfold Lin.step at h
      split at h
      · cases h; exact hs
      · split at h
        · cases h
        · rename_i fn hf
          split at h
          · cases h
          · rename_i i hcode
            split at h
            · rename_i hmo
              clear hmo
              cases i <;> simp only [Lin.exec, Option.some.injEq] at h
              case call g args d =>
                -- the callee's block lies directly below the caller's `below`
                subst h
                obtain ⟨ho, hl, hc⟩ := hs
                have hhead := ZChain.head hc
                rw [depth_eq_fbSum] at hd
                simp only [fbSum, List.map_cons, List.sum_cons] at hd hhead
                have hown := dataOf_le frameModel P g
                have hgap : (s.blocks.oracle s.blocks.calls) = ⟨0, fun _ => 0, 0⟩ := by rw [ho]; rfl
                have hlt := s.blocks.cur.below.toNat_lt
                have hbase : (s.blocks.calleeBase (dataOf P g)).toNat =
                    s.blocks.cur.below.toNat - dataOf P g := by
                  simp only [Blocks.calleeBase, Fill.calleeBase, hgap, clampGap, Nat.zero_min,
                    Nat.max_zero]
                  exact toNat_sub_ofNat (by omega)
                refine ⟨ho, hl, ?_⟩
                show ZChain frameModel P top hi
                  (⟨_, _, _⟩ :: s.blocks.cur :: s.blocks.saved) (g :: s.fn :: s.stack.map (·.fn))
                simp only [hgap]
                refine ⟨rfl, by show _ - UInt64.ofNat 0 = _; simp, ?_, ?_, hc⟩
                · show (s.blocks.calleeBase (dataOf P g)).toNat + dataOf P g = _
                  omega
                · show top ≤ (s.blocks.calleeBase (dataOf P g) - UInt64.ofNat 0).toNat + fbSum frameModel P _
                  rw [show s.blocks.calleeBase (dataOf P g) - UInt64.ofNat 0 = s.blocks.calleeBase (dataOf P g) by
                    simp]
                  simp only [fbSum, List.map_cons, List.sum_cons] at hhead ⊢
                  omega
              case ret =>
                -- a return drops the innermost block
                split at h
                · cases h
                · rename_i a st hst
                  cases h
                  obtain ⟨ho, hl, hc⟩ := hs
                  rw [hst] at hc
                  refine ⟨by simpa using ho, by simpa using hl, ?_⟩
                  rcases hb : s.blocks with ⟨o, n, c, _ | ⟨y, bs⟩, l⟩
                  · rw [hb] at hc; exact hc.elim
                  · rw [hb] at hc
                    exact hc.2.2.2.2
              all_goals (subst h; exact hs)
            · cases h

/-- Every state of the open run from the entry of `g` keeps its blocks chained below the root, when
the entry's block state does and `g`'s bound is within the root's address. -/
theorem zinv_run {costModel : CostModel} {frameModel : FrameModel} {P : Lin.Prog} {I : List Imp}
    (hP : CallsDownOpen P I) {oracle : Oracle} {g : Nat} (hg : I.length ≤ g) {f : Frame} {h : Heap}
    {w : World} {b : Blocks} {top hi : Nat} (hb : (needsOpen frameModel I P).getD g 0 ≤ top)
    (h0 : ZInv frameModel P top hi (linEntry g f h w b)) :
    ∀ n s, (osem costModel P I).run oracle (linEntry g f h w b) n = some s → ZInv frameModel P top hi s := by
  intro n
  induction n with
  | zero => intro s hs; cases hs; exact h0
  | succ n ih =>
    intro s hs
    have hs' := hs
    rw [Sem.run_add] at hs'
    cases hx : (osem costModel P I).run oracle (linEntry g f h w b) n with
    | none => rw [hx] at hs'; cases hs'
    | some x =>
      rw [hx] at hs'
      simp only [Option.bind_some, Sem.run_succ, Sem.run_zero] at hs'
      cases hst : ostep costModel P I oracle x with
      | none => simp [hst] at hs'
      | some s₁ =>
        simp only [hst, Option.bind_some, Option.some.injEq] at hs'
        subst hs'
        have hd := odepth_le costModel frameModel hP oracle hg f h w b (n + 1) s₁ hs
        exact (ih x hx).step hst (by unfold odepth at hd; omega)

/-- From the entry of `g` with the root block at `top`, of `size` bytes, and the stack oracle
`zeroGap`, every state of the open run keeps its blocks apart, also after the push of a block
within the stack of an import it calls, when `g`'s bound is within `top` and the root ends below
`2 ^ 64`. Every state's blocks chain below the root (`zinv_run`), and the stack below the running
block's `below` holds the depth's remainder of the bound, which an import's stack fits in. -/
theorem oapart_zeroGap {costModel : CostModel} {frameModel : FrameModel} {P : Lin.Prog} {I : List Imp}
    (hP : CallsDownOpen P I) (oracle : Oracle) {g : Nat} (hg : I.length ≤ g) (f : Frame) (h : Heap)
    (w : World) (heap : UInt64 → UInt8) {top size : Nat}
    (hb : (needsOpen frameModel I P).getD g 0 ≤ top) (hhi : top + size < 2 ^ 64) :
    OApartWhile costModel P I oracle
      (linEntry g f h w (Blocks.start ⟨zeroGap, heap, ⟨UInt64.ofNat top, size, UInt64.ofNat top⟩⟩)) := by
  have htop : (UInt64.ofNat top).toNat = top := UInt64.toNat_ofNat_of_lt' (by simp only [UInt64.size]; omega)
  have h0 : ZInv frameModel P top (top + size)
      (linEntry g f h w (Blocks.start ⟨zeroGap, heap, ⟨UInt64.ofNat top, size, UInt64.ofNat top⟩⟩)) :=
    ⟨rfl, rfl, rfl, htop, Nat.le_refl _⟩
  intro n s hs _
  obtain ⟨ho, hl, hc⟩ := zinv_run hP hg hb h0 n s hs
  have hn : s.blocks.Nested 0 (top + size) := hc.nested
  refine ⟨NestedList.sep hn hhi hl, fun _ im args d hi data hdata => ?_⟩
  -- the import's block fits below the running block's `below`
  have hd := odepth_le costModel frameModel hP oracle hg f h w _ n s hs
  have hhead := hc.head
  rw [← depth_eq_fbSum] at hhead
  unfold odepth at hd
  rw [hi] at hd
  refine push_sep_of_fits hn hhi hl ?_
  rw [ho]
  simp only [zeroGap, clampGap, Nat.zero_min, Nat.max_zero]
  simp only at hd
  omega

/-- The root block of an export's placement: `Mod.maxStack` bytes up, with the data bytes of
function `g` of `V`. -/
def zeroRoot (V : Lin.Prog) (g : Nat) : Millipede.Block :=
  ⟨UInt64.ofNat Mod.maxStack, (Sel.calleeFn V g).data, UInt64.ofNat Mod.maxStack⟩

/-- An export of a compiled module, with imports that can stand for its signatures, has a placement
of its blocks from every entry: the stack oracle `zeroGap` with the root block at `Mod.maxStack`.
The export's bound, which is its signature's stack, is within `Mod.maxStack` (`Part.sig_stack_le`),
so `oapart_zeroGap` applies, and the root's data bytes are within its frame bytes, which the bound
holds. -/
theorem Part.placement {P : Part} (C : P.Compiled) {imps : List Export} (hI : imps.length = P.base)
    (hshape : ∀ g e, imps[g]? = some e → ImpShape P.k (Compile.x64C P.o) P.out g e)
    {j : Nat} {sg : Mod.Sig} (hsg : P.out.exports[j]? = some sg) (oracle : Oracle) (f : Frame)
    (h : Heap) (w : World) :
    ∃ (so : StackOracle) (root : Millipede.Block) (bytes : Nat → UInt8),
      root.size = (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data ∧
      OApartWhile Millipede.X64.costModel (viewP P.out P.passes) (imps.map (Export.imp P.k)) oracle
        (linEntry (P.base + j) f (rootFill h root bytes) w (Blocks.start (rootStart h so root))) := by
  have hP := Part.callsDown C.run (I := imps.map (Export.imp P.k)) (by simp [hI])
  have hg : (imps.map (Export.imp P.k)).length ≤ P.base + j := by simp [hI]
  -- the export's bound is within `Mod.maxStack`
  have hb : (needsOpen P.frameModel (imps.map (Export.imp P.k)) (viewP P.out P.passes)).getD (P.base + j) 0
      ≤ Mod.maxStack := by
    have := Part.sig_stack_le C.run hI hshape (fn := default) hsg
    exact Nat.le_trans this.1 this.2
  -- the root's data bytes are within the bound
  have hroot : (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data ≤ Mod.maxStack := by
    have hd := odepth_le Millipede.X64.costModel P.frameModel hP oracle hg f h w
      (Blocks.start (rootStart h zeroGap (zeroRoot (viewP P.out P.passes) (P.base + j)))) 0 _ rfl
    have hdl := dataOf_le P.frameModel (viewP P.out P.passes) (P.base + j)
    have hcf : (Sel.calleeFn (viewP P.out P.passes) (P.base + j)).data = dataOf (viewP P.out P.passes) (P.base + j) := by
      unfold Sel.calleeFn dataOf; cases (viewP P.out P.passes).funs[P.base + j]? <;> rfl
    simp only [odepth, Lin.State.depth, linEntry, List.map_nil, List.sum_nil] at hd
    omega
  refine ⟨zeroGap, zeroRoot _ (P.base + j), fun _ => 0, rfl, ?_⟩
  exact oapart_zeroGap hP oracle hg f _ w h hb (by simp only [Mod.maxStack] at hroot ⊢; omega)

end Millipede.Comp.X64
