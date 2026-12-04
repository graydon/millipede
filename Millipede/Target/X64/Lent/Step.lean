module

public import Millipede.Target.X64.Lent.Match

@[expose] public section

/-!
# Lin steps that touch no lent block

A Lin step whose memory accesses lie in live blocks does not read the lent blocks, so it is the
same step from the state without lent blocks (`step_strip`), which the old simulation relates to
the machine. Such a step and the machine steps that simulate it change no byte outside the stack
region, because Lin's live blocks and the machine's frames lie in it, so the lent blocks, which lie
apart from the region, stay related (`lentOk_keep`).

Theorem map: `exec_strip` and `memOk_of_strip` give `step_strip`; `lent_outside` places every lent byte outside the
region, which `lentOk_keep` reads.
-/

namespace Millipede.Sel

/-- An instruction runs from a state without lent blocks as from the state itself, and its result
has no lent blocks, because only the access check reads them. -/
theorem exec_strip (costModel : CostModel) (oracle : Oracle) (P : Lin.Prog) (fn : Lin.Fn)
    (i : Lin.Instr) (s : Lin.State) :
    Lin.exec costModel oracle P fn i (strip s) = (Lin.exec costModel oracle P fn i s).map strip := by
  rcases s with ⟨_, _, _, st, _, _, _, ⟨_, _, _, sv, _⟩⟩
  cases i <;> (try cases st) <;> (try cases sv) <;> rfl

/-- An access that the blocks without the lent ones allow, the blocks allow. -/
theorem holds_of_strip {s : Lin.State} {ad : UInt64} {n : Nat}
    (h : (strip s).blocks.holds ad n = true) : s.blocks.holds ad n = true := by
  simp only [Blocks.holds, Blocks.reach, List.any_append, Bool.or_eq_true] at h ⊢
  simp only [strip, List.any_nil, Bool.false_eq_true, or_false] at h
  exact Or.inl h

/-- The buffers of an extern call that the blocks without the lent ones allow, the blocks allow. -/
theorem extMemOk_of_strip {s : Lin.State} {fr : Flat.Frame} :
    ∀ {as : List Flat.ExtArg}, Lin.extMemOk (strip s).blocks fr as = true →
      Lin.extMemOk s.blocks fr as = true
  | [], _ => rfl
  | a :: as, h => by
    cases a <;> simp only [Lin.extMemOk, Bool.and_eq_true] at h ⊢ <;>
      first
      | exact extMemOk_of_strip h
      | exact ⟨holds_of_strip h.1, extMemOk_of_strip h.2⟩

/-- An instruction's access that the blocks without the lent ones allow, the blocks allow. -/
theorem memOk_of_strip {s : Lin.State} {fr : Flat.Frame} {i : Lin.Instr}
    (h : i.memOk (strip s).blocks fr = true) : i.memOk s.blocks fr = true := by
  cases i <;> simp only [Lin.Instr.memOk] at h ⊢ <;>
    first | rfl | exact holds_of_strip h | exact extMemOk_of_strip h

/-- A Lin step whose instruction's accesses the blocks without the lent ones allow is the same step
from the state without lent blocks. -/
theorem step_strip {costModel : CostModel} {P : Lin.Prog} {oracle : Oracle} {s : Lin.State}
    (hm : ∀ fn i, P.funs[s.fn]? = some fn → fn.code[s.pc]? = some i →
      i.memOk (strip s).blocks s.frame = true) :
    Lin.step costModel P oracle (strip s) = (Lin.step costModel P oracle s).map strip := by
  unfold Lin.step
  simp only [show (strip s).world = s.world from rfl, show (strip s).fn = s.fn from rfl,
    show (strip s).pc = s.pc from rfl, show (strip s).frame = s.frame from rfl]
  split
  · rfl
  rcases hf : P.funs[s.fn]? with _ | fn
  · rfl
  rcases hi : fn.code[s.pc]? with _ | i
  · simp only [hi]; rfl
  have h1 := hm fn i hf hi
  simp only [hi, h1, memOk_of_strip h1, ite_true]
  exact exec_strip costModel oracle P fn i s

@[simp] theorem strip_world (s : Lin.State) : (strip s).world = s.world := rfl
@[simp] theorem strip_fn (s : Lin.State) : (strip s).fn = s.fn := rfl
@[simp] theorem strip_pc (s : Lin.State) : (strip s).pc = s.pc := rfl
@[simp] theorem strip_frame (s : Lin.State) : (strip s).frame = s.frame := rfl
@[simp] theorem strip_stack (s : Lin.State) : (strip s).stack = s.stack := rfl

/-- Outside the stack region of `N` words from `lo`, memory `m` holds Lin state `s`'s bytes. -/
def MemOut (lo N : Nat) (s : Lin.State) (m : Memory) : Prop :=
  ∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y → m.bytes y = s.mem y

/-- A byte of a lent block that lies apart from the stack region of `N` words from `lo`, both
below `2 ^ 47`, is outside the region. -/
theorem lent_outside {lo N : Nat} (hN : lo + 8 * N ≤ 2 ^ 47) {blk : Block}
    (hap : blk.base.toNat + blk.size ≤ lo ∨ lo + 8 * N ≤ blk.base.toNat)
    (hc : blk.base.toNat + blk.size ≤ 2 ^ 47) {t : Nat} (ht : t < blk.size) :
    ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) (blk.base + UInt64.ofNat t) := by
  simp only [Memory.InRange, UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat']
  have := blk.base.toNat_lt
  rw [Nat.mod_eq_of_lt (a := t) (by omega), Nat.mod_eq_of_lt (a := lo) (by omega),
    Nat.mod_eq_of_lt (a := blk.base.toNat + t) (by omega)]
  omega

/-- The lent blocks stay related across steps that keep them, every permission, and both Lin's
byte and the machine's byte at every address outside the stack region. -/
theorem lentOk_keep {lo N : Nat} (hN : lo + 8 * N ≤ 2 ^ 47) {wr : List (UInt64 × Nat)}
    {s s' : Lin.State} {m m' : Memory} (h : LentOk lo N wr s m)
    (hl : s'.blocks.lent = s.blocks.lent) (hF : Memory.Frame m m')
    (hout : ∀ y, ¬ Memory.InRange (UInt64.ofNat lo) (8 * N) y →
      m'.bytes y = m.bytes y ∧ s'.mem y = s.mem y) :
    LentOk lo N wr s' m' where
  bytes blk hb t ht := by
    rw [hl] at hb
    obtain ⟨hr, he⟩ := h.bytes blk hb t ht
    obtain ⟨h1, h2⟩ := hout _ (lent_outside hN (h.apart blk hb) (h.canon blk hb) ht)
    refine ⟨?_, by rw [h1, h2]; exact he⟩
    simp only [Memory.readable, Memory.permAt, Memory.page, hF.1, hF.2.1]; exact hr
  apart blk hb := h.apart blk (hl ▸ hb)
  canon blk hb := h.canon blk (hl ▸ hb)
  writable r hr t ht := by
    have := h.writable r hr t ht
    simp only [Memory.writable, Memory.permAt, Memory.page, hF.1, hF.2.1]; exact this

end Millipede.Sel
