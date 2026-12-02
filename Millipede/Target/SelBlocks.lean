module

public import Millipede.Target.SelFrame

@[expose] public section

/-!
# Frames that hold data blocks

An activation of a function with data keeps its data block in its frame above its save words
and slots. The frame starts at the stack word `j` that the stack pointer names, the save words
and slots take the words from `j` up to the convention's offset `off`, and the block's bytes
start at word `j + off`, below the alignment padding and the return address. So the slots stay
at the same words for a function with data as without, and the block is 8-aligned. Lin's heap
is the machine's memory restricted to the live blocks, at the same addresses, so the relation
of a block to the machine is the identity on its bytes.

`FramesB` is the frame relation with blocks. It relates the machine stack to the Lin
activations, reads each activation's locations from its frame word, finds its caller's frame
`next` words above, and pairs each suspended activation with its live block. The root activation keeps its data in the
data region at `D`, which `DataOk` relates, so `FramesB` requires the root function to have no
data of its own and gives the root block as `⟨D, M, wa lo j⟩`, whose callees go below the root's
frame word. Every other block's `below` is its activation's frame word `j`, below the block, so
the callee of an activation places its frame, and the block within it, below that word.

## Theorem map
- `framesB_le` bounds the frame words below `N`, and `framesB_head` names the first live block.
- `framesB_blocks` places every live block in the data region or in the stack from the
  running frame up, and with `framesB_head` it gives `nested_of_framesB`, that the live blocks
  are nested above `lo`, so pairwise apart by `Blocks.Nested.pairwise`.
- `word_keep` says a write leaves a stack word apart from it unchanged; `blockOk_write` keeps a
  block's relation after a write that Lin makes too; `framesB_blocks` and `word_keep` give
  `framesB_store`, that a write inside a live block keeps `FramesB`, and `dataOk_store` keeps the
  data region when the write lies at or above `lo`.
- `word_bytes` gives a stack word's bytes from the word, so `blockOk_congr` keeps a block whose
  words are unchanged, and `framesB_congr` keeps `FramesB` from a frame word on. With
  `framesB_update`, which changes the running activation, and `callerLocs_call`, the suspended
  caller's locations, they give `framesB_call`: a call pushes the callee's block, placed by the
  oracle's gap at word `off` of the callee's frame, with its `below` at the frame word by the
  fill's drop, and filled with the machine's bytes there. `framesB_ret`
  pops it, by `framesB_update` on the caller. `framesB_calleeBase` is the placement step.
- `framesB_live` says each live block is the root or related, so `MatchAt.access` finds, for an
  access a live block allows, a range the machine holds as Lin's heap. `store_outside`,
  `dataRel_inRange`, `framesB_store` and `dataOk_write` give `matchAt_store`, a step that writes
  inside a live block.
- `matchAt_call` (with the oracle's fill as `hfill`, giving `enterHeap` and `push`) and
  `matchAt_ret` (giving `pop`) are `framesB_call` and `framesB_ret` for `MatchAt`, with
  `dataOk_heap` keeping the data region below the fresh block.
-/

namespace Millipede

namespace Sel

open Flat (Heap Operand)

/-- The `n` bytes at `base` are readable, writable and equal to Lin's heap at the same addresses.
This is proof-only evidence. -/
def BlockOk (m : Memory) (h : Heap) (base : UInt64) (n : Nat) : Prop :=
  ∀ t, t < n → m.readable (base + UInt64.ofNat t) = true ∧ m.writable (base + UInt64.ofNat t) = true ∧
    m.bytes (base + UInt64.ofNat t) = h (base + UInt64.ofNat t)

section Rel
variable {A : Asm.Arch} (C : Conv A) (P : Lin.Prog) (AP : Asm.Prog A) (symTab : String → Option UInt64)
  (lo N : Nat)

/-- The machine stack holds the Lin activations and their live blocks `bs`, innermost first.
The running activation of function `g` has its frame at word `j`: its locations are read as
`LocsOk` says from word `j` on, its block's bytes start at `wa lo (j + off)` and its `below` is
`wa lo j`, and its caller's frame starts at `j + next`. A suspended activation's block is the next live
block. The bottom activation has no data and its block is the root block `⟨D, M, wa lo j⟩`,
whose bytes the data region holds. This is proof-only evidence. -/
def FramesB (m : Memory) (h : Heap) (D : UInt64) (M : Nat) :
    Nat → Flat.Frame → List Lin.Act → List Block → Nat → RegView → UInt64 → Prop
  | g, fr, [], bs, j, rv, r => bs = [⟨D, M, wa lo j⟩] ∧ (calleeFn P g).data = 0 ∧
      BotOk C P lo N m g j rv r ∧ LocsOk lo C.k C.c rv m j (calleeFrame P g) fr
  | g, fr, a :: st, bs, j, rv, r => ∃ rest,
      bs = ⟨wa lo (j + C.off (calleeFn P g)), (calleeFn P g).data, wa lo j⟩ :: rest ∧
      BlockOk m h (wa lo (j + C.off (calleeFn P g))) (calleeFn P g).data ∧
      LocsOk lo C.k C.c rv m j (calleeFrame P g) fr ∧
      RetOk C P AP symTab a g (retVal C P lo m g j r) ∧
      ∃ rv' : RegView,
        (∀ x, x < C.k → rv' x = callerView lo (C.saves P g) m j rv x) ∧
        FramesB m h D M a.fn a.frame st rest (j + C.next (calleeFn P g)) rv' 0

end Rel

section Blocks
variable {A : Asm.Arch} {C : Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
  {symTab : String → Option UInt64} {lo N : Nat} {m : Memory} {h : Heap} {D : UInt64} {M : Nat}

/-- Word `j` of the stack does not wrap when the region's words do not. -/
theorem wa_toNat {lo j : Nat} (h : lo + 8 * j < 2 ^ 64) : (wa lo j).toNat = lo + 8 * j := by
  simp only [wa, UInt64.toNat_ofNat']; omega

/-- The frame words of the activations lie below `N`. -/
theorem framesB_le : ∀ (st : List Lin.Act) (g : Nat) (fr : Flat.Frame) (bs : List Block) (j : Nat)
    (rv : RegView) (r : UInt64), FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
      j + C.fw (calleeFn P g) ≤ N ∧ (st ≠ [] → j + C.next (calleeFn P g) ≤ N)
  | [], _, _, _, _, _, _, hF => ⟨hF.2.2.1.le, fun h => absurd rfl h⟩
  | a :: st, g, _, _, _, _, _, ⟨_, _, _, _, _, _, _, hF⟩ => by
    have := (framesB_le st a.fn a.frame _ _ _ _ hF).1
    have := C.next_ge (calleeFn P g)
    exact ⟨by omega, fun _ => by omega⟩

/-- The words of the activations from `j` up to `N` fit in the bytes that the stack bound charges
for them. -/
theorem framesB_depth : ∀ (st : List Lin.Act) (g : Nat) (fr : Flat.Frame) (bs : List Block) (j : Nat)
    (rv : RegView) (r : UInt64) (fn : Lin.Fn), P.funs[g]? = some fn →
      FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
      8 * N + C.botTop ≤ 8 * j + P.frameBytes C.frameModel g +
        (st.map (fun a => P.frameBytes C.frameModel a.fn)).sum
  | [], g, _, _, _, _, _, fn, hg, hF => by
    have := hF.2.2.1.depth hg
    simp only [List.map_nil, List.sum_nil]; omega
  | a :: st, g, _, _, _, _, _, fn, hg, ⟨_, _, _, _, ⟨fa, _, _, _, ha, _⟩, _, _, hF⟩ => by
    have := framesB_depth st a.fn a.frame _ _ _ _ fa ha hF
    have := C.next_le fn
    simp only [calleeFn_eq hg] at *
    simp only [Lin.Prog.frameBytes, hg, List.map_cons, List.sum_cons] at *; omega

/-- The first live block is the running activation's, whose callees go below its frame word. -/
theorem framesB_head : ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block} {j : Nat}
    {rv : RegView} {r : UInt64}, FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
      ∃ blk rest, bs = blk :: rest ∧ blk.below = wa lo j
  | [], _, _, _, _, _, _, hF => ⟨_, _, hF.1, rfl⟩
  | _ :: _, _, _, _, _, _, _, ⟨rest, hbs, _⟩ => ⟨_, rest, hbs, rfl⟩

/-- Every live block lies in the data region below `lo`, or in the stack between the running
frame and the top of the region. -/
theorem framesB_blocks (hD : D.toNat + M ≤ lo) (hN : lo + 8 * N < 2 ^ 64) :
    ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block} {j : Nat}
    {rv : RegView} {r : UInt64}, FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
      ∀ blk ∈ bs, blk.base.toNat + blk.size ≤ lo ∨
        (lo + 8 * j ≤ blk.base.toNat ∧ blk.base.toNat + blk.size ≤ lo + 8 * N)
  | [], _, _, _, _, _, _, hF, blk, hb => by
    rw [hF.1, List.mem_singleton] at hb; subst hb; exact .inl hD
  | a :: st, g, fr, bs, j, rv, r, hF, blk, hb => by
    have hle := framesB_le _ _ _ _ _ _ _ hF
    obtain ⟨rest, hbs, _hblk, _hlocs, _hret, _rv, _hrv, hF'⟩ := hF
    have := C.off_data (calleeFn P g)
    have := (calleeFn P g).data_le_dataW
    have := C.next_ge (calleeFn P g)
    rw [hbs] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · -- the running activation's block lies in its own frame words
      have := hle.2 (by simp)
      simp only [wa_toNat (show lo + 8 * (j + C.off (calleeFn P g)) < 2 ^ 64 by omega)]
      exact .inr ⟨by omega, by omega⟩
    · -- a suspended activation's block lies in a frame above the running one
      rcases framesB_blocks hD hN hF' blk hb with h' | h'
      · exact .inl h'
      · exact .inr ⟨by omega, h'.2⟩

/-- Every live block is the root block, at the data region, or lies in the stack from the running
frame up. -/
theorem framesB_blocks_root (hN : lo + 8 * N < 2 ^ 64) :
    ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block} {j : Nat}
    {rv : RegView} {r : UInt64}, FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
      ∀ blk ∈ bs, (blk.base = D ∧ blk.size = M) ∨ lo + 8 * j ≤ blk.base.toNat
  | [], _, _, _, _, _, _, hF, blk, hb => by
    rw [hF.1, List.mem_singleton] at hb; subst hb; exact .inl ⟨rfl, rfl⟩
  | a :: st, g, fr, bs, j, rv, r, hF, blk, hb => by
    have hle := framesB_le _ _ _ _ _ _ _ hF
    obtain ⟨rest, hbs, _hblk, _hlocs, _hret, _rv, _hrv, hF'⟩ := hF
    have := C.next_ge (calleeFn P g)
    have := C.off_data (calleeFn P g)
    rw [hbs] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · -- the running activation's block starts within its own frame words
      simp only [wa_toNat (show lo + 8 * (j + C.off (calleeFn P g)) < 2 ^ 64 by omega)]
      exact .inr (by omega)
    · -- a suspended activation's block lies in a frame above the running one
      rcases framesB_blocks_root hN hF' blk hb with h' | h'
      · exact .inl h'
      · exact .inr (by omega)

/-- The live blocks related to the machine stack are nested above `lo`. Each activation's block
ends within its frame words, below its caller's frame word, which is its caller's `below`. -/
theorem nested_of_framesB (hD : D.toNat + M ≤ lo) (hN : lo + 8 * N < 2 ^ 64) :
    ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block} {j : Nat}
    {rv : RegView} {r : UInt64}, FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
      NestedList lo bs
  | [], _, _, _, _, _, _, hF => by rw [hF.1]; exact hD
  | a :: st, g, fr, bs, j, rv, r, hF => by
    have hle := framesB_le _ _ _ _ _ _ _ hF
    obtain ⟨rest, hbs, _hblk, _hlocs, _hret, _rv, _hrv, hF'⟩ := hF
    obtain ⟨blk, rest', hrest, hbelow⟩ := framesB_head hF'
    have hnest := nested_of_framesB hD hN hF'
    have := hle.2 (by simp)
    have := C.off_data (calleeFn P g)
    have := (calleeFn P g).data_le_dataW
    have := C.next_ge (calleeFn P g)
    rw [hbs, hrest]; rw [hrest] at hnest
    have hb := wa_toNat (show lo + 8 * (j + C.off (calleeFn P g)) < 2 ^ 64 by omega)
    refine ⟨?_, ?_, ?_, hnest⟩
    · simp only [hb, wa_toNat (show lo + 8 * j < 2 ^ 64 by omega)]; omega
    · simp only [wa_toNat (show lo + 8 * j < 2 ^ 64 by omega)]; omega
    · simp only [hb, hbelow,
        wa_toNat (show lo + 8 * (j + C.next (calleeFn P g)) < 2 ^ 64 by omega)]
      omega

/-- A write that leaves every byte outside `[a, a + n)` unchanged leaves a stack word unchanged
when the word lies wholly below or wholly above that range. -/
theorem word_keep {m m' : Memory} {a : UInt64} {n i : Nat}
    (hout : ∀ y, ¬ Memory.InRange a n y → m'.bytes y = m.bytes y) (hwrap : a.toNat + n ≤ 2 ^ 64)
    (hi : lo + 8 * i + 8 ≤ 2 ^ 64) (hsep : a.toNat + n ≤ lo + 8 * i ∨ lo + 8 * i + 8 ≤ a.toNat) :
    word m' lo i = word m lo i :=
  word_congr fun t ht => hout _ fun hin => by
    simp only [Memory.InRange, wa_add, UInt64.toNat_sub, UInt64.toNat_ofNat'] at hin
    have := a.toNat_lt
    rw [Nat.mod_eq_of_lt (show lo + 8 * i + t < 2 ^ 64 by omega)] at hin
    rcases hsep with hs | hs
    · rw [show 2 ^ 64 - a.toNat + (lo + 8 * i + t) = 2 ^ 64 + (lo + 8 * i + t - a.toNat) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hin
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hin; omega

/-- A write that the machine and Lin both make, keeping permissions, keeps a block's relation:
inside the write's range the machine's new bytes are Lin's, and outside it neither changed. -/
theorem blockOk_write {m m' : Memory} {h h' : Heap} {base : UInt64} {size : Nat} {a : UInt64} {n : Nat}
    (hB : BlockOk m h base size) (hF : Memory.Frame m m')
    (hout : ∀ y, ¬ Memory.InRange a n y → m'.bytes y = m.bytes y)
    (hin : ∀ y, Memory.InRange a n y → m'.bytes y = h' y)
    (hh : ∀ y, ¬ Memory.InRange a n y → h' y = h y) : BlockOk m' h' base size := by
  intro t ht
  obtain ⟨r, w, b⟩ := hB t ht
  refine ⟨?_, ?_, ?_⟩
  · simp only [Memory.readable, Memory.permAt, Memory.page, hF.1, hF.2.1]; exact r
  · simp only [Memory.writable, Memory.permAt, Memory.page, hF.1, hF.2.1]; exact w
  · by_cases hy : Memory.InRange a n (base + UInt64.ofNat t)
    · exact hin _ hy
    · rw [hout _ hy, hh _ hy, b]

/-- `framesB_store` with the write's range inside a live block or below the running frame. -/
theorem framesB_store_aux {m' : Memory} {h' : Heap} {a : UInt64} {n : Nat}
    (hN : lo + 8 * N < 2 ^ 64) (hD : D.toNat + M ≤ lo) (hF : Memory.Frame m m')
    (hout : ∀ y, ¬ Memory.InRange a n y → m'.bytes y = m.bytes y)
    (hin : ∀ y, Memory.InRange a n y → m'.bytes y = h' y)
    (hh : ∀ y, ¬ Memory.InRange a n y → h' y = h y) (hwrap : a.toNat + n ≤ 2 ^ 64) :
    ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block} {j : Nat}
    {rv : RegView} {r : UInt64}, FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
      ((∃ blk ∈ bs, Lin.inDataN blk.base blk.size a n = true) ∨ a.toNat + n ≤ lo + 8 * j) →
      FramesB C P AP symTab lo N m' h' D M g fr st bs j rv r
  | [], g, fr, bs, j, rv, r, hFr, hR => by
    -- the root's words lie at or above `lo`, and the write lies in the data region or below `j`
    obtain ⟨hbs, hdata, hbot, hlocs⟩ := hFr
    have hle := hbot.le
    have hc : ∀ i, j ≤ i → i < N → word m' lo i = word m lo i := fun i hi hi' =>
      word_keep hout hwrap (by omega) (.inl (by
        rcases hR with ⟨blk, hb, hd⟩ | hR
        · rw [hbs, List.mem_singleton] at hb; subst hb
          simp only [Lin.inDataN, decide_eq_true_eq] at hd; omega
        · omega))
    refine ⟨hbs, hdata, hbot.congr hc, locsOk_congr (fun x hx hk => ?_) hlocs⟩
    have := C.fw_slot (calleeFn P g) x (calleeFrame_eq_fn P g ▸ hx) hk
    have := C.off_data (calleeFn P g)
    exact hc _ (by omega) (by omega)
  | a' :: st, g, fr, bs, j, rv, r, hFr, hR => by
    have hle := framesB_le _ _ _ _ _ _ _ hFr
    obtain ⟨rest, hbs, hblk, hlocs, hret, rv', hrv, hF'⟩ := hFr
    have hnext := hle.2 (by simp)
    have := C.off_data (calleeFn P g)
    have := (calleeFn P g).data_le_dataW
    have := C.next_ge (calleeFn P g)
    have hj : (wa lo j).toNat = lo + 8 * j := wa_toNat (by omega)
    have hjo : (wa lo (j + C.off (calleeFn P g))).toNat = lo + 8 * (j + C.off (calleeFn P g)) :=
      wa_toNat (by omega)
    -- the write lies wholly below the frame, inside its block, or wholly above the frame
    have hside : a.toNat + n ≤ lo + 8 * j ∨
        (lo + 8 * (j + C.off (calleeFn P g)) ≤ a.toNat ∧
          a.toNat + n ≤ lo + 8 * (j + C.off (calleeFn P g) + (calleeFn P g).dataW)) ∨
        lo + 8 * (j + C.next (calleeFn P g)) ≤ a.toNat := by
      rcases hR with ⟨blk, hb, hd⟩ | hR
      · simp only [Lin.inDataN, decide_eq_true_eq] at hd
        rw [hbs] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · simp only [hjo] at hd; exact .inr (.inl ⟨by omega, by omega⟩)
        · rcases framesB_blocks hD hN hF' blk hb with h' | h'
          · exact .inl (by omega)
          · exact .inr (.inr (by omega))
      · exact .inl (by omega)
    -- so it misses the save words and slots below the block and the words above it
    have hcs : ∀ i, j ≤ i → i < j + C.off (calleeFn P g) → word m' lo i = word m lo i :=
      fun i hi hi' => word_keep hout hwrap (by omega) (by omega)
    have hc : ∀ i, j + C.off (calleeFn P g) + (calleeFn P g).dataW ≤ i →
        i < j + C.next (calleeFn P g) → word m' lo i = word m lo i := fun i hi hi' =>
      word_keep hout hwrap (by omega) (by omega)
    refine ⟨rest, hbs, blockOk_write hblk hF hout hin hh, locsOk_congr (fun x hx hk => ?_) hlocs,
      ?_, rv', fun x hx => ?_, framesB_store_aux hN hD hF hout hin hh hwrap hF' ?_⟩
    · have := C.fw_slot (calleeFn P g) x (calleeFrame_eq_fn P g ▸ hx) hk
      exact hcs _ (by omega) (by omega)
    · rw [retVal_congr (fun i hi hi' => hc i (by omega) hi')]; exact hret
    · rw [hrv x hx]; simp only [callerView]
      split
      · exact (hcs _ (by omega) (by have := C.save_lt _ _ _ ‹_›; omega)).symm
      · rfl
    · -- the rest of the write's cases, seen from the caller's frame
      rcases hR with ⟨blk, hb, hd⟩ | hR
      · rw [hbs] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · simp only [Lin.inDataN, decide_eq_true_eq, hjo] at hd; exact .inr (by omega)
        · exact .inl ⟨blk, hb, hd⟩
      · exact .inr (by omega)

/-- A write inside a live block keeps the frame relation with blocks, when Lin makes the same
write. The write's bytes are Lin's new bytes, so every block stays related, and the write misses
every save word, slot and return-address word, since the save words and slots lie below their
activation's block and the return address above it, below the caller's frame. -/
theorem framesB_store {m' : Memory} {h' : Heap} {a : UInt64} {n : Nat}
    {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block} {j : Nat} {rv : RegView}
    {r : UInt64} (hFr : FramesB C P AP symTab lo N m h D M g fr st bs j rv r)
    (hN : lo + 8 * N < 2 ^ 64) (hD : D.toNat + M ≤ lo)
    (hR : ∃ blk ∈ bs, Lin.inDataN blk.base blk.size a n = true) (hF : Memory.Frame m m')
    (hout : ∀ y, ¬ Memory.InRange a n y → m'.bytes y = m.bytes y)
    (hin : ∀ y, Memory.InRange a n y → m'.bytes y = h' y)
    (hh : ∀ y, ¬ Memory.InRange a n y → h' y = h y) :
    FramesB C P AP symTab lo N m' h' D M g fr st bs j rv r := by
  -- every live block ends below `2 ^ 64`, so the write's range does not wrap
  have hwrap : a.toNat + n ≤ 2 ^ 64 := by
    obtain ⟨blk, hb, hd⟩ := hR
    simp only [Lin.inDataN, decide_eq_true_eq] at hd
    rcases framesB_blocks hD hN hFr blk hb with h' | h' <;> omega
  exact framesB_store_aux hN hD hF hout hin hh hwrap hFr (.inl hR)

/-- A write at or above `lo` that Lin makes too keeps the data region, which lies below `lo`. -/
theorem dataOk_store {m' : Memory} {h' : Heap} {a : UInt64} {n : Nat}
    (hD : DataOk C P symTab lo m h) (hF : Memory.Frame m m')
    (hout : ∀ y, ¬ Memory.InRange a n y → m'.bytes y = m.bytes y)
    (hh : ∀ y, ¬ Memory.InRange a n y → h' y = h y)
    (hlo : lo ≤ a.toNat) (hwrap : a.toNat + n ≤ 2 ^ 64) : DataOk C P symTab lo m' h' := by
  obtain ⟨D', hσ, hle, hR⟩ := hD
  -- every byte of the region lies below `lo`, so below the write
  have hbelow : ∀ i, i < P.mem → ¬ Memory.InRange a n (D' + UInt64.ofNat i) := fun i hi hin => by
    have := D'.toNat_lt; have := a.toNat_lt
    simp only [Memory.InRange, UInt64.toNat_sub, UInt64.toNat_add, UInt64.toNat_ofNat'] at hin
    rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show D'.toNat + i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)] at hin
    omega
  refine ⟨D', hσ, hle, fun i hi => ?_⟩
  obtain ⟨r, w, b⟩ := dataRel_congr hR hF (fun i hi => hout _ (hbelow i hi)) i hi
  refine ⟨r, w, ?_⟩
  rw [b]; simp only [hshift, Conv.base_of hσ]; exact (hh _ (hbelow i hi)).symm

/-- Every live block is the root block, at the data region, or a block related to the machine. -/
theorem framesB_live : ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block}
    {j : Nat} {rv : RegView} {r : UInt64}, FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
      ∀ blk ∈ bs, (blk.base = D ∧ blk.size = M) ∨ BlockOk m h blk.base blk.size
  | [], _, _, _, _, _, _, hF, blk, hb => by
    rw [hF.1, List.mem_singleton] at hb; subst hb; exact .inl ⟨rfl, rfl⟩
  | _ :: _, _, _, _, _, _, _, ⟨_, hbs, hB, _, _, _, _, hF'⟩, blk, hb => by
    rw [hbs] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact .inr hB
    · exact framesB_live hF' blk hb

/-- The data region's relation is the relation of a block at the region's base. -/
theorem dataRel_shift {B : UInt64} {size : Nat} {m : Memory} {h : Heap} :
    DataRel B size m (hshift h B) ↔ BlockOk m h B size := Iff.rfl

/-- A write that the machine and Lin both make, keeping permissions, keeps the data region. -/
theorem dataOk_write {m' : Memory} {h' : Heap} {a : UInt64} {n : Nat}
    (hD : DataOk C P symTab lo m h) (hF : Memory.Frame m m')
    (hout : ∀ y, ¬ Memory.InRange a n y → m'.bytes y = m.bytes y)
    (hin : ∀ y, Memory.InRange a n y → m'.bytes y = h' y)
    (hh : ∀ y, ¬ Memory.InRange a n y → h' y = h y) : DataOk C P symTab lo m' h' := by
  obtain ⟨D', hσ, hle, hR⟩ := hD
  refine ⟨D', hσ, hle, ?_⟩
  rw [Conv.base_of hσ] at hR ⊢
  exact dataRel_shift.2 (blockOk_write (dataRel_shift.1 hR) hF hout hin hh)

/-- A change of Lin's heap at addresses from `lo` up keeps the data region, which lies below. -/
theorem dataOk_heap {h' : Heap} (hlo : lo ≤ 2 ^ 47) (hD : DataOk C P symTab lo m h)
    (hh : ∀ y : UInt64, y.toNat < lo → h' y = h y) : DataOk C P symTab lo m h' := by
  obtain ⟨D', hσ, hle, hR⟩ := hD
  refine ⟨D', hσ, hle, fun i hi => ?_⟩
  rw [Conv.base_of hσ] at hR ⊢
  obtain ⟨r, w, b⟩ := hR i hi
  refine ⟨r, w, b.trans ?_⟩
  simp only [hshift]
  refine (hh _ ?_).symm
  have := D'.toNat_lt
  simp only [UInt64.toNat_add, UInt64.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- A related range's byte at an address of an access inside it is Lin's byte there. -/
theorem dataRel_inRange {B ad y : UInt64} {size n : Nat} {m : Memory} {h : Heap}
    (hR : DataRel B size m (hshift h B)) (hbd : ad.toNat + n ≤ size)
    (hy : Memory.InRange (B + ad) n y) : m.bytes y = h y := by
  unfold Memory.InRange at hy
  have hi : ad.toNat + (y - (B + ad)).toNat < size := by omega
  have hyB : B + UInt64.ofNat (ad.toNat + (y - (B + ad)).toNat) = y := by
    rw [UInt64.ofNat_add, UInt64.ofNat_toNat, UInt64.ofNat_toNat]
    first | grind | simp [UInt64.add_assoc]
  have := (hR _ hi).2.2
  simp only [hshift, hyB] at this
  exact this

/-- A write of bytes at `a` leaves the heap's byte at an address that none of them covers. -/
theorem hwrite_apart : ∀ (h : Heap) (a : UInt64) (bs : List UInt8) (y : UInt64),
    (∀ i, i < bs.length → y ≠ a + UInt64.ofNat i) → hwrite h a bs y = h y
  | _, _, [], _, _ => rfl
  | h, a, b :: bs, y, hy => by
    simp only [hwrite]
    rw [hwrite_apart _ (a + 1) bs y fun i hi e => hy (i + 1) (by simp; omega)
      (by rw [e, UInt64.ofNat_add, UInt64.add_assoc, UInt64.add_comm 1]; rfl)]
    have h0 : a + UInt64.ofNat 0 = a := by first | rfl | simp | grind
    have := hy 0 (by simp)
    rw [h0] at this
    simp only [Heap.store8]
    split
    · exact absurd ‹_› this
    · rfl

/-- Lin's store leaves every byte outside the bytes it covers. -/
theorem store_outside (h : Heap) (w : Flat.Width) (a v y : UInt64)
    (hy : ¬ Memory.InRange a w.bytes y) : h.store w a v y = h y := by
  rw [heap_store_eq]
  refine hwrite_apart _ _ _ _ fun i hi e => hy ?_
  have hlen : (natBytes w.bytes v.toNat).length = w.bytes := by
    first | simp [natBytes_length] | exact natBytes_length _ _ | cases w <;> rfl
  rw [hlen] at hi
  have hw8 : w.bytes ≤ 8 := by cases w <;> simp [Flat.Width.bytes]
  subst e
  simp only [Memory.InRange]
  rw [show a + UInt64.ofNat i - a = UInt64.ofNat i by first | grind | simp, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega)]
  exact hi

/-! ## Calls and returns -/

/-- Equal lists of bytes read from two memories give equal bytes at each offset. -/
theorem bytesFrom_bytes {m m' : Memory} : ∀ {n : Nat} {a : UInt64}, bytesFrom m' a n = bytesFrom m a n →
    ∀ i, i < n → m'.bytes (a + UInt64.ofNat i) = m.bytes (a + UInt64.ofNat i)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ + 1, _, h, 0, _ => by simp only [bytesFrom, List.cons.injEq] at h; simpa using h.1
  | _ + 1, _, h, i + 1, hi => by
    simp only [bytesFrom, List.cons.injEq] at h
    rw [← add_one_ofNat]; exact bytesFrom_bytes h.2 i (by omega)

/-- Two equal stack words have equal bytes, since a word is the little-endian decoding of its
eight bytes and that decoding is injective. -/
theorem word_bytes {m m' : Memory} {lo k : Nat} (h : word m' lo k = word m lo k) {i : Nat}
    (hi : i < 8) : m'.bytes (wa lo k + UInt64.ofNat i) = m.bytes (wa lo k + UInt64.ofNat i) := by
  have h1 := congrArg UInt64.toNat h
  simp only [word] at h1
  have hlen : ∀ (mm : Memory) (a : UInt64), (bytesFrom mm a 8).length = 8 := fun _ _ => by
    simp [bytesFrom]
  rw [decodeLE_toNat _ (by rw [hlen]; omega), decodeLE_toNat _ (by rw [hlen]; omega)] at h1
  have hb : bytesFrom m' (wa lo k) 8 = bytesFrom m (wa lo k) 8 :=
    calc bytesFrom m' (wa lo k) 8 = natBytes 8 (natOfBytes (bytesFrom m' (wa lo k) 8)) :=
          (Eq.trans (by rw [hlen]) (natBytes_natOfBytes _)).symm
      _ = natBytes 8 (natOfBytes (bytesFrom m (wa lo k) 8)) := by rw [h1]
      _ = bytesFrom m (wa lo k) 8 := Eq.trans (by rw [hlen]) (natBytes_natOfBytes _)
  exact bytesFrom_bytes hb i hi

/-- A block stays related after steps that keep the permissions and its bytes. -/
theorem blockOk_bytes {m m' : Memory} {base : UInt64} {n : Nat} (hB : BlockOk m h base n)
    (hF : Memory.Frame m m')
    (hb : ∀ t, t < n → m'.bytes (base + UInt64.ofNat t) = m.bytes (base + UInt64.ofNat t)) :
    BlockOk m' h base n := by
  intro t ht
  obtain ⟨r, w, b⟩ := hB t ht
  refine ⟨?_, ?_, (hb t ht).trans b⟩
  · simp only [Memory.readable, Memory.permAt, Memory.page, hF.1, hF.2.1]; exact r
  · simp only [Memory.writable, Memory.permAt, Memory.page, hF.1, hF.2.1]; exact w

/-- The first `n ≤ 8 * w` bytes from stack word `j` are unchanged when the words `j … j + w - 1`
are, since byte `t` is byte `t % 8` of word `j + t / 8`. -/
theorem bytes_of_words {m m' : Memory} {j w n : Nat} (hn : n ≤ 8 * w)
    (hc : ∀ i, j ≤ i → i < j + w → word m' lo i = word m lo i) :
    ∀ t, t < n → m'.bytes (wa lo j + UInt64.ofNat t) = m.bytes (wa lo j + UInt64.ofNat t) := by
  intro t ht
  rw [show wa lo j + UInt64.ofNat t = wa lo (j + t / 8) + UInt64.ofNat (t % 8) by
    simp only [wa_add]; congr 1; omega]
  exact word_bytes (hc _ (by omega) (by omega)) (Nat.mod_lt _ (by omega))

/-- A block in stack words `j … j + w - 1` stays related when those words, the permissions and
Lin's bytes on the block are unchanged. -/
theorem blockOk_congr {m' : Memory} {h' : Heap} {j w n : Nat} (hB : BlockOk m h (wa lo j) n)
    (hn : n ≤ 8 * w) (hF : Memory.Frame m m')
    (hc : ∀ i, j ≤ i → i < j + w → word m' lo i = word m lo i)
    (hh : ∀ t, t < n → h' (wa lo j + UInt64.ofNat t) = h (wa lo j + UInt64.ofNat t)) :
    BlockOk m' h' (wa lo j) n := by
  intro t ht
  obtain ⟨r, w', b⟩ := blockOk_bytes hB hF (bytes_of_words hn hc) t ht
  exact ⟨r, w', b.trans (hh t ht).symm⟩

/-- The running activation's block is related. The bottom activation has no data. -/
theorem framesB_blockOk : ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block}
    {j : Nat} {rv : RegView} {r : UInt64}, FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
      BlockOk m h (wa lo (j + C.off (calleeFn P g))) (calleeFn P g).data
  | [], _, _, _, _, _, _, hF => fun t ht => absurd ht (by rw [hF.2.1]; exact Nat.not_lt_zero _)
  | _ :: _, _, _, _, _, _, _, ⟨_, _, hB, _⟩ => hB

/-- The running activation's locations are read from its frame word on. -/
theorem framesB_locs : ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block}
    {j : Nat} {rv : RegView} {r : UInt64}, FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
      LocsOk lo C.k C.c rv m j (calleeFrame P g) fr
  | [], _, _, _, _, _, _, hF => hF.2.2.2
  | _ :: _, _, _, _, _, _, _, ⟨_, _, _, hl, _⟩ => hl

/-- `FramesB` from frame word `j` on survives steps that keep the permissions, every stack word
from `j` on, and Lin's heap on the stack from `j` on. -/
theorem framesB_congr {m' : Memory} {h' : Heap} (hN : lo + 8 * N < 2 ^ 64)
    (hF : Memory.Frame m m') :
    ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block} {j : Nat} {rv : RegView}
    {r : UInt64}, (∀ i, j ≤ i → i < N → word m' lo i = word m lo i) →
    (∀ y : UInt64, lo + 8 * j ≤ y.toNat → y.toNat < lo + 8 * N → h' y = h y) →
    FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
    FramesB C P AP symTab lo N m' h' D M g fr st bs j rv r
  | [], g, _, _, j, _, _, hc, _, hFr => by
    obtain ⟨hbs, hd, hbot, hl⟩ := hFr
    have := hbot.le
    have := C.off_data (calleeFn P g)
    exact ⟨hbs, hd, hbot.congr hc, locsOk_congr (fun x hx hk => by
      have := C.fw_slot (calleeFn P g) x (calleeFrame_eq_fn P g ▸ hx) hk
      exact hc _ (by omega) (by omega)) hl⟩
  | a :: st, g, _, bs, j, rv, _, hc, hh, hFr => by
    have hle := framesB_le _ _ _ _ _ _ _ hFr
    obtain ⟨rest, hbs, hB, hl, hret, rv₀, hv, hF'⟩ := hFr
    have := C.next_ge (calleeFn P g)
    have hdw := C.off_data (calleeFn P g)
    have hd8 := (calleeFn P g).data_le_dataW
    have hj := hle.2 (by simp)
    refine ⟨rest, hbs, blockOk_congr hB hd8 hF
        (fun i hi hi' => hc i (by omega) (by omega)) (fun t ht => hh _ ?_ ?_),
      locsOk_congr (fun x hx hk => by
        have := C.fw_slot (calleeFn P g) x (calleeFrame_eq_fn P g ▸ hx) hk
        exact hc _ (by omega) (by omega)) hl,
      by rw [retVal_congr (fun i hi hi' => hc i (by omega) (by omega))]; exact hret, rv₀,
      fun x hx => ?_,
      framesB_congr hN hF (fun i hi hi' => hc i (by omega) hi')
        (fun y hy hy' => hh y (by omega) hy') hF'⟩
    · simp only [wa_add, UInt64.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [wa_add, UInt64.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hv x hx]; simp only [callerView]
      split
      · exact (hc _ (by omega) (by have := C.save_lt P g x ‹_›; omega)).symm
      · rfl

/-- A change of the running activation keeps `FramesB` with its new frame `fr'` and view `rv'`,
provided its block stays related, and its save words, every word above its frame, the registers
of the preserved locations that a call to it does not save and, when it keeps its return address
in a register, that register are unchanged. -/
theorem framesB_update {m' : Memory} {g : Nat} {fr fr' : Flat.Frame} {st : List Lin.Act}
    {bs : List Block} {j : Nat} {rv rv' : RegView} {r r' : UInt64} (hN : lo + 8 * N < 2 ^ 64) (hFr : FramesB C P AP symTab lo N m h D M g fr st bs j rv r)
    (hF : Memory.Frame m m') (hB : BlockOk m' h (wa lo (j + C.off (calleeFn P g))) (calleeFn P g).data)
    (hL : LocsOk lo C.k C.c rv' m' j (calleeFrame P g) fr')
    (hsave : ∀ x, x < min C.k (calleeFrame P g) → x < C.off (calleeFn P g) →
      word m' lo (j + x) = word m lo (j + x))
    (hc : ∀ i, j + C.fw (calleeFn P g) ≤ i → i < N → word m' lo i = word m lo i)
    (hreg : ∀ x, x < C.k → C.saves P g x = false → rv' x = rv x)
    (hr : C.lra (calleeFn P g) = true → r' = r) :
    FramesB C P AP symTab lo N m' h D M g fr' st bs j rv' r' := by
  cases st with
  | nil =>
    obtain ⟨hbs, hd, hbot, -⟩ := hFr
    exact ⟨hbs, hd, hbot.update hsave hc hreg hr, hL⟩
  | cons a st =>
    obtain ⟨rest, hbs, -, -, hret, rv₀, hv, hF'⟩ := hFr
    have := C.next_ge (calleeFn P g)
    have hle := (framesB_le _ _ _ _ _ _ _ hF').1
    refine ⟨rest, hbs, hB, hL, ?_, rv₀, fun x hx => ?_,
      framesB_congr hN hF (fun i hi hi' => hc i (by omega) hi') (fun _ _ _ => rfl) hF'⟩
    · rw [retVal_mem hr, retVal_congr (fun i hi hi' => hc i hi (by omega))]; exact hret
    rw [hv x hx]; simp only [callerView]
    cases hs : C.saves P g x
    · simp only [Bool.false_eq_true, ite_false]; exact (hreg x hx hs).symm
    · simp only [ite_true]; rw [hsave x (C.saves_lt _ _ _ hs) (C.save_lt _ _ _ hs)]

/-- The suspended caller's locations after a call. The caller, function `g` with locations at
word `jc` read in view `rv`, calls `g'`, whose locations start at word `jg`. The caller's frame
becomes `fc`, read in the view that takes a location `x < k` from the callee's save word when
the call saves it and from the callee's register otherwise, as `hsave`, `hfc` and `hreg` say. -/
theorem callerLocs_call {m' : Memory} {g g' : Nat} {fr fc : Flat.Frame} {jc jg : Nat}
    {rv rv' : RegView} (hl : LocsOk lo C.k C.c rv m' jc (calleeFrame P g) fr)
    (hsave : ∀ x, C.saves P g' x = true →
      word m' lo (jg + x) = if x < calleeFrame P g ∧ C.saves P g x = true then fc x else rv x)
    (hfc : ∀ x, x < calleeFrame P g → (C.saves P g' x = false ∨ C.saves P g x = false) →
      fc x = fr x)
    (hreg : ∀ x, x < C.k → C.saves P g' x = false → rv' x = rv x) :
    LocsOk lo C.k C.c (fun x => if x < C.k then callerView lo (C.saves P g') m' jg rv' x else rv x)
      m' jc (calleeFrame P g) fc := by
  intro x hx
  have hlx := hl x hx
  by_cases hxk : x < C.k
  · -- a register location: from the callee's save word or its register
    rw [ite_eq_left (Nat.lt_of_lt_of_le hxk (Nat.le_add_right _ _))] at hlx ⊢
    simp only [ite_eq_left hxk, callerView]
    cases hs' : C.saves P g' x
    · simp only [Bool.false_eq_true, ite_false]
      rw [hreg x hxk hs', hlx, hfc x hx (.inl hs')]
    · simp only [ite_true]; rw [hsave x hs']
      cases hg : C.saves P g x
      · rw [ite_eq_right (by simp), hlx, hfc x hx (.inr hg)]
      · rw [ite_eq_left ⟨hx, rfl⟩]
  · -- a caller-saved location or a slot: unchanged
    have hs' : C.saves P g' x = false := by
      cases h : C.saves P g' x
      · rfl
      · have := C.saves_lt P g' x h; omega
    rw [hfc x hx (.inl hs'), ← hlx]
    by_cases hxK : x < C.k + C.c
    · simp only [ite_eq_left hxK, ite_eq_right hxk]
    · simp only [ite_eq_right hxK]

/-- A fill whose gap is the callee's `8 * (next - off)` places the callee's block at word
`j' + off` of the callee's frame at `j'`, which lies `next` words below the caller's frame word
`j`, the running block's `below`. -/
theorem framesB_calleeBase {b : Blocks} {g g' : Nat} {fr : Flat.Frame} {st : List Lin.Act}
    {j j' : Nat} {rv : RegView} {r : UInt64} (hN : lo + 8 * N < 2 ^ 64)
    (hFr : FramesB C P AP symTab lo N m h D M g fr st b.live j rv r)
    (hj : j' + C.next (calleeFn P g') = j)
    (hgap : (b.oracle b.calls).gap = 8 * (C.next (calleeFn P g') - C.off (calleeFn P g'))) :
    b.calleeBase (calleeFn P g').data = wa lo (j' + C.off (calleeFn P g')) := by
  have hle := (framesB_le _ _ _ _ _ _ _ hFr).1
  have hnx := C.next_ge (calleeFn P g')
  have hdw := C.off_data (calleeFn P g')
  have hd8 := (calleeFn P g').data_le_dataW
  obtain ⟨blk, rest, hbs, hbelow⟩ := framesB_head hFr
  have hcur : b.cur = blk := (List.cons.inj hbs).1
  rw [Blocks.calleeBase_eq b (by rw [hgap]; omega)
    (by rw [hgap]; simp only [gapCap]; omega), hcur, hbelow, hgap, ← hj,
    show j' + C.next (calleeFn P g') = j' + C.off (calleeFn P g') +
      (C.next (calleeFn P g') - C.off (calleeFn P g')) by omega,
    ← wa_add_words, UInt64.add_sub_cancel]

/-- A call pushes the callee and its block onto `FramesB`. The caller, function `g` at word `j`,
calls `g'`, whose frame is at `j' = j - next`. The oracle's fill for this call has the gap
`8 * (next - off)` and the drop `8 * off`, so the callee's block is placed at `wa lo (j' + off)`
with `below` at `wa lo j'`, and the fill's bytes are the machine's bytes there, so the block is
related in the heap that `enterHeap` gives. Every older block lies in words from `j` on, which
the call keeps and `enterHeap` does not touch. The locations are as in `frames_call`. -/
theorem framesB_call {m' : Memory} {b : Blocks} {g g' : Nat} {fr fc fr' : Flat.Frame}
    {st : List Lin.Act} {j j' : Nat} {rv rv' : RegView} {r r' : UInt64} {act : Lin.Act}
    (hN : lo + 8 * N < 2 ^ 64)
    (hFr : FramesB C P AP symTab lo N m h D M g fr st b.live j rv r)
    (hlra : C.lra (calleeFn P g) = false) (hact : act.fn = g ∧ act.frame = fc)
    (hj : j' + C.next (calleeFn P g') = j) (hF : Memory.Frame m m') (hR : Region m' lo N)
    (hfill : (b.oracle b.calls).gap = 8 * (C.next (calleeFn P g') - C.off (calleeFn P g')) ∧
      (b.oracle b.calls).drop = 8 * C.off (calleeFn P g') ∧
      ∀ t, t < (calleeFn P g').data → (b.oracle b.calls).bytes t =
        m'.bytes (wa lo (j' + C.off (calleeFn P g')) + UInt64.ofNat t))
    (hL : LocsOk lo C.k C.c rv' m' j' (calleeFrame P g') fr')
    (hra : RetOk C P AP symTab act g' (retVal C P lo m' g' j' r'))
    (hkeep : ∀ i, j ≤ i → i < N → word m' lo i = word m lo i)
    (hsave : ∀ x, C.saves P g' x = true → word m' lo (j' + x) =
      if x < calleeFrame P g ∧ C.saves P g x = true then fc x else rv x)
    (hfc : ∀ x, x < calleeFrame P g → (C.saves P g' x = false ∨ C.saves P g x = false) →
      fc x = fr x)
    (hreg : ∀ x, x < C.k → C.saves P g' x = false → rv' x = rv x) :
    FramesB C P AP symTab lo N m' (b.enterHeap h (calleeFn P g').data) D M g' fr' (act :: st)
      (b.push (calleeFn P g').data).live j' rv' r' := by
  obtain ⟨h1, h2⟩ := hact
  have hle := (framesB_le _ _ _ _ _ _ _ hFr).1
  have hnx := C.next_ge (calleeFn P g')
  have hdw := C.off_data (calleeFn P g')
  have hd8 := (calleeFn P g').data_le_dataW
  have hw' : (wa lo (j' + C.off (calleeFn P g'))).toNat = lo + 8 * (j' + C.off (calleeFn P g')) :=
    wa_toNat (by omega)
  -- the fill's gap places the callee's block in its frame, and its drop puts `below` at `j'`
  have hbase := framesB_calleeBase hN hFr hj hfill.1
  have hlive : (b.push (calleeFn P g').data).live =
      ⟨wa lo (j' + C.off (calleeFn P g')), (calleeFn P g').data, wa lo j'⟩ :: b.live := by
    simp only [Blocks.push, Blocks.live, hbase, hfill.2.1, ← wa_add_words, UInt64.add_sub_cancel]
  -- the caller's activations, in the new memory and heap
  have hFc := framesB_congr (h' := b.enterHeap h (calleeFn P g').data) hN hF hkeep
    (fun y hy hy' => by
      simp only [Blocks.enterHeap, hbase]
      apply initBlock_outside
      simp only [UInt64.toNat_sub, hw']
      rw [show 2 ^ 64 - (lo + 8 * (j' + C.off (calleeFn P g'))) + y.toNat =
          2 ^ 64 + (y.toNat - (lo + 8 * (j' + C.off (calleeFn P g')))) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega) hFr
  rw [hlive]
  refine ⟨b.live, rfl, fun t ht => ?_, hL, hra,
    fun x => if x < C.k then callerView lo (C.saves P g') m' j' rv' x
      else rv x, fun x hx => by simp only [ite_eq_left hx], ?_⟩
  · -- the fresh block: the region's bytes, filled with the machine's bytes
    have hR' := hR.rw (8 * (j' + C.off (calleeFn P g')) + t) (by omega)
    have ha : wa lo (j' + C.off (calleeFn P g')) + UInt64.ofNat t =
        UInt64.ofNat (lo + (8 * (j' + C.off (calleeFn P g')) + t)) := by
      rw [wa_add, Nat.add_assoc]
    refine ⟨by rw [ha]; exact hR'.1, by rw [ha]; exact hR'.2, ?_⟩
    simp only [Blocks.enterHeap, hbase]
    rw [initBlock_inside _ _ _ ht (by omega)]
    exact (hfill.2.2 t ht).symm
  · -- the suspended caller, in the view the callee's saves and registers give
    rw [h1, h2, hj]
    exact framesB_update hN hFc ⟨rfl, rfl, fun _ _ => rfl⟩ (framesB_blockOk hFc)
      (callerLocs_call (framesB_locs hFc) hsave hfc hreg) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun x hxk hs => by
        simp only [ite_eq_left hxk, callerView]
        cases hs' : C.saves P g' x
        · simp only [Bool.false_eq_true, ite_false]; exact hreg x hxk hs'
        · simp only [ite_true]; rw [hsave x hs', ite_eq_right (by simp [hs])])
      (fun h => absurd h (by rw [hlra]; decide))

/-- A return pops the callee and its block from `FramesB`. The caller's frame at
`j' = j + next` holds `fr'` in its locations after the return sequence, its save words, its
block's bytes and every word above its frame are unchanged, and its preserved registers that a
call to it does not save hold what `callerView` gives. -/
theorem framesB_ret {m' : Memory} {b : Blocks} {g : Nat} {fr fr' : Flat.Frame} {act : Lin.Act}
    {st : List Lin.Act} {j j' : Nat} {rv rv' : RegView} {r : UInt64} (hN : lo + 8 * N < 2 ^ 64) (hFr : FramesB C P AP symTab lo N m h D M g fr (act :: st) b.live j rv r)
    (hj : j' = j + C.next (calleeFn P g)) (hF : Memory.Frame m m')
    (hL : LocsOk lo C.k C.c rv' m' j' (calleeFrame P act.fn) fr')
    (hsave : ∀ x, x < min C.k (calleeFrame P act.fn) → x < C.off (calleeFn P act.fn) →
      word m' lo (j' + x) =
        word m lo (j' + x))
    (hc : ∀ i, j' + C.fw (calleeFn P act.fn) ≤ i → i < N → word m' lo i = word m lo i)
    (hblk : ∀ t, t < (calleeFn P act.fn).data →
      m'.bytes (wa lo (j' + C.off (calleeFn P act.fn)) + UInt64.ofNat t) =
        m.bytes (wa lo (j' + C.off (calleeFn P act.fn)) + UInt64.ofNat t))
    (hreg : ∀ x, x < C.k → C.saves P act.fn x = false →
      rv' x = callerView lo (C.saves P g) m j rv x) :
    FramesB C P AP symTab lo N m' h D M act.fn fr' st b.pop.live j' rv' 0 := by
  obtain ⟨rest, hbs, -, -, -, rv₀, hv, hF'⟩ := hFr
  -- the live blocks below the callee's are the caller's and older, which `pop` leaves
  have hpop : b.pop.live = rest := by
    obtain ⟨blk, rest', hrest, -⟩ := framesB_head hF'
    rcases b with ⟨o, n, c, s⟩
    simp only [Blocks.live, List.cons.injEq] at hbs
    obtain ⟨-, rfl⟩ := hbs
    subst hrest; rfl
  rw [hpop]; subst hj
  exact framesB_update hN hF' hF (blockOk_bytes (framesB_blockOk hF') hF hblk) hL hsave hc
    (fun x h1 h2 => (hreg x h1 h2).trans (hv x h1).symm) (fun _ => rfl)

end Blocks

/-! ## The relation of a running Lin state to a machine state -/

section Rel
variable {A : Asm.Arch} (C : Conv A) (P : Lin.Prog) (AP : Asm.Prog A) (symTab : String → Option UInt64)
  (lo N : Nat)

/-- Lin's start for selected code under convention `C`, for a stack oracle and initial heap: the
root block is the data region `[C.base symTab, C.base symTab + P.mem)`, and the root's callees are
placed below the root activation's frame word `jRoot`. -/
def Conv.start (oracle : StackOracle) (heap : Flat.Heap) (jRoot : Nat) : Start :=
  ⟨oracle, heap, ⟨C.base symTab, P.mem, wa lo jRoot⟩⟩

/-- A running Lin state `s` is matched by the machine state `m`: the machine is in the code of Lin
function `fn`, whose Asm function is `f` at address `a`, with its frame at stack word `j`, and the
stack below it holds the suspended activations. This is proof-only evidence: every field is a fact
about `m`, and the simulation proves them all again after each step. -/
structure MatchAt (s : Lin.State) (m : MState A.isa.Regs) (fn : Lin.Fn) (f : Asm.Fn A)
    (a : UInt64) (j : Nat) : Prop where
  /-- the machine's world is Lin's world -/
  world : m.world = s.world
  /-- the world has not halted -/
  run : s.world.halted = false
  /-- no byte of memory is both writable and executable -/
  wx : m.mem.WxorX
  /-- the program's code and data are loaded in memory -/
  loaded : AP.Loaded symTab m.mem
  /-- the `8 * N` bytes of the stack region from address `lo` are readable and writable -/
  region : Region m.mem lo N
  /-- the running function is `fn` -/
  hfn : P.funs[s.fn]? = some fn
  /-- the running function's Asm code is `f` -/
  hf : AP.funs[s.fn]? = some f
  /-- the running function's address is `a` -/
  addr : symTab f.name = some a
  /-- the address, the region base and the frame word meet the convention's invariants -/
  ok : C.ok a lo j
  /-- the position lies within the function's code -/
  pc : s.pc ≤ fn.code.length
  /-- the program counter is at the label of the running position -/
  rip : A.isa.pc m.regs = a + UInt64.ofNat (f.labelOff s.pc)
  /-- the stack pointer names the running frame's word -/
  sp : A.isa.sp m.regs = wa lo j
  /-- the machine stack holds the running frame and the suspended activations -/
  frames : FramesB C P AP symTab lo N m.mem s.mem (C.base symTab) P.mem s.fn s.frame s.stack
    s.blocks.live j (C.reg m.regs) (C.ra m.regs)
  /-- the stack of activations is within the static stack bound -/
  chain : Lin.BChain C.frameModel P (C.root P) s.fn s.stack
  /-- the data region holds Lin's memory -/
  data : DataOk C P symTab lo m.mem s.mem
  /-- every function's address meets the convention's invariant -/
  syms : ∀ g ∈ AP.funs, ∀ b, symTab g.name = some b → C.fnAddr b
  /-- the convention's invariant of the registers holds -/
  regOk : C.regOk symTab m.regs
  /-- the convention's invariant of memory for system calls holds -/
  sys : C.sys symTab m.mem
  /-- A system call made with `sp` at stack word `i` writes its extra bytes below that word,
  outside the data region and where memory is writable, so never in the program's constants. -/
  scr : ∀ i y, C.scr symTab lo (wa lo i) y → y.toNat < lo + 8 * i ∧
    (∀ D, symTab memSym = some D → y.toNat < D.toNat ∨ D.toNat + P.mem ≤ y.toNat) ∧
    m.mem.writable y = true

/-- `sp` is within the static stack bound of the bottom activation, with the room `C.win` of
system-call code, below the top of the stack region. -/
def SpBound (x : MState A.isa.Regs) : Prop :=
  (wa lo N - A.isa.sp x.regs).toNat ≤ C.need P + C.win

end Rel

variable {A : Asm.Arch} {C : Conv A} {P : Lin.Prog} {AP : Asm.Prog A}
  {symTab : String → Option UInt64} {lo N : Nat}

section Match
variable {s s' : Lin.State} {m m' : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64}
  {j : Nat}

/-- A related machine state has not halted. -/
theorem MatchAt.halted (hM : MatchAt C P AP symTab lo N s m fn f a j) : m.world.halted = false := by
  rw [hM.world]; exact hM.run

/-- The running frame's locations hold its Lin frame, in registers below `k` and in stack words
above. -/
theorem MatchAt.locs (hM : MatchAt C P AP symTab lo N s m fn f a j) :
    LocsOk lo C.k C.c (C.reg m.regs) m.mem j fn.frame s.frame := by
  have := framesB_locs hM.frames
  rwa [calleeFrame_eq hM.hfn] at this

/-- The running activation of a function with data is not the bottom one, whose function has no
data, so its block is the head of the live blocks, at word `j + off` of its frame. -/
theorem MatchAt.cur_base (hM : MatchAt C P AP symTab lo N s m fn f a j) (hd : fn.data ≠ 0) :
    s.blocks.cur.base = wa lo (j + C.off fn) := by
  have hF := hM.frames
  have hcf := calleeFn_eq hM.hfn
  revert hF
  cases s.stack with
  | nil => intro hF; exact absurd (hcf ▸ hF.2.1) hd
  | cons act st =>
    intro hF
    obtain ⟨rest, hbs, -⟩ := hF
    rw [hcf] at hbs
    exact congrArg Block.base (List.cons.inj hbs).1

/-- The words of the running activation and of the suspended ones fit in the stack depth. -/
theorem MatchAt.depth_le (hM : MatchAt C P AP symTab lo N s m fn f a j) :
    8 * N + C.botTop ≤ 8 * j + s.depth C.frameModel P := by
  have := framesB_depth _ _ _ _ _ _ _ fn hM.hfn hM.frames
  simp only [Lin.State.depth]; omega

/-- The running frame lies in the region. -/
theorem MatchAt.room (hM : MatchAt C P AP symTab lo N s m fn f a j) : j + C.fw fn ≤ N :=
  calleeFn_eq hM.hfn ▸ (framesB_le _ _ _ _ _ _ _ hM.frames).1

/-- At a related state, the frame word `j` is within the region, and the stack below the top
fits the static bound. -/
theorem matchAt_room (hM : MatchAt C P AP symTab lo N s m fn f a j) :
    j ≤ N ∧ 8 * (N - j) ≤ C.need P := by
  have h1 := (framesB_le _ _ _ _ _ _ _ hM.frames).1
  have h2 := Lin.depth_le_of_bchain C.frameModel P _ s hM.chain
  unfold Conv.need
  have h3 := hM.depth_le
  omega

/-- A state whose `sp` is word `i` of the region, at or above a related frame, is within the
bound. -/
theorem spBound_of_match (hM : MatchAt C P AP symTab lo N s m fn f a j) {x : MState A.isa.Regs}
    {i : Nat} (hi : j ≤ i) (hiN : i ≤ N) (h : A.isa.sp x.regs = wa lo i) : SpBound C P lo N x := by
  have := matchAt_room hM
  have htop := hM.region.top
  unfold SpBound; rw [h]
  have : lo + 8 * i ≤ lo + 8 * N := by omega
  simp only [wa, UInt64.toNat_sub, UInt64.toNat_ofNat']
  simp; omega

theorem spBound_of_keep (hM : MatchAt C P AP symTab lo N s m fn f a j) {x : MState A.isa.Regs}
    (h : A.isa.sp x.regs = A.isa.sp m.regs) : SpBound C P lo N x :=
  spBound_of_match hM (Nat.le_refl _) (matchAt_room hM).1 (h.trans hM.sp)

/-- A step that stays in the running activation re-establishes the relation when the running
frame's locations hold the new frame and the frame's save words, every word above the frame and
the registers of the locations beyond it are unchanged. -/
theorem matchAt_local (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hfn : s'.fn = s.fn) (hst : s'.stack = s.stack) (hbl : s'.blocks = s.blocks)
    (hmemL : s'.mem = s.mem) (hw : m'.world = s'.world)
    (hh : s'.world.halted = false) (hwx : m'.mem.WxorX) (hF : Memory.Frame m.mem m'.mem)
    (hR : Region m'.mem lo N) (hpc : s'.pc ≤ fn.code.length)
    (hrip : A.isa.pc m'.regs = a + UInt64.ofNat (f.labelOff s'.pc))
    (hsp : A.isa.sp m'.regs = wa lo j)
    (hblk : BlockOk m'.mem s.mem (wa lo (j + C.off fn)) fn.data)
    (hS : LocsOk lo C.k C.c (C.reg m'.regs) m'.mem j fn.frame s'.frame)
    (hsave : ∀ x, x < min C.k fn.frame → x < C.off fn →
      word m'.mem lo (j + x) = word m.mem lo (j + x))
    (hc : ∀ k, j + C.fw fn ≤ k → k < N → word m'.mem lo k = word m.mem lo k)
    (hreg : ∀ x, x < C.k → C.saves P s.fn x = false → C.reg m'.regs x = C.reg m.regs x)
    (hD : DataOk C P symTab lo m'.mem s'.mem) (hB : C.regOk symTab m'.regs)
    (hra : C.lra fn = true → C.ra m'.regs = C.ra m.regs) :
    MatchAt C P AP symTab lo N s' m' fn f a j := by
  have hfr := calleeFrame_eq hM.hfn
  have hfw := calleeFn_eq hM.hfn
  refine ⟨hw, hh, hwx, loaded_frame hM.loaded hM.wx hF, hR, hfn ▸ hM.hfn, hfn ▸ hM.hf, hM.addr,
    hM.ok, hpc, hrip, hsp, ?_, by rw [hfn, hst]; exact hM.chain, hD, hM.syms, hB, C.sys_frame _ _ _ hM.sys hF, scr_frame hM.scr hF⟩
  rw [hfn, hst, hbl, hmemL]
  exact framesB_update (by have := hM.region.top; omega) hM.frames hF (by rw [hfw]; exact hblk)
    (by rw [hfr]; exact hS) (by rw [hfr, hfw]; exact hsave) (by rw [hfw]; exact hc) hreg
    (by rw [hfw]; exact hra)

/-- A step that changes neither memory, the frame, the world, `sp` nor a location's register
re-establishes the relation at the new `pc`. -/
theorem matchAt_keep (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hfn : s'.fn = s.fn) (hst : s'.stack = s.stack) (hbl : s'.blocks = s.blocks) (hfr : s'.frame = s.frame)
    (hmemL : s'.mem = s.mem) (hwL : s'.world = s.world) (hmem : m'.mem = m.mem)
    (hw : m'.world = m.world) (hsp : A.isa.sp m'.regs = A.isa.sp m.regs)
    (hpc : s'.pc ≤ fn.code.length) (hrip : A.isa.pc m'.regs = a + UInt64.ofNat (f.labelOff s'.pc))
    (hreg : ∀ x, x < C.k + C.c → C.reg m'.regs x = C.reg m.regs x) (hB : C.regOk symTab m'.regs)
    (hra : C.ra m'.regs = C.ra m.regs) :
    MatchAt C P AP symTab lo N s' m' fn f a j :=
  matchAt_local hM hfn hst hbl hmemL (hw.trans (hM.world.trans hwL.symm)) (hwL ▸ hM.run) (hmem ▸ hM.wx)
    (hmem ▸ Memory.Frame.refl _) (hmem ▸ hM.region) hpc hrip (hsp.trans hM.sp)
    (by have := framesB_blockOk hM.frames; rw [calleeFn_eq hM.hfn] at this; rw [hmem]; exact this)
    (hmem ▸ hfr ▸ locsOk_view hreg hM.locs) (fun _ _ _ => by rw [hmem]) (fun _ _ _ => by rw [hmem])
    (fun x hx _ => hreg x (by omega)) (hmem ▸ hmemL ▸ hM.data) hB (fun _ => hra)

/-- An access that a live block allows lies in a range whose bytes the machine holds as Lin's
heap: the data region or the block itself. The range lies below `2 ^ 47`. -/
theorem MatchAt.access (hM : MatchAt C P AP symTab lo N s m fn f a j) {ad : UInt64} {n : Nat}
    (hh : s.blocks.holds ad n = true) :
    ∃ (B : UInt64) (size : Nat), DataRel B size m.mem (hshift s.mem B) ∧
      B.toNat + size ≤ 2 ^ 47 ∧ (ad - B).toNat + n ≤ size ∧
      ((B = C.base symTab ∧ size = P.mem) ∨ lo + 8 * j ≤ B.toNat) := by
  simp only [Blocks.holds, List.any_eq_true] at hh
  obtain ⟨blk, hb, hin⟩ := hh
  have htop := hM.region.top
  obtain ⟨Dm, hDm, hDlo, hDR⟩ := hM.data
  have hbase : C.base symTab = Dm := Conv.base_of hDm
  have hpl := framesB_blocks (by rw [hbase]; omega) (by omega) hM.frames blk hb
  have hin' := of_decide_eq_true hin
  refine ⟨blk.base, blk.size, ?_, by rcases hpl with h | h <;> omega, sub_toNat_le hin',
    framesB_blocks_root (by omega) hM.frames blk hb⟩
  rcases framesB_live hM.frames blk hb with ⟨e1, e2⟩ | e
  · rw [e1, e2, hbase]; rw [hbase] at hDR; exact hDR
  · exact dataRel_shift.2 e

/-- A step that stays in the running activation and writes `n` bytes at `ad` inside a live block,
as Lin's heap does, re-establishes the relation when the frame and the location registers are
unchanged.
The write misses every save word, slot and return-address word, so only the blocks change. -/
theorem matchAt_store (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hfn : s'.fn = s.fn) (hst : s'.stack = s.stack) (hbl : s'.blocks = s.blocks)
    (hw : m'.world = s'.world) (hh : s'.world.halted = false) (hwx : m'.mem.WxorX)
    (hF : Memory.Frame m.mem m'.mem) (hpc : s'.pc ≤ fn.code.length)
    (hrip : A.isa.pc m'.regs = a + UInt64.ofNat (f.labelOff s'.pc))
    (hsp : A.isa.sp m'.regs = wa lo j) {ad : UInt64} {n : Nat}
    (hacc : s.blocks.holds ad n = true)
    (hout : ∀ y, ¬ Memory.InRange ad n y → m'.mem.bytes y = m.mem.bytes y)
    (hin : ∀ y, Memory.InRange ad n y → m'.mem.bytes y = s'.mem y)
    (hho : ∀ y, ¬ Memory.InRange ad n y → s'.mem y = s.mem y) (hfr' : s'.frame = s.frame)
    (hregs : ∀ x, x < C.k + C.c → C.reg m'.regs x = C.reg m.regs x)
    (hB : C.regOk symTab m'.regs) (hra : C.lra fn = true → C.ra m'.regs = C.ra m.regs) :
    MatchAt C P AP symTab lo N s' m' fn f a j := by
  have htop := hM.region.top
  obtain ⟨Dm, hDm, hDlo, -⟩ := hM.data
  have hbase : C.base symTab = Dm := Conv.base_of hDm
  have hfr := calleeFrame_eq hM.hfn
  have hfw := calleeFn_eq hM.hfn
  have hacc' : ∃ blk ∈ s.blocks.live, Lin.inDataN blk.base blk.size ad n = true := by
    simpa [Blocks.holds, List.any_eq_true] using hacc
  -- the write keeps the old frame's relation in the new memory and heap
  have h1 := framesB_store hM.frames (by omega) (by rw [hbase]; omega) hacc' hF hout hin hho
  refine ⟨hw, hh, hwx, loaded_frame hM.loaded hM.wx hF, region_frame hM.region hF,
    hfn ▸ hM.hfn, hfn ▸ hM.hf, hM.addr, hM.ok, hpc, hrip, hsp, ?_, by rw [hfn, hst]; exact hM.chain,
    dataOk_write hM.data hF hout hin hho, hM.syms, hB, C.sys_frame _ _ _ hM.sys hF,
    scr_frame hM.scr hF⟩
  -- then the new frame and registers, with memory unchanged
  rw [hfn, hst, hbl, hfr']
  exact framesB_update (by omega) h1 (Memory.Frame.refl _) (framesB_blockOk h1)
    (locsOk_view hregs (framesB_locs h1)) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun x hx _ => hregs x (by omega)) (by rw [hfw]; exact hra)

/-- A `tick` has an empty block, so the relation holds at the next position with no machine
step. -/
theorem matchAt_tick (hM : MatchAt C P AP symTab lo N s m fn f a j) {costModel : CostModel} {oracle : Oracle}
    {t : Flat.Tick} (hi : fn.code[s.pc]? = some (.tick t)) (hblk : f.blocks[s.pc]? = some []) :
    MatchAt C P AP symTab lo N (Lin.exec costModel (C.base symTab) oracle P fn (.tick t) s |>.getD s) m fn f a j := by
  have hlt := pc_lt hi
  refine matchAt_keep hM rfl rfl rfl rfl rfl rfl rfl rfl rfl (by show s.pc + 1 ≤ _; omega) ?_
    (fun _ _ => rfl) hM.regOk rfl
  rw [hM.rip, show ((Lin.exec costModel (C.base symTab) oracle P fn (.tick t) s).getD s).pc = s.pc + 1 from rfl,
    labelOff_succ f hblk]; rfl

/-- The static stack bound leaves room for a callee's frame and data block below the running one. -/
theorem MatchAt.room_call (hM : MatchAt C P AP symTab lo N s m fn f a j)
    (hB : C.need P ≤ 8 * N) {g : Nat} {args : List Operand} {d : Nat}
    (hi : fn.code[s.pc]? = some (.call g args d)) (hg : g < s.fn) {gf : Lin.Fn}
    (hgf : P.funs[g]? = some gf) :
    C.frameModel.frame gf.frame + 8 * gf.dataW + C.botTop ≤ 8 * j := by
  have h1 := Lin.bchain_le C.frameModel P _ s.stack s.fn hM.chain
  unfold Conv.need at hB

  have h2 := Lin.need_call C.frameModel P s.fn fn hM.hfn g args d (List.mem_of_getElem? hi) hg
  have h3 := Lin.frameBytes_le C.frameModel P g
  have h4 := hM.depth_le
  simp only [Lin.Prog.frameBytes, hgf] at h3
  simp only [Lin.State.depth] at h4
  omega

/-- The machine state `m'` is the arrival that follows state `m`: the function at address `addr`
has been entered at, or returned to, its code label `labelOff` with its frame at stack word `j'`.
This is proof-only evidence, and each field is a fact that a call sequence, an entry sequence or a
return sequence establishes about the registers and the memory. -/
structure Arrival (C : Conv A) (symTab : String → Option UInt64) (lo N : Nat) (m m' : MState A.isa.Regs)
    (addr : UInt64) (labelOff j' : Nat) : Prop where
  /-- the world is unchanged -/
  world : m'.world = m.world
  /-- memory changed only by stores that keep page size, permissions and unwritable bytes -/
  frame : Memory.Frame m.mem m'.mem
  /-- the words below the stack region are unchanged -/
  low : LowSame lo m.mem m'.mem
  /-- the stack region is still readable and writable -/
  region : Region m'.mem lo N
  /-- the function's address, the region base and the frame word meet the convention's invariants -/
  ok : C.ok addr lo j'
  /-- the program counter is at the code label `labelOff` of the function at `addr` -/
  pc : A.isa.pc m'.regs = addr + UInt64.ofNat labelOff
  /-- the stack pointer names word `j'` -/
  sp : A.isa.sp m'.regs = wa lo j'
  /-- the convention's invariant of the registers holds -/
  regOk : C.regOk symTab m'.regs

/-- The relation at a callee's entry, for any number `k` of register locations. After a call
block and the callee's entry sequence, the callee's frame at word `j'` holds a frame `cf` in its
locations, the return address is in its word, and every word from `j` on
is unchanged. The caller's registers that the call saves and `keep` names are in the callee's
save words `x`, and its other location registers are unchanged. `keep` names every register
location except those of the caller's frame that a call to the caller saves too. The suspended
caller's frame is then `savedFrame`. The oracle's fill for this call, `hfill`, has the gap
`8 * (next - off)`, the drop `8 * off` and the machine's bytes of the callee's block, so Lin
places the callee's block at `wa lo (j' + off)` with the bytes the machine holds there. -/
theorem matchAt_call (hM : MatchAt C P AP symTab lo N s m fn f a j) {g : Nat} {args : List Operand}
    {d : Nat} (hi : fn.code[s.pc]? = some (.call g args d)) (hg : g < s.fn) {gf : Lin.Fn}
    (hgf : P.funs[g]? = some gf) {fg : Asm.Fn A} (hfg : AP.funs[g]? = some fg) {ag : UInt64}
    (hag : symTab fg.name = some ag) {j' : Nat} (hj : j' + C.next gf = j)
    (arrive : Arrival C symTab lo N m m' ag (fg.labelOff 0) j')
    {cf : Flat.Frame} (hL : LocsOk lo C.k C.c (C.reg m'.regs) m'.mem j' gf.frame cf)
    (hra : (if C.lra gf then C.ra m'.regs else word m'.mem lo (j' + C.raW gf)) =
      a + UInt64.ofNat (f.labelOff s.pc + C.retOff P s.fn s.pc g args d))
    (hkeep : ∀ k, j ≤ k → k < N → word m'.mem lo k = word m.mem lo k) {keep : Nat → Bool}
    (hkF : ∀ x, x < C.k → ¬(x < fn.frame ∧ C.saves P s.fn x = true) → keep x = true)
    (hsave : ∀ x, C.saves P g x = true → keep x = true →
      word m'.mem lo (j' + x) = C.reg m.regs x)
    (hreg : ∀ x, x < C.k → C.saves P g x = false → C.reg m'.regs x = C.reg m.regs x)
    (hfill : (s.blocks.oracle s.blocks.calls).gap = 8 * (C.next gf - C.off gf) ∧
      (s.blocks.oracle s.blocks.calls).drop = 8 * C.off gf ∧
      ∀ t, t < gf.data → (s.blocks.oracle s.blocks.calls).bytes t =
        m'.mem.bytes (wa lo (j' + C.off gf) + UInt64.ofNat t)) :
    MatchAt C P AP symTab lo N ⟨g, 0, cf,
      ⟨s.fn, s.pc + 1, savedFrame lo (C.saves P g) keep m'.mem j' s.frame, d⟩ :: s.stack,
      s.blocks.enterHeap s.mem gf.data, s.world, s.clock, s.blocks.push gf.data⟩ m' gf fg ag j' := by
  obtain ⟨hw, hF, hlow, hR, hok, hpc, hsp, hB⟩ := arrive
  have hfr := calleeFrame_eq (P := P) hgf
  have hfw := calleeFn_eq (P := P) hgf
  have hfn := calleeFrame_eq (P := P) hM.hfn
  have hlocs := hM.locs
  have htop := hR.top
  have hN : lo + 8 * N < 2 ^ 64 := by omega
  have hFr := hM.frames
  have hle := (framesB_le _ _ _ _ _ _ _ hFr).1
  have hnx := C.next_ge gf
  have hdw := C.off_data gf
  have hd8 := gf.data_le_dataW
  -- the callee's block is at `wa lo (j' + off)`, from `lo` up, so the data region keeps its bytes
  have hbase : s.blocks.calleeBase gf.data = wa lo (j' + C.off gf) := by
    have := framesB_calleeBase (g' := g) hN hFr (by rw [hfw]; exact hj) (by rw [hfw]; exact hfill.1)
    rwa [hfw] at this
  have hDok : DataOk C P symTab lo m'.mem (s.blocks.enterHeap s.mem gf.data) :=
    dataOk_heap (by omega) (dataOk_keep (by omega) hM.data hF hlow) fun y hy => by
      simp only [Blocks.enterHeap, hbase]
      apply initBlock_outside
      have hw' : (wa lo (j' + C.off gf)).toNat = lo + 8 * (j' + C.off gf) := wa_toNat (by omega)
      simp only [UInt64.toNat_sub, hw']
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hFr' := framesB_call (b := s.blocks) (g' := g)
    (act := ⟨s.fn, s.pc + 1, savedFrame lo (C.saves P g) keep m'.mem j' s.frame, d⟩)
    hN hFr (by rw [calleeFn_eq hM.hfn]; exact C.lra_of_call hi) ⟨rfl, rfl⟩
    (by rw [hfw]; exact hj) hF hR (by rw [hfw]; exact hfill) (by rw [hfr]; exact hL)
    ⟨fn, args, f, a, hM.hfn, Nat.succ_pos _, by simpa using hi, hM.hf, hM.addr,
      by simp only [retVal, hfw]; simpa using hra⟩ hkeep (fun x hx => ?_) (fun x hx hx' => ?_) hreg
  · rw [hfw] at hFr'
    exact ⟨hw.trans hM.world, hM.run, hF.wxorx hM.wx, loaded_frame hM.loaded hM.wx hF, hR, hgf,
      hfg, hag, hok, Nat.zero_le _, hpc, hsp, hFr',
      ⟨Lin.need_call C.frameModel P s.fn fn hM.hfn g args d (List.mem_of_getElem? hi) hg, hM.chain⟩,
      hDok, hM.syms, hB, C.sys_frame _ _ _ hM.sys hF, scr_frame hM.scr hF⟩
  · have hxk := C.saves_lt P g x hx; rw [hfn]
    simp only [savedFrame]
    cases hk : keep x
    · have hxF : x < fn.frame ∧ C.saves P s.fn x = true :=
        Classical.byContradiction fun h => by rw [hkF x (by omega) h] at hk; cases hk
      rw [ite_eq_left hxF, ite_eq_left ⟨hx, rfl⟩]
    · rw [hsave x hx hk]
      split
      · rw [ite_eq_right (by simp)]
        have := hlocs x ‹_ ∧ _›.1; rwa [ite_eq_left (by omega)] at this
      · rfl
  · rw [hfn] at hx; simp only [savedFrame]
    cases hs : C.saves P g x
    · rw [ite_eq_right (by simp)]
    · have hxk := C.saves_lt P g x hs
      have hk : keep x = true := hkF x (by omega) fun h => by
        rcases hx' with h' | h'
        · exact absurd h' (by simp [hs])
        · rw [h.2] at h'; cases h'
      rw [ite_eq_right (by simp [hk])]

/-- The caller of the running activation has a function, a call at the position before its
return position, a return address in the word above the running frame, and room for its frame
in the region. -/
theorem MatchAt.caller (hM : MatchAt C P AP symTab lo N s m fn f a j) {act : Lin.Act}
    {st : List Lin.Act} (hst : s.stack = act :: st) :
    ∃ (fa : Lin.Fn) (args : List Operand) (fc : Asm.Fn A) (addr : UInt64),
      P.funs[act.fn]? = some fa ∧ AP.funs[act.fn]? = some fc ∧ symTab fc.name = some addr ∧
      0 < act.pc ∧ fa.code[act.pc - 1]? = some (.call s.fn args act.dst) ∧
      (if C.lra fn then C.ra m.regs else word m.mem lo (j + C.raW fn)) =
        addr + UInt64.ofNat (fc.labelOff (act.pc - 1) + C.retOff P act.fn (act.pc - 1) s.fn args act.dst) ∧
      j + C.next fn + C.fw fa ≤ N := by
  have hFr := hM.frames
  rw [hst] at hFr
  obtain ⟨_rest, _hbs, _hB, _hL, ⟨fa, args, fc, addr, hfa, hpc0, hcall, hfc, hσ, hra⟩, _rv, _hv, hFr'⟩ := hFr
  have := (framesB_le _ _ _ _ _ _ _ hFr').1
  simp only [retVal] at hra
  rw [calleeFn_eq hM.hfn] at hra this
  rw [calleeFn_eq hfa] at this
  exact ⟨fa, args, fc, addr, hfa, hfc, hσ, hpc0, hcall, hra, this⟩

/-- The caller of the running activation holds its frame in its locations, in a view that agrees
below `k` with the `callerView` of the machine's registers. -/
theorem MatchAt.callerLocs (hM : MatchAt C P AP symTab lo N s m fn f a j) {act : Lin.Act}
    {st : List Lin.Act} (hst : s.stack = act :: st) {fa : Lin.Fn} (hfa : P.funs[act.fn]? = some fa) :
    ∃ rv₀ : RegView,
      (∀ x, x < C.k → rv₀ x = callerView lo (C.saves P s.fn) m.mem j (C.reg m.regs) x) ∧
      LocsOk lo C.k C.c rv₀ m.mem (j + C.next fn) fa.frame act.frame := by
  have hFr := hM.frames
  rw [hst] at hFr
  obtain ⟨_rest, _hbs, _hB, _hL, _hret, rv₀, hv, hF'⟩ := hFr
  have hL := framesB_locs hF'
  rw [calleeFn_eq hM.hfn, calleeFrame_eq hfa] at hL
  exact ⟨rv₀, hv, hL⟩

/-- The relation back in the caller, for any number `k` of register locations. After a return
sequence and the caller's result stores, the caller's frame at `j' = j + next F` holds `fr'` in
its locations, read in the registers. Its save words and every word above it are unchanged, and
the registers of the locations that a call to the caller does not save hold what `callerView`
gives, as the callee's restores left them. -/
theorem matchAt_ret (hM : MatchAt C P AP symTab lo N s m fn f a j) {act : Lin.Act}
    {st : List Lin.Act} (hst : s.stack = act :: st) {fa : Lin.Fn} (hfa : P.funs[act.fn]? = some fa)
    {fc : Asm.Fn A} (hfc : AP.funs[act.fn]? = some fc) {addr : UInt64}
    (haddr : symTab fc.name = some addr) (hpcL : act.pc ≤ fa.code.length) {j' : Nat}
    (hj : j' = j + C.next fn) (arrive : Arrival C symTab lo N m m' addr (fc.labelOff act.pc) j')
    {fr' : Flat.Frame}
    (hL : LocsOk lo C.k C.c (C.reg m'.regs) m'.mem j' fa.frame fr')
    (hsave : ∀ x, x < min C.k fa.frame → x < C.off fa →
      word m'.mem lo (j' + x) = word m.mem lo (j' + x))
    (hc : ∀ i, j' + C.fw fa ≤ i → i < N → word m'.mem lo i = word m.mem lo i)
    (hblk : ∀ t, t < fa.data → m'.mem.bytes (wa lo (j' + C.off fa) + UInt64.ofNat t) =
      m.mem.bytes (wa lo (j' + C.off fa) + UInt64.ofNat t))
    (hreg : ∀ x, x < C.k → C.saves P act.fn x = false →
      C.reg m'.regs x = callerView lo (C.saves P s.fn) m.mem j (C.reg m.regs) x) :
    MatchAt C P AP symTab lo N ⟨act.fn, act.pc, fr', st, s.mem, s.world, s.clock, s.blocks.pop⟩ m' fa fc addr j' := by
  obtain ⟨hw, hF, hlow, hR, hok, hpc, hsp, hB⟩ := arrive
  have hFr := hM.frames
  rw [hst] at hFr
  have hfr := calleeFrame_eq (P := P) hfa
  have hfw := calleeFn_eq (P := P) hfa
  have hN : lo + 8 * N < 2 ^ 64 := by have := hR.top; omega
  -- the caller makes a call, so it keeps its return address in memory
  obtain ⟨fa', args, -, -, hfa', -, -, -, hcall, -, -⟩ := hM.caller hst
  rw [hfa] at hfa'; cases hfa'
  have hl : C.lra (calleeFn P act.fn) = false := by rw [hfw]; exact C.lra_of_call hcall
  rw [← hfr] at hL
  rw [← hfr, ← hfw] at hsave
  rw [← hfw] at hc hblk
  rw [← calleeFn_eq hM.hfn] at hj
  have hFr' := framesB_ret (b := s.blocks) hN hFr hj hF hL hsave hc hblk hreg
  refine ⟨hw.trans hM.world, hM.run, hF.wxorx hM.wx, loaded_frame hM.loaded hM.wx hF, hR, hfa,
    hfc, haddr, hok, hpcL, hpc, hsp,
    framesB_update hN hFr' (Memory.Frame.refl _) (framesB_blockOk hFr') (framesB_locs hFr')
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun h => absurd h (by rw [hl]; decide)),
    by have := hM.chain; rw [hst] at this; exact this.2,
    dataOk_keep (by have := hR.top; omega) hM.data hF hlow, hM.syms, hB,
    C.sys_frame _ _ _ hM.sys hF, scr_frame hM.scr hF⟩

end Match

/-! ## The instruction at the running position -/

section Ctx
variable {D : Selector A}

/-- Everything known about the instruction at the running position of a program selected by
`Sel.select D`. -/
structure Ctx (D : Selector A) (P : Lin.Prog) (AP : Asm.Prog A) (symTab : String → Option UInt64)
    (s : Lin.State) (m : MState A.isa.Regs) (fn : Lin.Fn) (f : Asm.Fn A) (a : UInt64)
    (ins : Lin.Instr) (b : List A.SInstr) : Prop where
  sel : SelFn D P s.fn fn f AP.data
  blk : f.blocks[s.pc]? = some b
  instr : ∃ d, D.instr P s.fn s.pc fn ins = .ok (b, d) ∧ ∀ x ∈ d, x ∈ AP.data
  code : SeqAt m.mem (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc)) b
  wf : ins.Wf P s.fn fn.frame fn.code.length
  fwf : fn.Wf P s.fn
  mem : f ∈ AP.funs
  nblocks : f.blocks.length = fn.code.length

theorem ctx_of {asm : Asm.Assembler A} (hl : asm.Laws) (hsel : select D P = .ok AP) (hwf : P.Wf)
    {s : Lin.State} {m : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A} {a : UInt64} {j : Nat}
    (hM : MatchAt C P AP symTab lo N s m fn f a j) {ins : Lin.Instr} (hi : fn.code[s.pc]? = some ins) :
    ∃ b, Ctx D P AP symTab s m fn f a ins b := by
  obtain ⟨_, _, _, hk, -⟩ := select_spec hsel
  obtain ⟨f', hf', hsf⟩ := hk s.fn fn hM.hfn
  rw [hM.hf] at hf'; cases hf'
  obtain ⟨d, hc, hd⟩ := hsf.code
  obtain ⟨hnb, hk'⟩ := selCode_spec fn.code 0 f.blocks d hc
  obtain ⟨b, d', hb, hsi, hd'⟩ := hk' s.pc ins hi
  have hmem : f ∈ AP.funs := List.mem_of_getElem? hM.hf
  obtain ⟨a', ha', _, hblk⟩ := fn_code hl hM.loaded hmem hM.addr
  rw [hM.addr] at ha'; cases ha'
  exact ⟨b, ⟨hsf, hb, ⟨d', by simpa using hsi, fun x hx => hd x (hd' x hx)⟩,
    hblk s.pc b hb, (hwf.2 s.fn fn hM.hfn).2 ins (List.mem_of_getElem? hi), hwf.2 s.fn fn hM.hfn,
    hmem, hnb⟩⟩

/-- For any position `p` of a selected and loaded function `g`, the block that `select`
produced for it is in memory at its label. -/
theorem block_at {asm : Asm.Assembler A} (hl : asm.Laws) (hsel : select D P = .ok AP) {m : Memory}
    (hL : AP.Loaded symTab m) {g p : Nat} {fa : Lin.Fn} {fc : Asm.Fn A} {addr : UInt64}
    (hfa : P.funs[g]? = some fa) (hfc : AP.funs[g]? = some fc) (hσ : symTab fc.name = some addr)
    {ins : Lin.Instr} (hi : fa.code[p]? = some ins) :
    ∃ b d, fc.blocks[p]? = some b ∧ D.instr P g p fa ins = .ok (b, d) ∧
      SeqAt m (fc.refAddr symTab addr) (addr + UInt64.ofNat (fc.labelOff p)) b ∧ SelFn D P g fa fc AP.data := by
  obtain ⟨_, _, _, hk, -⟩ := select_spec hsel
  obtain ⟨f', hf', hsf⟩ := hk g fa hfa
  rw [hfc] at hf'; cases hf'
  obtain ⟨d, hc, -⟩ := hsf.code
  obtain ⟨-, hk'⟩ := selCode_spec fa.code 0 fc.blocks d hc
  obtain ⟨b, d', hb, hsi, -⟩ := hk' p ins hi
  obtain ⟨a', ha', _, hblk⟩ := fn_code hl hL (List.mem_of_getElem? hfc) hσ
  rw [hσ] at ha'; cases ha'
  exact ⟨b, d', hb, by simpa using hsi, hblk p b hb, hsf⟩

end Ctx

/-! ## Straight-line blocks -/

/-- A state that a block's code reached from a related state is matched when it has the same
`sp`, is at the next label, its locations hold the next Lin state's frame, and the words above
the frame and the data region are as required. The code changed memory only by stores and kept
the register invariant. -/
theorem sim_leg {s s' : Lin.State} {m m' : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) {b : List A.SInstr}
    (hblk : f.blocks[s.pc]? = some b) (hlt : s.pc < fn.code.length)
    (hsp : A.isa.sp m'.regs = A.isa.sp m.regs) (hF : Memory.Frame m.mem m'.mem)
    (hpc' : A.isa.pc m'.regs = a + UInt64.ofNat (f.labelOff s.pc) + UInt64.ofNat (Asm.seqSize A b))
    (hB : C.regOk symTab m'.regs)
    (hw : m'.world = s'.world) (hh : s'.world.halted = false) (hfn : s'.fn = s.fn)
    (hst : s'.stack = s.stack) (hbl : s'.blocks = s.blocks) (hpc : s'.pc = s.pc + 1)
    (hmemL : s'.mem = s.mem)
    (hdat : ∀ k, j + C.off fn ≤ k → k < j + C.off fn + fn.dataW → word m'.mem lo k = word m.mem lo k)
    (hS : LocsOk lo C.k C.c (C.reg m'.regs) m'.mem j fn.frame s'.frame)
    (hsave : ∀ x, x < min C.k fn.frame → x < C.off fn →
      word m'.mem lo (j + x) = word m.mem lo (j + x))
    (hc : ∀ k, j + C.fw fn ≤ k → k < N → word m'.mem lo k = word m.mem lo k)
    (hreg : ∀ x, x < C.k → C.saves P s.fn x = false → C.reg m'.regs x = C.reg m.regs x)
    (hD : DataOk C P symTab lo m'.mem s'.mem) (hra : C.lra fn = true → C.ra m'.regs = C.ra m.regs) :
    MatchAt C P AP symTab lo N s' m' fn f a j := by
  have hdata : BlockOk m'.mem s.mem (wa lo (j + C.off fn)) fn.data := by
    have := framesB_blockOk hM.frames
    rw [calleeFn_eq hM.hfn] at this
    exact blockOk_congr this fn.data_le_dataW hF hdat fun _ _ => rfl
  refine matchAt_local hM hfn hst hbl hmemL hw hh (hF.wxorx hM.wx) hF (region_frame hM.region hF)
    (by rw [hpc]; omega) ?_ (hsp.trans hM.sp) hdata hS hsave hc hreg hD hB hra
  rw [hpc', hpc, labelOff_succ f hblk, UInt64.ofNat_add, UInt64.add_assoc]

/-- `sim_leg` for a block of straight-line code: the machine reaches the next label in a related
state and keeps `sp` throughout. -/
theorem sim_straight {asm : Asm.Assembler A} (hl : asm.Laws) (hil : A.isa.Laws) {abi : Abi A.isa}
    {oracle : Oracle} {s s' : Lin.State} {m m' : MState A.isa.Regs} {fn : Lin.Fn} {f : Asm.Fn A}
    {a : UInt64} {j : Nat} (hM : MatchAt C P AP symTab lo N s m fn f a j) {b : List A.SInstr}
    (hblk : f.blocks[s.pc]? = some b) (hlt : s.pc < fn.code.length)
    {is : List A.isa.Instr} {code : List UInt8}
    (hr : Asm.resolveAt A (f.refAddr symTab a) (a + UInt64.ofNat (f.labelOff s.pc)) b = some is)
    (he : Asm.encodeAll A.isa is = some code)
    (hcode : m.mem.CodeAt (a + UInt64.ofNat (f.labelOff s.pc)) code)
    (hs : ∀ i ∈ is, StraightC C abi oracle i) (hrun : runIs abi oracle is m = some m')
    (hw : m'.world = s'.world) (hh : s'.world.halted = false) (hfn : s'.fn = s.fn)
    (hst : s'.stack = s.stack) (hbl : s'.blocks = s.blocks) (hpc : s'.pc = s.pc + 1)
    (hmemL : s'.mem = s.mem)
    (hdat : ∀ k, j + C.off fn ≤ k → k < j + C.off fn + fn.dataW → word m'.mem lo k = word m.mem lo k)
    (hS : LocsOk lo C.k C.c (C.reg m'.regs) m'.mem j fn.frame s'.frame)
    (hsave : ∀ x, x < min C.k fn.frame → x < C.off fn →
      word m'.mem lo (j + x) = word m.mem lo (j + x))
    (hc : ∀ k, j + C.fw fn ≤ k → k < N → word m'.mem lo k = word m.mem lo k)
    (hreg : ∀ x, x < C.k → C.saves P s.fn x = false → C.reg m'.regs x = C.reg m.regs x)
    (hD : DataOk C P symTab lo m'.mem s'.mem) (c : Nat) :
    (M abi).run oracle (m, c) is.length = some (m', c + is.length) ∧
      MatchAt C P AP symTab lo N s' m' fn f a j ∧
      RunAll abi oracle (fun x => A.isa.sp x.regs = A.isa.sp m.regs) (m, c) is.length := by
  obtain ⟨hrun', hF, -, hpc', hall⟩ :=
    run_straight (abi := abi) hil c hM.wx he (by rw [hM.rip]; exact hcode) (fun i h => (hs i h).1) hrun
  refine ⟨hrun', sim_leg hM hblk hlt (hall _ (Nat.le_refl _) _ hrun') hF ?_ (runIs_regOk hs hrun hM.regOk) hw hh hfn
    hst hbl hpc hmemL hdat hS hsave hc hreg hD (fun _ => runIs_ra hs hrun), hall⟩
  rw [hpc', hM.rip, (Asm.resolveAt_size hl _ _ _ _ hr he).1]

end Sel
end Millipede
