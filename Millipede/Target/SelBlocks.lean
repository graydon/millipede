module

public import Millipede.Target.SelFrame

@[expose] public section

/-!
# Frames that hold data blocks

An activation of a function with data keeps its data block at the bottom of its frame. The
frame starts at the stack word `j` that the stack pointer names, the block's bytes start at
that word, and the save words and slots follow the block's words, so that the block of a
function that makes a call starts at an address that is a multiple of 16. Lin's heap is the
machine's memory restricted to the live blocks, at the same addresses, so the relation of a
block to the machine is the identity on its bytes.

`FramesB` is the frame relation with blocks. It relates the machine stack to the Lin
activations as `Frames` does, reads each activation's locations after its block's words, and
pairs each suspended activation with its live block. The root activation keeps its data in the
data region at `D`, which `DataOk` relates, so `FramesB` requires the root function to have no
data of its own and gives the root block as `⟨D, M, wa lo j⟩`, whose callees go below the root's
frame word.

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
  oracle's fill at the callee's frame word and filled with the machine's bytes there. `framesB_ret`
  pops it, by `framesB_update` on the caller.
-/

namespace Millipede

/-- The number of stack words of a function's data block: its data bytes rounded up to words. -/
def Lin.Fn.dataW (fn : Lin.Fn) : Nat := (fn.data + 7) / 8

/-- A function's data fits in its data words. -/
theorem Lin.Fn.data_le_dataW (fn : Lin.Fn) : fn.data ≤ 8 * fn.dataW := by
  unfold Lin.Fn.dataW; omega

namespace Sel

open Flat (Heap)

/-- The `n` bytes at `base` are readable, writable and equal to Lin's heap at the same addresses.
This is proof-only evidence. -/
def BlockOk (m : Memory) (h : Heap) (base : UInt64) (n : Nat) : Prop :=
  ∀ t, t < n → m.readable (base + UInt64.ofNat t) = true ∧ m.writable (base + UInt64.ofNat t) = true ∧
    m.bytes (base + UInt64.ofNat t) = h (base + UInt64.ofNat t)

/-- The words of a convention's frame leave room for the data block below the save words and
slots. This is proof-only evidence about the convention's word counts. -/
structure DataLaws {A : Asm.Arch} (C : Conv A) : Prop where
  /-- the data words lie within the frame's words -/
  data_le : ∀ fn : Lin.Fn, fn.dataW ≤ C.fw fn
  /-- each slot's word, after the data words, lies within the frame's words -/
  slot : ∀ (fn : Lin.Fn) (x : Nat), x < fn.frame → C.k + C.c ≤ x → fn.dataW + (x - C.c) < C.fw fn
  /-- each save word, after the data words, lies within the frame's words -/
  save : ∀ P g x, C.saves P g x = true → (calleeFn P g).dataW + x < C.fw (calleeFn P g)

section Rel
variable {A : Asm.Arch} (C : Conv A) (P : Lin.Prog) (AP : Asm.Prog A) (symTab : String → Option UInt64)
  (lo N : Nat)

/-- The machine stack holds the Lin activations and their live blocks `bs`, innermost first.
The running activation of function `g` has its frame at word `j`: its block's bytes start at
`wa lo j`, its locations are read as `LocsOk` says from word `j + dataW` on, and its caller's
frame starts at `j + next`, as in `Frames`. A suspended activation's block is the next live
block. The bottom activation has no data and its block is the root block `⟨D, M, wa lo j⟩`,
whose bytes the data region holds. This is proof-only evidence. -/
def FramesB (m : Memory) (h : Heap) (D : UInt64) (M : Nat) :
    Nat → Flat.Frame → List Lin.Act → List Block → Nat → RegView → UInt64 → Prop
  | g, fr, [], bs, j, rv, r => bs = [⟨D, M, wa lo j⟩] ∧ (calleeFn P g).data = 0 ∧
      BotOk C P lo N m g j rv r ∧
      LocsOk lo C.k C.c rv m (j + (calleeFn P g).dataW) (calleeFrame P g) fr
  | g, fr, a :: st, bs, j, rv, r => ∃ rest, bs = ⟨wa lo j, (calleeFn P g).data, wa lo j⟩ :: rest ∧
      BlockOk m h (wa lo j) (calleeFn P g).data ∧
      LocsOk lo C.k C.c rv m (j + (calleeFn P g).dataW) (calleeFrame P g) fr ∧
      RetOk C P AP symTab a g (retVal C P lo m g j r) ∧
      ∃ rv' : RegView,
        (∀ x, x < C.k → rv' x = callerView lo (C.saves P g) m (j + (calleeFn P g).dataW) rv x) ∧
        FramesB m h D M a.fn a.frame st rest (j + C.next (calleeFn P g)) rv' 0

end Rel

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

/-- The first live block is the running activation's, whose callees go below its frame word. -/
theorem framesB_head : ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block} {j : Nat}
    {rv : RegView} {r : UInt64}, FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
      ∃ blk rest, bs = blk :: rest ∧ blk.below = wa lo j
  | [], _, _, _, _, _, _, hF => ⟨_, _, hF.1, rfl⟩
  | _ :: _, _, _, _, _, _, _, ⟨rest, hbs, _⟩ => ⟨_, rest, hbs, rfl⟩

/-- Every live block lies in the data region below `lo`, or in the stack between the running
frame and the top of the region. -/
theorem framesB_blocks (hD : D.toNat + M ≤ lo) (hN : lo + 8 * N < 2 ^ 64) (hlaws : DataLaws C) :
    ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block} {j : Nat}
    {rv : RegView} {r : UInt64}, FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
      ∀ blk ∈ bs, blk.base.toNat + blk.size ≤ lo ∨
        (lo + 8 * j ≤ blk.base.toNat ∧ blk.base.toNat + blk.size ≤ lo + 8 * N)
  | [], _, _, _, _, _, _, hF, blk, hb => by
    rw [hF.1, List.mem_singleton] at hb; subst hb; exact .inl hD
  | a :: st, g, fr, bs, j, rv, r, hF, blk, hb => by
    have hle := framesB_le _ _ _ _ _ _ _ hF
    obtain ⟨rest, hbs, _hblk, _hlocs, _hret, _rv, _hrv, hF'⟩ := hF
    have := hlaws.data_le (calleeFn P g)
    have := (calleeFn P g).data_le_dataW
    have := C.next_ge (calleeFn P g)
    rw [hbs] at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · -- the running activation's block lies in its own frame words
      have := hle.2 (by simp)
      simp only [wa_toNat (show lo + 8 * j < 2 ^ 64 by omega)]
      exact .inr ⟨by omega, by omega⟩
    · -- a suspended activation's block lies in a frame above the running one
      rcases framesB_blocks hD hN hlaws hF' blk hb with h' | h'
      · exact .inl h'
      · exact .inr ⟨by omega, h'.2⟩

/-- The live blocks related to the machine stack are nested above `lo`. Each activation's block
ends within its frame words, below its caller's frame word, which is its caller's `below`. -/
theorem nested_of_framesB (hD : D.toNat + M ≤ lo) (hN : lo + 8 * N < 2 ^ 64) (hlaws : DataLaws C) :
    ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block} {j : Nat}
    {rv : RegView} {r : UInt64}, FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
      NestedList lo bs
  | [], _, _, _, _, _, _, hF => by rw [hF.1]; exact hD
  | a :: st, g, fr, bs, j, rv, r, hF => by
    have hle := framesB_le _ _ _ _ _ _ _ hF
    obtain ⟨rest, hbs, _hblk, _hlocs, _hret, _rv, _hrv, hF'⟩ := hF
    obtain ⟨blk, rest', hrest, hbelow⟩ := framesB_head hF'
    have hnest := nested_of_framesB hD hN hlaws hF'
    have := hle.2 (by simp)
    have := hlaws.data_le (calleeFn P g)
    have := (calleeFn P g).data_le_dataW
    have := C.next_ge (calleeFn P g)
    rw [hbs, hrest]; rw [hrest] at hnest
    refine ⟨rfl, ?_, ?_, hnest⟩
    · simp only [wa_toNat (show lo + 8 * j < 2 ^ 64 by omega)]; omega
    · simp only [hbelow, wa_toNat (show lo + 8 * j < 2 ^ 64 by omega),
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
    (hN : lo + 8 * N < 2 ^ 64) (hD : D.toNat + M ≤ lo) (hlaws : DataLaws C) (hF : Memory.Frame m m')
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
    have := hlaws.slot (calleeFn P g) x (calleeFrame_eq_fn P g ▸ hx) hk
    exact hc _ (by omega) (by omega)
  | a' :: st, g, fr, bs, j, rv, r, hFr, hR => by
    have hle := framesB_le _ _ _ _ _ _ _ hFr
    obtain ⟨rest, hbs, hblk, hlocs, hret, rv', hrv, hF'⟩ := hFr
    have hnext := hle.2 (by simp)
    have := hlaws.data_le (calleeFn P g)
    have := (calleeFn P g).data_le_dataW
    have := C.next_ge (calleeFn P g)
    have hj : (wa lo j).toNat = lo + 8 * j := wa_toNat (by omega)
    -- the write lies wholly below the frame's words after its block or wholly above the frame
    have hside : a.toNat + n ≤ lo + 8 * (j + (calleeFn P g).dataW) ∨
        lo + 8 * (j + C.next (calleeFn P g)) ≤ a.toNat := by
      rcases hR with ⟨blk, hb, hd⟩ | hR
      · simp only [Lin.inDataN, decide_eq_true_eq] at hd
        rw [hbs] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · simp only [hj] at hd; exact .inl (by omega)
        · rcases framesB_blocks hD hN hlaws hF' blk hb with h' | h'
          · exact .inl (by omega)
          · exact .inr (by omega)
      · exact .inl (by omega)
    have hc : ∀ i, j + (calleeFn P g).dataW ≤ i → i < j + C.next (calleeFn P g) →
        word m' lo i = word m lo i := fun i hi hi' =>
      word_keep hout hwrap (by omega) (by omega)
    refine ⟨rest, hbs, blockOk_write hblk hF hout hin hh, locsOk_congr (fun x hx hk => ?_) hlocs,
      ?_, rv', fun x hx => ?_, framesB_store_aux hN hD hlaws hF hout hin hh hwrap hF' ?_⟩
    · have := hlaws.slot (calleeFn P g) x (calleeFrame_eq_fn P g ▸ hx) hk
      exact hc _ (by omega) (by omega)
    · rw [retVal_congr (fun i hi hi' => hc i (by omega) hi')]; exact hret
    · rw [hrv x hx]; simp only [callerView]
      split
      · exact (hc _ (by omega) (by have := hlaws.save _ _ _ ‹_›; omega)).symm
      · rfl
    · -- the rest of the write's cases, seen from the caller's frame
      rcases hR with ⟨blk, hb, hd⟩ | hR
      · rw [hbs] at hb
        rcases List.mem_cons.mp hb with rfl | hb
        · simp only [Lin.inDataN, decide_eq_true_eq, hj] at hd; exact .inr (by omega)
        · exact .inl ⟨blk, hb, hd⟩
      · exact .inr (by omega)

/-- A write inside a live block keeps the frame relation with blocks, when Lin makes the same
write. The write's bytes are Lin's new bytes, so every block stays related, and the write misses
every save word, slot and return-address word, since each lies after its activation's block and
below its caller's block. -/
theorem framesB_store {m' : Memory} {h' : Heap} {a : UInt64} {n : Nat}
    {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block} {j : Nat} {rv : RegView}
    {r : UInt64} (hFr : FramesB C P AP symTab lo N m h D M g fr st bs j rv r)
    (hN : lo + 8 * N < 2 ^ 64) (hD : D.toNat + M ≤ lo) (hlaws : DataLaws C)
    (hR : ∃ blk ∈ bs, Lin.inDataN blk.base blk.size a n = true) (hF : Memory.Frame m m')
    (hout : ∀ y, ¬ Memory.InRange a n y → m'.bytes y = m.bytes y)
    (hin : ∀ y, Memory.InRange a n y → m'.bytes y = h' y)
    (hh : ∀ y, ¬ Memory.InRange a n y → h' y = h y) :
    FramesB C P AP symTab lo N m' h' D M g fr st bs j rv r := by
  -- every live block ends below `2 ^ 64`, so the write's range does not wrap
  have hwrap : a.toNat + n ≤ 2 ^ 64 := by
    obtain ⟨blk, hb, hd⟩ := hR
    simp only [Lin.inDataN, decide_eq_true_eq] at hd
    rcases framesB_blocks hD hN hlaws hFr blk hb with h' | h' <;> omega
  exact framesB_store_aux hN hD hlaws hF hout hin hh hwrap hFr (.inl hR)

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

/-- A block in stack words `j … j + w - 1` stays related when those words, the permissions and
Lin's bytes on the block are unchanged. -/
theorem blockOk_congr {m' : Memory} {h' : Heap} {j w n : Nat} (hB : BlockOk m h (wa lo j) n)
    (hn : n ≤ 8 * w) (hF : Memory.Frame m m')
    (hc : ∀ i, j ≤ i → i < j + w → word m' lo i = word m lo i)
    (hh : ∀ t, t < n → h' (wa lo j + UInt64.ofNat t) = h (wa lo j + UInt64.ofNat t)) :
    BlockOk m' h' (wa lo j) n := by
  intro t ht
  -- byte `t` of the block is byte `t % 8` of word `j + t / 8`
  obtain ⟨r, w', b⟩ := blockOk_bytes hB hF (fun t ht => by
    rw [show wa lo j + UInt64.ofNat t = wa lo (j + t / 8) + UInt64.ofNat (t % 8) by
      simp only [wa_add]; congr 1; omega]
    exact word_bytes (hc _ (by omega) (by omega)) (Nat.mod_lt _ (by omega))) t ht
  exact ⟨r, w', b.trans (hh t ht).symm⟩

/-- The running activation's block is related. The bottom activation has no data. -/
theorem framesB_blockOk : ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block}
    {j : Nat} {rv : RegView} {r : UInt64}, FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
      BlockOk m h (wa lo j) (calleeFn P g).data
  | [], _, _, _, _, _, _, hF => fun t ht => absurd ht (by rw [hF.2.1]; exact Nat.not_lt_zero _)
  | _ :: _, _, _, _, _, _, _, ⟨_, _, hB, _⟩ => hB

/-- The running activation's locations are read after its block's words. -/
theorem framesB_locs : ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block}
    {j : Nat} {rv : RegView} {r : UInt64}, FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
      LocsOk lo C.k C.c rv m (j + (calleeFn P g).dataW) (calleeFrame P g) fr
  | [], _, _, _, _, _, _, hF => hF.2.2.2
  | _ :: _, _, _, _, _, _, _, ⟨_, _, _, hl, _⟩ => hl

/-- `FramesB` from frame word `j` on survives steps that keep the permissions, every stack word
from `j` on, and Lin's heap on the stack from `j` on. -/
theorem framesB_congr {m' : Memory} {h' : Heap} (hN : lo + 8 * N < 2 ^ 64) (hlaws : DataLaws C)
    (hF : Memory.Frame m m') :
    ∀ {st : List Lin.Act} {g : Nat} {fr : Flat.Frame} {bs : List Block} {j : Nat} {rv : RegView}
    {r : UInt64}, (∀ i, j ≤ i → i < N → word m' lo i = word m lo i) →
    (∀ y : UInt64, lo + 8 * j ≤ y.toNat → y.toNat < lo + 8 * N → h' y = h y) →
    FramesB C P AP symTab lo N m h D M g fr st bs j rv r →
    FramesB C P AP symTab lo N m' h' D M g fr st bs j rv r
  | [], g, _, _, j, _, _, hc, _, hFr => by
    obtain ⟨hbs, hd, hbot, hl⟩ := hFr
    have := hbot.le
    exact ⟨hbs, hd, hbot.congr hc, locsOk_congr (fun x hx hk => by
      have := hlaws.slot (calleeFn P g) x (calleeFrame_eq_fn P g ▸ hx) hk
      exact hc _ (by omega) (by omega)) hl⟩
  | a :: st, g, _, bs, j, rv, _, hc, hh, hFr => by
    have hle := framesB_le _ _ _ _ _ _ _ hFr
    obtain ⟨rest, hbs, hB, hl, hret, rv₀, hv, hF'⟩ := hFr
    have := C.next_ge (calleeFn P g)
    have hdw := hlaws.data_le (calleeFn P g)
    have hd8 := (calleeFn P g).data_le_dataW
    have hj := hle.2 (by simp)
    refine ⟨rest, hbs, blockOk_congr hB (show _ ≤ 8 * C.fw (calleeFn P g) by omega) hF
        (fun i hi hi' => hc i hi (by omega)) (fun t ht => hh _ ?_ ?_),
      locsOk_congr (fun x hx hk => by
        have := hlaws.slot (calleeFn P g) x (calleeFrame_eq_fn P g ▸ hx) hk
        exact hc _ (by omega) (by omega)) hl,
      by rw [retVal_congr (fun i hi hi' => hc i (by omega) (by omega))]; exact hret, rv₀,
      fun x hx => ?_,
      framesB_congr hN hlaws hF (fun i hi hi' => hc i (by omega) hi')
        (fun y hy hy' => hh y (by omega) hy') hF'⟩
    · simp only [wa_add, UInt64.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · simp only [wa_add, UInt64.toNat_ofNat']; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [hv x hx]; simp only [callerView]
      split
      · exact (hc _ (by omega) (by have := hlaws.save P g x ‹_›; omega)).symm
      · rfl

/-- A change of the running activation keeps `FramesB` with its new frame `fr'` and view `rv'`,
provided its block stays related, and its save words, every word above its frame, the registers
of the preserved locations that a call to it does not save and, when it keeps its return address
in a register, that register are unchanged. -/
theorem framesB_update {m' : Memory} {g : Nat} {fr fr' : Flat.Frame} {st : List Lin.Act}
    {bs : List Block} {j : Nat} {rv rv' : RegView} {r r' : UInt64} (hN : lo + 8 * N < 2 ^ 64)
    (hlaws : DataLaws C) (hFr : FramesB C P AP symTab lo N m h D M g fr st bs j rv r)
    (hF : Memory.Frame m m') (hB : BlockOk m' h (wa lo j) (calleeFn P g).data)
    (hL : LocsOk lo C.k C.c rv' m' (j + (calleeFn P g).dataW) (calleeFrame P g) fr')
    (hsave : ∀ x, x < min C.k (calleeFrame P g) → x < C.fw (calleeFn P g) →
      word m' lo (j + (calleeFn P g).dataW + x) = word m lo (j + (calleeFn P g).dataW + x))
    (hc : ∀ i, j + C.fw (calleeFn P g) ≤ i → i < N → word m' lo i = word m lo i)
    (hreg : ∀ x, x < C.k → C.saves P g x = false → rv' x = rv x)
    (hr : C.lra (calleeFn P g) = true → r' = r) :
    FramesB C P AP symTab lo N m' h D M g fr' st bs j rv' r' := by
  cases st with
  | nil =>
    obtain ⟨hbs, hd, hbot, -⟩ := hFr
    -- the bottom activation has no data words, so its save words start at `j`
    have hdw : (calleeFn P g).dataW = 0 := by simp [Lin.Fn.dataW, hd]
    simp only [hdw, Nat.add_zero] at hsave
    exact ⟨hbs, hd, hbot.update hsave hc hreg hr, hL⟩
  | cons a st =>
    obtain ⟨rest, hbs, -, -, hret, rv₀, hv, hF'⟩ := hFr
    have := C.next_ge (calleeFn P g)
    have hle := (framesB_le _ _ _ _ _ _ _ hF').1
    refine ⟨rest, hbs, hB, hL, ?_, rv₀, fun x hx => ?_,
      framesB_congr hN hlaws hF (fun i hi hi' => hc i (by omega) hi') (fun _ _ _ => rfl) hF'⟩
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

/-- A call pushes the callee and its block onto `FramesB`. The caller, function `g` at word `j`,
calls `g'`, whose frame is at `j' = j - next`. The oracle's fill for this call has the gap
`8 * next`, so the callee's block is placed at `wa lo j'`, and the fill's bytes are the machine's
bytes there, so the block is related in the heap that `enterHeap` gives. Every older block lies
in words from `j` on, which the call keeps and `enterHeap` does not touch. The locations are as
in `frames_call`, read after each activation's block words. -/
theorem framesB_call {m' : Memory} {b : Blocks} {g g' : Nat} {fr fc fr' : Flat.Frame}
    {st : List Lin.Act} {j j' : Nat} {rv rv' : RegView} {r r' : UInt64} {act : Lin.Act}
    (hN : lo + 8 * N < 2 ^ 64) (hlaws : DataLaws C)
    (hFr : FramesB C P AP symTab lo N m h D M g fr st b.live j rv r)
    (hlra : C.lra (calleeFn P g) = false) (hact : act.fn = g ∧ act.frame = fc)
    (hj : j' + C.next (calleeFn P g') = j) (hF : Memory.Frame m m') (hR : Region m' lo N)
    (hfill : (b.oracle b.calls).gap = 8 * C.next (calleeFn P g') ∧
      ∀ t, t < (calleeFn P g').data →
        (b.oracle b.calls).bytes t = m'.bytes (wa lo j' + UInt64.ofNat t))
    (hL : LocsOk lo C.k C.c rv' m' (j' + (calleeFn P g').dataW) (calleeFrame P g') fr')
    (hra : RetOk C P AP symTab act g' (retVal C P lo m' g' j' r'))
    (hkeep : ∀ i, j ≤ i → i < N → word m' lo i = word m lo i)
    (hsave : ∀ x, C.saves P g' x = true → word m' lo (j' + (calleeFn P g').dataW + x) =
      if x < calleeFrame P g ∧ C.saves P g x = true then fc x else rv x)
    (hfc : ∀ x, x < calleeFrame P g → (C.saves P g' x = false ∨ C.saves P g x = false) →
      fc x = fr x)
    (hreg : ∀ x, x < C.k → C.saves P g' x = false → rv' x = rv x) :
    FramesB C P AP symTab lo N m' (b.enterHeap h (calleeFn P g').data) D M g' fr' (act :: st)
      (b.push (calleeFn P g').data).live j' rv' r' := by
  obtain ⟨h1, h2⟩ := hact
  have hle := (framesB_le _ _ _ _ _ _ _ hFr).1
  have hnx := C.next_ge (calleeFn P g')
  have hdw := hlaws.data_le (calleeFn P g')
  have hd8 := (calleeFn P g').data_le_dataW
  have hw' : (wa lo j').toNat = lo + 8 * j' := wa_toNat (by omega)
  -- the fill's gap places the callee's block at its frame word
  have hbase : b.calleeBase (calleeFn P g').data = wa lo j' := by
    obtain ⟨blk, rest, hbs, hbelow⟩ := framesB_head hFr
    have hcur : b.cur = blk := (List.cons.inj hbs).1
    rw [Blocks.calleeBase_eq b (by rw [hfill.1]; omega)
      (by rw [hfill.1]; simp only [gapCap]; omega), hcur, hbelow, hfill.1, ← hj]
    simp only [wa]
    rw [show lo + 8 * (j' + C.next (calleeFn P g')) = lo + 8 * j' + 8 * C.next (calleeFn P g') by
      omega, UInt64.ofNat_add, UInt64.add_sub_cancel]
  have hlive : (b.push (calleeFn P g').data).live =
      ⟨wa lo j', (calleeFn P g').data, wa lo j'⟩ :: b.live := by
    simp [Blocks.push, Blocks.live, hbase]
  -- the caller's activations, in the new memory and heap
  have hFc := framesB_congr (h' := b.enterHeap h (calleeFn P g').data) hN hlaws hF hkeep
    (fun y hy hy' => by
      simp only [Blocks.enterHeap, hbase]
      apply initBlock_outside
      simp only [UInt64.toNat_sub, hw']
      rw [show 2 ^ 64 - (lo + 8 * j') + y.toNat = 2 ^ 64 + (y.toNat - (lo + 8 * j')) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      omega) hFr
  rw [hlive]
  refine ⟨b.live, rfl, fun t ht => ?_, hL, hra,
    fun x => if x < C.k then callerView lo (C.saves P g') m' (j' + (calleeFn P g').dataW) rv' x
      else rv x, fun x hx => by simp only [ite_eq_left hx], ?_⟩
  · -- the fresh block: the region's bytes, filled with the machine's bytes
    have hR' := hR.rw (8 * j' + t) (by omega)
    have ha : wa lo j' + UInt64.ofNat t = UInt64.ofNat (lo + (8 * j' + t)) := by
      rw [wa_add, Nat.add_assoc]
    refine ⟨by rw [ha]; exact hR'.1, by rw [ha]; exact hR'.2, ?_⟩
    simp only [Blocks.enterHeap, hbase]
    rw [initBlock_inside _ _ _ ht (by omega)]
    exact (hfill.2 t ht).symm
  · -- the suspended caller, in the view the callee's saves and registers give
    rw [h1, h2, hj]
    exact framesB_update hN hlaws hFc ⟨rfl, rfl, fun _ _ => rfl⟩ (framesB_blockOk hFc)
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
    {st : List Lin.Act} {j j' : Nat} {rv rv' : RegView} {r : UInt64} (hN : lo + 8 * N < 2 ^ 64)
    (hlaws : DataLaws C) (hFr : FramesB C P AP symTab lo N m h D M g fr (act :: st) b.live j rv r)
    (hj : j' = j + C.next (calleeFn P g)) (hF : Memory.Frame m m')
    (hL : LocsOk lo C.k C.c rv' m' (j' + (calleeFn P act.fn).dataW) (calleeFrame P act.fn) fr')
    (hsave : ∀ x, x < min C.k (calleeFrame P act.fn) → x < C.fw (calleeFn P act.fn) →
      word m' lo (j' + (calleeFn P act.fn).dataW + x) =
        word m lo (j' + (calleeFn P act.fn).dataW + x))
    (hc : ∀ i, j' + C.fw (calleeFn P act.fn) ≤ i → i < N → word m' lo i = word m lo i)
    (hblk : ∀ t, t < (calleeFn P act.fn).data →
      m'.bytes (wa lo j' + UInt64.ofNat t) = m.bytes (wa lo j' + UInt64.ofNat t))
    (hreg : ∀ x, x < C.k → C.saves P act.fn x = false →
      rv' x = callerView lo (C.saves P g) m (j + (calleeFn P g).dataW) rv x) :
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
  exact framesB_update hN hlaws hF' hF (blockOk_bytes (framesB_blockOk hF') hF hblk) hL hsave hc
    (fun x h1 h2 => (hreg x h1 h2).trans (hv x h1).symm) (fun _ => rfl)

end Sel
end Millipede
