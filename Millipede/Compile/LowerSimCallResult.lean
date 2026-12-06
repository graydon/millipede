module

public import Millipede.Compile.LowerSimCallBack

/-!
# A call's result words in memory

A result of one or two words that is not a word-held value is written to memory by
`wordToBytes`, which stores the low bytes of a word piece by piece; `wordToBytes_reaches` shows
that it writes the word's little-endian bytes.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- The bytes of a number are its first bytes, then the bytes of what is above them. -/
theorem natBytes_add (x a b : Nat) :
    Memory.natBytes x (a + b) = Memory.natBytes x a ++ Memory.natBytes (x / 256 ^ a) b := by
  simp only [Memory.natBytes, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Nat.pow_add, Nat.div_div_eq_div_mul]

/-- What `wordToBytes` needs of the state it runs from. Proof-only evidence. -/
structure WordWriteOk {w : Nat} (alloc : Alloc) (st : Flat.State w) (size : Nat)
    (word : Flat.Operand) (dst offset : Nat) : Prop where
  /-- the words are 64 bits wide -/
  bits : w = 64
  /-- at most a word is written -/
  small : size ≤ 8
  /-- the word's slot was allocated before -/
  wordBelow : ∀ n, word = .slot n → n < alloc.nextSlot
  /-- the address slot was allocated before -/
  dstBelow : dst < alloc.nextSlot
  /-- the run ends at most at `2 ^ 64` -/
  fits : (st.frame.slots dst).toNat + offset + size ≤ 2 ^ 64
  /-- the run is writable -/
  writable : st.mem.writable ((st.frame.slots dst).toNat + offset) size = true

/-- `wordToBytes` writes the low `size` bytes of its word little-endian at its address, and
changes no slot allocated before. -/
theorem wordToBytes_reaches {w : Nat} {ctx : Flat.Ctx w} {mid after : Alloc}
    {size dst offset : Nat} {word : Flat.Operand} {code : Flat.Stmt} {st : Flat.State w}
    (lowered : wordToBytes size word dst offset mid = .ok (code, after))
    (ok : WordWriteOk mid st size word dst offset) :
    ∃ st', Reaches ctx code st st' ∧ OnlyFresh mid
      { st with mem := (st.mem.writeBytes ((st.frame.slots dst).toNat + offset)
        (Memory.natBytes (word.eval st.frame).toNat size)) } st' := by
  obtain ⟨bits, small, wordBelow, dstBelow, fits, writable⟩ := ok
  subst bits
  simp only [wordToBytes, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
  obtain ⟨t, a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := lowered
  have wordSame : ∀ f : Flat.Frame 64, (∀ n, n < mid.nextSlot → f.slots n = st.frame.slots n) →
      word.eval f = word.eval st.frame := fun f h => by
    cases word with
    | slot n => exact h n (wordBelow n rfl)
    | imm _ => rfl
  obtain ⟨base, hbase⟩ : ∃ base, (st.frame.slots dst).toNat + offset = base := ⟨_, rfl⟩
  obtain ⟨x, hx⟩ : ∃ x, (word.eval st.frame).toNat = x := ⟨_, rfl⟩
  rw [hbase] at writable ⊢
  rw [hx]
  -- after the pieces that cover `c` bytes, the first `c` bytes are written
  let P : List (Nat × Flat.Width) → Flat.State 64 → Prop := fun done st' =>
    st'.mem = st.mem.writeBytes base (Memory.natBytes x (covered done)) ∧
      OnlyFresh mid { st with mem := st'.mem } st'
  have step : ∀ done p rest mid', done ++ p :: rest = pieces size → P done mid' →
      ∃ st', Reaches ctx (seqs [.bin mid.nextSlot .shr word (.imm (8 * p.1)),
        .store p.2 (.slot dst) (offset + p.1) (.slot mid.nextSlot)]) mid' st' ∧
        P (done ++ [p]) st' := by
    rintro done ⟨o, wd⟩ rest m split ⟨mMem, fresh⟩
    obtain ⟨at_, within, grown⟩ := pieces_at split
    dsimp only at at_ within grown ⊢
    have dstSame : m.frame.slots dst = st.frame.slots dst := fresh.slots dst dstBelow
    have shifted := Reaches.bin (ctx := ctx) m mid.nextSlot .shr word (.imm (8 * o))
    let m₁ : Flat.State 64 := { m with frame := (m.frame.set mid.nextSlot
      (Flat.BinOp.eval .shr (word.eval m.frame) ((Flat.Operand.imm (8 * o)).eval m.frame))) }
    have wb : wd.bytes ≤ 8 := by cases wd <;> decide
    have wpos := Width.bytes_pos wd
    have stored := Reaches.store (ctx := ctx) (st := m₁) (width := wd) (base := .slot dst)
      (offset := offset + o) (src := .slot mid.nextSlot) (addr := base + o)
      (by simp only [m₁, Flat.Operand.eval, Frame.set_slots, show dst ≠ mid.nextSlot by omega,
            ↓reduceIte, dstSame]
          exact (effectiveAddr_ofNat (by omega) rfl).trans (by omega))
      (by simpa [m₁, Memory.writable, mMem, Memory.writeBytes] using
        writable_within writable (show o + wd.bytes ≤ size by omega))
    refine ⟨_, shifted.seqs_cons stored, ?_, ?_⟩
    · -- the piece's bytes are the next bytes of the word
      have wordEq : word.eval m.frame = word.eval st.frame :=
        wordSame _ fun n h => fresh.slots n h
      simp only [m₁, Memory.writeNat, Operand.eval_slot, Operand.eval_imm, Frame.set_slots,
        ↓reduceIte, Flat.BinOp.eval, wordEq, mMem, grown, BitVec.toNat_ushiftRight,
        BitVec.toNat_ofNat, hx]
      rw [Nat.mod_eq_of_lt (show 8 * o < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 8 * o < 64 by
        omega), ← at_, natBytes_add, ← writeBytes_append, Memory.natBytes_length, Nat.shiftRight_eq_div_pow,
        show (2 : Nat) ^ (8 * o) = 256 ^ o by rw [Nat.pow_mul]]
    · exact ⟨fun n h => by simp [m₁, Frame.set_slots, show n ≠ mid.nextSlot by omega,
        fresh.slots n h], fresh.dataAddr, rfl, fresh.world, fresh.cost⟩
  obtain ⟨st', reach, mem, fresh⟩ := Reaches.flatMap (ctx := ctx) (st := st) _ (pieces size) P step
    ⟨by simp [covered, Memory.natBytes, writeBytes_nil], OnlyFresh.refl _ _⟩
  refine ⟨st', reach, ?_⟩
  rw [covered_pieces] at mem
  rw [← mem]; exact fresh

/-- The low `count` bytes of a number depend only on it modulo `256 ^ count`. -/
theorem natBytes_mod_pow (x count : Nat) :
    Memory.natBytes (x % 256 ^ count) count = Memory.natBytes x count := by
  rw [← Layout.bytesToNat_natBytes]
  simpa using natBytes_bytesToNat (Memory.natBytes x count)

/-- What the result words of a call leave in their slots: word `k`'s bytes that the result
carries are the `k`-th eight of the result's bytes. A C function leaves other bytes above them. -/
def ResultSlots {w : Nat} (fst : Flat.State w) (dsts : List Nat) (bytes : List UInt8) : Prop :=
  ∀ k d, dsts[k]? = some d → (fst.frame.slots d).toNat % 2 ^ (8 * min 8 (bytes.length - 8 * k)) =
    Layout.bytesToNat (Layout.window bytes (8 * k) 8)

/-- The bytes of a result word `k` are the `k`-th eight of the result's bytes. -/
theorem ResultSlots.bytes {w : Nat} {fst : Flat.State w} {dsts : List Nat} {bytes : List UInt8}
    (h : ResultSlots fst dsts bytes) {k d : Nat} (hd : dsts[k]? = some d) :
    Memory.natBytes (fst.frame.slots d).toNat (min 8 (bytes.length - 8 * k)) =
      Layout.window bytes (8 * k) 8 := by
  rw [← natBytes_mod_pow, show (256 : Nat) ^ min 8 (bytes.length - 8 * k) =
    2 ^ (8 * min 8 (bytes.length - 8 * k)) by rw [Nat.pow_mul], h k d hd]
  have len : (Layout.window bytes (8 * k) 8).length = min 8 (bytes.length - 8 * k) := by
    simp [Layout.window]
  rw [← len, natBytes_bytesToNat]

/-- The code after a call that puts a result of one or two words at the destination, masking a
narrow scalar first, stores the result there. -/
theorem resultCode_stored {width : Width} {run : Run width} {scope : Scope} {alloc mid after : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} {ty : Ty} {v : Val} {dest : Dest}
    {target : Target} {count size : Nat} {bytes : List UInt8} {dsts : List Nat} {code : Flat.Stmt}
    (ready : StoreReady run scope alloc st fst ty dest target)
    (cls : ResultClass.ofTy width ty = .ok (.words count size))
    (enc : ty.encode width v = some bytes) (slots : ResultSlots fst dsts bytes)
    (dstsOk : dsts = (List.range count).map (alloc.nextSlot + ·) ∧
      alloc.nextSlot + count ≤ mid.nextSlot)
    (lowered : resultCodeOf width ty (.words count size) dsts dest mid = .ok (code, after)) :
    ∃ fst', Reaches run.flat (.seq (maskOf width ty dsts) code) fst fst' ∧
      Stored (homeIn run scope) alloc ty v fst fst' dest := by
  have bits := ready.inv.runOk.bits
  have bytes8 : width.bytes = 8 := by simp [Width.bytes, bits]
  have pow : (2 : Nat) ^ width.bits = 2 ^ 64 := by rw [bits]
  obtain ⟨noRef, shape⟩ := ofTy_ok cls
  have blen := (Layout.roundTrip width ty v bytes enc).1
  rw [bytes8] at shape
  obtain ⟨rfl, grows⟩ := dstsOk
  have destBelow := ready.dest.reads
  -- a destination in memory receives the bytes the words write
  have room : ∀ a o, dest = .mem a o → (fst.frame.slots a).toNat + o + ty.size width ≤ 2 ^ 64 ∧
      fst.mem.writable ((fst.frame.slots a).toNat + o) (ty.size width) = true ∧
      effectiveAddr (fst.frame.slots a) o = (fst.frame.slots a).toNat + o := fun a o h => by
    subst h
    have pos : 0 < ty.size width := by rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;>
      simp at h <;> omega
    obtain ⟨fits, writable⟩ := DestOk.room ready pos
    exact ⟨pow ▸ fits, writable, effectiveAddr_of_fits pos fits⟩
  rcases shape with ⟨h, -⟩ | ⟨h, pos, le⟩ | ⟨h, gt, le⟩ | ⟨h, -⟩ <;>
    simp only [ResultClass.words.injEq, reduceCtorEq] at h
  · -- one word
    obtain ⟨rfl, rfl⟩ := h
    have dst0 : ((List.range 1).map (alloc.nextSlot + ·))[0]? = some alloc.nextSlot := by simp
    have word := slots.bytes dst0
    rw [blen, show min 8 (ty.size width - 8 * 0) = ty.size width by omega,
      show Layout.window bytes (8 * 0) 8 = bytes by
        simp [Layout.window, List.take_of_length_le (show bytes.length ≤ 8 by omega)]] at word
    simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, resultCodeOf] at lowered ⊢
    by_cases isWord : Ty.isWord ty
    · -- a scalar, masked to its size, is copied as a word
      obtain ⟨s, rfl⟩ : ∃ s, ty = .scalar s := by
        cases ty <;> simp_all [Ty.isWord, Lower.Ty.holdsRef]
      cases v <;> simp only [Ty.encode, reduceCtorEq] at enc
      rename_i s' n
      split at enc <;> cases enc
      next cond =>
      obtain ⟨rfl, lt⟩ := cond
      have nLt : n < 256 ^ s.bytes width := Nat.lt_of_lt_of_le lt (Layout.scalar_size_le width s)
      simp only [isWord, ↓reduceIte] at lowered
      -- after the mask, the slot holds the number
      obtain ⟨fst₁, mask, fresh, slotEq⟩ : ∃ fst₁, Reaches run.flat
          (maskOf width (.scalar s) [alloc.nextSlot]) fst fst₁ ∧ OnlyFresh alloc fst fst₁ ∧
          fst₁.frame.slots alloc.nextSlot = BitVec.ofNat width.bits n := by
        have rawMod : (fst.frame.slots alloc.nextSlot).toNat % 256 ^ s.bytes width = n := by
          have := congrArg Layout.bytesToNat word
          rwa [Layout.bytesToNat_natBytes, Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt nLt] at this
        have nSmall : n < 2 ^ 64 := Nat.lt_of_lt_of_le lt (Scalar.size_le_64 bits s)
        have raw := (fst.frame.slots alloc.nextSlot).isLt
        rw [pow] at raw
        simp only [maskOf]
        split
        · -- a narrow scalar is masked to its bytes
          refine ⟨_, Reaches.bin fst _ .band _ _, OnlyFresh.set (Nat.le_refl _) _, ?_⟩
          apply BitVec.eq_of_toNat_eq
          have : 2 ^ (8 * s.bytes width) - 1 < 2 ^ width.bits := by
            rw [pow]; exact Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
              (Nat.pow_le_pow_right (by decide) (by omega))
          simp only [Frame.set_slots, ↓reduceIte, Flat.BinOp.eval, Operand.eval_slot,
            Operand.eval_imm, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt this,
            Nat.and_two_pow_sub_one_eq_mod]
          rw [Nat.pow_mul, show (2 : Nat) ^ 8 = 256 from rfl, rawMod, pow, Nat.mod_eq_of_lt nSmall]
        · -- a scalar of a whole word is its word
          rename_i notLt
          have : s.bytes width ≤ 8 := by cases s <;> simp [Scalar.bytes, bytes8]
          have full : s.bytes width = 8 := by rw [bytes8] at notLt; omega
          rw [full, show (256 : Nat) ^ 8 = 2 ^ 64 from rfl, Nat.mod_eq_of_lt raw] at rawMod
          exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, BitVec.eq_of_toNat_eq (by
            simp [rawMod, pow, Nat.mod_eq_of_lt nSmall])⟩
      obtain ⟨fst₂, reach, stored⟩ := copy_stored (ctx := run.flat) (alloc := alloc) (mid := mid)
        (fst := fst₁) (ty := .scalar s) (v := .scalar s n) (src := .word (.slot alloc.nextSlot))
        { bits, grows := by omega, holds := ⟨by simp [Ty.admits, lt], n, rfl, by simp [slotEq]⟩
          srcBelow := by simp [srcSlots]; omega
          destBelow := fun n h => Nat.lt_of_lt_of_le (destBelow n h) (by omega)
          fits := ready.dest.fits
          room := fun a o h pos => by
            obtain ⟨fits, writable, -⟩ := room a o h
            rw [fresh.slots a (destBelow a (by simp [h, destReads])), fresh.mem, pow]
            exact ⟨fits, writable⟩
          pairApart := nofun, memApart := nofun } lowered
      exact ⟨fst₂, mask.seq reach, Stored.prefix fresh destBelow stored⟩
    · -- an aggregate of at most a word is written as the word's low bytes
      have noMask : maskOf width ty [alloc.nextSlot] = .skip := by
        cases ty <;> simp_all [maskOf, Ty.isWord]
      simp only [isWord, Bool.false_eq_true, ↓reduceIte, noMask] at lowered ⊢
      have fits := ready.dest.fits
      cases dest with
      | mem a o =>
        obtain ⟨fits, writable, at_⟩ := room a o rfl
        obtain ⟨fst', reach, fresh⟩ := wordToBytes_reaches (ctx := run.flat) (st := fst) lowered
          { bits, small := by omega, wordBelow := fun n h => by cases h; omega
            dstBelow := Nat.lt_of_lt_of_le (destBelow a (by simp [destReads])) (by omega)
            fits, writable }
        refine ⟨fst', (Reaches.skip fst).seq reach, bytes, by rwa [Ty.encodeIn_eq width _ _ noRef], ?_⟩
        rw [at_, ← word]
        exact fresh.mono (by omega)
      | none =>
        obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
        exact ⟨fst, (Reaches.skip fst).seq (Reaches.skip fst), OnlyFresh.refl _ _⟩
      | slot n => simp [destFits, isWord] at fits
      | pair n => cases ty <;> simp_all [destFits, Lower.Ty.holdsRef]
  · -- two words are written as the first word's eight bytes and the second's low bytes
    obtain ⟨rfl, rfl⟩ := h
    have w₀ := slots.bytes (k := 0) (d := alloc.nextSlot) (by simp)
    have w₁ := slots.bytes (k := 1) (d := alloc.nextSlot + 1) (by simp)
    rw [blen, show min 8 (ty.size width - 8 * 0) = 8 by omega] at w₀
    rw [blen, show min 8 (ty.size width - 8 * 1) = ty.size width - 8 by omega] at w₁
    have dsEq : (List.range 2).map (alloc.nextSlot + ·) = [alloc.nextSlot, alloc.nextSlot + 1] := by
      simp [List.range_succ]
    have noMask : maskOf width ty [alloc.nextSlot, alloc.nextSlot + 1] = .skip := by
      cases ty <;> simp [maskOf]
    rw [dsEq] at lowered ⊢
    simp only [resultCodeOf] at lowered
    rw [noMask]
    have fits := ready.dest.fits
    cases dest with
    | mem a o =>
      simp only [M.bind_ok, M.pure_ok] at lowered
      obtain ⟨low, a₁, lowOk, high, a₂, highOk, rfl, rfl⟩ := lowered
      obtain ⟨fits, writable, at_⟩ := room a o rfl
      have aBelow := destBelow a (by simp [destReads])
      obtain ⟨fst₁, reach₁, fresh₁⟩ := wordToBytes_reaches (ctx := run.flat) (st := fst) lowOk
        { bits, small := Nat.le_refl _, wordBelow := fun n h => by cases h; omega
          dstBelow := by omega, fits := by omega
          writable := by simpa using writable_within writable (start := 0) (len := 8) (by omega) }
      have grows₁ := (by grows : Grows (wordToBytes 8 (.slot alloc.nextSlot) a o)) _ _ _ lowOk
      have aSame := fresh₁.slots a (by omega)
      have rSame := fresh₁.slots (alloc.nextSlot + 1) (by omega)
      simp only at aSame rSame
      obtain ⟨fst₂, reach₂, fresh₂⟩ := wordToBytes_reaches (ctx := run.flat) (st := fst₁) highOk
        { bits, small := by omega, wordBelow := fun n h => by cases h; have := grows₁.slots; omega
          dstBelow := by have := grows₁.slots; omega, fits := by rw [aSame]; omega
          writable := by
            rw [aSame, ← Nat.add_assoc, fresh₁.mem]
            simpa [Memory.writable, Memory.writeBytes] using
              writable_within writable (start := 8) (len := ty.size width - 8) (by omega) }
      refine ⟨fst₂, (Reaches.skip fst).seq (reach₁.seq reach₂), bytes,
        by rwa [Ty.encodeIn_eq width _ _ noRef], ?_⟩
      have split : bytes = Layout.window bytes (8 * 0) 8 ++ Layout.window bytes (8 * 1) 8 := by
        simp only [Layout.window, Nat.mul_zero, List.drop_zero, Nat.mul_one]
        rw [List.take_of_length_le (l := bytes.drop 8) (by simp; omega), List.take_append_drop]
      have len₀ : (Layout.window bytes (8 * 0) 8).length = 8 := by
        simp [Layout.window]; omega
      refine ⟨fun n h => ?_, fresh₂.dataAddr.trans fresh₁.dataAddr, ?_,
        fresh₂.world.trans fresh₁.world, fresh₂.cost.trans fresh₁.cost⟩
      · rw [fresh₂.slots n (by have := grows₁.slots; omega), fresh₁.slots n (by omega)]
      · rw [fresh₂.mem]
        simp only [aSame, fresh₁.mem, Operand.eval_slot, rSame, at_]
        rw [split, ← writeBytes_append, len₀, ← w₀, ← w₁, Nat.add_assoc]
    | none =>
      obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
      exact ⟨fst, (Reaches.skip fst).seq (Reaches.skip fst), OnlyFresh.refl _ _⟩
    | slot n =>
      cases ty <;> simp [destFits, Ty.isWord] at fits <;> simp [Lower.Ty.holdsRef] at noRef
      rename_i s; cases s <;> simp [Ty.size, Ty.shape, Scalar.bytes, bytes8] at gt
    | pair n => cases ty <;> simp_all [destFits, Lower.Ty.holdsRef]

end Millipede.Lower.Sim
