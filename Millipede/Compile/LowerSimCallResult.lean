module

public import Millipede.Compile.LowerSimCallArgs

/-!
# A call's result words in memory

A result of one or two words that is not a word-held value is written to memory by
`wordToBytes`, which stores the low bytes of a word piece by piece; `wordToBytes_reaches` shows
that it writes the word's little-endian bytes.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-- The low `count` bytes of a number depend only on it modulo `256 ^ count`. -/
private theorem natBytes_mod_pow (x count : Nat) :
    Memory.natBytes (x % 256 ^ count) count = Memory.natBytes x count := by
  rw [← Layout.bytesToNat_natBytes]
  simpa using natBytes_bytesToNat (Memory.natBytes x count)

/-- What the result words of a call leave in their slots: word `k`'s bytes that the result
carries are the `k`-th eight of the result's bytes. A C function leaves other bytes above them. -/
@[expose] public def ResultSlots {w : Nat} (fst : Flat.State w) (dsts : List Nat) (bytes : List UInt8) : Prop :=
  ∀ k d,
    dsts[k]? = some d →
      (fst.frame.slots d).toNat % 2 ^ (8 * min 8 (bytes.length - 8 * k)) =
        Layout.bytesToNat (Layout.window bytes (8 * k) 8)

/-- The bytes of a result word `k` are the `k`-th eight of the result's bytes. -/
public theorem ResultSlots.bytes {w : Nat} {fst : Flat.State w} {dsts : List Nat} {bytes : List UInt8}
    (h : ResultSlots fst dsts bytes) {k d : Nat} (hd : dsts[k]? = some d) :
    Memory.natBytes (fst.frame.slots d).toNat (min 8 (bytes.length - 8 * k)) =
      Layout.window bytes (8 * k) 8 := by
  rw [← natBytes_mod_pow,
    show (256 : Nat) ^ min 8 (bytes.length - 8 * k) = 2 ^ (8 * min 8 (bytes.length - 8 * k)) by
      rw [Nat.pow_mul],
    h k d hd]
  have len : (Layout.window bytes (8 * k) 8).length = min 8 (bytes.length - 8 * k) := by
    simp [Layout.window]
  rw [← len, natBytes_bytesToNat]

/-- A slot receives a value without references only of a scalar type. -/
public theorem destFits_slot {ty : Ty} {n : Nat} (fits : destFits ty (.slot n) = true)
    (noRef : Lower.Ty.holdsRef ty = false) : ∃ s, ty = .scalar s := by
  cases ty <;>
    simp only [destFits, Ty.isWord, Lower.Ty.holdsRef, Bool.false_eq_true,
      Bool.true_eq_false] at fits noRef
  exact ⟨_, rfl⟩

/-- A pair of slots receives no value without references. -/
public theorem destFits_pair {ty : Ty} {n : Nat} (fits : destFits ty (.pair n) = true)
    (noRef : Lower.Ty.holdsRef ty = false) : False := by
  cases ty <;>
    simp only [destFits, Lower.Ty.holdsRef, Bool.false_eq_true, Bool.true_eq_false] at fits noRef

/-- The code after a call that puts a result of one or two words at the destination, masking a
narrow scalar first, stores the result there. -/
public theorem resultCode_stored {width : Width} {run : Run width} {scope : Scope}
    {alloc mid after : Alloc} {st : State} {fst : Flat.State width.bits} {ty : Ty} {v : Val}
    {dest : Dest} {count size : Nat} {bytes : List UInt8} {dsts : List Nat} {code : Flat.Stmt}
    (ready : StoreReady run scope alloc st fst ty dest)
    (cls : ResultClass.ofTy width ty = .ok (.words count size))
    (enc : ty.encode width v = some bytes) (slots : ResultSlots fst dsts bytes)
    (dstsOk :
      dsts = (List.range count).map (alloc.nextSlot + ·) ∧ alloc.nextSlot + count ≤ mid.nextSlot)
    (lowered : resultCodeOf width ty (.words count size) dsts dest mid = .ok (code, after)) :
    ∃ fst',
      Reaches run.flat (.seq (maskOf width ty dsts) code) fst fst' ∧
        Stored (homeIn run scope) alloc ty v fst fst' dest := by
  have bits := ready.inv.runOk.bits
  have bytes8 : width.bytes = 8 := by simp [Width.bytes, bits]
  have pow : (2 : Nat) ^ width.bits = 2 ^ 64 := by rw [bits]
  obtain ⟨noRef, shape⟩ := ofTy_ok cls; rw [bytes8] at shape
  have blen := (Layout.roundTrip width ty v bytes enc).1
  obtain ⟨rfl, grows⟩ := dstsOk
  have destBelow := ready.dest.reads; have fits := ready.dest.fits
  -- the bytes word `k` carries are the `k`-th eight of the result's
  have word :
    ∀ k,
      k < count →
        Memory.natBytes (fst.frame.slots (alloc.nextSlot + k)).toNat
            (min 8 (ty.size width - 8 * k)) =
          Layout.window bytes (8 * k) 8 :=
    fun k lt => blen ▸ slots.bytes (by simp [lt])
  have word₁ :
    count = 1 →
      ty.size width ≤ 8 →
      Memory.natBytes (fst.frame.slots alloc.nextSlot).toNat (ty.size width) = bytes := by
    rintro rfl le
    simpa [Layout.window, show min 8 (ty.size width) = ty.size width by omega,
      List.take_of_length_le (show bytes.length ≤ 8 by omega)] using word 0 (by omega)
  have pos : 0 < ty.size width := by
    rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h <;> omega
  by_cases isWord : Ty.isWord ty
  · -- a scalar, masked to its size, is copied as a word
    obtain ⟨s, rfl⟩ : ∃ s, ty = .scalar s := by
      cases ty <;>
        simp only [Ty.isWord, Lower.Ty.holdsRef, Bool.false_eq_true,
          Bool.true_eq_false] at isWord noRef
      exact ⟨_, rfl⟩
    have small := (Scalar.bytes_le bits s).2.2
    obtain rfl : count = 1 := by
      rcases shape with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, gt, -⟩ | ⟨h, -⟩ <;> (try simp at h) <;>
        (try simp [Ty.size, Ty.shape] at gt) <;>
        omega
    have w₀ :=
      word₁ rfl
        (by
          simp [Ty.size, Ty.shape]; omega)
    cases v <;> simp only [Ty.encode, reduceCtorEq] at enc
    split at enc <;> cases enc;
    next cond =>
      obtain ⟨rfl, lt⟩ := cond
      rename_i n
      have nLt : n < 256 ^ s.bytes width := Nat.lt_of_lt_of_le lt (Layout.scalar_size_le width s)
      simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, resultCodeOf, isWord,
        ↓reduceIte] at lowered ⊢
      have rawMod : (fst.frame.slots alloc.nextSlot).toNat % 2 ^ (8 * s.bytes width) = n := by
        simpa [Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt nLt, Ty.size, Ty.shape,
          Nat.pow_mul] using congrArg Layout.bytesToNat w₀
      obtain ⟨fst₂, reach, stored⟩ :=
        copy_stored_flat (ctx := run.flat) (alloc := alloc) (mid := mid) (fst :=
          { fst with frame := fst.frame.set alloc.nextSlot (BitVec.ofNat width.bits (s.word n)) })
          (ty := .scalar s) (v := .scalar s n) (src := .word (.slot alloc.nextSlot))
          { bits, grows := by omega, holds := ⟨by simp [Ty.admits, lt], _, rfl, by simp⟩
            srcBelow := by
              simp [srcSlots]; omega
            destBelow := fun n h => Nat.lt_of_lt_of_le (destBelow n h) (by omega), fits
            room := fun a o h pos => by
              subst h;
              simp only [Frame.set_slots,
                show a ≠ alloc.nextSlot by
                    have := destBelow a (by simp [destReads]); omega,
                ite_false]
              exact DestOk.room ready pos
            pairApart := nofun, memApart := nofun } lowered (by simp)
      exact
        ⟨fst₂, Reaches.seq ⟨2, exec_canonOf_word _ 0 s _ n fst rawMod⟩ reach,
          Stored.prefix (OnlyFresh.set (Nat.le_refl _) _) destBelow stored⟩
  · -- an aggregate is written as its words' low bytes, and nothing is masked
    rw [show maskOf width ty ((List.range count).map (alloc.nextSlot + ·)) = .skip
        by
        unfold maskOf; split
        · exact absurd rfl isWord
        · rfl]
    cases dest with
    | slot n =>
      obtain ⟨_, rfl⟩ := destFits_slot fits noRef; simp [Ty.isWord] at isWord
    | pair n => exact (destFits_pair fits noRef).elim
    | none =>
      rcases shape with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
        simp only [ResultClass.words.injEq, reduceCtorEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h <;>
        simp [resultCodeOf, isWord, List.range_succ] at lowered <;>
        obtain ⟨rfl, rfl⟩ := lowered <;>
        exact ⟨fst, (Reaches.skip fst).seq (Reaches.skip fst), OnlyFresh.refl _ _⟩
    | mem a o =>
      obtain ⟨fits, writable⟩ := DestOk.room ready pos; rw [pow] at fits
      have at_ := effectiveAddr_of_fits pos (pow ▸ fits);
      have aBelow := destBelow a (by simp [destReads])
      rcases shape with ⟨h, -⟩ | ⟨h, -, le⟩ | ⟨h, gt, le⟩ | ⟨h, -⟩ <;>
        simp only [ResultClass.words.injEq, reduceCtorEq] at h <;>
        obtain ⟨rfl, rfl⟩ := h
      · -- one word: its low bytes
        simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, resultCodeOf, isWord,
          Bool.false_eq_true, ↓reduceIte] at lowered
        obtain ⟨fst', reach, fresh⟩ :=
          wordToBytes_reaches (ctx := run.flat) (st := fst) lowered
            { bits, small := by omega,
              wordBelow := fun n h => by
                cases h; omega,
              dstBelow := by omega, fits, writable }
        refine
          ⟨fst', (Reaches.skip fst).seq reach, bytes, by rwa [Ty.encodeIn_eq width _ _ noRef], ?_⟩
        rw [at_, ← word₁ rfl le]; exact fresh.mono (by omega)
      · -- two words: the first word's eight bytes and the second's low bytes
        have w₀ := word 0 (by omega); have w₁ := word 1 (by omega)
        rw [show min 8 (ty.size width - 8 * 0) = 8 by omega, Nat.add_zero] at w₀
        rw [show min 8 (ty.size width - 8 * 1) = ty.size width - 8 by omega] at w₁
        obtain ⟨low, a₁, lowOk, high, a₂, highOk, rfl, rfl⟩ := by
          simpa only [show
                (List.range 2).map (alloc.nextSlot + ·) = [alloc.nextSlot, alloc.nextSlot + 1] by
                simp [List.range_succ],
            resultCodeOf, M.bind_ok, M.pure_ok] using lowered
        obtain ⟨fst₁, reach₁, fresh₁⟩ :=
          wordToBytes_reaches (ctx := run.flat) (st := fst) lowOk
            { bits, small := Nat.le_refl _,
              wordBelow := fun n h => by
                cases h; omega,
              dstBelow := by omega, fits := by omega
              writable := by
                simpa using writable_within writable (start := 0) (len := 8) (by omega) }
        have grows₁ := grows_wordToBytes 8 (.slot alloc.nextSlot) a o _ _ _ lowOk
        have aSame := fresh₁.slots a (by omega);
        have rSame := fresh₁.slots (alloc.nextSlot + 1) (by omega)
        simp only at aSame rSame
        obtain ⟨fst₂, reach₂, fresh₂⟩ :=
          wordToBytes_reaches (ctx := run.flat) (st := fst₁) highOk
            { bits, small := by omega,
              wordBelow := fun n h => by
                cases h; have := grows₁.slots; omega
              dstBelow := by
                have := grows₁.slots; omega,
              fits := by
                rw [aSame]; omega
              writable := by
                rw [aSame, ← Nat.add_assoc, fresh₁.mem];
                simpa [Memory.writable, Memory.writeBytes] using
                  writable_within writable (start := 8) (len := ty.size width - 8) (by omega) }
        refine
          ⟨fst₂, (Reaches.skip fst).seq (reach₁.seq reach₂), bytes, by
            rwa [Ty.encodeIn_eq width _ _ noRef], fun n h => by
            rw [fresh₂.slots n
                (by
                  have := grows₁.slots; omega),
              fresh₁.slots n (by omega)],
            fresh₂.dataAddr.trans fresh₁.dataAddr, ?_, fresh₂.world.trans fresh₁.world,
            fresh₂.cost.trans fresh₁.cost⟩
        have split : bytes = Layout.window bytes (8 * 0) 8 ++ Layout.window bytes (8 * 1) 8 := by
          simp only [Layout.window, Nat.mul_zero, List.drop_zero, Nat.mul_one]
          rw [List.take_of_length_le (l := bytes.drop 8)
              (by
                simp; omega),
            List.take_append_drop]
        have len₀ : (Layout.window bytes (8 * 0) 8).length = 8 := by
          simp [Layout.window]; omega
        simp only [fresh₂.mem, aSame, fresh₁.mem, Operand.eval_slot, rSame, at_]
        rw [split, ← writeBytes_append, len₀, ← w₀, ← w₁, Nat.add_assoc]

end Millipede.Lower.Sim
