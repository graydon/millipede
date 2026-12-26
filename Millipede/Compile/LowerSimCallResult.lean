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
carries are the `k`-th word-sized chunk of the result's bytes. A C function leaves other bytes
above them. -/
@[expose] public def ResultSlots {w : Nat} (fst : Flat.State w) (dsts : List Nat) (bytes : List UInt8) : Prop :=
  ∀ k d,
    dsts[k]? = some d →
      (fst.frame.slots d).toNat % 2 ^ (8 * min (w / 8) (bytes.length - (w / 8) * k)) =
        Layout.bytesToNat (Layout.window bytes ((w / 8) * k) (w / 8))

/-- The bytes of a result word `k` are the `k`-th word-sized chunk of the result's bytes. -/
public theorem ResultSlots.bytes {w : Nat} {fst : Flat.State w} {dsts : List Nat} {bytes : List UInt8}
    (h : ResultSlots fst dsts bytes) {k d : Nat} (hd : dsts[k]? = some d) :
    Memory.natBytes (fst.frame.slots d).toNat (min (w / 8) (bytes.length - (w / 8) * k)) =
      Layout.window bytes ((w / 8) * k) (w / 8) := by
  rw [← natBytes_mod_pow,
    show (256 : Nat) ^ min (w / 8) (bytes.length - (w / 8) * k) =
        2 ^ (8 * min (w / 8) (bytes.length - (w / 8) * k)) by
      rw [Nat.pow_mul],
    h k d hd]
  have len :
      (Layout.window bytes ((w / 8) * k) (w / 8)).length = min (w / 8) (bytes.length - (w / 8) * k) := by
    simp [Layout.window]
  rw [← len, natBytes_bytesToNat]

/-- A slot receives a value without references only of a scalar type. -/
public theorem destFits_slot {width : Width} {ty : Ty} {n : Nat} (fits : destFits width ty (.slot n) = true)
    (noRef : Lower.Ty.holdsRef ty = false) : ∃ s, ty = .scalar s := by
  cases ty <;>
    simp only [destFits, Ty.isWord, Lower.Ty.holdsRef, Bool.false_eq_true,
      Bool.true_eq_false] at fits noRef
  exact ⟨_, rfl⟩

/-- A pair of slots receives a value without references only of a wide scalar type. -/
public theorem destFits_pair {width : Width} {ty : Ty} {n : Nat} (fits : destFits width ty (.pair n) = true)
    (noRef : Lower.Ty.holdsRef ty = false) : Lower.Ty.isWide width ty = true := by
  cases ty <;>
    simp only [destFits, Lower.Ty.holdsRef, Bool.true_eq_false] at fits noRef <;>
    exact fits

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
  have wb : width.bits / 8 = width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  have wbBits : 8 * width.bytes = width.bits := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  obtain ⟨noRef, shape⟩ := ofTy_ok cls
  have blen := (Layout.roundTrip width ty v bytes enc).1
  obtain ⟨rfl, grows⟩ := dstsOk
  have destBelow := ready.dest.reads; have fits := ready.dest.fits
  -- the bytes word `k` carries are the `k`-th word-sized chunk of the result's
  have word :
    ∀ k,
      k < count →
        Memory.natBytes (fst.frame.slots (alloc.nextSlot + k)).toNat
            (min width.bytes (ty.size width - width.bytes * k)) =
          Layout.window bytes (width.bytes * k) width.bytes := by
    intro k lt
    have hb := slots.bytes (k := k) (d := alloc.nextSlot + k) (by simp [lt])
    rwa [wb, blen] at hb
  have word₁ :
    count = 1 →
      ty.size width ≤ width.bytes →
      Memory.natBytes (fst.frame.slots alloc.nextSlot).toNat (ty.size width) = bytes := by
    rintro rfl le
    simpa [Layout.window, show min width.bytes (ty.size width) = ty.size width by omega,
      List.take_of_length_le (show bytes.length ≤ width.bytes by omega)] using word 0 (by omega)
  have pos : 0 < ty.size width := by
    rcases shape with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> simp at h <;> omega
  by_cases isWord : Ty.isWord width ty
  · -- a scalar, masked to its size, is copied as a word
    obtain ⟨s, rfl⟩ : ∃ s, ty = .scalar s := by
      cases ty <;>
        simp only [Ty.isWord, Lower.Ty.holdsRef, Bool.false_eq_true,
          Bool.true_eq_false] at isWord noRef
      exact ⟨_, rfl⟩
    have small : s.bytes width ≤ width.bytes := by simpa [Ty.isWord] using isWord
    obtain rfl : count = 1 := by
      rcases shape with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, gt, -⟩ | ⟨h, -⟩ <;> (try simp at h) <;>
        (try simp [Ty.size, Ty.shape] at gt) <;>
        omega
    have w₀ :=
      word₁ rfl (by simp [Ty.size, Ty.shape]; omega)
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
          { fst with frame := fst.frame.set alloc.nextSlot (BitVec.ofNat width.bits (s.word width n)) })
          (ty := .scalar s) (v := .scalar s n) (src := .word (.slot alloc.nextSlot))
          { grows := by omega,
            holds := ⟨by simp [Ty.admits, lt], s.word width n, by simp [wordOf, small], by simp⟩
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
            pairApart := ⟨nofun, nofun, nofun⟩, memApart := nofun } lowered (by simp)
      exact
        ⟨fst₂, Reaches.seq ⟨2, exec_canonOf_word _ 0 s _ n fst rawMod⟩ reach,
          Stored.prefix (OnlyFresh.set (Nat.le_refl _) _) destBelow stored⟩
  · by_cases isWide : Lower.Ty.isWide width ty
    · -- a wide scalar (64-bit on 32-bit target) is copied from its two slots
      obtain ⟨s, rfl⟩ : ∃ s, ty = .scalar s := by
        cases ty <;> simp [Lower.Ty.isWide] at isWide
        exact ⟨_, rfl⟩
      have wide : width.bytes < s.bytes width := by simpa [Lower.Ty.isWide] using isWide
      have hw32 : width = .w32 := by
        have h32 : width.bits = 32 := by
          rcases width.valid with h | h
          · exact h
          · have := (Scalar.bytes_le width s).2.2
            have : width.bytes = 8 := by simp [Width.bytes, h]
            omega
        cases width; subst h32; rfl
      subst hw32
      have sBytes : s.bytes .w32 = 8 := by
        cases s <;> simp [Scalar.bytes, Width.bytes, Width.bits, Width.w32] at wide ⊢
      have wb4 : Width.w32.bytes = 4 := rfl
      obtain ⟨rfl, rfl⟩ : count = 2 ∧ size = 8 := by
        rcases shape with ⟨h, -⟩ | ⟨h, -, le⟩ | ⟨h, -⟩ | ⟨h, gt⟩
        · simp at h
        · simp [Ty.size, Ty.shape, sBytes, wb4] at le
        · simp [Ty.size, Ty.shape, sBytes] at h
          exact h
        · simp [Ty.size, Ty.shape, sBytes, wb4] at gt
      have w₀ := word 0 (by omega); have w₁ := word 1 (by omega)
      simp only [Ty.size, Ty.shape, sBytes, wb4, Nat.mul_zero, Nat.sub_zero, Nat.mul_one] at w₀ w₁
      rw [show min 4 8 = 4 by decide] at w₀
      rw [show min 4 (8 - 4) = 4 by decide] at w₁
      cases v <;> simp only [Ty.encode, reduceCtorEq] at enc
      split at enc <;> cases enc
      next cond =>
        obtain ⟨rfl, lt⟩ := cond
        rename_i n
        rw [sBytes] at w₀ w₁
        have nLt64 : n < 2 ^ 64 := by
          cases s <;> simp [Scalar.bytes, Scalar.size, wb4] at wide lt ⊢ <;> omega
        have hcut :
            Memory.natBytes n 8 =
              Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 := by
          rw [natBytes_mod 32 (.inl rfl) n 4 (Nat.le_refl 4),
            show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ← natBytes_add n 4 4]
        have hlo : (fst.frame.slots alloc.nextSlot).toNat % 2 ^ 32 = n % 2 ^ 32 := by
          have := congrArg Layout.bytesToNat w₀
          rw [hcut, Layout.window] at this
          simpa [List.take_left', Memory.natBytes_length, Layout.bytesToNat_natBytes,
            show (256 : Nat) ^ 4 = 2 ^ 32 by decide,
            Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 by omega)] using this
        have hhi : (fst.frame.slots (alloc.nextSlot + 1)).toNat % 2 ^ 32 = n / 2 ^ 32 := by
          have := congrArg Layout.bytesToNat w₁
          rw [hcut, Layout.window] at this
          simpa [List.drop_left', List.take_of_length_le, Memory.natBytes_length,
            Layout.bytesToNat_natBytes, show (256 : Nat) ^ 4 = 2 ^ 32 by decide,
            Nat.mod_eq_of_lt (show n / 4294967296 < 4294967296 by omega)] using this
        have maskSkip :
            maskOf .w32 (.scalar s) ((List.range 2).map (alloc.nextSlot + ·)) = .skip := by
          simp [maskOf, List.range_succ]
        rw [maskSkip]
        simp only [show (List.range 2).map (alloc.nextSlot + ·) = [alloc.nextSlot, alloc.nextSlot + 1]
            by simp [List.range_succ],
          resultCodeOf, isWide, ↓reduceIte] at lowered
        have slot0 :
            fst.frame.slots alloc.nextSlot = BitVec.ofNat Width.w32.bits (n % 2 ^ Width.w32.bits) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat, Width.bits, Width.w32,
            Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 by omega)]
          have hlt := (fst.frame.slots alloc.nextSlot).isLt
          change (fst.frame.slots alloc.nextSlot).toNat < 2 ^ 32 at hlt
          rw [Nat.mod_eq_of_lt hlt] at hlo
          exact hlo
        have slot1 :
            fst.frame.slots (alloc.nextSlot + 1) = BitVec.ofNat Width.w32.bits (n / 2 ^ Width.w32.bits) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat, Width.bits, Width.w32,
            Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)]
          have hlt := (fst.frame.slots (alloc.nextSlot + 1)).isLt
          change (fst.frame.slots (alloc.nextSlot + 1)).toNat < 2 ^ 32 at hlt
          rw [Nat.mod_eq_of_lt hlt] at hhi
          exact hhi
        obtain ⟨fst₂, reach, stored⟩ :=
          copy_stored_flat (ctx := run.flat) (alloc := alloc) (mid := mid) (fst := fst)
            (ty := .scalar s) (v := .scalar s n)
            (src := .wide (.slot alloc.nextSlot) (.slot (alloc.nextSlot + 1)))
            { grows := by omega,
              holds := ⟨s, n, rfl, rfl, wide, by simp [Ty.admits, lt], by simp [slot0], by simp [slot1]⟩
              srcBelow := by simp [srcSlots, operandSlots]; omega
              destBelow := fun n h => Nat.lt_of_lt_of_le (destBelow n h) (by omega), fits
              room := fun a o h pos => by subst h; exact DestOk.room ready pos
              pairApart := ⟨nofun, fun lo hi g h₁ h₂ h₃ => by
                cases h₁; cases h₂; cases h₃
                have := (ready.dest.below (alloc.nextSlot + 1) (by simp [destSlots])).1; omega,
                nofun⟩
              memApart := nofun } lowered (by simp)
        exact ⟨fst₂, (Reaches.skip fst).seq reach, stored⟩
    · -- an aggregate is written as its words' low bytes, and nothing is masked
      have notScalar : ∀ s, ty ≠ .scalar s := by
        rintro s rfl
        by_cases h : s.bytes width ≤ width.bytes
        · exact isWord (by simpa [Ty.isWord] using h)
        · exact isWide (by simp [Lower.Ty.isWide]; omega)
      rw [show maskOf width ty ((List.range count).map (alloc.nextSlot + ·)) = .skip by
          unfold maskOf; split
          · exact absurd rfl (notScalar _)
          · rfl]
      cases dest with
      | slot n =>
        obtain ⟨_, rfl⟩ := destFits_slot fits noRef
        exact absurd rfl (notScalar _)
      | pair n =>
        have := destFits_pair fits noRef
        exact absurd this isWide
      | wide _ _ =>
        simp [destFits] at fits
        exact absurd fits isWide
      | none =>
        rcases shape with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
          simp only [ResultClass.words.injEq, reduceCtorEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h <;>
          simp [resultCodeOf, isWord, isWide, List.range_succ] at lowered <;>
          obtain ⟨rfl, rfl⟩ := lowered <;>
          exact ⟨fst, (Reaches.skip fst).seq (Reaches.skip fst), OnlyFresh.refl _ _⟩
      | mem a o =>
        obtain ⟨fits, writable⟩ := DestOk.room ready pos
        have at_ := effectiveAddr_of_fits pos fits
        have aBelow := destBelow a (by simp [destReads])
        rcases shape with ⟨h, -⟩ | ⟨h, -, le⟩ | ⟨h, gt, le⟩ | ⟨h, -⟩ <;>
          simp only [ResultClass.words.injEq, reduceCtorEq] at h <;>
          obtain ⟨rfl, rfl⟩ := h
        · -- one word: its low bytes
          simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, resultCodeOf, isWord,
            Bool.false_eq_true, ↓reduceIte] at lowered
          have lowered' :
              wordToBytes (width.bits / 8) (ty.size width) (.slot alloc.nextSlot) a o mid =
                .ok (code, after) := by
            simpa [wb] using lowered
          obtain ⟨fst', reach, fresh⟩ :=
            wordToBytes_reaches (ctx := run.flat) (st := fst) lowered'
              { bits := width.valid, small := by rw [wb]; omega,
                wordBelow := fun n h => by cases h; omega,
                dstBelow := by omega, fits, writable }
          refine
            ⟨fst', (Reaches.skip fst).seq reach, bytes, by rwa [Ty.encodeIn_eq width _ _ noRef], ?_⟩
          rw [at_, ← word₁ rfl le]; exact fresh.mono (by omega)
        · -- two words: the first word's `width.bytes` bytes and the second's low bytes
          have w₀ := word 0 (by omega); have w₁ := word 1 (by omega)
          rw [show min width.bytes (ty.size width - width.bytes * 0) = width.bytes by omega,
            Nat.add_zero] at w₀
          rw [show min width.bytes (ty.size width - width.bytes * 1) =
              ty.size width - width.bytes by omega] at w₁
          obtain ⟨low, a₁, lowOk, high, a₂, highOk, rfl, rfl⟩ := by
            simpa only [show
                  (List.range 2).map (alloc.nextSlot + ·) = [alloc.nextSlot, alloc.nextSlot + 1] by
                  simp [List.range_succ],
              resultCodeOf, isWide, Bool.false_eq_true, ↓reduceIte, M.bind_ok, M.pure_ok] using lowered
          have lowOk' :
              wordToBytes (width.bits / 8) (width.bits / 8) (.slot alloc.nextSlot) a o mid =
                .ok (low, a₁) := by
            simpa [wb] using lowOk
          have highOk' :
              wordToBytes (width.bits / 8) (ty.size width - width.bytes) (.slot (alloc.nextSlot + 1))
                  a (o + width.bytes) a₁ =
                .ok (high, a₂) := by
            simpa [wb] using highOk
          obtain ⟨fst₁, reach₁, fresh₁⟩ :=
            wordToBytes_reaches (ctx := run.flat) (st := fst) lowOk'
              { bits := width.valid, small := Nat.le_refl _,
                wordBelow := fun n h => by cases h; omega,
                dstBelow := by omega, fits := by rw [wb]; omega
                writable := by
                  rw [wb]
                  simpa using writable_within writable (start := 0) (len := width.bytes) (by omega) }
          have grows₁ := grows_wordToBytes width.bytes width.bytes (.slot alloc.nextSlot) a o _ _ _ lowOk
          have aSame := fresh₁.slots a (by omega)
          have rSame := fresh₁.slots (alloc.nextSlot + 1) (by omega)
          simp only at aSame rSame
          obtain ⟨fst₂, reach₂, fresh₂⟩ :=
            wordToBytes_reaches (ctx := run.flat) (st := fst₁) highOk'
              { bits := width.valid, small := by rw [wb]; omega,
                wordBelow := fun n h => by cases h; have := grows₁.slots; omega,
                dstBelow := by have := grows₁.slots; omega,
                fits := by rw [aSame]; omega
                writable := by
                  rw [aSame, ← Nat.add_assoc, fresh₁.mem]
                  simpa [Memory.writable, Memory.writeBytes] using
                    writable_within writable (start := width.bytes)
                      (len := ty.size width - width.bytes) (by omega) }
          refine
            ⟨fst₂, (Reaches.skip fst).seq (reach₁.seq reach₂), bytes, by
              rwa [Ty.encodeIn_eq width _ _ noRef], fun n h => by
              rw [fresh₂.slots n (by have := grows₁.slots; omega), fresh₁.slots n (by omega)],
              fresh₂.dataAddr.trans fresh₁.dataAddr, ?_, fresh₂.world.trans fresh₁.world,
              fresh₂.cost.trans fresh₁.cost⟩
          have split :
              bytes =
                Layout.window bytes (width.bytes * 0) width.bytes ++
                  Layout.window bytes (width.bytes * 1) width.bytes := by
            simp only [Layout.window, Nat.mul_zero, List.drop_zero, Nat.mul_one]
            rw [List.take_of_length_le (l := bytes.drop width.bytes) (by simp; omega),
              List.take_append_drop]
          have len₀ : (Layout.window bytes (width.bytes * 0) width.bytes).length = width.bytes := by
            simp [Layout.window]; omega
          simp only [fresh₂.mem, aSame, fresh₁.mem, Operand.eval_slot, rSame, at_, wb]
          rw [split, ← writeBytes_append, len₀, ← w₀, ← w₁, Nat.add_assoc]

end Millipede.Lower.Sim
