module

public import Millipede.Compile.LowerSimCallArgs

/-!
# A call's result words in memory

A call returning one or two words leaves them in fresh result slots described by `ResultSlots`.
`resultCode_stored` proves that masking any narrow scalar and running `resultCodeOf` stores the
decoded value at the destination, whether in a slot, a wide pair, or one or two `wordToBytes`
chunks in memory.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-- Specification that each result slot `k` holds the `k`-th word-sized chunk of the call
result's encoded bytes, allowing arbitrary upper bytes for C calls. -/
@[expose]
public def ResultSlots {w : Nat} (fst : Flat.State w) (dsts : List Nat) (bytes : List UInt8) :
    Prop :=
  ∀ k d,
    dsts[k]? = some d →
      (fst.frame.slots d).toNat % 2 ^ (8 * min (w / 8) (bytes.length - (w / 8) * k)) =
        Layout.bytesToNat (Layout.window bytes ((w / 8) * k) (w / 8))

/-- A slot receives a value without references only of a scalar type. -/
public theorem destFits_slot {width : Width} {ty : Ty} {n : Nat}
    (fits : destFits width ty (.slot n) = true) (noRef : Lower.Ty.holdsRef ty = false) :
    ∃ s, ty = .scalar s := by
  cases ty <;>
    simp only [destFits, Ty.isWord, Lower.Ty.holdsRef, Bool.false_eq_true,
      Bool.true_eq_false] at fits noRef
  exact ⟨_, rfl⟩

/-- A pair of slots receives a value without references only of a wide scalar type. -/
public theorem destFits_pair {width : Width} {ty : Ty} {n : Nat}
    (fits : destFits width ty (.pair n) = true) (noRef : Lower.Ty.holdsRef ty = false) :
    Lower.Ty.isWide width ty = true := by
  cases ty <;> simp only [destFits, Lower.Ty.holdsRef, Bool.true_eq_false] at fits noRef <;>
    exact fits

/-- Inputs describing the post-call result-copying sequence for a one- or two-word call result.
This is data. -/
public structure ResultCodeInput (width : Width) where
  /-- state invariant context right after the call wrote its result slots -/
  invCtx : InvStateCtx width
  /-- allocator state after allocating the result slots -/
  mid : Alloc
  /-- allocator state after lowering `resultCodeOf` -/
  after : Alloc
  /-- Core result type -/
  ty : Ty
  /-- Core result value -/
  val : Val
  /-- destination receiving the result -/
  dest : Dest
  /-- number of result words (1 or 2) -/
  count : Nat
  /-- byte size of the result -/
  size : Nat
  /-- encoded bytes of `val` -/
  bytes : List UInt8
  /-- Flat slots that received the call's result words -/
  dsts : List Nat
  /-- lowered Flat code produced by `resultCodeOf` -/
  code : Flat.Stmt

/-- Proof obligations for storing a one- or two-word call result into its destination. This is
proof-only evidence. -/
public structure ResultCodeReady {width : Width} (inp : ResultCodeInput width) : Prop where
  /-- destination is ready to receive a value of `inp.ty` -/
  storeReady :
    StoreReady inp.invCtx.run inp.invCtx.scope inp.invCtx.alloc inp.invCtx.state
      inp.invCtx.flatState inp.ty inp.dest
  /-- result class is `.words inp.count inp.size` -/
  cls : ResultClass.ofTy width inp.ty = .ok (.words inp.count inp.size)
  /-- `inp.val` encodes to `inp.bytes` -/
  enc : inp.ty.encode width inp.val = some inp.bytes
  /-- result slots hold the little-endian word chunks of `inp.bytes` -/
  slots : ResultSlots inp.invCtx.flatState inp.dsts inp.bytes
  /-- `inp.dsts` is the contiguous range starting at `inp.invCtx.alloc.nextSlot` -/
  dstsEq : inp.dsts = (List.range inp.count).map (inp.invCtx.alloc.nextSlot + ·)
  /-- `inp.mid.nextSlot` lies past all result slots -/
  grows : inp.invCtx.alloc.nextSlot + inp.count ≤ inp.mid.nextSlot
  /-- `resultCodeOf` lowers cleanly to `inp.code` -/
  lowered :
    resultCodeOf width inp.ty (.words inp.count inp.size) inp.dsts inp.dest inp.mid =
      .ok (inp.code, inp.after)

/-- The bytes of result slot `idx` equal the `idx`-th word-sized window of `inp.bytes`. -/
private theorem ResultSlots.bytes_at {width : Width} {inp : ResultCodeInput width} {idx slot : Nat}
    (h : ResultSlots inp.invCtx.flatState inp.dsts inp.bytes) (hd : inp.dsts[idx]? = some slot) :
    Memory.natBytes (inp.invCtx.flatState.frame.slots slot).toNat
        (min width.bytes (inp.bytes.length - width.bytes * idx)) =
      Layout.window inp.bytes (width.bytes * idx) width.bytes := by
  have wb := width_bytes_eq width
  rw [← wb, ← natBytes_mod_pow,
    show
      (256 : Nat) ^ min (width.bits / 8) (inp.bytes.length - width.bits / 8 * idx) =
        2 ^ (8 * min (width.bits / 8) (inp.bytes.length - width.bits / 8 * idx))
      by rw [Nat.pow_mul],
    h idx slot hd]
  have len :
    (Layout.window inp.bytes (width.bits / 8 * idx) (width.bits / 8)).length =
      min (width.bits / 8) (inp.bytes.length - width.bits / 8 * idx) := by
    simp [Layout.window]
  rw [← len, natBytes_bytesToNat]

/-- Decoded scalar result value and byte encoding shared by single-word and wide scalar results.
This is proof-only evidence. -/
private structure ScalarResultDecode {width : Width} (inp : ResultCodeInput width) (s : Scalar)
    (n : Nat) : Prop where
  /-- `inp.val` is `.scalar s n` -/
  valEq : inp.val = .scalar s n
  /-- `n` fits in `s` -/
  inRange : n < s.size width
  /-- `inp.bytes` is the little-endian encoding of `n` -/
  bytesEq : Memory.natBytes n (s.bytes width) = inp.bytes

/-- A scalar `ResultCodeReady` value decodes into `ScalarResultDecode`. -/
private theorem resultCode_scalar_val {width : Width} {inp : ResultCodeInput width} {s : Scalar}
    (enc : inp.ty.encode width inp.val = some inp.bytes) (hTy : inp.ty = .scalar s) :
    ∃ n, ScalarResultDecode inp s n := by
  rw [hTy] at enc
  cases hVal : inp.val <;> simp only [hVal, Ty.encode, reduceCtorEq] at enc
  split at enc <;> (try cases enc)
  next cond =>
    obtain ⟨rfl, lt⟩ := cond
    exact ⟨_, hVal, lt, Option.some.inj enc⟩

/-- A word-sized scalar result is masked to its width and copied into the destination. -/
private theorem resultCode_stored_word {width : Width} (inp : ResultCodeInput width)
    (ready : ResultCodeReady inp) (isWord : Ty.isWord width inp.ty = true) :
    ∃ fst',
      Reaches inp.invCtx.run.flat (.seq (maskOf width inp.ty inp.dsts) inp.code)
          inp.invCtx.flatState fst' ∧
        Stored (homeIn inp.invCtx.run inp.invCtx.scope) inp.invCtx.alloc inp.ty inp.val
          inp.invCtx.flatState fst' inp.dest := by
  obtain ⟨noRef, shape⟩ := ofTy_ok ready.cls
  have blen := (Layout.roundTrip width inp.ty inp.val inp.bytes ready.enc).1
  obtain ⟨s, hTy⟩ : ∃ s, inp.ty = .scalar s := by
    cases h : inp.ty <;> simp [h, Ty.isWord, Lower.Ty.holdsRef] at isWord noRef
    exact ⟨_, rfl⟩
  have small : s.bytes width ≤ width.bytes := by simpa [hTy, Ty.isWord] using isWord
  have hCount : inp.count = 1 := by
    rcases shape with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, gt, -⟩ | ⟨h, -⟩
    · simp at h
    · exact (ResultClass.words.inj h).1
    · exact absurd (by simpa [hTy, Ty.size, Ty.shape] using gt) (Nat.not_lt.2 small)
    · simp at h
  obtain ⟨n, dec⟩ := resultCode_scalar_val ready.enc hTy
  have w₀ :=
    ResultSlots.bytes_at (inp := inp) (idx := 0) (slot := inp.invCtx.alloc.nextSlot) ready.slots
      (by simp [ready.dstsEq, hCount])
  have rawMod :
    (inp.invCtx.flatState.frame.slots inp.invCtx.alloc.nextSlot).toNat % 2 ^ (8 * s.bytes width) =
      n := by
    have hNat := congrArg Layout.bytesToNat w₀
    rw [blen, hTy, ← dec.bytesEq] at hNat
    simpa [Layout.window, Ty.size, Ty.shape,
      show min width.bytes (s.bytes width) = s.bytes width by omega,
      List.take_of_length_le
          (show (Memory.natBytes n (s.bytes width)).length ≤ width.bytes by simpa using small),
      Layout.bytesToNat_natBytes,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le dec.inRange (Layout.scalar_size_le width s)),
      Nat.pow_mul] using hNat
  have hLow :
    copy width (.scalar s) (.word (.slot inp.invCtx.alloc.nextSlot)) inp.dest inp.mid =
      .ok (inp.code, inp.after) := by
    simpa [ready.dstsEq, hCount, hTy, List.range_one, resultCodeOf,
      show Ty.isWord width (.scalar s) = true by simpa [hTy] using isWord] using ready.lowered
  have hGrows : inp.invCtx.alloc.nextSlot + 1 ≤ inp.mid.nextSlot := by
    simpa [hCount] using ready.grows
  let maskedFst : Flat.State width.bits :=
    { inp.invCtx.flatState with
      frame :=
        inp.invCtx.flatState.frame.set inp.invCtx.alloc.nextSlot
          (BitVec.ofNat width.bits (s.word width n)) }
  obtain ⟨fst₂, reach, stored⟩ :=
    copy_stored_flat (ctx := inp.invCtx.run.flat) (alloc := inp.invCtx.alloc) (mid := inp.mid)
      (fst := maskedFst) (ty := .scalar s) (v := .scalar s n) (src :=
      .word (.slot inp.invCtx.alloc.nextSlot))
      { grows := by omega
        holds :=
          ⟨by simp [Ty.admits, dec.inRange], s.word width n, by simp [wordOf, small], by
            simp [maskedFst]⟩
        srcBelow := by simp [srcSlots, show inp.invCtx.alloc.nextSlot < inp.mid.nextSlot by omega]
        destBelow := fun k hk => Nat.lt_of_lt_of_le (ready.storeReady.dest.reads k hk) (by omega)
        fits := by simpa [hTy] using ready.storeReady.dest.fits
        room := fun a o hd pos => by
          simp only [maskedFst, Frame.set_slots,
            Nat.ne_of_lt (ready.storeReady.dest.reads a (by simp [hd, destReads])), ite_false]
          exact DestOk.room (by simpa [← hd, ← hTy] using ready.storeReady) pos
        pairApart := ⟨nofun, nofun, nofun⟩, memApart := nofun } hLow (by simp)
  rw [ready.dstsEq, hCount, hTy, dec.valEq]
  exact
    ⟨fst₂, Reaches.seq ⟨2, exec_canonOf_word ⟨_, 0, inp.invCtx.flatState⟩ s _ rawMod⟩ reach,
      Stored.prefix (OnlyFresh.set (Nat.le_refl _) _) ready.storeReady.dest.reads stored⟩

/-- A 64-bit scalar result on a 32-bit target is copied from its two result slots. -/
private theorem resultCode_stored_wide (inp : ResultCodeInput .w32) (ready : ResultCodeReady inp)
    (isWide : Lower.Ty.isWide .w32 inp.ty = true) :
    ∃ fst',
      Reaches inp.invCtx.run.flat (.seq (maskOf .w32 inp.ty inp.dsts) inp.code) inp.invCtx.flatState
          fst' ∧
        Stored (homeIn inp.invCtx.run inp.invCtx.scope) inp.invCtx.alloc inp.ty inp.val
          inp.invCtx.flatState fst' inp.dest := by
  obtain ⟨_, shape⟩ := ofTy_ok ready.cls
  have blen := (Layout.roundTrip .w32 inp.ty inp.val inp.bytes ready.enc).1
  obtain ⟨s, hTy⟩ : ∃ s, inp.ty = .scalar s := by
    cases h : inp.ty <;> simp [h, Lower.Ty.isWide] at isWide
    exact ⟨_, rfl⟩
  have wide : Width.w32.bytes < s.bytes .w32 := by simpa [hTy, Lower.Ty.isWide] using isWide
  obtain ⟨_, hs64⟩ := abi_width_w32_of_wide wide
  have sBytes : s.bytes .w32 = 8 := by rcases hs64 with rfl | rfl <;> rfl
  have hCount : inp.count = 2 := by
    rcases shape with ⟨h, -⟩ | ⟨-, -, le⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · simp at h
    · simp [hTy, Ty.size, Ty.shape, sBytes, show Width.w32.bytes = 4 from rfl] at le
    · exact (ResultClass.words.inj h).1
    · simp at h
  obtain ⟨n, dec⟩ := resultCode_scalar_val ready.enc hTy
  have w₀ :=
    ResultSlots.bytes_at (inp := inp) (idx := 0) (slot := inp.invCtx.alloc.nextSlot) ready.slots
      (by simp [ready.dstsEq, hCount, List.range_succ])
  have w₁ :=
    ResultSlots.bytes_at (inp := inp) (idx := 1) (slot := inp.invCtx.alloc.nextSlot + 1) ready.slots
      (by simp [ready.dstsEq, hCount, List.range_succ])
  rw [blen, hTy, ← dec.bytesEq] at w₀ w₁
  simp only [Ty.size, Ty.shape, sBytes, show Width.w32.bytes = 4 from rfl] at w₀ w₁
  obtain ⟨slot0, slot1⟩ :=
    wide_slots_of_natBytes (by rcases hs64 with rfl | rfl <;> exact dec.inRange) w₀ w₁
  have hLow :
    copy .w32 (.scalar s)
        (.wide (.slot inp.invCtx.alloc.nextSlot) (.slot (inp.invCtx.alloc.nextSlot + 1))) inp.dest
        inp.mid =
      .ok (inp.code, inp.after) := by
    simpa [ready.dstsEq, hCount, hTy, List.range_succ, resultCodeOf,
      show Lower.Ty.isWide .w32 (.scalar s) = true by simpa [hTy] using isWide] using ready.lowered
  have hGrows : inp.invCtx.alloc.nextSlot + 2 ≤ inp.mid.nextSlot := by
    simpa [hCount] using ready.grows
  obtain ⟨fst₂, reach, stored⟩ :=
    copy_stored_flat (ctx := inp.invCtx.run.flat) (alloc := inp.invCtx.alloc) (mid := inp.mid)
      (fst := inp.invCtx.flatState) (ty := .scalar s) (v := .scalar s n) (src :=
      .wide (.slot inp.invCtx.alloc.nextSlot) (.slot (inp.invCtx.alloc.nextSlot + 1)))
      { grows := by omega
        holds :=
          ⟨s, n, rfl, rfl, wide, by simp [Ty.admits, dec.inRange], by
            simp [slot0, show Width.w32.bits = 32 from rfl], by
            simp [slot1, show Width.w32.bits = 32 from rfl]⟩
        srcBelow := fun k hk => by
          simp only [srcSlots, operandSlots, List.mem_append, List.mem_singleton] at hk
          omega
        destBelow := fun k hk => Nat.lt_of_lt_of_le (ready.storeReady.dest.reads k hk) (by omega)
        fits := by simpa [hTy] using ready.storeReady.dest.fits
        room := fun a o hd pos => DestOk.room (by simpa [← hd, ← hTy] using ready.storeReady) pos
        pairApart :=
          ⟨nofun, fun _ _ _ h₁ h₂ h₃ => by
            cases h₁
            cases h₃
            have hlt :=
              (ready.storeReady.dest.below (inp.invCtx.alloc.nextSlot + 1)
                  (by simp [h₂, destSlots])).1
            omega, nofun⟩
        memApart := nofun } hLow (by simp)
  rw [ready.dstsEq, hCount, hTy, dec.valEq]
  exact ⟨fst₂, (Reaches.skip inp.invCtx.flatState).seq reach, stored⟩

/-- A type that is neither a single-word scalar nor a wide scalar is not a scalar, so `maskOf`
emits `.skip`. -/
private theorem maskOf_skip_nonScalar {width : Width} {ty : Ty} {dsts : List Nat}
    (hWord : Ty.isWord width ty = false) (hWide : Lower.Ty.isWide width ty = false) :
    maskOf width ty dsts = .skip := by
  have notScalar : ∀ s, ty ≠ .scalar s := by
    rintro s rfl
    by_cases h : s.bytes width ≤ width.bytes
    · simp [Ty.isWord, h] at hWord
    · simp [Lower.Ty.isWide] at hWide
      omega
  unfold maskOf
  split
  · exact absurd rfl (notScalar _)
  · rfl

/-- Shape constraints for an aggregate result targeting memory `.mem addr offset`. This is
proof-only evidence. -/
private structure MemResultCase {width : Width} (inp : ResultCodeInput width) (addr offset : Nat)
    (words lowBound highBound : Nat) : Prop where
  /-- type is not a single-word scalar -/
  notWord : Ty.isWord width inp.ty = false
  /-- type is not a wide scalar -/
  notWide : Lower.Ty.isWide width inp.ty = false
  /-- destination is memory at `addr + offset` -/
  destEq : inp.dest = .mem addr offset
  /-- word count matches `words` -/
  countEq : inp.count = words
  /-- byte size matches `inp.ty.size width` -/
  sizeEq : inp.size = inp.ty.size width
  /-- type size strictly exceeds `lowBound` -/
  sizeGt : lowBound < inp.ty.size width
  /-- type size is at most `highBound` -/
  sizeLe : inp.ty.size width ≤ highBound

/-- A one-word aggregate result targeting memory is written by `wordToBytes`. -/
private theorem resultCode_stored_mem_one {width : Width} (inp : ResultCodeInput width)
    (ready : ResultCodeReady inp) {a o : Nat} (memCase : MemResultCase inp a o 1 0 width.bytes) :
    ∃ fst',
      Reaches inp.invCtx.run.flat (.seq (maskOf width inp.ty inp.dsts) inp.code)
          inp.invCtx.flatState fst' ∧
        Stored (homeIn inp.invCtx.run inp.invCtx.scope) inp.invCtx.alloc inp.ty inp.val
          inp.invCtx.flatState fst' inp.dest := by
  have wb := width_bytes_eq width
  obtain ⟨noRef, _⟩ := ofTy_ok ready.cls
  have blen := (Layout.roundTrip width inp.ty inp.val inp.bytes ready.enc).1
  have maskSkip := maskOf_skip_nonScalar (dsts := inp.dsts) memCase.notWord memCase.notWide
  have destMem :
    StoreReady inp.invCtx.run inp.invCtx.scope inp.invCtx.alloc inp.invCtx.state
      inp.invCtx.flatState inp.ty (.mem a o) := by
    rw [← memCase.destEq]
    exact ready.storeReady
  obtain ⟨fits, writable⟩ := DestOk.room destMem memCase.sizeGt
  have at_ := effectiveAddr_of_fits memCase.sizeGt fits
  have aBelow : a < inp.invCtx.alloc.nextSlot :=
    ready.storeReady.dest.reads a (by simp [memCase.destEq, destReads])
  have hGrows : inp.invCtx.alloc.nextSlot + 1 ≤ inp.mid.nextSlot := by
    simpa [memCase.countEq] using ready.grows
  have hLow := ready.lowered
  rw [ready.dstsEq, memCase.countEq, memCase.sizeEq, memCase.destEq] at hLow
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, resultCodeOf,
    memCase.notWord, Bool.false_eq_true, ↓reduceIte] at hLow
  obtain ⟨fst', reach, fresh⟩ :=
    wordToBytes_reaches
      ⟨inp.invCtx.run.flat, inp.mid, inp.after, inp.ty.size width, a, o,
        .slot inp.invCtx.alloc.nextSlot, inp.code, inp.invCtx.flatState⟩
      (by simpa [wb] using hLow)
      { bits := width.valid, small := by simpa [wb] using memCase.sizeLe
        wordBelow := fun _ h => by
          cases h
          show inp.invCtx.alloc.nextSlot < inp.mid.nextSlot
          omega
        dstBelow := show a < inp.mid.nextSlot by omega, fits, writable }
  have word₁ :=
    ResultSlots.bytes_at (inp := inp) (idx := 0) (slot := inp.invCtx.alloc.nextSlot) ready.slots
      (by simp [ready.dstsEq, memCase.countEq])
  rw [blen] at word₁
  have hSizeLe := memCase.sizeLe
  have wordEq :
    Memory.natBytes (inp.invCtx.flatState.frame.slots inp.invCtx.alloc.nextSlot).toNat
        (inp.ty.size width) =
      inp.bytes := by
    simpa [Layout.window, show min width.bytes (inp.ty.size width) = inp.ty.size width by omega,
      List.take_of_length_le (show inp.bytes.length ≤ width.bytes by omega)] using word₁
  rw [maskSkip, memCase.destEq]
  refine
    ⟨fst', (Reaches.skip inp.invCtx.flatState).seq reach, inp.bytes, by
      rw [Ty.encodeIn_eq width _ _ noRef]
      exact ready.enc, ?_⟩
  rw [at_, ← wordEq]
  exact fresh.mono (show inp.invCtx.alloc.nextSlot ≤ inp.mid.nextSlot by omega)

/-- Two adjacent word-sized windows cover a byte list of length at most `2 * w`. -/
private theorem window_two_append {w : Nat} {bs : List UInt8} (hLe : bs.length ≤ 2 * w) :
    Layout.window bs (w * 0) w ++ Layout.window bs (w * 1) w = bs := by
  simp only [Layout.window, Nat.mul_zero, List.drop_zero, Nat.mul_one]
  rw [List.take_of_length_le (l := bs.drop w)
      (by
        simp only [List.length_drop]
        omega),
    List.take_append_drop]

/-- A two-word aggregate result targeting memory is written by two sequential `wordToBytes`
calls composed via `wordToBytes_write_two`. -/
private theorem resultCode_stored_mem_two {width : Width} (inp : ResultCodeInput width)
    (ready : ResultCodeReady inp) {a o : Nat}
    (memCase : MemResultCase inp a o 2 width.bytes (2 * width.bytes)) :
    ∃ fst',
      Reaches inp.invCtx.run.flat (.seq (maskOf width inp.ty inp.dsts) inp.code)
          inp.invCtx.flatState fst' ∧
        Stored (homeIn inp.invCtx.run inp.invCtx.scope) inp.invCtx.alloc inp.ty inp.val
          inp.invCtx.flatState fst' inp.dest := by
  obtain ⟨noRef, _⟩ := ofTy_ok ready.cls
  have blen := (Layout.roundTrip width inp.ty inp.val inp.bytes ready.enc).1
  have maskSkip := maskOf_skip_nonScalar (dsts := inp.dsts) memCase.notWord memCase.notWide
  have hGt := memCase.sizeGt
  have hLe := memCase.sizeLe
  have wbPos : 0 < width.bytes := by rcases width.valid with h | h <;> simp [Width.bytes, h]
  have destMem :
    StoreReady inp.invCtx.run inp.invCtx.scope inp.invCtx.alloc inp.invCtx.state
      inp.invCtx.flatState inp.ty (.mem a o) := by
    rw [← memCase.destEq]
    exact ready.storeReady
  obtain ⟨fits, writable⟩ := DestOk.room destMem (by omega)
  have at_ := effectiveAddr_of_fits (by omega) fits
  have aBelow : a < inp.invCtx.alloc.nextSlot :=
    ready.storeReady.dest.reads a (by simp [memCase.destEq, destReads])
  have hGrows : inp.invCtx.alloc.nextSlot + 2 ≤ inp.mid.nextSlot := by
    simpa [memCase.countEq] using ready.grows
  have w₀ :=
    ResultSlots.bytes_at (inp := inp) (idx := 0) (slot := inp.invCtx.alloc.nextSlot) ready.slots
      (by simp [ready.dstsEq, memCase.countEq, List.range_succ])
  have w₁ :=
    ResultSlots.bytes_at (inp := inp) (idx := 1) (slot := inp.invCtx.alloc.nextSlot + 1) ready.slots
      (by simp [ready.dstsEq, memCase.countEq, List.range_succ])
  rw [blen, show min width.bytes (inp.ty.size width - width.bytes * 0) = width.bytes by omega] at w₀
  rw [blen,
    show min width.bytes (inp.ty.size width - width.bytes * 1) = inp.ty.size width - width.bytes by
      omega] at w₁
  have hLow := ready.lowered
  rw [ready.dstsEq, memCase.countEq, memCase.sizeEq, memCase.destEq] at hLow
  simp only [List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append,
    List.cons_append, Nat.add_zero, resultCodeOf, memCase.notWide, Bool.false_eq_true,
    ↓reduceIte] at hLow
  obtain ⟨lowCode, a₁, hLowStep⟩ := simBind_ok hLow
  obtain ⟨highCode, a₂, hHighStep⟩ := simBind_ok hLowStep.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hHighStep.2
  obtain ⟨fst₂, reach, fresh⟩ :=
    wordToBytes_write_two
      ⟨inp.invCtx.run.flat, inp.invCtx.flatState, inp.mid, a₁, inp.after, a, o,
        inp.invCtx.alloc.nextSlot, inp.invCtx.alloc.nextSlot + 1, inp.ty.size width - width.bytes,
        lowCode, highCode⟩
      ⟨show inp.ty.size width - width.bytes ≤ width.bytes by omega, hLowStep.1, hHighStep.1,
        show a < inp.mid.nextSlot by omega,
        show inp.invCtx.alloc.nextSlot < inp.mid.nextSlot by omega,
        show inp.invCtx.alloc.nextSlot + 1 < inp.mid.nextSlot by omega,
        show
          (inp.invCtx.flatState.frame.slots a).toNat + o +
              (width.bytes + (inp.ty.size width - width.bytes)) ≤
            2 ^ width.bits
          by omega,
        by
        simpa [show width.bytes + (inp.ty.size width - width.bytes) = inp.ty.size width by
              omega] using
          writable⟩
  rw [maskSkip, ← codeEq, memCase.destEq]
  refine
    ⟨fst₂, (Reaches.skip inp.invCtx.flatState).seq reach, inp.bytes, by
      simpa [Ty.encodeIn_eq width _ _ noRef] using ready.enc, ?_⟩
  rw [w₀, w₁, window_two_append (by omega), ← at_] at fresh
  exact fresh.mono (show inp.invCtx.alloc.nextSlot ≤ inp.mid.nextSlot by omega)

/-- A discarded non-scalar one- or two-word call result emits `.skip` and leaves state intact. -/
private theorem resultCode_stored_none {width : Width} {inp : ResultCodeInput width}
    (ready : ResultCodeReady inp) (notWord : Ty.isWord width inp.ty = false)
    (notWide : Lower.Ty.isWide width inp.ty = false) (destEq : inp.dest = .none) :
    ∃ fst',
      Reaches inp.invCtx.run.flat (.seq (maskOf width inp.ty inp.dsts) inp.code)
          inp.invCtx.flatState fst' ∧
        Stored (homeIn inp.invCtx.run inp.invCtx.scope) inp.invCtx.alloc inp.ty inp.val
          inp.invCtx.flatState fst' inp.dest := by
  obtain ⟨_, shape⟩ := ofTy_ok ready.cls
  have maskSkip := maskOf_skip_nonScalar (dsts := inp.dsts) notWord notWide
  have hLow := ready.lowered
  rw [ready.dstsEq, destEq] at hLow
  rw [maskSkip, destEq]
  rcases shape with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;>
    simp only [ResultClass.words.injEq, reduceCtorEq] at h <;>
    obtain ⟨hC, hS⟩ := h <;>
    simp [hC, hS, resultCodeOf, notWord, notWide, List.range_succ] at hLow <;>
    obtain ⟨hCode, -⟩ := M.pure_ok.1 hLow
  all_goals
    refine ⟨inp.invCtx.flatState, ?_, OnlyFresh.refl _ _⟩
    rw [← hCode]
    exact (Reaches.skip inp.invCtx.flatState).seq (Reaches.skip inp.invCtx.flatState)

/-- The code after a call that puts a result of one or two words at the destination, masking a
narrow scalar first, stores the result there. -/
public theorem resultCode_stored {width : Width} (inp : ResultCodeInput width)
    (ready : ResultCodeReady inp) :
    ∃ fst',
      Reaches inp.invCtx.run.flat (.seq (maskOf width inp.ty inp.dsts) inp.code)
          inp.invCtx.flatState fst' ∧
        Stored (homeIn inp.invCtx.run inp.invCtx.scope) inp.invCtx.alloc inp.ty inp.val
          inp.invCtx.flatState fst' inp.dest := by
  by_cases isWord : Ty.isWord width inp.ty = true
  · exact resultCode_stored_word inp ready isWord
  · by_cases isWide : Lower.Ty.isWide width inp.ty = true
    · cases hTy : inp.ty <;> simp [hTy, Lower.Ty.isWide] at isWide
      rename_i s
      obtain ⟨hw32, _⟩ := abi_width_w32_of_wide (s := s) isWide
      subst hw32
      rw [← hTy]
      exact resultCode_stored_wide inp ready (by simp [hTy, Lower.Ty.isWide, isWide])
    · have isWordF : Ty.isWord width inp.ty = false := Bool.eq_false_iff.2 isWord
      have isWideF : Lower.Ty.isWide width inp.ty = false := Bool.eq_false_iff.2 isWide
      obtain ⟨noRef, shape⟩ := ofTy_ok ready.cls
      have fits := ready.storeReady.dest.fits
      have notScalar : ∀ s, inp.ty ≠ .scalar s := by
        rintro s hEq
        by_cases h : s.bytes width ≤ width.bytes
        · exact isWord (by simpa [hEq, Ty.isWord] using h)
        · exact
            isWide
              (by
                simp [hEq, Lower.Ty.isWide]
                omega)
      cases hDest : inp.dest with
      | slot n =>
        rw [hDest] at fits
        obtain ⟨_, hSc⟩ := destFits_slot fits noRef
        exact absurd hSc (notScalar _)
      | pair n =>
        rw [hDest] at fits
        exact absurd (destFits_pair fits noRef) isWide
      | wide _ _ =>
        rw [hDest] at fits
        simp only [destFits] at fits
        exact absurd fits isWide
      | none =>
        rw [← hDest]
        exact resultCode_stored_none ready isWordF isWideF hDest
      | mem a o =>
        rw [← hDest]
        rcases shape with ⟨h, -⟩ | ⟨h, pos, le⟩ | ⟨h, gt, le⟩ | ⟨h, -⟩ <;>
          simp only [ResultClass.words.injEq, reduceCtorEq] at h <;>
          obtain ⟨hC, hS⟩ := h
        · exact resultCode_stored_mem_one inp ready ⟨isWordF, isWideF, hDest, hC, hS, pos, le⟩
        · exact resultCode_stored_mem_two inp ready ⟨isWordF, isWideF, hDest, hC, hS, gt, le⟩

end Millipede.Lower.Sim
