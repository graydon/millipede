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

/-- Specification that each result slot `k` holds the `k`-th word-sized chunk of the call
result's encoded bytes, allowing arbitrary upper bytes for C calls. -/
@[expose]
public def ResultSlots {w : Nat} (fst : Flat.State w) (dsts : List Nat) (bytes : List UInt8) :
    Prop :=
  ∀ k d,
    dsts[k]? = some d →
      (fst.frame.slots d).toNat % 2 ^ (8 * min (w / 8) (bytes.length - (w / 8) * k)) =
        Layout.bytesToNat (Layout.window bytes ((w / 8) * k) (w / 8))

/-- The bytes of result word `idx` are the `idx`-th word-sized chunk of the result's bytes. -/
private theorem ResultSlots.bytes {w : Nat} {fst : Flat.State w} {dsts : List Nat}
    {bytes : List UInt8} (h : ResultSlots fst dsts bytes) :
    ∀ {idx slot : Nat},
      dsts[idx]? = some slot →
        Memory.natBytes (fst.frame.slots slot).toNat (min (w / 8) (bytes.length - (w / 8) * idx)) =
          Layout.window bytes ((w / 8) * idx) (w / 8) := by
  intro idx slot hd
  rw [← natBytes_mod_pow,
    show
      (256 : Nat) ^ min (w / 8) (bytes.length - (w / 8) * idx) =
        2 ^ (8 * min (w / 8) (bytes.length - (w / 8) * idx))
      by rw [Nat.pow_mul],
    h idx slot hd]
  have len :
    (Layout.window bytes ((w / 8) * idx) (w / 8)).length =
      min (w / 8) (bytes.length - (w / 8) * idx) := by
    simp [Layout.window]
  rw [← len, natBytes_bytesToNat]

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

/-- A word-sized scalar `ResultCodeReady` witness unpacks its scalar, value, and raw slot bits. -/
private theorem resultCode_unpack_word {width : Width} (inp : ResultCodeInput width)
    (ready : ResultCodeReady inp) (isWord : Ty.isWord width inp.ty = true) :
    ∃ s n,
      (inp.ty = .scalar s ∧ inp.val = .scalar s n ∧ inp.count = 1) ∧
        (s.bytes width ≤ width.bytes ∧
          n < s.size width ∧
          (inp.invCtx.flatState.frame.slots inp.invCtx.alloc.nextSlot).toNat %
              2 ^ (8 * s.bytes width) =
            n) := by
  have wb : width.bits / 8 = width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  obtain ⟨noRef, shape⟩ := ofTy_ok ready.cls
  have blen := (Layout.roundTrip width inp.ty inp.val inp.bytes ready.enc).1
  have hCount : inp.count = 1 := by
    rcases shape with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, gt, -⟩ | ⟨h, -⟩
    · simp at h
    · exact (ResultClass.words.inj h).1
    · exfalso
      cases hTy : inp.ty <;> simp [hTy, Ty.isWord, Lower.Ty.holdsRef] at isWord noRef
      simp [hTy, Ty.size, Ty.shape] at gt
      omega
    · simp at h
  obtain ⟨s, hTy⟩ : ∃ s, inp.ty = .scalar s := by
    cases hTy : inp.ty <;>
      simp only [hTy, Ty.isWord, Lower.Ty.holdsRef, Bool.false_eq_true,
        Bool.true_eq_false] at isWord noRef
    exact ⟨_, rfl⟩
  have small : s.bytes width ≤ width.bytes := by
    rw [hTy] at isWord
    simpa [Ty.isWord] using isWord
  have w₀ :
    Memory.natBytes (inp.invCtx.flatState.frame.slots inp.invCtx.alloc.nextSlot).toNat
        (s.bytes width) =
      inp.bytes := by
    have hb :=
      ready.slots.bytes (idx := 0) (slot := inp.invCtx.alloc.nextSlot)
        (by
          rw [ready.dstsEq, hCount]
          simp)
    rw [wb, blen, hTy] at hb
    simpa [Layout.window, Ty.size, Ty.shape,
      show min width.bytes (s.bytes width) = s.bytes width by omega,
      List.take_of_length_le
          (show inp.bytes.length ≤ width.bytes
            by
            rw [blen, hTy, Ty.size, Ty.shape]
            exact small)] using
      hb
  have hEnc := ready.enc
  rw [hTy] at hEnc
  cases hVal : inp.val <;> simp only [hVal, Ty.encode, reduceCtorEq] at hEnc
  split at hEnc <;> (try cases hEnc)
  next cond =>
    rename_i sc n
    obtain ⟨rfl, lt⟩ := cond
    have hBytesEq : Memory.natBytes n (s.bytes width) = inp.bytes := Option.some.inj hEnc
    have nLt : n < 256 ^ s.bytes width := Nat.lt_of_lt_of_le lt (Layout.scalar_size_le width s)
    have rawMod :
      (inp.invCtx.flatState.frame.slots inp.invCtx.alloc.nextSlot).toNat % 2 ^ (8 * s.bytes width) =
        n := by
      have hNat := congrArg Layout.bytesToNat w₀
      rw [← hBytesEq] at hNat
      simpa [Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt nLt, Nat.pow_mul] using hNat
    exact ⟨s, n, ⟨hTy, rfl, hCount⟩, small, lt, rawMod⟩

/-- A word-sized scalar result is masked to its width and copied into the destination. -/
private theorem resultCode_stored_word {width : Width} (inp : ResultCodeInput width)
    (ready : ResultCodeReady inp) (isWord : Ty.isWord width inp.ty = true) :
    ∃ fst',
      Reaches inp.invCtx.run.flat (.seq (maskOf width inp.ty inp.dsts) inp.code)
          inp.invCtx.flatState fst' ∧
        Stored (homeIn inp.invCtx.run inp.invCtx.scope) inp.invCtx.alloc inp.ty inp.val
          inp.invCtx.flatState fst' inp.dest := by
  obtain ⟨s, n, hUnpack⟩ := resultCode_unpack_word inp ready isWord
  obtain ⟨hHead, hBounds⟩ := hUnpack
  obtain ⟨hTy, hVal, hCount⟩ := hHead
  obtain ⟨hSmall, hNLt, hRawMod⟩ := hBounds
  have hLow := ready.lowered
  rw [ready.dstsEq, hCount, hTy] at hLow
  have isWordS : Ty.isWord width (.scalar s) = true := by
    rw [← hTy]
    exact isWord
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, resultCodeOf, isWordS,
    ↓reduceIte] at hLow
  have destBelow := ready.storeReady.dest.reads
  have fits := ready.storeReady.dest.fits
  rw [hTy] at fits
  have hGrows := ready.grows
  rw [hCount] at hGrows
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
          ⟨by simp [Ty.admits, hNLt], s.word width n, by simp [wordOf, hSmall], by simp [maskedFst]⟩
        srcBelow := by
          simp only [srcSlots, List.mem_singleton, forall_eq]
          omega
        destBelow := fun k hk => Nat.lt_of_lt_of_le (destBelow k hk) (by omega), fits
        room := fun a o hd pos => by
          have hNe : a ≠ inp.invCtx.alloc.nextSlot := by
            have :=
              destBelow a
                (by
                  rw [hd]
                  simp [destReads])
            omega
          simp only [maskedFst, Frame.set_slots, hNe, ite_false]
          have sReady :
            StoreReady inp.invCtx.run inp.invCtx.scope inp.invCtx.alloc inp.invCtx.state
              inp.invCtx.flatState (.scalar s) (.mem a o) := by
            rw [← hd, ← hTy]
            exact ready.storeReady
          exact DestOk.room sReady pos
        pairApart := ⟨nofun, nofun, nofun⟩, memApart := nofun } hLow (by simp)
  rw [ready.dstsEq, hCount, hTy, hVal]
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero]
  exact
    ⟨fst₂, Reaches.seq ⟨2, exec_canonOf_word ⟨_, 0, inp.invCtx.flatState⟩ s _ hRawMod⟩ reach,
      Stored.prefix (OnlyFresh.set (Nat.le_refl _) _) destBelow stored⟩

/-- The low and high 32-bit chunks of `Memory.natBytes n 8` recover `n % 2 ^ 32` and `n / 2 ^ 32`
in the corresponding result slots. -/
private theorem wide_slots_of_natBytes {v0 v1 : BitVec Width.w32.bits} {n : Nat}
    (nLt64 : n < 2 ^ 64) (w0 : Memory.natBytes v0.toNat 4 = Layout.window (Memory.natBytes n 8) 0 4)
    (w1 : Memory.natBytes v1.toNat 4 = Layout.window (Memory.natBytes n 8) 4 4) :
    v0 = BitVec.ofNat Width.w32.bits (n % 2 ^ 32) ∧
      v1 = BitVec.ofNat Width.w32.bits (n / 2 ^ 32) := by
  have hcut :
    Memory.natBytes n 8 = Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 := by
    rw [natBytes_mod 32 (.inl rfl) n 4 (Nat.le_refl 4), show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ←
      natBytes_add n 4 4]
  constructor
  · have hlo := congrArg Layout.bytesToNat w0
    rw [hcut, Layout.window] at hlo
    apply BitVec.eq_of_toNat_eq
    have hlt : v0.toNat < 2 ^ 32 := v0.isLt
    simpa [List.take_left', Memory.natBytes_length, Layout.bytesToNat_natBytes,
      show (256 : Nat) ^ 4 = 2 ^ 32 by decide, show Width.w32.bits = 32 from rfl,
      Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 by omega)] using hlo
  · have hhi := congrArg Layout.bytesToNat w1
    rw [hcut, Layout.window] at hhi
    apply BitVec.eq_of_toNat_eq
    have hlt : v1.toNat < 2 ^ 32 := v1.isLt
    simpa [List.drop_left', List.take_of_length_le, Memory.natBytes_length,
      Layout.bytesToNat_natBytes, show (256 : Nat) ^ 4 = 2 ^ 32 by decide,
      show Width.w32.bits = 32 from rfl, Nat.mod_eq_of_lt hlt,
      Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)] using hhi

/-- A 64-bit scalar `ResultCodeReady` witness on a 32-bit target unpacks its scalar, value, and
two 32-bit result slots. -/
private theorem resultCode_unpack_wide (inp : ResultCodeInput .w32) (ready : ResultCodeReady inp)
    (isWide : Lower.Ty.isWide .w32 inp.ty = true) :
    ∃ s n,
      (inp.ty = .scalar s ∧ inp.val = .scalar s n ∧ inp.count = 2) ∧
        (Width.w32.bytes < s.bytes .w32 ∧
          n < s.size .w32 ∧
          inp.invCtx.flatState.frame.slots inp.invCtx.alloc.nextSlot =
            BitVec.ofNat Width.w32.bits (n % 2 ^ 32) ∧
          inp.invCtx.flatState.frame.slots (inp.invCtx.alloc.nextSlot + 1) =
            BitVec.ofNat Width.w32.bits (n / 2 ^ 32)) := by
  obtain ⟨_, shape⟩ := ofTy_ok ready.cls
  have blen := (Layout.roundTrip .w32 inp.ty inp.val inp.bytes ready.enc).1
  obtain ⟨s, hTy⟩ : ∃ s, inp.ty = .scalar s := by
    cases hTy : inp.ty <;> simp [hTy, Lower.Ty.isWide] at isWide
    exact ⟨_, rfl⟩
  have wide : Width.w32.bytes < s.bytes .w32 := by
    rw [hTy] at isWide
    simpa [Lower.Ty.isWide] using isWide
  have sBytes : s.bytes .w32 = 8 := by
    cases s <;> simp [Scalar.bytes, Width.bytes, Width.w32] at wide ⊢
  have hShape : inp.count = 2 ∧ inp.size = 8 := by
    rcases shape with ⟨h, -⟩ | ⟨h, -, le⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · simp at h
    · rw [hTy, Ty.size, Ty.shape, sBytes] at le
      simp [Width.bytes, Width.w32] at le
    · simp [hTy, Ty.size, Ty.shape, sBytes] at h
      exact h
    · simp at h
  have w₀ :=
    ready.slots.bytes (idx := 0) (slot := inp.invCtx.alloc.nextSlot)
      (by
        rw [ready.dstsEq, hShape.1]
        simp [List.range_succ])
  have w₁ :=
    ready.slots.bytes (idx := 1) (slot := inp.invCtx.alloc.nextSlot + 1)
      (by
        rw [ready.dstsEq, hShape.1]
        simp [List.range_succ])
  rw [blen, hTy] at w₀ w₁
  simp only [Ty.size, Ty.shape, sBytes, show Width.w32.bits / 8 = 4 from rfl, Nat.mul_zero,
    Nat.sub_zero, Nat.mul_one] at w₀ w₁
  have hEnc := ready.enc
  rw [hTy] at hEnc
  cases hVal : inp.val <;> simp only [hVal, Ty.encode, reduceCtorEq] at hEnc
  split at hEnc <;> (try cases hEnc)
  next cond =>
    rename_i sc n
    obtain ⟨rfl, lt⟩ := cond
    have hBytesEq : Memory.natBytes n (s.bytes .w32) = inp.bytes := Option.some.inj hEnc
    rw [← hBytesEq, sBytes] at w₀ w₁
    have nLt64 : n < 2 ^ 64 := by
      cases s <;> simp [Scalar.bytes, Scalar.size, Width.bytes, Width.w32] at wide lt ⊢ <;> omega
    obtain ⟨slot0, slot1⟩ := wide_slots_of_natBytes nLt64 w₀ w₁
    exact ⟨s, n, ⟨hTy, rfl, hShape.1⟩, wide, lt, slot0, slot1⟩

/-- A 64-bit scalar result on a 32-bit target is copied from its two result slots. -/
private theorem resultCode_stored_wide (inp : ResultCodeInput .w32) (ready : ResultCodeReady inp)
    (isWide : Lower.Ty.isWide .w32 inp.ty = true) :
    ∃ fst',
      Reaches inp.invCtx.run.flat (.seq (maskOf .w32 inp.ty inp.dsts) inp.code) inp.invCtx.flatState
          fst' ∧
        Stored (homeIn inp.invCtx.run inp.invCtx.scope) inp.invCtx.alloc inp.ty inp.val
          inp.invCtx.flatState fst' inp.dest := by
  obtain ⟨s, n, hUnpack⟩ := resultCode_unpack_wide inp ready isWide
  obtain ⟨hHead, hRest⟩ := hUnpack
  obtain ⟨hTy, hVal, hCount⟩ := hHead
  obtain ⟨hWide, hNLt, hSlots⟩ := hRest
  have hLow := ready.lowered
  rw [ready.dstsEq, hCount, hTy] at hLow
  have isWideS : Lower.Ty.isWide .w32 (.scalar s) = true := by
    rw [← hTy]
    exact isWide
  simp only [show
        (List.range 2).map (inp.invCtx.alloc.nextSlot + ·) =
          [inp.invCtx.alloc.nextSlot, inp.invCtx.alloc.nextSlot + 1]
        by simp [List.range_succ],
    resultCodeOf, isWideS, ↓reduceIte] at hLow
  have hGrows := ready.grows
  rw [hCount] at hGrows
  have destBelow := ready.storeReady.dest.reads
  have fits := ready.storeReady.dest.fits
  rw [hTy] at fits
  obtain ⟨fst₂, reach, stored⟩ :=
    copy_stored_flat (ctx := inp.invCtx.run.flat) (alloc := inp.invCtx.alloc) (mid := inp.mid)
      (fst := inp.invCtx.flatState) (ty := .scalar s) (v := .scalar s n) (src :=
      .wide (.slot inp.invCtx.alloc.nextSlot) (.slot (inp.invCtx.alloc.nextSlot + 1)))
      { grows := by omega
        holds :=
          ⟨s, n, rfl, rfl, hWide, by simp [Ty.admits, hNLt], by
            simp [hSlots.1, show Width.w32.bits = 32 from rfl], by
            simp [hSlots.2, show Width.w32.bits = 32 from rfl]⟩
        srcBelow := fun k hk => by
          simp only [srcSlots, operandSlots, List.mem_append, List.mem_singleton] at hk
          omega
        destBelow := fun k hk => Nat.lt_of_lt_of_le (destBelow k hk) (by omega), fits
        room := fun a o hd pos => by
          have sReady :
            StoreReady inp.invCtx.run inp.invCtx.scope inp.invCtx.alloc inp.invCtx.state
              inp.invCtx.flatState (.scalar s) (.mem a o) := by
            rw [← hd, ← hTy]
            exact ready.storeReady
          exact DestOk.room sReady pos
        pairApart :=
          ⟨nofun, fun lo hi g h₁ h₂ h₃ => by
            cases h₁
            cases h₃
            have hlt :=
              (ready.storeReady.dest.below (inp.invCtx.alloc.nextSlot + 1)
                  (by
                    rw [h₂]
                    simp [destSlots])).1
            omega, nofun⟩
        memApart := nofun } hLow (by simp)
  rw [ready.dstsEq, hCount, hTy, hVal]
  simp only [maskOf, List.range_succ, List.range_zero, List.map_nil, List.map_cons, List.nil_append,
    List.cons_append]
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

/-- Runs one `wordToBytes` chunk from a slot into memory at `(a, off)`. -/
private theorem wordToBytes_chunk {width : Width} {ctx : Flat.Ctx width.bits}
    {alloc after : Alloc} :
    ∀ {fst : Flat.State width.bits} {sz a off slot : Nat} {code : Flat.Stmt},
      wordToBytes width.bytes sz (.slot slot) a off alloc = .ok (code, after) →
        sz ≤ width.bytes →
        slot < alloc.nextSlot →
        a < alloc.nextSlot →
        (fst.frame.slots a).toNat + off + sz ≤ 2 ^ width.bits →
        fst.mem.writable ((fst.frame.slots a).toNat + off) sz = true →
        ∃ fst',
          Reaches ctx code fst fst' ∧
            OnlyFresh alloc
              { fst with
                mem :=
                  fst.mem.writeBytes ((fst.frame.slots a).toNat + off)
                    (Memory.natBytes (fst.frame.slots slot).toNat sz) }
              fst' := by
  intro fst sz a off slot code lowered small slotBelow aBelow fits writable
  have wb : width.bits / 8 = width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  exact
    wordToBytes_reaches ⟨ctx, alloc, after, sz, a, off, .slot slot, code, fst⟩
      (by simpa [wb] using lowered)
      { bits := width.valid, small := by simpa [wb] using small
        wordBelow := fun _ h => by
          cases h
          exact slotBelow
        dstBelow := aBelow, fits, writable }

/-- A one-word aggregate result targeting memory is written by `wordToBytes`. -/
private theorem resultCode_stored_mem_one {width : Width} (inp : ResultCodeInput width)
    (ready : ResultCodeReady inp) :
    ∀ {a o : Nat},
      Ty.isWord width inp.ty = false →
        Lower.Ty.isWide width inp.ty = false →
        inp.dest = .mem a o →
        inp.count = 1 →
        inp.size = inp.ty.size width →
        0 < inp.ty.size width →
        inp.ty.size width ≤ width.bytes →
        ∃ fst',
          Reaches inp.invCtx.run.flat (.seq (maskOf width inp.ty inp.dsts) inp.code)
              inp.invCtx.flatState fst' ∧
            Stored (homeIn inp.invCtx.run inp.invCtx.scope) inp.invCtx.alloc inp.ty inp.val
              inp.invCtx.flatState fst' inp.dest := by
  intro a o notWord notWide destEq countEq sizeEq sizeGt sizeLe
  have wb : width.bits / 8 = width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  obtain ⟨noRef, _⟩ := ofTy_ok ready.cls
  have blen := (Layout.roundTrip width inp.ty inp.val inp.bytes ready.enc).1
  have destMem := ready.storeReady
  rw [destEq] at destMem
  obtain ⟨fits, writable⟩ := DestOk.room destMem sizeGt
  have aBelow : a < inp.invCtx.alloc.nextSlot :=
    ready.storeReady.dest.reads a (by simp [destEq, destReads])
  have hGrows : inp.invCtx.alloc.nextSlot + 1 ≤ inp.mid.nextSlot := by
    simpa [countEq] using ready.grows
  have hLow := ready.lowered
  rw [ready.dstsEq, countEq, sizeEq, destEq] at hLow
  simp only [List.range_one, List.map_cons, List.map_nil, Nat.add_zero, resultCodeOf, notWord,
    Bool.false_eq_true, ↓reduceIte] at hLow
  obtain ⟨fst', reach, fresh⟩ := wordToBytes_chunk hLow sizeLe (by omega) (by omega) fits writable
  have word₁ :
    Memory.natBytes (inp.invCtx.flatState.frame.slots inp.invCtx.alloc.nextSlot).toNat
        (inp.ty.size width) =
      inp.bytes := by
    have hb :=
      ready.slots.bytes (idx := 0) (slot := inp.invCtx.alloc.nextSlot)
        (by
          rw [ready.dstsEq, countEq]
          simp)
    rw [wb, blen] at hb
    simpa [Layout.window, show min width.bytes (inp.ty.size width) = inp.ty.size width by omega,
      List.take_of_length_le (show inp.bytes.length ≤ width.bytes by omega)] using hb
  rw [maskOf_skip_nonScalar (dsts := inp.dsts) notWord notWide, destEq]
  refine
    ⟨fst', (Reaches.skip inp.invCtx.flatState).seq reach, inp.bytes, by
      rw [Ty.encodeIn_eq width _ _ noRef]
      exact ready.enc, ?_⟩
  rw [effectiveAddr_of_fits sizeGt fits, ← word₁]
  exact fresh.mono (by omega)

/-- Two sequential `wordToBytes` chunks write the concatenation of their window slices. -/
private theorem writeBytes_two_windows {mem : Memory} {addr wBytes : Nat} {bytes : List UInt8}
    (hLow : wBytes < bytes.length) (hHigh : bytes.length ≤ 2 * wBytes) :
    (mem.writeBytes addr (Layout.window bytes (wBytes * 0) wBytes)).writeBytes (addr + wBytes)
        (Layout.window bytes (wBytes * 1) wBytes) =
      mem.writeBytes addr bytes := by
  have split :
    bytes = Layout.window bytes (wBytes * 0) wBytes ++ Layout.window bytes (wBytes * 1) wBytes := by
    simp only [Layout.window, Nat.mul_zero, List.drop_zero, Nat.mul_one]
    rw [List.take_of_length_le (l := bytes.drop wBytes)
        (by
          simp
          omega),
      List.take_append_drop]
  have len₀ : (Layout.window bytes (wBytes * 0) wBytes).length = wBytes := by
    simp only [Layout.window, List.length_take, List.length_drop, Nat.mul_zero, Nat.sub_zero]
    omega
  have h :=
    writeBytes_append mem addr (Layout.window bytes (wBytes * 0) wBytes)
      (Layout.window bytes (wBytes * 1) wBytes)
  rw [len₀, ← split] at h
  exact h

/-- Reads the `idx`-th result slot's little-endian bytes as the `idx`-th word window of
`inp.bytes`. -/
private theorem resultCode_slot_window {width : Width} {inp : ResultCodeInput width}
    (ready : ResultCodeReady inp) {idx n : Nat} :
    idx < inp.count →
      min width.bytes (inp.ty.size width - width.bytes * idx) = n →
      Memory.natBytes (inp.invCtx.flatState.frame.slots (inp.invCtx.alloc.nextSlot + idx)).toNat n =
        Layout.window inp.bytes (width.bytes * idx) width.bytes := by
  intro hLt hMin
  have wb : width.bits / 8 = width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  have blen := (Layout.roundTrip width inp.ty inp.val inp.bytes ready.enc).1
  simpa [wb, blen, hMin] using
    ready.slots.bytes (idx := idx) (slot := inp.invCtx.alloc.nextSlot + idx)
      (by simp [ready.dstsEq, hLt])

/-- A two-word aggregate result targeting memory is written by two sequential `wordToBytes`
calls. -/
private theorem resultCode_stored_mem_two {width : Width} (inp : ResultCodeInput width)
    (ready : ResultCodeReady inp) :
    ∀ {a o : Nat},
      Ty.isWord width inp.ty = false →
        Lower.Ty.isWide width inp.ty = false →
        inp.dest = .mem a o →
        inp.count = 2 →
        inp.size = inp.ty.size width →
        width.bytes < inp.ty.size width →
        inp.ty.size width ≤ 2 * width.bytes →
        ∃ fst',
          Reaches inp.invCtx.run.flat (.seq (maskOf width inp.ty inp.dsts) inp.code)
              inp.invCtx.flatState fst' ∧
            Stored (homeIn inp.invCtx.run inp.invCtx.scope) inp.invCtx.alloc inp.ty inp.val
              inp.invCtx.flatState fst' inp.dest := by
  intro a o notWord notWide destEq countEq sizeEq hGt hLe
  obtain ⟨noRef, _⟩ := ofTy_ok ready.cls
  have blen := (Layout.roundTrip width inp.ty inp.val inp.bytes ready.enc).1
  obtain ⟨fits, writable⟩ :=
    DestOk.room (a := a) (o := o) (by simpa only [← destEq] using ready.storeReady) (by omega)
  have aBelow : a < inp.invCtx.alloc.nextSlot :=
    ready.storeReady.dest.reads a (by simp [destEq, destReads])
  have hGrows : inp.invCtx.alloc.nextSlot + 2 ≤ inp.mid.nextSlot := by
    simpa [countEq] using ready.grows
  have hLow := ready.lowered
  simp only [ready.dstsEq, countEq, sizeEq, destEq, List.range_succ, List.range_zero,
    List.nil_append, List.map_cons, List.map_nil, Nat.add_zero, List.cons_append, resultCodeOf,
    notWide, Bool.false_eq_true, ↓reduceIte] at hLow
  obtain ⟨lowCode, midAlloc, hLowStep⟩ := simBind_ok hLow
  obtain ⟨highCode, a₂, hHighStep⟩ := simBind_ok hLowStep.2
  obtain ⟨codeEq, rfl⟩ := M.pure_ok.1 hHighStep.2
  obtain ⟨fst₁, reach₁, fresh₁⟩ :=
    wordToBytes_chunk (ctx := inp.invCtx.run.flat) (fst := inp.invCtx.flatState) hLowStep.1
      (Nat.le_refl _) (by omega) (by omega) (by omega)
      (by simpa using writable_within writable (start := 0) (len := width.bytes) (by omega))
  have hG1 :=
    (grows_wordToBytes width.bytes width.bytes (.slot inp.invCtx.alloc.nextSlot) a o _ _ _
        hLowStep.1).slots
  have aSame : fst₁.frame.slots a = inp.invCtx.flatState.frame.slots a := fresh₁.slots a (by omega)
  have rSame :
    fst₁.frame.slots (inp.invCtx.alloc.nextSlot + 1) =
      inp.invCtx.flatState.frame.slots (inp.invCtx.alloc.nextSlot + 1) :=
    fresh₁.slots (inp.invCtx.alloc.nextSlot + 1) (by omega)
  obtain ⟨fst₂, reach₂, fresh₂⟩ :=
    wordToBytes_chunk (ctx := inp.invCtx.run.flat) (fst := fst₁) hHighStep.1 (by omega) (by omega)
      (by omega)
      (by
        rw [aSame]
        omega)
      (by
        rw [aSame, ← Nat.add_assoc, fresh₁.mem]
        simpa [Memory.writable, Memory.writeBytes] using
          writable_within writable (start := width.bytes) (len := inp.ty.size width - width.bytes)
            (by omega))
  have w₀ := resultCode_slot_window ready (idx := 0) (n := width.bytes) (by omega) (by omega)
  have w₁ :=
    resultCode_slot_window ready (idx := 1) (n := inp.ty.size width - width.bytes) (by omega)
      (by omega)
  rw [Nat.add_zero] at w₀
  rw [maskOf_skip_nonScalar (dsts := inp.dsts) notWord notWide, ← codeEq, destEq]
  refine
    ⟨fst₂, (Reaches.skip inp.invCtx.flatState).seq (reach₁.seq reach₂), inp.bytes, by
      rw [Ty.encodeIn_eq width _ _ noRef]
      exact ready.enc, fun n h => by
      simpa only [] using (fresh₂.slots n (by omega)).trans (fresh₁.slots n (by omega)),
      fresh₂.dataAddr.trans fresh₁.dataAddr, ?_, fresh₂.world.trans fresh₁.world,
      fresh₂.cost.trans fresh₁.cost⟩
  simp only [fresh₂.mem, aSame, fresh₁.mem, rSame, effectiveAddr_of_fits (by omega) fits, w₀, w₁,
    ← Nat.add_assoc]
  exact writeBytes_two_windows (by omega) (by omega)

/-- A discarded non-scalar one- or two-word call result emits `.skip` and leaves state intact. -/
private theorem resultCode_stored_none {width : Width} (inp : ResultCodeInput width)
    (ready : ResultCodeReady inp) :
    Ty.isWord width inp.ty = false →
      Lower.Ty.isWide width inp.ty = false →
      inp.dest = .none →
      ∃ fst',
        Reaches inp.invCtx.run.flat (.seq (maskOf width inp.ty inp.dsts) inp.code)
            inp.invCtx.flatState fst' ∧
          Stored (homeIn inp.invCtx.run inp.invCtx.scope) inp.invCtx.alloc inp.ty inp.val
            inp.invCtx.flatState fst' inp.dest := by
  intro notWord notWide destEq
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
    · have hw32 : width = .w32 := by
        cases hTy : inp.ty <;> simp [hTy, Lower.Ty.isWide] at isWide
        rename_i s
        have h32 : width.bits = 32 := by
          rcases width.valid with h | h
          · exact h
          · have := (Scalar.bytes_le width s).2.2
            have : width.bytes = 8 := by simp [Width.bytes, h]
            omega
        cases width
        subst h32
        rfl
      subst hw32
      exact resultCode_stored_wide inp ready isWide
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
        exact resultCode_stored_none inp ready isWordF isWideF hDest
      | mem a o =>
        rw [← hDest]
        rcases shape with ⟨h, -⟩ | ⟨h, pos, le⟩ | ⟨h, gt, le⟩ | ⟨h, -⟩ <;>
          simp only [ResultClass.words.injEq, reduceCtorEq] at h <;>
          obtain ⟨hC, hS⟩ := h
        · exact resultCode_stored_mem_one inp ready isWordF isWideF hDest hC hS pos le
        · exact resultCode_stored_mem_two inp ready isWordF isWideF hDest hC hS gt le

end Millipede.Lower.Sim
