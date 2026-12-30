module

public import Millipede.Compile.LowerSimStore
public import Millipede.Compile.LowerSimHoare
import Millipede.Core.SemProofs

/-!
# Copying a value to a destination

`copy` moves a value from where it is, a `Src`, to a destination, and `copy_stored` proves that
its code leaves what `Stored` says when the source holds the value as `SrcAt` says.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
variable {width : Width} {homeOf : Path → Option PathHome} {run : Run width} {scope : Scope}
  {alloc : Alloc} {st : State} {fst : Flat.State width.bits} {ty : Ty} {v : Val} {src : Src}
  {dest : Dest} {path : Path} {code : Flat.Stmt} {home : PathHome}

/-- Evaluating a slot operand reads that slot from the frame. -/
@[simp]
public theorem Operand.eval_slot {w : Nat} (frame : Flat.Frame w) (k : Nat) :
    (Flat.Operand.slot k).eval frame = frame.slots k :=
  rfl

/-- Evaluating an immediate operand yields its machine-word bit-vector. -/
@[simp]
public theorem Operand.eval_imm {w : Nat} (frame : Flat.Frame w) (v : Nat) :
    (Flat.Operand.imm v).eval frame = BitVec.ofNat w v :=
  rfl

/-! ## Words and their bytes -/

/-- The bytes of a number below a word depend only on the number modulo the word. -/
public theorem natBytes_mod (w : Nat) (hw : w = 32 ∨ w = 64) (x count : Nat)
    (small : count ≤ w / 8) : Memory.natBytes (x % 2 ^ w) count = Memory.natBytes x count := by
  have dvd : 256 ^ count ∣ 2 ^ w := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    exact Nat.pow_dvd_pow 2 (by rcases hw with rfl | rfl <;> omega)
  rw [← Memory.natBytes_mod, Nat.mod_mod_of_dvd _ dvd, Memory.natBytes_mod]

/-- The bytes of a number split at any count. -/
public theorem natBytes_add (x a b : Nat) :
    Memory.natBytes x (a + b) = Memory.natBytes x a ++ Memory.natBytes (x / 256 ^ a) b := by
  simp only [Memory.natBytes, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [Nat.div_div_eq_div_mul, Nat.pow_add]

/-- A scalar's bytes are its word's: the word differs from the number only above them. -/
private theorem natBytes_word {width : Width} (s : Scalar) (n : Nat) :
    Memory.natBytes (s.word width n) (s.bytes width) = Memory.natBytes n (s.bytes width) := by
  by_cases hs : s = .i32
  · subst hs
    rw [← Memory.natBytes_mod (Scalar.word width .i32 n), ← Memory.natBytes_mod n]
    congr 1
    rcases width.valid with hw | hw <;> simp only [Scalar.bytes, Scalar.word, hw, Nat.reducePow]
    · split <;> simp
    · split <;> omega
  · rw [Scalar.word_of_ne width hs]

/-- A word-held value's bytes in memory are the little-endian bytes of its word. -/
private theorem encodeIn_word {w : Nat} (admits : ty.admits width v = true)
    (word : wordOf width homeOf ty v = some w) :
    Ty.encodeIn width homeOf ty v = some (Memory.natBytes w (ty.size width)) := by
  cases ty with
  | scalar s =>
    cases v with
    | scalar s'
      n =>
      simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at admits
      obtain ⟨rfl, lt⟩ := admits
      simp only [wordOf] at word
      split at word <;> simp only [Option.some.injEq, reduceCtorEq] at word
      simp [Ty.encodeIn, Ty.encode, lt, ← word, natBytes_word, Ty.size, Ty.shape]
    | _ => simp [wordOf] at word
  | ref _ _ =>
    cases v with
    | ref _ =>
      rw [Ty.encodeIn]
      exact Option.map_eq_some_iff.2 ⟨w, word, rfl⟩
    | _ => simp [wordOf] at word
  | _ => simp [wordOf] at word

/-- Bound on the machine word corresponding to an encoded word-held value. Proof-only evidence. -/
private inductive WordByteBound (width : Width) (ty : Ty) (v : Val) (word : Nat) : Prop where
  /-- word fits strictly within the value's byte count -/
  | small : word < 256 ^ ty.size width → WordByteBound width ty v word
  /-- value occupies a full machine word -/
  | fullWord : ty.size width = width.bytes → WordByteBound width ty v word
  /-- value is a narrow signed `i32` whose unsigned payload fits in 4 bytes -/
  |
  signedI32 (n : Nat) :
    ty = .scalar .i32 → v = .scalar .i32 n → n < 256 ^ ty.size width → WordByteBound width ty v word

/-- Word representation recovered from the encoded bytes of a word-held value. Proof-only
evidence. -/
private structure EncodedWord (width : Width) (homeOf : Path → Option PathHome) (ty : Ty) (v : Val)
    (bytes : List UInt8) (word : Nat) : Prop where
  /-- type admits the value -/
  admits : ty.admits width v = true
  /-- `wordOf` produces `word` -/
  wordOfEq : wordOf width homeOf ty v = some word
  /-- `bytes` are the little-endian bytes of `word` -/
  bytesEq : bytes = Memory.natBytes word (ty.size width)
  /-- magnitude or width bound on `word` -/
  bound : WordByteBound width ty v word

/-- A word-held value whose bytes are in memory holds a word whose bytes they are: the number of
the bytes, unless the value is a narrow signed scalar, whose word extends its sign. -/
private theorem encodeIn_word_inv {bytes : List UInt8} (isWord : Ty.isWord width ty = true)
    (enc : Ty.encodeIn width homeOf ty v = some bytes) :
    ∃ word, EncodedWord width homeOf ty v bytes word := by
  cases ty <;> simp only [Ty.isWord, Bool.false_eq_true] at isWord
  · cases v
    case scalar s' n =>
      simp only [Ty.encodeIn, Ty.encode] at enc
      split at enc <;> cases enc
      rename_i s h
      obtain ⟨rfl, lt⟩ : s = s' ∧ n < s.size width := by simpa [Bool.and_eq_true] using h
      have hle : s.bytes width ≤ width.bytes := by simpa [Ty.isWord] using isWord
      have small := Nat.lt_of_lt_of_le lt (Layout.scalar_size_le width s)
      refine
        ⟨s.word width n, by simp [Ty.admits, lt], by simp [wordOf, hle], by
          simpa [Ty.size, Ty.shape] using (natBytes_word s n).symm, ?_⟩
      by_cases hs : s = .i32
      · subst hs
        exact .signedI32 n rfl rfl (by simpa [Ty.size, Ty.shape] using small)
      · apply WordByteBound.small
        rw [Scalar.word_of_ne width hs]
        simpa [Ty.size, Ty.shape] using small
    all_goals cases enc
  · cases v
    case ref path =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 enc
      exact ⟨w, rfl, hw, rfl, .fullWord rfl⟩
    all_goals cases enc

/-- The number of bytes `wordBytes` gives a word-held type is its size. -/
public theorem wordBytes_ok {k : Nat} {a a' : Alloc} (h : wordBytes width ty a = .ok (k, a')) :
    k = ty.size width ∧ a' = a := by
  cases ty <;> simp only [wordBytes, M.refuse_ok, M.pure_ok] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    simp [Ty.size, Ty.shape]

/-! ## Sources -/

/-- Where a source holds the value `v` of type `ty` in `fst`. Proof-only evidence. -/
@[expose]
public def SrcAt {width : Width} (homeOf : Path → Option PathHome) (fst : Flat.State width.bits)
    (ty : Ty) (v : Val) : Src → Prop
  | .none => ty = .unit ∧ v = .unit
  | .word op =>
    ty.admits width v = true ∧
      ∃ w, wordOf width homeOf ty v = some w ∧ op.eval fst.frame = BitVec.ofNat width.bits w
  | .pair n => Holds width homeOf fst ⟨ty, .pair n, true⟩ v
  | .wide lo hi =>
    ∃ s val,
      ty = .scalar s ∧
        v = .scalar s val ∧
        width.bytes < s.bytes width ∧
        ty.admits width v = true ∧
        lo.eval fst.frame = BitVec.ofNat width.bits (val % 2 ^ width.bits) ∧
        hi.eval fst.frame = BitVec.ofNat width.bits (val / 2 ^ width.bits)
  | .mem a o =>
    ∃ bytes,
      Ty.encodeIn width homeOf ty v = some bytes ∧
        (0 < bytes.length → (fst.frame.slots a).toNat + o + bytes.length ≤ 2 ^ width.bits) ∧
        fst.mem.readable ((fst.frame.slots a).toNat + o) bytes.length = true ∧
        fst.mem.readBytes ((fst.frame.slots a).toNat + o) bytes.length = bytes

/-- Scalar kind and numeric value carried by a wide scalar source. This is data. -/
public structure WideScalarVal where
  /-- wide scalar kind -/
  scalar : Scalar
  /-- numeric scalar value -/
  val : Nat

/-- Unpacked facts for a wide-scalar operand pair source. Proof-only evidence. -/
public structure WideSrcInfo (width : Width) (frame : Flat.Frame width.bits) (ty : Ty) (v : Val)
    (lo hi : Flat.Operand) (w : WideScalarVal) : Prop where
  /-- type is that scalar -/
  tyEq : ty = .scalar w.scalar
  /-- value is that scalar -/
  valEq : v = .scalar w.scalar w.val
  /-- scalar is wider than a machine word -/
  wide : width.bytes < w.scalar.bytes width
  /-- type admits the value -/
  admits : ty.admits width v = true
  /-- low operand holds the low word -/
  loEq : lo.eval frame = BitVec.ofNat width.bits (w.val % 2 ^ width.bits)
  /-- high operand holds the high word -/
  hiEq : hi.eval frame = BitVec.ofNat width.bits (w.val / 2 ^ width.bits)

/-- Projects a wide `SrcAt` proof into named fields. -/
public theorem WideSrcInfo.of_srcAt {lo hi : Flat.Operand}
    (h : SrcAt homeOf fst ty v (.wide lo hi)) : ∃ w, WideSrcInfo width fst.frame ty v lo hi w := by
  obtain ⟨scalar, val, hWide⟩ := h
  refine ⟨⟨scalar, val⟩, ?_⟩
  revert hWide
  simpa only [and_imp] using @WideSrcInfo.mk width fst.frame ty v lo hi ⟨scalar, val⟩

/-- Unpacked facts for a memory source. This is proof-only evidence. -/
public structure MemSrcInfo (width : Width) (homeOf : Path → Option PathHome)
    (fst : Flat.State width.bits) (ty : Ty) (v : Val) (addrSlot offset : Nat) (bytes : List UInt8) :
    Prop where
  /-- value encodes to `bytes` -/
  enc : Ty.encodeIn width homeOf ty v = some bytes
  /-- address plus offset plus length does not wrap when non-empty -/
  fits :
    0 < bytes.length → (fst.frame.slots addrSlot).toNat + offset + bytes.length ≤ 2 ^ width.bits
  /-- memory bytes are readable -/
  readable : fst.mem.readable ((fst.frame.slots addrSlot).toNat + offset) bytes.length = true
  /-- memory bytes match `bytes` -/
  read : fst.mem.readBytes ((fst.frame.slots addrSlot).toNat + offset) bytes.length = bytes

/-- Projects a memory `SrcAt` proof into named fields. -/
public theorem MemSrcInfo.of_srcAt {a o : Nat} (h : SrcAt homeOf fst ty v (.mem a o)) :
    ∃ bytes, MemSrcInfo width homeOf fst ty v a o bytes := by
  obtain ⟨bytes, hMem⟩ := h
  refine ⟨bytes, ?_⟩
  revert hMem
  simpa only [and_imp] using MemSrcInfo.mk

/-- The slots a source reads. -/
@[expose]
public def srcSlots : Src → List Nat
  | .none => []
  | .word (.slot n) => [n]
  | .word (.imm _) => []
  | .pair n => [n, n + 1]
  | .wide lo hi => operandSlots lo ++ operandSlots hi
  | .mem a _ => [a]

/-- A source holds its value across code that changes only temporaries above its slots. -/
public theorem SrcAt.fresh {fst fst' : Flat.State width.bits} (h : SrcAt homeOf fst ty v src)
    (fresh : OnlyFresh alloc fst fst') (below : ∀ n ∈ srcSlots src, n < alloc.nextSlot) :
    SrcAt homeOf fst' ty v src := by
  cases src with
  | none => exact h
  | word op =>
    refine ⟨h.1, h.2.imp fun w hw => ⟨hw.1, ?_⟩⟩
    have hOp : op.eval fst'.frame = op.eval fst.frame :=
      fresh.operand fun k hk => by
        cases hk
        exact below k (by simp [srcSlots])
    rw [hOp]
    exact hw.2
  | pair n =>
    exact
      Holds.congr (cell := ⟨ty, .pair n, true⟩) h
        (fun m hm => fresh.slots m (below m (by simpa [Cell.slots, srcSlots] using hm))) fresh.mem
  | wide lo hi =>
    obtain ⟨w, info⟩ := WideSrcInfo.of_srcAt h
    have hLo : lo.eval fst'.frame = lo.eval fst.frame :=
      fresh.operand fun k hk => by
        cases hk
        exact below k (by simp [srcSlots, operandSlots])
    have hHi : hi.eval fst'.frame = hi.eval fst.frame :=
      fresh.operand fun k hk => by
        cases hk
        exact below k (by simp [srcSlots, operandSlots])
    exact
      ⟨w.scalar, w.val, info.tyEq, info.valEq, info.wide, info.admits, hLo.trans info.loEq,
        hHi.trans info.hiEq⟩
  | mem a o =>
    rw [SrcAt, fresh.slots a (below a (by simp [srcSlots])), fresh.mem]
    exact h

/-- The address at a slot plus an offset is their sum when that does not wrap. -/
public theorem effectiveAddr_of_fits {w : Nat} {word : Word w} {o size : Nat} (pos : 0 < size)
    (fits : word.toNat + o + size ≤ 2 ^ w) : effectiveAddr word o = word.toNat + o :=
  effectiveAddr_ofNat (by omega) rfl

/-- What `copy` needs of the state, its source and its destination. Proof-only evidence. -/
public structure CopyReady {width : Width} (homeOf : Path → Option PathHome) (alloc mid : Alloc)
    (fst : Flat.State width.bits) (ty : Ty) (v : Val) (src : Src) (dest : Dest) : Prop where
  /-- the copy was lowered after the term began -/
  grows : alloc.nextSlot ≤ mid.nextSlot
  /-- the source holds the value -/
  holds : SrcAt homeOf fst ty v src
  /-- the source's slots were allocated before the copy -/
  srcBelow : ∀ n ∈ srcSlots src, n < mid.nextSlot
  /-- the destination's address slot was allocated before the copy -/
  destBelow : ∀ n ∈ destReads dest, n < mid.nextSlot
  /-- the destination's kind fits the type -/
  fits : destFits width ty dest = true
  /-- the destination's bytes are writable and do not wrap -/
  room :
    ∀ a o,
      dest = .mem a o →
        0 < ty.size width →
        (fst.frame.slots a).toNat + o + ty.size width ≤ 2 ^ width.bits ∧
          fst.mem.writable ((fst.frame.slots a).toNat + o) (ty.size width) = true
  /-- a slice's or wide scalar's slots do not overlap its copy's shifted by one -/
  pairApart :
    (∀ f g, src = .pair f → dest = .pair g → g ≠ f + 1) ∧
      (∀ lo hi g, src = .wide lo hi → dest = .pair g → hi ≠ .slot g) ∧
      (∀ a o g, src = .mem a o → dest = .pair g → a ≠ g)
  /-- the source's bytes and the destination's share none or are the same -/
  memApart :
    ∀ a o b p,
      src = .mem a o →
        dest = .mem b p →
        (fst.frame.slots a).toNat + o + ty.size width ≤ (fst.frame.slots b).toNat + p ∨
          (fst.frame.slots b).toNat + p + ty.size width ≤ (fst.frame.slots a).toNat + o ∨
          (fst.frame.slots a).toNat + o = (fst.frame.slots b).toNat + p

/-- Classification of a value held in a slot pair: either a slice or a wide scalar. Proof-only
evidence. -/
private inductive PairSrcKind (width : Width) (frame : Flat.Frame width.bits) (ty : Ty) (v : Val)
    (slot : Nat) : Prop where
  /-- the pair holds a slice -/
  |
  slice (exclusive : Bool) (elem : Ty) :
    ty = .slice exclusive elem → PairSrcKind width frame ty v slot
  /-- the pair holds a wide scalar across `slot` and `slot + 1` -/
  |
  wide (w : WideScalarVal) :
    WideSrcInfo width frame ty v (.slot slot) (.slot (slot + 1)) w →
      PairSrcKind width frame ty v slot

/-- Classifies a pair source as either a slice or a wide scalar. -/
private theorem srcAt_pair {homeOf : Path → Option PathHome} {fst : Flat.State width.bits} {ty : Ty}
    {v : Val} {n : Nat} (h : SrcAt homeOf fst ty v (.pair n)) :
    PairSrcKind width fst.frame ty v n := by
  cases ty <;> cases v <;> simp [SrcAt, Holds] at h
  · obtain ⟨rfl, hWide⟩ := h
    rename_i s val
    refine .wide ⟨s, val⟩ ?_
    revert hWide
    simpa only [and_imp, Flat.Operand.eval] using
      @WideSrcInfo.mk width fst.frame (.scalar s) (.scalar s val) (.slot n) (.slot (n + 1)) ⟨s, val⟩
        rfl rfl
  · exact .slice _ _ rfl

/-- Post-state obligation of `copy_stored`: bounded work charge, execution of the lowered copy,
and the `Stored` relation at the destination. Proof-only evidence. -/
public abbrev CopyStoredOutcome {width : Width} (ctx : Flat.Ctx width.bits)
    (homeOf : Path → Option PathHome) (alloc mid after : Alloc) (code : Flat.Stmt) (ty : Ty)
    (v : Val) (fst fst' : Flat.State width.bits) (dest : Dest) (charged : Nat) : Prop :=
  mid.work + charged ≤ after.work ∧
    Reaches ctx code fst { fst' with cost := fst'.cost + charged } ∧
    Stored homeOf alloc ty v fst fst' dest

/-- Completes `copy` into a slot for a narrow signed scalar read from memory. -/
private theorem copy_slot_mem_narrow {ctx : Flat.Ctx width.bits} {alloc : Alloc} :
    ∀ {fst : Flat.State width.bits} {a o n : Nat} {access : Flat.Width} {s : Scalar}
      {payload : Nat},
      destFits width (.scalar s) (.slot n) = true →
        payload < s.size width →
        Reaches ctx (.load n access (.slot a) o) fst
          { fst with
            frame :=
              fst.frame.set n
                (BitVec.ofNat width.bits
                  (Layout.bytesToNat (Memory.natBytes (s.word width payload) (s.bytes width)))) } →
        ∃ fst',
          Reaches ctx (.seq (.load n access (.slot a) o) (canonOf width s n)) fst fst' ∧
            Stored homeOf alloc (.scalar s) (.scalar s payload) fst fst' (.slot n) := by
  intro fst a o n access s payload fits lt load
  have hLe : s.bytes width ≤ width.bytes := by simpa [destFits, Ty.isWord] using fits
  have mLt : payload < 256 ^ s.bytes width := Nat.lt_of_lt_of_le lt (Layout.scalar_size_le width s)
  have pLe : 256 ^ s.bytes width ≤ 2 ^ width.bits := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    exact
      Nat.pow_le_pow_right (by omega)
        (by rcases width.valid with hw | hw <;> simp [Width.bytes, hw] at hLe ⊢ <;> omega)
  have hCanon :
    Reaches ctx (canonOf width s n)
      { fst with
        frame :=
          fst.frame.set n
            (BitVec.ofNat width.bits
              (Layout.bytesToNat (Memory.natBytes (s.word width payload) (s.bytes width)))) }
      { fst with frame := fst.frame.set n (BitVec.ofNat width.bits (s.word width payload)) } := by
    refine ⟨2, ?_⟩
    rw [exec_canonOf_word ⟨ctx, 0, _⟩ s n (n := payload)
        (by
          simp only [Frame.set_slots, ↓reduceIte, natBytes_word, Layout.bytesToNat_natBytes,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le mLt pLe), Nat.pow_mul,
            Nat.mod_eq_of_lt mLt])]
    simp
  refine
    ⟨_, load.seq hCanon, BitVec.ofNat width.bits (s.word width payload), OnlyFresh.refl _ _, ?_⟩
  simp [Holds, Ty.admits, wordOf, lt, hLe]

/-- Converts the loaded bytes of a non-narrow word-held value back to its machine word. -/
private theorem bytesToNat_natBytes_word {w : Nat} (bound : WordByteBound width ty v w)
    (notNarrow : ¬∃ s, ty = .scalar s ∧ (s.signed && decide (s.bytes width < width.bytes)) = true) :
    BitVec.ofNat width.bits (w % 256 ^ ty.size width) = BitVec.ofNat width.bits w := by
  cases bound with
  | small lt => rw [Nat.mod_eq_of_lt lt]
  | fullWord eq =>
    apply BitVec.eq_of_toNat_eq
    have hpow : (256 : Nat) ^ width.bytes = 2 ^ width.bits := by
      rcases width.valid with hw | hw <;> simp [Width.bytes, hw]
    simp [eq, hpow]
  | signedI32 _ hTy _ _ =>
    subst hTy
    rcases width.valid with hw | hw
    · exact BitVec.eq_of_toNat_eq (by simp [Ty.size, Ty.shape, Scalar.bytes, hw])
    · exact (notNarrow ⟨.i32, rfl, by simp [Scalar.signed, Scalar.bytes, Width.bytes, hw]⟩).elim

/-- Proves `copy` from memory into a slot leaves what `Stored` requires. -/
private theorem copy_slot_mem {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc} {n a o : Nat}
    (ready : CopyReady homeOf alloc mid fst ty v (.mem a o) (.slot n))
    (lowered : copy width ty (.mem a o) (.slot n) mid = .ok (code, after)) :
    ∃ fst', Reaches ctx code fst fst' ∧ Stored homeOf alloc ty v fst fst' (.slot n) := by
  obtain ⟨rBytes, stepBytes⟩ := BindStep.of_bind lowered
  obtain ⟨hK, -⟩ := wordBytes_ok stepBytes.first
  obtain ⟨rAcc, stepAcc⟩ := BindStep.of_bind stepBytes.next
  obtain ⟨wBytes, -⟩ := accessOf_ok stepAcc.first
  rw [hK] at wBytes
  have pos : 0 < ty.size width := by
    rw [← wBytes]
    exact Width.bytes_pos rAcc.val
  obtain ⟨bytes, memSrc⟩ := MemSrcInfo.of_srcAt ready.holds
  obtain ⟨w, encW⟩ := encodeIn_word_inv ready.fits memSrc.enc
  have len := Ty.encodeIn_length width homeOf ty v bytes memSrc.enc
  have hFitsSrc : (fst.frame.slots a).toNat + o + ty.size width ≤ 2 ^ width.bits := by
    rw [← len]
    exact memSrc.fits (by omega)
  have hRead : fst.mem.readBytes ((fst.frame.slots a).toNat + o) (ty.size width) = bytes := by
    rw [← len]
    exact memSrc.read
  have readableAt : fst.mem.readable ((fst.frame.slots a).toNat + o) rAcc.val.bytes = true := by
    rw [wBytes, ← len]
    exact memSrc.readable
  have load :=
    Reaches.load (ctx := ctx) (dst := n) (base := .slot a) (offset := o)
      (effectiveAddr_of_fits pos hFitsSrc) readableAt
  simp only [wBytes, readNat_eq_bytesToNat, Operand.eval_slot, hRead, encW.bytesEq] at load
  by_cases narrow : ∃ s, ty = .scalar s ∧ (s.signed && decide (s.bytes width < width.bytes)) = true
  · obtain ⟨s, rfl, sg⟩ := narrow
    obtain ⟨rfl, -⟩ := M.pure_ok.1 (by simpa only [sg, ↓reduceIte] using stepAcc.next)
    have hAdmits := encW.admits
    cases v <;>
      simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
        reduceCtorEq] at hAdmits
    obtain ⟨rfl, lt⟩ := hAdmits
    have hWord := encW.wordOfEq
    simp only [wordOf] at hWord
    split at hWord <;> simp only [Option.some.injEq, reduceCtorEq] at hWord
    rw [← hWord] at load
    exact copy_slot_mem_narrow (alloc := alloc) ready.fits lt load
  · have hCode : code = .load n rAcc.val (.slot a) o := by
      cases ty with
      | scalar
        s =>
        have hNot : ¬(s.signed = true ∧ s.bytes width < width.bytes) := fun h =>
          narrow ⟨s, rfl, by simp [h]⟩
        have hNext := stepAcc.next
        simp only [Bool.and_eq_true, decide_eq_true_eq, hNot, ↓reduceIte, M.pure_ok] at hNext
        exact hNext.1.symm
      | _ => exact (M.pure_ok.1 stepAcc.next).1.symm
    subst hCode
    refine ⟨_, load, _, OnlyFresh.refl _ _, encW.admits, w, encW.wordOfEq, ?_⟩
    simp only [Frame.set_slots, ↓reduceIte, Layout.bytesToNat_natBytes]
    exact bytesToNat_natBytes_word encW.bound narrow

/-- Proves `copy` from wide operands into a slot pair leaves what `Stored` requires. -/
private theorem copy_pair_wide {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc}
    {lo hi : Flat.Operand} {g : Nat}
    (ready : CopyReady homeOf alloc mid fst ty v (.wide lo hi) (.pair g))
    (lowered : copy width ty (.wide lo hi) (.pair g) mid = .ok (code, after)) :
    ∃ fst', Reaches ctx code fst fst' ∧ Stored homeOf alloc ty v fst fst' (.pair g) := by
  obtain ⟨rfl, -⟩ := M.pure_ok.1 lowered
  obtain ⟨w, info⟩ := WideSrcInfo.of_srcAt ready.holds
  have hTy := info.tyEq
  have hVal := info.valEq
  subst hTy hVal
  have hNe : hi ≠ .slot g := ready.pairApart.2.1 lo hi g rfl rfl
  have second :=
    Reaches.mov (ctx := ctx) { fst with frame := fst.frame.set g (lo.eval fst.frame) } (g + 1) hi
  have hHi' : hi.eval (fst.frame.set g (lo.eval fst.frame)) = hi.eval fst.frame := by
    cases hi with
    | slot
      m =>
      have hm : m ≠ g := fun eq => by
        subst eq
        exact hNe rfl
      simp [Flat.Operand.eval, Frame.set_slots, hm]
    | imm _ => rfl
  refine
    ⟨_, Reaches.seqs_cons (Reaches.mov fst g lo) second, lo.eval fst.frame, hi.eval fst.frame, ?_,
      ?_⟩
  · rw [hHi']
    exact OnlyFresh.refl _ _
  · simp only [Holds, Frame.set_slots, ↓reduceIte, show g ≠ g + 1 by omega]
    rw [hHi', info.loEq, info.hiEq]
    exact ⟨trivial, info.wide, info.admits, rfl, rfl⟩

/-- Encoded 8-byte memory facts for a wide scalar value on a 32-bit target. Proof-only evidence. -/
private structure WideMemReadInfo (width : Width) (fst : Flat.State width.bits)
    (addr off val : Nat) : Prop where
  /-- target is 32-bit -/
  bits32 : width.bits = 32
  /-- target word is 4 bytes -/
  bytes4 : width.bytes = 4
  /-- value fits in 64 bits -/
  valLt : val < 2 ^ 64
  /-- 8-byte range fits in the address space -/
  fits : (fst.frame.slots addr).toNat + off + 8 ≤ 2 ^ width.bits
  /-- 8-byte range is readable -/
  readable : fst.mem.readable ((fst.frame.slots addr).toNat + off) 8 = true
  /-- low 4 bytes match `val` -/
  readLo : fst.mem.readBytes ((fst.frame.slots addr).toNat + off) 4 = Memory.natBytes val 4
  /-- high 4 bytes match `val / 2 ^ 32` -/
  readHi :
    fst.mem.readBytes ((fst.frame.slots addr).toNat + off + 4) 4 = Memory.natBytes (val / 2 ^ 32) 4

/-- Extracts the 4-byte low and high memory reads of a wide scalar stored in memory. -/
private theorem WideMemReadInfo.of_srcAt {s : Scalar} {n addr off : Nat}
    (wide : width.bytes < s.bytes width)
    (holds : SrcAt homeOf fst ty (.scalar s n) (.mem addr off)) :
    WideMemReadInfo width fst addr off n := by
  have hw32 : width.bits = 32 ∧ width.bytes = 4 ∧ s.bytes width = 8 := by
    rcases width.valid with hw | hw <;> cases s <;> simp [Scalar.bytes, Width.bytes, hw] at wide ⊢
  obtain ⟨bytes, memSrc⟩ := MemSrcInfo.of_srcAt holds
  have hWideEnc : bytes = Memory.natBytes n 8 ∧ n < 2 ^ 64 := by
    have hEnc := memSrc.enc
    cases ty <;> simp only [Ty.encodeIn, Ty.encode, reduceCtorEq] at hEnc
    split at hEnc <;> simp only [Option.some.injEq, reduceCtorEq] at hEnc
    rename_i s' hCond
    obtain ⟨hSEq, lt⟩ := hCond
    subst hSEq
    have hBound : 256 ^ s'.bytes width = 2 ^ 64 := by rw [hw32.2.2]
    have hSizeLe : s'.size width ≤ 2 ^ 64 := by
      rw [← hBound]
      exact Layout.scalar_size_le width s'
    exact ⟨by rw [← hEnc, hw32.2.2], Nat.lt_of_lt_of_le lt hSizeLe⟩
  have hLen : bytes.length = 8 := by rw [hWideEnc.1, Memory.natBytes_length]
  have hFits : (fst.frame.slots addr).toNat + off + 8 ≤ 2 ^ width.bits := by
    simpa only [hLen] using memSrc.fits (by omega)
  have hReadable : fst.mem.readable ((fst.frame.slots addr).toNat + off) 8 = true := by
    simpa only [hLen] using memSrc.readable
  have hRead8 : fst.mem.readBytes ((fst.frame.slots addr).toNat + off) 8 = Memory.natBytes n 8 := by
    have hR := memSrc.read
    rw [hLen, hWideEnc.1] at hR
    exact hR
  have hRead :
    fst.mem.readBytes ((fst.frame.slots addr).toNat + off) 4 = Memory.natBytes n 4 ∧
      fst.mem.readBytes ((fst.frame.slots addr).toNat + off + 4) 4 =
        Memory.natBytes (n / 2 ^ 32) 4 := by
    rw [show (8 : Nat) = 4 + 4 from rfl, readBytes_add, natBytes_add,
      show (256 : Nat) ^ 4 = 2 ^ 32 by decide] at hRead8
    exact List.append_inj hRead8 (by simp [readBytes_length])
  exact ⟨hw32.1, hw32.2.1, hWideEnc.2, hFits, hReadable, hRead.1, hRead.2⟩

/-- Loads the low and high 32-bit halves of a 64-bit value from memory into slots `dstLo` and
`dstHi`, assuming `addr ≠ dstLo`. -/
private theorem load_wide_mem_halves {ctx : Flat.Ctx width.bits} {fst : Flat.State width.bits} :
    ∀ {a o dstLo dstHi val : Nat} {fw : Flat.Width},
      WideMemReadInfo width fst a o val →
        fw.bytes = width.bytes →
          a ≠ dstLo →
            let loWord := BitVec.ofNat width.bits (val % 2 ^ width.bits)
            let hiWord := BitVec.ofNat width.bits (val / 2 ^ width.bits)
            Reaches ctx
              (seqs [.load dstLo fw (.slot a) o, .load dstHi fw (.slot a) (o + width.bytes)]) fst
              { fst with frame := (fst.frame.set dstLo loWord).set dstHi hiWord } := by
  intro a o dstLo dstHi val fw info wBytes hNe
  have hFits := info.fits
  have at0 : effectiveAddr (fst.frame.slots a) o = (fst.frame.slots a).toNat + o :=
    effectiveAddr_of_fits (by omega) hFits
  have at4 : effectiveAddr (fst.frame.slots a) (o + 4) = (fst.frame.slots a).toNat + o + 4 :=
    effectiveAddr_ofNat (by omega) rfl
  have hReadLo : fst.mem.readable ((fst.frame.slots a).toNat + o) fw.bytes = true := by
    rw [wBytes, info.bytes4]
    exact readable_within (start := 0) (len := 4) info.readable (by decide)
  have hReadHi : fst.mem.readable ((fst.frame.slots a).toNat + o + 4) fw.bytes = true := by
    rw [wBytes, info.bytes4]
    exact readable_within (start := 4) (len := 4) info.readable (by decide)
  have load1 := Reaches.load (ctx := ctx) (dst := dstLo) (base := .slot a) (offset := o) at0 hReadLo
  let loRaw :=
    BitVec.ofNat width.bits (Memory.readNat fst.mem ((fst.frame.slots a).toNat + o) fw.bytes)
  have load2 :=
    Reaches.load (ctx := ctx) (st := { fst with frame := fst.frame.set dstLo loRaw }) (dst := dstHi)
      (base := .slot a) (offset := o + 4) (addr := (fst.frame.slots a).toNat + o + 4)
      (by simpa only [effectiveAddr, Flat.Operand.eval, Frame.set_slots, hNe, ↓reduceIte] using at4)
      hReadHi
  simp only [loRaw, wBytes, info.bytes4, readNat_eq_bytesToNat, info.readLo, info.readHi,
    Layout.bytesToNat_natBytes] at load1 load2
  have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  have hValMul : val < 2 ^ 32 * 2 ^ 32 := by
    rw [← h64]
    exact info.valLt
  have hMod2 : val / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul hValMul
  have hLoEq :
    BitVec.ofNat width.bits (val % 256 ^ 4) = BitVec.ofNat width.bits (val % 2 ^ width.bits) := by
    rw [info.bits32]
  have hHiEq :
    BitVec.ofNat width.bits (val / 2 ^ 32 % 256 ^ 4) =
      BitVec.ofNat width.bits (val / 2 ^ width.bits) := by
    rw [info.bits32, show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt hMod2]
  rw [hLoEq] at load1 load2
  rw [hHiEq] at load2
  simpa only [info.bytes4] using Reaches.seqs_cons load1 (by simpa only [seqs] using load2)

/-- Proves `copy` from memory into a slot pair leaves what `Stored` requires. -/
private theorem copy_pair_mem {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc} {a o g : Nat}
    (ready : CopyReady homeOf alloc mid fst ty v (.mem a o) (.pair g))
    (lowered : copy width ty (.mem a o) (.pair g) mid = .ok (code, after)) :
    ∃ fst', Reaches ctx code fst fst' ∧ Stored homeOf alloc ty v fst fst' (.pair g) := by
  obtain ⟨rAcc, stepAcc⟩ := BindStep.of_bind lowered
  obtain ⟨rfl, -⟩ := M.pure_ok.1 stepAcc.next
  obtain ⟨wBytes, -⟩ := accessOf_ok stepAcc.first
  obtain ⟨bytes, memSrc⟩ := MemSrcInfo.of_srcAt ready.holds
  have fits := ready.fits
  have enc := memSrc.enc
  cases ty <;> cases v <;> simp [destFits, Ty.isWide, Ty.encodeIn, Ty.encode] at fits enc
  obtain ⟨⟨rfl, lt⟩, -⟩ := enc
  rename_i s val
  have info := WideMemReadInfo.of_srcAt fits ready.holds
  have hReach :=
    load_wide_mem_halves (ctx := ctx) (dstLo := g) (dstHi := g + 1) info wBytes
      (ready.pairApart.2.2 a o g rfl rfl)
  refine ⟨_, hReach, _, _, OnlyFresh.refl _ _, ?_⟩
  simp [Holds, Ty.admits, lt, fits, Frame.set_slots]

/-- Proves `copy` from one slot pair to another leaves what `Stored` requires. -/
private theorem copy_pair_pair {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc} {f g : Nat}
    (ready : CopyReady homeOf alloc mid fst ty v (.pair f) (.pair g))
    (lowered : copy width ty (.pair f) (.pair g) mid = .ok (code, after)) :
    ∃ fst', Reaches ctx code fst fst' ∧ Stored homeOf alloc ty v fst fst' (.pair g) := by
  obtain ⟨rfl, -⟩ := M.pure_ok.1 lowered
  have hNe : f + 1 ≠ g := by
    have := ready.pairApart.1 f g rfl rfl
    omega
  have second :=
    Reaches.mov (ctx := ctx) { fst with frame := fst.frame.set g (fst.frame.slots f) } (g + 1)
      (.slot (f + 1))
  simp only [Flat.Operand.eval, Frame.set_slots, ite_false, hNe] at second
  refine
    ⟨_, Reaches.seqs_cons (Reaches.mov fst g (.slot f)) second, fst.frame.slots f,
      fst.frame.slots (f + 1), OnlyFresh.refl _ _, ?_⟩
  cases srcAt_pair ready.holds with
  | slice ex elem hTy =>
    subst hTy
    have holds := ready.holds
    cases v <;>
      simp only [SrcAt, Holds, SliceHolds, Frame.set_slots, ite_true, ite_false,
        show g ≠ g + 1 by omega] at holds ⊢ <;>
      exact holds
  | wide w info =>
    have hTy := info.tyEq
    have hVal := info.valEq
    subst hTy hVal
    simp only [Holds, Frame.set_slots, ↓reduceIte, show g ≠ g + 1 by omega]
    exact ⟨trivial, info.wide, info.admits, info.loEq, info.hiEq⟩

/-- Combining two 4-byte writes of the low and high halves of a 64-bit natural yields the full
8-byte write. -/
private theorem writeNat_wide_halves {bits : Nat} (hBits : bits = 32) (mem : Memory)
    (addr val : Nat) (hLt : val < 2 ^ 64) :
    (mem.writeNat addr 4 (BitVec.ofNat bits (val % 2 ^ 32)).toNat).writeNat (addr + 4) 4
        (BitVec.ofNat bits (val / 2 ^ 32)).toNat =
      mem.writeBytes addr (Memory.natBytes val 8) := by
  subst hBits
  have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
  have hValMul : val < 2 ^ 32 * 2 ^ 32 := by
    rw [← h64]
    exact hLt
  have hMod1 : val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt val (by decide)
  have hMod2 : val / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul hValMul
  rw [Memory.writeNat, Memory.writeNat]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hMod1, Nat.mod_eq_of_lt hMod2]
  have hAdd :=
    writeBytes_append mem addr (Memory.natBytes (val % 2 ^ 32) 4) (Memory.natBytes (val / 2 ^ 32) 4)
  rw [Memory.natBytes_length] at hAdd
  rw [hAdd, natBytes_mod 32 (Or.inl rfl) val 4 (Nat.le_refl 4),
    show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ← natBytes_add]

/-- Proves `copy` of two wide scalar words into memory leaves what `Stored` requires. -/
private theorem copy_mem_wide {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc} :
    ∀ {fst : Flat.State width.bits} {b p : Nat} {lo hi : Flat.Operand} {w : WideScalarVal},
      WideSrcInfo width fst.frame ty v lo hi w →
        (0 < ty.size width →
          (fst.frame.slots b).toNat + p + ty.size width ≤ 2 ^ width.bits ∧
            fst.mem.writable ((fst.frame.slots b).toNat + p) (ty.size width) = true) →
        (do
              let fw ← accessOf width.bytes
              pure (seqs [.store fw (.slot b) p lo, .store fw (.slot b) (p + width.bytes) hi]) :
              M Flat.Stmt)
            mid =
          .ok (code, after) →
        ∃ fst', Reaches ctx code fst fst' ∧ Stored homeOf alloc ty v fst fst' (.mem b p) := by
  intro fst b p lo hi w info room lowered
  have hTy := info.tyEq
  have hVal := info.valEq
  subst hTy hVal
  obtain ⟨rAcc, stepAcc⟩ := BindStep.of_bind lowered
  obtain ⟨rfl, -⟩ := M.pure_ok.1 stepAcc.next
  obtain ⟨wBytes, -⟩ := accessOf_ok stepAcc.first
  have hw32 : width.bits = 32 ∧ width.bytes = 4 ∧ w.scalar.bytes width = 8 := by
    have hWide := info.wide
    rcases width.valid with hw | hw <;> cases hS : w.scalar <;>
      simp [Scalar.bytes, Width.bytes, hw, hS] at hWide ⊢
  have pos : 0 < Ty.size width (.scalar w.scalar) := by simp [Ty.size, Ty.shape, hw32.2.2]
  obtain ⟨fitsDst, writable⟩ := room pos
  have at0 := effectiveAddr_of_fits (word := fst.frame.slots b) pos fitsDst
  have hFits4 : (fst.frame.slots b).toNat + (p + 4) < 2 ^ width.bits := by
    simp [Ty.size, Ty.shape, hw32.2.2] at fitsDst
    omega
  have at4 :
    effectiveAddr (fst.frame.slots b) (p + width.bytes) = (fst.frame.slots b).toNat + p + 4 := by
    rw [hw32.2.1, Nat.add_assoc]
    exact effectiveAddr_ofNat hFits4 rfl
  have hBound : 256 ^ w.scalar.bytes width = 2 ^ 64 := by rw [hw32.2.2]
  have hSizeLe : w.scalar.size width ≤ 2 ^ 64 := by
    rw [← hBound]
    exact Layout.scalar_size_le width w.scalar
  have hLt : w.val < 2 ^ 64 := Nat.lt_of_lt_of_le (by simpa [Ty.admits] using info.admits) hSizeLe
  have s1 :=
    Reaches.store (ctx := ctx) (base := .slot b) (offset := p) (src := lo) at0
      (by
        rw [wBytes, hw32.2.1]
        exact
          writable_within (start := 0) (len := 4) writable (by simp [Ty.size, Ty.shape, hw32.2.2]))
  have s2 :=
    Reaches.store (ctx := ctx) (st :=
      { fst with
        mem :=
          fst.mem.writeNat ((fst.frame.slots b).toNat + p) width.bytes (lo.eval fst.frame).toNat })
      (base := .slot b) (offset := p + width.bytes) (src := hi) at4
      (by
        rw [wBytes, hw32.2.1, Memory.writeNat, writable_writeBytes]
        exact
          writable_within (start := 4) (len := 4) writable (by simp [Ty.size, Ty.shape, hw32.2.2]))
  refine
    ⟨_, Reaches.seqs_cons (by simpa [wBytes] using s1) (by simpa [wBytes, seqs] using s2), _, by
      have hAd := info.admits
      simp [Ty.encodeIn, Ty.encode, Ty.admits] at hAd ⊢
      exact ⟨hAd, rfl⟩, ?_⟩
  rw [at0, hw32.2.1, info.loEq, info.hiEq, hw32.2.2]
  have hLoMod : w.val % 2 ^ width.bits = w.val % 2 ^ 32 := by rw [hw32.1]
  have hHiDiv : w.val / 2 ^ width.bits = w.val / 2 ^ 32 := by rw [hw32.1]
  rw [hLoMod, hHiDiv, writeNat_wide_halves hw32.1 fst.mem ((fst.frame.slots b).toNat + p) w.val hLt]
  exact OnlyFresh.refl _ _

/-- Proves `copy` of a word operand into memory leaves what `Stored` requires. -/
private theorem copy_mem_word {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc}
    {op : Flat.Operand} {b p : Nat}
    (ready : CopyReady homeOf alloc mid fst ty v (.word op) (.mem b p))
    (lowered : copy width ty (.word op) (.mem b p) mid = .ok (code, after)) :
    ∃ fst', Reaches ctx code fst fst' ∧ Stored homeOf alloc ty v fst fst' (.mem b p) := by
  obtain ⟨rBytes, stepBytes⟩ := BindStep.of_bind lowered
  obtain ⟨hK, -⟩ := wordBytes_ok stepBytes.first
  obtain ⟨rAcc, stepAcc⟩ := BindStep.of_bind stepBytes.next
  obtain ⟨wBytes, -⟩ := accessOf_ok stepAcc.first
  obtain ⟨rfl, -⟩ := M.pure_ok.1 stepAcc.next
  rw [hK] at wBytes
  have pos : 0 < ty.size width := by
    rw [← wBytes]
    exact Width.bytes_pos rAcc.val
  obtain ⟨admits, hWordEx⟩ := ready.holds
  obtain ⟨w, word, opWord⟩ := hWordEx
  obtain ⟨fitsDst, writable⟩ := ready.room b p rfl pos
  have at_ := effectiveAddr_of_fits (word := fst.frame.slots b) pos fitsDst
  have writableAcc : fst.mem.writable ((fst.frame.slots b).toNat + p) rAcc.val.bytes = true := by
    rw [wBytes]
    exact writable
  refine
    ⟨_, Reaches.store (ctx := ctx) (base := .slot b) (offset := p) (src := op) at_ writableAcc, _,
      encodeIn_word admits word, ?_⟩
  have hLe : ty.size width ≤ width.bits / 8 := by
    rw [← wBytes]
    rcases width.valid with hw | hw <;> cases hAcc : rAcc.val <;> simp [Flat.Width.bytes, hw]
    rw [hAcc] at wBytes
    cases ty <;> cases v <;>
      simp [Ty.admits, wordOf, Ty.size, Ty.shape, Scalar.bytes, Width.bytes, hw,
        Flat.Width.bytes] at admits word wBytes
    obtain ⟨rfl, -⟩ := admits
    cases ‹Scalar› <;> simp at word wBytes <;> omega
  rw [Memory.writeNat, at_, opWord, wBytes, BitVec.toNat_ofNat,
    natBytes_mod width.bits width.valid w _ hLe]
  exact OnlyFresh.refl _ _

/-- Proves `copy` from memory to memory leaves what `Stored` requires with bounded work charge. -/
private theorem copy_mem_mem {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc} {a o b p : Nat}
    (ready : CopyReady homeOf alloc mid fst ty v (.mem a o) (.mem b p))
    (lowered : copy width ty (.mem a o) (.mem b p) mid = .ok (code, after)) :
    ∃ fst' charged,
      CopyStoredOutcome ctx homeOf alloc mid after code ty v fst fst' (.mem b p) charged := by
  obtain ⟨bytes, memSrc⟩ := MemSrcInfo.of_srcAt ready.holds
  have len := Ty.encodeIn_length width homeOf ty v bytes memSrc.enc
  by_cases zero : ty.size width = 0
  · obtain rfl : bytes = [] := List.eq_nil_of_length_eq_zero (len.trans zero)
    have hp0 : pieces width.bytes 0 = [] := by
      rcases width.valid with hw | hw <;> simp [Width.bytes, hw, pieces]
    have hAfterFresh :
      (pure (seqs []) : M Flat.Stmt) { mid with nextSlot := mid.nextSlot + 1 } =
        .ok (code, after) := by
      have hLow := lowered
      simp only [copy, zero, copyBytes, Nat.zero_le, ↓reduceIte, hp0, List.flatMap_nil] at hLow
      exact freshSlot_bind_ok hLow
    obtain ⟨rfl, hAfter⟩ := M.pure_ok.1 hAfterFresh
    have hWorkLe : mid.work + 0 ≤ after.work := by
      rw [← hAfter]
      exact Nat.le_refl _
    refine ⟨fst, 0, hWorkLe, Reaches.skip fst, [], memSrc.enc, ?_⟩
    simpa [writeBytes_nil] using OnlyFresh.refl alloc fst
  · have pos : 0 < ty.size width := Nat.pos_of_ne_zero zero
    obtain ⟨fitsDst, writable⟩ := ready.room b p rfl pos
    have fitsSrc := memSrc.fits (by omega)
    rw [len] at fitsSrc
    have hRead : fst.mem.readBytes ((fst.frame.slots a).toNat + o) (ty.size width) = bytes := by
      rw [← len]
      exact memSrc.read
    have hReadable : fst.mem.readable ((fst.frame.slots a).toNat + o) (ty.size width) = true := by
      rw [← len]
      exact memSrc.readable
    let byteCopy : ByteCopy :=
      ⟨(fst.frame.slots a).toNat + o, (fst.frame.slots b).toNat + p, ty.size width, fst.mem⟩
    have hSrcFits : byteCopy.src + byteCopy.size ≤ 2 ^ width.bits := by
      dsimp only [byteCopy]
      omega
    have hDstFits : byteCopy.dst + byteCopy.size ≤ 2 ^ width.bits := by
      dsimp only [byteCopy]
      omega
    obtain ⟨fst', charged, hOut⟩ :=
      copyBytes_reaches (ctx := ctx) (slots := ⟨a, o, b, p⟩) (copy := byteCopy)
        (by simpa [copy, Width.bytes] using lowered)
        { bits := width.valid
          srcBelow := ready.srcBelow a (by simp [srcSlots])
          dstBelow := ready.destBelow b (by simp [destReads])
          ok := ⟨hSrcFits, hDstFits, hReadable, writable, ready.memApart a o b p rfl rfl⟩
          mem := rfl
          srcAt := rfl
          dstAt := rfl }
    refine ⟨fst', charged, hOut.1, hOut.2.1, bytes, memSrc.enc, ?_⟩
    simpa [ByteCopy.after, byteCopy, hRead, effectiveAddr_of_fits pos fitsDst] using
      hOut.2.2.mono ready.grows

/-- Proves `copy` into a slot destination leaves what `Stored` requires. -/
private theorem copy_stored_slot {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc} {n : Nat}
    (ready : CopyReady homeOf alloc mid fst ty v src (.slot n))
    (lowered : copy width ty src (.slot n) mid = .ok (code, after)) :
    ∃ fst', Reaches ctx code fst fst' ∧ Stored homeOf alloc ty v fst fst' (.slot n) := by
  cases src with
  | none =>
    obtain ⟨rfl, -⟩ := ready.holds
    have hFits := ready.fits
    simp [destFits, Ty.isWord] at hFits
  | pair _
  | wide _ _ => simp [copy, M.refuse_ok] at lowered
  | word op =>
    obtain ⟨rfl, -⟩ := M.pure_ok.1 lowered
    obtain ⟨admits, hWordEx⟩ := ready.holds
    obtain ⟨w, word, opWord⟩ := hWordEx
    exact
      ⟨_, Reaches.mov fst n op, op.eval fst.frame, OnlyFresh.refl _ _, admits, w, word, by
        simp [opWord]⟩
  | mem a o => exact copy_slot_mem ready lowered

/-- A copy that is not from memory to memory charges nothing and leaves what `Stored` says. -/
public theorem copy_stored_flat {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc}
    (ready : CopyReady homeOf alloc mid fst ty v src dest)
    (lowered : copy width ty src dest mid = .ok (code, after))
    (flat : ∀ a o b p, src = .mem a o → dest = .mem b p → False) :
    ∃ fst', Reaches ctx code fst fst' ∧ Stored homeOf alloc ty v fst fst' dest := by
  cases dest with
  | none =>
    obtain ⟨rfl, -⟩ := M.pure_ok.1 lowered
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _⟩
  | slot _ => exact copy_stored_slot ready lowered
  | pair _ =>
    cases src with
    | none =>
      obtain ⟨rfl, -⟩ := ready.holds
      have hFits := ready.fits
      simp [destFits, Ty.isWide] at hFits
    | word _ => simp [copy, M.refuse_ok] at lowered
    | wide _ _ => exact copy_pair_wide ready lowered
    | mem _ _ => exact copy_pair_mem ready lowered
    | pair _ => exact copy_pair_pair ready lowered
  | mem b p =>
    cases src with
    | none =>
      obtain ⟨rfl, -⟩ := M.pure_ok.1 lowered
      obtain ⟨rfl, rfl⟩ := ready.holds
      exact
        ⟨fst, Reaches.skip fst, [], by simp [Ty.encodeIn], by
          simpa [writeBytes_nil] using OnlyFresh.refl alloc fst⟩
    | pair _ =>
      cases srcAt_pair ready.holds with
      | slice _ _ hTy =>
        subst hTy
        exact absurd ready.fits (by simp [destFits])
      | wide _ info => exact copy_mem_wide (alloc := alloc) info (ready.room b p rfl) lowered
    | wide _ _ =>
      obtain ⟨_, info⟩ := WideSrcInfo.of_srcAt ready.holds
      exact copy_mem_wide (alloc := alloc) info (ready.room b p rfl) lowered
    | word _ => exact copy_mem_word ready lowered
    | mem a o => exact (flat a o b p rfl rfl).elim
  | wide _ _ =>
    cases src <;> simp [copy, M.pure_ok, M.refuse_ok] at lowered
    obtain ⟨rfl, -⟩ := ready.holds
    have hFits := ready.fits
    simp [destFits, Ty.isWide] at hFits

/-- `copy` leaves what `Stored` says, for every source and destination it accepts, at a cost
higher by the iterations of its word loop, which the allocation state counts. -/
public theorem copy_stored {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc}
    (ready : CopyReady homeOf alloc mid fst ty v src dest)
    (lowered : copy width ty src dest mid = .ok (code, after)) :
    ∃ fst' charged,
      CopyStoredOutcome ctx homeOf alloc mid after code ty v fst fst' dest charged := by
  cases src <;> cases dest
  case mem.mem => exact copy_mem_mem ready lowered
  all_goals
    obtain ⟨fst', reach, stored⟩ :=
      copy_stored_flat (ctx := ctx) ready lowered fun _a _o _b _p hs hd => by cases hs <;> cases hd
    exact ⟨fst', 0, (grows_copy width ty _ _ mid code after lowered).work, reach, stored⟩

/-! ## Finding an atom -/

/-- The cell of a variable in scope is at its index among the cells. -/
public theorem cellsOf_var {idx : Nat} {var : Var} (h : scope.vars[idx]? = some var) :
    (cellsOf run scope)[idx]? = some (varCell width run.dataAddr var) := by
  have hlt : idx < (scope.vars.map (varCell width run.dataAddr)).length := by
    simp [(List.getElem?_eq_some_iff.1 h).1]
  simp [cellsOf, List.getElem?_append_left hlt, h]

/-- What the code that finds an atom leaves, from `fst` to `fst'`. Proof-only evidence. -/
public structure AtomFound {width : Width} (run : Run width) (scope : Scope) (alloc mid : Alloc)
    (code : Flat.Stmt) (fst fst' : Flat.State width.bits) (ty : Ty) (v : Val) (src : Src) :
    Prop where
  /-- the code runs -/
  reach : Reaches run.flat code fst fst'
  /-- it changes only temporaries -/
  fresh : OnlyFresh alloc fst fst'
  /-- the source holds the value -/
  holds : SrcAt (homeIn run scope) fst' ty v src
  /-- the source's slots were allocated before `mid` -/
  below : ∀ n ∈ srcSlots src, n < mid.nextSlot
  /-- a slice's slots are a cell's -/
  pairCell : ∀ f, src = .pair f → ∃ c ∈ cellsOf run scope, f ∈ c.slots ∧ f + 1 ∈ c.slots
  /-- bytes in memory are a cell's whole bytes -/
  memCell :
    ∀ t o,
      src = .mem t o →
        ∃ (j : Nat) (c : Cell) (base : Nat),
          (cellsOf run scope)[j]? = some c ∧
            c.ty = ty ∧
            c.place = .mem base ∧ (0 < ty.size width → (fst'.frame.slots t).toNat + o = base)

/-- Packages an in-place atom source whose code is `.skip` into `AtomFound`. -/
private theorem atomFound_inPlace {alloc : Alloc} (holds : SrcAt (homeIn run scope) fst ty v src)
    (below : ∀ n ∈ srcSlots src, n < alloc.nextSlot)
    (pair : ∀ f, src = .pair f → ∃ c ∈ cellsOf run scope, f ∈ c.slots ∧ f + 1 ∈ c.slots)
    (notMem : ∀ t o, src ≠ .mem t o) :
    ∃ fst', AtomFound run scope alloc alloc .skip fst fst' ty v src :=
  ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, holds, below, pair, fun t o h =>
    absurd h (notMem t o)⟩

/-- Proves `atomSrc_found` for a scalar literal atom. -/
private theorem atomSrc_found_lit {alloc mid : Alloc} (inv : Inv run scope alloc st fst)
    {s : Scalar} {n : Nat} (lowered : atomSrc scope (.lit s n) alloc = .ok ((code, src, ty), mid))
    (value : (Atom.lit s n).eval width st.cells = some v) :
    ∃ fst', AtomFound run scope alloc mid code fst fst' ty v src := by
  simp only [atomSrc] at lowered
  simp only [Atom.eval] at value
  split at value <;> cases value
  rename_i nLt
  by_cases hWide : scope.width.bytes < s.bytes scope.width
  · simp only [hWide, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at lowered
    obtain ⟨hTriple, rfl⟩ := lowered
    obtain ⟨rfl, rfl, rfl⟩ := hTriple
    have hWideW : width.bytes < s.bytes width := by
      rw [← inv.scopeWidth]
      exact hWide
    have hw32 : width.bits = 32 := by
      rcases width.valid with hw | hw <;> cases s <;>
        simp [Scalar.bytes, Width.bytes, hw] at hWideW ⊢
    exact
      atomFound_inPlace
        ⟨s, n, rfl, rfl, hWideW, by simp [Ty.admits, nLt], by simp [Flat.Operand.eval, hw32], by
          simp [Flat.Operand.eval, hw32]⟩
        (by simp [srcSlots, operandSlots]) (by simp) (by simp)
  · simp only [hWide, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at lowered
    obtain ⟨hTriple, rfl⟩ := lowered
    obtain ⟨rfl, rfl, rfl⟩ := hTriple
    have hLe : s.bytes width ≤ width.bytes := by
      rw [← inv.scopeWidth]
      omega
    exact
      atomFound_inPlace ⟨by simp [Ty.admits, nLt], _, by simp [wordOf, inv.scopeWidth, hLe], rfl⟩
        (by simp [srcSlots]) (by simp) (by simp)

/-- Proves `atomSrc_found` for a wide scalar variable stored in a slot pair. -/
private theorem atomSrc_found_var_wide (inv : Inv run scope alloc st fst) :
    ∀ {mid : Alloc} {idx m : Nat} {var : Var} {code : Flat.Stmt} {src : Src} {ty : Ty} {val : Val},
      scope.vars[idx]? = some var →
        atomSrc scope (.var idx) alloc = .ok ((code, src, ty), mid) →
        (Atom.var idx).eval width st.cells = some val →
        var.home = .slot m →
        Ty.isWide scope.width var.ty = true →
        ∃ fst', AtomFound run scope alloc mid code fst fst' ty val src := by
  intro mid idx m var code src ty val lookup lowered value homeEq hWide
  have cell := cellsOf_var (run := run) lookup
  have holds := inv.cells.2 idx _ _ cell value
  have slotBelow : ∀ n ∈ (varCell width run.dataAddr var).slots, n < alloc.nextSlot := fun n h =>
    (inv.allocated.slots n (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? cell, h⟩)).1
  simp only [atomSrc, varSrc, lookup, homeEq, hWide, ↓reduceIte, M.pure_ok,
    Prod.mk.injEq] at lowered
  obtain ⟨hTriple, hMid⟩ := lowered
  obtain ⟨hCode, hSrcEq, hTyOut⟩ := hTriple
  cases hTyEq : var.ty <;> simp [hTyEq, Ty.isWide] at hWide
  rename_i s'
  have hWideW : Ty.isWide width (.scalar s') = true := by simp [Ty.isWide, ← inv.scopeWidth, hWide]
  rw [show varCell width run.dataAddr var = ⟨.scalar s', .pair m, var.writable⟩ by
      simp [varCell, homeEq, hTyEq, hWideW]] at holds
  cases hValEq : val <;> simp [Holds, hValEq] at holds
  rename_i n
  obtain ⟨rfl, hWideHolds⟩ := holds
  have hInfo :
    WideSrcInfo width fst.frame (.scalar s') (.scalar s' n) (.slot m) (.slot (m + 1)) ⟨s', n⟩ := by
    revert hWideHolds
    simpa only [and_imp, Flat.Operand.eval] using
      @WideSrcInfo.mk width fst.frame (.scalar s') (.scalar s' n) (.slot m) (.slot (m + 1)) ⟨s', n⟩
        rfl rfl
  have hSrc :
    SrcAt (homeIn run scope) fst (.scalar s') (.scalar s' n) (.wide (.slot m) (.slot (m + 1))) :=
    ⟨s', n, rfl, rfl, hInfo.wide, hInfo.admits, hInfo.loEq, hInfo.hiEq⟩
  rw [← hMid, ← hCode, ← hSrcEq, ← hTyOut, hTyEq]
  dsimp only
  exact
    atomFound_inPlace hSrc
      (fun k hk =>
        slotBelow k
          (by
            simp only [srcSlots, operandSlots, List.mem_append, List.mem_singleton] at hk
            rcases hk with rfl | rfl <;> simp [varCell, homeEq, hTyEq, hWideW, Cell.slots]))
      (by simp) (by simp)

/-- Proves `atomSrc_found` for a variable stored in a slot or slot pair. -/
private theorem atomSrc_found_var_slot (inv : Inv run scope alloc st fst) :
    ∀ {mid : Alloc} {idx m : Nat} {var : Var} {code : Flat.Stmt} {src : Src} {ty : Ty} {val : Val},
      scope.vars[idx]? = some var →
        atomSrc scope (.var idx) alloc = .ok ((code, src, ty), mid) →
        (Atom.var idx).eval width st.cells = some val →
        var.home = .slot m → ∃ fst', AtomFound run scope alloc mid code fst fst' ty val src := by
  intro mid idx m var code src ty val lookup lowered value homeEq
  by_cases hWide : Ty.isWide scope.width var.ty = true
  · exact atomSrc_found_var_wide inv lookup lowered value homeEq hWide
  · have cell := cellsOf_var (run := run) lookup
    have holds := inv.cells.2 idx _ _ cell value
    have slotBelow : ∀ n ∈ (varCell width run.dataAddr var).slots, n < alloc.nextSlot := fun n h =>
      (inv.allocated.slots n (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? cell, h⟩)).1
    simp only [atomSrc, varSrc, lookup, homeEq] at lowered
    have hw' : Ty.isWide scope.width var.ty = false := Bool.eq_false_iff.mpr hWide
    have hwW : Ty.isWide width var.ty = false := by simpa only [inv.scopeWidth] using hw'
    cases hTy : var.ty
    case slice e el =>
      simp only [hTy, M.pure_ok, Prod.mk.injEq] at lowered
      obtain ⟨hTriple, hMid⟩ := lowered
      obtain ⟨hCode, hSrcEq, hTyOut⟩ := hTriple
      rw [show varCell width run.dataAddr var = ⟨.slice e el, .pair m, var.writable⟩ by
          simp [varCell, homeEq, hTy, Ty.isWide]] at holds slotBelow cell
      rw [← hMid, ← hCode, ← hSrcEq, ← hTyOut]
      exact
        atomFound_inPlace holds (fun n h => slotBelow n (by simpa [Cell.slots, srcSlots] using h))
          (fun f h => by
            cases h
            exact ⟨_, List.mem_of_getElem? cell, by simp [Cell.slots]⟩)
          (fun _ _ h => nomatch h)
    all_goals
      simp only [hTy] at lowered hw' hwW
      simp only [hw', M.pure_ok, Prod.mk.injEq] at lowered
      obtain ⟨hTriple, hMid⟩ := lowered
      obtain ⟨hCode, hSrcEq, hTyOut⟩ := hTriple
      rw [show varCell width run.dataAddr var = ⟨var.ty, .slot m, var.writable⟩ by
          simp [varCell, homeEq, hTy, hwW],
        hTy] at holds
      rw [show varCell width run.dataAddr var = ⟨var.ty, .slot m, var.writable⟩ by
          simp [varCell, homeEq, hTy, hwW]] at slotBelow
      rw [← hMid, ← hCode, ← hSrcEq, ← hTyOut]
      exact
        atomFound_inPlace holds (fun n h => slotBelow n (by simpa [Cell.slots, srcSlots] using h))
          (by simp) (by simp)

/-- Proves `atomSrc_found` for a variable stored in the stack frame. -/
private theorem atomSrc_found_var_frame (inv : Inv run scope alloc st fst) :
    ∀ {mid : Alloc} {idx off : Nat} {var : Var} {code : Flat.Stmt} {src : Src} {ty : Ty}
      {val : Val},
      scope.vars[idx]? = some var →
        atomSrc scope (.var idx) alloc = .ok ((code, src, ty), mid) →
        (Atom.var idx).eval width st.cells = some val →
        var.home = .frame off → ∃ fst', AtomFound run scope alloc mid code fst fst' ty val src := by
  intro mid idx off var code src ty val lookup lowered value homeEq
  have cell := cellsOf_var (run := run) lookup
  have holds := inv.cells.2 idx _ _ cell value
  simp only [atomSrc, varSrc, lookup, homeEq] at lowered
  have hAfterFresh := freshSlot_bind_ok lowered
  obtain ⟨hTriple, hMid⟩ := M.pure_ok.1 hAfterFresh
  simp only [Prod.mk.injEq] at hTriple
  obtain ⟨hCode, hSrcEq, hTyOut⟩ := hTriple
  rw [show varCell width run.dataAddr var = ⟨var.ty, .mem (run.dataAddr + off), var.writable⟩ by
      simp [varCell, homeEq]] at holds cell
  obtain ⟨bytes, enc, read⟩ := holds
  have len := Ty.encodeIn_length width _ _ val bytes enc
  obtain ⟨fits, readable, -⟩ :=
    inv.spans _ (List.mem_of_getElem? cell) ⟨run.dataAddr + off, var.ty.size width, var.writable⟩
      rfl
  simp only at len fits readable
  have toNat :
    0 < bytes.length →
      ((fst.frame.set alloc.nextSlot (BitVec.ofNat width.bits (fst.frame.dataAddr + off))).slots
            alloc.nextSlot).toNat =
        run.dataAddr + off :=
    fun pos => by
    simp only [Frame.set_slots, ↓reduceIte, inv.dataAddr, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [← hMid, ← hCode, ← hSrcEq, ← hTyOut]
  refine
    ⟨_, Reaches.frameAddr fst _ off, OnlyFresh.set (Nat.le_refl _) _,
      ⟨bytes, enc, fun pos => by
        rw [toNat pos]
        omega, ?_, ?_⟩,
      by simp [srcSlots], by simp, fun t o h => ?_⟩
  · rcases Nat.eq_zero_or_pos bytes.length with z | p
    · simp [z, Memory.readable]
    · rw [toNat p, len]
      exact readable
  · rcases Nat.eq_zero_or_pos bytes.length with z | p
    · rw [List.eq_nil_of_length_eq_zero z]
      simp [Memory.readBytes]
    · rw [toNat p, Nat.add_zero]
      exact read
  · cases h
    refine ⟨idx, _, _, cell, rfl, rfl, fun pos => ?_⟩
    rw [toNat (by omega)]
    rfl

/-- The code that finds an atom leaves its value where `AtomFound` says. -/
public theorem atomSrc_found {alloc mid : Alloc} (inv : Inv run scope alloc st fst) {a : Atom}
    (lowered : atomSrc scope a alloc = .ok ((code, src, ty), mid))
    (value : a.eval width st.cells = some v) :
    ∃ fst', AtomFound run scope alloc mid code fst fst' ty v src := by
  cases a with
  | unit =>
    obtain ⟨hTriple, rfl⟩ := M.pure_ok.1 lowered
    obtain ⟨rfl, rfl, rfl⟩ := hTriple
    cases value
    exact atomFound_inPlace ⟨rfl, rfl⟩ (by simp [srcSlots]) (by simp) (by simp)
  | lit s n => exact atomSrc_found_lit inv lowered value
  | var idx =>
    simp only [Atom.eval] at value
    cases hv : scope.vars[idx]? with
    | none => simp [atomSrc, varSrc, hv] at lowered
    | some var =>
      cases hHome : var.home with
      | none =>
        have cell := cellsOf_var (run := run) hv
        have holds := inv.cells.2 idx _ _ cell value
        simp only [atomSrc, varSrc, hv, hHome, M.pure_ok, Prod.mk.injEq] at lowered
        obtain ⟨hTriple, rfl⟩ := lowered
        obtain ⟨rfl, rfl, rfl⟩ := hTriple
        simp only [varCell, hHome, Holds] at holds
        exact atomFound_inPlace holds (by simp [srcSlots]) (by simp) (by simp)
      | slot m => exact atomSrc_found_var_slot inv hv lowered value hHome
      | frame off => exact atomSrc_found_var_frame inv hv lowered value hHome

/-! ## Destinations a copy can write -/

/-- The home of a path one step longer is the step's part of the path's home. -/
public theorem homeIn_snoc (h : homeIn run scope path = some home) (k : Nat) :
    homeIn run scope { path with sel := path.sel ++ [k] } =
      (selAddr width home.ty home.addr [k]).map fun f => ⟨f.1, f.2, home.writable⟩ := by
  unfold homeIn pathHome at h ⊢
  split at h
  · next hcell =>
      obtain ⟨found, sel, rfl⟩ := Option.map_eq_some_iff.1 h
      simp [hcell, selAddr_append, sel]
  · simp at h

/-- A path's home lies inside its root cell in memory. Proof-only evidence. -/
public abbrev HomeInWithin {width : Width} (run : Run width) (scope : Scope) (home : PathHome)
    (j : Nat) (ty₀ : Ty) (base : Nat) : Prop :=
  (cellsOf run scope)[j]? = some ⟨ty₀, .mem base, home.writable⟩ ∧
    base ≤ home.addr ∧ home.addr + home.ty.size width ≤ base + ty₀.size width

/-- A path's home lies inside the bytes of its root cell, which lives in memory. -/
public theorem homeIn_within (h : homeIn run scope path = some home) :
    ∃ (j : Nat) (ty₀ : Ty) (base : Nat), HomeInWithin run scope home j ty₀ base := by
  obtain ⟨ty₀, base, hCellSel⟩ := homeIn_cell h
  have hBounds := selAddr_within width path.sel ty₀ base home.addr home.ty hCellSel.2
  exact ⟨_, ty₀, base, (cellAt_index hCellSel.1).2, hBounds.1, hBounds.2⟩

/-- Location data of a root cell in memory. This is data. -/
public structure MemRootData where
  /-- cell index in `cellsOf run scope` -/
  idx : Nat
  /-- type of the root cell -/
  rootTy : Ty
  /-- base address of the root cell -/
  base : Nat

/-- Proof that a path's home lies inside `root`. Proof-only evidence. -/
public structure RootMemCell (width : Width) (run : Run width) (scope : Scope) (home : PathHome)
    (root : MemRootData) : Prop where
  /-- lookup yields the root cell -/
  cell : (cellsOf run scope)[root.idx]? = some ⟨root.rootTy, .mem root.base, home.writable⟩
  /-- path address starts at or after `root.base` -/
  lo : root.base ≤ home.addr
  /-- path bytes end within the root cell -/
  hi : home.addr + home.ty.size width ≤ root.base + root.rootTy.size width

/-- Packages `homeIn_within` into a named `RootMemCell`. -/
public theorem RootMemCell.of_homeIn (h : homeIn run scope path = some home) :
    ∃ root, RootMemCell width run scope home root := by
  obtain ⟨idx, rootTy, hTail⟩ := homeIn_within h
  obtain ⟨base, hWithin⟩ := hTail
  refine ⟨⟨idx, rootTy, base⟩, ?_⟩
  revert hWithin
  simpa only [and_imp] using @RootMemCell.mk width run scope home ⟨idx, rootTy, base⟩

/-- A destination in memory does not wrap and its bytes may be written. -/
public theorem DestOk.room {a o : Nat} (ready : StoreReady run scope alloc st fst ty (.mem a o))
    (pos : 0 < ty.size width) :
    (fst.frame.slots a).toNat + o + ty.size width ≤ 2 ^ width.bits ∧
      fst.mem.writable ((fst.frame.slots a).toNat + o) (ty.size width) = true := by
  obtain ⟨inv, dest, fits⟩ := ready
  have at_ : effectiveAddr (fst.frame.slots a) o = (fst.frame.slots a).toNat + o :=
    effectiveAddr_ofNat (dest.noWrap a o rfl pos) rfl
  obtain ⟨lo, hi, -⟩ := dest.fresh.2 _ rfl _ rfl pos
  simp only [at_] at lo hi
  have top := Nat.le_trans inv.allocated.top fits
  have blockEnd := inv.runOk.blockEnd
  exact ⟨by omega, (frame_access inv.regions lo (by omega)).2⟩

/-- A place's home in memory does not wrap and its bytes may be written. -/
public theorem PlaceDest.room {a o : Nat} (inv : Inv run scope alloc st fst)
    (dest : PlaceDest run scope alloc fst ty (.mem a o) path) (pos : 0 < ty.size width) :
    (fst.frame.slots a).toNat + o + ty.size width ≤ 2 ^ width.bits ∧
      fst.mem.writable ((fst.frame.slots a).toNat + o) (ty.size width) = true := by
  obtain ⟨_, home, at'⟩ := dest.home.1
  rw [← at' pos, effectiveAddr_ofNat (dest.noWrap a o rfl pos) rfl] at home
  obtain ⟨root, hRoot⟩ := RootMemCell.of_homeIn home
  obtain ⟨end_, -, writable⟩ :=
    inv.spans _ (List.mem_of_getElem? hRoot.cell) ⟨root.base, root.rootTy.size width, true⟩ rfl
  have hLo := hRoot.lo
  have hHi := hRoot.hi
  simp only at end_ hHi hLo writable
  have within :=
    writable_within (writable trivial).1 (start := (fst.frame.slots a).toNat + o - root.base)
      (len := ty.size width) (by omega)
  rw [Nat.add_sub_cancel' hLo] at within
  exact ⟨by omega, within⟩

/-- Fresh storage in memory for a value of type `ty` shares no byte with as many bytes inside a
path's home, which lies inside a cell. -/
public theorem DestOk.freshApart {b p : Nat} (dest : DestOk run scope alloc fst ty (.mem b p))
    (h : homeIn run scope path = some home) {y : Nat}
    (inside : home.addr ≤ y ∧ y + ty.size width ≤ home.addr + home.ty.size width) :
    y + ty.size width ≤ (fst.frame.slots b).toNat + p ∨
      (fst.frame.slots b).toNat + p + ty.size width ≤ y := by
  rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
  · omega
  obtain ⟨root, hRoot⟩ := RootMemCell.of_homeIn h
  have hDisj :=
    (dest.fresh.2 _ rfl _ rfl pos).2.2 _ (List.mem_of_getElem? hRoot.cell)
      ⟨root.base, root.rootTy.size width, home.writable⟩ (by simp [Cell.span])
  have eff : effectiveAddr (fst.frame.slots b) p = (fst.frame.slots b).toNat + p :=
    effectiveAddr_ofNat (dest.noWrap b p rfl pos) rfl
  have hLo := hRoot.lo
  have hHi := hRoot.hi
  simp only [eff, Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hDisj hLo hHi
  omega

/-- A whole cell in memory is the home of the path to its level. -/
private theorem homeIn_whole {j : Nat} {c : Cell} {x : Nat}
    (cell : (cellsOf run scope)[j]? = some c) (place : c.place = .mem x) :
    homeIn run scope ⟨(cellsOf run scope).length - 1 - j, []⟩ = some ⟨x, c.ty, c.writable⟩ := by
  have lt := (List.getElem?_eq_some_iff.1 cell).1
  obtain ⟨ty, _, w⟩ := c
  simp only at place
  subst place
  simp [homeIn, pathHome, cellAt,
    show (cellsOf run scope).length - 1 - j < (cellsOf run scope).length by omega,
    show (cellsOf run scope).length - 1 - ((cellsOf run scope).length - 1 - j) = j by omega, cell,
    selAddr]

/-- Where a value to be copied is found: the source holds it in slots allocated before `mid`, a
slice in a cell's two slots, and bytes in memory at a path's home of the value's type.
Proof-only evidence. -/
public structure SrcOk {width : Width} (run : Run width) (scope : Scope) (mid : Alloc)
    (fst : Flat.State width.bits) (ty : Ty) (v : Val) (src : Src) : Prop where
  /-- the source holds the value -/
  holds : SrcAt (homeIn run scope) fst ty v src
  /-- the source's slots were allocated before `mid` -/
  below : ∀ n ∈ srcSlots src, n < mid.nextSlot
  /-- a slice's slots are a cell's -/
  pairCell : ∀ f, src = .pair f → ∃ c ∈ cellsOf run scope, f ∈ c.slots ∧ f + 1 ∈ c.slots
  /-- bytes in memory are a path's home of the type -/
  memHome :
    ∀ t o,
      src = .mem t o →
        ∃ path home,
          homeIn run scope path = some home ∧
            home.ty = ty ∧ (0 < ty.size width → (fst.frame.slots t).toNat + o = home.addr)

/-- A found value can be copied to a destination that may receive it. -/
public theorem SrcOk.copyReady {mid : Alloc} (found : SrcOk run scope mid fst ty v src)
    (ready : StoreReady run scope mid st fst ty dest)
    (pairApart :
      (∀ lo hi g, src = .wide lo hi → dest = .pair g → hi ≠ .slot g) ∧
        (∀ a o g, src = .mem a o → dest = .pair g → a ≠ g)) :
    CopyReady (homeIn run scope) mid mid fst ty v src dest
    where
  grows := Nat.le_refl _
  holds := found.holds
  srcBelow := found.below
  destBelow := ready.dest.reads
  fits := ready.dest.fits
  room b p h pos := by
    subst h
    exact DestOk.room ready pos
  pairApart :=
    ⟨fun f g hs hd => by
      subst hs hd
      obtain ⟨c, mem, hSlots⟩ := found.pairCell f rfl
      intro eq
      subst eq
      exact ready.dest.fresh.1 (f + 1) (by simp [destSlots]) c mem hSlots.2, pairApart.1,
      pairApart.2⟩
  memApart t o b p hs hd := by
    subst hd
    obtain ⟨path, home, hHome⟩ := found.memHome t o hs
    rcases Nat.eq_zero_or_pos (home.ty.size width) with zero | pos
    · rw [← hHome.2.1]
      omega
    · have hTyEq := hHome.2.1
      subst hTyEq
      rw [hHome.2.2 pos]
      exact .imp_right .inl (ready.dest.freshApart hHome.1 ⟨Nat.le_refl _, Nat.le_refl _⟩)

/-- A found atom can be copied to a destination that may receive its value. -/
public theorem AtomFound.copyReady {alloc mid : Alloc} {fst fst' : Flat.State width.bits}
    (found : AtomFound run scope alloc mid code fst fst' ty v src)
    (ready : StoreReady run scope mid st fst' ty dest)
    (pairApart :
      (∀ lo hi g, src = .wide lo hi → dest = .pair g → hi ≠ .slot g) ∧
        (∀ a o g, src = .mem a o → dest = .pair g → a ≠ g)) :
    CopyReady (homeIn run scope) mid mid fst' ty v src dest :=
  SrcOk.copyReady
    ⟨found.holds, found.below, found.pairCell, fun t o hs => by
      obtain ⟨j, c, hCell⟩ := found.memCell t o hs
      obtain ⟨base, hLook, hRest⟩ := hCell
      obtain ⟨hTy, hPl, hAddr⟩ := hRest
      exact ⟨_, _, homeIn_whole hLook hPl, hTy, hAddr⟩⟩
    ready pairApart

/-- Preserves `OnlyFresh` when updating the same slot to the same word in both states. -/
private theorem onlyFresh_set_both {f f₁ : Flat.State width.bits} (fresh : OnlyFresh alloc f f₁)
    (slot : Nat) (word : Word width.bits) :
    OnlyFresh alloc { f with frame := f.frame.set slot word }
      { f₁ with frame := f₁.frame.set slot word } :=
  ⟨fun m lt => by simp [fresh.slots m lt], fresh.dataAddr, fresh.mem, fresh.world, fresh.cost⟩

/-- Prepends a fresh prefix to a wide-destination `Stored` relation. -/
private theorem stored_prefix_wide {fst fst₁ fst₂ : Flat.State width.bits} {nlo nhi : Nat}
    (fresh : OnlyFresh alloc fst fst₁)
    (h : Stored homeOf alloc ty v fst₁ fst₂ (.wide (.slot nlo) (.slot nhi))) :
    Stored homeOf alloc ty v fst fst₂ (.wide (.slot nlo) (.slot nhi)) := by
  obtain ⟨d, info⟩ := h
  exact
    ⟨d,
      { info with
        fresh :=
          (onlyFresh_set_both (onlyFresh_set_both fresh nlo d.wordLo) nhi d.wordHi).trans
            info.fresh }⟩

/-- Code that changes only temporaries, then storing code, leave together what `Stored` says. -/
public theorem Stored.prefix {fst fst₁ fst₂ : Flat.State width.bits}
    (fresh : OnlyFresh alloc fst fst₁) (reads : ∀ n ∈ destReads dest, n < alloc.nextSlot)
    (h : Stored homeOf alloc ty v fst₁ fst₂ dest) : Stored homeOf alloc ty v fst fst₂ dest := by
  cases dest with
  | none => exact fresh.trans h
  | slot n =>
    obtain ⟨w, after, holds⟩ := h
    exact ⟨w, (onlyFresh_set_both fresh n w).trans after, holds⟩
  | pair n =>
    obtain ⟨w₁, w₂, hPair⟩ := h
    exact
      ⟨w₁, w₂, (onlyFresh_set_both (onlyFresh_set_both fresh n w₁) (n + 1) w₂).trans hPair.1,
        hPair.2⟩
  | mem a o =>
    obtain ⟨bytes, enc, after⟩ := h
    have aSame := fresh.slots a (reads a (by simp [destReads]))
    refine ⟨bytes, enc, OnlyFresh.trans ?_ after⟩
    exact ⟨fresh.slots, fresh.dataAddr, by simp [aSame, fresh.mem], fresh.world, fresh.cost⟩
  | wide lo hi =>
    cases lo <;> cases hi <;> (try exact False.elim h)
    exact stored_prefix_wide fresh h

/-- Proof obligations for `toDest_stored`. This is proof-only evidence. -/
public structure ToDestOk {width : Width} (run : Run width) (scope : Scope) (mid after : Alloc)
    (make : Nat → Flat.Stmt) (word : Nat) (v : Val) (fst : Flat.State width.bits) (ty : Ty)
    (dest : Dest) (code : Flat.Stmt) : Prop where
  /-- the value is admitted by its type -/
  admits : ty.admits width v = true
  /-- the value encodes as machine word `word` -/
  isWord : wordOf width (homeIn run scope) ty v = some word
  /-- `make t` computes `word` into slot `t` -/
  makes :
    ∀ t,
      Reaches run.flat (make t) fst
        { fst with frame := fst.frame.set t (BitVec.ofNat width.bits word) }
  /-- `toDest` lowered to `(code, after)` -/
  lowered : toDest width ty dest make mid = .ok (code, after)

/-- `toDest` stores the word that `make` computes at the destination. -/
public theorem toDest_stored {mid after : Alloc} {make : Nat → Flat.Stmt} {word : Nat}
    (ready : StoreReady run scope mid st fst ty dest)
    (ok : ToDestOk run scope mid after make word v fst ty dest code) :
    ∃ fst', Reaches run.flat code fst fst' ∧ Stored (homeIn run scope) mid ty v fst fst' dest := by
  have lowered := ok.lowered
  cases dest with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _⟩
  | slot n =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    exact ⟨_, ok.makes n, _, OnlyFresh.refl _ _, ok.admits, word, ok.isWord, by simp⟩
  | pair _
  | wide _ _ =>
    simp only [toDest] at lowered
    obtain ⟨_, hStep⟩ := BindStep.of_bind (freshSlot_bind_ok lowered)
    have hCopy := hStep.first
    simp [copy] at hCopy
  | mem b p =>
    simp only [toDest] at lowered
    obtain ⟨rCopy, hStep⟩ := BindStep.of_bind (freshSlot_bind_ok lowered)
    obtain ⟨rfl, -⟩ := M.pure_ok.1 hStep.next
    let fst₁ : Flat.State width.bits :=
      { fst with frame := fst.frame.set mid.nextSlot (BitVec.ofNat width.bits word) }
    have fresh : OnlyFresh mid fst fst₁ := OnlyFresh.set (Nat.le_refl _) _
    have bBelow : b < mid.nextSlot := ready.dest.reads b (by simp [destReads])
    obtain ⟨fst₂, reach, stored⟩ :=
      copy_stored_flat (ctx := run.flat) (alloc := mid) (fst := fst₁) (src :=
        .word (.slot mid.nextSlot))
        { grows := by simp
          holds := ⟨ok.admits, word, ok.isWord, by simp [fst₁, Flat.Operand.eval]⟩
          srcBelow := by simp [srcSlots]
          destBelow := fun n h => by
            simp only [destReads, List.mem_singleton] at h
            subst h
            simp
            omega
          fits := ready.dest.fits
          room := fun a o h pos => by
            cases h
            rw [fresh.slots b bBelow]
            exact DestOk.room ready pos
          pairApart := ⟨nofun, nofun, nofun⟩
          memApart := nofun } hStep.first nofun
    exact ⟨fst₂, (ok.makes _).seq reach, Stored.prefix fresh (by simp [destReads, bBelow]) stored⟩

/-- Any slots in `atomWide`'s result operands were allocated before it finished. -/
public theorem atomWide_below {alloc after : Alloc} (inv : Inv run scope alloc st fst) {a : Atom}
    {lo hi : Flat.Operand} (value : a.eval width st.cells = some v)
    (lowered : atomWide scope a alloc = .ok ((code, lo, hi), after)) :
    ∀ n ∈ operandSlots lo ++ operandSlots hi, n < after.nextSlot := by
  simp only [atomWide] at lowered
  obtain ⟨rSrc, stepSrc⟩ := BindStep.of_bind lowered
  obtain ⟨_, found⟩ := atomSrc_found inv stepSrc.first value
  cases hSrc : rSrc.val.2.1 with
  | wide lo' hi' =>
    have hNext := stepSrc.next
    simp only [hSrc] at hNext
    obtain ⟨hTriple, rfl⟩ := M.pure_ok.1 hNext
    obtain ⟨rfl, rfl, rfl⟩ := hTriple
    intro n hn
    exact found.below n (by simpa [hSrc, srcSlots] using hn)
  | mem addr off =>
    have hNext := stepSrc.next
    simp only [hSrc] at hNext
    have hFresh1 := freshSlot_bind_ok hNext
    have hFresh2 := freshSlot_bind_ok hFresh1
    obtain ⟨_, stepAcc⟩ := BindStep.of_bind hFresh2
    obtain ⟨hTriple, hAfter⟩ := M.pure_ok.1 stepAcc.next
    obtain ⟨rfl, rfl, rfl⟩ := hTriple
    have hAccAlloc := (accessOf_ok stepAcc.first).2
    intro n hn
    simp only [operandSlots, List.mem_append, List.mem_singleton] at hn
    rw [← hAfter, hAccAlloc]
    rcases hn with rfl | rfl <;> simp <;> omega
  | none
  | word _
  | pair _ =>
    have hNext := stepSrc.next
    simp [hSrc, M.refuse_ok] at hNext

/-- Post-state obligation of `atomWide_word`: execution, freshness, and low/high word values.
Proof-only evidence. -/
public abbrev AtomWideRun {width : Width} (run : Run width) (alloc : Alloc) (code : Flat.Stmt)
    (lo hi : Flat.Operand) (n : Nat) (fst fst' : Flat.State width.bits) : Prop :=
  Reaches run.flat code fst fst' ∧
    OnlyFresh alloc fst fst' ∧
    lo.eval fst'.frame = BitVec.ofNat width.bits (n % 2 ^ width.bits) ∧
    hi.eval fst'.frame = BitVec.ofNat width.bits (n / 2 ^ width.bits)

/-- Proves the memory-load branch of `atomWide_word`. -/
private theorem atomWide_word_mem (inv : Inv run scope alloc st fst) :
    ∀ {mid after : Alloc} {fst₁ : Flat.State width.bits} {ty : Ty} {s : Scalar} {val addr off : Nat}
      {srcCode fullCode : Flat.Stmt} {lo hi : Flat.Operand},
      AtomFound run scope alloc mid srcCode fst fst₁ ty (.scalar s val) (.mem addr off) →
        alloc.nextSlot ≤ mid.nextSlot →
        width.bytes < s.bytes width →
        (do
              let r1 ← freshSlot
              let r2 ← freshSlot
              let w ← accessOf scope.width.bytes
              pure
                  (seqs
                      [srcCode, .load r1 w (.slot addr) off,
                        .load r2 w (.slot addr) (off + scope.width.bytes)],
                    .slot r1, .slot r2) :
              M (Flat.Stmt × Flat.Operand × Flat.Operand))
            mid =
          .ok ((fullCode, lo, hi), after) →
        ∃ fst', AtomWideRun run alloc fullCode lo hi val fst fst' := by
  intro mid after fst₁ ty s val addr off srcCode fullCode lo hi found grows wide rest
  have hFresh1 := freshSlot_bind_ok rest
  have hFresh2 := freshSlot_bind_ok hFresh1
  obtain ⟨rAcc, stepAcc⟩ := BindStep.of_bind hFresh2
  obtain ⟨wBytes, -⟩ := accessOf_ok stepAcc.first
  obtain ⟨hTriple, -⟩ := M.pure_ok.1 stepAcc.next
  simp only [Prod.mk.injEq] at hTriple
  obtain ⟨hFull, hLoEq, hHiEq⟩ := hTriple
  have info := WideMemReadInfo.of_srcAt wide found.holds
  have addrBelow : addr < mid.nextSlot := found.below addr (by simp [srcSlots])
  have hReach :=
    load_wide_mem_halves (ctx := run.flat) (dstLo := mid.nextSlot) (dstHi := mid.nextSlot + 1) info
      (by simpa only [inv.scopeWidth] using wBytes) (by omega)
  rw [← hFull, ← hLoEq, ← hHiEq]
  refine ⟨_, found.reach.seq (by simpa only [inv.scopeWidth] using hReach), ?_, ?_, ?_⟩
  · refine found.fresh.trans ⟨fun k hk => ?_, rfl, rfl, rfl, rfl⟩
    simp [Frame.set_slots, show k ≠ mid.nextSlot by omega, show k ≠ mid.nextSlot + 1 by omega]
  · simp [Flat.Operand.eval, Frame.set_slots]
  · simp [Flat.Operand.eval, Frame.set_slots]

/-- Inputs and outputs of an `atomWide` lowering step. This is data. -/
public structure AtomWideCall where
  /-- wide scalar atom -/
  atom : Atom
  /-- scalar type of the atom -/
  scalar : Scalar
  /-- numeric value of the atom -/
  val : Nat
  /-- lowered Flat code -/
  code : Flat.Stmt
  /-- low-word operand -/
  lo : Flat.Operand
  /-- high-word operand -/
  hi : Flat.Operand
  /-- allocator after `atomWide` -/
  after : Alloc

/-- Proof obligations for `atomWide_word`. This is proof-only evidence. -/
public structure AtomWideCallOk (width : Width) (scope : Scope) (alloc : Alloc) (st : State)
    (call : AtomWideCall) : Prop where
  /-- `atomWide` lowered to `(call.code, call.lo, call.hi)` and `call.after` -/
  lowered : atomWide scope call.atom alloc = .ok ((call.code, call.lo, call.hi), call.after)
  /-- atom evaluates to `(.scalar call.scalar call.val)` -/
  value : call.atom.eval width st.cells = some (.scalar call.scalar call.val)
  /-- scalar type is wider than one machine word -/
  wide : width.bytes < call.scalar.bytes width

/-- `atomWide` computes the low and high 32-bit words of a wide scalar atom. -/
public theorem atomWide_word (inv : Inv run scope alloc st fst) {call : AtomWideCall}
    (ok : AtomWideCallOk width scope alloc st call) :
    ∃ fst', AtomWideRun run alloc call.code call.lo call.hi call.val fst fst' := by
  have lowered := ok.lowered
  simp only [atomWide] at lowered
  obtain ⟨rSrc, stepSrc⟩ := BindStep.of_bind lowered
  obtain ⟨fst₁, found⟩ := atomSrc_found inv stepSrc.first ok.value
  cases hSrc : rSrc.val.2.1 with
  | wide lo' hi' =>
    have hNext := stepSrc.next
    simp only [hSrc] at hNext
    obtain ⟨hTriple, -⟩ := M.pure_ok.1 hNext
    simp only [Prod.mk.injEq] at hTriple
    rw [← hTriple.1, ← hTriple.2.1, ← hTriple.2.2]
    have hHolds := found.holds
    rw [hSrc] at hHolds
    obtain ⟨w, info⟩ := WideSrcInfo.of_srcAt hHolds
    have hVal := info.valEq
    injection hVal with _ hN
    rw [hN]
    exact ⟨fst₁, found.reach, found.fresh, info.loEq, info.hiEq⟩
  | mem addr off =>
    have hNext := stepSrc.next
    simp only [hSrc] at hNext
    have hFound :
      AtomFound run scope alloc rSrc.mid rSrc.val.1 fst fst₁ rSrc.val.2.2
        (.scalar call.scalar call.val) (.mem addr off) := by
      rw [← hSrc]
      exact found
    have grows₁ : alloc.nextSlot ≤ rSrc.mid.nextSlot :=
      (grows_atomSrc scope call.atom alloc rSrc.val rSrc.mid stepSrc.first).slots
    exact atomWide_word_mem inv hFound grows₁ ok.wide hNext
  | none
  | word _
  | pair _ =>
    have hNext := stepSrc.next
    simp [hSrc, M.refuse_ok] at hNext

/-- Post-state obligation of `toDestWide_stored`: bounded work charge, execution of the lowered
computation and copy, and the `Stored` relation at the destination. Proof-only evidence. -/
public abbrev ToDestWideOutcome {width : Width} (run : Run width) (scope : Scope)
    (mid after : Alloc) (code : Flat.Stmt) (s : Scalar) (n : Nat) (fst fst' : Flat.State width.bits)
    (dest : Dest) (charged : Nat) : Prop :=
  mid.work + charged ≤ after.work ∧
    Reaches run.flat code fst { fst' with cost := fst'.cost + charged } ∧
    Stored (homeIn run scope) mid (.scalar s) (.scalar s n) fst fst' dest

/-- Finishes `toDestWide_stored` once `make` has populated the two fresh result slots. -/
private theorem toDestWide_copy_step {mid afterMake after : Alloc} {s : Scalar} {n : Nat} :
    ∀ {fst fst₁ : Flat.State width.bits} {makeCode copyCode : Flat.Stmt} {charged : Nat},
      StoreReady run scope mid st fst (.scalar s) dest →
        width.bytes < s.bytes width →
        Ty.admits width (.scalar s) (.scalar s n) = true →
        mid.nextSlot + 2 ≤ afterMake.nextSlot →
        mid.work + charged ≤ afterMake.work →
        Reaches run.flat makeCode fst { fst₁ with cost := fst₁.cost + charged } →
        OnlyFresh mid fst fst₁ →
        fst₁.frame.slots mid.nextSlot = BitVec.ofNat width.bits (n % 2 ^ width.bits) →
        fst₁.frame.slots (mid.nextSlot + 1) = BitVec.ofNat width.bits (n / 2 ^ width.bits) →
        copy width (.scalar s) (.wide (.slot mid.nextSlot) (.slot (mid.nextSlot + 1))) dest
            afterMake =
          .ok (copyCode, after) →
        (∀ g, dest = .pair g → mid.nextSlot + 1 ≠ g) →
        ∃ fst' charged',
          ToDestWideOutcome run scope mid after (makeCode.seq copyCode) s n fst fst' dest
            charged' := by
  intro fst fst₁ makeCode copyCode charged ready wide admits hGslots hMadeWork hMakeReach fresh
    hLoEq hHiEq copyOk noOverlap
  have srcAtW :
    SrcAt (homeIn run scope) fst₁ (.scalar s) (.scalar s n)
      (.wide (.slot mid.nextSlot) (.slot (mid.nextSlot + 1))) :=
    ⟨s, n, rfl, rfl, wide, admits, by simp [Flat.Operand.eval, hLoEq], by
      simp [Flat.Operand.eval, hHiEq]⟩
  obtain ⟨fst₂, reach₂, stored⟩ :=
    copy_stored_flat (ctx := run.flat) (alloc := mid) (mid := afterMake) (fst := fst₁) (src :=
      .wide (.slot mid.nextSlot) (.slot (mid.nextSlot + 1)))
      { grows := by omega
        holds := srcAtW
        srcBelow := fun k hk => by
          simp only [srcSlots, operandSlots, List.mem_append, List.mem_singleton] at hk
          omega
        destBelow := fun k hk => by
          have hkMid := ready.dest.reads k hk
          omega
        fits := ready.dest.fits
        room := fun a o h pos => by
          have hReady := ready
          rw [h] at hReady
          have aBelow : a < mid.nextSlot := hReady.dest.reads a (by simp [destReads])
          rw [fresh.slots a aBelow, fresh.mem]
          exact DestOk.room hReady pos
        pairApart :=
          ⟨nofun, fun _ _ g hs hd => by
            cases hs
            intro eq
            injection eq with hEq
            exact noOverlap g hd hEq, nofun⟩
        memApart := nofun } copyOk nofun
  have workLe : mid.work + charged ≤ after.work := by
    have gw :=
      (grows_copy width (.scalar s) (.wide (.slot mid.nextSlot) (.slot (mid.nextSlot + 1))) dest
          afterMake copyCode after copyOk).work
    omega
  have reach₂' :
    Reaches run.flat copyCode { fst₁ with cost := fst₁.cost + charged }
      { fst₂ with cost := fst₂.cost + charged } := by
    simpa only [stored.cost] using reach₂.addCost charged
  exact ⟨fst₂, charged, workLe, hMakeReach.seq reach₂', Stored.prefix fresh ready.dest.reads stored⟩

/-- Proof obligations for `toDestWide_stored`. This is proof-only evidence. -/
public structure ToDestWideSpec {width : Width} (run : Run width) (mid after : Alloc)
    (make : Nat → Nat → M Flat.Stmt) (s : Scalar) (n : Nat) (fst : Flat.State width.bits)
    (dest : Dest) (code : Flat.Stmt) : Prop where
  /-- the scalar is wider than one machine word -/
  wide : width.bytes < s.bytes width
  /-- the scalar value is admitted by its type -/
  admits : Ty.admits width (.scalar s) (.scalar s n) = true
  /-- `make` populates two fresh result slots with the low and high limbs of `n` -/
  makes :
    ∀ rlo rhi a₀ a₁ mc,
      mid.nextSlot ≤ rlo →
        mid.nextSlot ≤ rhi →
        rlo < a₀.nextSlot →
        rhi < a₀.nextSlot →
        rlo ≠ rhi →
        make rlo rhi a₀ = .ok (mc, a₁) →
        ∃ (fst' : Flat.State width.bits) (charged : Nat),
          a₀.nextSlot ≤ a₁.nextSlot ∧
            a₀.work + charged ≤ a₁.work ∧
            Reaches run.flat mc fst { fst' with cost := fst'.cost + charged } ∧
            (∀ k < a₀.nextSlot, k ≠ rlo → k ≠ rhi → fst'.frame.slots k = fst.frame.slots k) ∧
            fst'.frame.dataAddr = fst.frame.dataAddr ∧
            fst'.mem = fst.mem ∧
            fst'.world = fst.world ∧
            fst'.cost = fst.cost ∧
            fst'.frame.slots rlo = BitVec.ofNat width.bits (n % 2 ^ width.bits) ∧
            fst'.frame.slots rhi = BitVec.ofNat width.bits (n / 2 ^ width.bits)
  /-- `toDestWide` lowered to `(code, after)` -/
  lowered : toDestWide width (.scalar s) dest make mid = .ok (code, after)

/-- `toDestWide` stores the two-word result that `make` computes at the destination. -/
public theorem toDestWide_stored {mid after : Alloc} {make : Nat → Nat → M Flat.Stmt} {s : Scalar}
    {n : Nat} (ready : StoreReady run scope mid st fst (.scalar s) dest)
    (spec : ToDestWideSpec run mid after make s n fst dest code) :
    ∃ fst' charged, ToDestWideOutcome run scope mid after code s n fst fst' dest charged := by
  have lowered := spec.lowered
  have hNoOv : ∀ g, dest = .pair g → mid.nextSlot + 1 ≠ g := fun g hEq => by
    have hReady := ready
    rw [hEq] at hReady
    have hBelow := (hReady.dest.below g List.mem_cons_self).1
    omega
  cases dest with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    exact ⟨fst, 0, Nat.le_refl _, Reaches.skip fst, OnlyFresh.refl _ _⟩
  | slot _
  | wide _ _ =>
    simp only [toDestWide] at lowered
    have hFresh1 := freshSlot_bind_ok lowered
    have hFresh2 := freshSlot_bind_ok hFresh1
    obtain ⟨rMake, stepMake⟩ := BindStep.of_bind hFresh2
    obtain ⟨_, stepCopy⟩ := BindStep.of_bind stepMake.next
    have hCopy := stepCopy.first
    simp [copy] at hCopy
  | pair _
  | mem _ _ =>
    simp only [toDestWide] at lowered
    have hFresh1 := freshSlot_bind_ok lowered
    have hFresh2 := freshSlot_bind_ok hFresh1
    obtain ⟨rMake, stepMake⟩ := BindStep.of_bind hFresh2
    obtain ⟨rCopy, stepCopy⟩ := BindStep.of_bind stepMake.next
    obtain ⟨rfl, hAfter⟩ := M.pure_ok.1 stepCopy.next
    obtain ⟨fst₁, charged, hRest₀⟩ :=
      spec.makes mid.nextSlot (mid.nextSlot + 1) { mid with nextSlot := mid.nextSlot + 1 + 1 }
        rMake.mid rMake.val (by omega) (by omega) (Nat.lt_succ_of_lt (Nat.lt_succ_self _))
        (Nat.lt_succ_self _) (by omega) stepMake.first
    obtain ⟨hGslots, hWork, hRest₁⟩ := hRest₀
    obtain ⟨hReach, hSlots, hRest₂⟩ := hRest₁
    obtain ⟨hData, hMem, hRest₃⟩ := hRest₂
    obtain ⟨hWorld, hCost, hRest₄⟩ := hRest₃
    obtain ⟨hLoEq, hHiEq⟩ := hRest₄
    have hFresh : OnlyFresh mid fst fst₁ :=
      ⟨fun k hk =>
        hSlots k (Nat.lt_trans hk (Nat.lt_succ_of_lt (Nat.lt_succ_self _))) (by omega) (by omega),
        hData, hMem, hWorld, hCost⟩
    exact
      toDestWide_copy_step ready spec.wide spec.admits
        (by simpa only [Alloc.nextSlot] using hGslots) hWork hReach hFresh hLoEq hHiEq
        (by simpa only [hAfter] using stepCopy.first) hNoOv

/-! ## Writing a word's bytes -/

/-- What `wordToBytes` needs of the state it runs from. This is proof-only evidence. -/
public structure WordWriteOk {w : Nat} (alloc : Alloc) (st : Flat.State w) (size : Nat)
    (word : Flat.Operand) (dst offset : Nat) : Prop where
  /-- the words are 32 or 64 bits wide -/
  bits : w = 32 ∨ w = 64
  /-- the address slot was allocated before -/
  dstBelow : dst < alloc.nextSlot
  /-- the word's slot, if it is one, was allocated before -/
  wordBelow : ∀ n, word = .slot n → n < alloc.nextSlot
  /-- at most a word is written -/
  small : size ≤ w / 8
  /-- the bytes end at most at `2 ^ w` -/
  fits : (st.frame.slots dst).toNat + offset + size ≤ 2 ^ w
  /-- the bytes may be written -/
  writable : st.mem.writable ((st.frame.slots dst).toNat + offset) size = true

/-- Advances the `wordToBytes` invariant across one shift-and-store piece. -/
private theorem wordToBytes_step {w : Nat} {ctx : Flat.Ctx w} :
    ∀ {alloc : Alloc} {st mid : Flat.State w} {size dst offset pieceOff : Nat} {word : Flat.Operand}
      {pieceWidth : Flat.Width},
      WordWriteOk alloc st size word dst offset →
        pieceOff + pieceWidth.bytes ≤ size →
        OnlyFresh alloc
          { st with
            mem :=
              st.mem.writeBytes ((st.frame.slots dst).toNat + offset)
                (Memory.natBytes (word.eval st.frame).toNat pieceOff) }
          mid →
        ∃ st',
          Reaches ctx
              (seqs
                [.bin alloc.nextSlot .shr word (.imm (8 * pieceOff)),
                  .store pieceWidth (.slot dst) (offset + pieceOff) (.slot alloc.nextSlot)])
              mid st' ∧
            OnlyFresh alloc
              { st with
                mem :=
                  st.mem.writeBytes ((st.frame.slots dst).toNat + offset)
                    (Memory.natBytes (word.eval st.frame).toNat (pieceOff + pieceWidth.bytes)) }
              st' := by
  intro alloc st mid size dst offset pieceOff word pieceWidth ok inside fresh
  have bits := ok.bits
  have small := ok.small
  have fits := ok.fits
  have widthPos := Width.bytes_pos pieceWidth
  have wordSame : word.eval mid.frame = word.eval st.frame := by
    cases hW : word with
    | slot n => simpa [Flat.Operand.eval] using fresh.slots n (ok.wordBelow n hW)
    | imm _ => rfl
  let frame' :=
    mid.frame.set alloc.nextSlot
      (Flat.BinOp.eval .shr (word.eval mid.frame) (BitVec.ofNat w (8 * pieceOff)))
  have dstSame : frame'.slots dst = st.frame.slots dst := by
    simpa [frame', Nat.ne_of_lt ok.dstBelow] using fresh.slots dst ok.dstBelow
  have stored :=
    Reaches.store (ctx := ctx) (width := pieceWidth) (base := .slot dst) (offset :=
      offset + pieceOff) (src := .slot alloc.nextSlot) (addr :=
      (st.frame.slots dst).toNat + offset + pieceOff) (st := { mid with frame := frame' })
      (by
        rw [Nat.add_assoc]
        exact effectiveAddr_ofNat (by omega) (by simp [Flat.Operand.eval, dstSame]))
      (by simpa [fresh.mem] using writable_within ok.writable (start := pieceOff) (by omega))
  have hShiftBin := Reaches.bin (ctx := ctx) mid alloc.nextSlot .shr word (.imm (8 * pieceOff))
  refine
    ⟨_, Reaches.seqs_cons hShiftBin stored,
      ⟨fun n lt => by simpa [frame', Nat.ne_of_lt lt] using fresh.slots n lt, fresh.dataAddr, ?_,
        fresh.world, fresh.cost⟩⟩
  have shifted :
    (Flat.BinOp.eval .shr (word.eval st.frame) (BitVec.ofNat w (8 * pieceOff))).toNat =
      (word.eval st.frame).toNat / 256 ^ pieceOff := by
    simp only [Flat.BinOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    have h8o : 8 * pieceOff % 2 ^ w = 8 * pieceOff := by rcases bits with rfl | rfl <;> omega
    rw [Nat.mod_eq_of_lt (by rcases bits with rfl | rfl <;> omega), h8o, Nat.pow_mul]
  have hAppend :=
    writeBytes_append st.mem ((st.frame.slots dst).toNat + offset)
      (Memory.natBytes (word.eval st.frame).toNat pieceOff)
      (Memory.natBytes ((word.eval st.frame).toNat / 256 ^ pieceOff) pieceWidth.bytes)
  simp only [Memory.natBytes_length] at hAppend
  simp only [fresh.mem, Memory.writeNat, Operand.eval_slot, frame', Frame.set_slots, ↓reduceIte,
    wordSame, shifted, hAppend, ← natBytes_add]

/-- Parameters of a `wordToBytes` execution. This is data. -/
public structure WordToBytesSite (w : Nat) where
  /-- Flat execution context -/
  ctx : Flat.Ctx w
  /-- allocator state before `wordToBytes` -/
  alloc : Alloc
  /-- allocator state after `wordToBytes` -/
  after : Alloc
  /-- number of low bytes to write -/
  size : Nat
  /-- base address slot -/
  dst : Nat
  /-- byte offset from the base slot -/
  offset : Nat
  /-- source word operand -/
  word : Flat.Operand
  /-- lowered Flat code -/
  code : Flat.Stmt
  /-- starting Flat state -/
  st : Flat.State w

/-- `wordToBytes` writes the low `size` bytes of its word at its address, changing nothing else
but temporaries. -/
public theorem wordToBytes_reaches {w : Nat} (site : WordToBytesSite w)
    (lowered :
      wordToBytes (w / 8) site.size site.word site.dst site.offset site.alloc =
        .ok (site.code, site.after))
    (ok : WordWriteOk site.alloc site.st site.size site.word site.dst site.offset) :
    ∃ st',
      Reaches site.ctx site.code site.st st' ∧
        OnlyFresh site.alloc
          { site.st with
            mem :=
              site.st.mem.writeBytes ((site.st.frame.slots site.dst).toNat + site.offset)
                (Memory.natBytes (site.word.eval site.st.frame).toNat site.size) }
          st' := by
  have wb : w / 8 = 4 ∨ w / 8 = 8 := by rcases ok.bits with rfl | rfl <;> simp
  simp only [wordToBytes] at lowered
  have hAfterFresh := freshSlot_bind_ok lowered
  obtain ⟨hCode, -⟩ := M.pure_ok.1 hAfterFresh
  rw [← hCode]
  exact
    Reaches.pieces (ctx := site.ctx) (wordBytes := w / 8) (size := site.size) (loop :=
      { body := fun p =>
          [.bin site.alloc.nextSlot .shr site.word (.imm (8 * p.1)),
            .store p.2 (.slot site.dst) (site.offset + p.1) (.slot site.alloc.nextSlot)]
        inv := fun c st' =>
          OnlyFresh site.alloc
            { site.st with
              mem :=
                site.st.mem.writeBytes ((site.st.frame.slots site.dst).toNat + site.offset)
                  (Memory.natBytes (site.word.eval site.st.frame).toNat c) }
            st' })
      wb (fun _o _w _mid _s inside fresh => wordToBytes_step ok inside fresh)
      (by simpa [Memory.natBytes, writeBytes_nil] using OnlyFresh.refl _ _)

/-! ## Hoare and write-only bridges for `FreshPhase` -/

section FreshPhaseBridges

-- Shared Flat word width, context, allocators, and state for `FreshPhase` bridges.
variable {w : Nat} {ctx : Flat.Ctx w} {a b : Alloc} {stF : Flat.State w} {P Q : Flat.State w → Prop}

/-- Lifts a zero-cost `FlatSpec` with fresh-slot write-footprint into a `FreshPhase`. -/
public theorem FreshPhase.of_flatSpec {code : Flat.Stmt}
    (hSpec : FlatSpec ctx (Footprint.fresh a.nextSlot) 0 P code Q) (hP : P stF)
    (hGrows : Alloc.Grows a b) : FreshPhase ctx a b code stF Q := by
  obtain ⟨fst', r⟩ := hSpec stF hP
  exact ⟨fst', r.reach, r.frame.toOnlyFresh, hGrows, r.post⟩

/-- Lifts a straight-line register-only `Flat.Stmt` accepted by `isPure` whose writes are all
fresh slots into a `FreshPhase`. -/
public theorem FreshPhase.of_isPure {code : Flat.Stmt} (hp : isPure code = true)
    (hw : ∀ d ∈ pureWrites code, a.nextSlot ≤ d) (hGrows : Alloc.Grows a b)
    (hPost : Q { stF with frame := runPure stF.frame code }) : FreshPhase ctx a b code stF Q :=
  FreshPhase.of_flatSpec
    (FlatSpec.of_isPure hp (fun d hd => hw d hd) fun _ hEq => by
      subst hEq
      exact hPost)
    rfl hGrows

/-- Prepends a `FreshPhase` prefix before an `Ends`-producing tail over `.seq preCode tailCode`. -/
public theorem FreshPhase.then_ends {preCode tailCode : Flat.Stmt} {goal : Flat.Outcome w → Prop}
    (hPre : FreshPhase ctx a b preCode stF P)
    (hTail : ∀ fst₁, OnlyFresh a stF fst₁ → P fst₁ → ∃ o, Ends ctx tailCode fst₁ o ∧ goal o) :
    ∃ o, Ends ctx (.seq preCode tailCode) stF o ∧ goal o := by
  obtain ⟨fst₁, r₁⟩ := hPre
  obtain ⟨o, hEnd, hGoal⟩ := hTail fst₁ r₁.fresh r₁.post
  exact ⟨o, Ends.seq_normal r₁.reaches hEnd, hGoal⟩

/-- Wraps `bytesToWord_fresh` into a `FreshPhase`. -/
public theorem FreshPhase.of_bytesToWord {size src off : Nat} {code : Flat.Stmt}
    (lowered :
      bytesToWord (w / 8) size src off a.nextSlot { a with nextSlot := a.nextSlot + 1 } =
        .ok (code, b))
    (ok : WordReadOk { a with nextSlot := a.nextSlot + 1 } stF size src off a.nextSlot) :
    FreshPhase ctx a b code stF fun fst' =>
      b.nextSlot = a.nextSlot + 2 ∧
        fst'.frame.slots a.nextSlot =
          BitVec.ofNat w
            (Layout.bytesToNat (stF.mem.readBytes ((stF.frame.slots src).toNat + off) size)) := by
  obtain ⟨fst', hRun⟩ := bytesToWord_fresh ⟨ctx, a, b, size, src, off, code, stF⟩ lowered ok
  have hGrows : Alloc.Grows a b :=
    (Alloc.Grows.bump a 1).trans
      (by
        have hLow := lowered
        simp only [bytesToWord, M.bind_ok, freshSlot_ok, M.pure_ok] at hLow
        obtain ⟨t, a₁, hStep⟩ := hLow
        have ha₁ : a₁ = { a with nextSlot := a.nextSlot + 1 + 1 } := hStep.1.2
        have hb : a₁ = b := hStep.2.2
        rw [← hb, ha₁]
        exact Alloc.Grows.bump _ 1)
  exact ⟨fst', hRun.1, hRun.2.1, hGrows, hRun.2.2.1, hRun.2.2.2⟩

/-- Wraps `sext32_reaches` into a `FreshPhase`. -/
public theorem FreshPhase.of_sext32 {dst : Nat} {op : Flat.Operand} (bits : width.bits = 64)
    (ht : a.nextSlot ≤ dst) (hGrows : Alloc.Grows a b) :
    FreshPhase run.flat a b (sext32 dst op) fst fun fst' =>
      (fst'.frame.slots dst).toNat =
        Scalar.word .w64 .i32 ((op.eval fst.frame).toNat % 2 ^ 32) := by
  obtain ⟨fst', hRun⟩ := sext32_reaches bits ⟨run.flat, a, fst, dst, op⟩ ht
  exact ⟨fst', hRun.1, hRun.2.1, hGrows, hRun.2.2⟩

end FreshPhaseBridges

/-- Wraps `atomSrc_found` directly as a `FreshPhase`. -/
public theorem FreshPhase.of_atomSrc {mid : Alloc} {atom : Atom} (inv : Inv run scope alloc st fst)
    (lowered : atomSrc scope atom alloc = .ok ((code, src, ty), mid))
    (value : atom.eval width st.cells = some v) :
    FreshPhase run.flat alloc mid code fst fun fst' =>
      AtomFound run scope alloc mid code fst fst' ty v src := by
  obtain ⟨fst', found⟩ := atomSrc_found inv lowered value
  exact ⟨fst', found.reach, found.fresh, grows_atomSrc scope atom alloc _ mid lowered, found⟩

/-- Wraps `atomWide_word` directly as a `FreshPhase`. -/
public theorem FreshPhase.of_atomWide (inv : Inv run scope alloc st fst) {call : AtomWideCall}
    (ok : AtomWideCallOk width scope alloc st call) :
    FreshPhase run.flat alloc call.after call.code fst fun fst' =>
      call.lo.eval fst'.frame = BitVec.ofNat width.bits (call.val % 2 ^ width.bits) ∧
        call.hi.eval fst'.frame = BitVec.ofNat width.bits (call.val / 2 ^ width.bits) := by
  obtain ⟨fst', hRun⟩ := atomWide_word inv ok
  exact
    ⟨fst', hRun.1, hRun.2.1, grows_atomWide scope call.atom alloc _ call.after ok.lowered,
      hRun.2.2.1, hRun.2.2.2⟩

/-- Witness that a step wrote only inside `span` and modified only fresh temporary slots, preserving
`Inv` and `Keeps` via `Inv.writeOnly` and `Keeps.writeOnly`. This is proof-only evidence. -/
public structure WriteOnlyPhase {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (st : State) (fst fst' : Flat.State width.bits) : Prop where
  /-- simulation invariant holds after the write -/
  inv : Inv run scope alloc st fst'
  /-- untouched slots and memory bytes are preserved -/
  keeps : Keeps run scope alloc none .none fst fst'

/-- Lifts a write-only memory update (`Memory.WritesOnly`) plus fresh-slot frame preservation into
`WriteOnlyPhase` via `Inv.writeOnly` and `Keeps.writeOnly`. -/
public theorem FreshPhase.of_writeOnly {fst' : Flat.State width.bits} {span : Span}
    (inv : Inv run scope alloc st fst) (writes : Memory.WritesOnly span fst.mem fst'.mem)
    (ok : WriteOnlyOk run scope span) (above : run.dataAddr + alloc.dataTop ≤ span.addr) :
    OnlyFresh alloc { fst with mem := fst'.mem } fst' →
      WriteOnlyPhase run scope alloc st fst fst' :=
  fun fresh =>
  ⟨fresh.inv (inv.writeOnly writes ok),
    (Keeps.writeOnly writes above).trans (fresh.keeps (ty := none)) (Alloc.Grows.refl alloc)
      (by simp [destReads])⟩

end Millipede.Lower.Sim
