module

public import Millipede.Compile.LowerSimStore
public import Millipede.Compile.LowerSimHoare
import Millipede.Core.SemProofs

/-!
# Copying a value to a destination

`copy` moves a value from where it is, a `Src`, to a destination, and `copy_stored` proves that
its code leaves what `Stored` says when the source holds the value as `SrcAt` says.

`copy_stored_flat`, `copy_stored`, `toDest_stored`, and `toDestWide_stored` establish destination
storage for scalar, pair, wide 64-bit, and memory sources. `atomSrc_found`, `atomWide_below`,
and `atomWide_word` locate atoms in registers or memory, `wordToBytes_reaches` writes a word
piecewise to memory, and `FreshPhase.*` lift pure blocks and wide loads into `FreshPhase`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
variable {width : Width} {homeOf : Path → Option PathHome} {run : Run width} {scope : Scope}
  {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc} {st : State} {fst : Flat.State width.bits}
  {ty : Ty} {v : Val} {src : Src} {dest : Dest} {path : Path} {code : Flat.Stmt} {home : PathHome}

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
  /-- loading the encoded bytes recovers `word` when the type is not a narrow signed scalar -/
  roundTrip :
    (¬∃ s, ty = .scalar s ∧ (s.signed && decide (s.bytes width < width.bytes)) = true) →
      BitVec.ofNat width.bits (word % 256 ^ ty.size width) = BitVec.ofNat width.bits word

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
          simpa [Ty.size, Ty.shape] using (natBytes_word s n).symm, fun notNarrow => ?_⟩
      by_cases hs : s = .i32
      · subst hs
        rcases width.valid with hw | hw
        · exact BitVec.eq_of_toNat_eq (by simp [Ty.size, Ty.shape, Scalar.bytes, hw])
        · exact (notNarrow ⟨.i32, rfl, by simp [Scalar.signed, Scalar.bytes, Width.bytes, hw]⟩).elim
      · rw [Scalar.word_of_ne width hs, Nat.mod_eq_of_lt (by simpa [Ty.size, Ty.shape] using small)]
    all_goals cases enc
  · cases v
    case ref path =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 enc
      refine ⟨w, rfl, hw, rfl, fun _ => BitVec.eq_of_toNat_eq ?_⟩
      have hpow : (256 : Nat) ^ width.bytes = 2 ^ width.bits := by
        rcases width.valid with hw | hw <;> simp [Width.bytes, hw]
      simp [Ty.size, Ty.shape, hpow]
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

/-- Unpacked facts for a wide-scalar operand pair source. Proof-only evidence. -/
private structure WideSrcInfo (width : Width) (frame : Flat.Frame width.bits) (ty : Ty) (v : Val)
    (lo hi : Flat.Operand) (scalar : Scalar) (val : Nat) : Prop where
  /-- type is that scalar -/
  tyEq : ty = .scalar scalar
  /-- value is that scalar -/
  valEq : v = .scalar scalar val
  /-- scalar is wider than a machine word -/
  wide : width.bytes < scalar.bytes width
  /-- type admits the value -/
  admits : ty.admits width v = true
  /-- low operand holds the low word -/
  loEq : lo.eval frame = BitVec.ofNat width.bits (val % 2 ^ width.bits)
  /-- high operand holds the high word -/
  hiEq : hi.eval frame = BitVec.ofNat width.bits (val / 2 ^ width.bits)

/-- Projects a wide `SrcAt` proof into named fields. -/
private theorem WideSrcInfo.of_srcAt {lo hi : Flat.Operand}
    (h : SrcAt homeOf fst ty v (.wide lo hi)) :
    ∃ scalar val, WideSrcInfo width fst.frame ty v lo hi scalar val := by
  obtain ⟨scalar, val, hWide⟩ := h
  refine ⟨scalar, val, ?_⟩
  revert hWide
  simpa only [and_imp] using @WideSrcInfo.mk width fst.frame ty v lo hi scalar val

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
    obtain ⟨scalar, val, info⟩ := WideSrcInfo.of_srcAt h
    have hLo : lo.eval fst'.frame = lo.eval fst.frame :=
      fresh.operand fun k hk => by
        cases hk
        exact below k (by simp [srcSlots, operandSlots])
    have hHi : hi.eval fst'.frame = hi.eval fst.frame :=
      fresh.operand fun k hk => by
        cases hk
        exact below k (by simp [srcSlots, operandSlots])
    exact
      ⟨scalar, val, info.tyEq, info.valEq, info.wide, info.admits, hLo.trans info.loEq,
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

/-- Classifies a pair source as either a slice or a wide scalar. -/
private theorem srcAt_pair {homeOf : Path → Option PathHome} {fst : Flat.State width.bits} {ty : Ty}
    {v : Val} {n : Nat} (h : SrcAt homeOf fst ty v (.pair n)) :
    (∃ ex el, ty = .slice ex el) ∨
      ∃ scalar val, WideSrcInfo width fst.frame ty v (.slot n) (.slot (n + 1)) scalar val := by
  cases ty <;> cases v <;> simp [SrcAt, Holds] at h
  · obtain ⟨rfl, hWide⟩ := h
    rename_i s val
    refine .inr ⟨s, val, ?_⟩
    revert hWide
    simpa only [and_imp, Flat.Operand.eval] using
      @WideSrcInfo.mk width fst.frame (.scalar s) (.scalar s val) (.slot n) (.slot (n + 1)) s val
        rfl rfl
  · exact .inl ⟨_, _, rfl⟩

/-- Post-state obligation of `copy_stored`: bounded work charge, execution of the lowered copy,
and the `Stored` relation at the destination. Proof-only evidence. -/
public abbrev CopyStoredOutcome {width : Width} (ctx : Flat.Ctx width.bits)
    (homeOf : Path → Option PathHome) (alloc mid after : Alloc) (code : Flat.Stmt) (ty : Ty)
    (v : Val) (fst fst' : Flat.State width.bits) (dest : Dest) (charged : Nat) : Prop :=
  mid.work + charged ≤ after.work ∧
    Reaches ctx code fst { fst' with cost := fst'.cost + charged } ∧
    Stored homeOf alloc ty v fst fst' dest

/-- Any scalar wider than the machine word implies a 32-bit target and an 8-byte scalar. -/
private theorem wide_scalar_w32 {s : Scalar} (hWide : width.bytes < s.bytes width) :
    width.bits = 32 ∧ width.bytes = 4 ∧ s.bytes width = 8 := by
  rcases width.valid with hw | hw <;> cases s <;> simp [Scalar.bytes, Width.bytes, hw] at hWide ⊢

/-- On 32-bit targets, `accessOf 4` returns `.w4`. -/
private theorem flatWidth_w4_of_bytes {fw : Flat.Width} (h : fw.bytes = 4) : fw = .w4 := by
  cases fw <;> simp [Flat.Width.bytes] at h ⊢

/-- Shared two-word load for a wide 64-bit scalar held in memory on a 32-bit target. -/
private theorem load_wide_mem {a o dstLo dstHi n : Nat} {s : Scalar}
    (holds : SrcAt homeOf fst ty (.scalar s n) (.mem a o)) (hWide : width.bytes < s.bytes width)
    (hNe : a ≠ dstLo) :
    Reaches ctx (seqs [.load dstLo .w4 (.slot a) o, .load dstHi .w4 (.slot a) (o + width.bytes)])
      fst
      { fst with
        frame :=
          (fst.frame.set dstLo (BitVec.ofNat width.bits (n % 2 ^ width.bits))).set dstHi
            (BitVec.ofNat width.bits (n / 2 ^ width.bits)) } := by
  obtain ⟨hBits, hBytes, hS8⟩ := wide_scalar_w32 hWide
  obtain ⟨bytes, memSrc⟩ := MemSrcInfo.of_srcAt holds
  have hEnc8 : bytes = Memory.natBytes n 8 ∧ n < 2 ^ 64 := by
    have hEnc := memSrc.enc
    cases ty <;> simp only [Ty.encodeIn, Ty.encode, reduceCtorEq] at hEnc
    split at hEnc <;> simp only [Option.some.injEq, reduceCtorEq] at hEnc
    rename_i s' hCond
    obtain ⟨rfl, lt⟩ := hCond
    have hSizeLe : s'.size width ≤ 2 ^ 64 := by
      rw [show (2 ^ 64 : Nat) = 256 ^ s'.bytes width by rw [hS8]]
      exact Layout.scalar_size_le width s'
    exact ⟨by rw [← hEnc, hS8], Nat.lt_of_lt_of_le lt hSizeLe⟩
  have hLen : bytes.length = 8 := by rw [hEnc8.1, Memory.natBytes_length]
  have hFits : (fst.frame.slots a).toNat + o + 8 ≤ 2 ^ width.bits := by
    simpa only [hLen] using memSrc.fits (by omega)
  have hReadable : fst.mem.readable ((fst.frame.slots a).toNat + o) 8 = true := by
    simpa only [hLen] using memSrc.readable
  have hRead :
    fst.mem.readBytes ((fst.frame.slots a).toNat + o) 4 = Memory.natBytes n 4 ∧
      fst.mem.readBytes ((fst.frame.slots a).toNat + o + 4) 4 = Memory.natBytes (n / 2 ^ 32) 4 := by
    have hR := memSrc.read
    rw [hLen, hEnc8.1, show (8 : Nat) = 4 + 4 from rfl, readBytes_add, natBytes_add,
      show (256 : Nat) ^ 4 = 2 ^ 32 by decide] at hR
    exact List.append_inj hR (by simp [readBytes_length])
  have hLoad :=
    Reaches.seqs_cons (ss := [_])
      (Reaches.load (ctx := ctx) (dst := dstLo) (width := .w4) (base := .slot a) (offset := o)
        (addr := (fst.frame.slots a).toNat + o) (effectiveAddr_of_fits (by omega) hFits)
        (readable_within (start := 0) (len := 4) hReadable (by decide)))
      (by
        simpa [seqs] using
          Reaches.load (ctx := ctx) (st :=
            { fst with
              frame :=
                fst.frame.set dstLo
                  (BitVec.ofNat width.bits
                    (Memory.readNat fst.mem ((fst.frame.slots a).toNat + o) Flat.Width.w4.bytes)) })
            (dst := dstHi) (width := .w4) (base := .slot a) (offset := o + 4) (addr :=
            (fst.frame.slots a).toNat + o + 4)
            (by
              simpa only [effectiveAddr, Flat.Operand.eval, Frame.set_slots, hNe, ↓reduceIte,
                Nat.add_assoc] using effectiveAddr_ofNat (by omega) rfl)
            (readable_within (start := 4) (len := 4) hReadable (by decide)))
  have hMod2 : n / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by simpa using hEnc8.2)
  simpa [Flat.Width.bytes, readNat_eq_bytesToNat, hRead.1, hRead.2, Layout.bytesToNat_natBytes,
    show (256 ^ 4 : Nat) = 2 ^ 32 by decide, hBytes, hBits, Nat.mod_eq_of_lt hMod2] using hLoad

/-- Completes `copy` into a slot for a narrow signed scalar read from memory. -/
private theorem copy_slot_mem_narrow {a o n payload : Nat} {acc : Flat.Width} {s : Scalar}
    (fits : destFits width (.scalar s) (.slot n) = true) (lt : payload < s.size width)
    (load :
      Reaches ctx (.load n acc (.slot a) o) fst
        { fst with
          frame :=
            fst.frame.set n
              (BitVec.ofNat width.bits
                (Layout.bytesToNat (Memory.natBytes (s.word width payload) (s.bytes width)))) }) :
    ∃ fst',
      Reaches ctx (.seq (.load n acc (.slot a) o) (canonOf width s n)) fst fst' ∧
        Stored homeOf alloc (.scalar s) (.scalar s payload) fst fst' (.slot n) := by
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

/-- Rewrites `MemSrcInfo` address-fit, readability, and byte-read facts to `ty.size width`. -/
private theorem MemSrcInfo.sized {a o : Nat} {bytes : List UInt8}
    (info : MemSrcInfo width homeOf fst ty v a o bytes) (pos : 0 < ty.size width) :
    (fst.frame.slots a).toNat + o + ty.size width ≤ 2 ^ width.bits ∧
      fst.mem.readable ((fst.frame.slots a).toNat + o) (ty.size width) = true ∧
      fst.mem.readBytes ((fst.frame.slots a).toNat + o) (ty.size width) = bytes := by
  have len := Ty.encodeIn_length width homeOf ty v bytes info.enc
  rw [← len]
  exact ⟨info.fits (by omega), info.readable, info.read⟩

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
  obtain ⟨hFitsSrc, hReadable, hRead⟩ := memSrc.sized pos
  have load :=
    Reaches.load (ctx := ctx) (dst := n) (base := .slot a) (offset := o)
      (effectiveAddr_of_fits pos hFitsSrc) (by rwa [wBytes])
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
    exact copy_slot_mem_narrow ready.fits lt load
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
    exact encW.roundTrip narrow

/-- Proves `copy` from wide operands into a slot pair leaves what `Stored` requires. -/
private theorem copy_pair_wide {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc}
    {lo hi : Flat.Operand} {g : Nat}
    (ready : CopyReady homeOf alloc mid fst ty v (.wide lo hi) (.pair g))
    (lowered : copy width ty (.wide lo hi) (.pair g) mid = .ok (code, after)) :
    ∃ fst', Reaches ctx code fst fst' ∧ Stored homeOf alloc ty v fst fst' (.pair g) := by
  obtain ⟨rfl, -⟩ := M.pure_ok.1 lowered
  obtain ⟨scalar, val, info⟩ := WideSrcInfo.of_srcAt ready.holds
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

/-- Proves `copy` from memory into a slot pair leaves what `Stored` requires. -/
private theorem copy_pair_mem {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc} {a o g : Nat}
    (ready : CopyReady homeOf alloc mid fst ty v (.mem a o) (.pair g))
    (lowered : copy width ty (.mem a o) (.pair g) mid = .ok (code, after)) :
    ∃ fst', Reaches ctx code fst fst' ∧ Stored homeOf alloc ty v fst fst' (.pair g) := by
  obtain ⟨rAcc, stepAcc⟩ := BindStep.of_bind lowered
  obtain ⟨rfl, -⟩ := M.pure_ok.1 stepAcc.next
  obtain ⟨wBytes, -⟩ := accessOf_ok stepAcc.first
  obtain ⟨bytes, memSrc⟩ := MemSrcInfo.of_srcAt ready.holds
  have hFits := ready.fits
  have hEnc := memSrc.enc
  cases ty <;> cases v <;> simp [destFits, Ty.isWide, Ty.encodeIn, Ty.encode] at hFits hEnc
  obtain ⟨⟨rfl, lt⟩, -⟩ := hEnc
  rename_i s val
  have hFw4 : rAcc.val = .w4 := flatWidth_w4_of_bytes (wBytes.trans (wide_scalar_w32 hFits).2.1)
  rw [hFw4]
  have hLoad :=
    load_wide_mem (ctx := ctx) (dstLo := g) (dstHi := g + 1) ready.holds hFits
      (ready.pairApart.2.2 a o g rfl rfl)
  refine ⟨_, hLoad, _, _, OnlyFresh.refl _ _, ?_⟩
  simp [Holds, Ty.admits, lt, hFits, Frame.set_slots]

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
  rcases srcAt_pair ready.holds with ⟨ex, elem, rfl⟩ | ⟨scalar, val, info⟩
  · have holds := ready.holds
    cases v <;>
      simp only [SrcAt, Holds, SliceHolds, Frame.set_slots, ite_true, ite_false,
        show g ≠ g + 1 by omega] at holds ⊢ <;>
      exact holds
  · have hTy := info.tyEq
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
  have hMod1 : val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt val (by decide)
  have hMod2 : val / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (by simpa using hLt)
  have hAdd :=
    writeBytes_append mem addr (Memory.natBytes (val % 2 ^ 32) 4) (Memory.natBytes (val / 2 ^ 32) 4)
  rw [Memory.natBytes_length] at hAdd
  rw [Memory.writeNat, Memory.writeNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hMod1, Nat.mod_eq_of_lt hMod2, hAdd,
    natBytes_mod 32 (Or.inl rfl) val 4 (Nat.le_refl 4), show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ←
    natBytes_add]

/-- Proves `copy` of two wide scalar words into memory leaves what `Stored` requires. -/
private theorem copy_mem_wide {lo hi : Flat.Operand} {b p val : Nat} {scalar : Scalar}
    (ready : CopyReady homeOf alloc mid fst ty v src (.mem b p))
    (info : WideSrcInfo width fst.frame ty v lo hi scalar val)
    (lowered :
      (do
            let fw ← accessOf width.bytes
            pure (seqs [.store fw (.slot b) p lo, .store fw (.slot b) (p + width.bytes) hi]) :
            M Flat.Stmt)
          mid =
        .ok (code, after)) :
    ∃ fst', Reaches ctx code fst fst' ∧ Stored homeOf alloc ty v fst fst' (.mem b p) := by
  have hTy := info.tyEq
  have hVal := info.valEq
  subst hTy hVal
  obtain ⟨rAcc, stepAcc⟩ := BindStep.of_bind lowered
  obtain ⟨rfl, -⟩ := M.pure_ok.1 stepAcc.next
  obtain ⟨wBytes, -⟩ := accessOf_ok stepAcc.first
  obtain ⟨hBits, hBytes, hS8⟩ := wide_scalar_w32 info.wide
  have hSz8 : Ty.size width (.scalar scalar) = 8 := by simp [Ty.size, Ty.shape, hS8]
  obtain ⟨fitsDst, writable⟩ := ready.room b p rfl (by omega)
  have at0 := effectiveAddr_of_fits (word := fst.frame.slots b) (by omega) fitsDst
  have at4 :
    effectiveAddr (fst.frame.slots b) (p + width.bytes) = (fst.frame.slots b).toNat + p + 4 := by
    rw [hBytes, Nat.add_assoc]
    exact effectiveAddr_ofNat (by omega) rfl
  have hLt : val < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (by simpa [Ty.admits] using info.admits)
      (by
        rw [show (2 ^ 64 : Nat) = 256 ^ scalar.bytes width by rw [hS8]]
        exact Layout.scalar_size_le width scalar)
  have s1 :=
    Reaches.store (ctx := ctx) (base := .slot b) (offset := p) (src := lo) at0
      (by
        rw [wBytes, hBytes]
        exact writable_within (start := 0) (len := 4) writable (by omega))
  have s2 :=
    Reaches.store (ctx := ctx) (st :=
      { fst with
        mem :=
          fst.mem.writeNat ((fst.frame.slots b).toNat + p) width.bytes (lo.eval fst.frame).toNat })
      (base := .slot b) (offset := p + width.bytes) (src := hi) at4
      (by
        rw [wBytes, hBytes, Memory.writeNat, writable_writeBytes]
        exact writable_within (start := 4) (len := 4) writable (by omega))
  refine
    ⟨_, Reaches.seqs_cons (by simpa [wBytes] using s1) (by simpa [wBytes, seqs] using s2), _, by
      have hAd := info.admits
      simp [Ty.encodeIn, Ty.encode, Ty.admits] at hAd ⊢
      exact ⟨hAd, rfl⟩, ?_⟩
  rw [at0, hBytes, info.loEq, info.hiEq, hS8]
  simpa only [hBits,
    writeNat_wide_halves hBits fst.mem ((fst.frame.slots b).toNat + p) val hLt] using
    OnlyFresh.refl alloc _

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
    cases ty <;> cases v <;>
      simp [Ty.admits, wordOf, Ty.size, Ty.shape, Width.bytes] at admits word ⊢
    obtain ⟨rfl, -⟩ := admits
    by_cases h : Scalar.bytes width ‹Scalar› ≤ width.bits / 8 <;> simp_all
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
    simp only [copy, zero, copyBytes, Nat.zero_le, ↓reduceIte, hp0, List.flatMap_nil] at lowered
    have hFresh := freshSlot_bind_ok lowered
    obtain ⟨rfl, hAfter⟩ := M.pure_ok.1 hFresh
    exact
      ⟨fst, 0, by
        rw [← hAfter]
        exact Nat.le_refl _, Reaches.skip fst, [], memSrc.enc, by
        simpa [writeBytes_nil] using OnlyFresh.refl alloc fst⟩
  · have pos : 0 < ty.size width := Nat.pos_of_ne_zero zero
    obtain ⟨fitsDst, writable⟩ := ready.room b p rfl pos
    obtain ⟨fitsSrc, hReadable, hRead⟩ := memSrc.sized pos
    obtain ⟨fst', charged, hOut⟩ :=
      copyBytes_reaches (ctx := ctx) (slots := ⟨a, o, b, p⟩) (copy :=
        ⟨(fst.frame.slots a).toNat + o, (fst.frame.slots b).toNat + p, ty.size width, fst.mem⟩)
        (by simpa [copy, Width.bytes] using lowered)
        { bits := width.valid
          srcBelow := ready.srcBelow a (by simp [srcSlots])
          dstBelow := ready.destBelow b (by simp [destReads])
          ok := ⟨fitsSrc, fitsDst, hReadable, writable, ready.memApart a o b p rfl rfl⟩
          mem := rfl
          srcAt := rfl
          dstAt := rfl }
    refine ⟨fst', charged, hOut.1, hOut.2.1, bytes, memSrc.enc, ?_⟩
    simpa [ByteCopy.after, hRead, effectiveAddr_of_fits pos fitsDst] using hOut.2.2.mono ready.grows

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
    | pair f =>
      rcases srcAt_pair ready.holds with ⟨_, _, rfl⟩ | ⟨_, _, info⟩
      · exact absurd ready.fits (by simp [destFits])
      · exact copy_mem_wide ready info lowered
    | wide lo hi =>
      obtain ⟨scalar, val, info⟩ := WideSrcInfo.of_srcAt ready.holds
      exact copy_mem_wide ready info lowered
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
    have hw32 := (wide_scalar_w32 hWideW).1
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

/-- Scope lookup witness placing variable `idx` at `home`. This is proof-only evidence. -/
private structure VarAt (scope : Scope) (idx : Nat) (var : Var) (home : Home) : Prop where
  /-- variable `idx` resolves to `var` in `scope` -/
  lookup : scope.vars[idx]? = some var
  /-- variable `var` resides at `home` -/
  homeEq : var.home = home

/-- Proves `atomSrc_found` for a variable stored in a slot or slot pair. -/
private theorem atomSrc_found_var_slot {idx m : Nat} {var : Var} (inv : Inv run scope alloc st fst)
    (hv : VarAt scope idx var (.slot m))
    (lowered : atomSrc scope (.var idx) alloc = .ok ((code, src, ty), mid))
    (value : (Atom.var idx).eval width st.cells = some v) :
    ∃ fst', AtomFound run scope alloc mid code fst fst' ty v src := by
  have cell := cellsOf_var (run := run) hv.lookup
  have holds := inv.cells.2 idx _ _ cell value
  have slotBelow : ∀ n ∈ (varCell width run.dataAddr var).slots, n < alloc.nextSlot := fun n h =>
    (inv.allocated.slots n (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? cell, h⟩)).1
  simp only [atomSrc, varSrc, hv.lookup, hv.homeEq] at lowered
  by_cases hWide : Ty.isWide scope.width var.ty = true
  · simp only [hWide, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at lowered
    obtain ⟨hTriple, rfl⟩ := lowered
    obtain ⟨rfl, rfl, rfl⟩ := hTriple
    cases hTyEq : var.ty <;> simp [hTyEq, Ty.isWide] at hWide
    rename_i s'
    have hCellEq : varCell width run.dataAddr var = ⟨.scalar s', .pair m, var.writable⟩ := by
      simp [varCell, hv.homeEq, hTyEq, Ty.isWide, ← inv.scopeWidth, hWide]
    rw [hCellEq] at holds
    cases v <;> simp [Holds] at holds
    obtain ⟨rfl, hWideHolds⟩ := holds
    obtain ⟨hW, hAd, hLimbs⟩ := hWideHolds
    obtain ⟨hLo, hHi⟩ := hLimbs
    exact
      atomFound_inPlace ⟨s', _, rfl, rfl, hW, hAd, hLo, hHi⟩
        (fun k hk =>
          slotBelow k
            (by
              simp only [srcSlots, operandSlots, List.mem_append, List.mem_singleton] at hk
              rcases hk with rfl | rfl <;> simp [hCellEq, Cell.slots]))
        (by simp) (by simp)
  · have hw' : Ty.isWide scope.width var.ty = false := Bool.eq_false_iff.mpr hWide
    have hwW : Ty.isWide width var.ty = false := by simpa only [inv.scopeWidth] using hw'
    cases hTy : var.ty
    case slice e el =>
      simp only [hTy, M.pure_ok, Prod.mk.injEq] at lowered
      obtain ⟨hTriple, rfl⟩ := lowered
      obtain ⟨rfl, rfl, rfl⟩ := hTriple
      have hCellEq : varCell width run.dataAddr var = ⟨.slice e el, .pair m, var.writable⟩ := by
        simp [varCell, hv.homeEq, hTy, Ty.isWide]
      rw [hCellEq] at holds slotBelow cell
      exact
        atomFound_inPlace holds (fun n h => slotBelow n (by simpa [Cell.slots, srcSlots] using h))
          (fun f h => by
            cases h
            exact ⟨_, List.mem_of_getElem? cell, by simp [Cell.slots]⟩)
          nofun
    all_goals
      simp only [hTy] at lowered hw' hwW
      simp only [hw', M.pure_ok, Prod.mk.injEq] at lowered
      obtain ⟨hTriple, rfl⟩ := lowered
      obtain ⟨rfl, rfl, rfl⟩ := hTriple
      have hCellEq : varCell width run.dataAddr var = ⟨var.ty, .slot m, var.writable⟩ := by
        simp [varCell, hv.homeEq, hTy, hwW]
      rw [hCellEq] at holds slotBelow
      rw [hTy] at holds
      exact
        atomFound_inPlace holds (fun n h => slotBelow n (by simpa [Cell.slots, srcSlots] using h))
          (by simp) (by simp)

/-- Proves `atomSrc_found` for a variable stored in the stack frame. -/
private theorem atomSrc_found_var_frame {idx off : Nat} {var : Var}
    (inv : Inv run scope alloc st fst) (hv : VarAt scope idx var (.frame off))
    (lowered : atomSrc scope (.var idx) alloc = .ok ((code, src, ty), mid))
    (value : (Atom.var idx).eval width st.cells = some v) :
    ∃ fst', AtomFound run scope alloc mid code fst fst' ty v src := by
  have cell := cellsOf_var (run := run) hv.lookup
  have holds := inv.cells.2 idx _ _ cell value
  simp only [atomSrc, varSrc, hv.lookup, hv.homeEq] at lowered
  have hFresh := freshSlot_bind_ok lowered
  obtain ⟨hTriple, rfl⟩ := M.pure_ok.1 hFresh
  obtain ⟨rfl, rfl, rfl⟩ := hTriple
  rw [show varCell width run.dataAddr var = ⟨var.ty, .mem (run.dataAddr + off), var.writable⟩ by
      simp [varCell, hv.homeEq]] at holds cell
  obtain ⟨bytes, enc, read⟩ := holds
  have len := Ty.encodeIn_length width _ _ v bytes enc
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
    · simp [List.eq_nil_of_length_eq_zero z, Memory.readBytes]
    · rw [toNat p, Nat.add_zero]
      exact read
  · cases h
    exact
      ⟨idx, _, _, cell, rfl, rfl, fun pos => by simpa only [Nat.add_zero] using toNat (by omega)⟩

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
      | slot m => exact atomSrc_found_var_slot inv ⟨hv, hHome⟩ lowered value
      | frame off => exact atomSrc_found_var_frame inv ⟨hv, hHome⟩ lowered value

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
  obtain ⟨_, rootTy, hTail⟩ := homeIn_within home
  obtain ⟨base, hWithin⟩ := hTail
  obtain ⟨end_, -, writable⟩ :=
    inv.spans _ (List.mem_of_getElem? hWithin.1) ⟨base, rootTy.size width, true⟩ rfl
  have hLo := hWithin.2.1
  have hHi := hWithin.2.2
  simp only at end_ hHi hLo writable
  have within :=
    writable_within (writable trivial).1 (start := (fst.frame.slots a).toNat + o - base) (len :=
      ty.size width) (by omega)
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
  obtain ⟨_, rootTy, hTail⟩ := homeIn_within h
  obtain ⟨base, hWithin⟩ := hTail
  have hDisj :=
    (dest.fresh.2 _ rfl _ rfl pos).2.2 _ (List.mem_of_getElem? hWithin.1)
      ⟨base, rootTy.size width, home.writable⟩ (by simp [Cell.span])
  have eff : effectiveAddr (fst.frame.slots b) p = (fst.frame.slots b).toNat + p :=
    effectiveAddr_ofNat (dest.noWrap b p rfl pos) rfl
  have hLo := hWithin.2.1
  have hHi := hWithin.2.2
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
      obtain ⟨base, hLookup, hRest⟩ := hCell
      exact ⟨_, _, homeIn_whole hLookup hRest.2.1, hRest.1, hRest.2.2⟩⟩
    ready pairApart

/-- Preserves `OnlyFresh` when updating the same slot to the same word in both states. -/
private theorem onlyFresh_set_both {f f₁ : Flat.State width.bits} (fresh : OnlyFresh alloc f f₁)
    (slot : Nat) (word : Word width.bits) :
    OnlyFresh alloc { f with frame := f.frame.set slot word }
      { f₁ with frame := f₁.frame.set slot word } :=
  ⟨fun m lt => by simp [fresh.slots m lt], fresh.dataAddr, fresh.mem, fresh.world, fresh.cost⟩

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
    obtain ⟨d, info⟩ := h
    exact
      ⟨d,
        { info with
          fresh :=
            (onlyFresh_set_both (onlyFresh_set_both fresh _ d.wordLo) _ d.wordHi).trans
              info.fresh }⟩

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
    have hF1 := freshSlot_bind_ok hNext
    have hF2 := freshSlot_bind_ok hF1
    obtain ⟨_, stepAcc⟩ := BindStep.of_bind hF2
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
  have hNext := stepSrc.next
  cases hSrc : rSrc.val.2.1 with
  | wide lo' hi' =>
    simp only [hSrc] at hNext
    obtain ⟨hTriple, -⟩ := M.pure_ok.1 hNext
    obtain ⟨hCode, hPair⟩ := Prod.mk.inj hTriple
    obtain ⟨hLo, hHi⟩ := Prod.mk.inj hPair
    rw [← hCode, ← hLo, ← hHi]
    have hHolds := found.holds
    rw [hSrc] at hHolds
    obtain ⟨_, _, info⟩ := WideSrcInfo.of_srcAt hHolds
    obtain ⟨-, hN⟩ := Val.scalar.inj info.valEq
    rw [hN]
    exact ⟨fst₁, found.reach, found.fresh, info.loEq, info.hiEq⟩
  | mem addr off =>
    simp only [hSrc] at hNext
    have hF1 := freshSlot_bind_ok hNext
    have hF2 := freshSlot_bind_ok hF1
    obtain ⟨rAcc, stepAcc⟩ := BindStep.of_bind hF2
    obtain ⟨wBytes, -⟩ := accessOf_ok stepAcc.first
    obtain ⟨hTriple, -⟩ := M.pure_ok.1 stepAcc.next
    obtain ⟨hFull, hPair⟩ := Prod.mk.inj hTriple
    obtain ⟨hLo, hHi⟩ := Prod.mk.inj hPair
    have hHolds := found.holds
    rw [hSrc] at hHolds
    have hFw4 : rAcc.val = .w4 :=
      flatWidth_w4_of_bytes
        (Eq.trans (by simpa [inv.scopeWidth] using wBytes) (wide_scalar_w32 ok.wide).2.1)
    have hLoad :=
      load_wide_mem (ctx := run.flat) (dstLo := rSrc.mid.nextSlot) (dstHi := rSrc.mid.nextSlot + 1)
        hHolds ok.wide (Nat.ne_of_lt (found.below addr (by simp [hSrc, srcSlots])))
    have hGrows : alloc.nextSlot ≤ rSrc.mid.nextSlot :=
      (grows_atomSrc scope call.atom alloc rSrc.val rSrc.mid stepSrc.first).slots
    rw [← hFull, ← hLo, ← hHi, hFw4]
    refine
      ⟨_, found.reach.seq (by simpa [inv.scopeWidth, seqs] using hLoad), ?_, by
        simp [Flat.Operand.eval, Frame.set_slots], by simp [Flat.Operand.eval, Frame.set_slots]⟩
    refine found.fresh.trans ⟨fun k hk => ?_, rfl, rfl, rfl, rfl⟩
    simp [Frame.set_slots, show k ≠ rSrc.mid.nextSlot by omega,
      show k ≠ rSrc.mid.nextSlot + 1 by omega]
  | none
  | word _
  | pair _ => simp [hSrc, M.refuse_ok] at hNext

/-- Execution step of a 2-slot wide scalar builder writing `(rlo, rhi)` with work charge `charged`.
Proof-only evidence. -/
public structure WideBuilderStep {width : Width} (ctx : Flat.Ctx width.bits) (a₀ a₁ : Alloc)
    (code : Flat.Stmt) (rlo rhi val : Nat) (fst fst' : Flat.State width.bits) (charged : Nat) :
    Prop where
  /-- slot allocation grows monotonically -/
  slotsLe : a₀.nextSlot ≤ a₁.nextSlot
  /-- work budget accounts for `charged` -/
  workLe : a₀.work + charged ≤ a₁.work
  /-- the builder code reaches `fst'` with `charged` extra cost -/
  reach : Reaches ctx code fst { fst' with cost := fst'.cost + charged }
  /-- state outside `Footprint.pair a₀.nextSlot rlo rhi` is preserved -/
  frame : FramePreserved (Footprint.pair a₀.nextSlot rlo rhi) 0 fst fst'
  /-- low result slot holds the low word of `val` -/
  loVal : fst'.frame.slots rlo = BitVec.ofNat width.bits (val % 2 ^ width.bits)
  /-- high result slot holds the high word of `val` -/
  hiVal : fst'.frame.slots rhi = BitVec.ofNat width.bits (val / 2 ^ width.bits)

/-- Post-state obligation of `toDestWide_stored`: bounded work charge, execution of the lowered
computation and copy, and the `Stored` relation at the destination. Proof-only evidence. -/
public structure ToDestWideOutcome {width : Width} (run : Run width) (scope : Scope)
    (mid after : Alloc) (code : Flat.Stmt) (s : Scalar) (n : Nat) (fst fst' : Flat.State width.bits)
    (dest : Dest) (charged : Nat) : Prop where
  /-- work budget accounts for `charged` -/
  workLe : mid.work + charged ≤ after.work
  /-- lowered statement reaches `fst'` with `charged` extra cost -/
  reach : Reaches run.flat code fst { fst' with cost := fst'.cost + charged }
  /-- destination holds `.scalar s n` -/
  stored : Stored (homeIn run scope) mid (.scalar s) (.scalar s n) fst fst' dest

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
          WideBuilderStep run.flat a₀ a₁ mc rlo rhi n fst fst' charged
  /-- `toDestWide` lowered to `(code, after)` -/
  lowered : toDestWide width (.scalar s) dest make mid = .ok (code, after)

/-- A fresh wide result in `(mid.nextSlot, mid.nextSlot + 1)` is `CopyReady` for `dest`. -/
private theorem toDestWide_copyReady {fst₁ : Flat.State width.bits}
    (ready : StoreReady run scope mid st fst ty dest) (fresh : OnlyFresh mid fst fst₁)
    (hSlots : mid.nextSlot + 2 ≤ after.nextSlot)
    (holds :
      SrcAt (homeIn run scope) fst₁ ty v (.wide (.slot mid.nextSlot) (.slot (mid.nextSlot + 1)))) :
    CopyReady (homeIn run scope) mid after fst₁ ty v
      (.wide (.slot mid.nextSlot) (.slot (mid.nextSlot + 1))) dest := by
  refine
    { grows := by omega
      holds := holds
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
          have hReady := ready
          rw [hd] at hReady
          have hBelow := (hReady.dest.below g List.mem_cons_self).1
          intro eq
          injection eq with hEq
          omega, nofun⟩
      memApart := nofun }

/-- `toDestWide` stores the two-word result that `make` computes at the destination. -/
public theorem toDestWide_stored {mid after : Alloc} {make : Nat → Nat → M Flat.Stmt} {s : Scalar}
    {n : Nat} (ready : StoreReady run scope mid st fst (.scalar s) dest)
    (spec : ToDestWideSpec run mid after make s n fst dest code) :
    ∃ fst' charged, ToDestWideOutcome run scope mid after code s n fst fst' dest charged := by
  have lowered := spec.lowered
  cases dest with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    exact ⟨fst, 0, Nat.le_refl _, Reaches.skip fst, OnlyFresh.refl _ _⟩
  | slot _
  | wide _ _ =>
    simp only [toDestWide] at lowered
    have hF1 := freshSlot_bind_ok lowered
    have hF2 := freshSlot_bind_ok hF1
    obtain ⟨_, stepMake⟩ := BindStep.of_bind hF2
    obtain ⟨_, stepCopy⟩ := BindStep.of_bind stepMake.next
    have hCopy := stepCopy.first
    simp [copy] at hCopy
  | pair _
  | mem _ _ =>
    simp only [toDestWide] at lowered
    have hF1 := freshSlot_bind_ok lowered
    have hF2 := freshSlot_bind_ok hF1
    obtain ⟨rMake, stepMake⟩ := BindStep.of_bind hF2
    obtain ⟨rCopy, stepCopy⟩ := BindStep.of_bind stepMake.next
    obtain ⟨rfl, hAfter⟩ := M.pure_ok.1 stepCopy.next
    let a₀ : Alloc := { mid with nextSlot := mid.nextSlot + 1 + 1 }
    have hA₀ : a₀.nextSlot = mid.nextSlot + 2 := rfl
    obtain ⟨fst₁, charged, made⟩ :=
      spec.makes mid.nextSlot (mid.nextSlot + 1) a₀ rMake.mid rMake.val (by omega) (by omega)
        (by omega) (by omega) (by omega) stepMake.first
    have hCopy := stepCopy.first
    rw [hAfter] at hCopy
    have fresh : OnlyFresh mid fst fst₁ :=
      (made.frame.mono (fp₂ := Footprint.fresh mid.nextSlot)
          ⟨fun k hk => by
            simp only [Footprint.pair, Footprint.fresh] at hk ⊢
            omega, id⟩
          rfl).toOnlyFresh
    have hSlotsLe := made.slotsLe
    dsimp only [a₀] at hSlotsLe
    obtain ⟨fst₂, reach₂, stored⟩ :=
      copy_stored_flat (ctx := run.flat)
        (toDestWide_copyReady ready fresh (by omega)
          ⟨s, n, rfl, rfl, spec.wide, spec.admits, by simp [Flat.Operand.eval, made.loVal], by
            simp [Flat.Operand.eval, made.hiVal]⟩)
        hCopy nofun
    have gw :=
      (grows_copy width (.scalar s) (.wide (.slot mid.nextSlot) (.slot (mid.nextSlot + 1))) _
          rMake.mid rCopy.val after hCopy).work
    have hMadeWork := made.workLe
    dsimp only [a₀] at hMadeWork
    exact
      ⟨fst₂, charged, by omega,
        made.reach.seq (by simpa only [stored.cost] using reach₂.addCost charged),
        Stored.prefix fresh ready.dest.reads stored⟩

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

/-- Advances the `wordToBytes` invariant across one shift-and-store piece. -/
private theorem wordToBytes_step {site : WordToBytesSite width.bits}
    {midFst : Flat.State width.bits} {piece : Nat × Flat.Width}
    (ok : WordWriteOk site.alloc site.st site.size site.word site.dst site.offset)
    (inside : piece.1 + piece.2.bytes ≤ site.size)
    (fresh :
      OnlyFresh site.alloc
        { site.st with
          mem :=
            site.st.mem.writeBytes ((site.st.frame.slots site.dst).toNat + site.offset)
              (Memory.natBytes (site.word.eval site.st.frame).toNat piece.1) }
        midFst) :
    ∃ st',
      Reaches site.ctx
          (seqs
            [.bin site.alloc.nextSlot .shr site.word (.imm (8 * piece.1)),
              .store piece.2 (.slot site.dst) (site.offset + piece.1) (.slot site.alloc.nextSlot)])
          midFst st' ∧
        OnlyFresh site.alloc
          { site.st with
            mem :=
              site.st.mem.writeBytes ((site.st.frame.slots site.dst).toNat + site.offset)
                (Memory.natBytes (site.word.eval site.st.frame).toNat (piece.1 + piece.2.bytes)) }
          st' := by
  have bits := ok.bits
  have small := ok.small
  have fits := ok.fits
  have widthPos := Width.bytes_pos piece.2
  have wordSame : site.word.eval midFst.frame = site.word.eval site.st.frame := by
    cases hW : site.word with
    | slot n => simpa [Flat.Operand.eval] using fresh.slots n (ok.wordBelow n hW)
    | imm _ => rfl
  let frame' :=
    midFst.frame.set site.alloc.nextSlot
      (Flat.BinOp.eval .shr (site.word.eval midFst.frame) (BitVec.ofNat width.bits (8 * piece.1)))
  have dstSame : frame'.slots site.dst = site.st.frame.slots site.dst := by
    simpa [frame', Nat.ne_of_lt ok.dstBelow] using fresh.slots site.dst ok.dstBelow
  have stored :=
    Reaches.store (ctx := site.ctx) (width := piece.2) (base := .slot site.dst) (offset :=
      site.offset + piece.1) (src := .slot site.alloc.nextSlot) (addr :=
      (site.st.frame.slots site.dst).toNat + site.offset + piece.1) (st :=
      { midFst with frame := frame' })
      (by
        rw [Nat.add_assoc]
        exact effectiveAddr_ofNat (by omega) (by simp [Flat.Operand.eval, dstSame]))
      (by simpa [fresh.mem] using writable_within ok.writable (start := piece.1) (by omega))
  refine
    ⟨_,
      Reaches.seqs_cons (Reaches.bin midFst site.alloc.nextSlot .shr site.word (.imm (8 * piece.1)))
        stored,
      ⟨fun n lt => by simpa [frame', Nat.ne_of_lt lt] using fresh.slots n lt, fresh.dataAddr, ?_,
        fresh.world, fresh.cost⟩⟩
  have h8lt : 8 * piece.1 < width.bits := by omega
  have h8o : 8 * piece.1 % 2 ^ width.bits = 8 * piece.1 :=
    Nat.mod_eq_of_lt (by rcases bits with h | h <;> rw [h] at h8lt ⊢ <;> omega)
  have hAppend :=
    writeBytes_append site.st.mem ((site.st.frame.slots site.dst).toNat + site.offset)
      (Memory.natBytes (site.word.eval site.st.frame).toNat piece.1)
      (Memory.natBytes ((site.word.eval site.st.frame).toNat / 256 ^ piece.1) piece.2.bytes)
  simp only [Memory.natBytes_length] at hAppend
  simp only [fresh.mem, Memory.writeNat, Operand.eval_slot, frame', Frame.set_slots, ↓reduceIte,
    wordSame, Flat.BinOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, h8o, Nat.mod_eq_of_lt h8lt, Nat.pow_mul, hAppend, ← natBytes_add]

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
  have hFresh := freshSlot_bind_ok lowered
  obtain ⟨hCode, -⟩ := M.pure_ok.1 hFresh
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
      wb
      (fun off pw midFst _ inside fresh =>
        wordToBytes_step (width := ⟨w, ok.bits⟩) (site := site) (midFst := midFst) (piece :=
          (off, pw)) ok inside fresh)
      (by simpa [Memory.natBytes, writeBytes_nil] using OnlyFresh.refl _ _)

/-! ## Hoare and word-load bridges for `FreshPhase` -/

section FreshPhaseBridges

-- Shared Flat word width, context, allocators, and state for `FreshPhase` bridges.
variable {w : Nat} {ctx : Flat.Ctx w} {a b : Alloc} {stF : Flat.State w} {P Q : Flat.State w → Prop}

/-- Lifts a zero-cost `FlatSpec` with fresh-slot write-footprint into a `FreshPhase`. -/
private theorem FreshPhase.of_flatSpec {code : Flat.Stmt}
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
  obtain ⟨hReach, hFresh, hPost⟩ := hRun
  have hGrows : Alloc.Grows a b := by
    simp only [bytesToWord] at lowered
    have hF := freshSlot_bind_ok lowered
    obtain ⟨-, hB⟩ := M.pure_ok.1 hF
    rw [← hB]
    exact (Alloc.Grows.bump a 1).trans (Alloc.Grows.bump _ 1)
  exact ⟨fst', hReach, hFresh, hGrows, hPost⟩

end FreshPhaseBridges

section FreshPhaseSext32

-- Shared target width, Flat context, allocators, and starting state for `FreshPhase.of_sext32`.
variable {width : Width} {ctx : Flat.Ctx width.bits} {a b : Alloc} {fst : Flat.State width.bits}

/-- Wraps `sext32_reaches` into a `FreshPhase`. -/
public theorem FreshPhase.of_sext32 {dst : Nat} {op : Flat.Operand} (bits : width.bits = 64)
    (ht : a.nextSlot ≤ dst) (hGrows : Alloc.Grows a b) :
    FreshPhase ctx a b (sext32 dst op) fst fun fst' =>
      (fst'.frame.slots dst).toNat =
        Scalar.word .w64 .i32 ((op.eval fst.frame).toNat % 2 ^ 32) := by
  obtain ⟨fst', hRun⟩ := sext32_reaches bits ⟨ctx, a, fst, dst, op⟩ ht
  obtain ⟨hReach, hFresh, hPost⟩ := hRun
  exact ⟨fst', hReach, hFresh, hGrows, hPost⟩

end FreshPhaseSext32

/-- Wraps `atomWide_word` directly as a `FreshPhase`. -/
public theorem FreshPhase.of_atomWide (inv : Inv run scope alloc st fst) {call : AtomWideCall}
    (ok : AtomWideCallOk width scope alloc st call) :
    FreshPhase run.flat alloc call.after call.code fst fun fst' =>
      call.lo.eval fst'.frame = BitVec.ofNat width.bits (call.val % 2 ^ width.bits) ∧
        call.hi.eval fst'.frame = BitVec.ofNat width.bits (call.val / 2 ^ width.bits) := by
  obtain ⟨fst', hRun⟩ := atomWide_word inv ok
  obtain ⟨hReach, hFresh, hPost⟩ := hRun
  exact ⟨fst', hReach, hFresh, grows_atomWide scope call.atom alloc _ call.after ok.lowered, hPost⟩

end Millipede.Lower.Sim
