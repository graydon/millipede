module

public import Millipede.Compile.LowerSimStore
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

@[simp]
public theorem Operand.eval_slot {w : Nat} (frame : Flat.Frame w) (k : Nat) :
    (Flat.Operand.slot k).eval frame = frame.slots k :=
  rfl

@[simp]
public theorem Operand.eval_imm {w : Nat} (frame : Flat.Frame w) (v : Nat) :
    (Flat.Operand.imm v).eval frame = BitVec.ofNat w v :=
  rfl

/-! ## Words and their bytes -/

/-- The bytes of a number below a word depend only on the number modulo the word. -/
public theorem natBytes_mod (w : Nat) (hw : w = 32 ∨ w = 64) (x count : Nat) (small : count ≤ w / 8) :
    Memory.natBytes (x % 2 ^ w) count = Memory.natBytes x count := by
  have dvd : 256 ^ count ∣ 2 ^ w := by
    rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
    exact Nat.pow_dvd_pow 2 (by rcases hw with rfl | rfl <;> omega)
  rw [← Memory.natBytes_mod, Nat.mod_mod_of_dvd _ dvd, Memory.natBytes_mod]

/-- The bytes of a number split at any count. -/
private theorem natBytes_add_aux (x a b : Nat) :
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
      rw [Ty.encodeIn]; exact Option.map_eq_some_iff.2 ⟨w, word, rfl⟩
    | _ => simp [wordOf] at word
  | _ => simp [wordOf] at word

/-- A word-held value whose bytes are in memory holds a word whose bytes they are: the number of
the bytes, unless the value is a narrow signed scalar, whose word extends its sign. -/
private theorem encodeIn_word_inv {bytes : List UInt8} (isWord : Ty.isWord width ty = true)
    (enc : Ty.encodeIn width homeOf ty v = some bytes) :
    ty.admits width v = true ∧
      ∃ w,
        wordOf width homeOf ty v = some w ∧
          bytes = Memory.natBytes w (ty.size width) ∧
          (w < 256 ^ ty.size width ∨
            ty.size width = width.bytes ∨
            ∃ n, ty = .scalar .i32 ∧ v = .scalar .i32 n ∧ n < 256 ^ ty.size width) := by
  cases ty <;> simp only [Ty.isWord, Bool.false_eq_true] at isWord
  · cases v
    case scalar s'
      n =>
      simp only [Ty.encodeIn, Ty.encode, Ty.admits, wordOf, Ty.size, Ty.shape] at enc ⊢
      split at enc <;> cases enc
      rename_i s h
      obtain ⟨rfl, lt⟩ : s = s' ∧ n < s.size width := by simpa [Bool.and_eq_true] using h
      have hle : s.bytes width ≤ width.bytes := by simpa [Ty.isWord] using isWord
      have small := Nat.lt_of_lt_of_le lt (Layout.scalar_size_le width s)
      refine ⟨by simp [lt], s.word width n, by simp [hle], (natBytes_word s n).symm, ?_⟩
      by_cases hs : s = .i32
      · exact .inr (.inr ⟨n, hs ▸ rfl, hs ▸ rfl, small⟩)
      · exact
          .inl
            (by
              rw [Scalar.word_of_ne width hs]; exact small)
    all_goals cases enc
  · cases v
    case ref path =>
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.1 enc; exact ⟨rfl, w, hw, rfl, .inr (.inl rfl)⟩
    all_goals cases enc

/-- The number of bytes `wordBytes` gives a word-held type is its size. -/
public theorem wordBytes_ok {k : Nat} {a a' : Alloc} (h : wordBytes width ty a = .ok (k, a')) :
    k = ty.size width ∧ a' = a := by
  cases ty <;> simp only [wordBytes, M.refuse_ok, M.pure_ok] at h
  all_goals obtain ⟨rfl, rfl⟩ := h; simp [Ty.size, Ty.shape]

/-! ## Sources -/

/-- Where a source holds the value `v` of type `ty` in `fst`. Proof-only evidence. -/
@[expose] public def SrcAt {width : Width} (homeOf : Path → Option PathHome) (fst : Flat.State width.bits) (ty : Ty)
    (v : Val) : Src → Prop
  | .none => ty = .unit ∧ v = .unit
  | .word op =>
    ty.admits width v = true ∧
      ∃ w, wordOf width homeOf ty v = some w ∧ op.eval fst.frame = BitVec.ofNat width.bits w
  | .pair n => Holds width homeOf fst ⟨ty, .pair n, true⟩ v
  | .wide lo hi =>
    ∃ s val,
      ty = .scalar s ∧ v = .scalar s val ∧ width.bytes < s.bytes width ∧ ty.admits width v = true ∧
        lo.eval fst.frame = BitVec.ofNat width.bits (val % 2 ^ width.bits) ∧
        hi.eval fst.frame = BitVec.ofNat width.bits (val / 2 ^ width.bits)
  | .mem a o =>
    ∃ bytes,
      Ty.encodeIn width homeOf ty v = some bytes ∧
        (0 < bytes.length → (fst.frame.slots a).toNat + o + bytes.length ≤ 2 ^ width.bits) ∧
        fst.mem.readable ((fst.frame.slots a).toNat + o) bytes.length = true ∧
        fst.mem.readBytes ((fst.frame.slots a).toNat + o) bytes.length = bytes

/-- The slots a source reads. -/
@[expose] public def srcSlots : Src → List Nat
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
    rw [fresh.operand (op := op) fun k hk =>
        below k
          (by
            cases hk; simp [srcSlots])];
    exact hw.2
  | pair n =>
    exact
      Holds.congr (cell := ⟨ty, .pair n, true⟩) h
        (fun m hm => fresh.slots m (below m (by simpa [Cell.slots, srcSlots] using hm))) fresh.mem
  | wide lo hi =>
    obtain ⟨s, val, rfl, rfl, wide, admits, hlo, hhi⟩ := h
    refine ⟨s, val, rfl, rfl, wide, admits, ?_, ?_⟩
    · rw [fresh.operand (op := lo) fun k hk =>
          below k (by cases hk; simp [srcSlots, operandSlots])]
      exact hlo
    · rw [fresh.operand (op := hi) fun k hk =>
          below k (by cases hk; simp [srcSlots, operandSlots])]
      exact hhi
    | mem a o =>
    rw [SrcAt, fresh.slots a (below a (by simp [srcSlots])), fresh.mem]; exact h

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

private theorem srcAt_pair {homeOf : Path → Option PathHome} {fst : Flat.State width.bits}
    {ty : Ty} {v : Val} {n : Nat} (h : SrcAt homeOf fst ty v (.pair n)) :
    (∃ ex elem, ty = .slice ex elem) ∨
      ∃ s val, ty = .scalar s ∧ v = .scalar s val ∧ width.bytes < s.bytes width ∧
        ty.admits width v = true ∧
        fst.frame.slots n = BitVec.ofNat width.bits (val % 2 ^ width.bits) ∧
        fst.frame.slots (n + 1) = BitVec.ofNat width.bits (val / 2 ^ width.bits) := by
  cases ty <;> cases v <;> simp [SrcAt, Holds] at h
  · obtain ⟨rfl, hwide⟩ := h
    exact .inr ⟨_, _, rfl, rfl, hwide⟩
  · exact .inl ⟨_, _, rfl⟩

/-- `copy` leaves what `Stored` says, for every source and destination it accepts, at a cost
higher by the iterations of its word loop, which the allocation state counts. -/
public theorem copy_stored {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc}
    (ready : CopyReady homeOf alloc mid fst ty v src dest)
    (lowered : copy width ty src dest mid = .ok (code, after)) :
    ∃ fst' charged,
      mid.work + charged ≤ after.work ∧
        Reaches ctx code fst { fst' with cost := fst'.cost + charged } ∧
        Stored homeOf alloc ty v fst fst' dest := by
  obtain ⟨grows, holds, srcBelow, destBelow, fits, room, pairApart, memApart⟩ := ready
  -- only a copy from memory to memory runs a word loop, and every other copy charges nothing
  suffices
    (∃ fst', Reaches ctx code fst fst' ∧ Stored homeOf alloc ty v fst fst' dest) ∨
      ∃ fst' charged,
        mid.work + charged ≤ after.work ∧
          Reaches ctx code fst { fst' with cost := fst'.cost + charged } ∧
          Stored homeOf alloc ty v fst fst' dest
    from
    this.elim
      (fun ⟨fst', reach, stored⟩ =>
        ⟨fst', 0, (grows_copy width ty src dest mid code after lowered).work, reach, stored⟩)
      id
  cases dest with
  | none =>
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered; exact .inl ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _⟩
  | slot n =>
    cases src with
    | none =>
      obtain ⟨rfl, -⟩ := holds; simp [destFits, Ty.isWord] at fits
    | pair _ | wide _ _ => simp [copy, M.refuse_ok] at lowered
    | word op =>
      obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered; obtain ⟨admits, w, word, opWord⟩ := holds
      exact
        .inl
          ⟨_, Reaches.mov fst n op, op.eval fst.frame, OnlyFresh.refl _ _, admits, w, word, by
            simp [opWord]⟩
      | mem a o =>
      simp only [copy, M.bind_ok] at lowered
      obtain ⟨k, a₁, kOk, access, a₂, accessOk, lowered⟩ := lowered
      obtain ⟨rfl, rfl⟩ := wordBytes_ok kOk; obtain ⟨wBytes, rfl⟩ := accessOf_ok accessOk
      have pos : 0 < ty.size width := wBytes ▸ Width.bytes_pos access
      obtain ⟨bytes, enc, fitsSrc, readable, read⟩ := holds
      obtain ⟨admits, w, word, rfl, small⟩ := encodeIn_word_inv fits enc
      have len := Ty.encodeIn_length width homeOf ty v _ enc; rw [len] at fitsSrc readable read
      have load :=
        Reaches.load (ctx := ctx) (dst := n) (base := .slot a) (offset := o)
          (effectiveAddr_of_fits pos (fitsSrc pos))
          (by
            rw [wBytes]; exact readable)
      simp only [wBytes, readNat_eq_bytesToNat, Operand.eval_slot, read] at load
      by_cases narrow :
        ∃ s, ty = .scalar s ∧ (s.signed && decide (s.bytes width < width.bytes)) = true
      · obtain ⟨s, rfl, sg⟩ := narrow
        obtain ⟨rfl, rfl⟩ := by simpa only [sg, ↓reduceIte, M.pure_ok] using lowered
        cases v <;>
          simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
            reduceCtorEq] at admits
        obtain ⟨rfl, lt⟩ := admits
        simp only [wordOf] at word
        split at word <;> simp only [Option.some.injEq, reduceCtorEq] at word
        subst word
        rename_i m _
        have mLt : m < 256 ^ s.bytes width := Nat.lt_of_lt_of_le lt (Layout.scalar_size_le width s)
        have pLe : 256 ^ s.bytes width ≤ 2 ^ width.bits := by
          rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul]
          have hle : s.bytes width ≤ width.bytes := by
            simpa [destFits, Ty.isWord] using fits
          exact Nat.pow_le_pow_right (by omega)
            (by rcases width.valid with hw | hw <;> simp [Width.bytes, hw] at hle ⊢ <;> omega)
        have hle : s.bytes width ≤ width.bytes := by
          simpa [destFits, Ty.isWord] using fits
        exact
          .inl
            ⟨_,
              load.seq
                ⟨2, by
                  rw [exec_canonOf_word ctx 0 s n m _
                      (by
                        simp only [Frame.set_slots, ↓reduceIte,
                          show Ty.size width (.scalar s) = s.bytes width from rfl, natBytes_word,
                          Layout.bytesToNat_natBytes, BitVec.toNat_ofNat,
                          Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le mLt pLe), Nat.pow_mul,
                          Nat.mod_eq_of_lt mLt])];
                  simp⟩,
              BitVec.ofNat width.bits (s.word width m), OnlyFresh.refl _ _, by
              simp [Holds, Ty.admits, wordOf, lt, hle]⟩
      · obtain ⟨rfl, rfl⟩ : code = .load n access (.slot a) o ∧ a₂ = after := by
          cases ty with
          | scalar
            s =>
            simp only [Bool.and_eq_true, decide_eq_true_eq,
              show ¬(s.signed = true ∧ s.bytes width < width.bytes) from fun h =>
                  narrow ⟨s, rfl, by simp [h]⟩,
              ↓reduceIte, M.pure_ok] at lowered
            exact ⟨lowered.1.symm, lowered.2⟩
          | _ =>
            simp only [M.pure_ok] at lowered; exact ⟨lowered.1.symm, lowered.2⟩
        refine .inl ⟨_, load, _, OnlyFresh.refl _ _, admits, w, word, ?_⟩
        simp only [Frame.set_slots, ↓reduceIte, Layout.bytesToNat_natBytes]
        rcases small with lt | eq | ⟨-, rfl, -⟩
        · rw [Nat.mod_eq_of_lt lt]
        · exact BitVec.eq_of_toNat_eq (by
            have hpow : (256 : Nat) ^ width.bytes = 2 ^ width.bits := by
              rcases width.valid with hw | hw <;> simp [Width.bytes, hw]
            simp [eq, hpow])
        · rcases width.valid with hw | hw
          · exact BitVec.eq_of_toNat_eq (by
              simp [Ty.size, Ty.shape, Scalar.bytes, Width.bytes, hw])
          · exact (narrow ⟨.i32, rfl, by simp [Scalar.signed, Scalar.bytes, Width.bytes, hw]⟩).elim
  | pair g =>
    cases src with
    | none =>
      obtain ⟨rfl, -⟩ := holds; simp [destFits, Ty.isWide] at fits
    | word _ => simp [copy, M.refuse_ok] at lowered
    | wide lo hi =>
      obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered
      obtain ⟨s, val, rfl, rfl, wide, admits, hlo, hhi⟩ := holds
      have hne : hi ≠ .slot g := pairApart.2.1 lo hi g rfl rfl
      have second :=
        Reaches.mov (ctx := ctx) { fst with frame := fst.frame.set g (lo.eval fst.frame) } (g + 1) hi
      have hhi' : hi.eval (fst.frame.set g (lo.eval fst.frame)) = hi.eval fst.frame := by
        cases hi with
        | slot m =>
          have hm : m ≠ g := fun eq => hne (eq ▸ rfl)
          simp [Flat.Operand.eval, Frame.set_slots, hm]
        | imm _ => rfl
      refine
        .inl
          ⟨_, Reaches.seqs_cons (Reaches.mov fst g lo) second, lo.eval fst.frame, hi.eval fst.frame,
            ?_, ?_⟩
      · rw [hhi']; exact OnlyFresh.refl _ _
      · simp [Holds, admits, wide, Frame.set_slots]
        rw [hhi', hlo, hhi]; exact ⟨rfl, rfl⟩
    | mem a o =>
      simp only [copy, M.bind_ok, M.pure_ok] at lowered
      obtain ⟨fw, a₁, accessOk, rfl, rfl⟩ := lowered
      obtain ⟨wBytes, -⟩ := accessOf_ok accessOk
      obtain ⟨bytes, enc, fitsSrc, readable, read⟩ := holds
      have len := Ty.encodeIn_length width homeOf ty v _ enc
      have hwide : ∃ s val, ty = .scalar s ∧ v = .scalar s val ∧ width.bytes < s.bytes width ∧
          ty.admits width v = true ∧ bytes = Memory.natBytes val 8 := by
        cases ty <;> cases v <;>
          simp [destFits, Ty.isWide, Ty.encodeIn, Ty.encode] at fits enc
        · obtain ⟨⟨rfl, lt⟩, rfl⟩ := enc
          rename_i s val
          have h8 : s.bytes width = 8 := by
            rcases width.valid with hw | hw <;> cases s <;>
              simp [Scalar.bytes, Width.bytes, hw] at fits ⊢
          exact ⟨s, val, rfl, rfl, fits, by simp [Ty.admits, lt], h8 ▸ rfl⟩
      obtain ⟨s, val, rfl, rfl, wide, admits, rfl⟩ := hwide
      have hw32 : width.bits = 32 ∧ width.bytes = 4 := by
        rcases width.valid with hw | hw <;> cases s <;> simp [Scalar.bytes, Width.bytes, hw] at wide ⊢
      rw [Memory.natBytes_length] at fitsSrc readable read
      have at0 : effectiveAddr (fst.frame.slots a) o = (fst.frame.slots a).toNat + o :=
        effectiveAddr_of_fits (by omega) (fitsSrc (by omega))
      have at4 : effectiveAddr (fst.frame.slots a) (o + 4) =
          (fst.frame.slots a).toNat + o + 4 :=
        effectiveAddr_ofNat (by have := fitsSrc (by omega); omega) rfl
      have hread : fst.mem.readBytes ((fst.frame.slots a).toNat + o) 4 = Memory.natBytes val 4 ∧
          fst.mem.readBytes ((fst.frame.slots a).toNat + o + 4) 4 =
            Memory.natBytes (val / 2 ^ 32) 4 := by
        rw [show (8 : Nat) = 4 + 4 from rfl, readBytes_add, natBytes_add_aux,
          show (256 : Nat) ^ 4 = 2 ^ 32 by decide] at read
        exact List.append_inj read (by simp [readBytes_length])
      have load1 :=
        Reaches.load (ctx := ctx) (dst := g) (base := .slot a) (offset := o) at0
          (by rw [wBytes, hw32.2]; exact readable_within (start := 0) (len := 4) readable (by decide))
      have hne : a ≠ g := pairApart.2.2 a o g rfl rfl
      let v1 := BitVec.ofNat width.bits (Memory.readNat fst.mem ((fst.frame.slots a).toNat + o) fw.bytes)
      have load2 :=
        Reaches.load (ctx := ctx) (st := { fst with frame := fst.frame.set g v1 }) (dst := g + 1)
          (base := .slot a) (offset := o + 4) (addr := (fst.frame.slots a).toNat + o + 4)
          (by simpa only [effectiveAddr, Flat.Operand.eval, Frame.set_slots, hne, ↓reduceIte] using at4)
          (by rw [wBytes, hw32.2]; exact readable_within (start := 4) (len := 4) readable (by decide))
      simp only [v1, wBytes, hw32.2, readNat_eq_bytesToNat, hread.1, hread.2,
        Layout.bytesToNat_natBytes] at load1 load2
      refine .inl ⟨_, Reaches.seqs_cons (by simpa [wBytes, hw32.2] using load1)
          (by simpa [wBytes, hw32.2, seqs] using load2), _, _, OnlyFresh.refl _ _, ?_⟩
      have hlt : val < 2 ^ 64 := by
        have h8 : s.bytes width = 8 := by
          rcases width.valid with hw | hw <;> cases s <;> simp [Scalar.bytes, Width.bytes, hw] at wide ⊢
        exact Nat.lt_of_lt_of_le (by simpa [Ty.admits] using admits)
          ((show 256 ^ s.bytes width = 2 ^ 64 by rw [h8]) ▸ Layout.scalar_size_le width s)
      have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
      have hmod1 : val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt val (by decide)
      have hmod2 : val / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hlt)
      simp [Holds, admits, wide, Frame.set_slots, hw32.1]
      exact BitVec.eq_of_toNat_eq (by simp [Nat.mod_eq_of_lt hmod2])
    | pair f =>
      obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered
      have second :=
        Reaches.mov (ctx := ctx) { fst with frame := fst.frame.set g (fst.frame.slots f) } (g + 1)
          (.slot (f + 1))
      simp only [Flat.Operand.eval, Frame.set_slots, ite_false,
        show f + 1 ≠ g by
            have := pairApart.1 f g rfl rfl; omega] at second
      refine
        .inl
          ⟨_, Reaches.seqs_cons (Reaches.mov fst g (.slot f)) second, fst.frame.slots f,
            fst.frame.slots (f + 1), OnlyFresh.refl _ _, ?_⟩
      rcases srcAt_pair holds with ⟨ex, elem, rfl⟩ | ⟨s, val, rfl, rfl, wide, admits, hlo, hhi⟩
      · cases v <;>
          simp only [SrcAt, Holds, SliceHolds, Frame.set_slots, ite_true, ite_false,
            show g ≠ g + 1 by omega] at holds ⊢ <;>
          exact holds
      · simp [Holds, admits, wide, Frame.set_slots, hlo, hhi]
  | mem b p =>
    cases src with
    | none =>
      obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered; obtain ⟨rfl, rfl⟩ := holds
      exact
        .inl
          ⟨fst, Reaches.skip fst, [], by simp [Ty.encodeIn], by
            simpa [writeBytes_nil] using OnlyFresh.refl alloc fst⟩
    | pair f =>
      rcases srcAt_pair holds with ⟨_, _, rfl⟩ | ⟨s, val, rfl, rfl, wide, admits, hlo, hhi⟩
      · cases fits
      · simp only [copy, M.bind_ok, M.pure_ok] at lowered
        obtain ⟨fw, a₁, accessOk, rfl, rfl⟩ := lowered
        obtain ⟨wBytes, -⟩ := accessOf_ok accessOk
        have hw32 : width.bits = 32 ∧ width.bytes = 4 ∧ s.bytes width = 8 := by
          rcases width.valid with hw | hw <;> cases s <;>
            simp [Scalar.bytes, Width.bytes, hw] at wide ⊢
        have pos : 0 < Ty.size width (.scalar s) := by simp [Ty.size, Ty.shape, hw32.2.2]
        obtain ⟨fitsDst, writable⟩ := room b p rfl pos
        have at0 := effectiveAddr_of_fits (word := fst.frame.slots b) pos fitsDst
        have at4 : effectiveAddr (fst.frame.slots b) (p + width.bytes) =
            (fst.frame.slots b).toNat + p + 4 := by
          rw [hw32.2.1, Nat.add_assoc]; exact effectiveAddr_ofNat (by simp [Ty.size, Ty.shape, hw32.2.2] at fitsDst; omega) rfl
        have hlt : val < 2 ^ 64 :=
          Nat.lt_of_lt_of_le (by simpa [Ty.admits] using admits)
            ((show 256 ^ s.bytes width = 2 ^ 64 by rw [hw32.2.2]) ▸
              Layout.scalar_size_le width s)
        have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
        have s1 :=
          Reaches.store (ctx := ctx) (base := .slot b) (offset := p) (src := .slot f) at0
            (by rw [wBytes, hw32.2.1]; exact writable_within (start := 0) (len := 4) writable (by simp [Ty.size, Ty.shape, hw32.2.2]))
        have s2 :=
          Reaches.store (ctx := ctx)
            (st := { fst with frame := fst.frame, mem := fst.mem.writeNat ((fst.frame.slots b).toNat + p) width.bytes (fst.frame.slots f).toNat })
            (base := .slot b) (offset := p + width.bytes) (src := .slot (f + 1)) at4
            (by rw [wBytes, hw32.2.1, Memory.writeNat, writable_writeBytes]; exact writable_within (start := 4) (len := 4) writable (by simp [Ty.size, Ty.shape, hw32.2.2]))
        refine .inl ⟨_, Reaches.seqs_cons (by simpa [wBytes] using s1) (by simpa [wBytes, seqs] using s2), _, by simp [Ty.encodeIn, Ty.encode, Ty.admits] at admits ⊢; exact ⟨admits, rfl⟩, ?_⟩
        rw [at0, Memory.writeNat, Memory.writeNat, hw32.2.1]
        have hmod1 : val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt val (by decide)
        have hmod2 : val / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hlt)
        simp only [Flat.Operand.eval, hlo, hhi, BitVec.toNat_ofNat, hw32.1, Nat.mod_mod,
          Nat.mod_eq_of_lt hmod1, Nat.mod_eq_of_lt hmod2]
        have hadd := writeBytes_append fst.mem ((fst.frame.slots b).toNat + p)
          (Memory.natBytes (val % 2 ^ 32) 4) (Memory.natBytes (val / 2 ^ 32) 4)
        rw [Memory.natBytes_length] at hadd
        rw [hadd, natBytes_mod 32 (Or.inl rfl) val 4 (Nat.le_refl 4),
          show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ← natBytes_add_aux,
          show (4 : Nat) + 4 = 8 from rfl, hw32.2.2]
        exact OnlyFresh.refl _ _
    | wide lo hi =>
      obtain ⟨s, val, rfl, rfl, wide, admits, hlo, hhi⟩ := holds
      simp only [copy, M.bind_ok, M.pure_ok] at lowered
      obtain ⟨fw, a₁, accessOk, rfl, rfl⟩ := lowered
      obtain ⟨wBytes, -⟩ := accessOf_ok accessOk
      have hw32 : width.bits = 32 ∧ width.bytes = 4 ∧ s.bytes width = 8 := by
        rcases width.valid with hw | hw <;> cases s <;>
          simp [Scalar.bytes, Width.bytes, hw] at wide ⊢
      have pos : 0 < Ty.size width (.scalar s) := by simp [Ty.size, Ty.shape, hw32.2.2]
      obtain ⟨fitsDst, writable⟩ := room b p rfl pos
      have at0 := effectiveAddr_of_fits (word := fst.frame.slots b) pos fitsDst
      have at4 : effectiveAddr (fst.frame.slots b) (p + width.bytes) =
          (fst.frame.slots b).toNat + p + 4 := by
        rw [hw32.2.1, Nat.add_assoc]; exact effectiveAddr_ofNat (by simp [Ty.size, Ty.shape, hw32.2.2] at fitsDst; omega) rfl
      have hlt : val < 2 ^ 64 :=
        Nat.lt_of_lt_of_le (by simpa [Ty.admits] using admits)
          ((show 256 ^ s.bytes width = 2 ^ 64 by rw [hw32.2.2]) ▸
            Layout.scalar_size_le width s)
      have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
      have s1 :=
        Reaches.store (ctx := ctx) (base := .slot b) (offset := p) (src := lo) at0
          (by rw [wBytes, hw32.2.1]; exact writable_within (start := 0) (len := 4) writable (by simp [Ty.size, Ty.shape, hw32.2.2]))
      have s2 :=
        Reaches.store (ctx := ctx)
          (st := { fst with frame := fst.frame, mem := fst.mem.writeNat ((fst.frame.slots b).toNat + p) width.bytes (lo.eval fst.frame).toNat })
          (base := .slot b) (offset := p + width.bytes) (src := hi) at4
          (by rw [wBytes, hw32.2.1, Memory.writeNat, writable_writeBytes]; exact writable_within (start := 4) (len := 4) writable (by simp [Ty.size, Ty.shape, hw32.2.2]))
      refine .inl ⟨_, Reaches.seqs_cons (by simpa [wBytes] using s1) (by simpa [wBytes, seqs] using s2), _, by simp [Ty.encodeIn, Ty.encode, Ty.admits] at admits ⊢; exact ⟨admits, rfl⟩, ?_⟩
      rw [at0, Memory.writeNat, Memory.writeNat, hw32.2.1, hlo, hhi]
      have hmod1 : val % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt val (by decide)
      have hmod2 : val / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hlt)
      simp only [BitVec.toNat_ofNat, hw32.1,
        Nat.mod_eq_of_lt hmod1, Nat.mod_eq_of_lt hmod2]
      have hadd := writeBytes_append fst.mem ((fst.frame.slots b).toNat + p)
        (Memory.natBytes (val % 2 ^ 32) 4) (Memory.natBytes (val / 2 ^ 32) 4)
      rw [Memory.natBytes_length] at hadd
      rw [hadd, natBytes_mod 32 (Or.inl rfl) val 4 (Nat.le_refl 4),
        show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ← natBytes_add_aux,
        show (4 : Nat) + 4 = 8 from rfl, hw32.2.2]
      exact OnlyFresh.refl _ _
    | word op =>
      simp only [copy, M.bind_ok, M.pure_ok] at lowered
      obtain ⟨k, a₁, kOk, access, a₂, accessOk, rfl, rfl⟩ := lowered
      obtain ⟨rfl, rfl⟩ := wordBytes_ok kOk; obtain ⟨wBytes, rfl⟩ := accessOf_ok accessOk
      have pos : 0 < ty.size width := wBytes ▸ Width.bytes_pos access
      obtain ⟨admits, w, word, opWord⟩ := holds
      have kSmall : ty.size width ≤ 8 := by
        rw [← wBytes]; cases access <;> decide
      obtain ⟨fitsDst, writable⟩ := room b p rfl pos
      have at_ := effectiveAddr_of_fits (word := fst.frame.slots b) pos fitsDst
      refine
        .inl
          ⟨_,
            Reaches.store (ctx := ctx) (base := .slot b) (offset := p) (src := op) at_
              (wBytes ▸ writable),
            _, encodeIn_word admits word, ?_⟩
      have hle : ty.size width ≤ width.bits / 8 := by
        rw [← wBytes]
        rcases width.valid with hw | hw <;> cases access <;> simp [Flat.Width.bytes, hw]
        cases ty <;> cases v <;>
          simp [Ty.admits, wordOf, Ty.size, Ty.shape, Scalar.bytes, Width.bytes, hw, Flat.Width.bytes] at admits word wBytes
        obtain ⟨rfl, -⟩ := admits
        cases ‹Scalar› <;> simp at word wBytes <;> omega
      rw [Memory.writeNat, at_, opWord, wBytes, BitVec.toNat_ofNat,
        natBytes_mod width.bits width.valid w _ hle]
      exact OnlyFresh.refl _ _
    | mem a o =>
      simp only [copy] at lowered; obtain ⟨bytes, enc, fitsSrc, readable, read⟩ := holds
      have len := Ty.encodeIn_length width homeOf ty v _ enc; rw [len] at fitsSrc readable read
      by_cases zero : ty.size width = 0
      · obtain rfl : bytes = [] := List.eq_nil_of_length_eq_zero (len.trans zero)
        have hp0 : pieces width.bytes 0 = [] := by
          rcases width.valid with hw | hw <;> simp [Width.bytes, hw, pieces]
        obtain ⟨t, a₁, -, rfl, rfl⟩ := by
          simpa only [zero, copyBytes, hp0, List.flatMap_nil, seqs, M.bind_ok, freshSlot_ok,
            Nat.zero_le, ↓reduceIte, M.pure_ok] using lowered
        exact
          .inl
            ⟨fst, Reaches.skip fst, [], enc, by
              simpa [writeBytes_nil] using OnlyFresh.refl alloc fst⟩
      have pos : 0 < ty.size width := Nat.pos_of_ne_zero zero
      obtain ⟨fitsDst, writable⟩ := room b p rfl pos; have fitsSrc := fitsSrc pos
      obtain ⟨fst', charged, le, reach, fresh⟩ :=
        copyBytes_reaches (ctx := ctx) (slots := ⟨a, o, b, p⟩) (copy :=
          ⟨(fst.frame.slots a).toNat + o, (fst.frame.slots b).toNat + p, ty.size width, fst.mem⟩)
          (by simpa [Width.bytes] using lowered)
          { bits := width.valid, srcBelow := srcBelow a (by simp [srcSlots]),
            dstBelow := destBelow b (by simp [destReads]),
            ok :=
              ⟨by
                dsimp only; omega, by
                dsimp only; omega, readable, writable, memApart a o b p rfl rfl⟩,
            mem := rfl, srcAt := rfl, dstAt := rfl }
      exact
        .inr
          ⟨fst', charged, le, reach, bytes, enc, by
            simpa [ByteCopy.after, read, effectiveAddr_of_fits pos fitsDst] using fresh.mono grows⟩
  | wide _ _ =>
    cases src <;> simp [copy, M.pure_ok, M.refuse_ok] at lowered
    obtain ⟨rfl, -⟩ := holds; simp [destFits, Ty.isWide] at fits

/-- A copy that is not from memory to memory allocates no word loop. -/
private theorem copy_work {alloc after : Alloc} (lowered : copy width ty src dest alloc = .ok (code, after))
    (flat : ∀ a o b p, src = .mem a o → dest = .mem b p → False) : after.work = alloc.work := by
  cases dest <;> cases src <;>
    simp only [copy, M.bind_ok, M.pure_ok, M.refuse_ok] at lowered
  all_goals
    first
    | exact lowered.elim
    | exact congrArg Alloc.work lowered.2.symm
    | (obtain ⟨_, _, h, _, _, h', -, rfl⟩ := lowered; rw [(accessOf_ok h').2, (wordBytes_ok h).2])
    | (obtain ⟨_, _, h', -, rfl⟩ := lowered; exact congrArg Alloc.work (accessOf_ok h').2)
    | (obtain ⟨_, _, h', -, rfl⟩ := M.bind_ok.1 lowered; exact congrArg Alloc.work (accessOf_ok h').2)
    | ( obtain ⟨_, _, h, _, _, h', load⟩ := lowered;
        rw [← (wordBytes_ok h).2, ← (accessOf_ok h').2]
        cases ty <;>
          first
          | exact congrArg Alloc.work (M.pure_ok.1 load).2.symm
          |
            (simp only at load;
             split at load <;> exact congrArg Alloc.work (M.pure_ok.1 load).2.symm))
    | exact (flat _ _ _ _ rfl rfl).elim

/-- A copy that is not from memory to memory charges nothing and leaves what `Stored` says. -/
public theorem copy_stored_flat {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc}
    (ready : CopyReady homeOf alloc mid fst ty v src dest)
    (lowered : copy width ty src dest mid = .ok (code, after))
    (flat : ∀ a o b p, src = .mem a o → dest = .mem b p → False) :
    ∃ fst', Reaches ctx code fst fst' ∧ Stored homeOf alloc ty v fst fst' dest := by
  obtain ⟨fst', charged, le, reach, stored⟩ := copy_stored (ctx := ctx) ready lowered
  obtain rfl : charged = 0 := by
    have := copy_work lowered flat; omega
  exact ⟨fst', reach, stored⟩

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

/-- The code that finds an atom leaves its value where `AtomFound` says. -/
public theorem atomSrc_found {alloc mid : Alloc} (inv : Inv run scope alloc st fst) {a : Atom}
    (lowered : atomSrc scope a alloc = .ok ((code, src, ty), mid))
    (value : a.eval width st.cells = some v) :
    ∃ fst', AtomFound run scope alloc mid code fst fst' ty v src := by
  -- code that finds the atom in place runs as `skip`
  have inPlace :
    SrcAt (homeIn run scope) fst ty v src →
      (∀ n ∈ srcSlots src, n < mid.nextSlot) →
      (∀ f, src = .pair f → ∃ c ∈ cellsOf run scope, f ∈ c.slots ∧ f + 1 ∈ c.slots) →
      (∀ t o, src ≠ .mem t o) →
      code = .skip →
      alloc = mid → ∃ fst', AtomFound run scope alloc mid code fst fst' ty v src := by
    rintro holds below pair notMem rfl rfl
    exact
      ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, holds, below, pair, fun t o h =>
        absurd h (notMem t o)⟩
  cases a with
  | unit =>
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered
    cases value
    exact inPlace ⟨rfl, rfl⟩ (by simp [srcSlots]) (by simp) (by simp) rfl rfl
  | lit s n =>
    simp only [atomSrc] at lowered; simp only [Atom.eval] at value
    split at value <;> cases value
    rename_i nLt
    by_cases hwide : scope.width.bytes < s.bytes scope.width
    · simp only [hwide, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at lowered
      obtain ⟨⟨⟨⟩, rfl, rfl⟩, rfl⟩ := lowered
      have hw32 : width.bits = 32 := by
        have hw' : width.bytes < s.bytes width := inv.scopeWidth ▸ hwide
        rcases width.valid with hw | hw <;> cases s <;> simp [Scalar.bytes, Width.bytes, hw] at hw' ⊢
      exact inPlace ⟨s, n, rfl, rfl, inv.scopeWidth ▸ hwide, by simp [Ty.admits, nLt],
          by simp [Flat.Operand.eval, hw32],
          by simp [Flat.Operand.eval, hw32]⟩
        (by simp [srcSlots, operandSlots]) (by simp) (by simp) rfl rfl
    · simp only [hwide, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at lowered
      obtain ⟨⟨⟨⟩, rfl, rfl⟩, rfl⟩ := lowered
      have hle : s.bytes width ≤ width.bytes := by rw [← inv.scopeWidth]; omega
      exact inPlace ⟨by simp [Ty.admits, *], _, by simp [wordOf, inv.scopeWidth, hle], rfl⟩
        (by simp [srcSlots]) (by simp) (by simp) rfl rfl
  | var idx =>
    simp only [Atom.eval] at value
    cases hv : scope.vars[idx]? with
    | none => simp [atomSrc, varSrc, hv] at lowered
    | some var =>
      have cell := cellsOf_var (run := run) hv
      have holds := inv.cells.2 idx _ _ cell value
      have slotBelow : ∀ n ∈ (varCell width run.dataAddr var).slots, n < alloc.nextSlot := fun n h =>
        (inv.allocated.slots n (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? cell, h⟩)).1
      simp only [atomSrc, varSrc, hv] at lowered
      cases home : var.home with
      | none =>
        obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 (by simpa [home] using lowered)
        simp only [varCell, home, Holds] at holds
        exact inPlace holds (by simp [srcSlots]) (by simp) (by simp) rfl rfl
      | slot m =>
        simp only [home] at lowered
        by_cases hwide : Ty.isWide scope.width var.ty
        · simp only [hwide, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at lowered
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := lowered
          cases hty_eq : var.ty <;> simp [hty_eq, Ty.isWide] at hwide
          rename_i s'
          have hwideW : Ty.isWide width (.scalar s') = true := by
            simp [Ty.isWide, ← inv.scopeWidth, hwide]
          rw [show varCell width run.dataAddr var = ⟨.scalar s', .pair m, var.writable⟩ by
              simp [varCell, home, hty_eq, hwideW]] at holds
          cases v <;> simp [Holds] at holds
          obtain ⟨rfl, hgt, hadmits, hlo, hhi⟩ := holds
          simp only [hty_eq] at inPlace
          exact
            inPlace ⟨s', _, rfl, rfl, hgt, hadmits, hlo, hhi⟩
              (fun n h => slotBelow n (by
                simp only [srcSlots, operandSlots, List.mem_append, List.mem_singleton] at h
                rcases h with rfl | rfl <;> simp [varCell, home, hty_eq, hwideW, Cell.slots]))
              (by simp) (by simp) (by simp) (by simp)
        · have hw' : Ty.isWide scope.width var.ty = false := Bool.eq_false_iff.mpr hwide
          have hwW : Ty.isWide width var.ty = false := by rw [← inv.scopeWidth]; exact hw'
          cases hty : var.ty
          case slice e el =>
            obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := by
              simpa only [hty, M.pure_ok, Prod.mk.injEq] using lowered
            rw [show varCell width run.dataAddr var = ⟨.slice e el, .pair m, var.writable⟩ by
                simp [varCell, home, hty, Ty.isWide]] at holds slotBelow cell
            exact
              inPlace holds (fun n h => slotBelow n (by simpa [Cell.slots, srcSlots] using h))
                (fun f h => by
                  cases h; exact ⟨_, List.mem_of_getElem? cell, by simp [Cell.slots]⟩)
                (fun _ _ h => nomatch h) rfl rfl
          all_goals
            simp only [hty] at lowered hw' hwW
            simp only [hw', ↓reduceIte, M.pure_ok, Prod.mk.injEq] at lowered
            obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := lowered
            rw [show varCell width run.dataAddr var = ⟨var.ty, .slot m, var.writable⟩ by
                simp [varCell, home, hty, hwW], hty] at holds
            rw [show varCell width run.dataAddr var = ⟨var.ty, .slot m, var.writable⟩ by
                simp [varCell, home, hty, hwW]] at slotBelow
            exact
              inPlace holds (fun n h => slotBelow n (by simpa [Cell.slots, srcSlots] using h))
                (by simp) (by simp) (by simp) (by simp)
      | frame
        off =>
        obtain ⟨t, a₁, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := by
          simpa only [home, M.bind_ok, M.pure_ok, freshSlot_ok, Prod.mk.injEq] using lowered
        rw [show varCell width run.dataAddr var = ⟨var.ty, .mem (run.dataAddr + off), var.writable⟩ by
            simp [varCell, home]] at holds cell
        obtain ⟨bytes, enc, read⟩ := holds; have len := Ty.encodeIn_length width _ _ v bytes enc
        obtain ⟨fits, readable, -⟩ :=
          inv.spans _ (List.mem_of_getElem? cell)
            ⟨run.dataAddr + off, var.ty.size width, var.writable⟩ rfl
        simp only at len fits readable
        have toNat :
          0 < bytes.length →
            ((fst.frame.set alloc.nextSlot
                      (BitVec.ofNat width.bits (fst.frame.dataAddr + off))).slots
                  alloc.nextSlot).toNat =
              run.dataAddr + off :=
          fun pos => by
          simp only [Frame.set_slots, ↓reduceIte, inv.dataAddr, BitVec.toNat_ofNat];
          exact Nat.mod_eq_of_lt (by omega)
        exact
          ⟨_, Reaches.frameAddr fst _ off, OnlyFresh.set (Nat.le_refl _) _,
            ⟨bytes, enc, fun pos => by
              rw [toNat pos]; omega, by
              rcases Nat.eq_zero_or_pos bytes.length with z | p <;>
                first
                | simp [z, Memory.readable]
                | (rw [toNat p, len]; exact readable),
              by
              rcases Nat.eq_zero_or_pos bytes.length with z | p <;>
                first
                | (rw [List.eq_nil_of_length_eq_zero z]; simp [Memory.readBytes])
                | (rw [toNat p, Nat.add_zero]; exact read)⟩,
            by simp [srcSlots], by simp, fun t o h => by
            cases h;
            exact
              ⟨idx, _, _, cell, rfl, rfl, fun pos => by
                rw [toNat (len ▸ pos)]; rfl⟩⟩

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

/-- A path's home lies inside the bytes of its root cell, which lives in memory. -/
public theorem homeIn_within (h : homeIn run scope path = some home) :
    ∃ (j : Nat) (ty₀ : Ty) (base : Nat),
      (cellsOf run scope)[j]? = some ⟨ty₀, .mem base, home.writable⟩ ∧
        base ≤ home.addr ∧ home.addr + home.ty.size width ≤ base + ty₀.size width := by
  obtain ⟨ty₀, base, cell, sel⟩ := homeIn_cell h
  have := selAddr_within width _ _ _ _ _ sel
  exact ⟨_, ty₀, base, (cellAt_index cell).2, this.1, this.2⟩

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
  obtain ⟨j, ty₀, base, cell, lo, hi⟩ := homeIn_within home
  obtain ⟨end_, -, writable⟩ :=
    inv.spans _ (List.mem_of_getElem? cell) ⟨base, ty₀.size width, true⟩ rfl
  simp only at end_ hi lo writable
  have within :=
    writable_within (writable trivial).1 (start := (fst.frame.slots a).toNat + o - base) (len :=
      ty.size width) (by omega)
  rw [Nat.add_sub_cancel' lo] at within; exact ⟨by omega, within⟩

/-- Fresh storage in memory for a value of type `ty` shares no byte with as many bytes inside a
path's home, which lies inside a cell. -/
public theorem DestOk.freshApart {b p : Nat} (dest : DestOk run scope alloc fst ty (.mem b p))
    (h : homeIn run scope path = some home) {y : Nat}
    (inside : home.addr ≤ y ∧ y + ty.size width ≤ home.addr + home.ty.size width) :
    y + ty.size width ≤ (fst.frame.slots b).toNat + p ∨
      (fst.frame.slots b).toNat + p + ty.size width ≤ y := by
  rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
  · omega
  obtain ⟨j, ty₀, base, cell, lo, hi⟩ := homeIn_within h
  have :=
    (dest.fresh.2 _ rfl _ rfl pos).2.2 _ (List.mem_of_getElem? cell)
      ⟨base, ty₀.size width, home.writable⟩ (by simp [Cell.span])
  have eff : effectiveAddr (fst.frame.slots b) p = (fst.frame.slots b).toNat + p :=
    effectiveAddr_ofNat (dest.noWrap b p rfl pos) rfl
  simp only [eff, Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this lo hi
  omega

/-- A whole cell in memory is the home of the path to its level. -/
private theorem homeIn_whole {j : Nat} {c : Cell} {x : Nat} (cell : (cellsOf run scope)[j]? = some c)
    (place : c.place = .mem x) :
    homeIn run scope ⟨(cellsOf run scope).length - 1 - j, []⟩ = some ⟨x, c.ty, c.writable⟩ := by
  have lt := (List.getElem?_eq_some_iff.1 cell).1
  obtain ⟨ty, _, w⟩ := c
  simp only at place; subst place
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
    subst h; exact DestOk.room ready pos
  pairApart :=
    ⟨fun f g hs hd => by
      subst hs hd
      obtain ⟨c, mem, -, inC⟩ := found.pairCell f rfl
      exact fun eq => ready.dest.fresh.1 g (by simp [destSlots]) c mem (eq ▸ inC),
      pairApart.1, pairApart.2⟩
  memApart t o b p hs hd := by
    -- fresh storage shares no byte with a cell, so none with a path's home
    subst hd
    obtain ⟨path, home, h, rfl, at_⟩ := found.memHome t o hs
    rcases Nat.eq_zero_or_pos (home.ty.size width) with zero | pos
    · omega
    rw [at_ pos]; exact .imp_right .inl (ready.dest.freshApart h ⟨Nat.le_refl _, Nat.le_refl _⟩)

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
      obtain ⟨j, c, base, cell, cty, place, at_⟩ := found.memCell t o hs
      exact ⟨_, _, homeIn_whole cell place, cty, at_⟩⟩
    ready pairApart

/-- Code that changes only temporaries, then storing code, leave together what `Stored` says. -/
public theorem Stored.prefix {fst fst₁ fst₂ : Flat.State width.bits} (fresh : OnlyFresh alloc fst fst₁)
    (reads : ∀ n ∈ destReads dest, n < alloc.nextSlot)
    (h : Stored homeOf alloc ty v fst₁ fst₂ dest) : Stored homeOf alloc ty v fst fst₂ dest := by
  have set :
    ∀ {f f₁ : Flat.State width.bits},
      OnlyFresh alloc f f₁ →
        ∀ n w,
          OnlyFresh alloc { f with frame := f.frame.set n w }
            { f₁ with frame := f₁.frame.set n w } :=
    fun h _ _ => ⟨fun m lt => by simp [h.slots m lt], h.dataAddr, h.mem, h.world, h.cost⟩
  cases dest with
  | none => exact fresh.trans h
  | slot n =>
    obtain ⟨w, after, holds⟩ := h; exact ⟨w, (set fresh n w).trans after, holds⟩
  | pair n =>
    obtain ⟨w₁, w₂, after, holds⟩ := h
    exact ⟨w₁, w₂, (set (set fresh n w₁) (n + 1) w₂).trans after, holds⟩
    | mem a o =>
    obtain ⟨bytes, enc, after⟩ := h
    have aSame := fresh.slots a (reads a (by simp [destReads]))
    refine ⟨bytes, enc, OnlyFresh.trans ?_ after⟩
    exact ⟨fresh.slots, fresh.dataAddr, by simp [aSame, fresh.mem], fresh.world, fresh.cost⟩
  | wide lo hi =>
    cases lo <;> cases hi <;> (try exact False.elim h)
    rename_i nlo nhi
    obtain ⟨w₁, w₂, s, val, rfl, rfl, adm, after, hlo, hhi⟩ := h
    exact ⟨w₁, w₂, s, val, rfl, rfl, adm, (set (set fresh nlo w₁) nhi w₂).trans after, hlo, hhi⟩

/-- `toDest` stores the word that `make` computes at the destination. -/
public theorem toDest_stored {mid after : Alloc} {make : Nat → Flat.Stmt} {word : Nat}
    (ready : StoreReady run scope mid st fst ty dest) (admits : ty.admits width v = true)
    (isWord : wordOf width (homeIn run scope) ty v = some word)
    (makes :
      ∀ t,
        Reaches run.flat (make t) fst
          { fst with frame := fst.frame.set t (BitVec.ofNat width.bits word) })
    (lowered : toDest width ty dest make mid = .ok (code, after)) :
    ∃ fst', Reaches run.flat code fst fst' ∧ Stored (homeIn run scope) mid ty v fst fst' dest := by
  cases dest with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered; exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _⟩
  | slot n =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    exact ⟨_, makes n, _, OnlyFresh.refl _ _, admits, word, isWord, by simp⟩
  | pair n =>
    simp only [toDest, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
    obtain ⟨t, a₁, ⟨rfl, rfl⟩, c, a₂, copyOk, rfl, rfl⟩ := lowered; simp [copy] at copyOk
  | wide _ _ =>
    simp only [toDest, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
    obtain ⟨t, a₁, ⟨rfl, rfl⟩, c, a₂, copyOk, rfl, rfl⟩ := lowered; simp [copy] at copyOk
  | mem b
    p =>
    obtain ⟨t, a₁, ⟨rfl, rfl⟩, c, a₂, copyOk, rfl, rfl⟩ := by
      simpa only [toDest, M.bind_ok, freshSlot_ok, M.pure_ok] using lowered
    let fst₁ : Flat.State width.bits :=
      { fst with frame := fst.frame.set mid.nextSlot (BitVec.ofNat width.bits word) }
    have fresh : OnlyFresh mid fst fst₁ := OnlyFresh.set (Nat.le_refl _) _
    have bBelow : b < mid.nextSlot := ready.dest.reads b (by simp [destReads])
    obtain ⟨fst₂, reach, stored⟩ :=
      copy_stored_flat (ctx := run.flat) (alloc := mid) (fst := fst₁) (src :=
        .word (.slot mid.nextSlot))
        { grows := by simp,
          holds := ⟨admits, word, isWord, by simp [fst₁, Flat.Operand.eval]⟩
          srcBelow := by simp [srcSlots],
          destBelow := fun n h => by
            simp only [destReads, List.mem_singleton] at h; subst h; simp; omega
          fits := ready.dest.fits,
          room := fun a o h pos => by
            cases h; rw [fresh.slots b bBelow]; exact DestOk.room ready pos
          pairApart := ⟨nofun, nofun, nofun⟩, memApart := nofun } copyOk nofun
    exact ⟨fst₂, (makes _).seq reach, Stored.prefix fresh (by simp [destReads, bBelow]) stored⟩

/-- Any slots in `atomWide`'s result operands were allocated before it finished. -/
public theorem atomWide_below {alloc after : Alloc} (inv : Inv run scope alloc st fst) {a : Atom}
    {lo hi : Flat.Operand} (value : a.eval width st.cells = some v)
    (lowered : atomWide scope a alloc = .ok ((code, lo, hi), after)) :
    ∀ n ∈ operandSlots lo ++ operandSlots hi, n < after.nextSlot := by
  obtain ⟨⟨srcCode, src, ty⟩, mid, srcOk, rest⟩ := by
    simpa only [atomWide, M.bind_ok] using lowered
  obtain ⟨_, found⟩ := atomSrc_found inv srcOk value
  cases src with
  | wide lo' hi' =>
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := M.pure_ok.1 rest
    intro n hn
    exact found.below n (by simpa [srcSlots] using hn)
  | mem addr off =>
    obtain ⟨r1, a₁, ⟨rfl, rfl⟩, r2, a₂, ⟨rfl, rfl⟩, w, a₃, wOk, ⟨rfl, rfl, rfl⟩, rfl⟩ := by
      simpa only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] using rest
    rw [(accessOf_ok wOk).2]
    intro n hn
    simp only [operandSlots, List.mem_append, List.mem_singleton] at hn
    rcases hn with rfl | rfl <;> simp <;> omega
  | _ => simp [M.refuse_ok] at rest

/-- `atomWide` computes the low and high 32-bit words of a wide scalar atom. -/
public theorem atomWide_word (inv : Inv run scope alloc st fst) {a : Atom} {s : Scalar} {n : Nat}
    {code : Flat.Stmt} {lo hi : Flat.Operand} {after : Alloc}
    (lowered : atomWide scope a alloc = .ok ((code, lo, hi), after))
    (value : a.eval width st.cells = some (.scalar s n)) (wide : width.bytes < s.bytes width) :
    ∃ fst',
      Reaches run.flat code fst fst' ∧
        OnlyFresh alloc fst fst' ∧
          lo.eval fst'.frame = BitVec.ofNat width.bits (n % 2 ^ width.bits) ∧
            hi.eval fst'.frame = BitVec.ofNat width.bits (n / 2 ^ width.bits) := by
  obtain ⟨⟨srcCode, src, ty⟩, mid, srcOk, rest⟩ := by
    simpa only [atomWide, M.bind_ok] using lowered
  obtain ⟨fst₁, found⟩ := atomSrc_found inv srcOk value
  have hw32 : width.bits = 32 ∧ width.bytes = 4 ∧ s.bytes width = 8 := by
    rcases width.valid with hw | hw <;> cases s <;> simp [Scalar.bytes, Width.bytes, hw] at wide ⊢
  cases src with
  | wide lo' hi' =>
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := M.pure_ok.1 rest
    obtain ⟨s', val', -, hv, -, -, hlo, hhi⟩ := found.holds
    cases hv
    exact ⟨fst₁, found.reach, found.fresh, hlo, hhi⟩
  | mem addr off =>
    obtain ⟨r1, a₁, ⟨rfl, rfl⟩, r2, a₂, ⟨rfl, rfl⟩, fw, a₃, wOk, ⟨rfl, rfl, rfl⟩, rfl⟩ := by
      simpa only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] using rest
    obtain ⟨wBytes, rfl⟩ := accessOf_ok wOk
    obtain ⟨bytes, enc, fitsSrc, readable, read⟩ := found.holds
    have len := Ty.encodeIn_length width (homeIn run scope) ty (.scalar s n) bytes enc
    have hty_sz : ty.size width = 8 := by
      cases ty <;> simp only [Ty.encodeIn, Ty.encode, reduceCtorEq] at enc
      split at enc <;> simp only [Option.some.injEq, reduceCtorEq] at enc
      obtain ⟨rfl, -⟩ := ‹_ ∧ _›
      exact hw32.2.2
    have hbytes : bytes = Memory.natBytes n 8 := by
      cases ty <;> simp only [Ty.encodeIn, Ty.encode, reduceCtorEq] at enc
      split at enc <;> simp only [Option.some.injEq, reduceCtorEq] at enc
      obtain ⟨rfl, -⟩ := ‹_ ∧ _›
      rw [← enc, hw32.2.2]
    rw [hbytes, Memory.natBytes_length, hty_sz] at len
    rw [hbytes, Memory.natBytes_length] at fitsSrc readable read
    have addrBelow : addr < mid.nextSlot := found.below addr (by simp [srcSlots])
    have grows₁ : alloc.nextSlot ≤ mid.nextSlot := (grows_atomSrc _ _ _ _ _ srcOk).slots
    have at0 : effectiveAddr (fst₁.frame.slots addr) off = (fst₁.frame.slots addr).toNat + off :=
      effectiveAddr_of_fits (by omega) (fitsSrc (by decide))
    have at4 : effectiveAddr (fst₁.frame.slots addr) (off + 4) =
        (fst₁.frame.slots addr).toNat + off + 4 :=
      effectiveAddr_ofNat (by have := fitsSrc (by decide); omega) rfl
    have hread : fst₁.mem.readBytes ((fst₁.frame.slots addr).toNat + off) 4 = Memory.natBytes n 4 ∧
        fst₁.mem.readBytes ((fst₁.frame.slots addr).toNat + off + 4) 4 =
          Memory.natBytes (n / 2 ^ 32) 4 := by
      rw [show (8 : Nat) = 4 + 4 from rfl, readBytes_add, natBytes_add_aux,
        show (256 : Nat) ^ 4 = 2 ^ 32 by decide] at read
      exact List.append_inj read (by simp [readBytes_length])
    let v1 := BitVec.ofNat width.bits (Memory.readNat fst₁.mem ((fst₁.frame.slots addr).toNat + off) fw.bytes)
    have l1 := Reaches.load (ctx := run.flat) (dst := mid.nextSlot) (base := .slot addr)
      (offset := off) at0
      (by rw [wBytes, inv.scopeWidth, hw32.2.1]; exact readable_within (start := 0) (len := 4) readable (by decide))
    have hne : addr ≠ mid.nextSlot := by omega
    have l2 := Reaches.load (ctx := run.flat) (st := { fst₁ with frame := fst₁.frame.set mid.nextSlot v1 })
      (dst := mid.nextSlot + 1) (base := .slot addr) (offset := off + 4)
      (addr := (fst₁.frame.slots addr).toNat + off + 4)
      (by simpa only [effectiveAddr, Flat.Operand.eval, Frame.set_slots, hne, ↓reduceIte] using at4)
      (by rw [wBytes, inv.scopeWidth, hw32.2.1]; exact readable_within (start := 4) (len := 4) readable (by decide))
    simp only [v1, at0, wBytes, inv.scopeWidth, hw32.2.1, readNat_eq_bytesToNat, hread.1, hread.2,
      Layout.bytesToNat_natBytes] at l1 l2
    have hlt : n < 2 ^ 64 := by
      cases ty <;> simp only [Ty.encodeIn, Ty.encode, reduceCtorEq] at enc
      split at enc <;> simp only [Option.some.injEq, reduceCtorEq] at enc
      obtain ⟨rfl, lt⟩ := ‹_ ∧ _›
      exact Nat.lt_of_lt_of_le lt ((show 256 ^ Scalar.bytes width _ = 2 ^ 64 by rw [hw32.2.2]) ▸
        Layout.scalar_size_le width _)
    have h64 : (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    have hmod1 : n % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt n (by decide)
    have hmod2 : n / 2 ^ 32 < 2 ^ 32 := Nat.div_lt_of_lt_mul (h64 ▸ hlt)
    refine ⟨_, found.reach.seq (Reaches.seqs_cons l1 (by simpa [inv.scopeWidth, hw32.2.1, seqs] using l2)), ?_, ?_, ?_⟩
    · refine found.fresh.trans ⟨fun k hk => ?_, rfl, rfl, rfl, rfl⟩
      simp [Frame.set_slots, show k ≠ mid.nextSlot by omega, show k ≠ mid.nextSlot + 1 by omega]
    · simp [Flat.Operand.eval, Frame.set_slots, show mid.nextSlot ≠ mid.nextSlot + 1 by omega,
        hw32.1, Nat.mod_eq_of_lt hmod1]
    · simp [Flat.Operand.eval, Frame.set_slots, hw32.1, Nat.mod_eq_of_lt hmod2]
  | _ => simp [M.refuse_ok] at rest

/-- `toDestWide` stores the two-word result that `make` computes at the destination. -/
public theorem toDestWide_stored {mid after : Alloc} {make : Nat → Nat → M Flat.Stmt} {s : Scalar}
    {n : Nat} (ready : StoreReady run scope mid st fst (.scalar s) dest)
    (wide : width.bytes < s.bytes width) (admits : Ty.admits width (.scalar s) (.scalar s n) = true)
    (makes :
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
                            fst'.frame.slots rhi = BitVec.ofNat width.bits (n / 2 ^ width.bits))
    (lowered : toDestWide width (.scalar s) dest make mid = .ok (code, after)) :
    ∃ fst' charged,
      mid.work + charged ≤ after.work ∧
        Reaches run.flat code fst { fst' with cost := fst'.cost + charged } ∧
          Stored (homeIn run scope) mid (.scalar s) (.scalar s n) fst fst' dest := by
  cases dest with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    exact ⟨fst, 0, Nat.le_refl _, Reaches.skip fst, OnlyFresh.refl _ _⟩
  | pair g =>
    simp only [toDestWide, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
    obtain ⟨t1, a₁, ⟨rfl, rfl⟩, t2, a₂, ⟨rfl, rfl⟩, mc, a₃, mOk, cc, a₄, cOk, rfl, rfl⟩ := lowered
    let a₂' : Alloc := { mid with nextSlot := mid.nextSlot + 1 + 1 }
    obtain ⟨fst₁, charged, gslots, le, reach₁, hslots, hda, hmem, hworld, hcost, hlo, hhi⟩ :=
      makes mid.nextSlot (mid.nextSlot + 1) a₂' a₃ mc (by omega) (by omega)
        (by dsimp [a₂']; omega) (by dsimp [a₂']; omega) (by omega) mOk
    have fresh : OnlyFresh mid fst fst₁ :=
      ⟨fun k hk => hslots k (by dsimp [a₂']; omega) (by omega) (by omega), hda, hmem, hworld, hcost⟩
    have gBelow : g < mid.nextSlot := (ready.dest.below g (by simp [destSlots])).1
    have g1Below : g + 1 < mid.nextSlot := (ready.dest.below (g + 1) (by simp [destSlots])).1
    have srcAtW : SrcAt (homeIn run scope) fst₁ (.scalar s) (.scalar s n)
        (.wide (.slot mid.nextSlot) (.slot (mid.nextSlot + 1))) :=
      ⟨s, n, rfl, rfl, wide, admits, by simp [Flat.Operand.eval, hlo], by simp [Flat.Operand.eval, hhi]⟩
    obtain ⟨fst₂, reach₂, stored⟩ :=
      copy_stored_flat (ctx := run.flat) (alloc := mid) (mid := a₃) (fst := fst₁)
        (src := .wide (.slot mid.nextSlot) (.slot (mid.nextSlot + 1)))
        { grows := Nat.le_trans (by simp [a₂']; omega) gslots,
          holds := srcAtW,
          srcBelow := by simp only [srcSlots, operandSlots]; intro k hk; dsimp only [a₂'] at gslots; simp at hk; omega,
          destBelow := fun _ hk => by simp [destReads] at hk,
          fits := ready.dest.fits,
          room := nofun,
          pairApart := ⟨nofun,
            fun _ _ _ hs hd => by cases hs; cases hd; intro eq; injection eq with h; omega,
            nofun⟩,
          memApart := nofun } cOk nofun
    have wle : mid.work + charged ≤ a₄.work := by
      have gw := (grows_copy width (.scalar s) (.wide (.slot mid.nextSlot) (.slot (mid.nextSlot + 1)))
        (.pair g) a₃ cc a₄ cOk).work
      dsimp only [a₂'] at le; omega
    have reach₂' : Reaches run.flat cc { fst₁ with cost := fst₁.cost + charged }
        { fst₂ with cost := fst₂.cost + charged } := by
      simpa only [stored.cost] using reach₂.addCost charged
    exact ⟨fst₂, charged, wle, reach₁.seq reach₂',
      Stored.prefix fresh nofun stored⟩
  | slot _ =>
    simp only [toDestWide, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
    obtain ⟨t1, a₁, ⟨rfl, rfl⟩, t2, a₂, ⟨rfl, rfl⟩, mc, a₃, mOk, cc, a₄, cOk, rfl, rfl⟩ := lowered
    simp [copy] at cOk
  | wide _ _ =>
    simp only [toDestWide, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
    obtain ⟨t1, a₁, ⟨rfl, rfl⟩, t2, a₂, ⟨rfl, rfl⟩, mc, a₃, mOk, cc, a₄, cOk, rfl, rfl⟩ := lowered
    simp [copy] at cOk
  | mem b p =>
    simp only [toDestWide, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
    obtain ⟨t1, a₁, ⟨rfl, rfl⟩, t2, a₂, ⟨rfl, rfl⟩, mc, a₃, mOk, cc, a₄, cOk, rfl, rfl⟩ := lowered
    let a₂' : Alloc := { mid with nextSlot := mid.nextSlot + 1 + 1 }
    obtain ⟨fst₁, charged, gslots, le, reach₁, hslots, hda, hmem, hworld, hcost, hlo, hhi⟩ :=
      makes mid.nextSlot (mid.nextSlot + 1) a₂' a₃ mc (by omega) (by omega)
        (by dsimp [a₂']; omega) (by dsimp [a₂']; omega) (by omega) mOk
    have fresh : OnlyFresh mid fst fst₁ :=
      ⟨fun k hk => hslots k (by dsimp [a₂']; omega) (by omega) (by omega), hda, hmem, hworld, hcost⟩
    have bBelow : b < mid.nextSlot := ready.dest.reads b (by simp [destReads])
    have bSame : fst₁.frame.slots b = fst.frame.slots b := fresh.slots b bBelow
    have srcAtW : SrcAt (homeIn run scope) fst₁ (.scalar s) (.scalar s n)
        (.wide (.slot mid.nextSlot) (.slot (mid.nextSlot + 1))) :=
      ⟨s, n, rfl, rfl, wide, admits, by simp [Flat.Operand.eval, hlo], by simp [Flat.Operand.eval, hhi]⟩
    obtain ⟨fst₂, reach₂, stored⟩ :=
      copy_stored_flat (ctx := run.flat) (alloc := mid) (mid := a₃) (fst := fst₁)
        (src := .wide (.slot mid.nextSlot) (.slot (mid.nextSlot + 1)))
        { grows := Nat.le_trans (by simp [a₂']; omega) gslots,
          holds := srcAtW,
          srcBelow := by simp only [srcSlots, operandSlots]; intro k hk; dsimp only [a₂'] at gslots; simp at hk; omega,
          destBelow := fun k hk => by
            simp only [destReads, List.mem_singleton] at hk; subst hk; dsimp only [a₂'] at gslots; omega
          fits := ready.dest.fits,
          room := fun a o h pos => by cases h; rw [bSame, hmem]; exact DestOk.room ready pos,
          pairApart := ⟨nofun, nofun, nofun⟩, memApart := nofun } cOk nofun
    have wle : mid.work + charged ≤ a₄.work := by
      have gw := (grows_copy width (.scalar s) (.wide (.slot mid.nextSlot) (.slot (mid.nextSlot + 1)))
        (.mem b p) a₃ cc a₄ cOk).work
      dsimp only [a₂'] at le; omega
    have reach₂' : Reaches run.flat cc { fst₁ with cost := fst₁.cost + charged }
        { fst₂ with cost := fst₂.cost + charged } := by
      simpa only [stored.cost] using reach₂.addCost charged
    exact ⟨fst₂, charged, wle, reach₁.seq reach₂',
      Stored.prefix fresh (by simp [destReads, bBelow]) stored⟩

/-! ## Writing a word's bytes -/

/-- The bytes of a number split at any count. -/
public theorem natBytes_add (x a b : Nat) :
    Memory.natBytes x (a + b) = Memory.natBytes x a ++ Memory.natBytes (x / 256 ^ a) b := by
  simp only [Memory.natBytes, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [Nat.div_div_eq_div_mul, Nat.pow_add]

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

/-- `wordToBytes` writes the low `size` bytes of its word at its address, changing nothing else
but temporaries. -/
public theorem wordToBytes_reaches {w : Nat} {ctx : Flat.Ctx w} {alloc after : Alloc}
    {size dst offset : Nat} {word : Flat.Operand}
    (lowered : wordToBytes (w / 8) size word dst offset alloc = .ok (code, after))
    {st : Flat.State w} (ok : WordWriteOk alloc st size word dst offset) :
    ∃ st',
      Reaches ctx code st st' ∧
        OnlyFresh alloc
          { st with
            mem :=
              st.mem.writeBytes ((st.frame.slots dst).toNat + offset)
                (Memory.natBytes (word.eval st.frame).toNat size) }
          st' := by
  obtain ⟨bits, dstLt, wordLt, small, fits, writable⟩ := ok
  have wb : w / 8 = 4 ∨ w / 8 = 8 := by rcases bits with rfl | rfl <;> simp
  have wpos : 0 < w := by rcases bits with rfl | rfl <;> decide
  obtain ⟨t, a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := by
    simpa only [wordToBytes, M.bind_ok, freshSlot_ok, M.pure_ok] using lowered
  generalize hbase : (st.frame.slots dst).toNat + offset = base at fits writable ⊢;
  generalize hx : (word.eval st.frame).toNat = x
  exact
    Reaches.pieces (ctx := ctx) (wordBytes := w / 8) (size := size)
      (fun p =>
        [.bin alloc.nextSlot .shr word (.imm (8 * p.1)),
          .store p.2 (.slot dst) (offset + p.1) (.slot alloc.nextSlot)])
      (fun c st' =>
        OnlyFresh alloc { st with mem := st.mem.writeBytes base (Memory.natBytes x c) } st')
      wb
      (fun o width mid _ inside fresh => by
        have widthPos := Width.bytes_pos width
        have wordSame : word.eval mid.frame = word.eval st.frame := by
          cases word with
          | slot n => simpa [Flat.Operand.eval] using fresh.slots n (wordLt n rfl)
          | imm _ => rfl
        let frame' :=
          mid.frame.set alloc.nextSlot
            (Flat.BinOp.eval .shr (word.eval mid.frame) (BitVec.ofNat w (8 * o)))
        have dstSame : frame'.slots dst = st.frame.slots dst := by
          simpa [frame', Nat.ne_of_lt dstLt] using fresh.slots dst dstLt
        have stored :=
          Reaches.store (ctx := ctx) (width := width) (base := .slot dst) (offset := offset + o)
            (src := .slot alloc.nextSlot) (addr := base + o) (st := { mid with frame := frame' })
            (by
              rw [← hbase, Nat.add_assoc]
              exact effectiveAddr_ofNat (by omega) (by simp [Flat.Operand.eval, dstSame]))
            (by simpa [fresh.mem] using writable_within writable (start := o) (by omega))
        refine
          ⟨_, Reaches.seqs_cons (Reaches.bin _ _ _ _ _) stored,
            ⟨fun n lt => by simpa [frame', Nat.ne_of_lt lt] using fresh.slots n lt, fresh.dataAddr,
              ?_, fresh.world, fresh.cost⟩⟩
        have shifted :
          (Flat.BinOp.eval .shr (word.eval st.frame) (BitVec.ofNat w (8 * o))).toNat =
            x / 256 ^ o := by
          simp only [Flat.BinOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hx,
            Nat.shiftRight_eq_div_pow]
          have h8o : 8 * o % 2 ^ w = 8 * o := by rcases bits with rfl | rfl <;> omega
          rw [Nat.mod_eq_of_lt (by rcases bits with rfl | rfl <;> omega), h8o, Nat.pow_mul]
        have append :=
          writeBytes_append st.mem base (Memory.natBytes x o)
            (Memory.natBytes (x / 256 ^ o) width.bytes)
        simp only [Memory.natBytes_length] at append
        simp only [fresh.mem, Memory.writeNat, Operand.eval_slot, frame', Frame.set_slots,
          ↓reduceIte, wordSame, shifted, append, ← natBytes_add])
      (by simpa [Memory.natBytes, writeBytes_nil] using OnlyFresh.refl _ _)

end Millipede.Lower.Sim
