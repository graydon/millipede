module

public import Millipede.Compile.LowerSimStore

/-!
# Copying a value to a destination

`copy` moves a value of a type from where it is, a `Src`, to a destination: a word between slots
and memory, a slice's two words between slots, or bytes from memory to memory. `copy_stored`
proves that its code leaves what `Stored` says, from a state where the source holds the value as
`SrcAt` says. A word in memory is its little-endian bytes, `encodeIn_word`, so a store of the word
writes the value's encoding and a load of the encoding gives the word.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Words and their bytes -/

/-- The bytes of a number below a word depend only on the number modulo the word. -/
theorem natBytes_mod (x count : Nat) (small : count ≤ 8) :
    Memory.natBytes (x % 2 ^ 64) count = Memory.natBytes x count := by
  simp only [Memory.natBytes]
  apply List.map_congr_left
  intro i mem
  simp only [List.mem_range] at mem
  apply UInt8.toNat_inj.1
  simp only [UInt8.toNat_ofNat']
  have pow : 2 ^ 64 = 256 ^ i * 256 ^ (8 - i) := by
    rw [← Nat.pow_add, show i + (8 - i) = 8 by omega]
  rw [pow, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (show 2 ^ 8 ∣ 256 ^ (8 - i) from
    ⟨256 ^ (8 - i - 1), by rw [← Nat.pow_succ']; congr 1; omega⟩)]

/-- A word-held value is a scalar or a reference, whose bytes in memory are the little-endian
bytes of its word. -/
theorem encodeIn_word {width : Width} {homeOf : Path → Option PathHome} {ty : Ty} {v : Val}
    {w : Nat} (admits : ty.admits width v = true) (word : wordOf homeOf ty v = some w) :
    Ty.encodeIn width homeOf ty v = some (Memory.natBytes w (ty.size width)) := by
  cases ty <;> cases v <;> simp_all [wordOf, Ty.admits, Ty.encodeIn, Ty.encode, Ty.size, Ty.shape]

/-- A word-held value whose bytes are in memory holds the word of their number. -/
theorem encodeIn_word_inv {width : Width} {homeOf : Path → Option PathHome} {ty : Ty} {v : Val}
    {bytes : List UInt8} (isWord : Ty.isWord ty = true)
    (enc : Ty.encodeIn width homeOf ty v = some bytes) :
    ty.admits width v = true ∧ ∃ w, wordOf homeOf ty v = some w ∧
      bytes = Memory.natBytes w (ty.size width) ∧ (w < 256 ^ ty.size width ∨ ty.size width = width.bytes) := by
  cases ty <;> simp [Ty.isWord] at isWord
  · rename_i s
    cases v <;> simp [Ty.encodeIn, Ty.encode] at enc
    rename_i s' n
    obtain ⟨⟨rfl, small⟩, rfl⟩ := enc
    refine ⟨by simp [Ty.admits, small], n, rfl, rfl, .inl ?_⟩
    have := Layout.scalar_size_le width s
    simp only [Ty.size, Ty.shape]; omega
  · cases v <;> simp [Ty.encodeIn] at enc
    obtain ⟨addr, ref, rfl⟩ := enc
    exact ⟨rfl, addr, ref, rfl, .inr rfl⟩

/-- The number of bytes `wordBytes` gives a word-held type is its size. -/
theorem wordBytes_ok {width : Width} {ty : Ty} {k : Nat} {a a' : Alloc}
    (h : wordBytes width ty a = .ok (k, a')) : k = ty.size width ∧ a' = a := by
  unfold wordBytes at h
  split at h
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h; exact ⟨rfl, rfl⟩
  · obtain ⟨rfl, rfl⟩ := M.pure_ok.1 h; exact ⟨rfl, rfl⟩
  · simp [refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map,
      Except.map] at h

/-! ## Sources -/

/-- Where a source holds the value `v` of type `ty` in the state `fst`: `()` nowhere, a word in an
operand, a slice in two slots, or the value's bytes in memory at the address in a slot plus an
offset, which does not wrap. This is proof-only evidence. -/
def SrcAt {width : Width} (homeOf : Path → Option PathHome) (fst : Flat.State width.bits)
    (ty : Ty) (v : Val) : Src → Prop
  | .none => ty = .unit ∧ v = .unit
  | .word op => ty.admits width v = true ∧ ∃ w, wordOf homeOf ty v = some w ∧
      op.eval fst.frame = BitVec.ofNat width.bits w
  | .pair n => Holds width homeOf fst ⟨ty, .pair n, true⟩ v
  | .mem a o => ∃ bytes, Ty.encodeIn width homeOf ty v = some bytes ∧
      (fst.frame.slots a).toNat + o + bytes.length ≤ 2 ^ width.bits ∧
      fst.mem.readable ((fst.frame.slots a).toNat + o) bytes.length = true ∧
      fst.mem.readBytes ((fst.frame.slots a).toNat + o) bytes.length = bytes

/-- The slots a source reads. -/
def srcSlots : Src → List Nat
  | .word (.slot n) => [n]
  | .pair n => [n, n + 1]
  | .mem a _ => [a]
  | _ => []

/-- The address at a slot plus an offset is the slot's number plus the offset, when that does not
wrap. -/
theorem effectiveAddr_of_fits {w : Nat} {word : Word w} {o size : Nat} (pos : 0 < size)
    (fits : word.toNat + o + size ≤ 2 ^ w) : effectiveAddr word o = word.toNat + o :=
  effectiveAddr_ofNat (by omega) rfl

/-- What `copy` needs: 64-bit words, the code lowered after the term began, the source holding
the value with its slots allocated before, the destination's kind fitting the type, its address
slot allocated before and its bytes writable without wrapping, and a source and destination that
are apart or the same. This is proof-only evidence. -/
structure CopyReady {width : Width} (homeOf : Path → Option PathHome) (alloc mid : Alloc)
    (fst : Flat.State width.bits) (ty : Ty) (v : Val) (src : Src) (dest : Dest) : Prop where
  /-- the words are 64 bits wide -/
  bits : width.bits = 64
  /-- the copy was lowered after the term began -/
  grows : alloc.nextSlot ≤ mid.nextSlot
  /-- the source holds the value -/
  holds : SrcAt homeOf fst ty v src
  /-- the source's slots were allocated before the copy -/
  srcBelow : ∀ n ∈ srcSlots src, n < mid.nextSlot
  /-- the destination's address slot was allocated before the copy -/
  destBelow : ∀ n ∈ destReads dest, n < mid.nextSlot
  /-- the destination's kind fits the type -/
  fits : destFits ty dest = true
  /-- the destination's bytes are writable and do not wrap -/
  room : ∀ a o, dest = .mem a o → (fst.frame.slots a).toNat + o + ty.size width ≤ 2 ^ width.bits ∧
    fst.mem.writable ((fst.frame.slots a).toNat + o) (ty.size width) = true
  /-- a slice's slots do not overlap its copy's shifted by one -/
  pairApart : ∀ f g, src = .pair f → dest = .pair g → g ≠ f + 1
  /-- the source's bytes and the destination's share none or are the same -/
  memApart : ∀ a o b p, src = .mem a o → dest = .mem b p →
    (fst.frame.slots a).toNat + o + ty.size width ≤ (fst.frame.slots b).toNat + p ∨
    (fst.frame.slots b).toNat + p + ty.size width ≤ (fst.frame.slots a).toNat + o ∨
    (fst.frame.slots a).toNat + o = (fst.frame.slots b).toNat + p

/-- A refusal never succeeds. -/
@[simp] theorem refuse_ok {α : Type} {msg : String} {a a' : Alloc} {r : α} :
    (refuse msg : M α) a = .ok (r, a') ↔ False := by
  simp [refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift, Functor.map, Except.map]

/-- A word of the number of a word-held value's bytes is the value's word. -/
theorem ofNat_bytesToNat_word {bits x k : Nat} (small : x < 256 ^ k ∨ 256 ^ k = 2 ^ bits) :
    BitVec.ofNat bits (Layout.bytesToNat (Memory.natBytes x k)) = BitVec.ofNat bits x := by
  rw [Layout.bytesToNat_natBytes]
  rcases small with lt | eq
  · rw [Nat.mod_eq_of_lt lt]
  · apply BitVec.eq_of_toNat_eq; simp [eq]

/-- `copy` leaves what `Stored` says: a word moved to a slot or stored to memory, a slice's words
moved between slots, a word loaded from memory, or bytes copied from memory to memory. -/
theorem copy_stored {width : Width} {ctx : Flat.Ctx width.bits} {homeOf : Path → Option PathHome}
    {alloc mid after : Alloc} {fst : Flat.State width.bits} {ty : Ty} {v : Val} {src : Src}
    {dest : Dest} {code : Flat.Stmt} (ready : CopyReady homeOf alloc mid fst ty v src dest)
    (lowered : copy width ty src dest mid = .ok (code, after)) :
    ∃ fst', Reaches ctx code fst fst' ∧ Stored homeOf alloc ty v fst fst' dest := by
  obtain ⟨bits, grows, holds, srcBelow, destBelow, fits, room, pairApart, memApart⟩ := ready
  have bytes8 : width.bytes = 8 := by simp [Width.bytes, bits]
  have pow : (2 : Nat) ^ width.bits = 2 ^ 64 := by rw [bits]
  have wordPow : (256 : Nat) ^ width.bytes = 2 ^ width.bits := by rw [bytes8, pow]
  cases dest with
  | none =>
    have : code = .skip := by
      cases src <;> simp only [copy, M.pure_ok] at lowered <;> exact lowered.1.symm
    subst this
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _⟩
  | slot n =>
    cases src with
    | none =>
      obtain ⟨rfl, rfl⟩ := holds
      simp [destFits, Ty.isWord] at fits
    | word op =>
      simp only [copy, M.pure_ok] at lowered
      obtain ⟨rfl, rfl⟩ := lowered
      obtain ⟨admits, w, word, opWord⟩ := holds
      refine ⟨_, Reaches.mov fst n op, op.eval fst.frame, OnlyFresh.refl _ _, admits, w, word, ?_⟩
      simp [opWord]
    | pair f => simp [copy] at lowered
    | mem a o =>
      simp only [copy, M.bind_ok, M.pure_ok] at lowered
      obtain ⟨k, a₁, kOk, access, a₂, accessOk, rfl, rfl⟩ := lowered
      obtain ⟨rfl, rfl⟩ := wordBytes_ok kOk
      obtain ⟨wBytes, rfl⟩ := accessOf_ok accessOk
      obtain ⟨bytes, enc, fitsSrc, readable, read⟩ := holds
      obtain ⟨admits, w, word, rfl, small⟩ := encodeIn_word_inv fits enc
      have len := Ty.encodeIn_length width homeOf ty v _ enc
      rw [len] at fitsSrc readable read
      have pos : 0 < ty.size width := by rw [← wBytes]; exact Width.bytes_pos access
      have at_ := effectiveAddr_of_fits (word := fst.frame.slots a) pos fitsSrc
      have loaded := Reaches.load (ctx := ctx) (st := fst) (dst := n) (width := access)
        (base := .slot a) (offset := o) at_ (by rw [wBytes]; exact readable)
      refine ⟨_, loaded, _, OnlyFresh.refl _ _, admits, w, word, ?_⟩
      simp only [Frame.set_slots, ↓reduceIte, wBytes, readNat_eq_bytesToNat, read]
      exact ofNat_bytesToNat_word (by rcases small with h | h; exact .inl h; exact .inr (by rw [h, wordPow]))
  | pair g =>
    cases src with
    | none =>
      obtain ⟨rfl, rfl⟩ := holds
      simp [destFits] at fits
    | word op => simp [copy] at lowered
    | pair f =>
      simp only [copy, M.pure_ok] at lowered
      obtain ⟨rfl, rfl⟩ := lowered
      have apart := pairApart f g rfl rfl
      let mid₁ : Flat.State width.bits := { fst with frame := fst.frame.set g (fst.frame.slots f) }
      have second := Reaches.mov (ctx := ctx) mid₁ (g + 1) (.slot (f + 1))
      simp only [mid₁, Flat.Operand.eval, Frame.set_slots, show f + 1 ≠ g from fun h => by omega,
        ite_false] at second
      refine ⟨_, Reaches.seqs_cons (Reaches.mov fst g (.slot f)) second, fst.frame.slots f,
        fst.frame.slots (f + 1), OnlyFresh.refl _ _, ?_⟩
      unfold SrcAt Holds at holds
      unfold Holds
      simp only at holds ⊢
      split at holds
      · obtain ⟨home, count, a, b, c, d, e, f', g'⟩ := holds
        exact ⟨home, count, a, b, c, d, e, by simp [f'], by simp [g']⟩
      · exact holds
    | mem a o =>
      obtain ⟨bytes, enc, -⟩ := holds
      cases ty <;> simp [destFits] at fits
      simp [Ty.encodeIn] at enc
  | mem b p =>
    have bBelow : b < mid.nextSlot := destBelow b (by simp [destReads])
    obtain ⟨fitsDst, writable⟩ := room b p rfl
    cases src with
    | none =>
      obtain ⟨rfl, rfl⟩ := holds
      simp only [copy, M.pure_ok] at lowered
      obtain ⟨rfl, rfl⟩ := lowered
      exact ⟨fst, Reaches.skip fst, [], by simp [Ty.encodeIn], by
        simpa [writeBytes_nil] using OnlyFresh.refl alloc fst⟩
    | word op =>
      simp only [copy, M.bind_ok, M.pure_ok] at lowered
      obtain ⟨k, a₁, kOk, access, a₂, accessOk, rfl, rfl⟩ := lowered
      obtain ⟨rfl, rfl⟩ := wordBytes_ok kOk
      obtain ⟨wBytes, rfl⟩ := accessOf_ok accessOk
      obtain ⟨admits, w, word, opWord⟩ := holds
      have enc := encodeIn_word admits word
      have pos : 0 < ty.size width := by rw [← wBytes]; exact Width.bytes_pos access
      have kSmall : ty.size width ≤ 8 := by rw [← wBytes]; cases access <;> decide
      have at_ := effectiveAddr_of_fits (word := fst.frame.slots b) pos fitsDst
      have stored := Reaches.store (ctx := ctx) (st := fst) (width := access) (base := .slot b)
        (offset := p) (src := op) at_ (by rw [wBytes]; exact writable)
      refine ⟨_, stored, _, enc, ?_⟩
      have same : fst.mem.writeNat ((fst.frame.slots b).toNat + p) access.bytes
          (op.eval fst.frame).toNat =
          fst.mem.writeBytes (effectiveAddr (fst.frame.slots b) p)
            (Memory.natBytes w (ty.size width)) := by
        rw [Memory.writeNat, at_, opWord, wBytes, BitVec.toNat_ofNat, pow]
        rw [natBytes_mod w _ kSmall]
      rw [same]
      exact OnlyFresh.refl _ _
    | pair f =>
      unfold SrcAt Holds at holds; simp only at holds; split at holds
      · simp [destFits] at fits
      · exact holds.elim
    | mem a o =>
      simp only [copy] at lowered
      obtain ⟨bytes, enc, fitsSrc, readable, read⟩ := holds
      have len := Ty.encodeIn_length width homeOf ty v _ enc
      rw [len] at fitsSrc readable read
      by_cases zero : ty.size width = 0
      · -- nothing is copied
        have none : bytes = [] := List.eq_nil_of_length_eq_zero (len.trans zero)
        subst none
        rw [zero] at lowered
        simp only [copyBytes, M.bind_ok, freshSlot_ok] at lowered
        obtain ⟨t, a₁, -, lowered⟩ := lowered
        simp only [show (0 : Nat) ≤ unrollLimit from Nat.zero_le _, ↓reduceIte, M.pure_ok] at lowered
        obtain ⟨rfl, rfl⟩ := lowered
        refine ⟨fst, Reaches.skip fst, [], enc, ?_⟩
        simpa [writeBytes_nil] using OnlyFresh.refl alloc fst
      · have pos : 0 < ty.size width := Nat.pos_of_ne_zero zero
        have atDst := effectiveAddr_of_fits (word := fst.frame.slots b) pos fitsDst
        obtain ⟨fst', reach, fresh⟩ := copyBytes_reaches (ctx := ctx)
          (slots := ⟨a, o, b, p⟩)
          (copy := ⟨(fst.frame.slots a).toNat + o, (fst.frame.slots b).toNat + p, ty.size width,
            fst.mem⟩) lowered
          { bits, srcBelow := srcBelow a (by simp [srcSlots]), dstBelow := bBelow
            ok := ⟨by dsimp only; omega, by dsimp only; omega, readable, writable,
              memApart a o b p rfl rfl⟩
            mem := rfl, srcAt := rfl, dstAt := rfl }
        refine ⟨fst', reach, bytes, enc, ?_⟩
        have := fresh.mono grows
        simpa [ByteCopy.after, read, atDst] using this

end Millipede.Lower.Sim
