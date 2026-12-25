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
public theorem natBytes_mod (x count : Nat) (small : count ≤ 8) :
    Memory.natBytes (x % 2 ^ 64) count = Memory.natBytes x count := by
  have dvd : 256 ^ count ∣ 2 ^ 64 :=
    ⟨256 ^ (8 - count), by rw [← Nat.pow_add, Nat.add_sub_cancel' small]⟩
  rw [← Memory.natBytes_mod, Nat.mod_mod_of_dvd _ dvd, Memory.natBytes_mod]

/-- A scalar's bytes are its word's: the word differs from the number only above them. -/
private theorem natBytes_word {width : Width} (s : Scalar) (n : Nat) :
    Memory.natBytes (s.word n) (s.bytes width) = Memory.natBytes n (s.bytes width) := by
  by_cases hs : s = .i32
  · subst hs
    rw [← Memory.natBytes_mod (Scalar.word .i32 n), ← Memory.natBytes_mod n]
    congr 1
    simp only [Scalar.bytes, Scalar.word, Nat.reducePow]
    split <;> omega
  · rw [Scalar.word_of_ne hs]

/-- A word-held value's bytes in memory are the little-endian bytes of its word. -/
private theorem encodeIn_word {w : Nat} (admits : ty.admits width v = true)
    (word : wordOf homeOf ty v = some w) :
    Ty.encodeIn width homeOf ty v = some (Memory.natBytes w (ty.size width)) := by
  cases ty with
  | scalar s =>
    cases v with
    | scalar s'
      n =>
      simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at admits
      obtain ⟨rfl, lt⟩ := admits
      simp only [wordOf, Option.some.injEq] at word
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
private theorem encodeIn_word_inv {bytes : List UInt8} (isWord : Ty.isWord ty = true)
    (enc : Ty.encodeIn width homeOf ty v = some bytes) :
    ty.admits width v = true ∧
      ∃ w,
        wordOf homeOf ty v = some w ∧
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
      have small := Nat.lt_of_lt_of_le lt (Layout.scalar_size_le width s)
      refine ⟨by simp [lt], _, rfl, (natBytes_word s n).symm, ?_⟩
      by_cases hs : s = .i32
      · exact .inr (.inr ⟨n, hs ▸ rfl, hs ▸ rfl, small⟩)
      · exact
          .inl
            (by
              rw [Scalar.word_of_ne hs]; exact small)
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
      ∃ w, wordOf homeOf ty v = some w ∧ op.eval fst.frame = BitVec.ofNat width.bits w
  | .pair n => Holds width homeOf fst ⟨ty, .pair n, true⟩ v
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
  | mem a o =>
    rw [SrcAt, fresh.slots a (below a (by simp [srcSlots])), fresh.mem]; exact h

/-- The address at a slot plus an offset is their sum when that does not wrap. -/
public theorem effectiveAddr_of_fits {w : Nat} {word : Word w} {o size : Nat} (pos : 0 < size)
    (fits : word.toNat + o + size ≤ 2 ^ w) : effectiveAddr word o = word.toNat + o :=
  effectiveAddr_ofNat (by omega) rfl

/-- What `copy` needs of the state, its source and its destination. Proof-only evidence. -/
public structure CopyReady {width : Width} (homeOf : Path → Option PathHome) (alloc mid : Alloc)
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
  room :
    ∀ a o,
      dest = .mem a o →
        0 < ty.size width →
        (fst.frame.slots a).toNat + o + ty.size width ≤ 2 ^ width.bits ∧
          fst.mem.writable ((fst.frame.slots a).toNat + o) (ty.size width) = true
  /-- a slice's slots do not overlap its copy's shifted by one -/
  pairApart : ∀ f g, src = .pair f → dest = .pair g → g ≠ f + 1
  /-- the source's bytes and the destination's share none or are the same -/
  memApart :
    ∀ a o b p,
      src = .mem a o →
        dest = .mem b p →
        (fst.frame.slots a).toNat + o + ty.size width ≤ (fst.frame.slots b).toNat + p ∨
          (fst.frame.slots b).toNat + p + ty.size width ≤ (fst.frame.slots a).toNat + o ∨
          (fst.frame.slots a).toNat + o = (fst.frame.slots b).toNat + p

private theorem srcAt_pair_slice {homeOf : Path → Option PathHome} {fst : Flat.State width.bits}
    {ty : Ty} {v : Val} {n : Nat} (h : SrcAt homeOf fst ty v (.pair n)) :
    ∃ ex elem, ty = .slice ex elem := by
  cases ty <;> cases v <;>
    first
    | exact ⟨_, _, rfl⟩
    | exact False.elim h

/-- `copy` leaves what `Stored` says, for every source and destination it accepts, at a cost
higher by the iterations of its word loop, which the allocation state counts. -/
public theorem copy_stored {ctx : Flat.Ctx width.bits} {alloc mid after : Alloc}
    (ready : CopyReady homeOf alloc mid fst ty v src dest)
    (lowered : copy width ty src dest mid = .ok (code, after)) :
    ∃ fst' charged,
      mid.work + charged ≤ after.work ∧
        Reaches ctx code fst { fst' with cost := fst'.cost + charged } ∧
        Stored homeOf alloc ty v fst fst' dest := by
  obtain ⟨bits, grows, holds, srcBelow, destBelow, fits, room, pairApart, memApart⟩ := ready
  have pow : (2 : Nat) ^ width.bits = 2 ^ 64 := by rw [bits]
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
        ⟨fst', 0, (grows_copy _ _ _ _ _ _ _ lowered).work, reach, stored⟩)
      id
  cases dest with
  | none =>
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered; exact .inl ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _⟩
  | slot n =>
    cases src with
    | none =>
      obtain ⟨rfl, -⟩ := holds; simp [destFits, Ty.isWord] at fits
    | pair _ => simp [copy, M.refuse_ok] at lowered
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
        obtain ⟨rfl, lt⟩ := admits; simp only [wordOf, Option.some.injEq] at word; subst word;
        rename_i m
        have mLt : m < 256 ^ s.bytes width := Nat.lt_of_lt_of_le lt (Layout.scalar_size_le width s)
        have pLe : 256 ^ s.bytes width ≤ 2 ^ width.bits :=
          bits ▸ by cases s <;> simp [Scalar.bytes, Width.bytes, bits]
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
              BitVec.ofNat width.bits (s.word m), OnlyFresh.refl _ _, by
              simp [Holds, Ty.admits, wordOf, lt]⟩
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
        · exact BitVec.eq_of_toNat_eq (by simp [eq, Width.bytes, bits])
        · exact (narrow ⟨.i32, rfl, by simp [Scalar.signed, Scalar.bytes, Width.bytes, bits]⟩).elim
  | pair g =>
    cases src with
    | none =>
      obtain ⟨rfl, -⟩ := holds; simp [destFits] at fits
    | word _ => simp [copy, M.refuse_ok] at lowered
    | mem _ _ =>
      cases ty <;> simp [destFits] at fits; obtain ⟨_, enc, -⟩ := holds;
      cases v <;> simp [Ty.encodeIn] at enc
    | pair f =>
      obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered
      have second :=
        Reaches.mov (ctx := ctx) { fst with frame := fst.frame.set g (fst.frame.slots f) } (g + 1)
          (.slot (f + 1))
      simp only [Flat.Operand.eval, Frame.set_slots, ite_false,
        show f + 1 ≠ g by
            have := pairApart f g rfl rfl; omega] at second
      refine
        .inl
          ⟨_, Reaches.seqs_cons (Reaches.mov fst g (.slot f)) second, fst.frame.slots f,
            fst.frame.slots (f + 1), OnlyFresh.refl _ _, ?_⟩
      obtain ⟨ex, elem, rfl⟩ := srcAt_pair_slice holds
      cases v <;>
        simp only [SrcAt, Holds, SliceHolds, Frame.set_slots, ite_true, ite_false,
          show g ≠ g + 1 by omega] at holds ⊢ <;>
        exact holds
  | mem b p =>
    cases src with
    | none =>
      obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered; obtain ⟨rfl, rfl⟩ := holds
      exact
        .inl
          ⟨fst, Reaches.skip fst, [], by simp [Ty.encodeIn], by
            simpa [writeBytes_nil] using OnlyFresh.refl alloc fst⟩
    | pair _ =>
      obtain ⟨_, _, rfl⟩ := srcAt_pair_slice holds; cases fits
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
      rw [Memory.writeNat, at_, opWord, wBytes, BitVec.toNat_ofNat, pow, natBytes_mod w _ kSmall]
      exact OnlyFresh.refl _ _
    | mem a o =>
      simp only [copy] at lowered; obtain ⟨bytes, enc, fitsSrc, readable, read⟩ := holds
      have len := Ty.encodeIn_length width homeOf ty v _ enc; rw [len] at fitsSrc readable read
      by_cases zero : ty.size width = 0
      · obtain rfl : bytes = [] := List.eq_nil_of_length_eq_zero (len.trans zero)
        obtain ⟨t, a₁, -, rfl, rfl⟩ := by
          simpa only [zero, copyBytes, M.bind_ok, freshSlot_ok, Nat.zero_le, ↓reduceIte,
            M.pure_ok] using lowered
        exact
          .inl
            ⟨fst, Reaches.skip fst, [], enc, by
              simpa [writeBytes_nil] using OnlyFresh.refl alloc fst⟩
      have pos : 0 < ty.size width := Nat.pos_of_ne_zero zero
      obtain ⟨fitsDst, writable⟩ := room b p rfl pos; have fitsSrc := fitsSrc pos
      obtain ⟨fst', charged, le, reach, fresh⟩ :=
        copyBytes_reaches (ctx := ctx) (slots := ⟨a, o, b, p⟩) (copy :=
          ⟨(fst.frame.slots a).toNat + o, (fst.frame.slots b).toNat + p, ty.size width, fst.mem⟩)
          lowered
          { bits, srcBelow := srcBelow a (by simp [srcSlots]),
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

/-- A copy that is not from memory to memory allocates no word loop. -/
private theorem copy_work {alloc after : Alloc} (lowered : copy width ty src dest alloc = .ok (code, after))
    (flat : ∀ a o b p, src = .mem a o → dest = .mem b p → False) : after.work = alloc.work := by
  cases dest with
  | none => exact congrArg Alloc.work (M.pure_ok.1 lowered).2.symm
  | slot _
  | pair _
  | mem _ _ =>
    cases src <;> simp only [copy, M.bind_ok, M.pure_ok, M.refuse_ok] at lowered
    all_goals
      first
      | exact lowered.elim
      | exact congrArg Alloc.work lowered.2.symm
      | (obtain ⟨_, _, h, _, _, h', -, rfl⟩ := lowered; rw [(accessOf_ok h').2, (wordBytes_ok h).2])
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
    (cellsOf run scope)[idx]? = some (varCell run.dataAddr var) := by
  have hlt : idx < (scope.vars.map (varCell run.dataAddr)).length := by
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
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered; simp only [Atom.eval] at value
    split at value <;> cases value
    exact
      inPlace ⟨by simp [Ty.admits, *], _, rfl, rfl⟩ (by simp [srcSlots]) (by simp) (by simp) rfl rfl
  | var idx =>
    simp only [Atom.eval] at value
    cases hv : scope.vars[idx]? with
    | none => simp [atomSrc, varSrc, hv] at lowered
    | some var =>
      have cell := cellsOf_var (run := run) hv
      have holds := inv.cells.2 idx _ _ cell value
      have slotBelow : ∀ n ∈ (varCell run.dataAddr var).slots, n < alloc.nextSlot := fun n h =>
        (inv.allocated.slots n (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? cell, h⟩)).1
      simp only [atomSrc, varSrc, hv] at lowered
      cases home : var.home with
      | none =>
        obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 (by simpa [home] using lowered)
        simp only [varCell, home, Holds] at holds
        exact inPlace holds (by simp [srcSlots]) (by simp) (by simp) rfl rfl
      | slot m =>
        cases hty : var.ty
        case slice e
          el =>
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := by
            simpa only [home, hty, M.pure_ok, Prod.mk.injEq] using lowered
          rw [show varCell run.dataAddr var = ⟨.slice e el, .pair m, var.writable⟩ by
              simp [varCell, home, hty]] at holds slotBelow cell
          exact
            inPlace holds (fun n h => slotBelow n (by simpa [Cell.slots, srcSlots] using h))
              (fun f h => by
                cases h; exact ⟨_, List.mem_of_getElem? cell, by simp [Cell.slots]⟩)
              (fun _ _ h => nomatch h) rfl rfl
        all_goals
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := by
            simpa only [home, hty, M.pure_ok, Prod.mk.injEq] using lowered
          rw [show varCell run.dataAddr var = ⟨var.ty, .slot m, var.writable⟩ by
              simp [varCell, home, hty],
            hty] at holds
          rw [show varCell run.dataAddr var = ⟨var.ty, .slot m, var.writable⟩ by
              simp [varCell, home, hty]] at slotBelow
          exact
            inPlace holds (fun n h => slotBelow n (by simpa [Cell.slots, srcSlots] using h))
              (by simp) (by simp) rfl rfl
      | frame
        off =>
        obtain ⟨t, a₁, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := by
          simpa only [home, M.bind_ok, M.pure_ok, freshSlot_ok, Prod.mk.injEq] using lowered
        rw [show varCell run.dataAddr var = ⟨var.ty, .mem (run.dataAddr + off), var.writable⟩ by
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
    (ready : StoreReady run scope mid st fst ty dest) :
    CopyReady (homeIn run scope) mid mid fst ty v src dest
    where
  bits := ready.inv.runOk.bits
  grows := Nat.le_refl _
  holds := found.holds
  srcBelow := found.below
  destBelow := ready.dest.reads
  fits := ready.dest.fits
  room b p h pos := by
    subst h; exact DestOk.room ready pos
  pairApart f g hs hd := by
    subst hs hd
    obtain ⟨c, mem, -, inC⟩ := found.pairCell f rfl
    exact fun eq => ready.dest.fresh.1 g (by simp [destSlots]) c mem (eq ▸ inC)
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
    (ready : StoreReady run scope mid st fst' ty dest) :
    CopyReady (homeIn run scope) mid mid fst' ty v src dest :=
  SrcOk.copyReady
    ⟨found.holds, found.below, found.pairCell, fun t o hs => by
      obtain ⟨j, c, base, cell, cty, place, at_⟩ := found.memCell t o hs
      exact ⟨_, _, homeIn_whole cell place, cty, at_⟩⟩
    ready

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

/-- `toDest` stores the word that `make` computes at the destination. -/
public theorem toDest_stored {mid after : Alloc} {make : Nat → Flat.Stmt} {word : Nat}
    (ready : StoreReady run scope mid st fst ty dest) (admits : ty.admits width v = true)
    (isWord : wordOf (homeIn run scope) ty v = some word)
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
        { bits := ready.inv.runOk.bits, grows := by simp,
          holds := ⟨admits, word, isWord, by simp [fst₁, Flat.Operand.eval]⟩
          srcBelow := by simp [srcSlots],
          destBelow := fun n h => by
            simp only [destReads, List.mem_singleton] at h; subst h; simp; omega
          fits := ready.dest.fits,
          room := fun a o h pos => by
            cases h; rw [fresh.slots b bBelow]; exact DestOk.room ready pos
          pairApart := nofun, memApart := nofun } copyOk nofun
    exact ⟨fst₂, (makes _).seq reach, Stored.prefix fresh (by simp [destReads, bBelow]) stored⟩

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
  /-- the words are 64 bits wide -/
  bits : w = 64
  /-- the address slot was allocated before -/
  dstBelow : dst < alloc.nextSlot
  /-- the word's slot, if it is one, was allocated before -/
  wordBelow : ∀ n, word = .slot n → n < alloc.nextSlot
  /-- at most a word is written -/
  small : size ≤ 8
  /-- the bytes end at most at `2 ^ 64` -/
  fits : (st.frame.slots dst).toNat + offset + size ≤ 2 ^ 64
  /-- the bytes may be written -/
  writable : st.mem.writable ((st.frame.slots dst).toNat + offset) size = true

/-- `wordToBytes` writes the low `size` bytes of its word at its address, changing nothing else
but temporaries. -/
public theorem wordToBytes_reaches {w : Nat} {ctx : Flat.Ctx w} {alloc after : Alloc}
    {size dst offset : Nat} {word : Flat.Operand}
    (lowered : wordToBytes size word dst offset alloc = .ok (code, after)) {st : Flat.State w}
    (ok : WordWriteOk alloc st size word dst offset) :
    ∃ st',
      Reaches ctx code st st' ∧
        OnlyFresh alloc
          { st with
            mem :=
              st.mem.writeBytes ((st.frame.slots dst).toNat + offset)
                (Memory.natBytes (word.eval st.frame).toNat size) }
          st' := by
  obtain ⟨bits, dstLt, wordLt, small, fits, writable⟩ := ok; subst bits
  obtain ⟨t, a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := by
    simpa only [wordToBytes, M.bind_ok, freshSlot_ok, M.pure_ok] using lowered
  generalize hbase : (st.frame.slots dst).toNat + offset = base at fits writable ⊢;
  generalize hx : (word.eval st.frame).toNat = x
  exact
    Reaches.pieces (ctx := ctx) (size := size)
      (fun p =>
        [.bin alloc.nextSlot .shr word (.imm (8 * p.1)),
          .store p.2 (.slot dst) (offset + p.1) (.slot alloc.nextSlot)])
      (fun c st' =>
        OnlyFresh alloc { st with mem := st.mem.writeBytes base (Memory.natBytes x c) } st')
      (fun o width mid inside fresh => by
        have widthPos := Width.bytes_pos width
        have wordSame : word.eval mid.frame = word.eval st.frame := by
          cases word with
          | slot n => simpa [Flat.Operand.eval] using fresh.slots n (wordLt n rfl)
          | imm _ => rfl
        let frame' :=
          mid.frame.set alloc.nextSlot
            (Flat.BinOp.eval .shr (word.eval mid.frame) (BitVec.ofNat 64 (8 * o)))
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
          (Flat.BinOp.eval .shr (word.eval st.frame) (BitVec.ofNat 64 (8 * o))).toNat =
            x / 256 ^ o := by
          simp only [Flat.BinOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hx,
            Nat.shiftRight_eq_div_pow]
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.pow_mul]
        have append :=
          writeBytes_append st.mem base (Memory.natBytes x o)
            (Memory.natBytes (x / 256 ^ o) width.bytes)
        simp only [Memory.natBytes_length] at append
        simp only [fresh.mem, Memory.writeNat, Operand.eval_slot, frame', Frame.set_slots,
          ↓reduceIte, wordSame, shifted, append, ← natBytes_add])
      (by simpa [Memory.natBytes, writeBytes_nil] using OnlyFresh.refl _ _)

end Millipede.Lower.Sim
