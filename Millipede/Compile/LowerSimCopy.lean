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

@[simp] theorem Operand.eval_slot {w : Nat} (frame : Flat.Frame w) (k : Nat) :
    (Flat.Operand.slot k).eval frame = frame.slots k := rfl

@[simp] theorem Operand.eval_imm {w : Nat} (frame : Flat.Frame w) (v : Nat) :
    (Flat.Operand.imm v).eval frame = BitVec.ofNat w v := rfl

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
      (0 < bytes.length → (fst.frame.slots a).toNat + o + bytes.length ≤ 2 ^ width.bits) ∧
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
  room : ∀ a o, dest = .mem a o → 0 < ty.size width →
    (fst.frame.slots a).toNat + o + ty.size width ≤ 2 ^ width.bits ∧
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
      have at_ := effectiveAddr_of_fits (word := fst.frame.slots a) pos (fitsSrc pos)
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
    have room := room b p rfl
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
      obtain ⟨fitsDst, writable⟩ := room pos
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
        obtain ⟨fitsDst, writable⟩ := room pos
        have fitsSrc := fitsSrc pos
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

/-! ## Finding an atom -/

/-- The cell of a variable in scope is at its index among the cells. -/
theorem cellsOf_var {width : Width} {run : Run width} {scope : Scope} {idx : Nat} {var : Var}
    (h : scope.vars[idx]? = some var) :
    (cellsOf run scope)[idx]? = some (varCell run.dataAddr var) := by
  simp only [cellsOf]
  rw [List.getElem?_append_left (by simp [(List.getElem?_eq_some_iff.1 h).1]),
    List.getElem?_map, h]
  rfl

/-- What the code that finds an atom leaves, from `fst` to `fst'`, when it was lowered from
`alloc` to `mid`: it runs and changes only temporaries, the source holds the atom's value, its
slots were allocated before `mid`, a slice's slots are a cell's, and bytes in memory are a cell's
whole bytes. This is proof-only evidence. -/
structure AtomFound {width : Width} (run : Run width) (scope : Scope) (alloc mid : Alloc)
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
  memCell : ∀ t o, src = .mem t o → ∃ (j : Nat) (c : Cell) (base : Nat), (cellsOf run scope)[j]? = some c ∧
    c.ty = ty ∧ c.place = .mem base ∧ (0 < ty.size width → (fst'.frame.slots t).toNat + o = base)

/-- The code that finds an atom leaves its value where `AtomFound` says: a literal is an
immediate, a variable in a slot is its slot or two, and a variable in the data block is its cell,
whose address goes to a fresh slot. -/
theorem atomSrc_found {width : Width} {run : Run width} {scope : Scope} {alloc mid : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {a : Atom}
    {code : Flat.Stmt} {src : Src} {ty : Ty}
    (lowered : atomSrc scope a alloc = .ok ((code, src, ty), mid)) {v : Val}
    (value : a.eval width st.cells = some v) :
    ∃ fst', AtomFound run scope alloc mid code fst fst' ty v src := by
  have nothing : ∀ f, Src.none = .pair f → ∃ c ∈ cellsOf run scope, f ∈ c.slots ∧ f + 1 ∈ c.slots :=
    fun _ h => nomatch h
  cases a with
  | unit =>
    simp only [atomSrc, M.pure_ok, Prod.mk.injEq] at lowered
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := lowered
    simp only [Atom.eval, Option.some.injEq] at value
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, ⟨rfl, value.symm⟩, by simp [srcSlots],
      nothing, fun _ _ h => nomatch h⟩
  | lit s n =>
    simp only [atomSrc, M.pure_ok, Prod.mk.injEq] at lowered
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := lowered
    simp only [Atom.eval] at value
    split at value
    · next fits =>
      simp only [Option.some.injEq] at value
      subst value
      exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _,
        ⟨by simp [Ty.admits, fits], n, rfl, rfl⟩, by simp [srcSlots], (fun _ h => nomatch h),
        fun _ _ h => nomatch h⟩
    · cases value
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
      simp only [home, M.pure_ok, Prod.mk.injEq] at lowered
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := lowered
      simp only [varCell, home, Holds] at holds
      exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, holds, by simp [srcSlots], nothing,
        fun _ _ h => nomatch h⟩
    | slot m =>
      cases hty : var.ty
      case slice e el =>
        simp only [home, hty, M.pure_ok, Prod.mk.injEq] at lowered
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := lowered
        have vc : varCell run.dataAddr var = ⟨.slice e el, .pair m, var.writable⟩ := by
          simp [varCell, home, hty]
        rw [vc] at holds slotBelow cell
        exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, holds.rewritable,
          fun n h => slotBelow n (by simpa [Cell.slots, srcSlots] using h),
          fun f h => by cases h; exact ⟨_, List.mem_of_getElem? cell, by simp [Cell.slots]⟩,
          fun _ _ h => nomatch h⟩
      all_goals
        simp only [home, hty, M.pure_ok, Prod.mk.injEq] at lowered
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := lowered
        have vc : varCell run.dataAddr var = ⟨var.ty, .slot m, var.writable⟩ := by
          simp [varCell, home, hty]
        rw [vc, hty] at holds
        rw [vc] at slotBelow
        obtain ⟨admits, w, word, slotEq⟩ := holds
        exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, ⟨admits, w, word, slotEq⟩,
          fun n h => slotBelow n (by simpa [Cell.slots, srcSlots] using h),
          (fun _ h => nomatch h), fun _ _ h => nomatch h⟩
    | frame off =>
      -- the cell's address goes to a fresh slot
      simp only [home, M.bind_ok, M.pure_ok, freshSlot_ok, Prod.mk.injEq] at lowered
      obtain ⟨t, a₁, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := lowered
      have vc : varCell run.dataAddr var = ⟨var.ty, .mem (run.dataAddr + off), var.writable⟩ := by
        simp [varCell, home]
      rw [vc] at holds cell
      obtain ⟨bytes, enc, read⟩ := holds
      have len := Ty.encodeIn_length width _ _ v bytes enc
      have spans := inv.spans _ (List.mem_of_getElem? cell)
        ⟨run.dataAddr + off, var.ty.size width, var.writable⟩ rfl
      obtain ⟨fits, readable, -⟩ := spans
      simp only at fits readable
      let fst' : Flat.State width.bits := { fst with
        frame := fst.frame.set alloc.nextSlot (BitVec.ofNat width.bits (fst.frame.dataAddr + off)) }
      have toNat : 0 < var.ty.size width →
          (fst'.frame.slots alloc.nextSlot).toNat = run.dataAddr + off := fun pos => by
        simp only [fst', Frame.set_slots, ↓reduceIte, inv.dataAddr, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨fst', Reaches.frameAddr fst _ off, OnlyFresh.set (Nat.le_refl _) _,
        ⟨bytes, enc, fun pos => ?_, ?_, ?_⟩, by simp [srcSlots], (fun _ h => nomatch h),
        fun t o h => ?_⟩
      · rw [len] at pos ⊢; rw [toNat pos]; omega
      · by_cases zero : bytes.length = 0
        · simp [zero, Memory.readable]
        · rw [len] at zero ⊢; rw [toNat (Nat.pos_of_ne_zero zero)]; exact readable
      · by_cases zero : bytes.length = 0
        · rw [List.eq_nil_of_length_eq_zero zero]; simp [Memory.readBytes]
        · rw [len] at zero; rw [toNat (Nat.pos_of_ne_zero zero), Nat.add_zero]; exact read
      · cases h
        exact ⟨idx, _, _, cell, rfl, rfl, fun pos => by rw [toNat pos]; rfl⟩

/-! ## Destinations a copy can write -/

/-- A path's home lies inside its root cell's bytes: the cell is at some index, lives in memory
from `base`, may be written when the home may, and the home's bytes lie between `base` and the
cell's end. -/
theorem homeIn_within {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {path : Path} {home : PathHome} (h : homeIn run scope path = some home) :
    ∃ (j : Nat) (ty₀ : Ty) (base : Nat),
      (cellsOf run scope)[j]? = some ⟨ty₀, .mem base, home.writable⟩ ∧
      base ≤ home.addr ∧ home.addr + home.ty.size width ≤ base + ty₀.size width := by
  unfold homeIn pathHome at h
  split at h
  · next ty₀ base writable hcell =>
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨found, hsel, rfl⟩ := h
    obtain ⟨lt, hidx⟩ := cellAt_index hcell
    have len := inv.cells.1
    obtain ⟨v₀, hv₀⟩ : ∃ v₀, st.cells[(cellsOf run scope).length - 1 - path.root]? = some v₀ :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨bytes, enc, -⟩ := inv.cells.2 _ _ _ hidx hv₀
    obtain ⟨part, partBytes, pre, post, -, penc, split, paddr, -⟩ :=
      Ty.encodeIn_set path.sel ty₀ v₀ bytes base found enc hsel
    have blen := Ty.encodeIn_length width _ ty₀ v₀ bytes enc
    have plen := Ty.encodeIn_length width _ found.2 part partBytes penc
    have whole : pre.length + partBytes.length + post.length = bytes.length := by
      simp [split, Nat.add_assoc]
    exact ⟨_, ty₀, base, hidx, by simp only; omega, by simp only; omega⟩
  · simp at h

/-- What a copy needs of a destination in memory: its address does not wrap and its bytes may be
written. -/
theorem DestOk.room {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} {ty : Ty} {a o : Nat} {target : Target}
    (ready : StoreReady run scope alloc st fst ty (.mem a o) target) (pos : 0 < ty.size width) :
    (fst.frame.slots a).toNat + o + ty.size width ≤ 2 ^ width.bits ∧
      fst.mem.writable ((fst.frame.slots a).toNat + o) (ty.size width) = true := by
  obtain ⟨inv, dest, fits⟩ := ready
  have at_ : effectiveAddr (fst.frame.slots a) o = (fst.frame.slots a).toNat + o :=
    effectiveAddr_ofNat (dest.noWrap a o rfl pos) rfl
  cases target with
  | fresh =>
    obtain ⟨lo, hi, -⟩ := (dest.fresh rfl).2 _ rfl _ rfl pos
    simp only [at_] at lo hi
    have top := Nat.le_trans inv.allocated.top fits
    have blockEnd := inv.runOk.blockEnd
    exact ⟨by omega, (frame_access inv.regions lo (by omega)).2⟩
  | place path =>
    have home := (dest.place path rfl).1
    rw [at_] at home
    obtain ⟨j, ty₀, base, cell, lo, hi⟩ := homeIn_within inv home
    have span := inv.spans _ (List.mem_of_getElem? cell) ⟨base, ty₀.size width, true⟩ rfl
    obtain ⟨end_, -, writable⟩ := span
    simp only at end_ hi lo writable
    generalize (fst.frame.slots a).toNat + o = x at lo hi ⊢
    have within := writable_within (writable trivial).1 (start := x - base) (len := ty.size width)
      (by omega)
    rw [Nat.add_sub_cancel' lo] at within
    exact ⟨by omega, within⟩

/-- A destination in memory and the whole bytes of a cell of the destination's type share none,
or are the same bytes. Fresh storage shares no byte with a cell. A place lies in its root cell,
which may be written and so shares no byte with another cell, and when it is the same cell, the
place has the cell's type and so is the whole cell. -/
theorem DestOk.apartCell {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} {ty : Ty} {b p : Nat} {target : Target}
    (ready : StoreReady run scope alloc st fst ty (.mem b p) target) {j : Nat} {c : Cell} {x y : Nat}
    (cell : (cellsOf run scope)[j]? = some c) (place : c.place = .mem x) (cty : c.ty = ty)
    (at_ : 0 < ty.size width → y = x) :
    y + ty.size width ≤ (fst.frame.slots b).toNat + p ∨
      (fst.frame.slots b).toNat + p + ty.size width ≤ y ∨ y = (fst.frame.slots b).toNat + p := by
  obtain ⟨inv, dest, fits⟩ := ready
  by_cases zero : ty.size width = 0
  · omega
  have pos := Nat.pos_of_ne_zero zero
  have eff : effectiveAddr (fst.frame.slots b) p = (fst.frame.slots b).toNat + p :=
    effectiveAddr_ofNat (dest.noWrap b p rfl pos) rfl
  rw [at_ pos]
  have cspan : c.span width = some ⟨x, ty.size width, c.writable⟩ := by
    simp [Cell.span, place, cty]
  cases target with
  | fresh =>
    obtain ⟨-, -, apart⟩ := (dest.fresh rfl).2 _ rfl _ rfl pos
    have := apart c (List.mem_of_getElem? cell) _ cspan
    simp only [eff, Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    omega
  | place path =>
    have home := (dest.place path rfl).1
    rw [eff] at home
    obtain ⟨i, ty₀, base, root, lo, hi⟩ := homeIn_within inv home
    simp only at lo hi
    by_cases same : i = j
    · subst same
      rw [cell] at root
      cases root
      simp only at cty place
      cases place
      subst cty
      omega
    · have := inv.apart i j same ⟨base, ty₀.size width, true⟩ ⟨x, ty.size width, c.writable⟩
        (by simp [root, Cell.span])
        (by simp [cell, cspan]) (by simp)
      simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
      omega

/-- A slice destination's first slot is not the second slot of a slice that a cell holds. -/
theorem DestOk.pairApart {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {fst : Flat.State width.bits} {ty : Ty} {g : Nat} {target : Target}
    (dest : DestOk run scope alloc fst ty (.pair g) target) {f : Nat} {c : Cell}
    (cell : c ∈ cellsOf run scope) (inC : f + 1 ∈ c.slots) : g ≠ f + 1 := by
  cases target with
  | fresh =>
    intro eq
    exact (dest.fresh rfl).1 g (by simp [destSlots]) c cell (eq ▸ inC)
  | place path =>
    have noRef := dest.noRef path rfl
    have fits := dest.fits
    cases ty <;> simp_all [destFits, Ty.holdsRef]

/-- A found atom can be copied to a destination that may receive its value. -/
theorem AtomFound.copyReady {width : Width} {run : Run width} {scope : Scope} {alloc mid : Alloc}
    {code : Flat.Stmt} {st : Core.State} {fst fst' : Flat.State width.bits} {ty : Ty} {v : Val}
    {src : Src} {dest : Dest} {target : Target}
    (found : AtomFound run scope alloc mid code fst fst' ty v src)
    (ready : StoreReady run scope mid st fst' ty dest target) :
    CopyReady (homeIn run scope) mid mid fst' ty v src dest where
  bits := ready.inv.runOk.bits
  grows := Nat.le_refl _
  holds := found.holds
  srcBelow := found.below
  destBelow := ready.dest.reads
  fits := ready.dest.fits
  room b p h pos := by subst h; exact DestOk.room ready pos
  pairApart f g hs hd := by
    subst hs hd
    obtain ⟨c, mem, -, inC⟩ := found.pairCell f rfl
    exact ready.dest.pairApart mem inC
  memApart t o b p hs hd := by
    subst hd
    obtain ⟨j, c, base, cell, cty, place, at_⟩ := found.memCell t o hs
    exact DestOk.apartCell ready cell place cty at_

/-- What code that stores a value leaves after code that changes only temporaries, it leaves from
the state before both. -/
theorem Stored.prefix {width : Width} {homeOf : Path → Option PathHome} {alloc : Alloc}
    {fst fst₁ fst₂ : Flat.State width.bits} {ty : Ty} {v : Val} {dest : Dest}
    (fresh : OnlyFresh alloc fst fst₁) (reads : ∀ n ∈ destReads dest, n < alloc.nextSlot)
    (h : Stored homeOf alloc ty v fst₁ fst₂ dest) : Stored homeOf alloc ty v fst fst₂ dest := by
  cases dest with
  | none => exact fresh.trans h
  | slot n =>
    obtain ⟨w, after, holds⟩ := h
    refine ⟨w, ⟨fun m lt => ?_, ?_, ?_, ?_, ?_⟩, holds⟩
    · rw [after.slots m lt]; simp only [Frame.set_slots]; split
      · rfl
      · exact fresh.slots m lt
    · rw [after.dataAddr]; simp [fresh.dataAddr]
    · rw [after.mem, fresh.mem]
    · rw [after.world, fresh.world]
    · rw [after.cost, fresh.cost]
  | pair n =>
    obtain ⟨w₁, w₂, after, holds⟩ := h
    refine ⟨w₁, w₂, ⟨fun m lt => ?_, ?_, ?_, ?_, ?_⟩, holds⟩
    · rw [after.slots m lt]; simp only [Frame.set_slots]; split
      · rfl
      · split
        · rfl
        · exact fresh.slots m lt
    · rw [after.dataAddr]; simp [fresh.dataAddr]
    · rw [after.mem, fresh.mem]
    · rw [after.world, fresh.world]
    · rw [after.cost, fresh.cost]
  | mem a o =>
    obtain ⟨bytes, enc, after⟩ := h
    have aSame := fresh.slots a (reads a (by simp [destReads]))
    refine ⟨bytes, enc, ⟨fun m lt => ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [after.slots m lt]; exact fresh.slots m lt
    · rw [after.dataAddr, fresh.dataAddr]
    · rw [after.mem]; simp only [aSame, fresh.mem]
    · rw [after.world, fresh.world]
    · rw [after.cost, fresh.cost]

/-- `toDest` stores a word that `make` computes: into the destination's slot directly, and
otherwise into a fresh slot that is then copied to the destination. -/
theorem toDest_stored {width : Width} {run : Run width} {scope : Scope} {mid after : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} {ty : Ty} {v : Val} {dest : Dest}
    {target : Target} {make : Nat → Flat.Stmt} {code : Flat.Stmt} {word : Nat}
    (ready : StoreReady run scope mid st fst ty dest target)
    (admits : ty.admits width v = true) (isWord : wordOf (homeIn run scope) ty v = some word)
    (makes : ∀ t, Reaches run.flat (make t) fst
      { fst with frame := fst.frame.set t (BitVec.ofNat width.bits word) })
    (lowered : toDest width ty dest make mid = .ok (code, after)) :
    ∃ fst', Reaches run.flat code fst fst' ∧ Stored (homeIn run scope) mid ty v fst fst' dest := by
  cases dest with
  | none =>
    simp only [toDest, M.pure_ok] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _⟩
  | slot n =>
    simp only [toDest, M.pure_ok] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    exact ⟨_, makes n, _, OnlyFresh.refl _ _, admits, word, isWord, by simp⟩
  | pair n =>
    simp only [toDest, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
    obtain ⟨t, a₁, ⟨rfl, rfl⟩, c, a₂, copyOk, rfl, rfl⟩ := lowered
    simp [copy] at copyOk
  | mem b p =>
    simp only [toDest, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
    obtain ⟨t, a₁, ⟨rfl, rfl⟩, c, a₂, copyOk, rfl, rfl⟩ := lowered
    let fst₁ : Flat.State width.bits :=
      { fst with frame := fst.frame.set mid.nextSlot (BitVec.ofNat width.bits word) }
    have fresh : OnlyFresh mid fst fst₁ := OnlyFresh.set (Nat.le_refl _) _
    have bBelow : b < mid.nextSlot := ready.dest.reads b (by simp [destReads])
    have bSame : fst₁.frame.slots b = fst.frame.slots b := fresh.slots b bBelow
    obtain ⟨fst₂, reach, stored⟩ := copy_stored (ctx := run.flat) (alloc := mid)
      (fst := fst₁) (src := .word (.slot mid.nextSlot))
      { bits := ready.inv.runOk.bits, grows := by simp
        holds := ⟨admits, word, isWord, by simp [fst₁, Flat.Operand.eval]⟩
        srcBelow := by simp [srcSlots]
        destBelow := fun n h => by
          simp only [destReads, List.mem_singleton] at h; subst h; simp; omega
        fits := ready.dest.fits
        room := fun a o h pos => by
          cases h; rw [bSame]; exact DestOk.room ready pos
        pairApart := fun _ _ h => nomatch h
        memApart := fun _ _ _ _ h => nomatch h } copyOk
    exact ⟨fst₂, (makes _).seq reach,
      Stored.prefix fresh (by simp [destReads, bBelow]) stored⟩

end Millipede.Lower.Sim
