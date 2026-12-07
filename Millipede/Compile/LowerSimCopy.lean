module

public import Millipede.Compile.LowerSimStore
public import Millipede.Compile.LowerSimLayout
import Millipede.Meta.ProofTactics

/-!
# Copying a value to a destination

`copy` moves a value from where it is, a `Src`, to a destination, and `copy_stored` proves that
its code leaves what `Stored` says when the source holds the value as `SrcAt` says.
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

/-- A word-held value's bytes in memory are the little-endian bytes of its word. -/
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
  cases ty <;> simp_all [wordBytes, M.pure_ok, Ty.size, Ty.shape]

/-! ## Sources -/

/-- Where a source holds the value `v` of type `ty` in `fst`. Proof-only evidence. -/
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

/-- The address at a slot plus an offset is their sum when that does not wrap. -/
theorem effectiveAddr_of_fits {w : Nat} {word : Word w} {o size : Nat} (pos : 0 < size)
    (fits : word.toNat + o + size ≤ 2 ^ w) : effectiveAddr word o = word.toNat + o :=
  effectiveAddr_ofNat (by omega) rfl

/-- What `copy` needs of the state, its source and its destination. Proof-only evidence. -/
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

/-- A word of the number of a word-held value's bytes is the value's word. -/
theorem ofNat_bytesToNat_word {bits x k : Nat} (small : x < 256 ^ k ∨ 256 ^ k = 2 ^ bits) :
    BitVec.ofNat bits (Layout.bytesToNat (Memory.natBytes x k)) = BitVec.ofNat bits x := by
  rw [Layout.bytesToNat_natBytes]
  exact small.elim (fun lt => by rw [Nat.mod_eq_of_lt lt]) fun eq =>
    BitVec.eq_of_toNat_eq (by simp [eq])

/-- `copy` leaves what `Stored` says, for every source and destination it accepts. -/
theorem copy_stored {width : Width} {ctx : Flat.Ctx width.bits} {homeOf : Path → Option PathHome}
    {alloc mid after : Alloc} {fst : Flat.State width.bits} {ty : Ty} {v : Val} {src : Src}
    {dest : Dest} {code : Flat.Stmt} (ready : CopyReady homeOf alloc mid fst ty v src dest)
    (lowered : copy width ty src dest mid = .ok (code, after)) :
    ∃ fst', Reaches ctx code fst fst' ∧ Stored homeOf alloc ty v fst fst' dest := by
  obtain ⟨bits, grows, holds, srcBelow, destBelow, fits, room, pairApart, memApart⟩ := ready
  have pow : (2 : Nat) ^ width.bits = 2 ^ 64 := by rw [bits]
  cases dest with
  | none =>
    obtain rfl : code = .skip := by
      cases src <;> simp only [copy, M.pure_ok] at lowered <;> exact lowered.1.symm
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _⟩
  | slot n =>
    cases src with
    | none => obtain ⟨rfl, rfl⟩ := holds; simp [destFits, Ty.isWord] at fits
    | word op =>
      obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered
      obtain ⟨admits, w, word, opWord⟩ := holds
      exact ⟨_, Reaches.mov fst n op, op.eval fst.frame, OnlyFresh.refl _ _, admits, w, word,
        by simp [opWord]⟩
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
      refine ⟨_, Reaches.load (ctx := ctx) (dst := n) (base := .slot a) (offset := o)
        (effectiveAddr_of_fits pos (fitsSrc pos)) (by rw [wBytes]; exact readable), _,
        OnlyFresh.refl _ _, admits, w, word, ?_⟩
      simp only [Frame.set_slots, ↓reduceIte, wBytes, readNat_eq_bytesToNat, Flat.Operand.eval,
        read]
      exact ofNat_bytesToNat_word (small.imp_right fun h => by
        rw [h, show width.bytes = 8 by simp [Width.bytes, bits], bits])
  | pair g =>
    cases src with
    | none => obtain ⟨rfl, rfl⟩ := holds; simp [destFits] at fits
    | word op => simp [copy] at lowered
    | pair f =>
      obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered
      have second := Reaches.mov (ctx := ctx)
        { fst with frame := fst.frame.set g (fst.frame.slots f) } (g + 1) (.slot (f + 1))
      simp only [Flat.Operand.eval, Frame.set_slots, ite_false,
        show f + 1 ≠ g by have := pairApart f g rfl rfl; omega] at second
      refine ⟨_, Reaches.seqs_cons (Reaches.mov fst g (.slot f)) second, fst.frame.slots f,
        fst.frame.slots (f + 1), OnlyFresh.refl _ _, ?_⟩
      cases ty <;> cases v <;> simp_all [SrcAt, Holds, SliceHolds]
    | mem a o =>
      cases ty <;> simp_all [destFits, SrcAt, Ty.encodeIn]
  | mem b p =>
    have bBelow : b < mid.nextSlot := destBelow b (by simp [destReads])
    have room := room b p rfl
    cases src with
    | none =>
      obtain ⟨rfl, rfl⟩ := holds; obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered
      exact ⟨fst, Reaches.skip fst, [], by simp [Ty.encodeIn],
        by simpa [writeBytes_nil] using OnlyFresh.refl alloc fst⟩
    | word op =>
      simp only [copy, M.bind_ok, M.pure_ok] at lowered
      obtain ⟨k, a₁, kOk, access, a₂, accessOk, rfl, rfl⟩ := lowered
      obtain ⟨rfl, rfl⟩ := wordBytes_ok kOk
      obtain ⟨wBytes, rfl⟩ := accessOf_ok accessOk
      obtain ⟨admits, w, word, opWord⟩ := holds
      have pos : 0 < ty.size width := by rw [← wBytes]; exact Width.bytes_pos access
      have kSmall : ty.size width ≤ 8 := by rw [← wBytes]; cases access <;> decide
      obtain ⟨fitsDst, writable⟩ := room pos
      have at_ := effectiveAddr_of_fits (word := fst.frame.slots b) pos fitsDst
      refine ⟨_, Reaches.store (ctx := ctx) (base := .slot b) (offset := p) (src := op) at_
        (by rw [wBytes]; exact writable), _, encodeIn_word admits word, ?_⟩
      rw [Memory.writeNat, at_, opWord, wBytes, BitVec.toNat_ofNat, pow, natBytes_mod w _ kSmall]
      exact OnlyFresh.refl _ _
    | pair f =>
      cases ty <;> simp_all [SrcAt, Holds, destFits]
    | mem a o =>
      simp only [copy] at lowered
      obtain ⟨bytes, enc, fitsSrc, readable, read⟩ := holds
      have len := Ty.encodeIn_length width homeOf ty v _ enc
      rw [len] at fitsSrc readable read
      by_cases zero : ty.size width = 0
      · -- nothing is copied
        obtain rfl : bytes = [] := List.eq_nil_of_length_eq_zero (len.trans zero)
        simp only [zero, copyBytes, M.bind_ok, freshSlot_ok, Nat.zero_le, ↓reduceIte, M.pure_ok]
          at lowered
        obtain ⟨t, a₁, -, rfl, rfl⟩ := lowered
        exact ⟨fst, Reaches.skip fst, [], enc,
          by simpa [writeBytes_nil] using OnlyFresh.refl alloc fst⟩
      · have pos : 0 < ty.size width := Nat.pos_of_ne_zero zero
        obtain ⟨fitsDst, writable⟩ := room pos
        have fitsSrc := fitsSrc pos
        obtain ⟨fst', reach, fresh⟩ := copyBytes_reaches (ctx := ctx) (slots := ⟨a, o, b, p⟩)
          (copy := ⟨(fst.frame.slots a).toNat + o, (fst.frame.slots b).toNat + p, ty.size width,
            fst.mem⟩) lowered
          { bits, srcBelow := srcBelow a (by simp [srcSlots]), dstBelow := bBelow
            ok := ⟨by dsimp only; omega, by dsimp only; omega, readable, writable,
              memApart a o b p rfl rfl⟩
            mem := rfl, srcAt := rfl, dstAt := rfl }
        refine ⟨fst', reach, bytes, enc, ?_⟩
        simpa [ByteCopy.after, read, effectiveAddr_of_fits pos fitsDst] using fresh.mono grows

/-! ## Finding an atom -/

/-- The cell of a variable in scope is at its index among the cells. -/
theorem cellsOf_var {width : Width} {run : Run width} {scope : Scope} {idx : Nat} {var : Var}
    (h : scope.vars[idx]? = some var) :
    (cellsOf run scope)[idx]? = some (varCell run.dataAddr var) := by
  grind [cellsOf, List.getElem?_append_left, List.getElem?_eq_some_iff]

/-- What the code that finds an atom leaves, from `fst` to `fst'`. Proof-only evidence. -/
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

/-- The code that finds an atom leaves its value where `AtomFound` says. -/
theorem atomSrc_found {width : Width} {run : Run width} {scope : Scope} {alloc mid : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {a : Atom}
    {code : Flat.Stmt} {src : Src} {ty : Ty}
    (lowered : atomSrc scope a alloc = .ok ((code, src, ty), mid)) {v : Val}
    (value : a.eval width st.cells = some v) :
    ∃ fst', AtomFound run scope alloc mid code fst fst' ty v src := by
  -- code that finds the atom in place runs as `skip`
  have inPlace : SrcAt (homeIn run scope) fst ty v src → (∀ n ∈ srcSlots src, n < mid.nextSlot) →
      (∀ f, src = .pair f → ∃ c ∈ cellsOf run scope, f ∈ c.slots ∧ f + 1 ∈ c.slots) →
      (∀ t o, src ≠ .mem t o) → code = .skip → alloc = mid →
      ∃ fst', AtomFound run scope alloc mid code fst fst' ty v src := by
    rintro holds below pair notMem rfl rfl
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, holds, below, pair,
      fun t o h => absurd h (notMem t o)⟩
  cases a with
  | unit =>
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered
    cases value
    exact inPlace ⟨rfl, rfl⟩ (by simp [srcSlots]) (by simp) (by simp) rfl rfl
  | lit s n =>
    obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered
    simp only [Atom.eval] at value
    split at value <;> cases value
    exact inPlace ⟨by simp [Ty.admits, *], n, rfl, rfl⟩ (by simp [srcSlots]) (by simp) (by simp)
      rfl rfl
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
      simp only [home] at lowered
      cases hty : var.ty <;> simp only [hty] at lowered <;> obtain ⟨⟨⟩, rfl⟩ := M.pure_ok.1 lowered
      case slice e el =>
        have vc : varCell run.dataAddr var = ⟨.slice e el, .pair m, var.writable⟩ := by
          simp [varCell, home, hty]
        rw [vc] at holds slotBelow cell
        exact inPlace holds (fun n h => slotBelow n (by simpa [Cell.slots, srcSlots] using h))
          (fun f h => by cases h; exact ⟨_, List.mem_of_getElem? cell, by simp [Cell.slots]⟩)
          (fun _ _ h => nomatch h) rfl rfl
      all_goals
        have vc : varCell run.dataAddr var = ⟨var.ty, .slot m, var.writable⟩ := by
          simp [varCell, home, hty]
        rw [vc, hty] at holds; rw [vc] at slotBelow
        exact inPlace holds (fun n h => slotBelow n (by simpa [Cell.slots, srcSlots] using h))
          (by simp) (by simp) rfl rfl
    | frame off =>
      -- the cell's address goes to a fresh slot
      simp only [home, M.bind_ok, M.pure_ok, freshSlot_ok, Prod.mk.injEq] at lowered
      obtain ⟨t, a₁, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := lowered
      rw [show varCell run.dataAddr var = ⟨var.ty, .mem (run.dataAddr + off), var.writable⟩ by
        simp [varCell, home]] at holds cell
      obtain ⟨bytes, enc, read⟩ := holds
      have len := Ty.encodeIn_length width _ _ v bytes enc
      obtain ⟨fits, readable, -⟩ := inv.spans _ (List.mem_of_getElem? cell)
        ⟨run.dataAddr + off, var.ty.size width, var.writable⟩ rfl
      simp only at len fits readable
      let fst' : Flat.State width.bits := { fst with
        frame := fst.frame.set alloc.nextSlot (BitVec.ofNat width.bits (fst.frame.dataAddr + off)) }
      have toNat : 0 < bytes.length →
          (fst'.frame.slots alloc.nextSlot).toNat = run.dataAddr + off := fun pos => by
        simp only [fst', Frame.set_slots, ↓reduceIte, inv.dataAddr, BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨fst', Reaches.frameAddr fst _ off, OnlyFresh.set (Nat.le_refl _) _,
        ⟨bytes, enc, fun pos => ?_, ?_, ?_⟩, by simp [srcSlots], by simp, fun t o h => ?_⟩
      · rw [toNat pos]; omega
      all_goals rcases Nat.eq_zero_or_pos bytes.length with zero | pos
      · simp [zero, Memory.readable]
      · rw [toNat pos, len]; exact readable
      · rw [List.eq_nil_of_length_eq_zero zero]; simp [Memory.readBytes]
      · rw [toNat pos, Nat.add_zero]; exact read
      all_goals cases h
      all_goals exact ⟨idx, _, _, cell, rfl, rfl, fun pos => by rw [toNat (len ▸ pos)]; rfl⟩

/-! ## Destinations a copy can write -/

/-- A type of a list of types is smaller than the list, as a term. -/
theorem TyList.sizeOf_get : ∀ (ts : TyList) (k : Nat) (t : Ty), ts.get? k = some t →
    sizeOf t < sizeOf ts
  | .nil, _, _, h => by simp [TyList.get?] at h
  | .cons _ _, 0, t, h => by simp only [TyList.get?, Option.some.injEq] at h; subst h; simp; omega
  | .cons _ ts, k + 1, t, h => by have := TyList.sizeOf_get ts k t h; simp; omega

/-- A type's part at a list of selectors is no larger than the type, as a term. -/
theorem selAddr_sizeOf {width : Width} : ∀ (sel : List Nat) (ty : Ty) (addr : Nat)
    (found : Nat × Ty), selAddr width ty addr sel = some found → sizeOf found.2 ≤ sizeOf ty
  | [], _, _, _, h => by cases h; exact Nat.le_refl _
  | k :: rest, ty, addr, found, h => by
    cases ty <;> simp only [selAddr] at h <;> try cases h
    · split at h
      · have := selAddr_sizeOf rest _ _ found h; simp; omega
      · cases h
    · split at h
      · next fty _ hk _ =>
        have := selAddr_sizeOf rest _ _ found h
        have := TyList.sizeOf_get _ _ _ hk; simp; omega
      · cases h

/-! ## Paths one step longer -/

/-- The home of a path one step longer is the step's part of the path's home. -/
theorem homeIn_snoc {width : Width} {run : Run width} {scope : Scope} {path : Path}
    {home : PathHome} (h : homeIn run scope path = some home) (k : Nat) :
    homeIn run scope { path with sel := path.sel ++ [k] } =
      (selAddr width home.ty home.addr [k]).map fun f => ⟨f.1, f.2, home.writable⟩ := by
  unfold homeIn pathHome at h ⊢
  split at h
  · next hcell =>
    obtain ⟨found, sel, rfl⟩ := Option.map_eq_some_iff.1 h
    simp [hcell, selAddr_append, sel]
  · simp at h

/-- A selected part of a type is smaller than the type, as a term. -/
theorem selAddr_sizeOf_lt {width : Width} {ty : Ty} {addr k : Nat} {rest : List Nat}
    {f : Nat × Ty} (h : selAddr width ty addr (k :: rest) = some f) : sizeOf f.2 < sizeOf ty := by
  rw [selAddr_cons, Option.bind_eq_some_iff] at h
  obtain ⟨g, hg, hf⟩ := h
  have hs := selAddr_sizeOf rest _ _ _ hf
  cases ty <;> simp only [partAt, reduceCtorEq] at hg
  · split at hg <;> cases hg; simp only at hs; simp; omega
  · split at hg <;> cases hg
    next hk _ => have := TyList.sizeOf_get _ _ _ hk; simp only at hs; simp; omega

/-- Two parts of one type selected in a value are the same bytes or share none: one selection is
not a prefix of the other, since a type is not part of itself, and where they part, their parts
one step down share no byte. -/
theorem selAddr_sameTy {width : Width} : ∀ (s₁ s₂ : List Nat) {ty : Ty} {addr : Nat}
    {f₁ f₂ : Nat × Ty}, selAddr width ty addr s₁ = some f₁ → selAddr width ty addr s₂ = some f₂ →
    f₁.2 = f₂.2 → f₁.1 = f₂.1 ∨ f₁.1 + f₁.2.size width ≤ f₂.1 ∨ f₂.1 + f₂.2.size width ≤ f₁.1
  | [], [], _, _, _, _, h₁, h₂, _ => by simp [selAddr] at h₁ h₂; subst h₁ h₂; simp
  | [], _ :: _, _, _, _, _, h₁, h₂, same => by
    simp only [selAddr, Option.some.injEq] at h₁; subst h₁
    have := selAddr_sizeOf_lt h₂; rw [← same] at this; simp only at this; omega
  | _ :: _, [], _, _, _, _, h₁, h₂, same => by
    simp only [selAddr, Option.some.injEq] at h₂; subst h₂
    have := selAddr_sizeOf_lt h₁; rw [same] at this; simp only at this; omega
  | k₁ :: r₁, k₂ :: r₂, ty, addr, f₁, f₂, h₁, h₂, same => by
    rw [selAddr_cons, Option.bind_eq_some_iff] at h₁ h₂
    obtain ⟨⟨o₁, t₁⟩, hg₁, hf₁⟩ := h₁
    obtain ⟨⟨o₂, t₂⟩, hg₂, hf₂⟩ := h₂
    by_cases eq : k₁ = k₂
    · subst eq
      rw [hg₁, Option.some.injEq] at hg₂; cases hg₂
      exact selAddr_sameTy r₁ r₂ hf₁ hf₂ same
    · have := partAt_apart eq hg₁ hg₂
      have := selAddr_within width r₁ _ _ _ _ hf₁
      have := selAddr_within width r₂ _ _ _ _ hf₂
      simp only at *
      omega

/-- A path whose home `homeIn` finds starts in a cell in memory, from which `selAddr` finds the
home. -/
theorem homeIn_cell {width : Width} {run : Run width} {scope : Scope} {path : Path}
    {home : PathHome} (h : homeIn run scope path = some home) :
    ∃ ty₀ base, cellAt (cellsOf run scope) path.root = some ⟨ty₀, .mem base, home.writable⟩ ∧
      selAddr width ty₀ base path.sel = some (home.addr, home.ty) := by
  unfold homeIn pathHome at h
  split at h
  · obtain ⟨found, hsel, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨_, _, ‹_›, hsel⟩
  · simp at h

/-- The homes of two paths of one type, one of which may be written, are the same bytes or
share none: in different cells by `CellsApart`, in one cell by `selAddr_sameTy`. -/
theorem Inv.homesApart {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {p q : Path}
    {hp hq : PathHome} (hP : homeIn run scope p = some hp) (hQ : homeIn run scope q = some hq)
    (same : hp.ty = hq.ty) (writable : (hp.writable || hq.writable) = true) :
    hp.addr = hq.addr ∨ hp.addr + hp.ty.size width ≤ hq.addr ∨
      hq.addr + hq.ty.size width ≤ hp.addr := by
  obtain ⟨tp, bp, cp, sp⟩ := homeIn_cell hP
  obtain ⟨tq, bq, cq, sq⟩ := homeIn_cell hQ
  by_cases roots : p.root = q.root
  · rw [roots, cq] at cp
    simp only [Option.some.injEq, Cell.mk.injEq, Place.mem.injEq] at cp
    obtain ⟨rfl, rfl, -⟩ := cp
    exact selAddr_sameTy p.sel q.sel sp sq same
  · obtain ⟨lp, ip⟩ := cellAt_index cp
    obtain ⟨lq, iq⟩ := cellAt_index cq
    have := inv.apart ((cellsOf run scope).length - 1 - p.root)
      ((cellsOf run scope).length - 1 - q.root) (by omega) ⟨bp, tp.size width, hp.writable⟩
      ⟨bq, tq.size width, hq.writable⟩ (by simp [ip, Cell.span]) (by simp [iq, Cell.span]) writable
    have wp := selAddr_within width _ _ _ _ _ sp
    have wq := selAddr_within width _ _ _ _ _ sq
    simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    rw [same] at wp ⊢
    omega

/-- A path's home lies inside the bytes of its root cell, which lives in memory, and its type is
part of the cell's. -/
theorem homeIn_within {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {path : Path} {home : PathHome} (h : homeIn run scope path = some home) :
    ∃ (j : Nat) (ty₀ : Ty) (base : Nat),
      (cellsOf run scope)[j]? = some ⟨ty₀, .mem base, home.writable⟩ ∧
      base ≤ home.addr ∧ home.addr + home.ty.size width ≤ base + ty₀.size width ∧
      sizeOf home.ty ≤ sizeOf ty₀ := by
  unfold homeIn pathHome at h
  split at h
  · next ty₀ base writable hcell =>
    obtain ⟨found, hsel, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨lt, hidx⟩ := cellAt_index hcell
    obtain ⟨bytes, enc, -⟩ := inv.cells.2 _ _ _ hidx
      (List.getElem?_eq_getElem (by have := inv.cells.1; omega))
    obtain ⟨part, partBytes, pre, post, -, penc, split, paddr, -⟩ :=
      Ty.encodeIn_set path.sel ty₀ _ bytes base found enc hsel
    have blen := Ty.encodeIn_length width _ ty₀ _ bytes enc
    have plen := Ty.encodeIn_length width _ found.2 part partBytes penc
    have whole : pre.length + partBytes.length + post.length = bytes.length := by
      simp [split, Nat.add_assoc]
    exact ⟨_, ty₀, base, hidx, by simp only; omega, by simp only; omega,
      selAddr_sizeOf _ _ _ _ hsel⟩
  · simp at h

/-- A destination in memory does not wrap and its bytes may be written. -/
theorem DestOk.room {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} {ty : Ty} {a o : Nat} {target : Target}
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
    obtain ⟨_, home, at'⟩ := (dest.place path rfl).1
    rw [← at' pos, at_] at home
    obtain ⟨j, ty₀, base, cell, lo, hi, -⟩ := homeIn_within inv home
    obtain ⟨end_, -, writable⟩ :=
      inv.spans _ (List.mem_of_getElem? cell) ⟨base, ty₀.size width, true⟩ rfl
    simp only at end_ hi lo writable
    have within := writable_within (writable trivial).1
      (start := (fst.frame.slots a).toNat + o - base) (len := ty.size width) (by omega)
    rw [Nat.add_sub_cancel' lo] at within
    exact ⟨by omega, within⟩

/-- Fresh storage in memory for a value of type `ty` shares no byte with as many bytes inside a
path's home, which lies inside a cell. -/
theorem DestOk.freshApart {width : Width} {run : Run width} {scope : Scope} {alloc alloc' : Alloc}
    {st : State} {fst fst' : Flat.State width.bits} {ty : Ty} {b p : Nat}
    (inv : Inv run scope alloc' st fst') (dest : DestOk run scope alloc fst ty (.mem b p) .fresh)
    {path : Path} {home : PathHome} (h : homeIn run scope path = some home) {y : Nat}
    (inside : home.addr ≤ y ∧ y + ty.size width ≤ home.addr + home.ty.size width) :
    y + ty.size width ≤ (fst.frame.slots b).toNat + p ∨
      (fst.frame.slots b).toNat + p + ty.size width ≤ y := by
  rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
  · omega
  obtain ⟨j, ty₀, base, cell, lo, hi, -⟩ := homeIn_within inv h
  have := ((dest.fresh rfl).2 _ rfl _ rfl pos).2.2 _ (List.mem_of_getElem? cell)
    ⟨base, ty₀.size width, home.writable⟩ (by simp [Cell.span])
  have eff : effectiveAddr (fst.frame.slots b) p = (fst.frame.slots b).toNat + p :=
    effectiveAddr_ofNat (dest.noWrap b p rfl pos) rfl
  simp only [eff, Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this lo hi
  omega

/-- A whole cell in memory is the home of the path to its level. -/
theorem homeIn_whole {width : Width} {run : Run width} {scope : Scope} {j : Nat} {c : Cell}
    {x : Nat} (cell : (cellsOf run scope)[j]? = some c) (place : c.place = .mem x) :
    homeIn run scope ⟨(cellsOf run scope).length - 1 - j, []⟩ = some ⟨x, c.ty, c.writable⟩ := by
  have lt := (List.getElem?_eq_some_iff.1 cell).1
  obtain ⟨ty, _, w⟩ := c
  simp only at place; subst place
  simp [homeIn, pathHome, cellAt, show (cellsOf run scope).length - 1 - j <
    (cellsOf run scope).length by omega, show (cellsOf run scope).length - 1 -
    ((cellsOf run scope).length - 1 - j) = j by omega, cell, selAddr]

/-- A destination in memory and the home of a path of its type share no byte or are the same
bytes: fresh storage shares none with a cell, and a place's home is a writable home of the
type, which `Inv.homesApart` keeps apart from the other. -/
theorem DestOk.apartHome {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} {ty : Ty} {b p : Nat} {target : Target}
    (ready : StoreReady run scope alloc st fst ty (.mem b p) target) {path : Path}
    {home : PathHome} (h : homeIn run scope path = some home) (hty : home.ty = ty) {y : Nat}
    (at_ : 0 < ty.size width → y = home.addr) :
    y + ty.size width ≤ (fst.frame.slots b).toNat + p ∨
      (fst.frame.slots b).toNat + p + ty.size width ≤ y ∨ y = (fst.frame.slots b).toNat + p := by
  obtain ⟨inv, dest, fits⟩ := ready
  rcases Nat.eq_zero_or_pos (ty.size width) with zero | pos
  · omega
  have eff : effectiveAddr (fst.frame.slots b) p = (fst.frame.slots b).toNat + p :=
    effectiveAddr_ofNat (dest.noWrap b p rfl pos) rfl
  rw [at_ pos]
  subst hty
  cases target with
  | fresh => exact .imp_right .inl (dest.freshApart inv h ⟨Nat.le_refl _, Nat.le_refl _⟩)
  | place q =>
    obtain ⟨_, hq, at'⟩ := (dest.place q rfl).1
    rw [← at' pos, eff] at hq
    have := inv.homesApart h hq rfl (by simp)
    simp only at this
    omega

/-- Where a value to be copied is found: the source holds it in slots allocated before `mid`, a
slice in a cell's two slots, and bytes in memory at a path's home of the value's type.
Proof-only evidence. -/
structure SrcOk {width : Width} (run : Run width) (scope : Scope) (mid : Alloc)
    (fst : Flat.State width.bits) (ty : Ty) (v : Val) (src : Src) : Prop where
  /-- the source holds the value -/
  holds : SrcAt (homeIn run scope) fst ty v src
  /-- the source's slots were allocated before `mid` -/
  below : ∀ n ∈ srcSlots src, n < mid.nextSlot
  /-- a slice's slots are a cell's -/
  pairCell : ∀ f, src = .pair f → ∃ c ∈ cellsOf run scope, f ∈ c.slots ∧ f + 1 ∈ c.slots
  /-- bytes in memory are a path's home of the type -/
  memHome : ∀ t o, src = .mem t o → ∃ path home, homeIn run scope path = some home ∧
    home.ty = ty ∧ (0 < ty.size width → (fst.frame.slots t).toNat + o = home.addr)

/-- A found value can be copied to a destination that may receive it. -/
theorem SrcOk.copyReady {width : Width} {run : Run width} {scope : Scope} {mid : Alloc}
    {st : State} {fst : Flat.State width.bits} {ty : Ty} {v : Val} {src : Src} {dest : Dest}
    {target : Target} (found : SrcOk run scope mid fst ty v src)
    (ready : StoreReady run scope mid st fst ty dest target) :
    CopyReady (homeIn run scope) mid mid fst ty v src dest where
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
    cases target with
    | fresh => exact fun eq => (ready.dest.fresh rfl).1 g (by simp [destSlots]) c mem (eq ▸ inC)
    | place path =>
      have noRef := ready.dest.noRef path rfl
      have fits := ready.dest.fits
      cases ty <;> simp_all [destFits, Ty.holdsRef]
  memApart t o b p hs hd := by
    subst hd
    obtain ⟨path, home, h, hty, at_⟩ := found.memHome t o hs
    exact DestOk.apartHome ready h hty at_

/-- A found atom can be copied to a destination that may receive its value. -/
theorem AtomFound.copyReady {width : Width} {run : Run width} {scope : Scope} {alloc mid : Alloc}
    {code : Flat.Stmt} {st : State} {fst fst' : Flat.State width.bits} {ty : Ty} {v : Val}
    {src : Src} {dest : Dest} {target : Target}
    (found : AtomFound run scope alloc mid code fst fst' ty v src)
    (ready : StoreReady run scope mid st fst' ty dest target) :
    CopyReady (homeIn run scope) mid mid fst' ty v src dest :=
  SrcOk.copyReady ⟨found.holds, found.below, found.pairCell, fun t o hs => by
    obtain ⟨j, c, base, cell, cty, place, at_⟩ := found.memCell t o hs
    exact ⟨_, _, homeIn_whole cell place, cty, at_⟩⟩ ready

/-- Code that changes only temporaries, then storing code, leave together what `Stored` says. -/
theorem Stored.prefix {width : Width} {homeOf : Path → Option PathHome} {alloc : Alloc}
    {fst fst₁ fst₂ : Flat.State width.bits} {ty : Ty} {v : Val} {dest : Dest}
    (fresh : OnlyFresh alloc fst fst₁) (reads : ∀ n ∈ destReads dest, n < alloc.nextSlot)
    (h : Stored homeOf alloc ty v fst₁ fst₂ dest) : Stored homeOf alloc ty v fst fst₂ dest := by
  -- setting the same slot in both states keeps `OnlyFresh`
  have set : ∀ {f f₁ : Flat.State width.bits}, OnlyFresh alloc f f₁ → ∀ n w,
      OnlyFresh alloc { f with frame := f.frame.set n w } { f₁ with frame := f₁.frame.set n w } :=
    fun h _ _ => ⟨fun m lt => by simp [h.slots m lt], h.dataAddr, h.mem, h.world, h.cost⟩
  cases dest with
  | none => exact fresh.trans h
  | slot n => obtain ⟨w, after, holds⟩ := h; exact ⟨w, (set fresh n w).trans after, holds⟩
  | pair n =>
    obtain ⟨w₁, w₂, after, holds⟩ := h
    exact ⟨w₁, w₂, (set (set fresh n w₁) (n + 1) w₂).trans after, holds⟩
  | mem a o =>
    obtain ⟨bytes, enc, after⟩ := h
    have aSame := fresh.slots a (reads a (by simp [destReads]))
    refine ⟨bytes, enc, OnlyFresh.trans ?_ after⟩
    exact ⟨fresh.slots, fresh.dataAddr, by simp [aSame, fresh.mem], fresh.world, fresh.cost⟩

/-- `toDest` stores the word that `make` computes at the destination. -/
theorem toDest_stored {width : Width} {run : Run width} {scope : Scope} {mid after : Alloc}
    {st : State} {fst : Flat.State width.bits} {ty : Ty} {v : Val} {dest : Dest}
    {target : Target} {make : Nat → Flat.Stmt} {code : Flat.Stmt} {word : Nat}
    (ready : StoreReady run scope mid st fst ty dest target)
    (admits : ty.admits width v = true) (isWord : wordOf (homeIn run scope) ty v = some word)
    (makes : ∀ t, Reaches run.flat (make t) fst
      { fst with frame := fst.frame.set t (BitVec.ofNat width.bits word) })
    (lowered : toDest width ty dest make mid = .ok (code, after)) :
    ∃ fst', Reaches run.flat code fst fst' ∧ Stored (homeIn run scope) mid ty v fst fst' dest := by
  cases dest with
  | none =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _⟩
  | slot n =>
    obtain ⟨rfl, rfl⟩ := M.pure_ok.1 lowered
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
    obtain ⟨fst₂, reach, stored⟩ := copy_stored (ctx := run.flat) (alloc := mid)
      (fst := fst₁) (src := .word (.slot mid.nextSlot))
      { bits := ready.inv.runOk.bits, grows := by simp
        holds := ⟨admits, word, isWord, by simp [fst₁, Flat.Operand.eval]⟩
        srcBelow := by simp [srcSlots]
        destBelow := fun n h => by
          simp only [destReads, List.mem_singleton] at h; subst h; simp; omega
        fits := ready.dest.fits
        room := fun a o h pos => by cases h; rw [fresh.slots b bBelow]; exact DestOk.room ready pos
        pairApart := fun _ _ h => nomatch h
        memApart := fun _ _ _ _ h => nomatch h } copyOk
    exact ⟨fst₂, (makes _).seq reach, Stored.prefix fresh (by simp [destReads, bBelow]) stored⟩

/-! ## Writing a word's bytes -/

/-- The bytes of a number split at any count. -/
theorem natBytes_add (x a b : Nat) :
    Memory.natBytes x (a + b) = Memory.natBytes x a ++ Memory.natBytes (x / 256 ^ a) b := by
  simp only [Memory.natBytes, List.range_add, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  simp [Nat.div_div_eq_div_mul, Nat.pow_add]

/-- What `wordToBytes` needs of the state it runs from. This is proof-only evidence. -/
structure WordWriteOk {w : Nat} (alloc : Alloc) (st : Flat.State w) (size : Nat)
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
theorem wordToBytes_reaches {w : Nat} {ctx : Flat.Ctx w} {alloc after : Alloc}
    {size dst offset : Nat} {word : Flat.Operand} {code : Flat.Stmt}
    (lowered : wordToBytes size word dst offset alloc = .ok (code, after))
    {st : Flat.State w} (ok : WordWriteOk alloc st size word dst offset) :
    ∃ st', Reaches ctx code st st' ∧ OnlyFresh alloc { st with
      mem := st.mem.writeBytes ((st.frame.slots dst).toNat + offset)
        (Memory.natBytes (word.eval st.frame).toNat size) } st' := by
  obtain ⟨bits, dstLt, wordLt, small, fits, writable⟩ := ok
  subst bits
  simp only [wordToBytes, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
  obtain ⟨t, a₁, ⟨rfl, rfl⟩, rfl, rfl⟩ := lowered
  generalize hbase : (st.frame.slots dst).toNat + offset = base at fits writable ⊢
  generalize hx : (word.eval st.frame).toNat = x
  let P : List (Nat × Flat.Width) → Flat.State 64 → Prop := fun done st' => OnlyFresh alloc
    { st with mem := st.mem.writeBytes base (Memory.natBytes x (covered done)) } st'
  have step : ∀ done p rest mid, done ++ p :: rest = pieces size → P done mid →
      ∃ st', Reaches ctx (seqs [.bin alloc.nextSlot .shr word (.imm (8 * p.1)),
          .store p.2 (.slot dst) (offset + p.1) (.slot alloc.nextSlot)]) mid st' ∧
        P (done ++ [p]) st' := by
    rintro done ⟨o, width⟩ rest mid split fresh
    obtain ⟨at_, inside, grown⟩ := pieces_at split
    dsimp only at at_ inside grown ⊢
    have widthPos := Width.bytes_pos width
    have wordSame : word.eval mid.frame = word.eval st.frame := by
      cases word with
      | slot n => simpa [Flat.Operand.eval] using fresh.slots n (wordLt n rfl)
      | imm _ => rfl
    let frame' := mid.frame.set alloc.nextSlot
      (Flat.BinOp.eval .shr (word.eval mid.frame) (BitVec.ofNat 64 (8 * o)))
    have dstSame : frame'.slots dst = st.frame.slots dst := by
      simpa [frame', Nat.ne_of_lt dstLt] using fresh.slots dst dstLt
    have stored := Reaches.store (ctx := ctx) (width := width) (base := .slot dst)
      (offset := offset + o) (src := .slot alloc.nextSlot) (addr := base + o)
      (st := { mid with frame := frame' })
      (by rw [← hbase, Nat.add_assoc]
          exact effectiveAddr_ofNat (by omega) (by simp [Flat.Operand.eval, dstSame]))
      (by simpa [fresh.mem] using writable_within writable (start := o) (by omega))
    refine ⟨_, Reaches.seqs_cons (Reaches.bin _ _ _ _ _) stored,
      ⟨fun n lt => ?_, fresh.dataAddr, ?_, fresh.world, fresh.cost⟩⟩
    · simpa [frame', Nat.ne_of_lt lt] using fresh.slots n lt
    · -- the piece's bytes are the next bytes of the number
      have shifted : (Flat.BinOp.eval .shr (word.eval st.frame) (BitVec.ofNat 64 (8 * o))).toNat =
          x / 256 ^ o := by
        simp only [Flat.BinOp.eval, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, hx,
          Nat.shiftRight_eq_div_pow]
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.pow_mul]
      have append := writeBytes_append st.mem base (Memory.natBytes x o)
        (Memory.natBytes (x / 256 ^ o) width.bytes)
      simp only [Memory.natBytes_length] at append
      simp only [fresh.mem, Memory.writeNat, Operand.eval_slot, frame', Frame.set_slots,
        ↓reduceIte, wordSame, shifted, grown, ← at_, append, ← natBytes_add]
  obtain ⟨st', run, done⟩ := Reaches.flatMap (ctx := ctx) _ (pieces size) P step
    (st := st) (by simpa [P, covered, Memory.natBytes, writeBytes_nil] using OnlyFresh.refl _ _)
  exact ⟨st', run, by simpa [P, covered_pieces] using done⟩

end Millipede.Lower.Sim
