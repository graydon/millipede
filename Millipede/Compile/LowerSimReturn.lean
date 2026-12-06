module

public import Millipede.Compile.LowerSimBytes

/-!
# The simulation of `return`

`ret_sim` proves that `return` simulates: its code finds the returned atom, and `emitReturn` turns
the atom's value into result words, which are the words `Lower.resultRepresents` asks for. A value
of a type of no bytes returns no word. A scalar in a slot or a literal is its own word, which is
already zero above the value's bytes because a cell holds its number. A value of at most two words
in the data block is read into words by `bytesToWord`, which `bytesToWord_reaches` shows leaves
the little-endian number of the bytes, so the bits above a narrow value are zero. A wider value is
copied into the hidden result buffer by `copyBytes`, and `Inv.writeHidden` shows that writing that
buffer keeps `Inv`, because it lies apart from every cell and inside the spans the caller passed.

`atomSrc_holds` says what the code that finds an atom leaves, `SrcHolds`, and `emitReturn_ends`
says what `emitReturn` does from there.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## Writing the hidden result buffer -/

/-- A cell holds a value in a state whose frame is the same and whose memory agrees with it on
the cell's bytes. -/
theorem Holds.congrMem {width : Width} {homeOf : Path → Option PathHome}
    {fst fst' : Flat.State width.bits} {cell : Cell} {v : Val} (h : Holds width homeOf fst cell v)
    (frame : fst'.frame = fst.frame)
    (mem : ∀ s, cell.span width = some s → ∀ a, s.contains a = true →
      fst'.mem.bytes a = fst.mem.bytes a) :
    Holds width homeOf fst' cell v := by
  unfold Holds at h ⊢
  split at h
  · exact h
  · next n place => rw [frame]; exact h
  · next n place => simpa only [SliceHolds, frame] using h
  · next addr place =>
    obtain ⟨bytes, enc, read⟩ := h
    refine ⟨bytes, enc, ?_⟩
    have len := Ty.encodeIn_length width homeOf cell.ty v bytes enc
    have same : fst'.mem.readBytes addr bytes.length = fst.mem.readBytes addr bytes.length := by
      simp only [Memory.readBytes]
      apply List.map_congr_left
      intro i inRange
      simp only [List.mem_range] at inRange
      exact mem ⟨addr, cell.ty.size width, cell.writable⟩ (by simp [Cell.span, place])
        (addr + i) (by simp [Span.contains]; omega)
    rw [same, read]

/-- A byte that a write changes lies in the bytes written. -/
theorem writeBytes_changed {mem : Memory} {addr : Nat} {data : List UInt8} {a : Nat}
    (ne : (mem.writeBytes addr data).bytes a ≠ mem.bytes a) : addr ≤ a ∧ a < addr + data.length := by
  simp only [Memory.writeBytes] at ne
  split at ne
  · assumption
  · exact absurd rfl ne

/-! ## Writing storage no cell occupies -/

/-- Writing bytes that share none with a cell and that the run may change keeps `Inv`. -/
theorem Inv.writeApart {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {addr : Nat} {data : List UInt8}
    (apart : ∀ c ∈ cellsOf run scope, ∀ s, c.span width = some s →
      s.disjoint ⟨addr, data.length, true⟩ = true)
    (may : ∀ a, addr ≤ a → a < addr + data.length → run.mayWrite a) :
    Inv run scope alloc st { fst with mem := fst.mem.writeBytes addr data } := by
  refine { inv with cells := ⟨inv.cells.1, fun i cell v hc hv => ?_⟩, untouched := ?_ }
  · refine (inv.cells.2 i cell v hc hv).congrMem rfl fun s hs a ha => ?_
    have disjoint := apart cell (List.mem_of_getElem? hc) s hs
    apply Classical.byContradiction
    intro ne
    have := writeBytes_changed ne
    simp only [Span.disjoint, Span.contains, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      Bool.and_eq_true] at disjoint ha
    omega
  · intro a notFree notSpans
    by_cases same : (fst.mem.writeBytes addr data).bytes a = fst.mem.bytes a
    · rw [same]; exact inv.untouched a notFree notSpans
    · obtain ⟨lo, hi⟩ := writeBytes_changed same
      rcases may a lo hi with free | ⟨span, mem, exclusive, contains⟩
      · rw [free] at notFree; cases notFree
      · exact absurd (notSpans span mem exclusive) (by simp [contains])

/-- Writing the hidden result buffer keeps `Inv`: the buffer shares no byte with a cell and lies
in the exclusive spans the caller passed. -/
theorem Inv.writeHidden {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {bytes : Nat} (hidden : scope.result = .hidden bytes) {data : List UInt8}
    (len : data.length = bytes) :
    Inv run scope alloc st { fst with mem := fst.mem.writeBytes run.hidden data } := by
  obtain ⟨-, -, inside, apart⟩ := inv.hiddenBuf bytes hidden
  subst len
  exact inv.writeApart (fun c hc s hs => apart c hc s hs) fun a lo hi => .inr (inside a lo hi).2

/-! ## Result classes and words -/

/-- What the result class of a type says of the type: it holds no reference, and the class is
no word for a type of no bytes, one word for at most a word's bytes, two words for at most two
words' bytes, and the hidden pointer otherwise. -/
theorem ofTy_ok {width : Width} {ty : Ty} {cls : ResultClass}
    (h : ResultClass.ofTy width ty = .ok cls) :
    Ty.holdsRef ty = false ∧
      (cls = .none ∧ ty.size width = 0 ∨
       cls = .words 1 (ty.size width) ∧ 0 < ty.size width ∧ ty.size width ≤ width.bytes ∨
       cls = .words 2 (ty.size width) ∧ width.bytes < ty.size width ∧
         ty.size width ≤ 2 * width.bytes ∨
       cls = .hidden (ty.size width) ∧ 2 * width.bytes < ty.size width) := by
  unfold ResultClass.ofTy at h
  revert h
  split
  · intro h; cases h
  · next noRef =>
    intro h
    refine ⟨by simpa using noRef, ?_⟩
    revert h
    split
    · intro h; cases h; exact .inl ⟨rfl, rfl⟩
    · intro h
      by_cases zero : ty.size width = 0
      · simp only [zero, ↓reduceIte, Except.ok.injEq] at h; subst h; exact .inl ⟨rfl, zero⟩
      by_cases one : ty.size width ≤ width.bytes
      · simp only [zero, one, ↓reduceIte, Except.ok.injEq] at h; subst h
        exact .inr (.inl ⟨rfl, by omega, one⟩)
      by_cases two : ty.size width ≤ 2 * width.bytes
      · simp only [zero, one, two, ↓reduceIte, Except.ok.injEq] at h; subst h
        exact .inr (.inr (.inl ⟨rfl, by omega, two⟩))
      · simp only [zero, one, two, ↓reduceIte, Except.ok.injEq] at h; subst h
        exact .inr (.inr (.inr ⟨rfl, by omega⟩))

/-- The checker gives the atom of a `return` the function's result type. -/
theorem typed_ret {ctx : Check.Ctx} {a : Atom} {ty : Option Ty}
    (h : Check.typeOf ctx (.ret a) = .ok ty) : Check.atomTy ctx a = .ok ctx.result := by
  simp only [Check.typeOf, Check.expectAtom, except_bind_ok] at h
  obtain ⟨u, ⟨t, typed, same⟩, -⟩ := h
  revert same
  cases hb : (t == ctx.result)
  · simp [throw, throwThe, MonadExceptOf.throw]
  · intro _; rw [typed, eq_of_beq hb]

/-- The single result word of a scalar is its number. -/
theorem resultWords_scalar {width : Width} {s : Scalar} {n : Nat} (small : s.bytes width ≤ 8)
    (fits : n < s.size width) :
    resultWords (Memory.natBytes n (s.bytes width)) 1 = [n] := by
  have lt := Nat.lt_of_lt_of_le fits (Layout.scalar_size_le width s)
  simp only [resultWords, List.range_one, List.map_cons, List.map_nil, Nat.mul_zero,
    Layout.window, List.drop_zero, List.cons.injEq, and_true]
  rw [List.take_of_length_le (by simp; omega), Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt lt]

/-- The result words of the bytes of at most two words read from memory are the numbers of their
first eight bytes and of the rest. -/
theorem resultWords_read (mem : Memory) (addr size : Nat) :
    resultWords (mem.readBytes addr size) 1 =
        [Layout.bytesToNat (mem.readBytes addr (min size 8))] ∧
      resultWords (mem.readBytes addr size) 2 =
        [Layout.bytesToNat (mem.readBytes addr (min size 8)),
          Layout.bytesToNat (mem.readBytes (addr + 8) (min (size - 8) 8))] := by
  have window : ∀ k, Layout.window (mem.readBytes addr size) (8 * k) 8 =
      mem.readBytes (addr + 8 * k) (min (size - 8 * k) 8) := by
    intro k
    apply List.ext_getElem
    · simp [Layout.window, Memory.readBytes, Nat.min_comm]
    · intro i h₁ h₂
      simp [Layout.window, Memory.readBytes, Nat.add_assoc]
  refine ⟨?_, ?_⟩ <;> simp [resultWords, List.range_succ, window]

/-! ## Finding the returned atom -/

/-- Where the code that finds an atom of the function's result type leaves its value `v` in the
state `fst`, for `emitReturn` lowered from `alloc`: `()` nowhere, a scalar's number in an operand,
or the value's bytes in a cell of the data block whose address is in a slot allocated before
`alloc` that is not the hidden pointer's. This is proof-only evidence. -/
def SrcHolds {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (fst : Flat.State width.bits) (v : Val) : Src → Prop
  | .none => scope.resultTy = .unit ∧ v = .unit
  | .word op => ∃ s n, scope.resultTy = .scalar s ∧ v = .scalar s n ∧ n < s.size width ∧
      op.eval fst.frame = BitVec.ofNat width.bits n
  | .mem a o => o = 0 ∧ a < alloc.nextSlot ∧ a ∉ hiddenSlots scope ∧ ∃ addr writable,
      fst.frame.slots a = BitVec.ofNat width.bits addr ∧
      (⟨scope.resultTy, .mem addr, writable⟩ : Cell) ∈ cellsOf run scope ∧
      Holds width (homeIn run scope) fst ⟨scope.resultTy, .mem addr, writable⟩ v
  | .pair _ => False

/-- What the atom of a `return` comes with: the states are related, the checker gave the atom
the function's result type, and that type holds no reference. This is proof-only evidence. -/
structure AtomReady {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (st : Core.State) (fst : Flat.State width.bits) (a : Atom) : Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst
  /-- the checker's context describes the scope -/
  agrees : ∃ ctx, Agrees scope ctx ∧ Check.atomTy ctx a = .ok scope.resultTy
  /-- the result type holds no reference -/
  noRef : Ty.holdsRef scope.resultTy = false

/-- The code that finds an atom of the result type changes only temporaries and leaves the atom's
value where `SrcHolds` says. A literal is an immediate, a variable in a slot is its slot, and a
variable in the data block is its cell, whose address the code puts in a fresh slot. -/
theorem atomSrc_holds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} {a : Atom} (ready : AtomReady run scope alloc st fst a)
    {code : Flat.Stmt} {src : Src} {ty : Ty} {mid : Alloc}
    (lowered : atomSrc scope a alloc = .ok ((code, src, ty), mid)) {v : Val}
    (value : a.eval width st.cells = some v) :
    ∃ fst', Reaches run.flat code fst fst' ∧ OnlyFresh alloc fst fst' ∧
      SrcHolds run scope mid fst' v src := by
  obtain ⟨inv, ⟨ctx, agrees, typed⟩, noRef⟩ := ready
  cases a with
  | unit =>
    simp only [atomSrc, M.pure_ok, Prod.mk.injEq] at lowered
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := lowered
    simp only [Check.atomTy, Except.ok.injEq] at typed
    simp only [Atom.eval, Option.some.injEq] at value
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, typed.symm, value.symm⟩
  | lit s n =>
    simp only [atomSrc, M.pure_ok, Prod.mk.injEq] at lowered
    obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := lowered
    simp only [Check.atomTy] at typed
    split at typed
    · simp only [Except.ok.injEq] at typed
      simp only [Atom.eval] at value
      split at value
      · next fits =>
        simp only [Option.some.injEq] at value
        exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, s, n, typed.symm, value.symm, fits, rfl⟩
      · simp at value
    · cases typed
  | var idx =>
    simp only [Atom.eval] at value
    cases hv : scope.vars[idx]? with
    | none =>
      simp [atomSrc, varSrc, hv, refuse, throw, throwThe, MonadExceptOf.throw, StateT.lift,
        Functor.map, Except.map] at lowered
    | some var =>
    -- the variable has the result type and its cell holds its value
    have varTy : var.ty = scope.resultTy := by
      cases hc : ctx.vars[idx]? with
      | none => simp [Check.atomTy, Check.Ctx.var, hc, bind, Except.bind] at typed
      | some cvar =>
        simp only [Check.atomTy, Check.Ctx.var, hc, bind, Except.bind, pure, Except.pure,
          Except.ok.injEq] at typed
        have := congrArg (·[idx]?) agrees.vars
        simp only [List.getElem?_map, hc, hv, Option.map_some, Option.some.injEq] at this
        rw [← this, typed]
    have cell : (cellsOf run scope)[idx]? = some (varCell run.dataAddr var) := by
      simp only [cellsOf]
      rw [List.getElem?_append_left (by simp [(List.getElem?_eq_some_iff.1 hv).1]),
        List.getElem?_map, hv]
      rfl
    have holds := inv.cells.2 idx _ _ cell value
    simp only [atomSrc, varSrc, hv] at lowered
    cases home : var.home with
    | none =>
      simp only [home, M.pure_ok, Prod.mk.injEq] at lowered
      obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := lowered
      simp only [varCell, home, Holds] at holds
      exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, varTy ▸ holds.1, holds.2⟩
    | slot m =>
      cases hty : var.ty with
      | slice e el =>
        rw [hty] at varTy
        rw [← varTy] at noRef
        simp [Ty.holdsRef] at noRef
      | scalar s =>
        simp only [home, hty, M.pure_ok, Prod.mk.injEq] at lowered
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := lowered
        simp only [varCell, home, hty, Holds] at holds
        obtain ⟨admits, w, hw, slotEq⟩ := holds
        cases v with
        | scalar s' n =>
          simp only [wordOf, Option.some.injEq] at hw
          subst hw
          simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at admits
          obtain ⟨rfl, fits⟩ := admits
          exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, s, n, hty ▸ varTy.symm, rfl, fits,
            by simp [Flat.Operand.eval, slotEq]⟩
        | _ => simp [wordOf] at hw
      | ref e target =>
        rw [hty] at varTy
        rw [← varTy] at noRef
        simp [Ty.holdsRef] at noRef
      | _ =>
        simp only [home, hty, M.pure_ok, Prod.mk.injEq] at lowered
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := lowered
        simp only [varCell, home, hty, Holds] at holds
        obtain ⟨-, w, hw, -⟩ := holds
        cases v <;> simp [wordOf] at hw
    | frame off =>
      -- the cell's address goes to a fresh slot
      simp only [home, M.bind_ok, M.pure_ok, freshSlot_ok, Prod.mk.injEq] at lowered
      obtain ⟨t, a₁, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, rfl⟩ := lowered
      have vc : varCell run.dataAddr var =
          ⟨scope.resultTy, .mem (run.dataAddr + off), var.writable⟩ := by
        unfold varCell; rw [home, varTy]
      rw [vc] at holds cell
      refine ⟨_, Reaches.frameAddr fst alloc.nextSlot off, OnlyFresh.set (Nat.le_refl _) _, rfl,
        by simp, fun mem => ?_, run.dataAddr + off, var.writable, by simp [inv.dataAddr],
        List.mem_of_getElem? cell, holds.congr (by simp [Cell.slots]) rfl⟩
      exact Nat.lt_irrefl _ (inv.allocated.hidden _ mem)

/-! ## Returning -/

theorem Ends.ret {w : Nat} {ctx : Flat.Ctx w} (st : Flat.State w) (ops : List Flat.Operand) :
    Ends ctx (.ret ops) st (.ret (ops.map (·.eval st.frame)) st) := ⟨by simp, 1, rfl⟩

theorem OnlyFresh.mono {w : Nat} {a b : Alloc} {fst fst' : Flat.State w} (h : OnlyFresh b fst fst')
    (le : a.nextSlot ≤ b.nextSlot) : OnlyFresh a fst fst' :=
  ⟨fun n lt => h.slots n (Nat.lt_of_lt_of_le lt le), h.dataAddr, h.mem, h.world, h.cost⟩

theorem readBytes_writeBytes_self (mem : Memory) (addr : Nat) (data : List UInt8) :
    (mem.writeBytes addr data).readBytes addr data.length = data := by
  apply List.ext_getElem
  · simp [Memory.readBytes]
  · intro i h₁ h₂
    simp [Memory.readBytes, Memory.writeBytes, List.getD_eq_getElem?_getD, h₂]

/-- `bytesToWord` takes one fresh slot. -/
theorem bytesToWord_after {size src offset dst : Nat} {alloc after : Alloc} {code : Flat.Stmt}
    (h : bytesToWord size src offset dst alloc = .ok (code, after)) :
    after.nextSlot = alloc.nextSlot + 1 := by
  simp only [bytesToWord, M.bind_ok, freshSlot_ok, M.pure_ok] at h
  obtain ⟨_, _, ⟨rfl, rfl⟩, -, rfl⟩ := h
  rfl

/-- What `emitReturn` needs: the states are related, the returned value is where `SrcHolds`
says, the scope's result class is its result type's, and `emitReturn` is lowered after the term
began. This is proof-only evidence. -/
structure ReturnReady {width : Width} (run : Run width) (scope : Scope) (alloc mid : Alloc)
    (st : Core.State) (fst : Flat.State width.bits) (src : Src) (v : Val) : Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst
  /-- the value is where the source says -/
  holds : SrcHolds run scope mid fst v src
  /-- the scope's result class is its result type's -/
  cls : ResultClass.ofTy scope.width scope.resultTy = .ok scope.result
  /-- `emitReturn` is lowered after the term began -/
  below : alloc.nextSlot ≤ mid.nextSlot

/-- A cell of the data block that holds a value of a type without references holds its encoding,
which takes the type's size and lies below `2 ^ bits` and is readable. -/
theorem SrcHolds.bytes {width : Width} {run : Run width} {scope : Scope} {fst : Flat.State width.bits}
    {st : Core.State} {alloc : Alloc} (inv : Inv run scope alloc st fst) {addr : Nat} {v : Val}
    {writable : Bool} (noRef : Ty.holdsRef scope.resultTy = false)
    (mem : (⟨scope.resultTy, .mem addr, writable⟩ : Cell) ∈ cellsOf run scope)
    (holds : Holds width (homeIn run scope) fst ⟨scope.resultTy, .mem addr, writable⟩ v) :
    scope.resultTy.encode width v = some (fst.mem.readBytes addr (scope.resultTy.size width)) ∧
      addr + scope.resultTy.size width ≤ 2 ^ width.bits ∧
      fst.mem.readable addr (scope.resultTy.size width) = true := by
  obtain ⟨bytes, enc, read⟩ := holds
  have len := Ty.encodeIn_length width _ _ v bytes enc
  rw [Ty.encodeIn_eq width _ _ noRef] at enc
  have spans := inv.spans _ mem ⟨addr, scope.resultTy.size width, writable⟩ rfl
  exact ⟨by rw [enc, ← len, read], spans.1, spans.2.1⟩

/-- `emitReturn` returns words that represent the value, and keeps `Inv`. A value of no bytes
returns no word; a scalar in an operand is its own word; the bytes of a value of one or two words
are read into words by `bytesToWord`; and a wider value is copied into the hidden buffer, whose
address is returned. -/
theorem emitReturn_ends {width : Width} {run : Run width} {scope : Scope} {alloc mid after : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} {src : Src} {v : Val} {code : Flat.Stmt}
    (ready : ReturnReady run scope alloc mid st fst src v)
    (lowered : emitReturn scope src mid = .ok (code, after)) :
    ∃ vals fst', Ends run.flat code fst (.ret vals fst') ∧ Returns run scope v vals fst'.mem ∧
      Inv run scope alloc st fst' := by
  obtain ⟨inv, holds, cls, below⟩ := ready
  have bits := inv.runOk.bits
  have bytes8 : width.bytes = 8 := by simp [Width.bytes, bits]
  rw [inv.scopeWidth] at cls
  obtain ⟨noRef, shape⟩ := ofTy_ok cls
  rw [bytes8] at shape
  -- the source is never a pair, since the result type holds no slice
  cases src with
  | pair n => exact absurd holds id
  | none =>
    obtain ⟨unitTy, rfl⟩ := holds
    have : scope.result = .none := by
      rcases shape with ⟨h, -⟩ | ⟨-, pos, -⟩ | ⟨-, pos, -⟩ | ⟨-, pos⟩
      · exact h
      all_goals (rw [unitTy] at pos; simp [Ty.size, Ty.shape] at pos)
    simp only [emitReturn, this, M.pure_ok] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    exact ⟨[], fst, Ends.ret fst [], by simp [Returns, resultRepresents, this, unitTy, Ty.encode],
      inv⟩
  | word op =>
    obtain ⟨s, n, sTy, rfl, fits, opWord⟩ := holds
    have small := Layout.scalar_size_le width s
    have sBytes : s.bytes width ≤ 8 := by cases s <;> simp [Scalar.bytes, bytes8]
    have sPos : 0 < s.bytes width := by cases s <;> simp [Scalar.bytes, bytes8]
    have size : scope.resultTy.size width = s.bytes width := by rw [sTy]; rfl
    have one : scope.result = .words 1 (s.bytes width) := by
      rcases shape with ⟨-, zero⟩ | ⟨h, -⟩ | ⟨-, big, -⟩ | ⟨-, big⟩ <;> rw [size] at * <;> first
        | exact h | omega
    simp only [emitReturn, one, M.pure_ok] at lowered
    obtain ⟨rfl, rfl⟩ := lowered
    refine ⟨_, fst, Ends.ret fst [op], ?_, inv⟩
    have nLt : n < 2 ^ width.bits := by
      rw [bits]; have : 256 ^ s.bytes width ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) sBytes
      simp at this; omega
    simp only [Returns, resultRepresents, one, sTy, Ty.encode, fits, and_true, ↓reduceIte,
      List.map_cons, List.map_nil, opWord, BitVec.toNat_ofNat, Nat.mod_eq_of_lt nLt,
      resultWords_scalar (width := width) sBytes fits, beq_self_eq_true]
  | mem t o =>
    obtain ⟨rfl, tBelow, tVisible, addr, writable, tWord, cellMem, cellHolds⟩ := holds
    obtain ⟨enc, fitsAddr, readable⟩ := SrcHolds.bytes inv noRef cellMem cellHolds
    rw [bits] at fitsAddr
    have tAddr : ∀ size, 0 < size → addr + size ≤ 2 ^ 64 → (fst.frame.slots t).toNat = addr :=
      fun size pos fits => by rw [tWord, BitVec.toNat_ofNat, bits, Nat.mod_eq_of_lt (by omega)]
    have tBelow' : alloc.nextSlot ≤ mid.nextSlot := below
    rcases shape with ⟨none, zero⟩ | ⟨one, pos, le⟩ | ⟨two, gt, le⟩ | ⟨hidden, gt⟩
    · -- a value of no bytes returns no word
      simp only [emitReturn, none, M.pure_ok] at lowered
      obtain ⟨rfl, rfl⟩ := lowered
      refine ⟨[], fst, Ends.ret fst [], ?_, inv⟩
      simp [Returns, resultRepresents, none, enc, zero, Memory.readBytes]
    · -- a value of one word is read into one slot
      simp only [emitReturn, one, M.bind_ok, freshSlot_ok, ↓reduceIte, M.pure_ok] at lowered
      obtain ⟨r1, a₁, ⟨rfl, rfl⟩, first, a₂, firstOk, rfl, rfl⟩ := lowered
      obtain ⟨fst₂, reach, fresh⟩ := bytesToWord_reaches (ctx := run.flat) firstOk
        { bits, srcBelow := by simp; omega, dstBelow := by simp, apart := by omega,
          small := Nat.min_le_right _ _, fits := by rw [tAddr _ pos fitsAddr]; omega,
          readable := by
            rw [tAddr _ pos fitsAddr]; simpa using readable_within readable (start := 0)
              (len := min (scope.resultTy.size width) 8) (by omega) }
      have r1Word := fresh.slots mid.nextSlot (by simp)
      simp only [Frame.set_slots, ↓reduceIte] at r1Word
      refine ⟨_, fst₂, Ends.seq_normal reach (Ends.ret fst₂ _), ?_,
        ((OnlyFresh.set (alloc := alloc) (by omega) _).trans (fresh.mono (by simp; omega))).inv inv⟩
      have small := bytesToNat_lt (fst.mem.readBytes addr (min (scope.resultTy.size width) 8))
      have pow : (256 : Nat) ^ (min (scope.resultTy.size width) 8) ≤ 2 ^ 64 := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      simp only [readBytes_length] at small
      have lt64 : Layout.bytesToNat (fst.mem.readBytes addr (min (scope.resultTy.size width) 8)) <
          2 ^ 64 := by omega
      simp only [Returns, resultRepresents, one, enc, (resultWords_read _ _ _).1,
        List.map_cons, List.map_nil, Flat.Operand.eval, r1Word, tAddr _ pos fitsAddr, Nat.add_zero,
        BitVec.toNat_ofNat, bits, Nat.mod_eq_of_lt lt64, beq_self_eq_true]
    · -- a value of two words is read into two slots
      simp only [emitReturn, two, M.bind_ok, freshSlot_ok, show (2 : Nat) ≠ 1 by decide,
        ↓reduceIte, M.pure_ok] at lowered
      obtain ⟨r1, a₁, ⟨rfl, rfl⟩, first, a₂, firstOk, r2, a₃, ⟨rfl, rfl⟩, second, a₄, secondOk,
        rfl, rfl⟩ := lowered
      have a₂Slot := bytesToWord_after firstOk
      dsimp only at a₂Slot
      have pos : 0 < scope.resultTy.size width := by omega
      have minFirst : min (scope.resultTy.size width) 8 = 8 := by omega
      rw [minFirst] at firstOk
      obtain ⟨fst₂, reach₁, fresh₁⟩ := bytesToWord_reaches (ctx := run.flat) firstOk
        { bits, srcBelow := by simp; omega, dstBelow := by simp, apart := by omega,
          small := Nat.le_refl _, fits := by rw [tAddr _ pos fitsAddr]; omega,
          readable := by
            rw [tAddr _ pos fitsAddr]; simpa using readable_within readable (start := 0)
              (len := 8) (by omega) }
      have tSame : fst₂.frame.slots t = fst.frame.slots t := by
        have := fresh₁.slots t (by simp; omega)
        simpa [show t ≠ mid.nextSlot by omega] using this
      obtain ⟨fst₃, reach₂, fresh₂⟩ := bytesToWord_reaches (ctx := run.flat) secondOk
        { bits, srcBelow := by simp; omega, dstBelow := by simp, apart := by omega,
          small := by omega, fits := by rw [tSame, tAddr _ pos fitsAddr]; omega,
          readable := by
            rw [tSame, tAddr _ pos fitsAddr, fresh₁.mem]
            exact readable_within readable (by omega) }
      have r1Word := fresh₁.slots mid.nextSlot (by simp)
      simp only [Frame.set_slots, ↓reduceIte] at r1Word
      have r1Kept := fresh₂.slots mid.nextSlot (by simp; omega)
      simp only [Frame.set_slots, show mid.nextSlot ≠ a₂.nextSlot by omega, ite_false] at r1Kept
      have r2Word := fresh₂.slots a₂.nextSlot (by simp)
      simp only [Frame.set_slots, ↓reduceIte] at r2Word
      refine ⟨_, fst₃, Ends.seqs_cons reach₁ (Ends.seqs_cons reach₂ (Ends.ret fst₃ _)), ?_,
        ((OnlyFresh.set (alloc := alloc) (by omega) _).trans
          ((fresh₁.mono (by simp; omega)).trans
            ((OnlyFresh.set (alloc := alloc) (by omega) _).trans
              (fresh₂.mono (by simp; omega))))).inv inv⟩
      -- both words are the numbers of their bytes, below `2 ^ 64`
      have lt64 : ∀ a n, n ≤ 8 → Layout.bytesToNat (fst.mem.readBytes a n) < 2 ^ 64 := by
        intro a n le
        have small := bytesToNat_lt (fst.mem.readBytes a n)
        have pow : (256 : Nat) ^ n ≤ 2 ^ 64 := by
          rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        simp only [readBytes_length] at small
        omega
      have minSecond : min (scope.resultTy.size width - 8) 8 = scope.resultTy.size width - 8 := by
        omega
      simp only [Returns, resultRepresents, two, enc, fresh₁.mem,
        (resultWords_read _ _ _).2, minFirst, minSecond, List.map_cons, List.map_nil,
        Flat.Operand.eval, r1Kept, r1Word, r2Word, tSame, tAddr _ pos fitsAddr, Nat.add_zero,
        BitVec.toNat_ofNat, bits, Nat.mod_eq_of_lt (lt64 _ _ (Nat.le_refl 8)),
        Nat.mod_eq_of_lt (lt64 _ _ (by omega : scope.resultTy.size width - 8 ≤ 8)),
        beq_self_eq_true]
    · -- a wider value is copied into the hidden buffer, whose address is returned
      simp only [emitReturn, hidden, M.bind_ok, M.pure_ok, copy] at lowered
      obtain ⟨c, a₁, copied, rfl, rfl⟩ := lowered
      rw [inv.scopeWidth] at copied
      have pos : 0 < scope.resultTy.size width := by omega
      obtain ⟨hiddenFits, hiddenWritable, -, apart⟩ := inv.hiddenBuf _ hidden
      rw [bits] at hiddenFits
      have hiddenSlot : scope.hiddenSlot ∈ hiddenSlots scope := by simp [hiddenSlots, hidden]
      have hiddenWord := inv.hidden _ hiddenSlot
      have hiddenAt : (fst.frame.slots scope.hiddenSlot).toNat = run.hidden := by
        rw [hiddenWord, BitVec.toNat_ofNat, bits, Nat.mod_eq_of_lt (by omega)]
      have disjoint := apart _ cellMem ⟨addr, scope.resultTy.size width, writable⟩ rfl
      simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at disjoint
      obtain ⟨fst₂, reach, fresh⟩ := copyBytes_reaches (ctx := run.flat)
        (slots := ⟨t, 0, scope.hiddenSlot, 0⟩)
        (copy := ⟨addr, run.hidden, scope.resultTy.size width, fst.mem⟩) copied
        { bits, srcBelow := tBelow
          dstBelow := Nat.lt_of_lt_of_le (inv.allocated.hidden _ hiddenSlot) below
          ok := ⟨fitsAddr, hiddenFits, readable, hiddenWritable, by dsimp only; omega⟩
          mem := rfl, srcAt := by simp [tAddr _ pos fitsAddr]
          dstAt := by simp [hiddenAt] }
      have hiddenKept := fresh.slots scope.hiddenSlot
        (Nat.lt_of_lt_of_le (inv.allocated.hidden _ hiddenSlot) below)
      refine ⟨_, fst₂, Ends.seq_normal reach (Ends.ret fst₂ _), ?_,
        (fresh.mono below).inv (inv.writeHidden hidden (readBytes_length _ _ _))⟩
      have written := readBytes_writeBytes_self fst.mem run.hidden
        (fst.mem.readBytes addr (scope.resultTy.size width))
      rw [readBytes_length] at written
      simp only [Returns, resultRepresents, hidden, enc, fresh.mem, ByteCopy.after,
        List.map_cons, List.map_nil, Flat.Operand.eval, hiddenKept, hiddenWord,
        BitVec.toNat_ofNat, bits, Nat.mod_eq_of_lt (by omega : run.hidden < 2 ^ 64),
        readBytes_length, written, beq_self_eq_true, Bool.and_self]

/-! ## `return` -/

/-- How `lower` lowers `return`: the code that finds the atom, then `emitReturn`. -/
theorem lowered_ret {a : Atom} {low : Lowered}
    (h : lowerExp low.scope (.ret a) low.dest low.before = .ok (low.code, low.after)) :
    ∃ code src ty mid ret, atomSrc low.scope a low.before = .ok ((code, src, ty), mid) ∧
      emitReturn low.scope src mid = .ok (ret, low.after) ∧
      low.code = .seq (.tick 1) (.seq code ret) := by
  simp only [lowerExp, M.bind_ok, M.pure_ok] at h
  obtain ⟨⟨code, src, ty⟩, mid, srcOk, ret, after, retOk, eq, rfl⟩ := h
  exact ⟨code, src, ty, mid, ret, srcOk, retOk, eq.symm⟩

/-- `return` simulates: its code finds the atom and returns words that represent its value, with
`Inv` kept, so it finishes as Core's `return` does. -/
theorem ret_sim (width : Width) (a : Atom) : ExpSim width (.ret a) := by
  intro run low chk target st fst out before eval
  obtain ⟨code, src, ty, mid, ret, srcOk, retOk, lowCode⟩ := lowered_ret before.lowered
  simp only [Exp.eval, Option.map_eq_some_iff] at eval
  obtain ⟨v, value, rfl⟩ := eval
  rw [before.inv.runOk.coreWidth] at value
  have inv := before.inv.tick 1
  have cls := before.agrees.resultClass
  have noRef := (ofTy_ok (before.inv.scopeWidth ▸ cls)).1
  -- the atom's code, then `emitReturn`
  obtain ⟨fst₁, reach, fresh, holds⟩ := atomSrc_holds
    ⟨inv, ⟨chk.ctx, before.agrees, by rw [← before.agrees.result]; exact typed_ret before.typed⟩,
      noRef⟩ srcOk value
  obtain ⟨vals, fst₂, ends, returns, inv₂⟩ := emitReturn_ends
    ⟨fresh.inv inv, holds, cls, (grows_atomSrc _ _ _ _ _ srcOk).slots⟩ retOk
  obtain ⟨-, fuel, ran⟩ := Ends.seq_normal (Reaches.tick fst 1) (Ends.seq_normal reach ends)
  refine ⟨fuel, ?_⟩
  rw [lowCode, ran]
  exact ⟨v, rfl, returns, inv₂⟩

end Millipede.Lower.Sim
