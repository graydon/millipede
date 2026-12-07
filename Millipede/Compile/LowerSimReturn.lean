module

public import Millipede.Compile.LowerSimBytes

/-!
# Writing storage no cell occupies, and the pieces of `return`

`Inv.writeApart` shows that writing bytes that share none with a cell, and that the run may
change, keeps `Inv`, which is how writing fresh storage or the hidden result buffer keeps it. The
file also holds what `ret_sim` in `Compile/LowerSim.lean` needs of the lowering of `return`: the
result class of a type, `ofTy_ok`, the result words of a scalar and of bytes read from memory, and
the type `atomSrc` gives an atom, `atomSrc_typed`.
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
  · rwa [frame]
  · simpa only [SliceHolds, frame] using h
  · next addr place =>
    obtain ⟨bytes, enc, read⟩ := h
    refine ⟨bytes, enc, Eq.trans ?_ read⟩
    simp only [Memory.readBytes]
    refine List.map_congr_left fun i hi => ?_
    have := Ty.encodeIn_length width homeOf cell.ty v bytes enc
    exact mem ⟨addr, cell.ty.size width, cell.writable⟩ (by simp [Cell.span, place]) (addr + i)
      (by simp_all [Span.contains])

/-- A byte that a write changes lies in the bytes written. -/
theorem writeBytes_changed {mem : Memory} {addr : Nat} {data : List UInt8} {a : Nat}
    (ne : (mem.writeBytes addr data).bytes a ≠ mem.bytes a) : addr ≤ a ∧ a < addr + data.length := by
  simp only [Memory.writeBytes] at ne; split at ne <;> simp_all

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
  · refine (inv.cells.2 i cell v hc hv).congrMem rfl fun s hs a ha =>
      Classical.byContradiction fun ne => ?_
    have := writeBytes_changed ne
    have := apart cell (List.mem_of_getElem? hc) s hs
    simp only [Span.disjoint, Span.contains, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
      Bool.and_eq_true] at this ha
    omega
  · intro a notFree notSpans
    by_cases same : (fst.mem.writeBytes addr data).bytes a = fst.mem.bytes a
    · rw [same]; exact inv.untouched a notFree notSpans
    · obtain ⟨lo, hi⟩ := writeBytes_changed same
      rcases may a lo hi with free | ⟨span, mem, exclusive, contains⟩
      · rw [free] at notFree; cases notFree
      · exact absurd (notSpans span mem exclusive) (by simp [contains])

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
  split at h; · cases h
  next noRef =>
  refine ⟨by simpa using noRef, ?_⟩
  split at h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · dsimp only at h
    repeat' split at h
    all_goals (cases h; simp; omega)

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

/-- The type `atomSrc` gives an atom is the type the checker gives it. -/
theorem atomSrc_typed {scope : Scope} {ctx : Check.Ctx} (agrees : Agrees scope ctx) {a : Atom}
    {t : Ty} (typed : Check.atomTy ctx a = .ok t) {alloc mid : Alloc} {code : Flat.Stmt}
    {src : Src} {ty : Ty} (lowered : atomSrc scope a alloc = .ok ((code, src, ty), mid)) :
    ty = t := by
  cases a with
  | unit | lit =>
    simp only [atomSrc, Check.atomTy, M.pure_ok, Prod.mk.injEq] at lowered typed
    (try split at typed) <;> simp_all
  | var idx =>
    have same := congrArg (·[idx]?) agrees.vars
    simp only [Check.atomTy, Check.Ctx.var, bind, Except.bind, pure, Except.pure] at typed
    simp only [atomSrc, varSrc] at lowered
    cases hc : ctx.vars[idx]? <;> cases hv : scope.vars[idx]? <;>
      simp only [hc, hv, List.getElem?_map, Option.map_some, Option.map_none, reduceCtorEq,
        Option.some.injEq, Except.ok.injEq] at typed same lowered
    rename_i v
    cases hh : v.home <;> cases hty : v.ty <;>
      simp only [hh, hty, M.bind_ok, M.pure_ok, freshSlot_ok, Prod.mk.injEq] at lowered <;> grind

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

/-- `bytesToWord` into the first free slot leaves there the number of the bytes it reads,
changes no slot allocated before, and takes one more fresh slot. -/
theorem bytesToWord_fresh {w : Nat} {ctx : Flat.Ctx w} {mid after : Alloc} {size src off : Nat}
    {code : Flat.Stmt} {fst : Flat.State w} (lowered : bytesToWord size src off mid.nextSlot
      { mid with nextSlot := mid.nextSlot + 1 } = .ok (code, after))
    (ok : WordReadOk { mid with nextSlot := mid.nextSlot + 1 } fst size src off mid.nextSlot) :
    ∃ fst', Reaches ctx code fst fst' ∧ OnlyFresh mid fst fst' ∧
      after.nextSlot = mid.nextSlot + 2 ∧ fst'.frame.slots mid.nextSlot = BitVec.ofNat w
        (Layout.bytesToNat (fst.mem.readBytes ((fst.frame.slots src).toNat + off) size)) := by
  obtain ⟨fst', reach, fresh⟩ := bytesToWord_reaches lowered ok
  refine ⟨fst', reach, (OnlyFresh.set (Nat.le_refl _) _).trans (fresh.mono (by simp)), ?_,
    by simpa using fresh.slots mid.nextSlot (by simp)⟩
  simp only [bytesToWord, M.bind_ok, freshSlot_ok, M.pure_ok] at lowered
  obtain ⟨_, _, ⟨rfl, rfl⟩, -, rfl⟩ := lowered
  rfl

/-- The number of at most eight bytes is below `2 ^ 64`. -/
theorem bytesToNat_readBytes_lt (mem : Memory) (a : Nat) {n : Nat} (le : n ≤ 8) :
    Layout.bytesToNat (mem.readBytes a n) < 2 ^ 64 := by
  have := bytesToNat_lt (mem.readBytes a n)
  have : (256 : Nat) ^ n ≤ 2 ^ 64 := by
    rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simp only [readBytes_length] at *; omega

/-- Results that represent a value are as many as the result class's words. -/
theorem resultRepresents_length {width : Width} {cls : ResultClass} {ty : Ty} {v : Val}
    {words results : List Nat} {mem : Memory}
    (h : resultRepresents width cls ty v words results mem = true) :
    results.length = cls.wordCount := by
  unfold resultRepresents at h
  split at h <;> (try split at h) <;> simp_all [ResultClass.wordCount, resultWords]

end Millipede.Lower.Sim
