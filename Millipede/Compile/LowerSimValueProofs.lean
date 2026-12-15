module

public import Millipede.Compile.LowerSimCopy
public import Millipede.Compile.LowerScalar

/-!
# Proofs of the simulation of values

A term that computes a value runs code that changes only temporaries, then code that stores
the value at the destination, which `Before.stores` follows.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

variable {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
  {fst : Flat.State width.bits} {v : Val} {s : Scalar} {a : Atom}

/-! ## A term that stores a value -/

/-- What a term that stores a value starts from, after its tick. Proof-only evidence. -/
structure TermStart {width : Width} (run : Run width) (scope : Scope) (alloc after : Alloc)
    (st : State) (fst : Flat.State width.bits) (ty : Ty) (dest : Dest) : Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst
  /-- the destination may receive the value -/
  dest : DestOk run scope alloc fst ty dest
  /-- the data block holds what the term allocates -/
  fits : after.dataMax ≤ run.dataBytes

/-- A term with a type starts, after its tick, as `TermStart` says. -/
theorem Before.start {low : Lowered} {chk : Checked} {e : Exp} {ty : Ty}
    (before : Before run low chk e st fst) (typed : chk.ty = some ty) :
    TermStart run low.scope low.before low.after st.tick { fst with cost := fst.cost + 1 } ty
      low.dest :=
  ⟨before.inv.tick, ((before.dest ty typed).keep (ty' := none) (fst' := { fst with cost := fst.cost + 1 })
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ (Alloc.Grows.refl _)).1, before.fits⟩

/-- A run that reaches a state from the state after a tick ends there from the state before it. -/
theorem finish_after_tick {ty : Option Ty} {dest : Dest} {fst fst' : Flat.State width.bits}
    {out : Core.Outcome} {rest : Flat.Stmt}
    (reach : Reaches run.flat rest { fst with cost := fst.cost + 1 } fst')
    (finish : Finish run scope alloc ty dest { fst with cost := fst.cost + 1 } out (.normal fst')) :
    ∃ fuel, Finish run scope alloc ty dest fst out
      (Flat.exec run.flat fuel (.seq (.tick 1) rest) fst) := by
  obtain ⟨fuel, ran⟩ := (Reaches.tick (ctx := run.flat) fst 1).seq reach
  exact ⟨fuel, by rw [ran]; exact finish.restart rfl rfl⟩

/-- A term whose code after its tick runs code that changes only temporaries, and then code that
stores its value, finishes normally with the value, as Core's term does. `store` gives the run
of the whole code after the tick, charged at most the term's word loops more than the state
`Stored` describes, and what it stores, from a destination ready for the value. -/
theorem Before.storesCharged {low : Lowered} {chk : Checked} {e : Exp}
    {fst fst₁ : Flat.State width.bits} {ty : Ty} {mid : Alloc} {rest : Flat.Stmt}
    (before : Before run low chk e st fst) (typed : chk.ty = some ty)
    (fresh : OnlyFresh low.before { fst with cost := fst.cost + 1 } fst₁)
    (grows : Alloc.Grows low.before mid ∧ Alloc.Grows mid low.after) (unit : ty = .unit → v = .unit)
    (store : StoreReady run low.scope mid st.tick fst₁ ty low.dest → ∃ fst₂ charged,
      charged ≤ low.after.work ∧
      Reaches run.flat rest { fst with cost := fst.cost + 1 } { fst₂ with cost := fst₂.cost + charged } ∧
      Stored (homeIn run low.scope) mid ty v fst₁ fst₂ low.dest) :
    ∃ fuel, Finish run low.scope low.before chk.ty low.dest fst (.value v st.tick)
      (Flat.exec run.flat fuel (.seq (.tick 1) rest) fst) := by
  have start := before.start typed
  have keep := start.dest.keep (fresh.keeps (ty := none)) grows.1
  have ready : StoreReady run low.scope mid st.tick fst₁ ty low.dest :=
    ⟨(fresh.inv start.inv).realloc (start.inv.allocated.grow grows.1), keep.1,
      Nat.le_trans grows.2.size start.fits⟩
  obtain ⟨fst₂, charged, le, reach, stored⟩ := store ready
  rw [typed]
  refine finish_after_tick reach (((stored_finish ready stored unit).after
    ⟨fresh.keeps, grows.1, start.inv.allocated, fun _ _ => keep.2⟩).charge ?_)
  -- the word loops are paid for by the term's step
  simpa [stored.cost, fresh.cost, State.tick, Outcome.value] using
    charge_le before.inv.cost (Nat.le_trans le before.workFits)

/-- `Before.storesCharged` for code that charges nothing after the tick. -/
theorem Before.stores {low : Lowered} {chk : Checked} {e : Exp} {fst fst₁ : Flat.State width.bits}
    {ty : Ty} {mid : Alloc} {rest : Flat.Stmt} (before : Before run low chk e st fst)
    (typed : chk.ty = some ty) (fresh : OnlyFresh low.before { fst with cost := fst.cost + 1 } fst₁)
    (grows : Alloc.Grows low.before mid ∧ Alloc.Grows mid low.after) (unit : ty = .unit → v = .unit)
    (store : StoreReady run low.scope mid st.tick fst₁ ty low.dest → ∃ fst₂, Reaches run.flat rest { fst with cost := fst.cost + 1 } fst₂ ∧ Stored (homeIn run low.scope) mid ty v fst₁ fst₂ low.dest) :
    ∃ fuel, Finish run low.scope low.before chk.ty low.dest fst (.value v st.tick)
      (Flat.exec run.flat fuel (.seq (.tick 1) rest) fst) :=
  before.storesCharged typed fresh grows unit fun ready =>
    let ⟨fst₂, reach, stored⟩ := store ready; ⟨fst₂, 0, Nat.zero_le _, reach, stored⟩

/-! ## Atoms -/

/-- A value of `Unit` that a source holds is `()`. -/
theorem SrcAt.unit {homeOf : Path → Option PathHome} {src : Src} (h : SrcAt homeOf fst .unit v src) :
    v = .unit := by
  cases src <;> cases v <;> simp_all [SrcAt, Ty.admits, Holds, Ty.encodeIn]

/-- An atom simulates: the code that finds it, then the copy to the destination. -/
theorem atom_sim (width : Width) (a : Atom) : ExpSim width (.atom a) := by
  intro run low chk st fst out before eval
  obtain ⟨⟨code, src, ty⟩, mid, srcOk, copyCode, after, copyOk, lowCode, rfl⟩ := by
    simpa only [lowerExp, M.bind_ok, M.pure_ok] using before.lowered
  obtain ⟨t, typed, chkTy⟩ := by
    simpa only [Check.typeOf, except_bind_ok, pure, Except.pure, Except.ok.injEq] using
      before.typed
  obtain rfl := atomSrc_typed before.agrees typed srcOk
  simp only [Exp.eval, Option.map_eq_some_iff] at eval
  obtain ⟨v, value, rfl⟩ := eval
  rw [before.inv.runOk.coreWidth] at value
  -- the atom's code, then the copy
  obtain ⟨fst₁, found⟩ := atomSrc_found (before.inv.tick) srcOk value
  rw [← lowCode]
  refine before.storesCharged chkTy.symm found.fresh ⟨grows_atomSrc _ _ _ _ _ srcOk,
    grows_copy _ _ _ _ _ _ _ copyOk⟩ (fun unit => (unit ▸ found.holds).unit) fun ready => ?_
  rw [before.inv.scopeWidth] at copyOk
  obtain ⟨fst₂, charged, le, reach, stored⟩ :=
    copy_stored (ctx := run.flat) (found.copyReady ready) copyOk
  exact ⟨fst₂, charged, by omega, found.reach.seq reach, stored⟩

/-- Every scalar is below `2 ^ 64` on a 64-bit target. -/
theorem Scalar.size_le_64 (bits : width.bits = 64) (s : Scalar) : s.size width ≤ 2 ^ 64 := by
  cases s <;> simp [Scalar.size, bits]

/-- A binary operation on numbers of its type gives a scalar of its result type. -/
theorem BinOp.apply_fits {op : Core.BinOp} {ty : Scalar} {x y : Nat}
    (h : op.apply width ty x y = some v) (hx : x < ty.size width) (hy : y < ty.size width) :
    v = .scalar (binResult op ty) (valNumber v) ∧ valNumber v < (binResult op ty).size width := by
  obtain ⟨k, pow⟩ : ∃ k, ty.size width = 2 ^ k := by
    cases ty <;> first
      | exact ⟨64, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨width.bits, rfl⟩
      | exact ⟨32, rfl⟩
  have pos : 0 < ty.size width := by omega
  -- a signed operation gives an `Int64` or `Int32` modulo its size, or a comparison's `Bool`
  by_cases signed : (ty.signed && op.isSigned) = true
  · have h' := h
    simp only [Core.BinOp.apply, signed, ↓reduceIte] at h
    rcases Scalar.signed_cases (Bool.and_eq_true _ _ ▸ signed).1 with rfl | rfl <;>
    cases op <;> simp only [Core.BinOp.applySigned, Scalar.result] at h <;> (try split at h) <;>
      (try simp only [reduceCtorEq] at h) <;> (try obtain rfl := Option.some.inj h) <;>
      simp only [binResult, valNumber, true_and, Scalar.ofInt, Scalar.size] <;>
      first | omega | (split <;> simp)
  rw [Core.BinOp.apply_of_nat (by simpa using signed)] at h
  cases op <;> simp only [Core.BinOp.applyNat, Scalar.result] at h <;> (try split at h) <;>
    (try simp only [reduceCtorEq] at h) <;> (try obtain rfl := Option.some.inj h) <;>
    simp only [binResult, valNumber, true_and]
  all_goals first
    | (split <;> simp [Scalar.size])
    | (simp only [Bool.and_eq_true, decide_eq_true_eq] at *; first | omega | exact ‹_ ∧ _›.2)
    | omega
    | exact Nat.mod_lt _ pos
    | (rw [pow] at hx hy ⊢; first
        | exact Nat.and_lt_two_pow _ hy
        | exact Nat.or_lt_two_pow hx hy
        | exact Nat.xor_lt_two_pow hx hy)
    | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    | exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
    | exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx
    | exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx hy)

/-- A cell that holds a scalar holds a number below its type's size. -/
theorem Holds.scalar_lt {homeOf : Path → Option PathHome} {cell : Cell} {n : Nat}
    (h : Holds width homeOf fst cell (.scalar s n)) : n < s.size width := by
  unfold Holds at h
  repeat' split at h
  all_goals cases hty : cell.ty <;> simp_all [Ty.admits, Ty.encodeIn, Ty.encode] <;> grind

/-- A cell of a scalar type that holds a scalar holds one of its type. -/
theorem Holds.scalar_ty {homeOf : Path → Option PathHome} {cell : Cell} {s s' : Scalar} {n : Nat}
    (h : Holds width homeOf fst cell (.scalar s' n)) (ty : cell.ty = .scalar s) : s' = s := by
  unfold Holds at h
  repeat' split at h
  all_goals simp_all [Ty.admits, Ty.encodeIn, Ty.encode]
  obtain ⟨_, ⟨⟨rfl, -⟩, -⟩, -⟩ := h; rfl

/-- An atom the checker gives a scalar type has a scalar of that type as its value. -/
theorem Inv.atom_scalar (inv : Inv run scope alloc st fst) {ctx : Check.Ctx}
    (agrees : Agrees scope ctx) {s s' : Scalar} {n : Nat}
    (typed : Check.atomTy ctx a = .ok (.scalar s))
    (value : a.eval width st.cells = some (.scalar s' n)) : s' = s := by
  cases a with
  | unit => simp [Atom.eval] at value
  | lit =>
    simp only [Check.atomTy, Atom.eval] at typed value
    split at typed <;> split at value <;> simp_all
  | var idx =>
    have same := congrArg (·[idx]?) agrees.vars
    simp only [Check.atomTy, Check.Ctx.var, bind, Except.bind, pure, Except.pure] at typed
    simp only [Atom.eval] at value
    cases hc : ctx.vars[idx]? <;> cases hv : scope.vars[idx]? <;>
      simp only [hc, hv, List.getElem?_map, Option.map_some, Option.map_none, reduceCtorEq,
        Option.some.injEq, Except.ok.injEq] at typed same
    rename_i c v
    exact (inv.cells.2 idx _ _ (cellsOf_var hv) value).scalar_ty (by
      unfold varCell; split <;> simp [← same, typed])

/-- An atom whose value is a scalar has a number below its type's size. -/
theorem Inv.atom_lt (inv : Inv run scope alloc st fst) {n : Nat}
    (value : a.eval width st.cells = some (.scalar s n)) : n < s.size width := by
  cases a with
  | unit | lit => simp only [Atom.eval] at value; (try split at value) <;> simp_all
  | var idx =>
    simp only [Atom.eval] at value
    have lt := (List.getElem?_eq_some_iff.1 value).1
    rw [inv.cells.1] at lt
    exact (inv.cells.2 idx _ _ (List.getElem?_eq_getElem lt) value).scalar_lt

/-- The slot `atomOperand` gives an atom was allocated before the lowering after it. -/
theorem atomOperand_below {alloc after : Alloc} (inv : Inv run scope alloc st fst)
    {code : Flat.Stmt} {k : Nat}
    (lowered : atomOperand scope a alloc = .ok ((code, .slot k), after)) : k < after.nextSlot := by
  simp only [atomOperand, M.bind_ok] at lowered
  obtain ⟨⟨srcCode, src, ty⟩, mid, srcOk, rest⟩ := lowered
  cases src with
  | word op =>
    simp only [M.pure_ok, Prod.mk.injEq] at rest
    obtain ⟨⟨-, rfl⟩, rfl⟩ := rest
    cases a with
    | unit | lit => simp [atomSrc, M.pure_ok] at srcOk
    | var idx =>
      cases hv : scope.vars[idx]? with
      | none => simp [atomSrc, varSrc, hv] at srcOk
      | some var =>
        have cell := List.mem_of_getElem? (cellsOf_var (run := run) hv)
        simp only [atomSrc, varSrc, hv] at srcOk
        cases home : var.home <;> cases hty : var.ty <;>
          simp only [home, hty, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq, reduceCtorEq,
            Src.word.injEq, Flat.Operand.slot.injEq, and_false, false_and, exists_false] at srcOk
        all_goals
          obtain ⟨⟨-, hk, -⟩, rfl⟩ := srcOk
          have := (inv.allocated.slots k (List.mem_flatMap.2 ⟨_, cell,
            by simp [varCell, home, hty, Cell.slots, hk]⟩)).1
          omega
  | mem t o =>
    simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at rest
    obtain ⟨_, a₁, ⟨rfl, rfl⟩, _, a₂, copyOk, ⟨-, ⟨⟩⟩, rfl⟩ := rest
    have := (grows_copy _ _ _ _ _ _ _ copyOk).slots
    simp at this; omega
  | _ => simp at rest

/-- The code of a binary operation on the operands' words puts the Core result's word in its
slot. -/
theorem binCode_reaches (bits : width.bits = 64) {ctx : Flat.Ctx width.bits}
    {st : Flat.State width.bits} {op : Core.BinOp} {ty : Scalar} {x y : Nat} {t : Nat}
    {a b : Flat.Operand} (ha : a.eval st.frame = BitVec.ofNat width.bits (ty.word x))
    (hb : b.eval st.frame = BitVec.ofNat width.bits (ty.word y)) (hx : x < ty.size width)
    (hy : y < ty.size width) (h : op.apply width ty x y = some v) :
    Reaches ctx (binCode width op ty t a b) st
      { st with frame := st.frame.set t (BitVec.ofNat width.bits
        ((binResult op ty).word (valNumber v))) } := by
  obtain ⟨wb, valid⟩ := width
  simp only at bits; subst bits
  have := exec_binCode ctx 0 op ty t a b st
  rw [ha, hb, binWord_correct op ty x y v hx hy h] at this
  exact ⟨3, this⟩

/-! ## Binary operations -/

/-- An atom with a scalar number has that scalar as its value. -/
theorem Atom.evalScalar_eval {cells : List Val} {x : Nat} (h : a.evalScalar width cells s = some x) :
    a.eval width cells = some (.scalar s x) := by
  unfold Atom.evalScalar at h; split at h <;> (try split at h) <;> simp_all

/-- Two atoms that both have scalar numbers give those numbers to what is computed from them. -/
theorem evalScalar_both {α : Type} {cells : List Val} {l r : Atom} {f : Nat → Nat → Option α}
    {out : α}
    (h : (match l.evalScalar width cells s, r.evalScalar width cells s with | some x, some y => f x y | _, _ => none) = some out) :
    ∃ x y, l.evalScalar width cells s = some x ∧ r.evalScalar width cells s = some y ∧
      f x y = some out := by
  split at h <;> simp_all

/-- The operands of an operation hold the words of their numbers after their code. Proof-only
evidence. -/
structure Operands {width : Width} (alloc : Alloc) (fst fst' : Flat.State width.bits)
    (a b : Flat.Operand) (s : Scalar) (x y : Nat) : Prop where
  /-- the code changes only temporaries -/
  fresh : OnlyFresh alloc fst fst'
  /-- the first operand holds the first number's word -/
  first : a.eval fst'.frame = BitVec.ofNat width.bits (s.word x)
  /-- the second operand holds the second number's word -/
  second : b.eval fst'.frame = BitVec.ofNat width.bits (s.word y)

/-- The code of two scalar operands runs one after the other, and both keep their words. -/
theorem operands_reach {alloc m₁ m₂ : Alloc} (inv : Inv run scope alloc st fst) {lhs rhs : Atom}
    {c₁ c₂ : Flat.Stmt} {a b : Flat.Operand} {x y : Nat}
    (h₁ : atomOperand scope lhs alloc = .ok ((c₁, a), m₁))
    (h₂ : atomOperand scope rhs m₁ = .ok ((c₂, b), m₂))
    (vx : lhs.evalScalar width st.cells s = some x) (vy : rhs.evalScalar width st.cells s = some y) :
    ∃ fst', (∀ rest fst'', Reaches run.flat rest fst' fst'' →
      Reaches run.flat (.seq c₁ (.seq c₂ rest)) fst fst'') ∧
      Reaches run.flat (.seq c₁ c₂) fst fst' ∧ Operands alloc fst fst' a b s x y := by
  have g₁ := grows_atomOperand _ _ _ _ _ h₁
  obtain ⟨fuel₁, fst₁, exec₁, fresh₁, aw⟩ := atomOperand_word inv h₁ (Atom.evalScalar_eval vx)
  have inv₁ := (fresh₁.inv inv).realloc (inv.allocated.grow g₁)
  obtain ⟨fuel₂, fst₂, exec₂, fresh₂, bw⟩ := atomOperand_word inv₁ h₂ (Atom.evalScalar_eval vy)
  refine ⟨fst₂, fun rest fst'' r =>
    Reaches.seq (ctx := run.flat) ⟨fuel₁, exec₁⟩ (Reaches.seq ⟨fuel₂, exec₂⟩ r),
    Reaches.seq (ctx := run.flat) ⟨fuel₁, exec₁⟩ ⟨fuel₂, exec₂⟩, fresh₁.trans (fresh₂.mono g₁.slots), ?_, bw⟩
  -- the first operand's slot was allocated before the second operand's code
  cases a with
  | imm n => exact aw
  | slot k =>
    simp only [Flat.Operand.eval] at aw ⊢; rw [fresh₂.slots k (atomOperand_below inv h₁), aw]

/-- A binary operation simulates: its code computes the Core result, and `toDest` stores it. -/
theorem bin_sim (width : Width) (op : Core.BinOp) (ty : Scalar) (lhs rhs : Atom) :
    ExpSim width (.bin op ty lhs rhs) := by
  intro run low chk st fst out before eval
  obtain ⟨⟨c₁, a⟩, m₁, h₁, ⟨c₂, b⟩, m₂, h₂, c₃, m₃, h₃, lowCode, rfl⟩ := by
    simpa only [lowerExp, M.bind_ok, M.pure_ok] using before.lowered
  replace h₃ : toDest low.scope.width (.scalar (binResult op ty)) low.dest
      (fun t => binCode low.scope.width op ty t a b) m₂ = .ok (c₃, low.after) := by
    cases op <;> exact h₃
  have chkTy : chk.ty = some (.scalar (binResult op ty)) := by
    obtain ⟨-, -, -, -, t, typed, eq⟩ := by
      simpa only [Check.typeOf, except_bind_ok, pure, Except.pure, Except.ok.injEq] using
        before.typed
    cases op <;> simp only [Check.binTy] at typed <;> (try split at typed) <;> simp_all [binResult]
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval
  obtain ⟨x, y, hx, hy, eval⟩ := evalScalar_both eval
  obtain ⟨v, applied, rfl⟩ := Option.map_eq_some_iff.1 eval
  have inv := before.inv.tick
  have ltx := inv.atom_lt (Atom.evalScalar_eval hx)
  have lty := inv.atom_lt (Atom.evalScalar_eval hy)
  obtain ⟨fst₂, reach, -, operands⟩ := operands_reach inv h₁ h₂ hx hy
  obtain ⟨vEq, vLt⟩ := BinOp.apply_fits applied ltx lty
  have makes := fun t => binCode_reaches (t := t) (ctx := run.flat) before.inv.runOk.bits
    operands.first operands.second ltx lty applied
  generalize valNumber v = n at vEq vLt makes; subst vEq
  rw [← lowCode]
  refine before.stores chkTy operands.fresh ⟨(grows_atomOperand _ _ _ _ _ h₁).trans
    (grows_atomOperand _ _ _ _ _ h₂), grows_toDest _ _ _ _ _ _ _ h₃⟩ (by simp) fun ready => ?_
  rw [before.inv.scopeWidth] at h₃
  obtain ⟨fst₃, reach₃, stored⟩ := toDest_stored ready (word := (binResult op ty).word n)
    (v := .scalar (binResult op ty) n) (by simp [Ty.admits, vLt]) (by simp [wordOf]) makes h₃
  exact ⟨fst₃, reach c₃ fst₃ reach₃, stored⟩

/-! ## Unary operations -/

/-- The scalar type of a unary operation's result. -/
def unResult (op : Core.UnOp) (ty : Scalar) : Scalar :=
  match op with
  | .not => ty
  | .toU64 => .u64
  | .toU8 | .toU8W => .u8
  | .toUsize => .usize
  | .conv target | .convW target => target

/-- The Flat code of a unary operation into slot `t`, as `lower` writes it. -/
def unMake (width : Width) (op : Core.UnOp) (ty : Scalar) (a : Flat.Operand) (t : Nat) :
    Flat.Stmt :=
  match op, ty with
  | .not, .bool => .bin t .bxor a (.imm 1)
  | .not, s => .bin t .bxor a (.imm (s.word (s.size width - 1)))
  | .toU8W, _ => .bin t .band a (.imm 255)
  | .toU64, .i32 | .toUsize, .i32 => .bin t .band a (.imm 4294967295)
  | .convW target, _ =>
    if target.bytes width < 8 then
      if target.signed then .seq (.mov t a) (canonOf width target t)
      else .bin t .band a (.imm (target.size width - 1))
    else .mov t a
  | _, _ => .mov t a

/-- Complementing the low `k` bits of a word below `2 ^ k` subtracts it from `2 ^ k - 1`. -/
theorem xor_mask {k x : Nat} (hk : k ≤ 64) (lt : x < 2 ^ k) :
    BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 (2 ^ k - 1 - x) := by
  have := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat k x))
  have pow := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_allOnes, BitVec.toNat_not,
    Nat.mod_eq_of_lt lt] at this
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ 64 by omega), this]
  omega

/-- A binary instruction whose operation gives the word `v` sets its destination to `v`. -/
theorem Reaches.bin_to {w : Nat} {ctx : Flat.Ctx w} {st : Flat.State w} {t : Nat} {op : Flat.BinOp}
    {lhs rhs : Flat.Operand} {v : Word w} (h : op.eval (lhs.eval st.frame) (rhs.eval st.frame) = v) :
    Reaches ctx (.bin t op lhs rhs) st { st with frame := st.frame.set t v } :=
  h ▸ Reaches.bin st t op lhs rhs

/-- The low 32 bits of an `Int32`'s word are its number. -/
theorem word_i32_mod {x : Nat} (hx : x < 4294967296) : Scalar.word .i32 x % 4294967296 = x := by
  simp only [Scalar.word]; split <;> omega

/-- Complementing an `Int32`'s word gives the word of its complement. -/
theorem not_i32 {x : Nat} (hx : x < 4294967296) :
    BitVec.ofNat 64 (Scalar.word .i32 x) ^^^ BitVec.ofNat 64 (Scalar.word .i32 4294967295) =
      BitVec.ofNat 64 (Scalar.word .i32 (4294967295 - x)) := by
  have := congrArg BitVec.toNat
    (BitVec.xor_allOnes (x := BitVec.ofNat 64 (Scalar.word .i32 x)))
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_allOnes, BitVec.toNat_not] at this
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat] at this ⊢
  rw [show Scalar.word .i32 4294967295 = 18446744073709551615 from rfl]
  rw [show (18446744073709551615 : Nat) % 2 ^ 64 = 2 ^ 64 - 1 from rfl, this]
  simp only [Scalar.word]; split <;> split <;> omega

/-- A unary operation of its type gives a scalar of its result type, whose word its code computes
from the operand's word. -/
theorem un_reaches (bits : width.bits = 64) {ctx : Flat.Ctx width.bits} {st : Flat.State width.bits}
    {op : Core.UnOp} {ty : Scalar} {x : Nat} {a : Flat.Operand}
    (ha : a.eval st.frame = BitVec.ofNat width.bits (ty.word x)) (hx : x < ty.size width)
    (h : op.apply width ty x = some v) :
    v = .scalar (unResult op ty) (valNumber v) ∧ valNumber v < (unResult op ty).size width ∧
      ∀ t, Reaches ctx (unMake width op ty a t) st
        { st with frame := st.frame.set t (BitVec.ofNat width.bits
          ((unResult op ty).word (valNumber v))) } := by
  obtain ⟨wb, valid⟩ := width
  simp only at bits; subst bits
  -- the words of complement and masking
  have e₃ : x < 2 → BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 1 = BitVec.ofNat 64 (1 - x) := fun lt => by
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> decide
  have e₄ : BitVec.ofNat 64 x &&& BitVec.ofNat 64 255 = BitVec.ofNat 64 (x % 256) :=
    mask_ofNat x 8 (by omega)
  have wl : ty.word x < 18446744073709551616 := Scalar.word_lt hx
  cases op
  -- a conversion that keeps the integer keeps the word
  case conv target =>
    obtain ⟨y, rfl, lt, wy⟩ := Core.UnOp.conv_word h hx
    exact ⟨rfl, lt, fun t => by
      simpa [ha, unMake, valNumber, unResult, wy] using Reaches.mov (ctx := ctx) st t a⟩
  -- one that wraps masks the word to the target's size, or sign-extends it to an `Int32`'s
  case convW target =>
    have ht : target.hasWrap = true := by
      simp only [Core.UnOp.apply] at h; split at h <;> simp_all
    obtain rfl := Core.UnOp.convW_number h
    have e₄ : BitVec.ofNat 64 (ty.word x) &&& BitVec.ofNat 64 255 =
        BitVec.ofNat 64 (ty.word x % 256) := mask_ofNat _ 8 (by omega)
    have e₅ : BitVec.ofNat 64 (ty.word x) &&& BitVec.ofNat 64 4294967295 =
        BitVec.ofNat 64 (ty.word x % 4294967296) := mask_ofNat _ 32 (by omega)
    cases target <;> simp only [Scalar.hasWrap, Bool.false_eq_true] at ht <;>
      simp only [unResult, valNumber, unMake, Scalar.bytes, Scalar.size, Scalar.signed, true_and] <;>
      refine ⟨Nat.mod_lt _ (by decide), fun t => ?_⟩
    · simpa [ha, Nat.mod_eq_of_lt wl] using Reaches.mov (ctx := ctx) st t a
    · exact Reaches.bin_to (by simp only [Operand.eval_imm, ha, Flat.BinOp.eval]; exact e₄)
    · simpa [ha, Nat.mod_eq_of_lt wl] using Reaches.mov (ctx := ctx) st t a
    · exact Reaches.bin_to (by simp only [Operand.eval_imm, ha, Flat.BinOp.eval]; exact e₅)
    · simp only [show (4 : Nat) < 8 from by decide, ↓reduceIte]
      refine (Reaches.mov (ctx := ctx) st t a).seq ⟨2, ?_⟩
      rw [exec_canonOf_word ctx 0 .i32 t (ty.word x % 4294967296) _ (by
        simp [ha, Scalar.bytes, Nat.mod_eq_of_lt wl])]
      simp
  -- an `Int32`'s complement, and its widenings, which mask its word to its number
  all_goals cases ty
  case not.i32 =>
    simp only [Core.UnOp.apply, Option.some.injEq] at h; subst h
    simp only [Scalar.size] at hx
    refine ⟨rfl, by simp [valNumber, unResult, Scalar.size]; omega, fun t => ?_⟩
    exact Reaches.bin_to (by
      simp only [Operand.eval_imm, ha, Flat.BinOp.eval, valNumber, unResult, Scalar.size]
      exact not_i32 hx)
  case toU64.i32 | toUsize.i32 =>
    simp only [Core.UnOp.apply] at h; (try split at h) <;>
      simp only [reduceCtorEq, Option.some.injEq] at h; subst h
    simp only [Scalar.size] at hx
    refine ⟨rfl, ?_, fun t => Reaches.bin_to ?_⟩
    · simp only [valNumber, unResult, Scalar.size]; first | omega | (rename_i le; simp [Width.max] at le; omega)
    · simp only [Operand.eval_imm, ha, Flat.BinOp.eval, valNumber, unResult]
      rw [mask_ofNat _ 32 (by omega)]
      simp only [Scalar.word]; congr 1; split <;> omega
  case toU8.i32 =>
    simp only [Core.UnOp.apply] at h; split at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
    subst h; rename_i lt
    refine ⟨rfl, by simpa [valNumber, unResult, Scalar.size] using lt, fun t => ?_⟩
    simpa [ha, unMake, valNumber, unResult, Scalar.word, show x < 2147483648 by omega] using
      Reaches.mov (ctx := ctx) st t a
  case toU8W.i32 =>
    simp only [Core.UnOp.apply, Option.some.injEq] at h; subst h
    simp only [Scalar.size] at hx
    refine ⟨rfl, by simp [valNumber, unResult, Scalar.size]; omega, fun t => Reaches.bin_to ?_⟩
    simp only [Operand.eval_imm, ha, Flat.BinOp.eval, valNumber, unResult, Scalar.word]
    rw [mask_ofNat _ 8 (by omega)]
    congr 1; split <;> omega
  -- every other type's word is its number
  all_goals simp only [Scalar.word] at ha wl
  all_goals simp only [Core.UnOp.apply, reduceCtorEq] at h <;> (try split at h) <;>
    (try simp only [reduceCtorEq] at h) <;> (try obtain rfl := Option.some.inj h) <;>
    simp only [unResult, valNumber, unMake, true_and, Scalar.word] <;>
    simp only [Scalar.size] at hx ⊢
  all_goals refine ⟨by omega, fun t => ?_⟩
  all_goals first
    | simpa [ha] using Reaches.mov (ctx := ctx) st t a
    | exact Reaches.bin_to (by simp only [Operand.eval_imm, ha, Flat.BinOp.eval]; first
        | exact xor_mask (k := 64) (by omega) hx | exact xor_mask (k := 8) (by omega) hx
        | exact xor_mask (k := 32) (by omega) hx
        | exact e₃ hx | exact e₄)

/-- A unary operation simulates: its code computes the Core result, and `toDest` stores it. -/
theorem un_sim (width : Width) (op : Core.UnOp) (ty : Scalar) (arg : Atom) :
    ExpSim width (.un op ty arg) := by
  intro run low chk st fst out before eval
  obtain ⟨⟨c, a⟩, mid, h₁, c₂, m₂, h₂, lowCode, rfl⟩ := by
    simpa only [lowerExp, M.bind_ok, M.pure_ok] using before.lowered
  replace h₂ : toDest low.scope.width (.scalar (unResult op ty)) low.dest
      (unMake low.scope.width op ty a) mid = .ok (c₂, low.after) := by
    cases op <;> cases ty <;> exact h₂
  have chkTy : chk.ty = some (.scalar (unResult op ty)) := by
    obtain ⟨-, -, t, typed, eq⟩ := by
      simpa only [Check.typeOf, except_bind_ok, pure, Except.pure, Except.ok.injEq] using
        before.typed
    cases op <;> cases ty <;> simp only [Check.unTy] at typed <;> (try split at typed) <;>
      simp_all [unResult]
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval
  cases hx : arg.evalScalar width st.cells ty with
  | none => simp [hx] at eval
  | some x =>
  obtain ⟨v, applied, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [hx] using eval)
  have vx := Atom.evalScalar_eval hx
  obtain ⟨fuel, fst₁, exec₁, fresh, aw⟩ := atomOperand_word (before.inv.tick) h₁ vx
  obtain ⟨vEq, vLt, makes⟩ := un_reaches (ctx := run.flat) before.inv.runOk.bits aw
    ((before.inv.tick).atom_lt vx) applied
  generalize valNumber v = n at vEq vLt makes; subst vEq
  rw [← lowCode]
  refine before.stores chkTy fresh ⟨grows_atomOperand _ _ _ _ _ h₁, grows_toDest _ _ _ _ _ _ _ h₂⟩
    (by simp) fun ready => ?_
  rw [before.inv.scopeWidth] at h₂
  obtain ⟨fst₂, reach₂, stored⟩ := toDest_stored ready (word := (unResult op ty).word n)
    (v := .scalar (unResult op ty) n) (by simp [Ty.admits, vLt]) (by simp [wordOf]) makes h₂
  exact ⟨fst₂, Reaches.seq (ctx := run.flat) ⟨fuel, exec₁⟩ reach₂, stored⟩

end Millipede.Lower.Sim
