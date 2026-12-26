module

public import Millipede.Compile.LowerSimWideBin

/-!
# Proofs of the simulation of values

A term that computes a value runs code that changes only temporaries, then code that stores
the value at the destination, which `Before.stores` follows.
-/

namespace Millipede.Lower.Sim

open Millipede.Core
variable {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
  {fst : Flat.State width.bits} {v : Val} {s : Scalar} {a : Atom}

/-! ## A term that stores a value -/

/-- What a term that stores a value starts from, after its tick. Proof-only evidence. -/
public structure TermStart {width : Width} (run : Run width) (scope : Scope) (alloc after : Alloc)
    (st : State) (fst : Flat.State width.bits) (ty : Ty) (dest : Dest) : Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst
  /-- the destination may receive the value -/
  dest : DestOk run scope alloc fst ty dest
  /-- the data block holds what the term allocates -/
  fits : after.dataMax ≤ run.dataBytes

/-- A term with a type starts, after its tick, as `TermStart` says. -/
public theorem Before.start {low : Lowered} {chk : Checked} {e : Exp} {ty : Ty}
    (before : Before run low chk e st fst) (typed : chk.ty = some ty) :
    TermStart run low.scope low.before low.after st.tick { fst with cost := fst.cost + 1 } ty
      low.dest :=
  ⟨before.inv.tick,
    ((before.dest ty typed).keep (Keeps.tick (ty := none) (dest := .none)) (Alloc.Grows.refl _)).1,
    before.fits⟩

/-- A run that reaches a state from the state after a tick ends there from the state before it. -/
public theorem finish_after_tick {ty : Option Ty} {dest : Dest} {fst fst' : Flat.State width.bits}
    {out : Core.Outcome} {rest : Flat.Stmt}
    (reach : Reaches run.flat rest { fst with cost := fst.cost + 1 } fst')
    (finish : Finish run scope alloc ty dest { fst with cost := fst.cost + 1 } out (.normal fst')) :
    ∃ fuel,
      Finish run scope alloc ty dest fst out
        (Flat.exec run.flat fuel (.seq (.tick 1) rest) fst) := by
  obtain ⟨fuel, ran⟩ := (Reaches.tick (ctx := run.flat) fst 1).seq reach
  exact
    ⟨fuel, by
      rw [ran]; exact finish.restart rfl rfl⟩

/-- A term whose code after its tick runs code that changes only temporaries, and then code that
stores its value, finishes normally with the value, as Core's term does. `store` gives the run
of the whole code after the tick, charged at most the term's word loops more than the state
`Stored` describes, and what it stores, from a destination ready for the value. -/
public theorem Before.storesCharged {low : Lowered} {chk : Checked} {e : Exp}
    {fst fst₁ : Flat.State width.bits} {ty : Ty} {mid : Alloc} {rest : Flat.Stmt}
    (before : Before run low chk e st fst) (typed : chk.ty = some ty)
    (fresh : OnlyFresh low.before { fst with cost := fst.cost + 1 } fst₁)
    (grows : Alloc.Grows low.before mid ∧ Alloc.Grows mid low.after) (unit : ty = .unit → v = .unit)
    (store :
      StoreReady run low.scope mid st.tick fst₁ ty low.dest →
        ∃ fst₂ charged,
          charged ≤ low.after.work ∧
            Reaches run.flat rest { fst with cost := fst.cost + 1 }
              { fst₂ with cost := fst₂.cost + charged } ∧
            Stored (homeIn run low.scope) mid ty v fst₁ fst₂ low.dest) :
    ∃ fuel,
      Finish run low.scope low.before chk.ty low.dest fst (.value v st.tick)
        (Flat.exec run.flat fuel (.seq (.tick 1) rest) fst) := by
  have start := before.start typed
  have keep := start.dest.keep (fresh.keeps (ty := none)) grows.1
  have ready : StoreReady run low.scope mid st.tick fst₁ ty low.dest :=
    ⟨(fresh.inv start.inv).realloc (start.inv.allocated.grow grows.1), keep.1,
      Nat.le_trans grows.2.size start.fits⟩
  obtain ⟨fst₂, charged, le, reach, stored⟩ := store ready
  rw [typed]
  refine
    finish_after_tick reach
      (((stored_finish ready stored unit).after
            ⟨fresh.keeps, grows.1, start.inv.allocated, fun _ _ => keep.2⟩).charge
        ?_)
  -- the word loops are paid for by the term's step
  simpa [stored.cost, fresh.cost, State.tick, Outcome.value] using
    charge_le before.inv.cost (Nat.le_trans le before.workFits)

/-- `Before.storesCharged` for code that charges nothing after the tick. -/
public theorem Before.stores {low : Lowered} {chk : Checked} {e : Exp} {fst fst₁ : Flat.State width.bits}
    {ty : Ty} {mid : Alloc} {rest : Flat.Stmt} (before : Before run low chk e st fst)
    (typed : chk.ty = some ty) (fresh : OnlyFresh low.before { fst with cost := fst.cost + 1 } fst₁)
    (grows : Alloc.Grows low.before mid ∧ Alloc.Grows mid low.after) (unit : ty = .unit → v = .unit)
    (store :
      StoreReady run low.scope mid st.tick fst₁ ty low.dest →
        ∃ fst₂,
          Reaches run.flat rest { fst with cost := fst.cost + 1 } fst₂ ∧
            Stored (homeIn run low.scope) mid ty v fst₁ fst₂ low.dest) :
    ∃ fuel,
      Finish run low.scope low.before chk.ty low.dest fst (.value v st.tick)
        (Flat.exec run.flat fuel (.seq (.tick 1) rest) fst) :=
  before.storesCharged typed fresh grows unit fun ready =>
    let ⟨fst₂, reach, stored⟩ := store ready;
    ⟨fst₂, 0, Nat.zero_le _, reach, stored⟩

/-! ## Atoms -/

/-- A value of `Unit` that a source holds is `()`. -/
public theorem SrcAt.unit {homeOf : Path → Option PathHome} {src : Src}
    (h : SrcAt homeOf fst .unit v src) : v = .unit := by
  cases src with
  | none => exact h.2
  | word _ =>
    obtain ⟨admits, -⟩ := h;
    cases v <;>
      first
      | rfl
      | simp [Ty.admits] at admits
  | pair _ | wide _ _ =>
    cases v <;>
      first
      | rfl
      | exact absurd h (by simp [SrcAt, Holds])
  | mem _ _ =>
    obtain ⟨_, enc, -⟩ := h;
    cases v <;>
      first
      | rfl
      | simp [Ty.encodeIn] at enc

/-- An atom simulates: the code that finds it, then the copy to the destination. -/
public theorem atom_sim (width : Width) (a : Atom) : ExpSim width (.atom a) := by
  intro run low chk st fst out before eval
  obtain ⟨⟨code, src, ty⟩, mid, srcOk, copyCode, after, copyOk, lowCode, rfl⟩ := by
    simpa only [lowerExp_atom, M.bind_ok, M.pure_ok] using before.lowered
  obtain ⟨t, typed, chkTy⟩ := by
    simpa only [Check.typeOf, except_bind_ok, pure, Except.pure, Except.ok.injEq] using before.typed
  obtain rfl := atomSrc_typed before.agrees typed srcOk
  simp only [Exp.eval, Option.map_eq_some_iff] at eval
  obtain ⟨v, value, rfl⟩ := eval
  rw [before.inv.runOk.coreWidth] at value
  obtain ⟨fst₁, found⟩ := atomSrc_found (before.inv.tick) srcOk value
  rw [← lowCode]
  refine
    before.storesCharged chkTy.symm found.fresh
      ⟨grows_atomSrc _ _ _ _ _ srcOk, grows_copy _ _ _ _ _ _ _ copyOk⟩
      (fun unit => (unit ▸ found.holds).unit) fun ready => ?_
  rw [before.inv.scopeWidth] at copyOk
  have g_lt : ∀ g, low.dest = .pair g → g < low.before.nextSlot := fun g hg =>
    ((before.dest _ chkTy.symm).below g (by simp [hg, destSlots])).1
  have pairApart :
      (∀ lo hi g, src = .wide lo hi → low.dest = .pair g → hi ≠ .slot g) ∧
        (∀ t o g, src = .mem t o → low.dest = .pair g → t ≠ g) := by
    refine ⟨fun lo hi g hs hd => ?_, fun t o g hs hd => ?_⟩
    · cases a with
      | unit => simp [atomSrc, M.pure_ok] at srcOk; rw [hs] at srcOk; cases srcOk.1.2.1
      | lit _ _ =>
        simp only [atomSrc] at srcOk
        split at srcOk <;> simp only [M.pure_ok, Prod.mk.injEq] at srcOk <;> rw [hs] at srcOk
        · obtain ⟨⟨_, hsrc, _⟩, _⟩ := srcOk; cases hsrc; simp
        · cases srcOk.1.2.1
      | var idx =>
        simp only [atomSrc, varSrc] at srcOk
        cases hv : low.scope.vars[idx]? with
        | none => simp [hv] at srcOk
        | some v =>
          simp only [hv] at srcOk
          cases home : v.home with
          | none => simp [home, M.pure_ok] at srcOk; rw [hs] at srcOk; cases srcOk.1.2.1
          | frame _ =>
            simp only [home, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at srcOk
            obtain ⟨_, _, _, ⟨_, hsrc, _⟩, _⟩ := srcOk
            rw [hs] at hsrc; cases hsrc
          | slot n =>
            simp only [home, M.pure_ok, Prod.mk.injEq] at srcOk
            obtain ⟨⟨_, hsrc, _⟩, _⟩ := srcOk
            rw [hs] at hsrc
            cases hty : v.ty <;> simp only [hty, Ty.isWide] at hsrc <;> (try cases hsrc)
            split at hsrc
            case isTrue hwide =>
              cases hsrc
              have hwideW : Ty.isWide width v.ty = true := by
                simp [hty, Ty.isWide, ← before.inv.scopeWidth]; simpa using hwide
              have hnot := (before.dest _ chkTy.symm).fresh.1 g (by simp [hd, destSlots])
                _ (List.mem_of_getElem? (cellsOf_var (run := run) hv))
              intro heq
              cases heq
              exact hnot (by simp [varCell, home, hwideW, Cell.slots])
            · cases hsrc
    · cases a with
      | unit => simp [atomSrc, M.pure_ok] at srcOk; rw [hs] at srcOk; cases srcOk.1.2.1
      | lit _ _ =>
        simp only [atomSrc] at srcOk
        split at srcOk <;> simp only [M.pure_ok, Prod.mk.injEq] at srcOk <;>
          rw [hs] at srcOk <;> cases srcOk.1.2.1
      | var idx =>
        simp only [atomSrc, varSrc] at srcOk
        cases hv : low.scope.vars[idx]? with
        | none => simp [hv] at srcOk
        | some v =>
          simp only [hv] at srcOk
          cases home : v.home with
          | none => simp [home, M.pure_ok] at srcOk; rw [hs] at srcOk; cases srcOk.1.2.1
          | slot _ =>
            simp only [home, M.pure_ok, Prod.mk.injEq] at srcOk
            rw [hs] at srcOk
            obtain ⟨⟨_, hsrc, _⟩, _⟩ := srcOk
            cases hty : v.ty with
            | scalar s =>
              simp only [hty, Ty.isWide] at hsrc
              split at hsrc <;> cases hsrc
            | _ => simp only [hty, Ty.isWide] at hsrc; cases hsrc
          | frame _ =>
            simp only [home, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at srcOk
            obtain ⟨_, _, _, ⟨_, hsrc, _⟩, _⟩ := srcOk
            rw [hs] at hsrc; cases hsrc
            have := g_lt g hd; omega
  obtain ⟨fst₂, charged, le, reach, stored⟩ :=
    copy_stored (ctx := run.flat) (found.copyReady ready pairApart) copyOk
  exact ⟨fst₂, charged, by omega, found.reach.seq reach, stored⟩

/-- Every scalar is below `2 ^ 64` on a 64-bit target. -/
public theorem Scalar.size_le_64 (bits : width.bits = 64) (s : Scalar) : s.size width ≤ 2 ^ 64 := by
  cases s <;> simp [Scalar.size, bits]

/-- A binary operation on numbers of its type gives a scalar of its result type. -/
private theorem BinOp.apply_fits {op : Core.BinOp} {ty : Scalar} {x y : Nat}
    (h : op.apply width ty x y = some v) (hx : x < ty.size width) (hy : y < ty.size width) :
    v = .scalar (binResult op ty) (valNumber v) ∧ valNumber v < (binResult op ty).size width := by
  obtain ⟨k, pow⟩ : ∃ k, ty.size width = 2 ^ k := by
    cases ty <;>
      first
      | exact ⟨64, rfl⟩
      | exact ⟨8, rfl⟩
      | exact ⟨1, rfl⟩
      | exact ⟨width.bits, rfl⟩
      | exact ⟨32, rfl⟩
  have pos : 0 < ty.size width := by omega
  by_cases signed : (ty.signed && op.isSigned) = true
  · simp only [Core.BinOp.apply, signed, ↓reduceIte] at h
    rcases Scalar.signed_cases (Bool.and_eq_true _ _ ▸ signed).1 with rfl | rfl <;> cases op <;>
      simp only [Core.BinOp.applySigned, Scalar.result] at h <;>
      (try split at h) <;>
      (try simp only [reduceCtorEq] at h) <;>
      (try obtain rfl := Option.some.inj h) <;>
      simp only [binResult, valNumber, true_and, Scalar.ofInt, Scalar.size] <;>
      first
      | omega
      | (split <;> simp)
  rw [Core.BinOp.apply_of_nat (by simpa using signed)] at h
  cases op <;> simp only [Core.BinOp.applyNat, Scalar.result] at h <;> (try split at h) <;>
    (try simp only [reduceCtorEq] at h) <;>
    (try obtain rfl := Option.some.inj h) <;>
    simp only [binResult, valNumber, true_and]
  all_goals
    first
    | (split <;> simp [Scalar.size])
    |
      (simp only [Bool.and_eq_true, decide_eq_true_eq] at *;
       first
       | omega
       | exact ‹_ ∧ _›.2)
    | exact Nat.mod_lt _ pos
    |
      (rw [pow] at hx hy ⊢;
       first
       | exact Nat.and_lt_two_pow _ hy
       | exact Nat.or_lt_two_pow hx hy
       | exact Nat.xor_lt_two_pow hx hy)
    | exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    | exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hx
    | exact Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) hx
    | exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx hy)

/-- A cell that holds a scalar holds a number below its type's size. -/
private theorem Holds.scalar_lt {homeOf : Path → Option PathHome} {cell : Cell} {n : Nat}
    (h : Holds width homeOf fst cell (.scalar s n)) : n < s.size width := by
  rcases cell with ⟨cty, cplace, _⟩
  cases cplace with
  | none => simp [Holds] at h
  | pair _ =>
    cases cty <;>
      simp only [Holds, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, reduceCtorEq,
        false_and] at h
    exact h.1 ▸ h.2.2.1.2
  | slot
    _ =>
    cases cty <;>
      simp only [Holds, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, reduceCtorEq,
        false_and] at h
    exact h.1.1 ▸ h.1.2
  | mem _ =>
    obtain ⟨_, enc, -⟩ := h; cases cty <;> simp only [Ty.encodeIn, Ty.encode, reduceCtorEq] at enc
    split at enc <;> cases enc; exact ‹_ ∧ _›.1 ▸ ‹_ ∧ _›.2

/-- A cell of a scalar type that holds a scalar holds one of its type. -/
private theorem Holds.scalar_ty {homeOf : Path → Option PathHome} {cell : Cell} {s s' : Scalar} {n : Nat}
    (h : Holds width homeOf fst cell (.scalar s' n)) (ty : cell.ty = .scalar s) : s' = s := by
  rcases cell with ⟨cty, cp, _⟩; dsimp only at ty; subst ty
  cases cp with
  | none => cases h.1
  | pair _ =>
    simp only [Holds] at h
    exact h.1.symm
  | slot _ =>
    simp only [Holds, Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h;
    first
    | exact h.1.1
    | exact h.1.1.symm
  | mem _ =>
    obtain ⟨_, enc, -⟩ := h; simp only [Ty.encodeIn, Ty.encode] at enc; split at enc <;> cases enc;
    first
    | exact ‹s' = s ∧ _›.1
    | exact ‹s = s' ∧ _›.1.symm

/-- An atom the checker gives a scalar type has a scalar of that type as its value. -/
public theorem Inv.atom_scalar (inv : Inv run scope alloc st fst) {ctx : Check.Ctx}
    (agrees : Agrees scope ctx) {s s' : Scalar} {n : Nat}
    (typed : Check.atomTy ctx a = .ok (.scalar s))
    (value : a.eval width st.cells = some (.scalar s' n)) : s' = s := by
  cases a with
  | unit => simp [Atom.eval] at value
  | lit =>
    simp only [Check.atomTy, Atom.eval] at typed value; split at typed <;> (try cases typed);
    split at value <;> (try cases value); rfl
  | var idx =>
    have same := congrArg (·[idx]?) agrees.vars
    simp only [Check.atomTy, Check.Ctx.var, bind, Except.bind, pure, Except.pure] at typed
    simp only [Atom.eval] at value
    cases hc : ctx.vars[idx]? <;> cases hv : scope.vars[idx]? <;>
      simp only [hc, hv, List.getElem?_map, Option.map_some, Option.map_none, reduceCtorEq,
        Option.some.injEq, Except.ok.injEq] at typed same
    exact
      (inv.cells.2 idx _ _ (cellsOf_var hv) value).scalar_ty
        (by
          unfold varCell; split <;> (try split) <;> (try split) <;> simp [← same, typed])

/-- An atom whose value is a scalar has a number below its type's size. -/
public theorem Inv.atom_lt (inv : Inv run scope alloc st fst) {n : Nat}
    (value : a.eval width st.cells = some (.scalar s n)) : n < s.size width := by
  cases a with
  | unit => simp [Atom.eval] at value
  | lit =>
    simp only [Atom.eval] at value; split at value <;> cases value; exact ‹_›
  | var idx =>
    simp only [Atom.eval] at value; have lt := (List.getElem?_eq_some_iff.1 value).1;
    rw [inv.cells.1] at lt
    exact (inv.cells.2 idx _ _ (List.getElem?_eq_getElem lt) value).scalar_lt

/-- The slot `atomOperand` gives an atom was allocated before the lowering after it. -/
public theorem atomOperand_below {alloc after : Alloc} (inv : Inv run scope alloc st fst)
    {code : Flat.Stmt} {k : Nat}
    (lowered : atomOperand scope a alloc = .ok ((code, .slot k), after)) : k < after.nextSlot := by
  obtain ⟨⟨srcCode, src, ty⟩, mid, srcOk, rest⟩ := by
    simpa only [atomOperand, M.bind_ok] using lowered
  cases src with
  | word op =>
    obtain ⟨⟨-, rfl⟩, rfl⟩ := M.pure_ok.1 rest
    cases a with
    | unit => simp [atomSrc, M.pure_ok] at srcOk
    | lit =>
      simp only [atomSrc] at srcOk
      split at srcOk <;> simp only [M.pure_ok, Prod.mk.injEq] at srcOk <;> cases srcOk.1.2.1
    | var idx =>
      cases hv : scope.vars[idx]? with
      | none => simp [atomSrc, varSrc, hv] at srcOk
      | some var =>
        have cell := List.mem_of_getElem? (cellsOf_var (run := run) hv)
        simp only [atomSrc, varSrc, hv] at srcOk
        cases home : var.home with
        | none
        | frame _ =>
          simp only [home, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq, reduceCtorEq,
            false_and, and_false, exists_false] at srcOk
        | slot
          m =>
          simp only [home, M.pure_ok, Prod.mk.injEq] at srcOk
          obtain ⟨⟨-, hsrc, -⟩, rfl⟩ := srcOk
          have hnotWide : ¬Ty.isWide scope.width var.ty = true := by
            intro hw; cases hty : var.ty <;> simp [hty] at hw <;> simp [hty, hw] at hsrc <;> cases hsrc
          have hk : k = m := by
            cases hty : var.ty <;> simp only [hty] at hsrc <;>
              (try (simp [Ty.isWide] at hsrc; exact hsrc.symm)) <;>
              (try cases hsrc) <;>
              try exact hsrc.symm
            have hnw := hnotWide; rw [hty] at hnw
            simp [if_neg hnw] at hsrc; exact hsrc.symm
          have :=
            (inv.allocated.slots k
                (List.mem_flatMap.2 ⟨_, cell, by
                  rw [hk]; have hnw' : Ty.isWide width var.ty = false := by
                    rw [← inv.scopeWidth]; exact Bool.eq_false_iff.mpr hnotWide
                  cases hty : var.ty <;> (try rw [hty] at hnw') <;> simp [varCell, home, hty, hnw', Cell.slots]⟩)).1
          omega
  | mem t
    o =>
    obtain ⟨_, a₁, ⟨rfl, rfl⟩, _, a₂, copyOk, ⟨-, ⟨⟩⟩, rfl⟩ := by
      simpa only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] using rest
    have := (grows_copy _ _ _ _ _ _ _ copyOk).slots; simp at this; omega
  | _ => simp at rest

/-- The code of a binary operation on the operands' words puts the Core result's word in its
slot. -/
private theorem binCode_reaches {ctx : Flat.Ctx width.bits}
    {st : Flat.State width.bits} {op : Core.BinOp} {ty : Scalar} {x y : Nat} {t : Nat}
    {a b : Flat.Operand} (small : ty.bytes width ≤ width.bytes)
    (ha : a.eval st.frame = BitVec.ofNat width.bits (ty.word width x))
    (hb : b.eval st.frame = BitVec.ofNat width.bits (ty.word width y)) (hx : x < ty.size width)
    (hy : y < ty.size width) (h : op.apply width ty x y = some v) :
    Reaches ctx (binCode width op ty t a b) st
      { st with
        frame :=
          st.frame.set t (BitVec.ofNat width.bits ((binResult op ty).word width (valNumber v))) } := by
  have := exec_binCode ctx 0 op ty t a b st
  rw [ha, hb, binWord_correct op ty x y v small hx hy h] at this; exact ⟨3, this⟩

/-! ## Binary operations -/

/-- An atom with a scalar number has that scalar as its value. -/
public theorem Atom.evalScalar_eval {cells : List Val} {x : Nat}
    (h : a.evalScalar width cells s = some x) : a.eval width cells = some (.scalar s x) := by
  unfold Atom.evalScalar at h
  cases hev : a.eval width cells <;> simp only [hev, reduceCtorEq] at h
  next v =>
    cases v <;> simp only [reduceCtorEq] at h;
    split at h <;> simp only [Option.some.injEq, reduceCtorEq] at h; next eq => rw [eq, h]

/-- Two atoms that both have scalar numbers give those numbers to what is computed from them. -/
public theorem evalScalar_both {α : Type} {cells : List Val} {l r : Atom} {f : Nat → Nat → Option α}
    {out : α}
    (h :
      (match l.evalScalar width cells s, r.evalScalar width cells s with
        | some x, some y => f x y
        | _, _ => none) =
        some out) :
    ∃ x y,
      l.evalScalar width cells s = some x ∧
        r.evalScalar width cells s = some y ∧ f x y = some out := by
  split at h <;>
    first
    | exact ⟨_, _, ‹_›, ‹_›, h⟩
    | cases h

/-- The operands of an operation hold the words of their numbers after their code. Proof-only
evidence. -/
public structure Operands {width : Width} (alloc : Alloc) (fst fst' : Flat.State width.bits)
    (a b : Flat.Operand) (s : Scalar) (x y : Nat) : Prop where
  /-- the code changes only temporaries -/
  fresh : OnlyFresh alloc fst fst'
  /-- the first operand holds the first number's word -/
  first : a.eval fst'.frame = BitVec.ofNat width.bits (s.word width x)
  /-- the second operand holds the second number's word -/
  second : b.eval fst'.frame = BitVec.ofNat width.bits (s.word width y)

/-- The code of two scalar operands runs one after the other, and both keep their words. -/
public theorem operands_reach {alloc m₁ m₂ : Alloc} (inv : Inv run scope alloc st fst) {lhs rhs : Atom}
    {c₁ c₂ : Flat.Stmt} {a b : Flat.Operand} {x y : Nat}
    (h₁ : atomOperand scope lhs alloc = .ok ((c₁, a), m₁))
    (h₂ : atomOperand scope rhs m₁ = .ok ((c₂, b), m₂))
    (vx : lhs.evalScalar width st.cells s = some x)
    (vy : rhs.evalScalar width st.cells s = some y) :
    ∃ fst',
      (∀ rest fst'',
          Reaches run.flat rest fst' fst'' → Reaches run.flat (.seq c₁ (.seq c₂ rest)) fst fst'') ∧
        Reaches run.flat (.seq c₁ c₂) fst fst' ∧ Operands alloc fst fst' a b s x y := by
  have g₁ := grows_atomOperand _ _ _ _ _ h₁
  obtain ⟨fuel₁, fst₁, exec₁, fresh₁, aw⟩ := atomOperand_word inv h₁ (Atom.evalScalar_eval vx)
  obtain ⟨fuel₂, fst₂, exec₂, fresh₂, bw⟩ :=
    atomOperand_word ((fresh₁.inv inv).realloc (inv.allocated.grow g₁)) h₂ (Atom.evalScalar_eval vy)
  refine
    ⟨fst₂, fun _ _ r => Reaches.seq ⟨fuel₁, exec₁⟩ (Reaches.seq ⟨fuel₂, exec₂⟩ r),
      Reaches.seq ⟨fuel₁, exec₁⟩ ⟨fuel₂, exec₂⟩, fresh₁.trans (fresh₂.mono g₁.slots), ?_, bw⟩
  cases a with
  | imm _ => exact aw
  | slot k =>
    simp only [Flat.Operand.eval] at aw ⊢; rw [fresh₂.slots k (atomOperand_below inv h₁), aw]

/-- A binary operation simulates: its code computes the Core result, and `toDest` stores it. -/
public theorem bin_sim (width : Width) (op : Core.BinOp) (ty : Scalar) (lhs rhs : Atom) :
    ExpSim width (.bin op ty lhs rhs) := by
  intro run low chk st fst out before eval
  have hlow := before.lowered; rw [lowerExp_bin] at hlow; delta Millipede.Lower.lowerBin at hlow
  have chkTy : chk.ty = some (.scalar (binResult op ty)) := by
    obtain ⟨-, -, -, -, t, typed, eq⟩ := by
      simpa only [Check.typeOf, except_bind_ok, pure, Except.pure, Except.ok.injEq] using
        before.typed
    cases op <;> simp only [Check.binTy] at typed <;> (try split at typed) <;>
      simp only [Except.ok.injEq, reduceCtorEq] at typed <;>
      cases typed <;>
      simp only [binResult, eq]
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval
  obtain ⟨x, y, hx, hy, eval⟩ := evalScalar_both eval
  obtain ⟨v, applied, rfl⟩ := Option.map_eq_some_iff.1 eval
  have inv := before.inv.tick
  have ltx := inv.atom_lt (Atom.evalScalar_eval hx)
  have lty := inv.atom_lt (Atom.evalScalar_eval hy)
  obtain ⟨vEq, vLt⟩ := BinOp.apply_fits applied ltx lty
  by_cases hwide : width.bytes < ty.bytes width
  · have hw32 : width = .w32 := by
      rcases width.valid with hw | hw
      · cases width; simp only at hw; subst hw; rfl
      · exfalso; cases ty <;>
          simp [Scalar.bytes, Width.bytes, Width.bits, hw] at hwide <;> omega
    have hty64 : ty = .u64 ∨ ty = .i64 := by
      cases ty <;> simp [Scalar.bytes, Width.bytes, Width.bits, Width.w32, hw32] at hwide ⊢
    subst hw32
    have hwideS : low.scope.width.bytes < ty.bytes low.scope.width := by
      rw [before.inv.scopeWidth]; exact hwide
    simp only [hwideS, ↓reduceIte] at hlow
    obtain ⟨⟨c1, alo, ahi⟩, m1, h1, ⟨c2, blo, bhi⟩, m2, h2, rest⟩ := by
      simpa only [M.bind_ok] using hlow
    have g1 := grows_atomWide _ _ _ _ _ h1
    have g2 := grows_atomWide _ _ _ _ _ h2
    obtain ⟨fst₁, r₁, f₁, halo₁, hahi₁⟩ := atomWide_word inv h1 (Atom.evalScalar_eval hx) hwide
    have inv₁ := (f₁.inv inv).realloc (inv.allocated.grow g1)
    obtain ⟨fst₂, r₂, f₂, hblo₂, hbhi₂⟩ := atomWide_word inv₁ h2 (Atom.evalScalar_eval hy) hwide
    have f₁₂ : OnlyFresh low.before { fst with cost := fst.cost + 1 } fst₂ :=
      f₁.trans (f₂.mono g1.slots)
    have aloB₁ := atomWide_below inv (Atom.evalScalar_eval hx) h1
    have aloB₂ : ∀ m ∈ operandSlots alo, m < m2.nextSlot :=
      fun m hm => Nat.lt_of_lt_of_le (aloB₁ m (by simp [hm])) g2.slots
    have ahiB₂ : ∀ m ∈ operandSlots ahi, m < m2.nextSlot :=
      fun m hm => Nat.lt_of_lt_of_le (aloB₁ m (by simp [hm])) g2.slots
    have bloB₂ : ∀ m ∈ operandSlots blo, m < m2.nextSlot :=
      fun m hm => atomWide_below inv₁ (Atom.evalScalar_eval hy) h2 m (by simp [hm])
    have bhiB₂ : ∀ m ∈ operandSlots bhi, m < m2.nextSlot :=
      fun m hm => atomWide_below inv₁ (Atom.evalScalar_eval hy) h2 m (by simp [hm])
    have halo₂ : alo.eval fst₂.frame = BitVec.ofNat 32 (x % 2 ^ 32) := by
      cases alo with
      | imm _ => simpa [Width.bits, Width.w32] using halo₁
      | slot k =>
        simp only [Flat.Operand.eval] at halo₁ ⊢
        rw [f₂.slots k (aloB₁ k (by simp [operandSlots]))]; simpa [Width.bits, Width.w32] using halo₁
    have hahi₂ : ahi.eval fst₂.frame = BitVec.ofNat 32 (x / 2 ^ 32) := by
      cases ahi with
      | imm _ => simpa [Width.bits, Width.w32] using hahi₁
      | slot k =>
        simp only [Flat.Operand.eval] at hahi₁ ⊢
        rw [f₂.slots k (aloB₁ k (by simp [operandSlots]))]; simpa [Width.bits, Width.w32] using hahi₁
    have lx64 : x < 2 ^ 64 := by rcases hty64 with rfl | rfl <;> simpa [Scalar.size] using ltx
    have ly64 : y < 2 ^ 64 := by rcases hty64 with rfl | rfl <;> simpa [Scalar.size] using lty
    by_cases hcmp : op = .eq ∨ op = .ne ∨ op = .lt ∨ op = .le
    · have hres : binResult op ty = .bool := by rcases hcmp with rfl | rfl | rfl | rfl <;> rfl
      rw [hres] at chkTy
      have cmpBranch : ∀ t cmp a',
          binWideCmpCode op ty t alo ahi blo bhi m2 = .ok (cmp, a') →
          ∃ st', m2.nextSlot ≤ a'.nextSlot ∧ a'.work = m2.work ∧
            Reaches run.flat cmp fst₂ st' ∧
            (∀ k < m2.nextSlot, k ≠ t → st'.frame.slots k = fst₂.frame.slots k) ∧
            st'.frame.dataAddr = fst₂.frame.dataAddr ∧ st'.mem = fst₂.mem ∧
            st'.world = fst₂.world ∧ st'.cost = fst₂.cost ∧
            v = .scalar .bool (valNumber v) ∧ valNumber v < 2 ∧
            st'.frame.slots t = BitVec.ofNat 32 (valNumber v) := by
        intro t cmp a' hcmpCode
        exact binWideCmpCode_reaches hcmpCode aloB₂ ahiB₂ bloB₂ bhiB₂
          halo₂ hahi₂ hblo₂ hbhi₂ lx64 ly64 applied hty64
      rcases hcmp with rfl | rfl | rfl | rfl <;>
        (cases hdest : low.dest with
        | none =>
          simp only [hdest, M.pure_ok, Prod.mk.injEq] at rest
          obtain ⟨lowCode, hafter⟩ := rest
          rw [← lowCode, ← hdest]
          refine before.stores chkTy f₁₂ ⟨g1.trans g2, hafter ▸ Alloc.Grows.refl _⟩ (by simp) fun ready => ?_
          rw [hdest]
          exact ⟨fst₂, r₁.seq r₂, OnlyFresh.refl _ _⟩
        | slot t =>
          simp only [hdest, M.bind_ok, M.pure_ok, Prod.mk.injEq] at rest
          obtain ⟨cmp, a', hcmpCode, lowCode, hafter⟩ := rest
          obtain ⟨st', _, _, rcmp, hslots, hda, hmem, hworld, hcost, hvEq, hvLt, ht⟩ :=
            cmpBranch t cmp a' hcmpCode
          rw [← lowCode, ← hdest]
          refine before.stores chkTy f₁₂
            ⟨g1.trans g2, hafter ▸ grows_binWideCmpCode _ _ _ _ _ _ _ _ _ _ hcmpCode⟩
            (by simp) fun ready => ?_
          rw [hvEq, hdest]; refine ⟨st', r₁.seq (r₂.seq rcmp), st'.frame.slots t, ?_, ?_⟩
          · refine ⟨fun k hk => ?_, hda, hmem, hworld, hcost⟩
            by_cases hkt : k = t
            · rw [hkt]; simp [Frame.set_slots]
            · simp [Frame.set_slots, hkt, hslots k hk hkt]
          · simp [Holds, Ty.admits, wordOf, Scalar.word, Scalar.bytes, Scalar.size,
              Width.bytes, Width.bits, Width.w32, hvLt, ht]
        | wide _ _ | pair _ | mem _ _ =>
          simp only [hdest, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at rest
          obtain ⟨t, a₀, ⟨rfl, rfl⟩, cmp, a₁, hcmpCode, cp, a₂, hcp, lowCode, hafter⟩ := rest
          let m2' : Alloc := { m2 with nextSlot := m2.nextSlot + 1 }
          have aloB' : ∀ m ∈ operandSlots alo, m < m2'.nextSlot := fun m hm => by
            dsimp [m2']; have := aloB₂ m hm; omega
          have ahiB' : ∀ m ∈ operandSlots ahi, m < m2'.nextSlot := fun m hm => by
            dsimp [m2']; have := ahiB₂ m hm; omega
          have bloB' : ∀ m ∈ operandSlots blo, m < m2'.nextSlot := fun m hm => by
            dsimp [m2']; have := bloB₂ m hm; omega
          have bhiB' : ∀ m ∈ operandSlots bhi, m < m2'.nextSlot := fun m hm => by
            dsimp [m2']; have := bhiB₂ m hm; omega
          obtain ⟨st', g1n, _, rcmp, hslots, hda, hmem, hworld, hcost, hvEq, hvLt, ht⟩ :=
            binWideCmpCode_reaches (ctx := run.flat) hcmpCode aloB' ahiB' bloB' bhiB'
              halo₂ hahi₂ hblo₂ hbhi₂ lx64 ly64 applied hty64
          rw [← lowCode, ← hdest]
          refine before.storesCharged chkTy f₁₂
            ⟨g1.trans g2, hafter ▸ (grows_freshSlot _ _ _ (freshSlot_ok.mpr ⟨rfl, rfl⟩)).trans
              ((grows_binWideCmpCode _ _ _ _ _ _ _ _ _ _ hcmpCode).trans
                (grows_copy _ _ _ _ _ _ _ hcp))⟩ (by simp) fun ready => ?_
          have fcmp : OnlyFresh m2 fst₂ st' :=
            ⟨fun k hk => hslots k (by dsimp [m2']; omega) (by omega), hda, hmem, hworld, hcost⟩
          rw [before.inv.scopeWidth] at hcp
          have destReads_below : ∀ k ∈ destReads low.dest, k < m2.nextSlot := fun k hk => by
            rw [hdest] at hk
            first
            | (exfalso; simp only [destReads] at hk; exact List.not_mem_nil hk)
            | (have : k ∈ destSlots low.dest := by
                 rw [hdest]; simp only [destReads, destSlots] at hk ⊢; exact hk
               exact (ready.dest.below k this).1)
          have copyOk : CopyReady (homeIn run low.scope) m2 a₁ st' (.scalar .bool)
              (.scalar .bool (valNumber v)) (.word (.slot m2.nextSlot)) low.dest :=
            { grows := Nat.le_trans (by dsimp [m2']; omega) g1n
              holds := ⟨by simp [Ty.admits, Scalar.size, hvLt], valNumber v,
                by simp [wordOf, Scalar.word, Scalar.bytes, Width.bytes, Width.bits, Width.w32],
                by simp [Flat.Operand.eval, ht, Scalar.word, Width.bits, Width.w32]⟩
              srcBelow := by simp [srcSlots, operandSlots]; dsimp [m2'] at g1n; omega
              destBelow := fun k hk => Nat.lt_of_lt_of_le (destReads_below k hk)
                (Nat.le_trans (by dsimp [m2']; omega) g1n)
              fits := ready.dest.fits
              room := fun a o hd pos => by
                have hd' := hd
                rw [hdest] at hd
                first
                | (cases hd; done)
                | (have aBelow : a < m2.nextSlot := by
                     apply destReads_below a
                     rw [hd']; simp [destReads]
                   rw [fcmp.slots a aBelow, fcmp.mem]
                   exact DestOk.room (hd' ▸ ready) pos)
              pairApart := ⟨nofun, nofun, nofun⟩
              memApart := nofun }
          obtain ⟨fst₃, charged, wle, rcp, stored⟩ :=
            copy_stored (ctx := run.flat) copyOk (hdest ▸ hafter ▸ hcp)
          have gw1 := g1.work; have gw2 := g2.work
          have gfs := (grows_freshSlot m2 _ _ (freshSlot_ok.mpr ⟨rfl, rfl⟩)).work
          have gcmp := (grows_binWideCmpCode _ _ _ _ _ _ _ _ _ _ hcmpCode).work
          rw [hvEq]
          exact ⟨fst₃, charged, by
            have hb_le : low.before.work ≤ a₁.work :=
              Nat.le_trans gw1 (Nat.le_trans gw2 (Nat.le_trans gfs gcmp))
            omega,
            r₁.seq (r₂.seq (rcmp.seq rcp)), Stored.prefix fcmp destReads_below stored⟩)
    · have hne : op ≠ .eq ∧ op ≠ .ne ∧ op ≠ .lt ∧ op ≠ .le := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> apply hcmp <;> simp [heq]
      have hres : binResult op ty = ty := by
        cases op <;> first | rfl | (exfalso; simp at hne)
      rw [hres] at chkTy vEq vLt
      obtain ⟨c3, m3, h3, lowCode, hafter⟩ : ∃ c3 m3,
          toDestWide low.scope.width (.scalar ty) low.dest
            (fun rlo rhi => binWideCode op ty rlo rhi alo ahi blo bhi) m2 = .ok (c3, m3) ∧
          seqs [.tick 1, c1, c2, c3] = low.code ∧ m3 = low.after := by
        cases op <;>
          first
          | exact absurd rfl hne.1
          | exact absurd rfl hne.2.1
          | exact absurd rfl hne.2.2.1
          | exact absurd rfl hne.2.2.2
          | simpa only [M.bind_ok, M.pure_ok, Prod.mk.injEq] using rest
      rw [← lowCode]
      refine before.storesCharged chkTy f₁₂
        ⟨g1.trans g2, hafter ▸ grows_toDestWide _ _ _ _ (fun _ _ => grows_binWideCode _ _ _ _ _ _ _ _) _ _ _ h3⟩
        (by simp) fun ready => ?_
      rw [before.inv.scopeWidth] at h3
      have hwide_s : Width.w32.bytes < ty.bytes Width.w32 := hwide
      have hadmits : Ty.admits Width.w32 (.scalar ty) (.scalar ty (valNumber v)) = true := by
        simp [Ty.admits, vLt]
      have makes : ∀ rlo rhi a₀ a₁ mc,
          m2.nextSlot ≤ rlo → m2.nextSlot ≤ rhi → rlo < a₀.nextSlot → rhi < a₀.nextSlot →
          rlo ≠ rhi → binWideCode op ty rlo rhi alo ahi blo bhi a₀ = .ok (mc, a₁) →
          ∃ (fst' : Flat.State 32) (charged : Nat),
            a₀.nextSlot ≤ a₁.nextSlot ∧ a₀.work + charged ≤ a₁.work ∧
            Reaches run.flat mc fst₂ { fst' with cost := fst'.cost + charged } ∧
            (∀ k < a₀.nextSlot, k ≠ rlo → k ≠ rhi → fst'.frame.slots k = fst₂.frame.slots k) ∧
            fst'.frame.dataAddr = fst₂.frame.dataAddr ∧ fst'.mem = fst₂.mem ∧
            fst'.world = fst₂.world ∧ fst'.cost = fst₂.cost ∧
            fst'.frame.slots rlo = BitVec.ofNat 32 (valNumber v % 2 ^ 32) ∧
            fst'.frame.slots rhi = BitVec.ofNat 32 (valNumber v / 2 ^ 32) := by
        intro rlo rhi a₀ a₁ mc hrlo_ge hrhi_ge hrlo_lt hrhi_lt hrNe hmc
        have aloB₀ : ∀ m ∈ operandSlots alo, m < a₀.nextSlot :=
          fun m hm => Nat.lt_of_lt_of_le (aloB₂ m hm) (by omega)
        have ahiB₀ : ∀ m ∈ operandSlots ahi, m < a₀.nextSlot :=
          fun m hm => Nat.lt_of_lt_of_le (ahiB₂ m hm) (by omega)
        have bloB₀ : ∀ m ∈ operandSlots blo, m < a₀.nextSlot :=
          fun m hm => Nat.lt_of_lt_of_le (bloB₂ m hm) (by omega)
        have bhiB₀ : ∀ m ∈ operandSlots bhi, m < a₀.nextSlot :=
          fun m hm => Nat.lt_of_lt_of_le (bhiB₂ m hm) (by omega)
        have rloNot : rlo ∉ operandSlots alo ∧ rlo ∉ operandSlots ahi ∧
            rlo ∉ operandSlots blo ∧ rlo ∉ operandSlots bhi :=
          ⟨fun h => by have := aloB₂ rlo h; omega, fun h => by have := ahiB₂ rlo h; omega,
           fun h => by have := bloB₂ rlo h; omega, fun h => by have := bhiB₂ rlo h; omega⟩
        have rhiNot : rhi ∉ operandSlots alo ∧ rhi ∉ operandSlots ahi ∧
            rhi ∉ operandSlots blo ∧ rhi ∉ operandSlots bhi :=
          ⟨fun h => by have := aloB₂ rhi h; omega, fun h => by have := ahiB₂ rhi h; omega,
           fun h => by have := bloB₂ rhi h; omega, fun h => by have := bhiB₂ rhi h; omega⟩
        obtain ⟨st', an, aw, rmc, hslots, hda, hmem, hworld, hcost, hlo, hhi⟩ :=
          binWideCode_reaches (ctx := run.flat) hty64 hmc hrlo_lt hrhi_lt hrNe
            aloB₀ ahiB₀ bloB₀ bhiB₀ rloNot rhiNot lx64 ly64 halo₂ hahi₂ hblo₂ hbhi₂ applied hne
        refine ⟨{ st' with cost := fst₂.cost }, a₁.work - a₀.work, an, by omega, ?_,
          hslots, hda, hmem, hworld, rfl, hlo, hhi⟩
        rcases st' with ⟨sf, sm, sw, sc⟩; dsimp only at hcost ⊢; subst hcost; exact rmc
      obtain ⟨fst₃, charged, wle, reach₃, stored⟩ :=
        toDestWide_stored ready hwide_s hadmits makes h3
      have gw1 := g1.work; have gw2 := g2.work
      rw [vEq]
      exact ⟨fst₃, charged, by rw [← hafter]; omega, r₁.seq (r₂.seq reach₃), stored⟩
  · have hsmall : ty.bytes width ≤ width.bytes := Nat.le_of_not_lt hwide
    have hwideS : ¬(low.scope.width.bytes < ty.bytes low.scope.width) := by
      rw [before.inv.scopeWidth]; exact hwide
    simp only [hwideS, ↓reduceIte] at hlow
    obtain ⟨⟨c₁, a⟩, m₁, h₁, ⟨c₂, b⟩, m₂, h₂, c₃, m₃, h₃, lowCode, hafter⟩ := by
      simpa only [M.bind_ok, M.pure_ok, Prod.mk.injEq] using hlow
    replace h₃ :
      toDest low.scope.width (.scalar (binResult op ty)) low.dest
          (fun t => binCode low.scope.width op ty t a b) m₂ =
        .ok (c₃, m₃) := by
      cases op <;> exact h₃
    obtain ⟨fst₂, reach, -, operands⟩ := operands_reach inv h₁ h₂ hx hy
    have makes := fun t =>
      binCode_reaches (t := t) (ctx := run.flat) hsmall operands.first operands.second
        ltx lty applied
    generalize valNumber v = n at vEq vLt makes; subst vEq; rw [← lowCode]
    refine
      before.stores chkTy operands.fresh
        ⟨(grows_atomOperand _ _ _ _ _ h₁).trans (grows_atomOperand _ _ _ _ _ h₂),
          hafter ▸ grows_toDest _ _ _ _ _ _ _ h₃⟩
        (by simp) fun ready => ?_
    rw [before.inv.scopeWidth] at h₃
    obtain ⟨fst₃, reach₃, stored⟩ :=
      toDest_stored ready (word := (binResult op ty).word width n) (v := .scalar (binResult op ty) n)
        (by simp [Ty.admits, vLt])
        (by rcases width.valid with hw | hw <;> cases op <;>
            simp [wordOf, binResult, Scalar.bytes, Width.bytes, Width.bits, hw] <;>
            simpa [Scalar.bytes, Width.bytes, Width.bits, hw] using hsmall)
        makes (hafter ▸ h₃)
    exact ⟨fst₃, reach c₃ fst₃ reach₃, stored⟩

/-! ## Unary operations -/

/-- The scalar type of a unary operation's result. -/
private def unResult (op : Core.UnOp) (ty : Scalar) : Scalar :=
  match op with
  | .not => ty
  | .toU64 => .u64
  | .toU8 | .toU8W => .u8
  | .toUsize => .usize
  | .conv target | .convW target => target

/-- The Flat code of a unary operation into slot `t`, as `lower` writes it. -/
private def unMake (width : Width) (op : Core.UnOp) (ty : Scalar) (a : Flat.Operand) (t : Nat) :
    Flat.Stmt :=
  match op, ty with
  | .not, .bool => .bin t .bxor a (.imm 1)
  | .not, s => .bin t .bxor a (.imm (s.word width (s.size width - 1)))
  | .toU8W, _ => .bin t .band a (.imm 255)
  | .toU64, .i32 | .toUsize, .i32 =>
    if width.bits = 64 then .bin t .band a (.imm 4294967295) else .mov t a
  | .convW target, _ =>
    if target.bytes width < width.bytes then
      if target.signed then .seq (.mov t a) (canonOf width target t)
      else .bin t .band a (.imm (target.size width - 1))
    else .mov t a
  | _, _ => .mov t a

private theorem unMake_convW (width : Width) (target ty : Scalar) (a : Flat.Operand) (t : Nat) :
    unMake width (.convW target) ty a t =
      if target.bytes width < width.bytes then
        if target.signed then .seq (.mov t a) (canonOf width target t)
        else .bin t .band a (.imm (target.size width - 1))
      else .mov t a := by
  cases ty <;> rfl

/-- Complementing the low `k` bits of a word below `2 ^ k` subtracts it from `2 ^ k - 1`. -/
private theorem xor_mask {w k x : Nat} (hk : k ≤ w) (lt : x < 2 ^ k) :
    BitVec.ofNat w x ^^^ BitVec.ofNat w (2 ^ k - 1) = BitVec.ofNat w (2 ^ k - 1 - x) := by
  have := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat k x))
  have pow := Nat.pow_le_pow_right (show 0 < 2 by decide) hk
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_allOnes, BitVec.toNat_not,
    Nat.mod_eq_of_lt lt] at this
  exact
    BitVec.eq_of_toNat_eq
        (by
          simp only [BitVec.toNat_xor, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show x < 2 ^ w by omega),
            Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ w by omega), this,
            Nat.mod_eq_of_lt (show 2 ^ k - 1 - x < 2 ^ w by omega)])

/-- A binary instruction whose operation gives the word `v` sets its destination to `v`. -/
public theorem Reaches.bin_to {w : Nat} {ctx : Flat.Ctx w} {st : Flat.State w} {t : Nat} {op : Flat.BinOp}
    {lhs rhs : Flat.Operand} {v : Word w}
    (h : op.eval (lhs.eval st.frame) (rhs.eval st.frame) = v) :
    Reaches ctx (.bin t op lhs rhs) st { st with frame := st.frame.set t v } :=
  h ▸ Reaches.bin st t op lhs rhs

/-- Complementing an `Int32`'s word gives the word of its complement on 64-bit. -/
private theorem not_i32 {x : Nat} (hx : x < 4294967296) :
    BitVec.ofNat 64 (Scalar.word .w64 .i32 x) ^^^
        BitVec.ofNat 64 (Scalar.word .w64 .i32 4294967295) =
      BitVec.ofNat 64 (Scalar.word .w64 .i32 (4294967295 - x)) := by
  have := congrArg BitVec.toNat
    (BitVec.xor_allOnes (x := BitVec.ofNat 64 (Scalar.word .w64 .i32 x)))
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_allOnes, BitVec.toNat_not] at this
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_xor, BitVec.toNat_ofNat] at this ⊢
  rw [show Scalar.word .w64 .i32 4294967295 = 18446744073709551615 from rfl,
    show (18446744073709551615 : Nat) % 2 ^ 64 = 2 ^ 64 - 1 from rfl, this]
  dsimp only [Width.w64]; simp only [Scalar.word, Width.bits]; split <;> split <;> omega

/-- A unary operation of its type gives a scalar of its result type, whose word its code computes
from the operand's word. -/
private theorem un_reaches {ctx : Flat.Ctx width.bits} {st : Flat.State width.bits}
    {op : Core.UnOp} {ty : Scalar} {x : Nat} {a : Flat.Operand}
    (inSmall : ty.bytes width ≤ width.bytes)
    (outSmall : (unResult op ty).bytes width ≤ width.bytes)
    (ha : a.eval st.frame = BitVec.ofNat width.bits (ty.word width x)) (hx : x < ty.size width)
    (h : op.apply width ty x = some v) :
    v = .scalar (unResult op ty) (valNumber v) ∧
      valNumber v < (unResult op ty).size width ∧
      ∀ t,
        Reaches ctx (unMake width op ty a t) st
          { st with
            frame :=
              st.frame.set t (BitVec.ofNat width.bits ((unResult op ty).word width (valNumber v))) } := by
  obtain ⟨wb, valid⟩ := width
  rcases valid with rfl | rfl
  · have hty_ne : ty ≠ .u64 ∧ ty ≠ .i64 := by
      cases ty <;> simp [Scalar.bytes, Width.bytes, Width.bits] at inSmall <;> exact ⟨by decide, by decide⟩
    have hout_ne : unResult op ty ≠ .u64 ∧ unResult op ty ≠ .i64 :=
      ⟨fun eq => by rw [eq] at outSmall; simp [Scalar.bytes, Width.bytes] at outSmall,
       fun eq => by rw [eq] at outSmall; simp [Scalar.bytes, Width.bytes] at outSmall⟩
    have word32 : ∀ (s : Scalar) (n : Nat), s.word ⟨32, Or.inl rfl⟩ n = n := fun s n => by
      cases s <;> simp [Scalar.word]
    have e₃ : x < 2 → BitVec.ofNat 32 x ^^^ BitVec.ofNat 32 1 = BitVec.ofNat 32 (1 - x) := fun lt =>
      by rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> decide
    have wl : x < 2 ^ 32 := by
      cases ty <;> simp [Scalar.size] at hx <;> first | omega | exact absurd rfl hty_ne.1 | exact absurd rfl hty_ne.2
    cases op
    case conv target =>
      obtain ⟨y, rfl, lt, wy⟩ := Core.UnOp.conv_word h hx
      have hne_lt : y < 2 ^ 32 := by
        cases target <;> simp [Scalar.size, Width.bits] at lt <;> first | omega | exact absurd rfl hout_ne.1 | exact absurd rfl hout_ne.2
      have hyx : y = x := by
        have hw64 : ∀ (s : Scalar) (n : Nat), n < 2 ^ 32 →
            (s.word .w64 n = n ∨ s = .i32 ∧ 2 ^ 31 ≤ n ∧ s.word .w64 n = 2 ^ 64 - 2 ^ 32 + n) := by
          intro s n hn; cases s <;> dsimp only [Width.w64, Scalar.word, Width.bits]
          all_goals
            first
            | exact Or.inl rfl
            | (split
               · exact Or.inl rfl
               · exact Or.inr ⟨rfl, by omega, by
                   have h4 : (2 ^ 64 - 2 ^ 32 : Nat) = 18446744069414584320 := by decide
                   omega⟩)
        rcases hw64 target y hne_lt with h1 | ⟨rfl, h1a, h1b⟩ <;>
          rcases hw64 ty x wl with h2 | ⟨rfl, h2a, h2b⟩
        · rw [h1, h2] at wy; omega
        · rw [h1, h2b] at wy; omega
        · rw [h1b, h2] at wy; omega
        · rw [h1b, h2b] at wy; omega
      exact ⟨rfl, lt, fun t => by
        have ha' := ha; rw [word32] at ha'
        rw [unResult, valNumber, word32, hyx, ← ha']; exact Reaches.mov _ t a⟩
    case convW target =>
      have ht : target.hasWrap = true := by
        simp only [Core.UnOp.apply, Bool.and_eq_true] at h
        split at h <;> first | exact ‹_ ∧ _›.2 | cases h
      obtain rfl := Core.UnOp.convW_number h
      have htarget_ne : target ≠ .u64 ∧ target ≠ .i64 := hout_ne
      have hmod32 : Scalar.word .w64 ty x % 2 ^ 32 = x := by
        cases ty <;> dsimp only [Width.w64, Scalar.word, Width.bits] <;>
          first
          | exact Nat.mod_eq_of_lt wl
          | (split
             · exact Nat.mod_eq_of_lt wl
             · rw [Nat.add_mod, show (2 ^ 64 - 2 ^ 32 : Nat) % 2 ^ 32 = 0 by decide,
                  Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt wl])
      cases target <;> simp only [Scalar.hasWrap, Bool.false_eq_true] at ht <;>
        try (exfalso; first | exact htarget_ne.1 rfl | exact htarget_ne.2 rfl)
      all_goals
        simp only [unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Width.bits,
          Scalar.size, Scalar.signed, hmod32, true_and]
        refine ⟨by first | exact wl | (apply Nat.mod_lt; decide), fun t => ?_⟩
      · exact Reaches.bin_to (by
          simp only [Operand.eval_imm, ha, Flat.BinOp.eval, word32]
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wl]
          rw [Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide : 256 < 2 ^ 32)),
            Nat.mod_eq_of_lt (by decide : 2 ^ 8 - 1 < 2 ^ 32),
            Nat.and_two_pow_sub_one_eq_mod,
            ← Nat.mod_mod_of_dvd (Scalar.word Width.w64 ty x) (by decide : 256 ∣ 2 ^ 32),
            hmod32])
      · simp only [show ¬(4 < 4) by decide, ↓reduceIte, word32, Nat.mod_eq_of_lt wl]
        have ha' := ha; rw [word32] at ha'; rw [← ha']; exact Reaches.mov _ t a
      · simp only [show ¬(4 < 4) by decide, ↓reduceIte, word32, Nat.mod_eq_of_lt wl]
        have ha' := ha; rw [word32] at ha'; rw [← ha']; exact Reaches.mov _ t a
    all_goals cases ty
    case not.u64 | not.i64 => exfalso; first | exact hty_ne.1 rfl | exact hty_ne.2 rfl
    case toU64.u8 | toU64.u32 | toU64.i32 | toU64.u64 | toU64.i64 | toU64.usize | toU64.bool =>
      exfalso; exact hout_ne.1 rfl
    case toU8.u64 | toU8.i64 | toU8W.u64 | toU8W.i64 | toUsize.u64 | toUsize.i64 =>
      exfalso; first | exact hty_ne.1 rfl | exact hty_ne.2 rfl
    all_goals
      simp only [word32] at ha
      simp only [Core.UnOp.apply, reduceCtorEq] at h <;> (try split at h) <;>
        (try simp only [reduceCtorEq] at h) <;>
        (try obtain rfl := Option.some.inj h) <;>
        simp only [unResult, valNumber, true_and, word32, unMake] <;>
        simp only [Scalar.size] at hx ⊢
      all_goals
        exact ⟨by omega, fun t => by
          first
          | (rw [← ha]; exact Reaches.mov _ t a)
          | exact Reaches.bin_to (by
              simp only [Operand.eval_imm, ha, Flat.BinOp.eval, word32, Scalar.size]
              first
              | exact xor_mask (w := 32) (k := 8) (by omega) hx
              | exact xor_mask (w := 32) (k := 32) (by omega) hx
              | exact e₃ hx
              | exact mask_ofNat x 8 (by omega))⟩
  · have e₃ : x < 2 → BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 1 = BitVec.ofNat 64 (1 - x) := fun lt =>
      by rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> decide
    have wl : ty.word ⟨64, Or.inr rfl⟩ x < 18446744073709551616 := Scalar.word_lt hx
    cases op
    case conv target =>
      obtain ⟨y, rfl, lt, wy⟩ := Core.UnOp.conv_word h hx
      exact
        ⟨rfl, lt, fun t => by
          have h_wy : target.word ⟨64, Or.inr rfl⟩ y = ty.word ⟨64, Or.inr rfl⟩ x := wy
          rw [unResult, valNumber, h_wy, ← ha]; exact Reaches.mov _ t a⟩
    case convW
      target =>
      have ht : target.hasWrap = true := by
        simp only [Core.UnOp.apply, Bool.and_eq_true] at h;
        split at h <;>
          first
          | exact ‹_ ∧ _›.2
          | cases h
      obtain rfl := Core.UnOp.convW_number h
      cases target <;> simp only [Scalar.hasWrap, Bool.false_eq_true] at ht <;>
        simp only [unResult, valNumber, unMake_convW, Scalar.bytes, Width.bytes, Width.bits,
          Scalar.size, Scalar.signed, true_and] <;>
        refine ⟨Nat.mod_lt _ (by decide), fun t => ?_⟩
      · simp only [show ¬(8 < 8) by decide, ↓reduceIte,
          show ∀ n, Scalar.u64.word ⟨64, Or.inr rfl⟩ n = n from fun _ => rfl, Nat.mod_eq_of_lt wl]
        have ha'' : a.eval st.frame = BitVec.ofNat 64 (ty.word .w64 x % 2 ^ 64) := by
          simpa [Width.w64, Nat.mod_eq_of_lt wl] using ha
        rw [← ha'']; exact Reaches.mov _ t a
      · exact
          Reaches.bin_to
            (by
              simp only [Operand.eval_imm, ha, Flat.BinOp.eval]; exact mask_ofNat _ 8 (by omega))
      · simp only [show ¬(8 < 8) by decide, ↓reduceIte,
          show ∀ n, Scalar.i64.word ⟨64, Or.inr rfl⟩ n = n from fun _ => rfl, Nat.mod_eq_of_lt wl]
        have ha'' : a.eval st.frame = BitVec.ofNat 64 (ty.word .w64 x % 2 ^ 64) := by
          simpa [Width.w64, Nat.mod_eq_of_lt wl] using ha
        rw [← ha'']; exact Reaches.mov _ t a
      · exact
          Reaches.bin_to
            (by
              simp only [Operand.eval_imm, ha, Flat.BinOp.eval]; exact mask_ofNat _ 32 (by omega))
      · refine (Reaches.mov (ctx := ctx) st t a).seq ⟨2, ?_⟩
        have mod32 : ty.word .w64 x % 4294967296 = x % 4294967296 := by
          cases ty <;> dsimp only [Width.w64, Scalar.word, Width.bits] <;>
            first
            | rfl
            | (split
               · rfl
               · simp only [Nat.add_mod, show (2 ^ 64 - 2 ^ 32 : Nat) % 4294967296 = 0 by decide,
                    Nat.add_zero, Nat.mod_mod])
        rw [exec_canonOf_word ctx 0 .i32 t (x % 4294967296) _
            (by simp [ha, Scalar.bytes, Width.bytes, Width.bits,
              Nat.mod_mod_of_dvd _ (by decide : 4294967296 ∣ 2 ^ 64),
              show Scalar.word ⟨64, Or.inr rfl⟩ ty x % 4294967296 = x % 4294967296 from mod32])]
        simpa [Frame.set_set, show (⟨64, Or.inr rfl⟩ : Width) = .w64 from rfl, mod32]
    all_goals cases ty
    case not.i32 =>
      cases h; simp only [Scalar.size] at hx
      exact
        ⟨rfl, by
          simp [valNumber, unResult, Scalar.size]; omega, fun t =>
          Reaches.bin_to
            (by
              have h64 : (⟨64, Or.inr rfl⟩ : Width) = .w64 := rfl
              simpa only [Operand.eval_imm, ha, Flat.BinOp.eval, valNumber, unResult,
                Scalar.size, h64] using not_i32 hx)⟩
    case toU64.i32 | toUsize.i32 |
      toU8W.i32 =>
      simp only [Core.UnOp.apply] at h; (try split at h) <;> cases h; simp only [Scalar.size] at hx
      refine
        ⟨rfl, by
          simp [valNumber, unResult, Scalar.size]; omega, fun t => Reaches.bin_to ?_⟩
      simp only [Operand.eval_imm, ha, Flat.BinOp.eval, valNumber, unResult, Scalar.word]
      (first
        | rw [mask_ofNat _ 32 (by omega)]
        | rw [mask_ofNat _ 8 (by omega)]);
      congr 1; split <;> omega
    case toU8.i32 =>
      simp only [Core.UnOp.apply] at h; split at h <;> cases h; rename_i lt
      refine
        ⟨rfl, by
          simp only [valNumber, unResult, Scalar.size]; exact lt, fun t => ?_⟩
      have hmov := Reaches.mov (ctx := ctx) st t a; rw [ha] at hmov
      simp only [Scalar.word, show x < 2147483648 by omega, ↓reduceIte] at hmov; exact hmov
    all_goals simp only [Scalar.word] at ha wl
    all_goals
      simp only [Core.UnOp.apply, reduceCtorEq] at h <;> (try split at h) <;>
        (try simp only [reduceCtorEq] at h) <;>
        (try obtain rfl := Option.some.inj h) <;>
        simp only [unResult, valNumber, true_and, Scalar.word] <;>
        simp only [Scalar.size, Width.max] at hx ⊢
    all_goals
      exact
        ⟨by omega, fun t => by
          first
          | (rw [← ha]; exact Reaches.mov _ t a)
          |
            exact
              Reaches.bin_to
                (by
                  simp only [Operand.eval_imm, ha, Flat.BinOp.eval];
                  first
                  | exact xor_mask (w := 64) (k := 64) (by omega) hx
                  | exact xor_mask (w := 64) (k := 8) (by omega) hx
                  | exact xor_mask (w := 64) (k := 32) (by omega) hx
                  | exact e₃ hx
                  | exact mask_ofNat x 8 (by omega))⟩

/-- A unary operation simulates: its code computes the Core result, and `toDest` stores it. -/
public theorem un_sim (width : Width) (op : Core.UnOp) (ty : Scalar) (arg : Atom) :
    ExpSim width (.un op ty arg) := by
  intro run low chk st fst out before eval
  have hlow := before.lowered; rw [lowerExp_un] at hlow; delta Millipede.Lower.lowerUn at hlow
  have chkTy : chk.ty = some (.scalar (unResult op ty)) := by
    obtain ⟨-, -, t, typed, eq⟩ := by
      simpa only [Check.typeOf, except_bind_ok, pure, Except.pure, Except.ok.injEq] using
        before.typed
    have ht : t = .scalar (unResult op ty) := by
      cases op with
      | not => cases ty <;> cases typed <;> rfl
      | conv _
      | convW _ =>
        simp only [Check.unTy] at typed; split at typed <;> cases typed; rfl
      | _ =>
        cases typed; rfl
    rw [← eq, ht]
  simp only [Exp.eval, before.inv.runOk.coreWidth] at eval
  cases hx : arg.evalScalar width st.cells ty with
  | none => simp [hx] at eval
  | some x =>
    obtain ⟨v, applied, rfl⟩ := Option.map_eq_some_iff.1 (by simpa [hx] using eval)
    have vx := Atom.evalScalar_eval hx
    have lx := before.inv.tick.atom_lt vx
    by_cases hIn : width.bytes < ty.bytes width <;>
      by_cases hOut : width.bytes < (unResult op ty).bytes width
    · have hw32 : width = .w32 := by
        rcases width.valid with hw | hw
        · cases width; simp only at hw; subst hw; rfl
        · exfalso; cases ty <;>
            simp [Scalar.bytes, Width.bytes, Width.bits, Width.w64, hw] at hIn
      have hty64 : ty = .u64 ∨ ty = .i64 := by
        cases ty <;> simp [Scalar.bytes, Width.bytes, Width.bits, Width.w32, hw32] at hIn ⊢
      have hout64 : unResult op ty = .u64 ∨ unResult op ty = .i64 := by
        cases op with
        | conv target => cases target <;> simp [unResult, Scalar.bytes, Width.bytes, Width.bits, Width.w32, hw32] at hOut ⊢
        | convW target => cases target <;> simp [unResult, Scalar.bytes, Width.bytes, Width.bits, Width.w32, hw32] at hOut ⊢
        | _ => cases ty <;> simp [unResult, Scalar.bytes, Width.bytes, Width.bits, Width.w32, hw32] at hOut ⊢
      subst hw32
      have hInS : low.scope.width.bytes < ty.bytes low.scope.width := by
        rw [before.inv.scopeWidth]; exact hIn
      have hOutS : low.scope.width.bytes < (unResult op ty).bytes low.scope.width := by
        rw [before.inv.scopeWidth]; exact hOut
      have hOutS' : low.scope.width.bytes < Scalar.bytes low.scope.width (match op with
          | .not => ty | .toU64 => .u64 | .toU8 => .u8 | .toU8W => .u8
          | .toUsize => .usize | .conv target => target | .convW target => target) :=
        match op with
        | .not => hOutS | .toU64 => hOutS | .toU8 => hOutS | .toU8W => hOutS
        | .toUsize => hOutS | .conv _ => hOutS | .convW _ => hOutS
      dsimp only at hlow
      simp only [hInS, ↓reduceIte] at hlow
      obtain ⟨⟨c, alo, ahi⟩, mid, h₁, rest⟩ := by
        simpa only [M.bind_ok] using hlow
      obtain ⟨c₂, m₂, h₂, lowCode, hafter⟩ : ∃ c₂ m₂,
          toDestWide low.scope.width (Ty.scalar (unResult op ty)) low.dest (fun rlo rhi =>
            match op with
            | .not => pure (seqs [.bin rlo .bxor alo (.imm 4294967295), .bin rhi .bxor ahi (.imm 4294967295)])
            | _ => pure (seqs [.mov rlo alo, .mov rhi ahi])) mid = .ok (c₂, m₂) ∧
          seqs [.tick 1, c, c₂] = low.code ∧ m₂ = low.after := by
        cases op <;>
          (simp only [unResult] at hOutS;
           simp only [hOutS, ↓reduceIte, M.bind_ok, M.pure_ok, Prod.mk.injEq] at rest;
           obtain ⟨c₂, m₂, h₂, lc, ha⟩ := rest; exact ⟨c₂, m₂, h₂, lc, ha⟩)
      obtain ⟨fst₁, r₁, f₁, halo, hahi⟩ := atomWide_word before.inv.tick h₁ vx hIn
      rw [← lowCode]
      refine before.storesCharged chkTy f₁
        ⟨grows_atomWide _ _ _ _ _ h₁,
          hafter ▸ grows_toDestWide _ _ _ _ (fun _ _ => by cases op <;> exact grows_pure _) _ _ _ h₂⟩
        (by simp) fun ready => ?_
      rw [before.inv.scopeWidth] at h₂
      have lx64 : x < 2 ^ 64 := by rcases hty64 with rfl | rfl <;> simpa [Scalar.size] using lx
      have haloB : ∀ m ∈ operandSlots alo, m < mid.nextSlot :=
        fun m hm => atomWide_below before.inv.tick vx h₁ m (by simp [hm])
      have hahiB : ∀ m ∈ operandSlots ahi, m < mid.nextSlot :=
        fun m hm => atomWide_below before.inv.tick vx h₁ m (by simp [hm])
      have opCase : ∃ n, v = .scalar (unResult op ty) n ∧ n < (unResult op ty).size .w32 ∧
          (∀ rlo rhi (a₀ a₁ : Alloc) mc, mid.nextSlot ≤ rlo → mid.nextSlot ≤ rhi →
            rlo < a₀.nextSlot → rhi < a₀.nextSlot → rlo ≠ rhi →
            ((match op with
            | .not => pure (seqs [.bin rlo .bxor alo (.imm 4294967295), .bin rhi .bxor ahi (.imm 4294967295)])
            | _ => pure (seqs [.mov rlo alo, .mov rhi ahi])) : M Flat.Stmt) a₀ = .ok (mc, a₁) →
            ∃ (fst' : Flat.State _) (charged : Nat), a₀.nextSlot ≤ a₁.nextSlot ∧ a₀.work + charged ≤ a₁.work ∧
              Reaches run.flat mc fst₁ { fst' with cost := fst'.cost + charged } ∧
              (∀ k < a₀.nextSlot, k ≠ rlo → k ≠ rhi → fst'.frame.slots k = fst₁.frame.slots k) ∧
              fst'.frame.dataAddr = fst₁.frame.dataAddr ∧ fst'.mem = fst₁.mem ∧
              fst'.world = fst₁.world ∧ fst'.cost = fst₁.cost ∧
              fst'.frame.slots rlo = BitVec.ofNat 32 (n % 2 ^ 32) ∧
              fst'.frame.slots rhi = BitVec.ofNat 32 (n / 2 ^ 32)) := by
        have hmov : ∀ n, n = x →
            ∀ rlo rhi (a₀ a₁ : Alloc) mc, mid.nextSlot ≤ rlo → mid.nextSlot ≤ rhi →
              rlo < a₀.nextSlot → rhi < a₀.nextSlot → rlo ≠ rhi →
              (pure (seqs [.mov rlo alo, .mov rhi ahi]) : M Flat.Stmt) a₀ = .ok (mc, a₁) →
              ∃ (fst' : Flat.State _) (charged : Nat), a₀.nextSlot ≤ a₁.nextSlot ∧ a₀.work + charged ≤ a₁.work ∧
                Reaches run.flat mc fst₁ { fst' with cost := fst'.cost + charged } ∧
                (∀ k < a₀.nextSlot, k ≠ rlo → k ≠ rhi → fst'.frame.slots k = fst₁.frame.slots k) ∧
                fst'.frame.dataAddr = fst₁.frame.dataAddr ∧ fst'.mem = fst₁.mem ∧
                fst'.world = fst₁.world ∧ fst'.cost = fst₁.cost ∧
                fst'.frame.slots rlo = BitVec.ofNat 32 (n % 2 ^ 32) ∧
                fst'.frame.slots rhi = BitVec.ofNat 32 (n / 2 ^ 32) := by
          intro n hn rlo rhi a₀ a₁ mc hrlo_ge hrhi_ge _ _ hrNe hmc
          subst hn
          obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmc
          have hahi1 : ahi.eval (fst₁.frame.set rlo (alo.eval fst₁.frame)) = BitVec.ofNat Width.w32.bits (n / 2 ^ Width.w32.bits) := by
            cases ahi with
            | imm _ => rw [← hahi]; rfl
            | slot k =>
              have hk := hahiB k (by simp [operandSlots])
              dsimp only [Flat.Operand.eval]
              rw [Frame.set_slots, ite_eq_right_iff.mpr fun h => absurd h (by omega)]
              exact hahi
          have hr1 := Reaches.mov (ctx := run.flat) fst₁ rlo alo
          have hr2 := Reaches.mov (ctx := run.flat) { fst₁ with frame := fst₁.frame.set rlo (alo.eval fst₁.frame) } rhi ahi
          rw [halo] at hr1 hr2 hahi1
          rw [hahi1] at hr2
          let f' := (fst₁.frame.set rlo (BitVec.ofNat Width.w32.bits (n % 2 ^ Width.w32.bits))).set
            rhi (BitVec.ofNat Width.w32.bits (n / 2 ^ Width.w32.bits))
          refine ⟨{ fst₁ with frame := f' }, 0, Nat.le_refl _, by omega,
            by simpa [seqs, f', Width.bits, Width.w32] using hr1.seq hr2,
            fun k _ h1 h2 => by simp [f', Frame.set_slots, h1, h2], rfl, rfl, rfl, rfl,
            by simp [f', Frame.set_slots, hrNe, Width.bits, Width.w32],
            by simp [f', Frame.set_slots, Width.bits, Width.w32]⟩
        cases op with
        | not =>
          rcases hty64 with rfl | rfl <;>
            (simp only [Core.UnOp.apply] at applied; cases applied)
          all_goals
            refine ⟨2 ^ 64 - 1 - x, rfl, by simp [unResult, Scalar.size]; omega,
              fun rlo rhi a₀ a₁ mc hrlo_ge _ _ _ hrNe hmc => ?_⟩
            obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmc
            have h1 : (BitVec.ofNat 32 (x % 2 ^ 32) ^^^ BitVec.ofNat 32 4294967295) =
                BitVec.ofNat 32 ((2 ^ 64 - 1 - x) % 2 ^ 32) := by
              rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl,
                xor_mask (w := 32) (k := 32) (by omega) (Nat.mod_lt _ (by decide))]
              congr 1; omega
            have h2 : (BitVec.ofNat 32 (x / 2 ^ 32) ^^^ BitVec.ofNat 32 4294967295) =
                BitVec.ofNat 32 ((2 ^ 64 - 1 - x) / 2 ^ 32) := by
              rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl,
                xor_mask (w := 32) (k := 32) (by omega) (by omega)]
              congr 1; omega
            have hahi1 : ahi.eval (fst₁.frame.set rlo (BitVec.ofNat 32 ((2 ^ 64 - 1 - x) % 2 ^ 32))) =
                BitVec.ofNat 32 (x / 2 ^ 32) := by
              have hahi' : ahi.eval fst₁.frame = BitVec.ofNat 32 (x / 2 ^ 32) := hahi
              rw [← hahi']; cases ahi with | imm _ => rfl | slot k =>
                have hk := hahiB k (by simp [operandSlots])
                dsimp only [Flat.Operand.eval]
                erw [Frame.set_slots]
                simp [show k ≠ rlo by omega, show rlo ≠ k by omega]
            have hr1 := Reaches.bin_to (ctx := run.flat) (st := fst₁) (t := rlo) (op := .bxor)
              (lhs := alo) (rhs := .imm 4294967295)
              (v := BitVec.ofNat Width.w32.bits ((2 ^ 64 - 1 - x) % 2 ^ Width.w32.bits))
              (by
                dsimp only [Flat.BinOp.eval, Operand.eval_imm]
                simp only [Width.bits, Width.w32] at halo ⊢
                rw [halo]; exact h1)
            have hr2 := Reaches.bin_to (ctx := run.flat)
              (st := { fst₁ with frame := fst₁.frame.set rlo (BitVec.ofNat 32 ((2 ^ 64 - 1 - x) % 2 ^ 32)) })
              (t := rhi) (op := .bxor) (lhs := ahi) (rhs := .imm 4294967295)
              (v := BitVec.ofNat Width.w32.bits ((2 ^ 64 - 1 - x) / 2 ^ Width.w32.bits))
              (by
                dsimp only [Flat.BinOp.eval, Operand.eval_imm]
                simp only [Width.bits, Width.w32] at hahi1 ⊢
                rw [hahi1]; exact h2)
            let f' := (fst₁.frame.set rlo (BitVec.ofNat Width.w32.bits ((2 ^ 64 - 1 - x) % 2 ^ Width.w32.bits))).set
              rhi (BitVec.ofNat Width.w32.bits ((2 ^ 64 - 1 - x) / 2 ^ Width.w32.bits))
            refine ⟨{ fst₁ with frame := f' }, 0, Nat.le_refl _, by omega,
              by simpa [seqs, f', Width.bits, Width.w32] using hr1.seq hr2,
              fun k _ h1' h2' => by simp [f', Frame.set_slots, h1', h2'], rfl, rfl, rfl, rfl,
              by simp [f', Frame.set_slots, hrNe, Width.bits, Width.w32],
              by simp [f', Frame.set_slots, Width.bits, Width.w32]⟩
        | toU64 =>
          rcases hty64 with rfl | rfl
          · cases applied
            exact ⟨x, rfl, lx64, hmov x rfl⟩
          · simp only [Core.UnOp.apply, Scalar.toInt, Scalar.size, decide_eq_true_eq] at applied
            cases applied
            exact ⟨x, rfl, by simp [unResult, Scalar.size]; omega, hmov x rfl⟩
        | conv target =>
          obtain ⟨y, rfl, lt, wy⟩ := Core.UnOp.conv_word applied lx
          have hyx : y = x := by
            rcases hty64 with rfl | rfl <;> rcases hout64 with h | h <;>
              (simp only [unResult] at h; subst h) <;>
              simpa [Scalar.word] using wy
          subst hyx
          exact ⟨y, rfl, lt, fun rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5' hmc =>
            hmov y rfl rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5' (by cases target <;> exact hmc)⟩
        | convW target =>
          have h_eq : v = .scalar target x ∧ x < target.size .w32 := by
            rcases hty64 with rfl | rfl <;> rcases hout64 with h | h <;>
              (simp only [unResult] at h; subst h) <;>
              simp only [Core.UnOp.apply, Scalar.hasWrap, Bool.and_true, Scalar.toInt, Scalar.size,
                Scalar.ofInt, Scalar.signed] at applied <;>
              cases applied
            all_goals
              first
              | exact ⟨rfl, lx64⟩
              | (refine ⟨?_, lx64⟩; congr 1; (try split) <;> omega)
          exact ⟨x, h_eq.1, h_eq.2, fun rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5' hmc =>
            hmov x rfl rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5' (by cases target <;> exact hmc)⟩
        | toU8 | toU8W | toUsize =>
          exfalso; rcases hout64 with h | h <;> simp [unResult] at h
      obtain ⟨n, rfl, hnLt, hmakes⟩ := opCase
      have hadmits : Ty.admits .w32 (.scalar (unResult op ty)) (.scalar (unResult op ty) n) = true := by
        simp [Ty.admits, hnLt]
      obtain ⟨fst₂, charged, wle, reach₂, stored⟩ :=
        toDestWide_stored ready hOut hadmits hmakes (hafter ▸ h₂)
      have hw : charged ≤ low.after.work :=
        Nat.le_trans (Nat.le_add_left _ _) wle
      exact ⟨fst₂, charged, hw, r₁.seq reach₂, stored⟩
    · have hw32 : width = .w32 := by
        rcases width.valid with hw | hw
        · cases width; simp only at hw; subst hw; rfl
        · exfalso; cases ty <;>
            simp [Scalar.bytes, Width.bytes, Width.bits, Width.w64, hw] at hIn
      have hty64 : ty = .u64 ∨ ty = .i64 := by
        cases ty <;> simp [Scalar.bytes, Width.bytes, Width.bits, Width.w32, hw32] at hIn ⊢
      have houtSmall : (unResult op ty).bytes .w32 ≤ 4 := by
        have h4 : width.bytes = 4 := by rw [hw32]; rfl
        rw [← hw32, ← h4]; exact Nat.le_of_not_lt hOut
      have hout_ne : unResult op ty ≠ .u64 ∧ unResult op ty ≠ .i64 :=
        ⟨fun eq => by rw [eq] at houtSmall; revert houtSmall; decide,
         fun eq => by rw [eq] at houtSmall; revert houtSmall; decide⟩
      subst hw32
      have hInS : low.scope.width.bytes < ty.bytes low.scope.width := by
        rw [before.inv.scopeWidth]; exact hIn
      have hOutS : ¬(low.scope.width.bytes < (unResult op ty).bytes low.scope.width) := by
        rw [before.inv.scopeWidth]; exact hOut
      have hOutS' : ¬(low.scope.width.bytes < Scalar.bytes low.scope.width (match op with
          | .not => ty | .toU64 => .u64 | .toU8 => .u8 | .toU8W => .u8
          | .toUsize => .usize | .conv target => target | .convW target => target)) :=
        match op with
        | .not => hOutS | .toU64 => hOutS | .toU8 => hOutS | .toU8W => hOutS
        | .toUsize => hOutS | .conv _ => hOutS | .convW _ => hOutS
      dsimp only at hlow
      simp only [hInS, ↓reduceIte] at hlow
      obtain ⟨⟨c, alo, ahi⟩, mid, h₁, rest⟩ := by
        simpa only [M.bind_ok] using hlow
      obtain ⟨c₂, m₂, h₂, lowCode, hafter⟩ : ∃ c₂ m₂,
          toDest low.scope.width (Ty.scalar (unResult op ty)) low.dest (fun t =>
            match op with
            | .toU8W => .bin t .band alo (.imm 255)
            | .convW target =>
              if target.bytes low.scope.width < low.scope.width.bytes then
                if target.signed then .seq (.mov t alo) (canonOf low.scope.width target t)
                else .bin t .band alo (.imm (target.size low.scope.width - 1))
              else .mov t alo
            | _ => .mov t alo) mid = .ok (c₂, m₂) ∧
          seqs [.tick 1, c, c₂] = low.code ∧ m₂ = low.after := by
        cases op <;>
          (simp only [unResult] at hOutS;
           simp only [hOutS, ↓reduceIte, M.bind_ok, M.pure_ok, Prod.mk.injEq] at rest;
           obtain ⟨c₂, m₂, h₂, lc, ha⟩ := rest; exact ⟨c₂, m₂, h₂, lc, ha⟩)
      obtain ⟨fst₁, r₁, f₁, halo, _⟩ := atomWide_word before.inv.tick h₁ vx hIn
      rw [← lowCode]
      refine before.stores chkTy f₁
        ⟨grows_atomWide _ _ _ _ _ h₁, hafter ▸ grows_toDest _ _ _ _ _ _ _ h₂⟩
        (by simp) fun ready => ?_
      rw [before.inv.scopeWidth] at h₂
      have lx64 : x < 2 ^ 64 := by rcases hty64 with rfl | rfl <;> simpa [Scalar.size] using lx
      have word32 : ∀ (s : Scalar) (n : Nat), s.word .w32 n = n := fun s n => by
        cases s <;> simp [Scalar.word, Width.bits, Width.w32]
      let makeNarrow : UnOp → Flat.Operand → Nat → Flat.Stmt := fun op alo t =>
        match op with
        | .toU8W => .bin t .band alo (.imm 255)
        | .convW target =>
          if target.bytes .w32 < 4 then
            if target.signed then .seq (.mov t alo) (canonOf .w32 target t)
            else .bin t .band alo (.imm (target.size .w32 - 1))
          else .mov t alo
        | _ => .mov t alo
      have opCase : ∃ n, v = .scalar (unResult op ty) n ∧ n < (unResult op ty).size .w32 ∧
          ∀ t, Reaches run.flat (makeNarrow op alo t) fst₁
            { fst₁ with frame := fst₁.frame.set t (BitVec.ofNat 32 ((unResult op ty).word .w32 n)) } := by
        cases op with
        | toU8 =>
          rcases hty64 with rfl | rfl
          · simp only [Core.UnOp.apply, decide_eq_true_eq] at applied
            split at applied <;> cases applied
            rename_i hlt
            refine ⟨x, rfl, hlt, fun t => ?_⟩
            simp only [Width.bits, Width.w32, Nat.mod_eq_of_lt (by omega : x < 2 ^ 32)] at halo
            dsimp only [makeNarrow]; rw [word32, ← halo]; exact Reaches.mov _ t alo
          · simp only [Core.UnOp.apply, Scalar.fits, Scalar.toInt, Scalar.size, Scalar.minInt,
              Scalar.maxInt, Scalar.ofInt, Scalar.signed, decide_eq_true_eq] at applied
            split at applied <;> cases applied
            rename_i hfit
            have hlt : x < 256 := by omega
            refine ⟨x, by congr 1, hlt, fun t => ?_⟩
            simp only [Width.bits, Width.w32, Nat.mod_eq_of_lt (by omega : x < 2 ^ 32)] at halo
            dsimp only [makeNarrow]; rw [word32, ← halo]; exact Reaches.mov _ t alo
        | toU8W =>
          rcases hty64 with rfl | rfl
          · cases applied
            refine ⟨x % 256, rfl, Nat.mod_lt _ (by decide), fun t => Reaches.bin_to ?_⟩
            rw [word32]
            simp only [Operand.eval_imm, halo, Flat.BinOp.eval, unResult]
            simp only [Width.bits, Width.w32]
            apply BitVec.eq_of_toNat_eq
            erw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            simp only [Nat.mod_eq_of_lt (by decide : 255 < 2 ^ 32),
              Nat.mod_eq_of_lt (Nat.mod_lt x (by decide : 0 < 2 ^ 32)),
              Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt x (by decide : 0 < 256)) (by decide : 256 < 2 ^ 32))]
            rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
              Nat.mod_mod_of_dvd x (by decide : 256 ∣ 2 ^ 32)]
          · cases applied
            refine ⟨x % 256, rfl, Nat.mod_lt _ (by decide), fun t => Reaches.bin_to ?_⟩
            rw [word32]
            simp only [Operand.eval_imm, halo, Flat.BinOp.eval, unResult]
            simp only [Width.bits, Width.w32]
            apply BitVec.eq_of_toNat_eq
            erw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
            simp only [Nat.mod_eq_of_lt (by decide : 255 < 2 ^ 32),
              Nat.mod_eq_of_lt (Nat.mod_lt x (by decide : 0 < 2 ^ 32)),
              Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt x (by decide : 0 < 256)) (by decide : 256 < 2 ^ 32))]
            rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
              Nat.mod_mod_of_dvd x (by decide : 256 ∣ 2 ^ 32)]
        | toUsize =>
          rcases hty64 with rfl | rfl
          · simp only [Core.UnOp.apply, Scalar.size, decide_eq_true_eq] at applied
            split at applied <;> cases applied
            rename_i hlt
            have hlt' : x < 2 ^ 32 := by simp [Width.max, Width.w32] at hlt; omega
            refine ⟨x, rfl, by simpa [unResult, Scalar.size, Width.bits, Width.w32] using hlt', fun t => ?_⟩
            try simp only [Width.bits, Width.w32] at halo
            rw [Nat.mod_eq_of_lt hlt'] at halo
            dsimp only [makeNarrow]; rw [word32, ← halo]; exact Reaches.mov _ t alo
          · simp only [Core.UnOp.apply] at applied
            split at applied <;> cases applied
            rename_i hfit
            simp [Scalar.fits, Scalar.toInt, Scalar.size, Scalar.minInt,
              Scalar.maxInt, Scalar.signed, Width.bits, Width.w32, Width.max] at hfit
            have hlt' : x < 2 ^ 32 := by
              by_cases hneg : 2 ^ 64 ≤ 2 * x <;> (try simp [hneg] at hfit) <;> omega
            refine ⟨x, by simp [unResult, Scalar.ofInt, Scalar.toInt, Scalar.size, Scalar.signed, Nat.mod_eq_of_lt hlt'],
              by simpa [unResult, Scalar.size, Width.bits, Width.w32] using hlt', fun t => ?_⟩
            try simp only [Width.bits, Width.w32] at halo
            rw [Nat.mod_eq_of_lt hlt'] at halo
            dsimp only [makeNarrow]; rw [word32, ← halo]; exact Reaches.mov _ t alo
        | conv target =>
          have htarget_ne : target ≠ .u64 ∧ target ≠ .i64 := hout_ne
          cases target with
          | u64 | i64 => exfalso; first | exact htarget_ne.1 rfl | exact htarget_ne.2 rfl
          | u8 | u32 | usize | i32 | bool =>
            rcases hty64 with rfl | rfl <;>
              simp only [Core.UnOp.apply, Scalar.fits, Scalar.toInt, Scalar.size, Scalar.minInt,
                Scalar.maxInt, Scalar.ofInt, Scalar.signed, bne_iff_ne, Bool.and_eq_true,
                Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at applied <;>
              (try split at applied) <;> (try split at applied) <;> cases applied
            all_goals
              refine ⟨_, rfl, by simp [unResult, Scalar.size, Width.bits, Width.w32]; omega, fun t => ?_⟩
              dsimp only [makeNarrow]; rw [word32]
              have hr := Reaches.mov (ctx := run.flat) fst₁ t alo
              rw [halo] at hr
              simp only [Width.bits, Width.w32] at hr ⊢
              refine (fun {a b : Word 32} (h : a = b)
                  (r : Reaches run.flat (.mov t alo) fst₁ { fst₁ with frame := fst₁.frame.set t a }) =>
                @Eq.subst (Word 32)
                  (fun v => Reaches run.flat (.mov t alo) fst₁ { fst₁ with frame := fst₁.frame.set t v })
                  a b h r) ?_ hr
              congr 1; (try simp only [← Int.ofNat_emod, Int.toNat_natCast]); try ((try split) <;> omega)
        | convW target =>
          have htarget_ne : target ≠ .u64 ∧ target ≠ .i64 := hout_ne
          cases target with
          | u64 | i64 => exfalso; first | exact htarget_ne.1 rfl | exact htarget_ne.2 rfl
          | bool => simp [Core.UnOp.apply, Scalar.hasWrap] at applied
          | u8 =>
            rcases hty64 with rfl | rfl <;>
              simp only [Core.UnOp.apply, Scalar.hasWrap, Bool.and_true, Scalar.toInt, Scalar.size,
                Scalar.ofInt, Scalar.signed] at applied <;> cases applied
            · refine ⟨x % 256, rfl, Nat.mod_lt _ (by decide), fun t => Reaches.bin_to ?_⟩
              rw [word32]
              simp only [Operand.eval_imm, halo, Flat.BinOp.eval, Scalar.size, unResult]
              simp only [Width.bits, Width.w32]
              apply BitVec.eq_of_toNat_eq
              erw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
              simp only [Nat.mod_eq_of_lt (by decide : 256 - 1 < 2 ^ 32),
                Nat.mod_eq_of_lt (Nat.mod_lt x (by decide : 0 < 2 ^ 32)),
                Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt x (by decide : 0 < 256)) (by decide : 256 < 2 ^ 32))]
              rw [show (256 - 1 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
                Nat.mod_mod_of_dvd x (by decide : 256 ∣ 2 ^ 32)]
            · refine ⟨_, rfl, by simp [unResult, Scalar.size]; omega, fun t => Reaches.bin_to ?_⟩
              rw [word32]
              simp only [Operand.eval_imm, halo, Flat.BinOp.eval, Scalar.size, unResult]
              simp only [Width.bits, Width.w32]
              apply BitVec.eq_of_toNat_eq
              erw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
              simp only [Nat.mod_eq_of_lt (by decide : 256 - 1 < 2 ^ 32),
                Nat.mod_eq_of_lt (Nat.mod_lt x (by decide : 0 < 2 ^ 32))]
              have hdvd : ∀ k, (k % 2 ^ 32) % 256 = k % 256 := fun k => Nat.mod_mod_of_dvd k (by decide)
              rw [show (256 - 1 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, hdvd]
              simp only [Bool.true_and, decide_eq_true_eq]
              split <;> omega
          | u32 | usize | i32 =>
            rcases hty64 with rfl | rfl <;>
              simp only [Core.UnOp.apply, Scalar.hasWrap, Bool.and_true, Scalar.toInt, Scalar.size,
                Scalar.ofInt, Scalar.signed] at applied <;> cases applied <;>
              refine ⟨_, rfl, by simp [unResult, Scalar.size]; first | apply Nat.mod_lt; decide | exact Int.toNat_lt (by omega) | omega, fun t => ?_⟩ <;>
              (simp only [Scalar.bytes, Width.bytes, show ¬(4 < 4) by decide, ↓reduceIte, word32, makeNarrow];
               have hmov := Reaches.mov (ctx := run.flat) fst₁ t alo
               rw [halo] at hmov
               simp only [Width.bits, Width.w32] at hmov ⊢
               refine (fun {a b : Word 32} (h : a = b)
                   (r : Reaches run.flat (.mov t alo) fst₁ { fst₁ with frame := fst₁.frame.set t a }) =>
                 @Eq.subst (Word 32)
                   (fun v => Reaches run.flat (.mov t alo) fst₁ { fst₁ with frame := fst₁.frame.set t v })
                   a b h r) ?_ hmov
               congr 1; (try simp only [← Int.ofNat_emod, Int.toNat_natCast]); try ((try split) <;> omega))
        | not =>
          exfalso; rcases hout_ne with ⟨h1, h2⟩
          rcases hty64 with rfl | rfl <;> simp [unResult] at h1 h2
        | toU64 =>
          exfalso; exact hout_ne.1 rfl
      obtain ⟨n, rfl, hnLt, hmakes⟩ := opCase
      have h₂' : toDest .w32 (.scalar (unResult op ty)) low.dest (makeNarrow op alo) mid = .ok (c₂, low.after) := by
        cases op <;> (simp only [Width.bytes, Width.w32] at h₂; rw [hafter] at h₂; exact h₂)
      obtain ⟨fst₂, reach₂, stored⟩ :=
        toDest_stored ready (word := (unResult op ty).word .w32 n)
          (v := .scalar (unResult op ty) n) (by simp [Ty.admits, hnLt])
          (by simp [wordOf, Nat.le_of_not_lt hOut])
          hmakes h₂'
      exact ⟨fst₂, r₁.seq reach₂, stored⟩
    · have hw32 : width = .w32 := by
        rcases width.valid with hw | hw
        · cases width; simp only at hw; subst hw; rfl
        · exfalso; cases op with
          | conv target => cases target <;> simp [unResult, Scalar.bytes, Width.bytes, Width.bits, Width.w64, hw] at hOut
          | convW target => cases target <;> simp [unResult, Scalar.bytes, Width.bytes, Width.bits, Width.w64, hw] at hOut
          | _ => cases ty <;> simp [unResult, Scalar.bytes, Width.bytes, Width.bits, Width.w64, hw] at hOut
      have htySmall : ty.bytes .w32 ≤ 4 := by
        have h4 : width.bytes = 4 := by rw [hw32]; rfl
        rw [← hw32, ← h4]; exact Nat.le_of_not_lt hIn
      have hout64 : unResult op ty = .u64 ∨ unResult op ty = .i64 := by
        cases op with
        | conv target => cases target <;> simp [unResult, Scalar.bytes, Width.bytes, Width.bits, Width.w32, hw32] at hOut ⊢
        | convW target => cases target <;> simp [unResult, Scalar.bytes, Width.bytes, Width.bits, Width.w32, hw32] at hOut ⊢
        | _ => cases ty <;> simp [unResult, Scalar.bytes, Width.bytes, Width.bits, Width.w32, hw32] at hOut ⊢
      subst hw32
      have hInS : ¬(low.scope.width.bytes < ty.bytes low.scope.width) := by
        rw [before.inv.scopeWidth]; exact hIn
      have hOutS : low.scope.width.bytes < (unResult op ty).bytes low.scope.width := by
        rw [before.inv.scopeWidth]; exact hOut
      have hOutS' : low.scope.width.bytes < Scalar.bytes low.scope.width (match op with
          | .not => ty | .toU64 => .u64 | .toU8 => .u8 | .toU8W => .u8
          | .toUsize => .usize | .conv target => target | .convW target => target) :=
        match op with
        | .not => hOutS | .toU64 => hOutS | .toU8 => hOutS | .toU8W => hOutS
        | .toUsize => hOutS | .conv _ => hOutS | .convW _ => hOutS
      dsimp only at hlow
      simp only [hInS, ↓reduceIte] at hlow
      obtain ⟨⟨c, a⟩, mid, h₁, rest⟩ := by
        simpa only [M.bind_ok] using hlow
      obtain ⟨c₂, m₂, h₂, lowCode, hafter⟩ : ∃ c₂ m₂,
          toDestWide low.scope.width (Ty.scalar (unResult op ty)) low.dest (fun rlo rhi =>
            match op with
            | .toU64 => pure (seqs [.mov rlo a, .mov rhi (.imm 0)])
            | _ =>
              if ty == .i32 then pure (seqs [.mov rlo a, .bin rhi .sar a (.imm 31)])
              else pure (seqs [.mov rlo a, .mov rhi (.imm 0)])) mid = .ok (c₂, m₂) ∧
          seqs [.tick 1, c, c₂] = low.code ∧ m₂ = low.after := by
        cases op <;>
          (simp only [unResult] at hOutS;
           simp only [hOutS, ↓reduceIte, M.bind_ok, M.pure_ok, Prod.mk.injEq] at rest;
           obtain ⟨c₂, m₂, h₂, lc, ha⟩ := rest; exact ⟨c₂, m₂, h₂, lc, ha⟩)
      obtain ⟨fuel, fst₁, exec₁, fresh, aw⟩ := atomOperand_word before.inv.tick h₁ vx
      rw [← lowCode]
      refine before.storesCharged chkTy fresh
        ⟨grows_atomOperand _ _ _ _ _ h₁,
          hafter ▸ grows_toDestWide _ _ _ _ (fun _ _ => by cases op <;> first | exact grows_pure _ | (by_cases h : ty == .i32 <;> simp [h, grows_pure])) _ _ _ h₂⟩
        (by simp) fun ready => ?_
      rw [before.inv.scopeWidth] at h₂
      have word32 : ∀ (s : Scalar) (n : Nat), s.word .w32 n = n := fun s n => by
        cases s <;> simp [Scalar.word, Width.bits, Width.w32]
      rw [word32] at aw
      have lx32 : x < 2 ^ 32 := by
        cases ty <;> simp [Scalar.bytes, Width.bytes] at htySmall <;> simp [Scalar.size, Width.bits, Width.w32] at lx <;> omega
      have opCase : ∃ n, v = .scalar (unResult op ty) n ∧ n < (unResult op ty).size .w32 ∧
          (∀ rlo rhi (a₀ a₁ : Alloc) mc, mid.nextSlot ≤ rlo → mid.nextSlot ≤ rhi →
            rlo < a₀.nextSlot → rhi < a₀.nextSlot → rlo ≠ rhi →
            ((match op with
            | .toU64 => pure (seqs [.mov rlo a, .mov rhi (.imm 0)])
            | _ =>
              if ty == .i32 then pure (seqs [.mov rlo a, .bin rhi .sar a (.imm 31)])
              else pure (seqs [.mov rlo a, .mov rhi (.imm 0)])) : M Flat.Stmt) a₀ = .ok (mc, a₁) →
            ∃ (fst' : Flat.State _) (charged : Nat), a₀.nextSlot ≤ a₁.nextSlot ∧ a₀.work + charged ≤ a₁.work ∧
              Reaches run.flat mc fst₁ { fst' with cost := fst'.cost + charged } ∧
              (∀ k < a₀.nextSlot, k ≠ rlo → k ≠ rhi → fst'.frame.slots k = fst₁.frame.slots k) ∧
              fst'.frame.dataAddr = fst₁.frame.dataAddr ∧ fst'.mem = fst₁.mem ∧
              fst'.world = fst₁.world ∧ fst'.cost = fst₁.cost ∧
              fst'.frame.slots rlo = BitVec.ofNat 32 (n % 2 ^ 32) ∧
              fst'.frame.slots rhi = BitVec.ofNat 32 (n / 2 ^ 32)) := by
        have hzero : ∀ n, n < 2 ^ 32 → n = x →
            ∀ rlo rhi (a₀ a₁ : Alloc) mc, mid.nextSlot ≤ rlo → mid.nextSlot ≤ rhi →
              rlo < a₀.nextSlot → rhi < a₀.nextSlot → rlo ≠ rhi →
              (pure (seqs [.mov rlo a, .mov rhi (.imm 0)]) : M Flat.Stmt) a₀ = .ok (mc, a₁) →
              ∃ (fst' : Flat.State _) (charged : Nat), a₀.nextSlot ≤ a₁.nextSlot ∧ a₀.work + charged ≤ a₁.work ∧
                Reaches run.flat mc fst₁ { fst' with cost := fst'.cost + charged } ∧
                (∀ k < a₀.nextSlot, k ≠ rlo → k ≠ rhi → fst'.frame.slots k = fst₁.frame.slots k) ∧
                fst'.frame.dataAddr = fst₁.frame.dataAddr ∧ fst'.mem = fst₁.mem ∧
                fst'.world = fst₁.world ∧ fst'.cost = fst₁.cost ∧
                fst'.frame.slots rlo = BitVec.ofNat 32 (n % 2 ^ 32) ∧
                fst'.frame.slots rhi = BitVec.ofNat 32 (n / 2 ^ 32) := by
          intro n hn hnx rlo rhi a₀ a₁ mc _ _ _ _ hrNe hmc
          subst hnx
          obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmc
          have hr1 := Reaches.mov (ctx := run.flat) fst₁ rlo a
          have hr2 := Reaches.mov (ctx := run.flat) { fst₁ with frame := fst₁.frame.set rlo (a.eval fst₁.frame) } rhi (.imm 0)
          rw [aw] at hr1 hr2
          let f' := (fst₁.frame.set rlo (BitVec.ofNat Width.w32.bits (n % 2 ^ Width.w32.bits))).set
            rhi (BitVec.ofNat Width.w32.bits (n / 2 ^ Width.w32.bits))
          refine ⟨{ fst₁ with frame := f' }, 0, Nat.le_refl _, by omega,
            by simpa [seqs, f', Width.bits, Width.w32, Nat.mod_eq_of_lt hn, Nat.div_eq_of_lt hn] using hr1.seq hr2,
            fun k _ h1 h2 => by simp [f', Frame.set_slots, h1, h2], rfl, rfl, rfl, rfl,
            by simp [f', Frame.set_slots, hrNe, Width.bits, Width.w32, Nat.mod_eq_of_lt hn],
            by simp [f', Frame.set_slots, Width.bits, Width.w32, Nat.div_eq_of_lt hn]⟩
        have hsign : ∀ n, (x < 2 ^ 31 ∧ n = x ∨ 2 ^ 31 ≤ x ∧ n = 2 ^ 64 - 2 ^ 32 + x) →
            ∀ rlo rhi (a₀ a₁ : Alloc) mc, mid.nextSlot ≤ rlo → mid.nextSlot ≤ rhi →
              rlo < a₀.nextSlot → rhi < a₀.nextSlot → rlo ≠ rhi →
              (pure (seqs [.mov rlo a, .bin rhi .sar a (.imm 31)]) : M Flat.Stmt) a₀ = .ok (mc, a₁) →
              ∃ (fst' : Flat.State _) (charged : Nat), a₀.nextSlot ≤ a₁.nextSlot ∧ a₀.work + charged ≤ a₁.work ∧
                Reaches run.flat mc fst₁ { fst' with cost := fst'.cost + charged } ∧
                (∀ k < a₀.nextSlot, k ≠ rlo → k ≠ rhi → fst'.frame.slots k = fst₁.frame.slots k) ∧
                fst'.frame.dataAddr = fst₁.frame.dataAddr ∧ fst'.mem = fst₁.mem ∧
                fst'.world = fst₁.world ∧ fst'.cost = fst₁.cost ∧
                fst'.frame.slots rlo = BitVec.ofNat 32 (n % 2 ^ 32) ∧
                fst'.frame.slots rhi = BitVec.ofNat 32 (n / 2 ^ 32) := by
          intro n hnx rlo rhi a₀ a₁ mc hrlo_ge _ _ _ hrNe hmc
          obtain ⟨rfl, rfl⟩ := M.pure_ok.1 hmc
          have ha1 : a.eval (fst₁.frame.set rlo (a.eval fst₁.frame)) = BitVec.ofNat 32 x := by
            simp only [Width.bits, Width.w32] at aw
            rw [← aw]; cases a with | imm _ => rfl | slot k =>
              have hk : k < mid.nextSlot := atomOperand_below before.inv.tick h₁
              simp only [Flat.Operand.eval, Frame.set_slots, show k ≠ rlo by omega, ↓reduceIte]
          have hsar : BitVec.sshiftRight (BitVec.ofNat 32 x) 31 = BitVec.ofNat 32 (n / 2 ^ 32) := by
            apply BitVec.eq_of_toNat_eq
            rcases hnx with ⟨hlt, hn⟩ | ⟨hge, hn⟩
            · rw [hn]
              have hmsb : (BitVec.ofNat 32 x).msb = false := by
                simp [BitVec.msb_eq_toNat, Nat.mod_eq_of_lt lx32]; omega
              simp [BitVec.toNat_sshiftRight, BitVec.toNat_ofNat, hmsb,
                Nat.mod_eq_of_lt lx32, Nat.div_eq_of_lt lx32, Nat.shiftRight_eq_div_pow]
              omega
            · rw [hn]
              have hmsb : (BitVec.ofNat 32 x).msb = true := by
                simp [BitVec.msb_eq_toNat, Nat.mod_eq_of_lt lx32]; omega
              have hdiv : (2 ^ 64 - 2 ^ 32 + x) / 2 ^ 32 = 2 ^ 32 - 1 := by omega
              rw [hdiv]
              simp [BitVec.toNat_sshiftRight, BitVec.toNat_ofNat, hmsb, Nat.mod_eq_of_lt lx32]
              omega
          have hr1 := Reaches.mov (ctx := run.flat) fst₁ rlo a
          have hr2 := Reaches.bin_to (ctx := run.flat)
            (st := { fst₁ with frame := fst₁.frame.set rlo (a.eval fst₁.frame) })
            (t := rhi) (op := .sar) (lhs := a) (rhs := .imm 31)
            (v := BitVec.ofNat Width.w32.bits (n / 2 ^ Width.w32.bits))
            (by
              dsimp only [Flat.BinOp.eval, Operand.eval_imm]
              simp only [Width.bits, Width.w32] at ha1 ⊢
              rw [ha1, BitVec.toNat_ofNat]
              simpa using hsar)
          rw [aw] at hr1 hr2
          have hnmod : n % 2 ^ 32 = x := by rcases hnx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
          let f' := (fst₁.frame.set rlo (BitVec.ofNat Width.w32.bits (n % 2 ^ Width.w32.bits))).set
            rhi (BitVec.ofNat Width.w32.bits (n / 2 ^ Width.w32.bits))
          have hexec : Reaches run.flat (seqs [.mov rlo a, .bin rhi .sar a (.imm 31)]) fst₁
              { fst₁ with frame := f', cost := fst₁.cost + 0 } := by
            simpa [seqs, f', Width.bits, Width.w32, hnmod] using hr1.seq hr2
          refine ⟨{ fst₁ with frame := f' }, 0, Nat.le_refl _, by omega, hexec,
            fun k _ h1' h2' => by simp [f', Frame.set_slots, h1', h2'], rfl, rfl, rfl, rfl,
            by simp [f', Frame.set_slots, hrNe, Width.bits, Width.w32, hnmod],
            by simp [f', Frame.set_slots, Width.bits, Width.w32]⟩
        cases op with
        | toU64 =>
          cases ty with
          | u64 | i64 => exfalso; simp [Scalar.bytes, Width.bytes] at htySmall
          | i32 =>
            simp only [Core.UnOp.apply, Scalar.toInt, Scalar.size, decide_eq_true_eq] at applied
            cases applied
            exact ⟨x, rfl, by simp [unResult, Scalar.size]; omega, hzero x (by omega) rfl⟩
          | u8 | u32 | usize | bool =>
            simp only [Core.UnOp.apply] at applied
            cases applied
            exact ⟨x, rfl, by simp [unResult, Scalar.size]; omega, hzero x lx32 rfl⟩
        | conv target =>
          rcases hout64 with h | h <;> (simp only [unResult] at h; subst h)
          all_goals
            cases ty with
            | u64 | i64 => exfalso; simp [Scalar.bytes, Width.bytes] at htySmall
            | i32 =>
              simp only [Core.UnOp.apply] at applied
              split at applied <;> cases applied
              rename_i hfit
              simp only [Scalar.fits, Scalar.toInt, Scalar.size, Scalar.minInt,
                Scalar.maxInt, Scalar.signed, bne_iff_ne, Bool.and_eq_true,
                decide_eq_true_eq] at hfit
              by_cases hlt : x < 2 ^ 31
              · refine ⟨x, by
                    simp only [unResult, Scalar.ofInt, Scalar.toInt, Scalar.size, Scalar.signed,
                      Width.bits, Width.w32, Bool.true_and, show ¬(2 ^ 32 ≤ 2 * x) by omega,
                      decide_false, Bool.false_eq_true, ↓reduceIte,
                      show ¬(2 ^ 64 ≤ 2 * x) by omega]
                    simp; omega,
                  by simp [unResult, Scalar.size]; omega,
                  fun rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5' hmc =>
                    hsign x (Or.inl ⟨hlt, rfl⟩) rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5'
                      (by simpa using hmc)⟩
              · have hne : (((x : Int) - ↑(2 ^ 32 : Nat)) % ↑(2 ^ 64 : Nat)) =
                    ((2 ^ 64 - 2 ^ 32 + x : Nat) : Int) := by omega
                refine ⟨2 ^ 64 - 2 ^ 32 + x, by
                    simp only [unResult, Scalar.ofInt, Scalar.toInt, Scalar.size, Scalar.signed,
                      Width.bits, Width.w32, Bool.true_and, show 2 ^ 32 ≤ 2 * x by omega,
                      decide_true, ↓reduceIte]
                    rw [hne]; rfl,
                  by simp [unResult, Scalar.size]; omega,
                  fun rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5' hmc =>
                    hsign (2 ^ 64 - 2 ^ 32 + x) (Or.inr ⟨by omega, rfl⟩)
                      rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5' (by simpa using hmc)⟩
            | u8 | u32 | usize | bool =>
              simp only [Core.UnOp.apply] at applied
              split at applied <;> cases applied
              all_goals
                exact ⟨x, by
                    simp [unResult, Scalar.ofInt, Scalar.toInt, Scalar.size, Scalar.signed,
                      Width.bits, Width.w32, show ¬(2 ^ 64 ≤ 2 * x) by omega]; omega,
                  by simp [unResult, Scalar.size]; omega,
                  fun rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5' hmc =>
                    hzero x lx32 rfl rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5' (by simpa using hmc)⟩
        | convW target =>
          rcases hout64 with h | h <;> (simp only [unResult] at h; subst h)
          all_goals
            cases ty with
            | u64 | i64 => exfalso; simp [Scalar.bytes, Width.bytes] at htySmall
            | i32 =>
              simp only [Core.UnOp.apply, Scalar.hasWrap, Bool.and_true, Scalar.toInt, Scalar.size,
                Scalar.ofInt] at applied
              cases applied
              by_cases hlt : x < 2 ^ 31
              · have hne : ((x : Int) % ↑(2 ^ 64 : Nat)) = (x : Int) :=
                  Int.emod_eq_of_lt (by omega) (by omega)
                refine ⟨x, by
                    simp only [unResult, Scalar.ofInt, Scalar.size, Scalar.signed, Bool.true_and,
                      show ¬(2 ^ 32 ≤ 2 * x) by omega, decide_false, Bool.false_eq_true, ↓reduceIte,
                      show ¬(2 ^ 64 ≤ 2 * x) by omega]
                    simp; omega,
                  by simp [unResult, Scalar.size]; omega,
                  fun rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5' hmc =>
                    hsign x (Or.inl ⟨hlt, rfl⟩) rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5'
                      (by simpa using hmc)⟩
              · have hne : (((x : Int) - ↑(2 ^ 32 : Nat)) % ↑(2 ^ 64 : Nat)) =
                    ((2 ^ 64 - 2 ^ 32 + x : Nat) : Int) := by omega
                refine ⟨2 ^ 64 - 2 ^ 32 + x, by
                    simp only [unResult, Scalar.ofInt, Scalar.size, Scalar.signed, Bool.true_and,
                      show 2 ^ 32 ≤ 2 * x by omega, decide_true, ↓reduceIte]
                    rw [hne]; rfl,
                  by simp [unResult, Scalar.size]; omega,
                  fun rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5' hmc =>
                    hsign (2 ^ 64 - 2 ^ 32 + x) (Or.inr ⟨by omega, rfl⟩)
                      rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5' (by simpa using hmc)⟩
            | u8 | u32 | usize | bool =>
              simp only [Core.UnOp.apply, Scalar.hasWrap, Bool.and_true, Scalar.toInt, Scalar.size,
                Scalar.ofInt, Scalar.signed] at applied
              cases applied
              all_goals
                have hmod : (x : Int) % ↑(2 ^ 64 : Nat) = (x : Int) :=
                  Int.emod_eq_of_lt (by omega) (by omega)
                exact ⟨x, by
                    simp only [unResult, Scalar.ofInt, Scalar.size, Bool.false_and,
                      Bool.false_eq_true, ↓reduceIte]
                    rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl,
                  by simp [unResult, Scalar.size]; omega,
                  fun rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5' hmc =>
                    hzero x lx32 rfl rlo rhi a₀ a₁ mc h1' h2' h3' h4' h5' (by simpa using hmc)⟩
        | not | toU8 | toU8W | toUsize =>
          exfalso; rcases hout64 with h | h <;> simp [unResult] at h
          all_goals (rw [h] at htySmall; simp [Scalar.bytes, Width.bytes] at htySmall)
      obtain ⟨n, rfl, hnLt, hmakes⟩ := opCase
      have hadmits : Ty.admits .w32 (.scalar (unResult op ty)) (.scalar (unResult op ty) n) = true := by
        simp [Ty.admits, hnLt]
      obtain ⟨fst₂, charged, wle, reach₂, stored⟩ :=
        toDestWide_stored ready hOut hadmits hmakes (hafter ▸ h₂)
      have hw : charged ≤ low.after.work :=
        Nat.le_trans (Nat.le_add_left _ _) wle
      exact ⟨fst₂, charged, hw, Reaches.seq ⟨fuel, exec₁⟩ reach₂, stored⟩
    · have hInSmall : ty.bytes width ≤ width.bytes := Nat.le_of_not_lt hIn
      have hOutSmall : (unResult op ty).bytes width ≤ width.bytes := Nat.le_of_not_lt hOut
      have hInS : ¬(low.scope.width.bytes < ty.bytes low.scope.width) := by
        rw [before.inv.scopeWidth]; exact hIn
      have hOutS : ¬(low.scope.width.bytes < (unResult op ty).bytes low.scope.width) := by
        rw [before.inv.scopeWidth]; exact hOut
      have hOutS' : ¬(low.scope.width.bytes < Scalar.bytes low.scope.width (match op with
          | .not => ty | .toU64 => .u64 | .toU8 => .u8 | .toU8W => .u8
          | .toUsize => .usize | .conv target => target | .convW target => target)) :=
        match op with
        | .not => hOutS | .toU64 => hOutS | .toU8 => hOutS | .toU8W => hOutS
        | .toUsize => hOutS | .conv _ => hOutS | .convW _ => hOutS
      dsimp only at hlow
      simp only [hInS, ↓reduceIte] at hlow
      obtain ⟨⟨c, a⟩, mid, h₁, rest⟩ := by
        simpa only [M.bind_ok] using hlow
      obtain ⟨c₂, m₂, h₂, lowCode, rfl⟩ : ∃ c₂ m₂,
          toDest low.scope.width (Ty.scalar (unResult op ty)) low.dest (fun t =>
            unMake low.scope.width op ty a t) mid = .ok (c₂, m₂) ∧
          seqs [.tick 1, c, c₂] = low.code ∧ m₂ = low.after := by
        cases op <;>
          (simp only [unResult] at hOutS;
           simp only [hOutS, ↓reduceIte, M.bind_ok, M.pure_ok, Prod.mk.injEq] at rest;
           obtain ⟨c₂, m₂, h₂, lc, ha⟩ := rest; exact ⟨c₂, m₂, h₂, lc, ha⟩)
      replace h₂ :
        toDest low.scope.width (.scalar (unResult op ty)) low.dest (unMake low.scope.width op ty a)
            mid =
          .ok (c₂, low.after) := by
        cases op <;> exact h₂
      obtain ⟨fuel, fst₁, exec₁, fresh, aw⟩ := atomOperand_word before.inv.tick h₁ vx
      obtain ⟨vEq, vLt, makes⟩ :=
        un_reaches (ctx := run.flat) hInSmall hOutSmall aw lx applied
      generalize valNumber v = n at vEq vLt makes; subst vEq; rw [← lowCode]
      refine
        before.stores chkTy fresh ⟨grows_atomOperand _ _ _ _ _ h₁, grows_toDest _ _ _ _ _ _ _ h₂⟩
          (by simp) fun ready => ?_
      rw [before.inv.scopeWidth] at h₂
      obtain ⟨fst₂, reach₂, stored⟩ :=
        toDest_stored ready (word := (unResult op ty).word width n) (v := .scalar (unResult op ty) n)
          (by simp [Ty.admits, vLt]) (by simp [wordOf, Nat.le_of_not_lt hOut]) makes h₂
      exact ⟨fst₂, Reaches.seq ⟨fuel, exec₁⟩ reach₂, stored⟩

end Millipede.Lower.Sim
