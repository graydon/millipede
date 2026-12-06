module

public import Millipede.Compile.LowerSimCopy
public import Millipede.Compile.LowerSimValue
public import Millipede.Compile.LowerScalar

/-!
# Proofs of the simulation of values

A term that computes a value runs some code that changes only temporaries, then code that stores
the value at the destination. `TermStart.prefixed` moves what the term starts from across the first
part, so `stored_finish` gives the store's finish, and `Finish.after` makes it the term's.

`atom_sim` proves that an atom simulates: `atomSrc_found` finds the atom, and `copy_stored` copies
it to the destination.
-/

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-! ## A term that stores a value -/

/-- What a term of type `ty` that stores a value starts from, after its tick: the states are
related, the destination may receive the value, and the data block holds what the term allocates.
This is proof-only evidence. -/
structure TermStart {width : Width} (run : Run width) (scope : Scope) (alloc after : Alloc)
    (st : Core.State) (fst : Flat.State width.bits) (ty : Ty) (dest : Dest) (target : Target) :
    Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst
  /-- the destination may receive the value -/
  dest : DestOk run scope alloc fst ty dest target
  /-- the data block holds what the term allocates -/
  fits : after.dataMax ≤ run.dataBytes

/-- A term with a type starts, after its tick, as `TermStart` says. -/
theorem Before.start {width : Width} {run : Run width} {low : Lowered} {chk : Checked} {e : Exp}
    {target : Target} {st : Core.State} {fst : Flat.State width.bits} {ty : Ty}
    (before : Before run low chk e target st fst) (typed : chk.ty = some ty) :
    TermStart run low.scope low.before low.after st.tick { fst with cost := fst.cost + 1 } ty
      low.dest target :=
  ⟨before.inv.tick 1, ((before.dest ty typed).keep (ty' := none) (fst' := { fst with cost := fst.cost + 1 })
    ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩ (Alloc.Grows.refl _)).1, before.fits⟩

/-- Code that changes only temporaries, lowered from `alloc` to `mid`, leaves a state from which
the rest of the term can store its value, and is a `Prefix` of the term's code. -/
theorem TermStart.prefixed {width : Width} {run : Run width} {scope : Scope}
    {alloc mid after : Alloc} {st : Core.State} {fst fst' : Flat.State width.bits} {ty : Ty}
    {dest : Dest} {target : Target} (start : TermStart run scope alloc after st fst ty dest target)
    (fresh : OnlyFresh alloc fst fst') (first : Alloc.Grows alloc mid)
    (rest : Alloc.Grows mid after) :
    StoreReady run scope mid st fst' ty dest target ∧
      Prefix run scope alloc mid (some ty) dest fst fst' := by
  have keep := start.dest.keep (fresh.keeps (ty := none)) first
  exact ⟨⟨(fresh.inv start.inv).realloc (start.inv.allocated.grow first), keep.1,
      Nat.le_trans rest.size start.fits⟩,
    ⟨fresh.keeps, first, start.inv.allocated, fun _ _ => keep.2⟩⟩

/-- A run that reaches a state from the state after a tick ends there from the state before it. -/
theorem finish_after_tick {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {ty : Option Ty} {dest : Dest} {target : Target} {fst fst' : Flat.State width.bits}
    {out : Core.Outcome} {rest : Flat.Stmt}
    (reach : Reaches run.flat rest { fst with cost := fst.cost + 1 } fst')
    (finish : Finish run scope alloc ty dest target { fst with cost := fst.cost + 1 } out
      (.normal fst')) :
    ∃ fuel, Finish run scope alloc ty dest target fst out
      (Flat.exec run.flat fuel (.seq (.tick 1) rest) fst) := by
  obtain ⟨fuel, ran⟩ := (Reaches.tick (ctx := run.flat) fst 1).seq reach
  exact ⟨fuel, by rw [ran]; exact finish.restart rfl rfl⟩

/-! ## Atoms -/

/-- How `lower` lowers an atom: the code that finds it, then a copy to the destination. -/
theorem lowered_atom {a : Atom} {low : Lowered}
    (h : lowerExp low.scope (.atom a) low.dest low.before = .ok (low.code, low.after)) :
    ∃ code src ty mid copyCode, atomSrc low.scope a low.before = .ok ((code, src, ty), mid) ∧
      copy low.scope.width ty src low.dest mid = .ok (copyCode, low.after) ∧
      low.code = .seq (.tick 1) (.seq code copyCode) := by
  simp only [lowerExp, M.bind_ok, M.pure_ok] at h
  obtain ⟨⟨code, src, ty⟩, mid, srcOk, copyCode, after, copyOk, eq, rfl⟩ := h
  exact ⟨code, src, ty, mid, copyCode, srcOk, copyOk, eq.symm⟩

/-- The checker gives an atom term the atom's type. -/
theorem typed_atom {ctx : Check.Ctx} {a : Atom} {ty : Option Ty}
    (h : Check.typeOf ctx (.atom a) = .ok ty) : ∃ t, ty = some t ∧ Check.atomTy ctx a = .ok t := by
  simp only [Check.typeOf, except_bind_ok] at h
  obtain ⟨t, typed, eq⟩ := h
  exact ⟨t, by simpa [pure, Except.pure] using eq.symm, typed⟩

/-- The type `atomSrc` gives an atom is the type the checker gives it. -/
theorem atomSrc_ty {scope : Scope} {ctx : Check.Ctx} (agrees : Agrees scope ctx) {a : Atom}
    {t : Ty} (typed : Check.atomTy ctx a = .ok t) {alloc mid : Alloc} {code : Flat.Stmt}
    {src : Src} {ty : Ty} (lowered : atomSrc scope a alloc = .ok ((code, src, ty), mid)) :
    ty = t := by
  cases a with
  | unit =>
    simp only [atomSrc, M.pure_ok, Prod.mk.injEq] at lowered
    simp only [Check.atomTy, Except.ok.injEq] at typed
    rw [← lowered.1.2.2, typed]
  | lit s n =>
    simp only [atomSrc, M.pure_ok, Prod.mk.injEq] at lowered
    simp only [Check.atomTy] at typed
    split at typed
    · simp only [Except.ok.injEq] at typed; rw [← lowered.1.2.2, typed]
    · cases typed
  | var idx =>
    cases hc : ctx.vars[idx]? with
    | none => simp [Check.atomTy, Check.Ctx.var, hc, bind, Except.bind] at typed
    | some cvar =>
      simp only [Check.atomTy, Check.Ctx.var, hc, bind, Except.bind, pure, Except.pure,
        Except.ok.injEq] at typed
      have same := congrArg (·[idx]?) agrees.vars
      simp only [List.getElem?_map, hc, Option.map_some] at same
      cases hv : scope.vars[idx]? with
      | none => simp [hv] at same
      | some var =>
        simp only [hv, Option.map_some, Option.some.injEq] at same
        have vty : var.ty = t := by rw [← same, typed]
        simp only [atomSrc, varSrc, hv] at lowered
        cases home : var.home with
        | none =>
          simp only [home, M.pure_ok, Prod.mk.injEq] at lowered; rw [← lowered.1.2.2, vty]
        | slot m =>
          cases hty : var.ty <;>
            (simp only [home, hty, M.pure_ok, Prod.mk.injEq] at lowered
             rw [← lowered.1.2.2, ← hty, vty])
        | frame off =>
          simp only [home, M.bind_ok, M.pure_ok, freshSlot_ok, Prod.mk.injEq] at lowered
          obtain ⟨_, _, -, ⟨-, -, rfl⟩, -⟩ := lowered
          exact vty

/-- A value of `Unit` that a source holds is `()`. -/
theorem SrcAt.unit {width : Width} {homeOf : Path → Option PathHome} {fst : Flat.State width.bits}
    {v : Val} {src : Src} (h : SrcAt homeOf fst .unit v src) : v = .unit := by
  cases src with
  | none => exact h.2
  | word op =>
    obtain ⟨admits, -⟩ := h
    simpa [Ty.admits] using admits
  | pair n => simp [SrcAt, Holds] at h
  | mem a o =>
    obtain ⟨bytes, enc, -⟩ := h
    cases v <;> simp [Ty.encodeIn] at enc
    rfl

/-- An atom simulates: the code that finds it changes only temporaries, and the copy to the
destination stores its value there. -/
theorem atom_sim (width : Width) (a : Atom) : ExpSim width (.atom a) := by
  intro run low chk target st fst out before eval
  obtain ⟨code, src, ty, mid, copyCode, srcOk, copyOk, lowCode⟩ := lowered_atom before.lowered
  obtain ⟨t, chkTy, typed⟩ := typed_atom before.typed
  have same := atomSrc_ty before.agrees typed srcOk
  subst same
  simp only [Exp.eval, Option.map_eq_some_iff] at eval
  obtain ⟨v, value, rfl⟩ := eval
  rw [before.inv.runOk.coreWidth] at value
  have start := before.start chkTy
  -- the atom's code, then the copy
  obtain ⟨fst₁, found⟩ := atomSrc_found start.inv srcOk value
  have growsSrc := grows_atomSrc _ _ _ _ _ srcOk
  have growsCopy := grows_copy _ _ _ _ _ _ _ copyOk
  obtain ⟨ready, pre⟩ := start.prefixed found.fresh growsSrc growsCopy
  rw [before.inv.scopeWidth] at copyOk
  obtain ⟨fst₂, reach, stored⟩ := copy_stored (ctx := run.flat) (found.copyReady ready) copyOk
  have finish := (stored_finish ready stored fun unit => (unit ▸ found.holds).unit).after pre
  rw [lowCode, chkTy]
  exact finish_after_tick (found.reach.seq reach) finish

/-! ## Scalars -/

/-- The number of values of every scalar type is a power of two. -/
theorem Scalar.size_pow (width : Width) (s : Scalar) : ∃ k, s.size width = 2 ^ k := by
  cases s
  · exact ⟨64, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨width.bits, rfl⟩

/-- Every scalar is below `2 ^ 64` on a 64-bit target. -/
theorem Scalar.size_le_64 {width : Width} (bits : width.bits = 64) (s : Scalar) :
    s.size width ≤ 2 ^ 64 := by
  cases s <;> simp [Scalar.size, bits]

/-- The scalar type of a binary operation's result: `Bool` for a comparison, and the operands'
type otherwise. -/
def binResult (op : Core.BinOp) (ty : Scalar) : Scalar :=
  match op with
  | .eq | .ne | .lt | .le => .bool
  | _ => ty

/-- A binary operation on numbers of its type gives a scalar of its result type. -/
theorem BinOp.apply_fits {width : Width} {op : Core.BinOp} {ty : Scalar} {x y : Nat} {v : Val}
    (h : op.apply width ty x y = some v) (hx : x < ty.size width) (hy : y < ty.size width) :
    v = .scalar (binResult op ty) (valNumber v) ∧ valNumber v < (binResult op ty).size width := by
  obtain ⟨k, pow⟩ := Scalar.size_pow width ty
  have pos : 0 < ty.size width := by omega
  cases op <;> simp only [Core.BinOp.apply, Scalar.result] at h <;> (try split at h) <;>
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

/-- A cell that holds a scalar holds a number below its type's size. -/
theorem Holds.scalar_lt {width : Width} {homeOf : Path → Option PathHome}
    {fst : Flat.State width.bits} {cell : Cell} {s : Scalar} {n : Nat}
    (h : Holds width homeOf fst cell (.scalar s n)) : n < s.size width := by
  unfold Holds at h
  split at h
  · simp at h
  · obtain ⟨admits, -⟩ := h
    cases hty : cell.ty <;> simp_all [Ty.admits]
    obtain ⟨rfl, lt⟩ := admits; exact lt
  · split at h <;> simp_all
  · obtain ⟨bytes, enc, -⟩ := h
    cases hty : cell.ty <;> simp_all [Ty.encodeIn, Ty.encode]
    obtain ⟨⟨rfl, lt⟩, -⟩ := enc; exact lt

/-- An atom whose value is a scalar has a number below its type's size. -/
theorem Inv.atom_lt {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {a : Atom}
    {s : Scalar} {n : Nat} (value : a.eval width st.cells = some (.scalar s n)) :
    n < s.size width := by
  cases a with
  | unit => simp [Atom.eval] at value
  | lit s' m =>
    simp only [Atom.eval] at value
    split at value
    · simp only [Option.some.injEq, Val.scalar.injEq] at value
      obtain ⟨rfl, rfl⟩ := value; assumption
    · cases value
  | var idx =>
    simp only [Atom.eval] at value
    have lt := (List.getElem?_eq_some_iff.1 value).1
    rw [inv.cells.1] at lt
    exact (inv.cells.2 idx _ _ (List.getElem?_eq_getElem lt) value).scalar_lt

/-- The slot `atomOperand` gives an atom was allocated before the lowering after it. -/
theorem atomOperand_below {width : Width} {run : Run width} {scope : Scope} {alloc after : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {a : Atom}
    {code : Flat.Stmt} {k : Nat}
    (lowered : atomOperand scope a alloc = .ok ((code, .slot k), after)) : k < after.nextSlot := by
  simp only [atomOperand, M.bind_ok] at lowered
  obtain ⟨⟨srcCode, src, ty⟩, mid, srcOk, rest⟩ := lowered
  have grows := grows_atomSrc _ _ _ _ _ srcOk
  cases src with
  | word op =>
    simp only [M.pure_ok, Prod.mk.injEq] at rest
    obtain ⟨⟨-, rfl⟩, rfl⟩ := rest
    cases a with
    | unit => simp [atomSrc, M.pure_ok] at srcOk
    | lit => simp [atomSrc, M.pure_ok] at srcOk
    | var idx =>
      cases hv : scope.vars[idx]? with
      | none => simp [atomSrc, varSrc, hv] at srcOk
      | some var =>
        simp only [atomSrc, varSrc, hv] at srcOk
        cases home : var.home with
        | none => simp [home, M.pure_ok] at srcOk
        | frame off =>
          simp only [home, M.bind_ok, freshSlot_ok, M.pure_ok] at srcOk
          obtain ⟨_, _, -, ⟨-, h, -⟩, -⟩ := srcOk
        | slot m =>
          cases hty : var.ty <;> simp only [home, hty, M.pure_ok, Prod.mk.injEq, reduceCtorEq,
            Src.word.injEq, Flat.Operand.slot.injEq, and_false, false_and] at srcOk
          all_goals
            obtain ⟨⟨-, rfl, -⟩, rfl⟩ := srcOk
            have cell := cellsOf_var (run := run) hv
            have := (inv.allocated.slots m (List.mem_flatMap.2 ⟨_, List.mem_of_getElem? cell,
              by simp [varCell, home, hty, Cell.slots]⟩)).1
            omega
  | mem t o =>
    simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at rest
    obtain ⟨_, a₁, ⟨rfl, rfl⟩, _, a₂, copyOk, ⟨-, h⟩, rfl⟩ := rest
    cases h
    have := (grows_copy _ _ _ _ _ _ _ copyOk).slots
    simp at this; omega
  | _ => simp at rest

/-- The code of a binary operation puts the Core result's number in its slot, on a 64-bit
target. -/
theorem binCode_reaches {width : Width} (bits : width.bits = 64) {ctx : Flat.Ctx width.bits}
    {st : Flat.State width.bits} {op : Core.BinOp} {ty : Scalar} {x y : Nat} {v : Val} {t : Nat}
    {a b : Flat.Operand} (ha : a.eval st.frame = BitVec.ofNat width.bits x)
    (hb : b.eval st.frame = BitVec.ofNat width.bits y) (hx : x < ty.size width)
    (hy : y < ty.size width) (h : op.apply width ty x y = some v) :
    Reaches ctx (binCode width op ty t a b) st
      { st with frame := st.frame.set t (BitVec.ofNat width.bits (valNumber v)) } := by
  obtain ⟨wb, valid⟩ := width
  simp only at bits
  subst bits
  refine ⟨2, ?_⟩
  have := exec_binCode ctx 0 op ty t a b st
  rw [ha, hb, binWord_correct op ty x y v hx hy h] at this
  exact this

/-! ## Binary operations -/

/-- An atom with a scalar number has that scalar as its value. -/
theorem Atom.evalScalar_eval {width : Width} {cells : List Val} {s : Scalar} {a : Atom} {x : Nat}
    (h : a.evalScalar width cells s = some x) : a.eval width cells = some (.scalar s x) := by
  unfold Atom.evalScalar at h
  split at h
  · split at h
    · simp_all
    · cases h
  · cases h

/-- How `lower` lowers a binary operation: each operand's code, then the operation's code put at
the destination. -/
theorem lowered_bin {op : Core.BinOp} {ty : Scalar} {lhs rhs : Atom} {low : Lowered}
    (h : lowerExp low.scope (.bin op ty lhs rhs) low.dest low.before = .ok (low.code, low.after)) :
    ∃ c₁ a m₁ c₂ b m₂ c₃, atomOperand low.scope lhs low.before = .ok ((c₁, a), m₁) ∧
      atomOperand low.scope rhs m₁ = .ok ((c₂, b), m₂) ∧
      toDest low.scope.width (.scalar (binResult op ty)) low.dest
        (fun t => binCode low.scope.width op ty t a b) m₂ = .ok (c₃, low.after) ∧
      low.code = .seq (.tick 1) (.seq c₁ (.seq c₂ c₃)) := by
  simp only [lowerExp, M.bind_ok, M.pure_ok] at h
  obtain ⟨⟨c₁, a⟩, m₁, h₁, ⟨c₂, b⟩, m₂, h₂, c₃, m₃, h₃, eq, rfl⟩ := h
  refine ⟨c₁, a, m₁, c₂, b, m₂, c₃, h₁, h₂, ?_, eq.symm⟩
  cases op <;> exact h₃

/-- The checker gives a binary operation its result type. -/
theorem typed_bin {ctx : Check.Ctx} {op : Core.BinOp} {s : Scalar} {lhs rhs : Atom}
    {ty : Option Ty} (h : Check.typeOf ctx (.bin op s lhs rhs) = .ok ty) :
    ty = some (.scalar (binResult op s)) := by
  simp only [Check.typeOf, except_bind_ok] at h
  obtain ⟨-, -, -, -, t, typed, eq⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at eq
  subst eq
  cases op <;> simp only [Check.binTy] at typed <;> (try split at typed) <;>
    first | (cases typed; rfl) | cases typed

/-- The operands of a binary operation, after their code, hold their numbers in their operands,
which the code after them keeps. This is proof-only evidence. -/
structure Operands {width : Width} (alloc : Alloc) (fst fst' : Flat.State width.bits)
    (a b : Flat.Operand) (x y : Nat) : Prop where
  /-- the code changes only temporaries -/
  fresh : OnlyFresh alloc fst fst'
  /-- the first operand holds the first number -/
  first : a.eval fst'.frame = BitVec.ofNat width.bits x
  /-- the second operand holds the second number -/
  second : b.eval fst'.frame = BitVec.ofNat width.bits y

/-- The code of two scalar operands runs one after the other, and both keep their words. -/
theorem operands_reach {width : Width} {run : Run width} {scope : Scope} {alloc m₁ m₂ : Alloc}
    {st : Core.State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {lhs rhs : Atom} {c₁ c₂ : Flat.Stmt} {a b : Flat.Operand} {s : Scalar} {x y : Nat}
    (h₁ : atomOperand scope lhs alloc = .ok ((c₁, a), m₁))
    (h₂ : atomOperand scope rhs m₁ = .ok ((c₂, b), m₂))
    (vx : lhs.eval width st.cells = some (.scalar s x))
    (vy : rhs.eval width st.cells = some (.scalar s y)) :
    ∃ fst', (∀ rest fst'', Reaches run.flat rest fst' fst'' →
      Reaches run.flat (.seq c₁ (.seq c₂ rest)) fst fst'') ∧
      Reaches run.flat (.seq c₁ c₂) fst fst' ∧ Operands alloc fst fst' a b x y := by
  have g₁ := grows_atomOperand _ _ _ _ _ h₁
  obtain ⟨fuel₁, fst₁, exec₁, fresh₁, aw⟩ := atomOperand_word inv h₁ vx
  have inv₁ := (fresh₁.inv inv).realloc (inv.allocated.grow g₁)
  obtain ⟨fuel₂, fst₂, exec₂, fresh₂, bw⟩ := atomOperand_word inv₁ h₂ vy
  refine ⟨fst₂, fun rest fst'' r =>
    Reaches.seq (ctx := run.flat) ⟨fuel₁, exec₁⟩ (Reaches.seq ⟨fuel₂, exec₂⟩ r),
    Reaches.seq (ctx := run.flat) ⟨fuel₁, exec₁⟩ ⟨fuel₂, exec₂⟩, fresh₁.trans (fresh₂.mono g₁.slots), ?_, bw⟩
  -- the first operand's slot was allocated before the second operand's code
  cases a with
  | imm n => exact aw
  | slot k =>
    have := fresh₂.slots k (atomOperand_below inv h₁)
    simp only [Flat.Operand.eval] at aw ⊢
    rw [this, aw]

/-- A binary operation simulates: the operands' code leaves their words, the operation's code
computes the Core result's number, and `toDest` stores it. -/
theorem bin_sim (width : Width) (op : Core.BinOp) (ty : Scalar) (lhs rhs : Atom) :
    ExpSim width (.bin op ty lhs rhs) := by
  intro run low chk target st fst out before eval
  obtain ⟨c₁, a, m₁, c₂, b, m₂, c₃, h₁, h₂, h₃, lowCode⟩ := lowered_bin before.lowered
  have chkTy := typed_bin before.typed
  have coreWidth := before.inv.runOk.coreWidth
  simp only [Exp.eval, coreWidth] at eval
  cases hx : lhs.evalScalar width st.cells ty with
  | none => simp [hx] at eval
  | some x =>
  cases hy : rhs.evalScalar width st.cells ty with
  | none => simp [hx, hy] at eval
  | some y =>
  simp only [hx, hy, Option.map_eq_some_iff] at eval
  obtain ⟨v, applied, rfl⟩ := eval
  have start := before.start chkTy
  have vx := Atom.evalScalar_eval hx
  have vy := Atom.evalScalar_eval hy
  have ltx := start.inv.atom_lt vx
  have lty := start.inv.atom_lt vy
  obtain ⟨fst₂, reach, -, operands⟩ := operands_reach start.inv h₁ h₂ vx vy
  have g₁ := grows_atomOperand _ _ _ _ _ h₁
  have g₂ := grows_atomOperand _ _ _ _ _ h₂
  have g₃ := grows_toDest _ _ _ _ _ _ _ h₃
  obtain ⟨ready, pre⟩ := start.prefixed operands.fresh (g₁.trans g₂) g₃
  obtain ⟨vEq, vLt⟩ := BinOp.apply_fits applied ltx lty
  have makes := fun t => binCode_reaches (t := t) (ctx := run.flat) before.inv.runOk.bits
    operands.first operands.second ltx lty applied
  generalize valNumber v = n at vEq vLt makes
  subst vEq
  rw [before.inv.scopeWidth] at h₃
  obtain ⟨fst₃, reach₃, stored⟩ := toDest_stored ready (word := n) (v := .scalar (binResult op ty) n)
    (by simp [Ty.admits, vLt]) (by simp [wordOf]) makes h₃
  have finish := (stored_finish ready stored (by simp)).after pre
  rw [lowCode, chkTy]
  exact finish_after_tick (reach c₃ fst₃ reach₃) finish

/-! ## Unary operations -/

/-- The scalar type of a unary operation's result. -/
def unResult (op : Core.UnOp) (ty : Scalar) : Scalar :=
  match op with
  | .not => ty
  | .toU64 => .u64
  | .toU8 | .toU8W => .u8
  | .toUsize => .usize

/-- The Flat code of a unary operation into slot `t`, as `lower` writes it. -/
def unMake (width : Width) (op : Core.UnOp) (ty : Scalar) (a : Flat.Operand) (t : Nat) :
    Flat.Stmt :=
  match op, ty with
  | .not, .bool => .bin t .bxor a (.imm 1)
  | .not, s => .bin t .bxor a (.imm (s.size width - 1))
  | .toU8W, _ => .bin t .band a (.imm 255)
  | _, _ => .mov t a

/-- Complementing the low `k` bits of a number below `2 ^ k` subtracts it from `2 ^ k - 1`. -/
theorem xor_allOnes_nat (k a : Nat) (lt : a < 2 ^ k) : a ^^^ (2 ^ k - 1) = 2 ^ k - 1 - a := by
  have := congrArg BitVec.toNat (BitVec.xor_allOnes (x := BitVec.ofNat k a))
  simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, BitVec.toNat_allOnes, BitVec.toNat_not,
    Nat.mod_eq_of_lt lt] at this
  exact this

/-- A unary operation on a number of its type gives a scalar of its result type, and its Flat
code puts that number in its slot, on a 64-bit target. -/
theorem un_reaches {width : Width} (bits : width.bits = 64) {ctx : Flat.Ctx width.bits}
    {st : Flat.State width.bits} {op : Core.UnOp} {ty : Scalar} {x : Nat} {v : Val}
    {a : Flat.Operand} (ha : a.eval st.frame = BitVec.ofNat width.bits x) (hx : x < ty.size width)
    (h : op.apply width ty x = some v) :
    v = .scalar (unResult op ty) (valNumber v) ∧ valNumber v < (unResult op ty).size width ∧
      ∀ t, Reaches ctx (unMake width op ty a t) st
        { st with frame := st.frame.set t (BitVec.ofNat width.bits (valNumber v)) } := by
  obtain ⟨wb, valid⟩ := width
  simp only at bits
  subst bits
  -- the words of complement and masking
  have e₁ : x < 2 ^ 64 → BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 (2 ^ 64 - 1) =
      BitVec.ofNat 64 (2 ^ 64 - 1 - x) := fun lt => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt,
      Nat.mod_eq_of_lt (show 2 ^ 64 - 1 < 2 ^ 64 by omega), xor_allOnes_nat 64 x lt]
    omega
  have e₂ : x < 256 → BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 (256 - 1) =
      BitVec.ofNat 64 (256 - 1 - x) := fun lt => by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega)]
    rw [show (256 - 1) % 2 ^ 64 = 2 ^ 8 - 1 from rfl, xor_allOnes_nat 8 x lt]; omega
  have e₃ : x < 2 → BitVec.ofNat 64 x ^^^ BitVec.ofNat 64 1 = BitVec.ofNat 64 (1 - x) := fun lt => by
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl <;> decide
  have e₄ : BitVec.ofNat 64 x &&& BitVec.ofNat 64 255 = BitVec.ofNat 64 (x % 256) :=
    mask_ofNat x 8 (by omega)
  have imm : ∀ n, (Flat.Operand.imm n).eval st.frame = BitVec.ofNat 64 n := fun _ => rfl
  cases op <;> cases ty <;> simp only [Core.UnOp.apply, reduceCtorEq] at h <;> (try split at h) <;>
    (try simp only [reduceCtorEq] at h) <;> (try obtain rfl := Option.some.inj h) <;>
    simp only [unResult, valNumber, unMake, true_and] <;>
    simp only [Scalar.size] at hx ⊢
  all_goals refine ⟨by omega, fun t => ?_⟩
  all_goals first
    | (have r := Reaches.mov (ctx := ctx) st t a
       rwa [ha] at r)
    | (have r := Reaches.bin (ctx := ctx) st t .bxor a (.imm (2 ^ 64 - 1))
       simp only [imm, ha, Flat.BinOp.eval, e₁ hx] at r
       exact r)
    | (have r := Reaches.bin (ctx := ctx) st t .bxor a (.imm (256 - 1))
       simp only [imm, ha, Flat.BinOp.eval, e₂ hx] at r
       exact r)
    | (have r := Reaches.bin (ctx := ctx) st t .bxor a (.imm 1)
       simp only [imm, ha, Flat.BinOp.eval, e₃ hx] at r
       exact r)
    | (have r := Reaches.bin (ctx := ctx) st t .band a (.imm 255)
       simp only [imm, ha, Flat.BinOp.eval, e₄] at r
       exact r)

/-- How `lower` lowers a unary operation: the operand's code, then the operation put at the
destination. -/
theorem lowered_un {op : Core.UnOp} {ty : Scalar} {arg : Atom} {low : Lowered}
    (h : lowerExp low.scope (.un op ty arg) low.dest low.before = .ok (low.code, low.after)) :
    ∃ c a mid c₂, atomOperand low.scope arg low.before = .ok ((c, a), mid) ∧
      toDest low.scope.width (.scalar (unResult op ty)) low.dest
        (unMake low.scope.width op ty a) mid = .ok (c₂, low.after) ∧
      low.code = .seq (.tick 1) (.seq c c₂) := by
  simp only [lowerExp, M.bind_ok, M.pure_ok] at h
  obtain ⟨⟨c, a⟩, mid, h₁, c₂, m₂, h₂, eq, rfl⟩ := h
  refine ⟨c, a, mid, c₂, h₁, ?_, eq.symm⟩
  cases op <;> cases ty <;> exact h₂

/-- The checker gives a unary operation its result type. -/
theorem typed_un {ctx : Check.Ctx} {op : Core.UnOp} {s : Scalar} {arg : Atom} {ty : Option Ty}
    (h : Check.typeOf ctx (.un op s arg) = .ok ty) : ty = some (.scalar (unResult op s)) := by
  simp only [Check.typeOf, except_bind_ok] at h
  obtain ⟨-, -, t, typed, eq⟩ := h
  simp only [pure, Except.pure, Except.ok.injEq] at eq
  subst eq
  cases op <;> cases s <;> simp only [Check.unTy] at typed <;> first | (cases typed; rfl) | cases typed

/-- A unary operation simulates: the operand's code leaves its word, the operation's code
computes the Core result's number, and `toDest` stores it. -/
theorem un_sim (width : Width) (op : Core.UnOp) (ty : Scalar) (arg : Atom) :
    ExpSim width (.un op ty arg) := by
  intro run low chk target st fst out before eval
  obtain ⟨c, a, mid, c₂, h₁, h₂, lowCode⟩ := lowered_un before.lowered
  have chkTy := typed_un before.typed
  have coreWidth := before.inv.runOk.coreWidth
  simp only [Exp.eval, coreWidth] at eval
  cases hx : arg.evalScalar width st.cells ty with
  | none => simp [hx] at eval
  | some x =>
  simp only [hx, Option.map_eq_some_iff] at eval
  obtain ⟨v, applied, rfl⟩ := eval
  have start := before.start chkTy
  have vx := Atom.evalScalar_eval hx
  have ltx := start.inv.atom_lt vx
  obtain ⟨fuel, fst₁, exec₁, fresh, aw⟩ := atomOperand_word start.inv h₁ vx
  have g₁ := grows_atomOperand _ _ _ _ _ h₁
  have g₂ := grows_toDest _ _ _ _ _ _ _ h₂
  obtain ⟨ready, pre⟩ := start.prefixed fresh g₁ g₂
  obtain ⟨vEq, vLt, makes⟩ := un_reaches (ctx := run.flat) before.inv.runOk.bits aw ltx applied
  generalize valNumber v = n at vEq vLt makes
  subst vEq
  rw [before.inv.scopeWidth] at h₂
  obtain ⟨fst₂, reach₂, stored⟩ := toDest_stored ready (word := n) (v := .scalar (unResult op ty) n)
    (by simp [Ty.admits, vLt]) (by simp [wordOf]) makes h₂
  have finish := (stored_finish ready stored (by simp)).after pre
  rw [lowCode, chkTy]
  exact finish_after_tick (Reaches.seq (ctx := run.flat) ⟨fuel, exec₁⟩ reach₂) finish

end Millipede.Lower.Sim
