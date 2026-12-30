module

public import Millipede.Compile.LowerSimLet

/-!
# The argument words of a call

`argsWords` computes the words a call passes, and `argsWords_holds` shows what they are: for a
value its number or the number of its bytes, for a reference the address of the home of its
path, and for a slice the address of its first element and its length, as `ArgHolds` says.
`argsView_holds` shows that such words represent the values the call passes, with the spans
`argSpans` finds from the homes of the references' and slices' paths. A callee leaves the final
values of the exclusive references and slices it was passed over their spans, and
`writeBack_inv` shows that writing them back to their places, as Core's `State.writeBack` does,
keeps `Inv` with memory that holds the callee's bytes over those spans, `copyBack`.
-/

namespace Millipede.Lower.Sim

open Millipede.Core

/-- What the words `ws` of one argument of class `cls` show of the value `v` passed for a
parameter of type `ty`, where `homeOf` finds the homes of paths. When `cCall` holds, a 32-bit
scalar word is sign-extended across 64 bits to match C's RISC-V calling convention. Proof-only
evidence. -/
@[expose]
public def ArgHolds (width : Width) (homeOf : Path → Option PathHome) (cCall : Bool := false) :
    ParamClass → Ty → Val → List Nat → Prop
  | .none, _, v, ws => v = .unit ∧ ws = []
  | .word size, ty, v, ws =>
    ∃ bytes,
      ty.encode width v = some bytes ∧
        bytes.length = size ∧
        ws =
          [if width.bits = 64 ∧ cCall ∧ (ty = .scalar .i32 ∨ ty = .scalar .u32) then
              Scalar.word width .i32 (Layout.bytesToNat bytes)
            else Layout.bytesToNat bytes]
  | .wide, ty, v, ws =>
    ∃ bytes,
      ty.encode width v = some bytes ∧
        bytes.length = 8 ∧
        width.bytes < 8 ∧ ws = [Layout.bytesToNat (bytes.take 4), Layout.bytesToNat (bytes.drop 4)]
  | .ref, .ref ex target, .ref path, ws =>
    ∃ home,
      homeOf path = some home ∧
        home.ty = target ∧ (!ex || home.writable) = true ∧ ws = [home.addr % 2 ^ width.bits]
  | .slice, .slice ex elem, .slice array start len, ws =>
    ∃ home count,
      homeOf array = some home ∧
        home.ty = .arr elem count ∧
        start + len ≤ count ∧
        (!ex || home.writable) = true ∧
        len < 2 ^ width.bits ∧ ws = [(home.addr + start * elem.size width) % 2 ^ width.bits, len]
  | _, _, _, _ => False

/-- What the words of a call's arguments show of the values passed, parameter by parameter. -/
@[expose]
public def ArgsHold (width : Width) (homeOf : Path → Option PathHome) (cCall : Bool := false) :
    List ParamClass → List Ty → List Val → List Nat → Prop
  | [], [], [], ws => ws = []
  | c :: cs, t :: ts, v :: vs, ws =>
    ArgHolds width homeOf cCall c t v (ws.take c.wordCount) ∧
      ArgsHold width homeOf cCall cs ts vs (ws.drop c.wordCount)
  | _, _, _, _ => False

/-- Context for reading a single cell under `Holds`. This is data. -/
private structure CellHoldsCtx (width : Width) where
  /-- path-to-home lookup -/
  homeOf : Path → Option PathHome
  /-- Flat machine state -/
  fst : Flat.State width.bits
  /-- cell being inspected -/
  cell : Cell
  /-- Core value stored in the cell -/
  val : Val

/-- A cell of type `Unit` holds `()`. -/
private theorem holds_unit {width : Width} {ctx : CellHoldsCtx width}
    (h : Holds width ctx.homeOf ctx.fst ctx.cell ctx.val) (unit : ctx.cell.ty = .unit) :
    ctx.val = .unit := by
  unfold Holds at h
  split at h
  · exact h.2
  · obtain ⟨_, hWord⟩ := h
    obtain ⟨w, hw, _⟩ := hWord
    cases hVal : ctx.val <;> simp only [hVal, unit, wordOf, reduceCtorEq] at hw
  · rw [unit] at h
    split at h <;>
      first
      | contradiction
      | cases h
  · obtain ⟨w, enc, -⟩ := h
    cases hVal : ctx.val <;> simp only [hVal, Ty.encodeIn, unit, reduceCtorEq] at enc
    rfl

/-- Facts about a parameter classified as a single word of `size` bytes. This is proof-only
evidence. -/
public structure ParamClassWord (width : Width) (ty : Ty) (cls : ParamClass) (size : Nat) :
    Prop where
  /-- the class is `.word size` -/
  clsEq : cls = .word size
  /-- the type contains no reference -/
  noRef : Lower.Ty.holdsRef ty = false
  /-- the type has `size` bytes -/
  sizeEq : ty.size width = size
  /-- the size fits in one target word -/
  small : size ≤ width.bytes
  /-- the type is passed by value -/
  byVal : Ty.isByRef ty = false

/-- Facts about a parameter classified as a two-word wide scalar. This is proof-only evidence. -/
public structure ParamClassWide (width : Width) (ty : Ty) (scalar : Scalar) : Prop where
  /-- the type is that scalar -/
  tyEq : ty = .scalar scalar
  /-- the scalar is wider than one target word -/
  wide : width.bytes < scalar.bytes width
  /-- the scalar occupies 8 bytes -/
  scalarBytes : scalar.bytes width = 8
  /-- the type contains no reference -/
  noRef : Lower.Ty.holdsRef ty = false
  /-- the type is passed by value -/
  byVal : Ty.isByRef ty = false

/-- Facts about a parameter classified as a reference. This is proof-only evidence. -/
public structure ParamClassRef (ty : Ty) (cls : ParamClass) (exclusive : Bool) (target : Ty) :
    Prop where
  /-- the class is `.ref` -/
  clsEq : cls = .ref
  /-- the type is that reference -/
  tyEq : ty = .ref exclusive target
  /-- the target type contains no reference -/
  noRef : Lower.Ty.holdsRef target = false

/-- Facts about a parameter classified as a slice. This is proof-only evidence. -/
public structure ParamClassSlice (ty : Ty) (cls : ParamClass) (exclusive : Bool) (elem : Ty) :
    Prop where
  /-- the class is `.slice` -/
  clsEq : cls = .slice
  /-- the type is that slice -/
  tyEq : ty = .slice exclusive elem
  /-- the element type contains no reference -/
  noRef : Lower.Ty.holdsRef elem = false

/-- What the class of a parameter's type says of the type. -/
public theorem ofTy_class {width : Width} {i : Nat} {ty : Ty} {cls : ParamClass}
    (h : ParamClass.ofTy width i ty = .ok cls) :
    (cls = .none ∧ ty = .unit) ∨
      (∃ size, ParamClassWord width ty cls size) ∨
      (cls = .wide ∧ ∃ s, ParamClassWide width ty s) ∨
      (∃ ex target, ParamClassRef ty cls ex target) ∨
      (∃ ex elem, ParamClassSlice ty cls ex elem) := by
  unfold ParamClass.ofTy at h
  split at h
  · cases h
    exact .inl ⟨rfl, rfl⟩
  · rename_i s
    have sLe8 := (Scalar.bytes_le width s).2.2
    by_cases hle : s.bytes width ≤ width.bytes
    · simp only [hle, ↓reduceIte, Except.ok.injEq] at h
      cases h
      exact .inr (.inl ⟨_, ⟨rfl, rfl, rfl, hle, rfl⟩⟩)
    · simp only [hle, ↓reduceIte, Except.ok.injEq] at h
      have hw48 : width.bytes = 4 ∧ s.bytes width = 8 := by
        have wb := (Scalar.bytes_le width s).1
        rcases wb with hw | hw <;> simp [hw] at hle sLe8 ⊢
        · cases s <;> simp [Scalar.bytes] at hle sLe8 ⊢ <;> omega
        · cases s <;> simp [Scalar.bytes] at hle sLe8 ⊢ <;> omega
      cases h
      exact .inr (.inr (.inl ⟨rfl, s, ⟨rfl, by omega, hw48.2, rfl, rfl⟩⟩))
  · split at h <;> cases h
    exact .inr (.inr (.inr (.inl ⟨_, _, ⟨rfl, rfl, Bool.eq_false_iff.2 ‹_›⟩⟩)))
  · split at h <;> cases h
    exact .inr (.inr (.inr (.inr ⟨_, _, ⟨rfl, rfl, Bool.eq_false_iff.2 ‹_›⟩⟩)))
  · split at h
    · cases h
    dsimp only at h
    split at h <;> cases h
    refine .inr (.inl ⟨_, ⟨rfl, Bool.eq_false_iff.2 ‹_›, rfl, by omega, ?_⟩⟩)
    have hr : ∀ a b, ty ≠ .ref a b := by assumption
    have hs : ∀ a b, ty ≠ .slice a b := by assumption
    cases ty <;>
      first
      | rfl
      | exact absurd rfl (hr _ _)
      | exact absurd rfl (hs _ _)

/-- Context for lowering a single call argument atom. This is data. -/
private structure ArgCtx (width : Width) where
  /-- state invariant context before lowering the argument -/
  invCtx : InvStateCtx width
  /-- argument atom -/
  atom : Atom
  /-- checked type of the argument -/
  ty : Ty
  /-- evaluated Core value of the argument -/
  val : Val

/-- Pre-state for lowering one call argument, relating Core and Flat states and giving the atom's
checked type and evaluated value. Proof-only evidence. -/
private structure ArgStart {width : Width} (ctx : ArgCtx width) : Prop where
  /-- the states are related -/
  inv : Inv ctx.invCtx.run ctx.invCtx.scope ctx.invCtx.alloc ctx.invCtx.state ctx.invCtx.flatState
  /-- the checker's context describes the scope -/
  agrees :
    ∃ checkCtx, Agrees ctx.invCtx.scope checkCtx ∧ Check.atomTy checkCtx ctx.atom = .ok ctx.ty
  /-- the atom's value -/
  value : ctx.atom.eval width ctx.invCtx.state.cells = some ctx.val

/-- Output triple and allocator produced by `atomSrc`. This is data. -/
private structure AtomSrcRes where
  /-- lowered Flat code -/
  code : Flat.Stmt
  /-- source describing where the atom resides -/
  src : Src
  /-- inferred type of the atom -/
  ty : Ty
  /-- allocator after lowering -/
  after : Alloc

/-- The type `atomSrc` gives an argument is its checked type. -/
private theorem ArgStart.srcTy {width : Width} {ctx : ArgCtx width} {res : AtomSrcRes}
    (start : ArgStart ctx)
    (lowered :
      atomSrc ctx.invCtx.scope ctx.atom ctx.invCtx.alloc =
        .ok ((res.code, res.src, res.ty), res.after)) :
    res.ty = ctx.ty :=
  let ⟨_, agrees, typed⟩ := start.agrees
  atomSrc_typed agrees ⟨ctx.atom, ctx.ty, ctx.invCtx.alloc, res.after, res.code, res.src, res.ty⟩
    typed lowered

/-- Output code, operand, and allocator produced by `atomOperand`. This is data. -/
private structure AtomOpRes where
  /-- lowered Flat code -/
  code : Flat.Stmt
  /-- operand holding the atom's word -/
  op : Flat.Operand
  /-- allocator after lowering -/
  after : Alloc

/-- Postcondition of `atomOperand_holds` on a word-held atom. This is proof-only evidence. -/
private structure AtomOperandOut {width : Width} (ctx : ArgCtx width) (res : AtomOpRes)
    (fst' : Flat.State width.bits) : Prop where
  /-- execution reaches `fst'` -/
  reach : Reaches ctx.invCtx.run.flat res.code ctx.invCtx.flatState fst'
  /-- only temporaries above `ctx.invCtx.alloc` change -/
  fresh : OnlyFresh ctx.invCtx.alloc ctx.invCtx.flatState fst'
  /-- any slot named by the operand was allocated before `res.after` -/
  below : ∀ n, res.op = .slot n → n < res.after.nextSlot
  /-- the value is admitted by its type -/
  admits : ctx.ty.admits width ctx.val = true
  /-- the operand holds the atom's word -/
  word :
    ∃ w,
      wordOf width (homeIn ctx.invCtx.run ctx.invCtx.scope) ctx.ty ctx.val = some w ∧
        res.op.eval fst'.frame = BitVec.ofNat width.bits w

/-- Context for loading a memory-backed word-sized atom into a fresh slot operand. This is data. -/
private structure AtomOpMemCtx (width : Width) where
  /-- argument context -/
  arg : ArgCtx width
  /-- lowered `atomSrc` code -/
  srcCode : Flat.Stmt
  /-- base address slot -/
  slot : Nat
  /-- byte offset -/
  offset : Nat
  /-- allocator after `atomSrc` -/
  mid : Alloc
  /-- Flat state after `atomSrc` -/
  fstMid : Flat.State width.bits
  /-- overall `atomOperand` result -/
  res : AtomOpRes

/-- Hypotheses for `atomOperand_mem_holds`. This is proof-only evidence. -/
private structure AtomOpMemIn {width : Width} (m : AtomOpMemCtx width) : Prop where
  /-- argument start invariants hold -/
  start : ArgStart m.arg
  /-- type fits in a machine word -/
  isWord : Ty.isWord width m.arg.ty = true
  /-- `atomSrc` succeeded with `m.fstMid` -/
  found :
    AtomFound m.arg.invCtx.run m.arg.invCtx.scope m.arg.invCtx.alloc m.mid m.srcCode
      m.arg.invCtx.flatState m.fstMid m.arg.ty m.arg.val (.mem m.slot m.offset)
  /-- `atomSrc` grew the allocator slots -/
  grows : m.arg.invCtx.alloc.nextSlot ≤ m.mid.nextSlot
  /-- memory-load tail of `atomOperand` succeeded -/
  rest :
    (do
          let t ← freshSlot
          let load ← copy m.arg.invCtx.scope.width m.arg.ty (.mem m.slot m.offset) (.slot t)
          pure (Flat.Stmt.seq m.srcCode load, Flat.Operand.slot t))
        m.mid =
      .ok ((m.res.code, m.res.op), m.res.after)

/-- Loading a memory-backed word-sized atom into a fresh slot produces `AtomOperandOut`. -/
private theorem atomOperand_mem_holds {width : Width} {m : AtomOpMemCtx width}
    (inp : AtomOpMemIn m) : ∃ fst', AtomOperandOut m.arg m.res fst' := by
  obtain ⟨t', a₁, hBind₁⟩ := simBind_ok inp.rest
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hBind₁.1
  obtain ⟨load, a₂, hBind₂⟩ := simBind_ok hBind₁.2
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind₂.2
  obtain ⟨hCode, hOp⟩ := Prod.mk.inj hPair
  have loadOk := hBind₂.1
  have grows₂ :=
    (grows_copy m.arg.invCtx.scope.width m.arg.ty (.mem m.slot m.offset) (.slot m.mid.nextSlot)
        { m.mid with nextSlot := m.mid.nextSlot + 1 } load a₂ loadOk).slots
  rw [inp.start.inv.scopeWidth] at loadOk
  obtain ⟨fst₂, cOut⟩ :=
    copy_stored_flat_view
      ⟨m.arg.invCtx.run.flat, homeIn m.arg.invCtx.run m.arg.invCtx.scope,
        { m.mid with nextSlot := m.mid.nextSlot + 1 }, a₂, m.arg.ty, m.arg.val,
        .mem m.slot m.offset, .slot m.mid.nextSlot, load, m.fstMid⟩
      (pre := { m.mid with nextSlot := m.mid.nextSlot + 1 })
      { grows := Nat.le_refl _, holds := inp.found.holds,
        srcBelow := fun n h => Nat.lt_succ_of_lt (inp.found.below n h),
        destBelow := by simp [destReads], fits := by simpa [destFits] using inp.isWord,
        room := nofun, pairApart := ⟨nofun, nofun, nofun⟩, memApart := nofun }
      loadOk (by simp)
  obtain ⟨w, fresh, hHolds⟩ := cOut.stored
  obtain ⟨w', sv⟩ :=
    srcAt_word_view (env := ⟨homeIn m.arg.invCtx.run m.arg.invCtx.scope, fst₂, m.arg.ty, m.arg.val⟩)
      (op := .slot m.mid.nextSlot) hHolds
  have hGrows : m.arg.invCtx.alloc.nextSlot ≤ m.mid.nextSlot := inp.grows
  have hGrows₂ : m.mid.nextSlot + 1 ≤ a₂.nextSlot := grows₂
  refine
    ⟨fst₂, ?_,
      inp.found.fresh.trans
        ((OnlyFresh.set hGrows w).trans
          (fresh.mono (show m.arg.invCtx.alloc.nextSlot ≤ m.mid.nextSlot + 1 by omega))),
      fun n h => ?_, sv.admits, ⟨w', sv.wordVal, ?_⟩⟩
  · rw [← hCode]
    exact inp.found.reach.seq cOut.reach
  · rw [← hOp] at h
    cases h
    rw [← hAfter]
    omega
  · rw [← hOp]
    exact sv.opWord

/-- The operand `atomOperand` gives a word-held atom holds the atom's word after its code, which
changes only temporaries, and a slot it names was allocated. -/
private theorem atomOperand_holds {width : Width} {ctx : ArgCtx width} {res : AtomOpRes}
    (start : ArgStart ctx) (isWord : Ty.isWord width ctx.ty = true)
    (lowered :
      atomOperand ctx.invCtx.scope ctx.atom ctx.invCtx.alloc =
        .ok ((res.code, res.op), res.after)) :
    ∃ fst', AtomOperandOut ctx res fst' := by
  unfold atomOperand at lowered
  obtain ⟨srcRes, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨srcCode, src, ty'⟩ := srcRes
  have srcOk := hBind.1
  have rest := hBind.2
  have hTy : ty' = ctx.ty := start.srcTy (res := ⟨srcCode, src, ty', mid⟩) srcOk
  subst hTy
  obtain ⟨fst₁, found⟩ := atomSrc_found start.inv srcOk start.value
  have grows := simGrows_atomSrc srcOk
  cases src with
  | word op' =>
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 rest
    obtain ⟨hCode, hOp⟩ := Prod.mk.inj hPair
    obtain ⟨w, sv⟩ :=
      srcAt_word_view (env := ⟨homeIn ctx.invCtx.run ctx.invCtx.scope, fst₁, ctx.ty, ctx.val⟩)
        (op := op') found.holds
    refine ⟨fst₁, ?_, found.fresh, fun n h => ?_, sv.admits, ⟨w, sv.wordVal, ?_⟩⟩
    · rw [← hCode]
      exact found.reach
    · rw [← hOp] at h
      rw [← hAfter]
      exact found.below n (by simp [h, srcSlots])
    · rw [← hOp]
      exact sv.opWord
  | mem t o =>
    exact
      atomOperand_mem_holds (m := ⟨ctx, srcCode, t, o, mid, fst₁, res⟩)
        ⟨start, isWord, found, grows.slots, rest⟩
  | none
  | pair _
  | wide _ _ => cases rest

/-- Memory-backed result of `atomSrc`. This is data. -/
private structure MemSrcRes where
  /-- lowered Flat code -/
  code : Flat.Stmt
  /-- base address slot -/
  slot : Nat
  /-- byte offset from the base slot -/
  offset : Nat
  /-- inferred type of the atom -/
  ty : Ty
  /-- allocator after lowering -/
  after : Alloc

/-- `atomSrc` finds an atom in memory at the start of the bytes its slot points at. -/
private theorem atomSrc_mem_zero {scope : Scope} {a : Atom} {alloc : Alloc} {res : MemSrcRes}
    (h : atomSrc scope a alloc = .ok ((res.code, .mem res.slot res.offset, res.ty), res.after)) :
    res.offset = 0 := by
  cases a with
  | unit => simp [atomSrc, M.pure_ok] at h
  | lit s n =>
    simp only [atomSrc] at h
    split at h <;> simp [M.pure_ok] at h
  | var idx =>
    simp only [atomSrc, varSrc] at h
    cases hv : scope.vars[idx]? <;> simp only [hv, M.refuse_ok] at h
    rename_i var
    cases hh : var.home with
    | none => simp only [hh, M.pure_ok, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
    | slot _ =>
      simp only [hh, M.pure_ok] at h
      cases hty : var.ty <;> simp only [hty, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      all_goals split at h <;> simp only [reduceCtorEq, false_and, and_false] at h
    | frame _ =>
      simp only [hh] at h
      obtain ⟨_, _, hBind⟩ := simBind_ok h
      obtain ⟨hPair, _⟩ := M.pure_ok.1 hBind.2
      obtain ⟨_, hSrcTy⟩ := Prod.mk.inj hPair
      obtain ⟨hMemEq, _⟩ := Prod.mk.inj hSrcTy
      exact (Src.mem.inj hMemEq).2.symm

/-- An argument of type `Unit` is `()`. -/
private theorem ArgStart.unit {width : Width} {ctx : ArgCtx width} (start : ArgStart ctx)
    (isUnit : ctx.ty = .unit) : ctx.val = .unit := by
  obtain ⟨checkCtx, agrees, typed⟩ := start.agrees
  have value := start.value
  cases hAtom : ctx.atom with
  | unit =>
    rw [hAtom] at value
    simpa [Atom.eval] using value.symm
  | lit =>
    rw [hAtom, isUnit] at typed
    simp only [Check.atomTy] at typed
    split at typed <;> simp at typed
  | var idx =>
    rw [hAtom] at typed value
    have same := congrArg (·[idx]?) agrees.vars
    simp only [Check.atomTy, Check.Ctx.var, bind, Except.bind, pure, Except.pure] at typed
    cases hv : ctx.invCtx.scope.vars[idx]? <;> cases hc : checkCtx.vars[idx]? <;>
      simp only [hv, hc, reduceCtorEq, List.getElem?_map, Option.map_none, Option.map_some,
        Option.some.injEq] at typed same
    rename_i var _
    refine
      holds_unit (ctx :=
        ⟨homeIn ctx.invCtx.run ctx.invCtx.scope, ctx.invCtx.flatState,
          varCell width ctx.invCtx.run.dataAddr var, ctx.val⟩)
        (start.inv.cells.2 idx _ ctx.val (cellsOf_var hv) value) ?_
    have hvar : var.ty = .unit := (same.symm.trans (Except.ok.inj typed)).trans isUnit
    cases hh : var.home <;> simp [varCell, hh, hvar, Lower.Ty.isWide]

/-- Taking a 32-bit scalar word modulo `2 ^ 32` recovers the low 32 bits. -/
private theorem word_mod32 {width : Width} (bits : width.bits = 64) {s : Scalar}
    (hs : s = .i32 ∨ s = .u32) {n : Nat} (hn : n < 2 ^ 32) :
    Scalar.word width s n % 2 ^ 32 = n := by
  rcases hs with rfl | rfl
  · simp only [Scalar.word, bits, Nat.reducePow]
    split <;> omega
  · rw [Scalar.word_of_ne width (by decide)]
    exact Nat.mod_eq_of_lt hn

/-- `cCall && isWord32 ty` evaluates to `false` when `ty` is not a C-call 32-bit scalar. -/
private theorem isWord32_and_false {cCall : Bool} {ty : Ty}
    (wc : ¬(cCall = true ∧ (ty = .scalar .i32 ∨ ty = .scalar .u32))) :
    (cCall && isWord32 ty) = false := by
  cases cCall
  · rfl
  cases ty <;> simp only [isWord32, Bool.true_and] <;> try rfl
  case scalar s =>
    cases s <;>
      first
      | rfl
      | exact absurd ⟨rfl, .inl rfl⟩ wc
      | exact absurd ⟨rfl, .inr rfl⟩ wc

/-- Context for sign-extending a 32-bit scalar word operand for a 64-bit C call. This is data. -/
private structure Sext32ArgCtx (width : Width) where
  /-- path-to-home lookup -/
  homeOf : Path → Option PathHome
  /-- Flat execution context -/
  flatCtx : Flat.Ctx width.bits
  /-- allocator holding the sign-extension destination slot -/
  mid : Alloc
  /-- Flat state before sign-extension -/
  fst : Flat.State width.bits
  /-- operand holding the 32-bit scalar word -/
  op : Flat.Operand
  /-- scalar parameter type -/
  ty : Ty
  /-- Core scalar value -/
  val : Val
  /-- 4-byte encoding of `val` -/
  bytes : List UInt8

/-- Hypotheses for `argWords_sext32`. This is proof-only evidence. -/
private structure Sext32ArgIn {width : Width} (ctx : Sext32ArgCtx width) : Prop where
  /-- target is 64-bit -/
  bits : width.bits = 64
  /-- type is `i32` or `u32` -/
  w32 : ctx.ty = .scalar .i32 ∨ ctx.ty = .scalar .u32
  /-- value encodes to `ctx.bytes` -/
  enc : ctx.ty.encode width ctx.val = some ctx.bytes
  /-- encoding has 4 bytes -/
  blen : ctx.bytes.length = 4
  /-- low 32 bits of the operand equal the encoded number -/
  opMod : (ctx.op.eval ctx.fst.frame).toNat % 2 ^ 32 = Layout.bytesToNat ctx.bytes

/-- Output of sign-extending a 32-bit scalar argument word. This is proof-only evidence. -/
private structure Sext32ArgOut {width : Width} (ctx : Sext32ArgCtx width)
    (fst' : Flat.State width.bits) : Prop where
  /-- sign-extension reaches `fst'` -/
  reach : Reaches ctx.flatCtx (sext32 ctx.mid.nextSlot ctx.op) ctx.fst fst'
  /-- only temporaries above `ctx.mid` change -/
  fresh : OnlyFresh ctx.mid ctx.fst fst'
  /-- the destination slot satisfies `ArgHolds` for a C call -/
  holds :
    ArgHolds width ctx.homeOf true (.word 4) ctx.ty ctx.val
      [(fst'.frame.slots ctx.mid.nextSlot).toNat]

/-- Sign-extending a 32-bit scalar word operand produces a valid 64-bit C-call argument word. -/
private theorem argWords_sext32 {width : Width} {ctx : Sext32ArgCtx width} (inp : Sext32ArgIn ctx) :
    ∃ fst', Sext32ArgOut ctx fst' := by
  have bits := inp.bits
  have hw64 : width = .w64 := by
    cases width
    subst bits
    rfl
  subst hw64
  obtain ⟨fst', hStep⟩ :=
    sext32_reaches inp.bits ⟨ctx.flatCtx, ctx.mid, ctx.fst, ctx.mid.nextSlot, ctx.op⟩
      (Nat.le_refl _)
  obtain ⟨reach, fresh, slotEq⟩ := hStep
  exact
    ⟨fst', reach, fresh, ctx.bytes, inp.enc, inp.blen, by
      simp only [inp.bits, and_true, inp.w32, ↓reduceIte, slotEq, inp.opMod]⟩

/-- Output code, operand list, and allocator produced by `argWords`. This is data. -/
private structure ArgWordsRes where
  /-- lowered Flat code -/
  code : Flat.Stmt
  /-- operands carrying the argument words -/
  ops : List Flat.Operand
  /-- allocator after lowering -/
  after : Alloc

/-- Postcondition of `argWords_holds` and `argsWords_holds`, bundling reachability to `fst'`,
fresh temporary preservation above `alloc`, operand slot bounds within `after`, and `holdsPred`.
This is proof-only evidence. -/
public structure ArgsWordsOut {width : Width} (run : Run width) (alloc after : Alloc)
    (code : Flat.Stmt) (ops : List Flat.Operand) (fst fst' : Flat.State width.bits)
    (holdsPred : List Nat → Prop) : Prop where
  /-- execution reaches `fst'` -/
  reach : Reaches run.flat code fst fst'
  /-- only temporaries above `alloc` change -/
  fresh : OnlyFresh alloc fst fst'
  /-- every slot operand was allocated before `after` -/
  below : ∀ op ∈ ops, ∀ n, op = .slot n → n < after.nextSlot
  /-- the operand values satisfy `holdsPred` -/
  holds : holdsPred (ops.map fun op => (op.eval fst'.frame).toNat)

/-- Context for a single-word scalar argument found in a word source. This is data. -/
private structure WordScalarCtx (width : Width) where
  /-- argument context -/
  arg : ArgCtx width
  /-- C calling convention flag -/
  cCall : Bool
  /-- byte size of the word parameter -/
  size : Nat
  /-- scalar kind -/
  scalar : Scalar
  /-- numeric scalar value -/
  num : Nat
  /-- lowered `atomSrc` code -/
  srcCode : Flat.Stmt
  /-- operand returned by `atomSrc` -/
  op : Flat.Operand
  /-- allocator after `atomSrc` -/
  mid : Alloc
  /-- Flat state after `atomSrc` -/
  fstMid : Flat.State width.bits
  /-- overall `argWords` output -/
  res : ArgWordsRes

/-- Hypotheses for a word-held scalar argument. This is proof-only evidence. -/
private structure WordScalarIn {width : Width} (c : WordScalarCtx width) : Prop where
  /-- argument start invariants hold -/
  start : ArgStart c.arg
  /-- type equals `c.scalar` -/
  tyEq : c.arg.ty = .scalar c.scalar
  /-- value equals `.scalar c.scalar c.num` -/
  valEq : c.arg.val = .scalar c.scalar c.num
  /-- size matches the scalar type -/
  sizeEq : (Ty.scalar c.scalar).size width = c.size
  /-- scalar fits in one target word -/
  small : c.scalar.bytes width ≤ width.bytes
  /-- value is in range of `c.scalar` -/
  numLt : c.num < c.scalar.size width
  /-- `atomSrc` succeeded with `c.fstMid` -/
  found :
    AtomFound c.arg.invCtx.run c.arg.invCtx.scope c.arg.invCtx.alloc c.mid c.srcCode
      c.arg.invCtx.flatState c.fstMid (.scalar c.scalar) (.scalar c.scalar c.num) (.word c.op)
  /-- `atomSrc` grew the allocator slots -/
  growsSlots : c.arg.invCtx.alloc.nextSlot ≤ c.mid.nextSlot
  /-- the operand holds the scalar's target word -/
  opWord : c.op.eval c.fstMid.frame = BitVec.ofNat width.bits (c.scalar.word width c.num)
  /-- the rest of `argWords` succeeded -/
  rest :
    (if c.arg.invCtx.scope.width.bits = 64 then
          if c.cCall && isWord32 (.scalar c.scalar) then do
            let t ← freshSlot
            pure (Flat.Stmt.seq c.srcCode (sext32 t c.op), [Flat.Operand.slot t])
          else
            if Ty.scalar c.scalar = Ty.scalar .i32 then do
              let t ← freshSlot
              pure
                  (Flat.Stmt.seq c.srcCode (.bin t .band c.op (.imm u32Mask)),
                    [Flat.Operand.slot t])
            else pure (c.srcCode, [c.op])
        else pure (c.srcCode, [c.op]))
        c.mid =
      .ok ((c.res.code, c.res.ops), c.res.after)

/-- A 64-bit word-held `i32`/`u32` scalar argument passed to a C callee is sign-extended. -/
private theorem argWords_word_scalar_w64_sext {width : Width} {c : WordScalarCtx width}
    (inp : WordScalarIn c) (bits : width.bits = 64)
    (wc : c.cCall = true ∧ (c.scalar = .i32 ∨ c.scalar = .u32)) :
    ∃ fst',
      ArgsWordsOut c.arg.invCtx.run c.arg.invCtx.alloc c.res.after c.res.code c.res.ops
        c.arg.invCtx.flatState fst'
        (ArgHolds width (homeIn c.arg.invCtx.run c.arg.invCtx.scope) c.cCall (.word c.size) c.arg.ty
          c.arg.val) := by
  have pow : (2 : Nat) ^ width.bits = 2 ^ 64 := by rw [bits]
  obtain ⟨hCCall, w32⟩ := wc
  have isW : isWord32 (.scalar c.scalar) = true := by rcases w32 with h | h <;> simp [h, isWord32]
  have hRest := inp.rest
  simp only [inp.start.inv.scopeWidth, bits, hCCall, isW, Bool.and_self, ↓reduceIte] at hRest
  obtain ⟨t', a₁, hBind⟩ := simBind_ok hRest
  obtain ⟨hT, hA₁⟩ := freshSlot_ok.1 hBind.1
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind.2
  obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
  have sBytes : c.scalar.bytes width = 4 := by rcases w32 with h | h <;> simp [h, Scalar.bytes]
  have hSize : c.size = 4 := by simpa [Ty.size, Ty.shape, sBytes] using inp.sizeEq.symm
  have nLt : c.num < 2 ^ 32 := by rcases w32 with h | h <;> simpa [h, Scalar.size] using inp.numLt
  have hOpMod :
    (c.op.eval c.fstMid.frame).toNat % 2 ^ 32 = Layout.bytesToNat (Memory.natBytes c.num 4) := by
    rw [inp.opWord, BitVec.toNat_ofNat, pow, Layout.bytesToNat_natBytes,
      show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt nLt,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    exact word_mod32 bits w32 nLt
  obtain ⟨fst₂, out₂⟩ :=
    argWords_sext32 (ctx :=
      ⟨homeIn c.arg.invCtx.run c.arg.invCtx.scope, c.arg.invCtx.run.flat, c.mid, c.fstMid, c.op,
        .scalar c.scalar, .scalar c.scalar c.num, Memory.natBytes c.num 4⟩)
      ⟨bits, w32.elim (fun h => .inl (congrArg Ty.scalar h)) (fun h => .inr (congrArg Ty.scalar h)),
        by simp [Ty.encode, inp.numLt, sBytes], rfl, hOpMod⟩
  refine ⟨fst₂, ?_, inp.found.fresh.trans (out₂.fresh.mono inp.growsSlots), ?_, ?_⟩
  · rw [← hCode, hT]
    exact inp.found.reach.seq out₂.reach
  · intro op hMem n hSlot
    rw [← hOps] at hMem
    simp only [List.mem_singleton] at hMem
    rw [hMem] at hSlot
    cases hSlot
    rw [← hAfter, hA₁, hT]
    exact Nat.lt_succ_self _
  · rw [inp.tyEq, inp.valEq, hCCall, hSize, ← hOps]
    simpa only [List.map_cons, List.map_nil, Operand.eval_slot, hT] using out₂.holds

/-- A 64-bit word-held `i32` scalar argument passed to a Millipede callee is masked to 32 bits. -/
private theorem argWords_word_scalar_w64_i32 {width : Width} {c : WordScalarCtx width}
    (inp : WordScalarIn c) (bits : width.bits = 64) (hCCallF : c.cCall = false)
    (i32 : c.scalar = .i32) :
    ∃ fst',
      ArgsWordsOut c.arg.invCtx.run c.arg.invCtx.alloc c.res.after c.res.code c.res.ops
        c.arg.invCtx.flatState fst'
        (ArgHolds width (homeIn c.arg.invCtx.run c.arg.invCtx.scope) c.cCall (.word c.size) c.arg.ty
          c.arg.val) := by
  have pow : (2 : Nat) ^ width.bits = 2 ^ 64 := by rw [bits]
  have hRest := inp.rest
  simp only [inp.start.inv.scopeWidth, bits, hCCallF, i32, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte] at hRest
  obtain ⟨t', a₁, hBind⟩ := simBind_ok hRest
  obtain ⟨hT, hA₁⟩ := freshSlot_ok.1 hBind.1
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind.2
  obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
  have nLt : c.num < 2 ^ 32 := by simpa [i32, Scalar.size] using inp.numLt
  have hNumLtI32 : c.num < Scalar.i32.size width := by
    rw [← i32]
    exact inp.numLt
  let fst₂ : Flat.State width.bits :=
    { c.fstMid with
      frame :=
        c.fstMid.frame.set c.mid.nextSlot
          (Flat.BinOp.eval .band (c.op.eval c.fstMid.frame) (BitVec.ofNat width.bits u32Mask)) }
  refine ⟨fst₂, ?_, inp.found.fresh.trans (OnlyFresh.set inp.growsSlots _), ?_, ?_⟩
  · rw [← hCode, hT]
    exact inp.found.reach.seq (Reaches.bin c.fstMid c.mid.nextSlot .band c.op (.imm u32Mask))
  · intro op hMem n hSlot
    rw [← hOps] at hMem
    simp only [List.mem_singleton] at hMem
    rw [hMem] at hSlot
    cases hSlot
    rw [← hAfter, hA₁, hT]
    exact Nat.lt_succ_self _
  · rw [inp.tyEq, inp.valEq, hCCallF, i32, ← hOps]
    refine
      ⟨Memory.natBytes c.num 4, by simp [Ty.encode, hNumLtI32, Scalar.bytes], by
        simpa [i32, Ty.size, Ty.shape, Scalar.bytes] using inp.sizeEq, ?_⟩
    simp only [fst₂, List.map_cons, List.map_nil, Operand.eval_slot, Frame.set_slots, ↓reduceIte,
      Flat.BinOp.eval, inp.opWord, List.cons.injEq, and_true, Layout.bytesToNat_natBytes,
      BitVec.toNat_and, BitVec.toNat_ofNat, bits, u32Mask, hT, i32]
    rw [Nat.mod_eq_of_lt (a := 2 ^ 32 - 1) (by decide), Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), word_mod32 bits (.inl rfl) nLt]
    simp [show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt nLt]

/-- A 64-bit word-held scalar argument produces `ArgsWordsOut`, covering C-call sign extension,
`i32` masking, and direct pass-through. -/
private theorem argWords_word_scalar_w64 {width : Width} {c : WordScalarCtx width}
    (inp : WordScalarIn c) (bits : width.bits = 64) :
    ∃ fst',
      ArgsWordsOut c.arg.invCtx.run c.arg.invCtx.alloc c.res.after c.res.code c.res.ops
        c.arg.invCtx.flatState fst'
        (ArgHolds width (homeIn c.arg.invCtx.run c.arg.invCtx.scope) c.cCall (.word c.size) c.arg.ty
          c.arg.val) := by
  have pow : (2 : Nat) ^ width.bits = 2 ^ 64 := by rw [bits]
  by_cases wc : c.cCall = true ∧ (c.scalar = .i32 ∨ c.scalar = .u32)
  · exact argWords_word_scalar_w64_sext inp bits wc
  · have condF : (c.cCall && isWord32 (.scalar c.scalar)) = false :=
      isWord32_and_false (by simpa [Ty.scalar.injEq] using wc)
    by_cases i32 : c.scalar = .i32
    · have hCCallF : c.cCall = false := by
        cases hcc : c.cCall
        · rfl
        · exact absurd ⟨hcc, .inl i32⟩ wc
      exact argWords_word_scalar_w64_i32 inp bits hCCallF i32
    · have hRest := inp.rest
      simp only [inp.start.inv.scopeWidth, bits, condF, Bool.false_eq_true,
        show ¬(Ty.scalar c.scalar = .scalar .i32) by simpa using i32, ↓reduceIte, M.pure_ok,
        Prod.mk.injEq] at hRest
      obtain ⟨⟨hCode, hOps⟩, hAfter⟩ := hRest
      have nLt64 : c.num < 2 ^ 64 := by
        have h64 := Scalar.size_le_64 bits c.scalar
        have hLt := inp.numLt
        omega
      have hScalarLe := Layout.scalar_size_le width c.scalar
      have hNumLtBytes : c.num < 256 ^ c.scalar.bytes width := by
        have hLt := inp.numLt
        omega
      refine ⟨c.fstMid, ?_, inp.found.fresh, ?_, ?_⟩
      · rw [← hCode]
        exact inp.found.reach
      · intro op hMem n hSlot
        rw [← hOps] at hMem
        simp only [List.mem_singleton] at hMem
        rw [hMem] at hSlot
        rw [← hAfter]
        exact inp.found.below n (by simp [hSlot, srcSlots])
      · rw [inp.tyEq, inp.valEq, ← hOps]
        refine
          ⟨Memory.natBytes c.num (c.scalar.bytes width), by simp [Ty.encode, inp.numLt], by
            simpa [Ty.size, Ty.shape] using inp.sizeEq, ?_⟩
        simp [inp.opWord, pow, Scalar.word_of_ne width i32, Nat.mod_eq_of_lt nLt64,
          Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt hNumLtBytes]
        exact fun _ hc hs => absurd ⟨hc, hs⟩ wc

/-- A word-held scalar argument produces `ArgsWordsOut` on both 32-bit and 64-bit targets. -/
private theorem argWords_word_scalar {width : Width} {c : WordScalarCtx width}
    (inp : WordScalarIn c) :
    ∃ fst',
      ArgsWordsOut c.arg.invCtx.run c.arg.invCtx.alloc c.res.after c.res.code c.res.ops
        c.arg.invCtx.flatState fst'
        (ArgHolds width (homeIn c.arg.invCtx.run c.arg.invCtx.scope) c.cCall (.word c.size) c.arg.ty
          c.arg.val) := by
  rcases width.valid with bits | bits
  · have not64 : c.arg.invCtx.scope.width.bits ≠ 64 := by
      rw [inp.start.inv.scopeWidth, bits]
      omega
    have wNot64 : width.bits ≠ 64 := by omega
    have hRest := inp.rest
    simp only [not64, ↓reduceIte, M.pure_ok, Prod.mk.injEq] at hRest
    obtain ⟨⟨hCode, hOps⟩, hAfter⟩ := hRest
    have nLtW : c.num < 2 ^ width.bits := by
      have wb : width.bytes = 4 := by simp [Width.bytes, bits]
      have hSmall := inp.small
      have hLt := inp.numLt
      rw [wb] at hSmall
      rw [bits]
      cases hSc : c.scalar <;> simp [hSc, Scalar.size, Scalar.bytes, bits] at hSmall hLt ⊢ <;> omega
    have sw : c.scalar.word width c.num = c.num := by cases c.scalar <;> simp [Scalar.word, bits]
    have hScalarLe := Layout.scalar_size_le width c.scalar
    have hNumLtBytes : c.num < 256 ^ c.scalar.bytes width := by
      have hLt := inp.numLt
      omega
    refine ⟨c.fstMid, ?_, inp.found.fresh, ?_, ?_⟩
    · rw [← hCode]
      exact inp.found.reach
    · intro op hMem n hSlot
      rw [← hOps] at hMem
      simp only [List.mem_singleton] at hMem
      rw [hMem] at hSlot
      rw [← hAfter]
      exact inp.found.below n (by simp [hSlot, srcSlots])
    · rw [inp.tyEq, inp.valEq, ← hOps]
      refine
        ⟨Memory.natBytes c.num (c.scalar.bytes width), by simp [Ty.encode, inp.numLt], by
          simpa [Ty.size, Ty.shape] using inp.sizeEq, ?_⟩
      simp [wNot64, inp.opWord, sw, Nat.mod_eq_of_lt nLtW, Layout.bytesToNat_natBytes,
        Nat.mod_eq_of_lt hNumLtBytes]
  · exact argWords_word_scalar_w64 inp bits

/-- Context for a single-word argument loaded from a memory source. This is data. -/
private structure WordMemCtx (width : Width) where
  /-- argument context -/
  arg : ArgCtx width
  /-- C calling convention flag -/
  cCall : Bool
  /-- byte size of the word parameter -/
  size : Nat
  /-- lowered `atomSrc` code -/
  srcCode : Flat.Stmt
  /-- base address slot from `atomSrc` -/
  slot : Nat
  /-- allocator after `atomSrc` -/
  mid : Alloc
  /-- Flat state after `atomSrc` -/
  fstMid : Flat.State width.bits
  /-- overall `argWords` output -/
  res : ArgWordsRes

/-- Hypotheses for a memory-backed single-word argument. This is proof-only evidence. -/
private structure WordMemIn {width : Width} (c : WordMemCtx width) : Prop where
  /-- argument start invariants hold -/
  start : ArgStart c.arg
  /-- parameter classification as `.word c.size` -/
  clsWord : ParamClassWord width c.arg.ty (.word c.size) c.size
  /-- `atomSrc` succeeded with `c.fstMid` -/
  found :
    AtomFound c.arg.invCtx.run c.arg.invCtx.scope c.arg.invCtx.alloc c.mid c.srcCode
      c.arg.invCtx.flatState c.fstMid c.arg.ty c.arg.val (.mem c.slot 0)
  /-- `atomSrc` grew the allocator slots -/
  growsSlots : c.arg.invCtx.alloc.nextSlot ≤ c.mid.nextSlot
  /-- the memory read tail of `argWords` succeeded -/
  rest :
    (do
          let t ← freshSlot
          let read ← bytesToWord c.arg.invCtx.scope.width.bytes c.size c.slot 0 t
          if c.arg.invCtx.scope.width.bits = 64 && c.cCall && isWord32 c.arg.ty then
            pure
                (Flat.Stmt.seq c.srcCode (Flat.Stmt.seq read (sext32 t (.slot t))),
                  [Flat.Operand.slot t])
          else
            pure (Flat.Stmt.seq c.srcCode read, [Flat.Operand.slot t]))
        c.mid =
      .ok ((c.res.code, c.res.ops), c.res.after)

/-- Context after the `bytesToWord` read in `argWords_word_mem`. This is data. -/
private structure WordMemReadCtx (width : Width) where
  /-- memory-backed word argument context -/
  memCtx : WordMemCtx width
  /-- encoded bytes of the argument value -/
  bytes : List UInt8
  /-- lowered `bytesToWord` statement -/
  readStmt : Flat.Stmt
  /-- allocator after `bytesToWord` -/
  afterRead : Alloc
  /-- Flat state after `bytesToWord` -/
  fstRead : Flat.State width.bits

/-- Hypotheses after the `bytesToWord` read in `argWords_word_mem`. This is proof-only evidence. -/
private structure WordMemReadIn {width : Width} (r : WordMemReadCtx width) : Prop where
  /-- outer word-mem inputs -/
  memIn : WordMemIn r.memCtx
  /-- `r.bytes` encodes `r.memCtx.arg.val` -/
  enc : Ty.encode width r.memCtx.arg.ty r.memCtx.arg.val = some r.bytes
  /-- `r.bytes` has length `r.memCtx.size` -/
  len : r.bytes.length = r.memCtx.size
  /-- memory at `r.memCtx.slot` reads `r.bytes` -/
  readM :
    r.memCtx.fstMid.mem.readBytes (r.memCtx.fstMid.frame.slots r.memCtx.slot).toNat r.memCtx.size =
      r.bytes
  /-- `bytesToWord` reaches `r.fstRead` -/
  reach : Reaches r.memCtx.arg.invCtx.run.flat r.readStmt r.memCtx.fstMid r.fstRead
  /-- `bytesToWord` changes only temporaries above `r.memCtx.mid` -/
  fresh : OnlyFresh r.memCtx.mid r.memCtx.fstMid r.fstRead
  /-- destination slot lies below `r.afterRead.nextSlot` -/
  next : r.memCtx.mid.nextSlot < r.afterRead.nextSlot
  /-- destination slot holds the loaded bytes as a word -/
  slotEq :
    r.fstRead.frame.slots r.memCtx.mid.nextSlot =
      BitVec.ofNat width.bits
        (Layout.bytesToNat
          (r.memCtx.fstMid.mem.readBytes (r.memCtx.fstMid.frame.slots r.memCtx.slot).toNat
            r.memCtx.size))
  /-- final pure step of `argWords` -/
  rest :
    ((if
              r.memCtx.arg.invCtx.scope.width.bits = 64 && r.memCtx.cCall &&
                isWord32 r.memCtx.arg.ty then
            pure
              (Flat.Stmt.seq r.memCtx.srcCode
                  (Flat.Stmt.seq r.readStmt
                    (sext32 r.memCtx.mid.nextSlot (.slot r.memCtx.mid.nextSlot))),
                [Flat.Operand.slot r.memCtx.mid.nextSlot])
          else
            pure
              (Flat.Stmt.seq r.memCtx.srcCode r.readStmt,
                [Flat.Operand.slot r.memCtx.mid.nextSlot])) :
          M (Flat.Stmt × List Flat.Operand))
        r.afterRead =
      .ok ((r.memCtx.res.code, r.memCtx.res.ops), r.memCtx.res.after)

/-- 64-bit C-call sign-extending completion of `argWords_word_mem`. -/
private theorem argWords_word_mem_w64_sext {width : Width} {r : WordMemReadCtx width}
    (inp : WordMemReadIn r) (bits : width.bits = 64)
    (wc :
      r.memCtx.cCall = true ∧ (r.memCtx.arg.ty = .scalar .i32 ∨ r.memCtx.arg.ty = .scalar .u32)) :
    ∃ fst',
      ArgsWordsOut r.memCtx.arg.invCtx.run r.memCtx.arg.invCtx.alloc r.memCtx.res.after
        r.memCtx.res.code r.memCtx.res.ops r.memCtx.arg.invCtx.flatState fst'
        (ArgHolds width (homeIn r.memCtx.arg.invCtx.run r.memCtx.arg.invCtx.scope) r.memCtx.cCall
          (.word r.memCtx.size) r.memCtx.arg.ty r.memCtx.arg.val) := by
  have pow : (2 : Nat) ^ width.bits = 2 ^ 64 := by rw [bits]
  obtain ⟨hCCall, w32⟩ := wc
  have isW : isWord32 r.memCtx.arg.ty = true := by rcases w32 with h | h <;> simp [h, isWord32]
  obtain ⟨hPair, hAfter⟩ :=
    M.pure_ok.1
      (by
        simpa only [inp.memIn.start.inv.scopeWidth, bits, hCCall, isW, decide_true, Bool.and_self,
          ↓reduceIte] using inp.rest)
  obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
  have hSize : r.memCtx.size = 4 := by
    rcases w32 with h | h <;>
      simpa [h, Ty.size, Ty.shape, Scalar.bytes, bits] using inp.memIn.clsWord.sizeEq.symm
  have lt32 : Layout.bytesToNat r.bytes < 2 ^ 32 := by
    simpa [inp.len, hSize, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] using bytesToNat_lt r.bytes
  have hOpMod :
    ((Flat.Operand.slot r.memCtx.mid.nextSlot).eval r.fstRead.frame).toNat % 2 ^ 32 =
      Layout.bytesToNat r.bytes := by
    simp [Operand.eval_slot, inp.slotEq, pow, inp.readM,
      Nat.mod_eq_of_lt (show Layout.bytesToNat r.bytes < 2 ^ 64 by omega), Nat.mod_eq_of_lt lt32]
  have hBlen4 : r.bytes.length = 4 := by
    have hL := inp.len
    omega
  obtain ⟨fst₃, out₃⟩ :=
    argWords_sext32 (ctx :=
      ⟨homeIn r.memCtx.arg.invCtx.run r.memCtx.arg.invCtx.scope, r.memCtx.arg.invCtx.run.flat,
        r.memCtx.mid, r.fstRead, .slot r.memCtx.mid.nextSlot, r.memCtx.arg.ty, r.memCtx.arg.val,
        r.bytes⟩)
      ⟨bits, w32, inp.enc, hBlen4, hOpMod⟩
  refine
    ⟨fst₃, ?_, inp.memIn.found.fresh.trans ((inp.fresh.trans out₃.fresh).mono inp.memIn.growsSlots),
      ?_, ?_⟩
  · rw [← hCode]
    exact inp.memIn.found.reach.seq (inp.reach.seq out₃.reach)
  · intro op hMem n hSlot
    rw [← hOps] at hMem
    simp only [List.mem_singleton] at hMem
    rw [hMem] at hSlot
    cases hSlot
    rw [← hAfter]
    exact inp.next
  · rw [hCCall, hSize, ← hOps]
    simpa only [List.map_cons, List.map_nil, Operand.eval_slot] using out₃.holds

/-- 64-bit completion of `argWords_word_mem`, handling optional C-call sign extension. -/
private theorem argWords_word_mem_w64 {width : Width} {r : WordMemReadCtx width}
    (inp : WordMemReadIn r) (bits : width.bits = 64) :
    ∃ fst',
      ArgsWordsOut r.memCtx.arg.invCtx.run r.memCtx.arg.invCtx.alloc r.memCtx.res.after
        r.memCtx.res.code r.memCtx.res.ops r.memCtx.arg.invCtx.flatState fst'
        (ArgHolds width (homeIn r.memCtx.arg.invCtx.run r.memCtx.arg.invCtx.scope) r.memCtx.cCall
          (.word r.memCtx.size) r.memCtx.arg.ty r.memCtx.arg.val) := by
  have pow : (2 : Nat) ^ width.bits = 2 ^ 64 := by rw [bits]
  by_cases wc :
    r.memCtx.cCall = true ∧ (r.memCtx.arg.ty = .scalar .i32 ∨ r.memCtx.arg.ty = .scalar .u32)
  · exact argWords_word_mem_w64_sext inp bits wc
  · obtain ⟨hPair, hAfter⟩ :=
      M.pure_ok.1
        (by
          simpa only [inp.memIn.start.inv.scopeWidth, bits, Bool.and_assoc, isWord32_and_false wc,
            Bool.and_false, Bool.false_eq_true, ↓reduceIte] using inp.rest)
    obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
    refine
      ⟨r.fstRead, ?_, inp.memIn.found.fresh.trans (inp.fresh.mono inp.memIn.growsSlots), ?_, ?_⟩
    · rw [← hCode]
      exact inp.memIn.found.reach.seq inp.reach
    · intro op hMem n hSlot
      rw [← hOps] at hMem
      simp only [List.mem_singleton] at hMem
      rw [hMem] at hSlot
      cases hSlot
      rw [← hAfter]
      exact inp.next
    · rw [← hOps]
      refine ⟨r.bytes, inp.enc, inp.len, ?_⟩
      rw [← inp.readM]
      simp [wc, inp.slotEq, pow,
        Nat.mod_eq_of_lt
            (bytesToNat_readBytes_lt _ _
              (Nat.le_trans inp.memIn.clsWord.small (by simp [Width.bytes, bits])))]

/-- 32-bit completion of `argWords_word_mem`. -/
private theorem argWords_word_mem_w32 {width : Width} {r : WordMemReadCtx width}
    (inp : WordMemReadIn r) (bits : width.bits = 32) :
    ∃ fst',
      ArgsWordsOut r.memCtx.arg.invCtx.run r.memCtx.arg.invCtx.alloc r.memCtx.res.after
        r.memCtx.res.code r.memCtx.res.ops r.memCtx.arg.invCtx.flatState fst'
        (ArgHolds width (homeIn r.memCtx.arg.invCtx.run r.memCtx.arg.invCtx.scope) r.memCtx.cCall
          (.word r.memCtx.size) r.memCtx.arg.ty r.memCtx.arg.val) := by
  have wbBits : 8 * width.bytes = width.bits := by simp [Width.bytes, bits]
  have not64 : r.memCtx.arg.invCtx.scope.width.bits ≠ 64 := by
    rw [inp.memIn.start.inv.scopeWidth, bits]
    omega
  have wNot64 : width.bits ≠ 64 := by omega
  obtain ⟨⟨hCode, hOps⟩, hAfter⟩ := by
    simpa only [decide_eq_false not64, Bool.false_and, Bool.false_eq_true, ↓reduceIte, M.pure_ok,
      Prod.mk.injEq] using inp.rest
  have ltW :
    Layout.bytesToNat
        (r.memCtx.fstMid.mem.readBytes (r.memCtx.fstMid.frame.slots r.memCtx.slot).toNat
          r.memCtx.size) <
      2 ^ width.bits := by
    have hlt :=
      bytesToNat_lt
        (r.memCtx.fstMid.mem.readBytes (r.memCtx.fstMid.frame.slots r.memCtx.slot).toNat
          r.memCtx.size)
    rw [readBytes_length, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at hlt
    have hSmall := inp.memIn.clsWord.small
    refine Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) ?_)
    rw [← wbBits]
    omega
  refine ⟨r.fstRead, ?_, inp.memIn.found.fresh.trans (inp.fresh.mono inp.memIn.growsSlots), ?_, ?_⟩
  · rw [← hCode]
    exact inp.memIn.found.reach.seq inp.reach
  · intro op hMem n hSlot
    rw [← hOps] at hMem
    simp only [List.mem_singleton] at hMem
    rw [hMem] at hSlot
    cases hSlot
    rw [← hAfter]
    exact inp.next
  · rw [← hOps]
    refine ⟨r.bytes, inp.enc, inp.len, ?_⟩
    rw [← inp.readM]
    simp [wNot64, inp.slotEq, Nat.mod_eq_of_lt ltW]

/-- Named projection of `bytesToWord_fresh`. This is proof-only evidence. -/
private structure BytesToWordOut {width : Width} (ctx : Flat.Ctx width.bits) (alloc after : Alloc)
    (code : Flat.Stmt) (dstSlot : Nat) (bytes : List UInt8) (fst fst' : Flat.State width.bits) :
    Prop where
  /-- execution reaches `fst'` -/
  reach : Reaches ctx code fst fst'
  /-- only temporaries above `alloc` change -/
  fresh : OnlyFresh alloc fst fst'
  /-- `after.nextSlot` advances by two past `alloc.nextSlot` -/
  nextEq : after.nextSlot = alloc.nextSlot + 2
  /-- destination slot holds `bytesToNat bytes` -/
  slotEq : fst'.frame.slots dstSlot = BitVec.ofNat width.bits (Layout.bytesToNat bytes)

/-- A memory-backed single-word argument produces `ArgsWordsOut`. -/
private theorem argWords_word_mem {width : Width} {c : WordMemCtx width} (inp : WordMemIn c) :
    ∃ fst',
      ArgsWordsOut c.arg.invCtx.run c.arg.invCtx.alloc c.res.after c.res.code c.res.ops
        c.arg.invCtx.flatState fst'
        (ArgHolds width (homeIn c.arg.invCtx.run c.arg.invCtx.scope) c.cCall (.word c.size) c.arg.ty
          c.arg.val) := by
  obtain ⟨t', a₁, hBind₁⟩ := simBind_ok inp.rest
  obtain ⟨rfl, rfl⟩ := freshSlot_ok.1 hBind₁.1
  obtain ⟨read, a₂, hBind₂⟩ := simBind_ok hBind₁.2
  have readOk := hBind₂.1
  have rest₃ := hBind₂.2
  obtain ⟨bytes, mv⟩ :=
    srcAt_mem_view (env :=
      ⟨homeIn c.arg.invCtx.run c.arg.invCtx.scope, c.fstMid, c.arg.ty, c.arg.val⟩) (slot := c.slot)
      (off := 0) inp.found.holds
  have enc := mv.encoded
  have fits := mv.fits
  have readable := mv.readable
  have readM := mv.readMem
  have len : bytes.length = c.size := by
    rw [← inp.clsWord.sizeEq]
    exact Ty.encodeIn_length width _ c.arg.ty c.arg.val bytes enc
  rw [Ty.encodeIn_eq width _ c.arg.ty inp.clsWord.noRef] at enc
  simp only [len, Nat.add_zero] at fits readable readM
  have tBelow := inp.found.below c.slot (by simp [srcSlots])
  have wb : width.bits / 8 = width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  have readOk' :
    bytesToWord (width.bits / 8) c.size c.slot 0 c.mid.nextSlot
        { c.mid with nextSlot := c.mid.nextSlot + 1 } =
      .ok (read, a₂) := by
    simpa [inp.start.inv.scopeWidth, wb] using readOk
  obtain ⟨fst₂, hReadStep⟩ :=
    bytesToWord_fresh ⟨c.arg.invCtx.run.flat, c.mid, a₂, c.size, c.slot, 0, read, c.fstMid⟩ readOk'
      { bits := width.valid, srcBelow := Nat.lt_succ_of_lt tBelow,
        dstBelow := Nat.lt_succ_self c.mid.nextSlot,
        apart := by
          dsimp only
          omega
        small := inp.clsWord.small,
        fits := by
          dsimp only
          rcases Nat.eq_zero_or_pos c.size with zero | pos
          · have hLt := (c.fstMid.frame.slots c.slot).isLt
            omega
          · have hFit := fits pos
            omega
        readable }
  simp only [BytesToWordFreshRun, Nat.add_zero] at hReadStep
  have bwOut :
    BytesToWordOut c.arg.invCtx.run.flat c.mid a₂ read c.mid.nextSlot
      (c.fstMid.mem.readBytes (c.fstMid.frame.slots c.slot).toNat c.size) c.fstMid fst₂ := by
    constructor <;> grind
  have nextEq := bwOut.nextEq
  have readIn : WordMemReadIn ⟨c, bytes, read, a₂, fst₂⟩ :=
    ⟨inp, enc, len, readM, bwOut.reach, bwOut.fresh, show c.mid.nextSlot < a₂.nextSlot by omega,
      bwOut.slotEq, rest₃⟩
  rcases width.valid with bits | bits
  · exact argWords_word_mem_w32 readIn bits
  · exact argWords_word_mem_w64 readIn bits

/-- Bundled context for lowering one call argument via `argWords`. This is data. -/
private structure ArgLowerCtx (width : Width) where
  /-- core/flat argument context -/
  arg : ArgCtx width
  /-- C calling convention flag -/
  cCall : Bool
  /-- parameter class -/
  cls : ParamClass
  /-- lowered result -/
  res : ArgWordsRes

/-- Bundled start and lowering hypotheses for one call argument. This is proof-only evidence. -/
private structure ArgLowerIn {width : Width} (l : ArgLowerCtx width) : Prop where
  /-- argument start invariants hold -/
  start : ArgStart l.arg
  /-- `argWords` lowered `l.arg.atom` -/
  lowered :
    argWords l.arg.invCtx.scope l.cCall l.cls l.arg.atom l.arg.invCtx.alloc =
      .ok ((l.res.code, l.res.ops), l.res.after)

/-- A `.word size` argument produces `ArgsWordsOut`. -/
private theorem argWords_word {width : Width} {l : ArgLowerCtx width} {size : Nat}
    (inp : ArgLowerIn l) (clsWord : ParamClassWord width l.arg.ty l.cls size) :
    ∃ fst',
      ArgsWordsOut l.arg.invCtx.run l.arg.invCtx.alloc l.res.after l.res.code l.res.ops
        l.arg.invCtx.flatState fst'
        (ArgHolds width (homeIn l.arg.invCtx.run l.arg.invCtx.scope) l.cCall l.cls l.arg.ty
          l.arg.val) := by
  have lowered := inp.lowered
  rw [clsWord.clsEq] at lowered ⊢
  unfold argWords at lowered
  obtain ⟨srcRes, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨srcCode, src, ty'⟩ := srcRes
  have srcOk := hBind.1
  have rest := hBind.2
  have hTy : ty' = l.arg.ty := inp.start.srcTy (res := ⟨srcCode, src, ty', mid⟩) srcOk
  subst hTy
  obtain ⟨fst₁, found⟩ := atomSrc_found inp.start.inv srcOk inp.start.value
  have grows := simGrows_atomSrc srcOk
  cases src with
  | word
    op =>
    obtain ⟨w, sv⟩ :=
      srcAt_word_view (env :=
        ⟨homeIn l.arg.invCtx.run l.arg.invCtx.scope, fst₁, l.arg.ty, l.arg.val⟩) (op := op)
        found.holds
    have admits := sv.admits
    have word := sv.wordVal
    have opWord := sv.opWord
    cases hTyC : l.arg.ty with
    | scalar s =>
      rw [hTyC] at admits word found clsWord
      cases hValC : l.arg.val with
      | scalar s' n =>
        rw [hValC] at admits word found
        simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at admits
        obtain ⟨rfl, lt⟩ := admits
        simp only [wordOf] at word
        by_cases hle : s.bytes width ≤ width.bytes
        · simp only [hle, ↓reduceIte, Option.some.injEq] at word
          subst word
          simpa only [hTyC, hValC] using
            argWords_word_scalar (c := ⟨l.arg, l.cCall, size, s, n, srcCode, op, mid, fst₁, l.res⟩)
              ⟨inp.start, hTyC, hValC, clsWord.sizeEq, hle, lt, found, grows.slots, opWord, by
                simpa only [hTyC] using rest⟩
        · simp only [hle, ↓reduceIte, reduceCtorEq] at word
      | _ =>
        rw [hValC] at word
        simp [wordOf] at word
    | ref _ _ =>
      have hByVal := clsWord.byVal
      simp [hTyC, Ty.isByRef] at hByVal
    | _ =>
      rw [hTyC] at word
      cases l.arg.val <;> simp [wordOf] at word
  | mem t
    o =>
    have hZero : o = 0 := atomSrc_mem_zero (res := ⟨srcCode, t, o, l.arg.ty, mid⟩) srcOk
    subst hZero
    exact
      argWords_word_mem (c := ⟨l.arg, l.cCall, size, srcCode, t, mid, fst₁, l.res⟩)
        ⟨inp.start, ⟨rfl, clsWord.noRef, clsWord.sizeEq, clsWord.small, clsWord.byVal⟩, found,
          grows.slots, rest⟩
  | none
  | pair _
  | wide _ _ => cases rest

/-- An argument typed as a wide scalar evaluates to a valid scalar value of that type. -/
private theorem argWords_wide_val {width : Width} {ctx : ArgCtx width} {s : Scalar}
    (start : ArgStart ctx) (wide : ParamClassWide width ctx.ty s) :
    ∃ n, ctx.val = .scalar s n ∧ n < s.size width := by
  have hTyEq := wide.tyEq
  cases hAtom : ctx.atom with
  | unit =>
    obtain ⟨_, _, typed⟩ := start.agrees
    simp [hAtom, hTyEq, Check.atomTy] at typed
  | lit s' m =>
    obtain ⟨_, _, typed⟩ := start.agrees
    simp only [hAtom, hTyEq, Check.atomTy] at typed
    split at typed <;> simp at typed
    obtain ⟨rfl, rfl⟩ := typed
    have val := start.value
    simp [hAtom, Atom.eval] at val
    exact ⟨m, val.2.symm, val.1⟩
  | var idx =>
    obtain ⟨checkCtx, agrees, typed⟩ := start.agrees
    have same := congrArg (·[idx]?) agrees.vars
    simp only [hAtom, hTyEq, Check.atomTy, Check.Ctx.var, bind, Except.bind, pure,
      Except.pure] at typed
    cases hv : ctx.invCtx.scope.vars[idx]? <;> cases hc : checkCtx.vars[idx]? <;>
      simp only [hv, hc, List.getElem?_map, Option.map_none, Option.map_some] at typed same
    · simp at typed
    · simp at same
    · simp at typed
    · rename_i var cvar
      have hvty : var.ty = .scalar s := by
        have h1 : (some var.ty : Option Ty) = some cvar.ty := by simpa using same.symm
        have h2 : cvar.ty = .scalar s := by simpa using typed
        exact (Option.some.inj h1).trans h2
      have hholds :=
        start.inv.cells.2 idx _ ctx.val (cellsOf_var hv)
          (by simpa [hAtom, Atom.eval] using start.value)
      cases hv_home : var.home with
      | none => simp [varCell, hv_home, hvty, Holds] at hholds
      | slot _ =>
        cases hVal : ctx.val with
        | scalar s'
          val =>
          simp [varCell, hv_home, hvty, hVal, Lower.Ty.isWide, wide.wide, Holds,
            Ty.admits] at hholds
          obtain ⟨rfl, nLt, -⟩ := hholds
          exact ⟨val, rfl, nLt.2⟩
        | _ => simp [varCell, hv_home, hvty, hVal, Lower.Ty.isWide, wide.wide, Holds] at hholds
      | frame _ =>
        cases hVal : ctx.val with
        | scalar s' val =>
          simp [varCell, hv_home, hvty, hVal, Holds] at hholds
          obtain ⟨bytes, enc, -⟩ := hholds
          rw [Ty.encodeIn_eq width _ (.scalar s) rfl] at enc
          simp only [Ty.encode, Option.ite_none_right_eq_some] at enc
          obtain ⟨hCond, _⟩ := enc
          obtain ⟨hSEq, nLt⟩ := hCond
          subst hSEq
          exact ⟨val, rfl, nLt⟩
        | _ =>
          simp [varCell, hv_home, hvty, hVal, Holds] at hholds
          obtain ⟨bytes, enc, -⟩ := hholds
          simp [Ty.encodeIn, Ty.encode] at enc

/-- A `.wide` argument produces `ArgsWordsOut` on 32-bit targets. -/
private theorem argWords_wide {width : Width} {l : ArgLowerCtx width} {s : Scalar}
    (inp : ArgLowerIn l) (clsEq : l.cls = .wide) (wide : ParamClassWide width l.arg.ty s) :
    ∃ fst',
      ArgsWordsOut l.arg.invCtx.run l.arg.invCtx.alloc l.res.after l.res.code l.res.ops
        l.arg.invCtx.flatState fst'
        (ArgHolds width (homeIn l.arg.invCtx.run l.arg.invCtx.scope) l.cCall l.cls l.arg.ty
          l.arg.val) := by
  have lowered := inp.lowered
  rw [clsEq] at lowered ⊢
  unfold argWords at lowered
  obtain ⟨wideRes, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨c, lo, hi⟩ := wideRes
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind.2
  obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
  have wideOk := hBind.1
  obtain ⟨n, hvEq, nLt⟩ := argWords_wide_val inp.start wide
  have hWideBytes := wide.wide
  have hw32 : width = .w32 := by
    rcases width.valid with h | h
    · cases width
      subst h
      rfl
    · cases s <;> simp [Scalar.bytes, Width.bytes, h] at hWideBytes
  subst hw32
  have nLt64 : n < 2 ^ 64 := by
    cases s <;> simp [Scalar.bytes, Scalar.size, Width.bytes] at hWideBytes nLt ⊢ <;> omega
  have valEq : l.arg.atom.eval Width.w32 l.arg.invCtx.state.cells = some (Val.scalar s n) := by
    rw [← hvEq]
    exact inp.start.value
  obtain ⟨fst₁, wOut⟩ :=
    atomWide_word_out (query := ⟨l.arg.invCtx, mid, l.arg.atom, c, lo, hi, s, n⟩) inp.start.inv
      wideOk valEq wide.wide
  have below := atomWide_below inp.start.inv valEq wideOk
  have hcut :
    Memory.natBytes n 8 = Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 := by
    rw [natBytes_mod 32 (.inl rfl) n 4 (Nat.le_refl 4), show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ←
      natBytes_add n 4 4]
  refine ⟨fst₁, ?_, wOut.fresh, ?_, ?_⟩
  · rw [← hCode]
    exact wOut.reach
  · intro op hMem n' hSlot
    rw [← hOps] at hMem
    rw [← hAfter]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl <;> exact below _ (by simp [hSlot, operandSlots])
  · rw [wide.tyEq, hvEq, ← hOps]
    refine
      ⟨Memory.natBytes n 8, by simp [Ty.encode, wide.scalarBytes, nLt], by
        simp [Memory.natBytes_length], by decide, ?_⟩
    rw [hcut]
    simp only [List.take_left', List.drop_left', Memory.natBytes_length, Layout.bytesToNat_natBytes,
      show (256 : Nat) ^ 4 = 2 ^ 32 by decide, List.map_cons, List.map_nil, List.cons.injEq,
      and_true]
    exact
      ⟨by
        dsimp only [Width.w32]
        simpa [Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 by omega)] using
          congrArg BitVec.toNat wOut.lo,
        by
        dsimp only [Width.w32]
        simpa [Nat.mod_eq_of_lt (show n / 2 ^ 32 < 2 ^ 32 by omega)] using
          congrArg BitVec.toNat wOut.hi⟩

/-- A `.ref` argument produces `ArgsWordsOut`. -/
private theorem argWords_ref {width : Width} {l : ArgLowerCtx width} {ex : Bool} {target : Ty}
    (inp : ArgLowerIn l) (clsRef : ParamClassRef l.arg.ty l.cls ex target) :
    ∃ fst',
      ArgsWordsOut l.arg.invCtx.run l.arg.invCtx.alloc l.res.after l.res.code l.res.ops
        l.arg.invCtx.flatState fst'
        (ArgHolds width (homeIn l.arg.invCtx.run l.arg.invCtx.scope) l.cCall l.cls l.arg.ty
          l.arg.val) := by
  have lowered := inp.lowered
  rw [clsRef.clsEq] at lowered ⊢
  unfold argWords at lowered
  obtain ⟨opPair, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨c, op⟩ := opPair
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind.2
  obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
  obtain ⟨fst₁, opOut⟩ :=
    atomOperand_holds (res := ⟨c, op, mid⟩) inp.start (by simp [clsRef.tyEq, Ty.isWord]) hBind.1
  obtain ⟨w, word, opWord⟩ := opOut.word
  refine ⟨fst₁, ?_, opOut.fresh, ?_, ?_⟩
  · rw [← hCode]
    exact opOut.reach
  · intro op' hMem n hSlot
    rw [← hOps] at hMem
    simp only [List.mem_singleton] at hMem
    rw [hMem] at hSlot
    rw [← hAfter]
    exact opOut.below n hSlot
  · rw [clsRef.tyEq] at word ⊢
    rw [← hOps]
    cases hVal : l.arg.val with
    | ref path =>
      rw [hVal] at word
      simp only [wordOf, refAddr] at word
      split at word <;> (try split at word) <;> cases word
      rename_i home hh cond
      exact ⟨home, hh, cond.1, cond.2, by simp [opWord]⟩
    | _ =>
      rw [hVal] at word
      simp only [wordOf, reduceCtorEq] at word

/-- Named projection of `SliceHolds`. This is proof-only evidence. -/
private structure SliceHoldsView {width : Width} (homeOf : Path → Option PathHome)
    (fst : Flat.State width.bits) (slot : Nat) (exclusive : Bool) (elem : Ty) (array : Path)
    (startIdx len : Nat) (home : PathHome) (count : Nat) : Prop where
  /-- backing array path resolves to `home` -/
  homeEq : homeOf array = some home
  /-- home type is an array of `count` elements -/
  tyEq : home.ty = .arr elem count
  /-- slice bounds fit within `count` -/
  fit : startIdx + len ≤ count
  /-- writability matches exclusivity -/
  writable : (!exclusive || home.writable) = true
  /-- slice length fits in the address space -/
  small : len < 2 ^ width.bits
  /-- first slot holds the slice start address -/
  loSlot : fst.frame.slots slot = BitVec.ofNat width.bits (home.addr + startIdx * elem.size width)
  /-- second slot holds the slice length -/
  hiSlot : fst.frame.slots (slot + 1) = BitVec.ofNat width.bits len

/-- A `.slice` argument produces `ArgsWordsOut`. -/
private theorem argWords_slice {width : Width} {l : ArgLowerCtx width} {ex : Bool} {elem : Ty}
    (inp : ArgLowerIn l) (clsSlice : ParamClassSlice l.arg.ty l.cls ex elem) :
    ∃ fst',
      ArgsWordsOut l.arg.invCtx.run l.arg.invCtx.alloc l.res.after l.res.code l.res.ops
        l.arg.invCtx.flatState fst'
        (ArgHolds width (homeIn l.arg.invCtx.run l.arg.invCtx.scope) l.cCall l.cls l.arg.ty
          l.arg.val) := by
  have lowered := inp.lowered
  rw [clsSlice.clsEq] at lowered ⊢
  unfold argWords at lowered
  obtain ⟨srcRes, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨srcCode, src, ty'⟩ := srcRes
  have srcOk := hBind.1
  have rest := hBind.2
  have hTy : ty' = l.arg.ty := inp.start.srcTy (res := ⟨srcCode, src, ty', mid⟩) srcOk
  subst hTy
  obtain ⟨fst₁, found⟩ := atomSrc_found inp.start.inv srcOk inp.start.value
  cases src with
  | pair f =>
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 rest
    obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
    have holds := found.holds
    rw [clsSlice.tyEq] at holds
    cases hVal : l.arg.val with
    | slice array startIdx len =>
      rw [hVal] at holds
      simp only [SrcAt, Holds] at holds
      obtain ⟨home, count, hSliceProps⟩ := holds
      have sv :
        SliceHoldsView (homeIn l.arg.invCtx.run l.arg.invCtx.scope) fst₁ f ex elem array startIdx
          len home count := by
        constructor <;> grind
      refine ⟨fst₁, ?_, found.fresh, ?_, ?_⟩
      · rw [← hCode]
        exact found.reach
      · intro op hMem n hSlot
        rw [← hOps] at hMem
        rw [← hAfter]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl <;> cases hSlot <;> exact found.below _ (by simp [srcSlots])
      · rw [clsSlice.tyEq, ← hOps]
        exact
          ⟨home, count, sv.homeEq, sv.tyEq, sv.fit, sv.writable, sv.small, by
            simp [sv.loSlot, sv.hiSlot, Nat.mod_eq_of_lt sv.small]⟩
    | _ =>
      rw [hVal] at holds
      simp only [SrcAt, Holds] at holds
  | none
  | word _
  | mem _ _
  | wide _ _ => simp at rest

/-- The words `argWords` gives one argument show its value as `ArgHolds` says, after code that
changes only temporaries, and a slot they name was allocated. -/
private theorem argWords_holds {width : Width} {l : ArgLowerCtx width} {i : Nat}
    (inp : ArgLowerIn l) (classOk : ParamClass.ofTy width i l.arg.ty = .ok l.cls) :
    ∃ fst',
      ArgsWordsOut l.arg.invCtx.run l.arg.invCtx.alloc l.res.after l.res.code l.res.ops
        l.arg.invCtx.flatState fst'
        (ArgHolds width (homeIn l.arg.invCtx.run l.arg.invCtx.scope) l.cCall l.cls l.arg.ty
          l.arg.val) := by
  rcases ofTy_class classOk with ⟨hCls, hUnit⟩ | ⟨size, clsWord⟩ | ⟨hCls, s, clsWide⟩ |
    ⟨ex, target, clsRef⟩ | ⟨ex, elem, clsSlice⟩
  · have lowered := inp.lowered
    rw [hCls] at lowered ⊢
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 lowered
    obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
    refine ⟨l.arg.invCtx.flatState, ?_, OnlyFresh.refl _ _, ?_, inp.start.unit hUnit, ?_⟩
    · rw [← hCode]
      exact Reaches.skip l.arg.invCtx.flatState
    · intro op hMem
      rw [← hOps] at hMem
      cases hMem
    · rw [← hOps]
      rfl
  · exact argWords_word inp clsWord
  · exact argWords_wide inp hCls clsWide
  · exact argWords_ref inp clsRef
  · exact argWords_slice inp clsSlice

/-- Named projection of `ArgHolds` on a `.wide` parameter. This is proof-only evidence. -/
public structure ArgHoldsWideView (width : Width) (ty : Ty) (val : Val) (words : List Nat)
    (bytes : List UInt8) : Prop where
  /-- `bytes` encode `val` at `ty` -/
  enc : ty.encode width val = some bytes
  /-- `bytes` has length 8 -/
  len : bytes.length = 8
  /-- target machine word is narrower than 8 bytes -/
  lt8 : width.bytes < 8
  /-- `words` holds the low and high 32-bit halves of `bytes` -/
  wordsEq : words = [Layout.bytesToNat (bytes.take 4), Layout.bytesToNat (bytes.drop 4)]

/-- Shared environment for unpacking `ArgHolds` into its class-specific views. This is data. -/
public structure ArgWordsEnv where
  /-- target machine width -/
  width : Width
  /-- path-to-home mapping in the caller scope -/
  homeOf : Path → Option PathHome
  /-- whether the call uses the C calling convention -/
  cCall : Bool
  /-- argument words being inspected -/
  words : List Nat

/-- Named projection of `ArgHolds` on a `.word` parameter. This is proof-only evidence. -/
public structure ArgHoldsWordView (width : Width) (cCall : Bool) (size : Nat) (ty : Ty) (val : Val)
    (words : List Nat) (bytes : List UInt8) : Prop where
  /-- `bytes` encode `val` at `ty` -/
  enc : ty.encode width val = some bytes
  /-- `bytes` has length `size` -/
  len : bytes.length = size
  /-- `words` holds the single argument word of `bytes` -/
  wordsEq :
    words =
      [if width.bits = 64 ∧ cCall ∧ (ty = .scalar .i32 ∨ ty = .scalar .u32) then
          Scalar.word width .i32 (Layout.bytesToNat bytes)
        else Layout.bytesToNat bytes]

/-- `ArgHolds` on a `.word` parameter exposes its encoded bytes in an `ArgHoldsWordView`. -/
public theorem argHolds_word_view {env : ArgWordsEnv} {size : Nat} {ty : Ty} {val : Val}
    (h : ArgHolds env.width env.homeOf env.cCall (.word size) ty val env.words) :
    ∃ bytes, ArgHoldsWordView env.width env.cCall size ty val env.words bytes := by
  obtain ⟨bytes, hProps⟩ := h
  exact ⟨bytes, by constructor <;> grind⟩

/-- `ArgHolds` on a `.wide` parameter exposes its encoded bytes and `ArgHoldsWideView`. -/
public theorem argHolds_wide_view {env : ArgWordsEnv} {ty : Ty} {val : Val}
    (h : ArgHolds env.width env.homeOf env.cCall .wide ty val env.words) :
    ∃ bytes, ArgHoldsWideView env.width ty val env.words bytes := by
  obtain ⟨bytes, hProps⟩ := h
  exact ⟨bytes, by constructor <;> grind⟩

/-- Named projection of `ArgHolds` on a `.ref` parameter. This is proof-only evidence. -/
private structure ArgHoldsRefView {width : Width} (homeOf : Path → Option PathHome)
    (exclusive : Bool) (target : Ty) (path : Path) (words : List Nat) (home : PathHome) : Prop where
  /-- referenced path resolves to `home` -/
  homeEq : homeOf path = some home
  /-- home type matches `target` -/
  tyEq : home.ty = target
  /-- writability satisfies exclusivity -/
  writable : (!exclusive || home.writable) = true
  /-- `words` holds the wrapped address of `home` -/
  wordsEq : words = [home.addr % 2 ^ width.bits]

/-- `ArgHolds` on a `.ref` parameter exposes its home and `ArgHoldsRefView`. -/
private theorem argHolds_ref_view {env : ArgWordsEnv} {exclusive : Bool} {target : Ty} {path : Path}
    (h :
      ArgHolds env.width env.homeOf env.cCall .ref (.ref exclusive target) (.ref path) env.words) :
    ∃ home,
      ArgHoldsRefView (width := env.width) env.homeOf exclusive target path env.words home := by
  obtain ⟨home, hProps⟩ := h
  exact ⟨home, by constructor <;> grind⟩

/-- Named projection of `ArgHolds` on a `.slice` parameter. This is proof-only evidence. -/
private structure ArgHoldsSliceView {width : Width} (homeOf : Path → Option PathHome)
    (exclusive : Bool) (elem : Ty) (array : Path) (start len : Nat) (words : List Nat)
    (home : PathHome) (count : Nat) : Prop where
  /-- backing array path resolves to `home` -/
  homeEq : homeOf array = some home
  /-- home type is an array of `count` elements -/
  tyEq : home.ty = .arr elem count
  /-- slice bounds fit within `count` -/
  fit : start + len ≤ count
  /-- writability satisfies exclusivity -/
  writable : (!exclusive || home.writable) = true
  /-- slice length fits in the address space -/
  small : len < 2 ^ width.bits
  /-- `words` holds the slice address and length -/
  wordsEq : words = [(home.addr + start * elem.size width) % 2 ^ width.bits, len]

/-- `ArgHolds` on a `.slice` parameter exposes its home, array count, and `ArgHoldsSliceView`. -/
private theorem argHolds_slice_view {env : ArgWordsEnv} {exclusive : Bool} {elem : Ty}
    {array : Path} {start len : Nat}
    (h :
      ArgHolds env.width env.homeOf env.cCall .slice (.slice exclusive elem)
        (.slice array start len) env.words) :
    ∃ home count,
      ArgHoldsSliceView (width := env.width) env.homeOf exclusive elem array start len env.words
        home count := by
  obtain ⟨home, count, hProps⟩ := h
  exact ⟨home, count, by constructor <;> grind⟩

/-- Named decomposition of `paramClasses` on a nonempty parameter list. This is proof-only
evidence. -/
public structure ParamClassesConsView (width : Width) (i : Nat) (t : Ty) (ts : List Ty)
    (classes : List ParamClass) (head : ParamClass) (tail : List ParamClass) : Prop where
  /-- the full class list splits into `head :: tail` -/
  classesEq : classes = head :: tail
  /-- `head` classifies `t` at index `i` -/
  headOk : ParamClass.ofTy width i t = .ok head
  /-- `tail` classifies `ts` starting at `i + 1` -/
  tailOk : paramClasses width (i + 1) ts = .ok tail

/-- Decomposing `paramClasses` on a nonempty parameter list yields `ParamClassesConsView`. -/
public theorem paramClasses_cons_view {width : Width} {i : Nat} {t : Ty} {ts : List Ty}
    {classes : List ParamClass} (h : paramClasses width i (t :: ts) = .ok classes) :
    ∃ c cs, ParamClassesConsView width i t ts classes c cs := by
  simp only [paramClasses] at h
  obtain ⟨c, classOk, hAfterC⟩ := simExBind_ok h
  obtain ⟨cs, csOk, hPure⟩ := simExBind_ok hAfterC
  exact ⟨c, cs, (Except.ok.inj hPure).symm, classOk, csOk⟩

/-- Query bundle for the word length of an `ArgHolds` witness. This is data. -/
private structure ArgWordQuery where
  /-- parameter class -/
  cls : ParamClass
  /-- parameter type -/
  ty : Ty
  /-- Core value -/
  val : Val
  /-- argument words -/
  words : List Nat

/-- An argument's words are as many as its class takes. -/
private theorem argHolds_length {width : Width} {homeOf : Path → Option PathHome} {cCall : Bool}
    {query : ArgWordQuery}
    (h : ArgHolds width homeOf cCall query.cls query.ty query.val query.words) :
    query.words.length = query.cls.wordCount := by
  cases hCls : query.cls with
  | none =>
    rw [hCls] at h
    exact congrArg List.length h.2
  | word size =>
    rw [hCls] at h
    obtain ⟨_, wv⟩ := argHolds_word_view (env := ⟨width, homeOf, cCall, query.words⟩) h
    dsimp only at wv
    rw [wv.wordsEq]
    rfl
  | wide =>
    rw [hCls] at h
    obtain ⟨_, wv⟩ := argHolds_wide_view (env := ⟨width, homeOf, cCall, query.words⟩) h
    dsimp only at wv
    rw [wv.wordsEq]
    rfl
  | ref =>
    rw [hCls] at h
    cases hTy : query.ty with
    | ref ex target =>
      cases hVal : query.val with
      | ref path =>
        rw [hTy, hVal] at h
        obtain ⟨_, rv⟩ := argHolds_ref_view (env := ⟨width, homeOf, cCall, query.words⟩) h
        dsimp only at rv
        rw [rv.wordsEq]
        rfl
      | _ =>
        rw [hTy, hVal] at h
        exact False.elim h
    | _ =>
      rw [hTy] at h
      cases hVal : query.val <;>
        · rw [hVal] at h
          exact False.elim h
  | slice =>
    rw [hCls] at h
    cases hTy : query.ty with
    | slice ex elem =>
      cases hVal : query.val with
      | slice array start len =>
        rw [hTy, hVal] at h
        obtain ⟨_, _, sv⟩ := argHolds_slice_view (env := ⟨width, homeOf, cCall, query.words⟩) h
        dsimp only at sv
        rw [sv.wordsEq]
        rfl
      | _ =>
        rw [hTy, hVal] at h
        exact False.elim h
    | _ =>
      rw [hTy] at h
      cases hVal : query.val <;>
        · rw [hVal] at h
          exact False.elim h

/-- Operands whose slots a run leaves alone keep their words. -/
public theorem OnlyFresh.operands {w : Nat} {alloc : Alloc} {fst fst' : Flat.State w}
    (fresh : OnlyFresh alloc fst fst') {ops : List Flat.Operand}
    (below : ∀ op ∈ ops, ∀ n, op = .slot n → n < alloc.nextSlot) :
    ops.map (fun op => (op.eval fst'.frame).toNat) =
      ops.map (fun op => (op.eval fst.frame).toNat) :=
  List.map_congr_left fun op mem => by
    cases op with
    | slot n => simp [fresh.slots n (below _ mem n rfl)]
    | imm _ => rfl

/-- What the code of a call's arguments starts from. Proof-only evidence. -/
public structure ArgsStart {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (st : State) (fst : Flat.State width.bits) (classes : List ParamClass) (tys : List Ty)
    (args : List Atom) (vals : List Val) : Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst
  /-- the arguments have the parameters' types -/
  checked : ∃ ctx, Agrees scope ctx ∧ Check.checkArgs ctx tys args = .ok ()
  /-- the classes are the parameters' -/
  classes : ∃ i, paramClasses width i tys = .ok classes
  /-- the arguments' values -/
  values : args.mapM (Atom.eval width st.cells) = some vals

/-- Query for unpacking `ArgsStart` on a cons argument list. This is data. -/
private structure ArgsConsCtx (width : Width) where
  /-- state invariant context -/
  invCtx : InvStateCtx width
  /-- head parameter class -/
  headCls : ParamClass
  /-- remaining parameter classes -/
  tailClasses : List ParamClass
  /-- full parameter types list -/
  tys : List Ty
  /-- head argument atom -/
  headAtom : Atom
  /-- remaining argument atoms -/
  tailAtoms : List Atom
  /-- evaluated argument values -/
  vals : List Val

/-- Unpacked head and tail types, values, and check context from `ArgsStart`. This is data. -/
private structure ArgsConsData where
  /-- head parameter type -/
  headTy : Ty
  /-- remaining parameter types -/
  tailTys : List Ty
  /-- head argument value -/
  headVal : Val
  /-- remaining argument values -/
  tailVals : List Val
  /-- agreeing check context -/
  checkCtx : Check.Ctx

/-- Unpacked head and tail obligations from `ArgsStart` on a cons argument list. This is
proof-only evidence. -/
private structure ArgsConsUnpacked {width : Width} (q : ArgsConsCtx width) (d : ArgsConsData) :
    Prop where
  /-- `q.tys` equals `d.headTy :: d.tailTys` -/
  tysEq : q.tys = d.headTy :: d.tailTys
  /-- `q.vals` equals `d.headVal :: d.tailVals` -/
  valsEq : q.vals = d.headVal :: d.tailVals
  /-- check context agrees with `q.invCtx.scope` -/
  agrees : Agrees q.invCtx.scope d.checkCtx
  /-- head atom has type `d.headTy` -/
  typed : Check.atomTy d.checkCtx q.headAtom = .ok d.headTy
  /-- tail atoms match `d.tailTys` -/
  checkedRest : Check.checkArgs d.checkCtx d.tailTys q.tailAtoms = .ok ()
  /-- head and tail classes match `d.headTy` and `d.tailTys` -/
  classOk :
    ∃ i,
      ParamClass.ofTy width i d.headTy = .ok q.headCls ∧
        paramClasses width (i + 1) d.tailTys = .ok q.tailClasses
  /-- head atom evaluates to `d.headVal` -/
  value : Atom.eval width q.invCtx.state.cells q.headAtom = some d.headVal
  /-- tail atoms evaluate to `d.tailVals` -/
  valuesRest : q.tailAtoms.mapM (Atom.eval width q.invCtx.state.cells) = some d.tailVals

/-- Unpacked head and tail results of `List.mapM` on a cons list. This is proof-only evidence. -/
private structure MapMConsView {α β : Type} (f : α → Option β) (x : α) (xs : List α) (ys : List β)
    (y : β) (yt : List β) : Prop where
  /-- head element maps to `y` -/
  head : f x = some y
  /-- tail list maps to `yt` -/
  tail : xs.mapM f = some yt
  /-- result list equals `y :: yt` -/
  listEq : ys = y :: yt

/-- `List.mapM` on a cons list decomposes into head and tail evaluations. -/
private theorem mapM_cons_view {α β : Type} {f : α → Option β} {x : α} {xs : List α} {ys : List β}
    (h : (x :: xs).mapM f = some ys) : ∃ y yt, MapMConsView f x xs ys y yt := by
  simp only [List.mapM_cons, bind, pure] at h
  cases hx : f x with
  | none => simp [hx] at h
  | some y =>
    cases hxs : xs.mapM f with
    | none => simp [hx, hxs] at h
    | some yt =>
      simp only [hx, hxs, Option.bind_some, Option.some.injEq] at h
      exact ⟨y, yt, hx, hxs, h.symm⟩

/-- `ArgsStart` on a cons argument list splits into head and tail obligations. -/
private theorem argsStart_cons {width : Width} {q : ArgsConsCtx width}
    (start :
      ArgsStart q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState
        (q.headCls :: q.tailClasses) q.tys (q.headAtom :: q.tailAtoms) q.vals) :
    ∃ d : ArgsConsData, ArgsConsUnpacked q d := by
  obtain ⟨i, classes⟩ := start.classes
  obtain ⟨ctx, agrees, checked⟩ := start.checked
  cases hTys : q.tys with
  | nil =>
    rw [hTys] at classes
    simp [paramClasses] at classes
  | cons t ts =>
    rw [hTys] at classes checked
    obtain ⟨c', cs', pc⟩ := paramClasses_cons_view classes
    obtain ⟨rfl, rfl⟩ := List.cons.inj pc.classesEq
    simp only [Check.checkArgs, Check.expectAtom] at checked
    obtain ⟨_, hExpect, checkedRest⟩ := simExBind_ok checked
    obtain ⟨t', typed, same⟩ := simExBind_ok hExpect
    obtain rfl : t' = t := by
      cases hb : (t' == t) <;>
        simp only [hb, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, pure,
          Except.pure, reduceCtorEq] at same
      exact beq_iff_eq.1 hb
    obtain ⟨v, vs, hv⟩ := mapM_cons_view start.values
    exact
      ⟨⟨t', ts, v, vs, ctx⟩, hTys, hv.listEq, agrees, typed, checkedRest, ⟨i, pc.headOk, pc.tailOk⟩,
        hv.head, hv.tail⟩

/-- The words `argsWords` gives show the arguments' values as `ArgsHold` says, after code that
changes only temporaries, and a slot they name was allocated. -/
public theorem argsWords_holds {width : Width} {run : Run width} {scope : Scope} {st : State}
    {cCall : Bool} :
    ∀ {classes : List ParamClass} {tys : List Ty} {args : List Atom} {vals : List Val}
      {alloc after : Alloc} {fst : Flat.State width.bits} {code : Flat.Stmt}
      {ops : List Flat.Operand},
      ArgsStart run scope alloc st fst classes tys args vals →
        argsWords scope cCall classes args alloc = .ok ((code, ops), after) →
        ∃ fst',
          ArgsWordsOut run alloc after code ops fst fst'
            (ArgsHold width (homeIn run scope) cCall classes tys vals)
  | [], tys, [], vals, alloc, after, fst, code, ops, start, lowered => by
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 lowered
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
    subst hAfter
    obtain ⟨_, classes⟩ := start.classes
    obtain ⟨_, -, checked⟩ := start.checked
    have hValues := start.values
    cases tys with
    | nil =>
      simp only [List.mapM_nil, pure, Option.some.injEq] at hValues
      subst hValues
      exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, by simp, by simp [ArgsHold]⟩
    | cons _ _ => simp [paramClasses, except_bind_ok, pure, Except.pure] at classes
  | c :: cs, tys, a :: as, vals, alloc, after, fst, code, ops, start, lowered => by
    unfold argsWords at lowered
    obtain ⟨headRes, a₁, hBind₁⟩ := simBind_ok lowered
    obtain ⟨c₁, ws⟩ := headRes
    obtain ⟨tailRes, a₂, hBind₂⟩ := simBind_ok hBind₁.2
    obtain ⟨c₂, wss⟩ := tailRes
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind₂.2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
    subst hAfter
    obtain ⟨d, unp⟩ :=
      argsStart_cons (q := ⟨⟨run, scope, alloc, st, fst⟩, c, cs, tys, a, as, vals⟩) start
    have hTysEq : tys = d.headTy :: d.tailTys := unp.tysEq
    have hValsEq : vals = d.headVal :: d.tailVals := unp.valsEq
    subst hTysEq hValsEq
    obtain ⟨i, classOk, csOk⟩ := unp.classOk
    obtain ⟨fst₁, out₁⟩ :=
      argWords_holds (l :=
        ⟨⟨⟨run, scope, alloc, st, fst⟩, a, d.headTy, d.headVal⟩, cCall, c, ⟨c₁, ws, a₁⟩⟩)
        ⟨⟨start.inv, ⟨d.checkCtx, unp.agrees, unp.typed⟩, unp.value⟩, hBind₁.1⟩ classOk
    have grows₁ := grows_argWords scope cCall c a alloc (c₁, ws) a₁ hBind₁.1
    obtain ⟨fst₂, out₂⟩ :=
      argsWords_holds
        ⟨(out₁.fresh.inv start.inv).realloc (start.inv.allocated.grow grows₁),
          ⟨d.checkCtx, unp.agrees, unp.checkedRest⟩, ⟨_, csOk⟩, unp.valuesRest⟩
        hBind₂.1
    have grows₂ := grows_argsWords scope cCall cs as a₁ (c₂, wss) a₂ hBind₂.1
    have len : ws.length = c.wordCount := by
      simpa using argHolds_length (query := ⟨c, d.headTy, d.headVal, _⟩) out₁.holds
    exact
      ⟨fst₂, out₁.reach.seq out₂.reach, out₁.fresh.trans (out₂.fresh.mono grows₁.slots),
        fun op h n e =>
        (List.mem_append.1 h).elim (fun h => Nat.lt_of_lt_of_le (out₁.below op h n e) grows₂.slots)
          (out₂.below op · n e),
        by
        rw [List.map_append, List.take_append_of_le_length (by simp [len]),
          List.take_of_length_le (by simp [len]), out₂.fresh.operands out₁.below]
        exact out₁.holds, by
        rw [List.map_append, List.drop_append_of_le_length (by simp [len]),
          List.drop_of_length_le (by simp [len])]
        exact out₂.holds⟩
  | [], _, _ :: _, _, _, _, _, _, _, _, lowered | _ :: _, _, [], _, _, _, _, _, _, _, lowered => by
    simp [argsWords] at lowered

/-! ## What a call's words show -/

/-- Three contiguous byte segments of a split array encoding. This is data. -/
private structure ArrAppendParts where
  /-- encoded bytes of the prefix elements -/
  bLeft : List UInt8
  /-- encoded bytes of the middle elements -/
  bMid : List UInt8
  /-- encoded bytes of the suffix elements -/
  bRight : List UInt8

/-- Split encoding of a three-part array into three contiguous byte segments. This is proof-only
evidence. -/
private structure ArrAppendEnc (width : Width) (elem : Ty) (left mid right : List Val)
    (bytes : List UInt8) (parts : ArrAppendParts) : Prop where
  /-- encoding of the prefix elements -/
  encLeft : Ty.encode width (.arr elem left.length) (.agg left) = some parts.bLeft
  /-- encoding of the middle elements -/
  encMid : Ty.encode width (.arr elem mid.length) (.agg mid) = some parts.bMid
  /-- encoding of the suffix elements -/
  encRight : Ty.encode width (.arr elem right.length) (.agg right) = some parts.bRight
  /-- concatenation equals the full array's bytes -/
  bytesEq : bytes = parts.bLeft ++ parts.bMid ++ parts.bRight

/-- An array's encoding is the encodings of three runs of its elements, one after another. -/
private theorem Ty.encode_arr_append (width : Width) (elem : Ty) (left mid right : List Val)
    (bytes : List UInt8) :
    Ty.encode width (.arr elem (left ++ mid ++ right).length) (.agg (left ++ mid ++ right)) =
        some bytes ↔
      ∃ parts : ArrAppendParts, ArrAppendEnc width elem left mid right bytes parts := by
  simp only [Ty.encode, List.length_append, List.mapM_append]
  cases hA : List.mapM (Ty.encode width elem) left with
  | none =>
    exact
      ⟨fun h => by simp at h, fun ⟨_, out⟩ => by
        have h1 := out.encLeft
        simp [Ty.encode, hA] at h1⟩
  | some vsA =>
    cases hB : List.mapM (Ty.encode width elem) mid with
    | none =>
      exact
        ⟨fun h => by simp at h, fun ⟨_, out⟩ => by
          have h2 := out.encMid
          simp [Ty.encode, hB] at h2⟩
    | some vsB =>
      cases hC : List.mapM (Ty.encode width elem) right with
      | none =>
        exact
          ⟨fun h => by simp at h, fun ⟨_, out⟩ => by
            have h3 := out.encRight
            simp [Ty.encode, hC] at h3⟩
      | some vsC =>
        constructor
        · intro h
          simp [List.flatten_append] at h
          exact
            ⟨⟨vsA.flatten, vsB.flatten, vsC.flatten⟩, by simp [Ty.encode, hA], by
              simp [Ty.encode, hB], by simp [Ty.encode, hC], by
              simpa [List.append_assoc] using h.symm⟩
        · rintro ⟨parts, out⟩
          have h1 := out.encLeft
          have h2 := out.encMid
          have h3 := out.encRight
          have hBytes := out.bytesEq
          simp [Ty.encode, hA, hB, hC] at h1 h2 h3
          rw [← h1, ← h2, ← h3] at hBytes
          simp [hBytes, List.flatten_append]

/-- Query for splitting an encoded array around a slice run. This is data. -/
private structure EncodeRunQuery (width : Width) where
  /-- array element type -/
  elem : Ty
  /-- total array element count -/
  count : Nat
  /-- starting element index of the slice -/
  start : Nat
  /-- number of elements in the slice -/
  len : Nat
  /-- array value being encoded -/
  old : Val
  /-- full encoded bytes of the array -/
  bytes : List UInt8

/-- Split byte segments of an encoded array around a slice run. This is data. -/
private structure EncodeRunParts where
  /-- elements of the array -/
  elems : List Val
  /-- prefix bytes before the slice -/
  bLeft : List UInt8
  /-- slice bytes -/
  bMid : List UInt8
  /-- suffix bytes after the slice -/
  bRight : List UInt8

/-- Decomposition of an encoded array around a slice run, together with a byte-level replacement
property. This is proof-only evidence. -/
private structure EncodeRunOut {width : Width} (q : EncodeRunQuery width) (p : EncodeRunParts) :
    Prop where
  /-- the value is an aggregate of `p.elems` -/
  oldEq : q.old = .agg p.elems
  /-- `p.elems` has `q.count` elements -/
  elemsLen : p.elems.length = q.count
  /-- the slice elements encode to `p.bMid` -/
  encMid :
    Ty.encode width (.arr q.elem q.len) (.agg ((p.elems.drop q.start).take q.len)) = some p.bMid
  /-- the full bytes split into prefix, slice, and suffix -/
  bytesEq : q.bytes = p.bLeft ++ p.bMid ++ p.bRight
  /-- prefix byte length -/
  lenLeft : p.bLeft.length = q.start * q.elem.size width
  /-- slice byte length -/
  lenMid : p.bMid.length = q.len * q.elem.size width
  /-- replacing the slice elements replaces only `p.bMid` -/
  replace :
    ∀ new nb,
      new.length = q.len →
        Ty.encode width (.arr q.elem new.length) (.agg new) = some nb →
        Ty.encode width (.arr q.elem q.count)
            (.agg (p.elems.take q.start ++ new ++ p.elems.drop (q.start + q.len))) =
          some (p.bLeft ++ nb ++ p.bRight)

/-- An array's encoding is those of the elements before a run, of the run and of the elements
after it, and replacing the run's elements by as many others replaces the run's bytes. -/
private theorem Ty.encode_run {width : Width} {q : EncodeRunQuery width}
    (enc : Ty.encode width (.arr q.elem q.count) q.old = some q.bytes)
    (fit : q.start + q.len ≤ q.count) : ∃ p : EncodeRunParts, EncodeRunOut q p := by
  obtain ⟨elems, hOld⟩ : ∃ elems, q.old = .agg elems := by
    cases hO : q.old <;> simp only [hO, Ty.encode, reduceCtorEq] at enc
    exact ⟨_, rfl⟩
  rw [hOld] at enc
  have hCount : elems.length = q.count := by
    simp only [Ty.encode] at enc
    split at enc <;>
      first
      | assumption
      | cases enc
  have split := List.take_append_drop q.start elems
  rw [← List.take_append_drop q.len (elems.drop q.start), List.drop_drop, ←
    List.append_assoc] at split
  have hEncSplit :
    Ty.encode width
        (.arr q.elem
          (elems.take q.start ++ (elems.drop q.start).take q.len ++
              elems.drop (q.start + q.len)).length)
        (.agg
          (elems.take q.start ++ (elems.drop q.start).take q.len ++ elems.drop (q.start + q.len))) =
      some q.bytes := by
    rwa [split, hCount]
  obtain ⟨parts, appOut⟩ :=
    (Ty.encode_arr_append width q.elem (elems.take q.start) ((elems.drop q.start).take q.len)
          (elems.drop (q.start + q.len)) q.bytes).1
      hEncSplit
  have eA := appOut.encLeft
  have eB := appOut.encMid
  have eC := appOut.encRight
  have hBytes := appOut.bytesEq
  have takeLen : (elems.take q.start).length = q.start := by
    simp
    omega
  have subLen : ((elems.drop q.start).take q.len).length = q.len := by
    simp
    omega
  have lenA := (Layout.roundTrip width _ _ _ eA).1
  have lenB := (Layout.roundTrip width _ _ _ eB).1
  simp only [takeLen, subLen, Ty.size, Ty.shape] at lenA lenB eB
  refine
    ⟨⟨elems, parts.bLeft, parts.bMid, parts.bRight⟩, hOld, hCount, eB, hBytes, lenA, lenB,
      fun new nb newLen encN => ?_⟩
  have hNewLen : new.length = q.len := newLen
  have hRep :=
    (Ty.encode_arr_append width q.elem (elems.take q.start) new (elems.drop (q.start + q.len))
          (parts.bLeft ++ nb ++ parts.bRight)).2
      ⟨⟨parts.bLeft, nb, parts.bRight⟩, eA, encN, eC, rfl⟩
  rwa [show (elems.take q.start ++ new ++ elems.drop (q.start + q.len)).length = q.count
      by
      simp
      omega] at
    hRep

/-- Resolves a borrow-checker span through the path-home map to a word-wrapped Flat byte span
with the requested exclusivity when permitted. -/
public def spanIn (width : Width) (homeOf : Path → Option PathHome) (exclusive : Bool)
    (s : Borrow.NoAlias.Span) : Option Span :=
  (homeOf s.path).bind fun home =>
    if (!exclusive || home.writable) = true then
      (runIn width home.ty home.addr s.run).map fun r => ⟨r.1 % 2 ^ width.bits, r.2, exclusive⟩
    else none

/-- The span an argument of a parameter type passes, if it passes one. -/
private def argSpan (width : Width) (homeOf : Path → Option PathHome) (ty : Ty) (v : Val) :
    Option Span :=
  if ty.isByRef then (Borrow.NoAlias.Span.ofVal v).bind (spanIn width homeOf ty.isExclusive)
  else none

/-- The spans the arguments of a call pass, in parameter order. -/
public def argSpans (width : Width) (homeOf : Path → Option PathHome) :
    List Ty → List Val → List Span
  | ty :: tys, v :: vs => (argSpan width homeOf ty v).toList ++ argSpans width homeOf tys vs
  | _, _ => []

/-- Query for accessing a run of bytes inside a path's home. This is data. -/
private structure RunAccessQuery (width : Width) where
  /-- state invariant context -/
  invCtx : InvStateCtx width
  /-- Core path -/
  path : Path
  /-- resolved home of the path -/
  home : PathHome
  /-- optional slice run within the home -/
  runRange : Option (Nat × Nat)
  /-- starting byte address -/
  addr : Nat
  /-- byte length of the run -/
  len : Nat

/-- Enclosing cell location in `cellsOf` for a run of bytes. This is data. -/
private structure RunCellLoc where
  /-- index of the enclosing cell in `cellsOf` -/
  index : Nat
  /-- type of the enclosing cell -/
  cellTy : Ty
  /-- base memory address of the enclosing cell -/
  base : Nat

/-- Proof that a run of bytes lies within an enclosing cell at `loc`. This is proof-only
evidence. -/
private structure RunCellIn {width : Width} (q : RunAccessQuery width) (loc : RunCellLoc) :
    Prop where
  /-- `cellsOf` holds the enclosing cell at `loc.index` -/
  atIndex :
    (cellsOf q.invCtx.run q.invCtx.scope)[loc.index]? =
      some ⟨loc.cellTy, .mem loc.base, q.home.writable⟩
  /-- the run starts at or after the cell's base -/
  loLe : loc.base ≤ q.addr
  /-- the run ends at or before the cell's end -/
  hiLe : q.addr + q.len ≤ loc.base + loc.cellTy.size width

/-- Memory-access and enclosing-cell properties of a path run. This is proof-only evidence. -/
private structure RunAccessOut {width : Width} (q : RunAccessQuery width) : Prop where
  /-- the run ends within the target address space -/
  fits : q.addr + q.len ≤ 2 ^ width.bits
  /-- the run is readable in Flat memory -/
  readable : q.invCtx.flatState.mem.readable q.addr q.len = true
  /-- when writable, the run is writable in Flat memory and allowed by `run.mayWrite` -/
  writable :
    q.home.writable = true →
      q.invCtx.flatState.mem.writable q.addr q.len = true ∧
        ∀ a, q.addr ≤ a → a < q.addr + q.len → q.invCtx.run.mayWrite a
  /-- an enclosing cell in `cellsOf` contains the run -/
  inCell : ∃ loc : RunCellLoc, RunCellIn q loc

/-- A run of a place's bytes lies inside a cell, ends below `2 ^ bits` and is readable, and
writable where the run may write when the place may be written. -/
private theorem runAccess {width : Width} {q : RunAccessQuery width}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (h : homeIn q.invCtx.run q.invCtx.scope q.path = some q.home)
    (hr : runIn width q.home.ty q.home.addr q.runRange = some (q.addr, q.len)) :
    RunAccessOut q := by
  obtain ⟨ty₀, base, cellAndSel⟩ := homeIn_cell h
  have cell := (cellAt_index cellAndSel.1).2
  obtain ⟨lo₀, hi₀⟩ := selAddr_within width q.path.sel ty₀ base q.home.addr q.home.ty cellAndSel.2
  obtain ⟨lo₁, hi₁⟩ := runIn_within hr
  obtain ⟨fits, readable, writable⟩ :=
    inv.spans _ (List.mem_of_getElem? cell) ⟨base, ty₀.size width, q.home.writable⟩ rfl
  simp only at fits readable writable
  have within : q.addr - base + q.len ≤ ty₀.size width := by omega
  have r := readable_within readable within
  have wr := fun w => writable_within (writable w).1 within
  rw [show base + (q.addr - base) = q.addr by omega] at r wr
  exact
    ⟨by omega, r, fun w =>
      ⟨wr w, fun a _ _ =>
        (writable w).2 a
          (by
            simp [Span.contains]
            omega)⟩,
      ⟨⟨_, ty₀, base⟩,
        ⟨cell, show base ≤ q.addr by omega, show q.addr + q.len ≤ base + ty₀.size width by omega⟩⟩⟩

/-- Query for `holdsRun`. This is data. -/
private structure HoldsRunQuery (width : Width) where
  /-- underlying run access query -/
  access : RunAccessQuery width
  /-- expected bytes read from the run -/
  bytes : List UInt8
  /-- whether the access requires writability -/
  exclusive : Bool

/-- Hypotheses for `holdsRun`. This is proof-only evidence. -/
private structure HoldsRunIn {width : Width} (q : HoldsRunQuery width) : Prop where
  /-- state invariant holds -/
  inv :
    Inv q.access.invCtx.run q.access.invCtx.scope q.access.invCtx.alloc q.access.invCtx.state
      q.access.invCtx.flatState
  /-- path resolves to `q.access.home` -/
  homeEq : homeIn q.access.invCtx.run q.access.invCtx.scope q.access.path = some q.access.home
  /-- run resolves to `(q.access.addr, q.access.len)` -/
  runEq :
    runIn width q.access.home.ty q.access.home.addr q.access.runRange =
      some (q.access.addr, q.access.len)
  /-- memory reads `q.bytes` at `q.access.addr` -/
  read : q.access.invCtx.flatState.mem.readBytes q.access.addr q.access.len = q.bytes
  /-- `q.bytes` has length `q.access.len` -/
  blen : q.bytes.length = q.access.len
  /-- writability matches exclusivity -/
  writable : (!q.exclusive || q.access.home.writable) = true

/-- Memory holds bytes read from a run of a place's bytes, at the run's first byte as a word
holds it, and they may be accessed as the place may. -/
private theorem holdsRun {width : Width} {q : HoldsRunQuery width} (inp : HoldsRunIn q) :
    holdsBytes q.access.invCtx.flatState.mem (q.access.addr % 2 ^ width.bits) q.bytes q.exclusive =
      true := by
  have acc := runAccess inp.inv inp.homeEq inp.runEq
  rcases Nat.eq_zero_or_pos q.access.len with hZero | pos
  · have hNil := List.eq_nil_of_length_eq_zero (inp.blen.trans hZero)
    simp [hNil, holdsBytes, Memory.readBytes, Memory.readable, Memory.writable]
  have hFits := acc.fits
  rw [Nat.mod_eq_of_lt (by omega)]
  simp only [holdsBytes, inp.blen, inp.read, beq_self_eq_true, Bool.true_and]
  cases hEx : q.exclusive
  · exact acc.readable
  · exact (acc.writable (by simpa [hEx] using inp.writable)).1

/-- An address and a size that end at most at `2 ^ bits` end there with the address taken
modulo `2 ^ bits`. -/
private theorem mod_add_le {a size n : Nat} (h : a + size ≤ 2 ^ n) : a % 2 ^ n + size ≤ 2 ^ n := by
  rcases Nat.eq_zero_or_pos size with rfl | pos
  · exact Nat.le_of_lt (by simpa using Nat.mod_lt a (Nat.two_pow_pos n))
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact h

/-- Query for computing `argSpan` of a by-reference argument. This is data. -/
private structure ArgSpanQuery (width : Width) where
  /-- path-to-home lookup -/
  homeOf : Path → Option PathHome
  /-- parameter type -/
  ty : Ty
  /-- Core argument value -/
  val : Val
  /-- path extracted from `val` -/
  path : Path
  /-- home of `path` -/
  home : PathHome
  /-- optional slice run -/
  runRange : Option (Nat × Nat)
  /-- starting byte address -/
  addr : Nat
  /-- byte length -/
  len : Nat
  /-- exclusivity flag -/
  exclusive : Bool

/-- Hypotheses establishing `argSpan` for a by-reference argument. This is proof-only evidence. -/
private structure ArgSpanIn {width : Width} (q : ArgSpanQuery width) : Prop where
  /-- path resolves to `q.home` -/
  homeEq : q.homeOf q.path = some q.home
  /-- run resolves to `(q.addr, q.len)` -/
  runEq : runIn width q.home.ty q.home.addr q.runRange = some (q.addr, q.len)
  /-- writability matches exclusivity -/
  writable : (!q.exclusive || q.home.writable) = true
  /-- parameter type is by-reference -/
  isRef : q.ty.isByRef = true
  /-- exclusivity flag matches parameter type -/
  exEq : q.ty.isExclusive = q.exclusive
  /-- Core span extracted from `q.val` -/
  valSpan : Borrow.NoAlias.Span.ofVal q.val = some ⟨q.path, q.runRange⟩

/-- `argSpan` produces the Flat span of a by-reference argument whose path and run resolve. -/
private theorem argSpan_some {width : Width} {q : ArgSpanQuery width} (inp : ArgSpanIn q) :
    argSpan width q.homeOf q.ty q.val = some ⟨q.addr % 2 ^ width.bits, q.len, q.exclusive⟩ := by
  simp only [argSpan, inp.isRef, inp.exEq, inp.valSpan, spanIn, inp.homeEq, inp.runEq, inp.writable,
    ↓reduceIte, Option.bind_some, Option.map_some]

/-- Query for `paramView_holds`. This is data. -/
private structure ParamViewQuery (width : Width) where
  /-- state invariant context -/
  invCtx : InvStateCtx width
  /-- parameter index -/
  index : Nat
  /-- C calling convention flag -/
  cCall : Bool
  /-- parameter class -/
  cls : ParamClass
  /-- parameter type -/
  ty : Ty
  /-- Core argument value -/
  val : Val
  /-- argument words -/
  words : List Nat

/-- A single-word value argument passes itself and satisfies `paramView`. -/
private theorem paramView_word {width : Width} {q : ParamViewQuery width} {size : Nat}
    (clsWord : ParamClassWord width q.ty q.cls size)
    (h : ArgHolds width (homeIn q.invCtx.run q.invCtx.scope) q.cCall q.cls q.ty q.val q.words) :
    ∃ p,
      q.invCtx.state.passArg q.ty q.val = some p ∧
        paramView width q.invCtx.flatState.mem q.cls q.ty p q.words =
          ⟨true, argSpan width (homeIn q.invCtx.run q.invCtx.scope) q.ty q.val⟩ := by
  rw [clsWord.clsEq] at h ⊢
  obtain ⟨bytes, wv⟩ :=
    argHolds_word_view (env := ⟨width, homeIn q.invCtx.run q.invCtx.scope, q.cCall, q.words⟩) h
  dsimp only at wv
  have enc := wv.enc
  have len := wv.len
  rw [wv.wordsEq]
  refine ⟨q.val, by simp [State.passArg, clsWord.byVal], ?_⟩
  have lt := bytesToNat_lt bytes
  rw [len, show (256 : Nat) ^ size = 2 ^ (8 * size) by rw [Nat.pow_mul]] at lt
  have leBits : 8 * size ≤ width.bits := by
    have hSmall := clsWord.small
    have : 8 * width.bytes = width.bits := by
      rcases width.valid with h | h <;> simp [Width.bytes, h]
    omega
  by_cases hc : width.bits = 64 ∧ q.cCall ∧ (q.ty = .scalar .i32 ∨ q.ty = .scalar .u32)
  · have ⟨hBits, _, hTyCases⟩ := hc
    have sz4 : size = 4 := by
      rcases hTyCases with hTy | hTy <;>
        simpa [hTy, Ty.size, Ty.shape, Scalar.bytes, Width.bytes, hBits] using clsWord.sizeEq.symm
    rw [sz4] at lt ⊢
    simp [paramView, enc, hc, word_mod32 hBits (.inl rfl) (by omega), argSpan, clsWord.byVal]
  · simp [paramView, enc, hc, Nat.mod_eq_of_lt lt, argSpan, clsWord.byVal]

/-- A two-word wide scalar argument passes itself and satisfies `paramView`. -/
private theorem paramView_wide {width : Width} {q : ParamViewQuery width} {s : Scalar}
    (clsEq : q.cls = .wide) (clsWide : ParamClassWide width q.ty s)
    (h : ArgHolds width (homeIn q.invCtx.run q.invCtx.scope) q.cCall q.cls q.ty q.val q.words) :
    ∃ p,
      q.invCtx.state.passArg q.ty q.val = some p ∧
        paramView width q.invCtx.flatState.mem q.cls q.ty p q.words =
          ⟨true, argSpan width (homeIn q.invCtx.run q.invCtx.scope) q.ty q.val⟩ := by
  rw [clsEq] at h ⊢
  obtain ⟨bytes, wv⟩ :=
    argHolds_wide_view (env := ⟨width, homeIn q.invCtx.run q.invCtx.scope, q.cCall, q.words⟩) h
  dsimp only at wv
  have enc := wv.enc
  have len := wv.len
  have lt8 := wv.lt8
  rw [wv.wordsEq]
  refine ⟨q.val, by simp [State.passArg, clsWide.byVal], ?_⟩
  have hw32 : width = .w32 := by
    have h32 : width.bits = 32 := by
      rcases width.valid with h | h
      · exact h
      · have : width.bytes = 8 := by simp [Width.bytes, h]
        omega
    cases width
    subst h32
    rfl
  subst hw32
  have ltLo : Layout.bytesToNat (bytes.take 4) < 2 ^ 32 := by
    have := bytesToNat_lt (bytes.take 4)
    have hlen : (bytes.take 4).length = 4 := by simp [len]
    rw [hlen, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] at this
    exact this
  have ltHi : Layout.bytesToNat (bytes.drop 4) < 2 ^ 32 := by
    have := bytesToNat_lt (bytes.drop 4)
    have hlen : (bytes.drop 4).length = 4 := by simp [len]
    rw [hlen, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] at this
    exact this
  have wb4 : Width.w32.bytes = 4 := rfl
  simp [paramView, enc, argSpan, clsWide.byVal, wb4, len, Nat.mod_eq_of_lt ltLo,
    Nat.mod_eq_of_lt ltHi]

/-- Bundled invariant and `ArgHolds` hypotheses for `paramView_ref` and `paramView_slice`. This
is proof-only evidence. -/
private structure ParamViewIn {width : Width} (q : ParamViewQuery width) : Prop where
  /-- state invariant holds -/
  inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState
  /-- argument words hold `q.val` -/
  holds : ArgHolds width (homeIn q.invCtx.run q.invCtx.scope) q.cCall q.cls q.ty q.val q.words

/-- A reference argument passes its target value and satisfies `paramView`. -/
private theorem paramView_ref {width : Width} {q : ParamViewQuery width} {ex : Bool} {target : Ty}
    (inp : ParamViewIn q) (clsRef : ParamClassRef q.ty q.cls ex target) :
    ∃ p,
      q.invCtx.state.passArg q.ty q.val = some p ∧
        paramView width q.invCtx.flatState.mem q.cls q.ty p q.words =
          ⟨true, argSpan width (homeIn q.invCtx.run q.invCtx.scope) q.ty q.val⟩ := by
  have h := inp.holds
  rw [clsRef.clsEq, clsRef.tyEq] at h ⊢
  cases hVal : q.val with
  | ref path =>
    rw [hVal] at h
    obtain ⟨home, rv⟩ :=
      argHolds_ref_view (env := ⟨width, homeIn q.invCtx.run q.invCtx.scope, q.cCall, q.words⟩) h
    dsimp only at rv
    have hh := rv.homeEq
    have hty := rv.tyEq
    have w := rv.writable
    rw [rv.wordsEq]
    obtain ⟨old, bytes, pv⟩ := Inv.pathValue_view (ctx := q.invCtx) inp.inv hh
    have fits := pv.fits
    have get := pv.get
    have enc := pv.enc
    have read := pv.read
    simp only [hty] at fits enc read
    rw [Ty.encodeIn_eq width _ _ clsRef.noRef] at enc
    have blen := (Layout.roundTrip width _ _ _ enc).1
    have hr : runIn width home.ty home.addr none = some (home.addr, target.size width) := by
      simp [runIn, hty]
    have span :=
      argSpan_some (q :=
        ⟨homeIn q.invCtx.run q.invCtx.scope, .ref ex target, .ref path, path, home, none, home.addr,
          target.size width, ex⟩)
        ⟨hh, hr, w, rfl, rfl, rfl⟩
    refine ⟨old, by simp [State.passArg, Ty.isByRef, get], ?_⟩
    simp only [paramView, enc, span, ParamView.mk.injEq, blen, and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    have hReadLen : q.invCtx.flatState.mem.readBytes home.addr (target.size width) = bytes := by
      rw [← blen]
      exact read
    exact
      ⟨holdsRun (q := ⟨⟨q.invCtx, path, home, none, home.addr, target.size width⟩, bytes, ex⟩)
          ⟨inp.inv, hh, hr, hReadLen, blen, w⟩,
        mod_add_le fits⟩
  | _ =>
    rw [hVal] at h
    simp only [ArgHolds] at h

/-- A slice argument passes its element subrange and satisfies `paramView`. -/
private theorem paramView_slice {width : Width} {q : ParamViewQuery width} {ex : Bool} {elem : Ty}
    (inp : ParamViewIn q) (clsSlice : ParamClassSlice q.ty q.cls ex elem) :
    ∃ p,
      q.invCtx.state.passArg q.ty q.val = some p ∧
        paramView width q.invCtx.flatState.mem q.cls q.ty p q.words =
          ⟨true, argSpan width (homeIn q.invCtx.run q.invCtx.scope) q.ty q.val⟩ := by
  have h := inp.holds
  rw [clsSlice.clsEq, clsSlice.tyEq] at h ⊢
  cases hVal : q.val with
  | slice array start len =>
    rw [hVal] at h
    obtain ⟨home, count, sv⟩ :=
      argHolds_slice_view (env := ⟨width, homeIn q.invCtx.run q.invCtx.scope, q.cCall, q.words⟩) h
    dsimp only at sv
    have hh := sv.homeEq
    have hty := sv.tyEq
    have fit := sv.fit
    have w := sv.writable
    have small := sv.small
    rw [sv.wordsEq]
    obtain ⟨old, bytes, pv⟩ := Inv.pathValue_view (ctx := q.invCtx) inp.inv hh
    have fits := pv.fits
    have get := pv.get
    have enc := pv.enc
    have read := pv.read
    simp only [hty, Ty.size, Ty.shape] at fits enc read
    rw [Ty.encodeIn_eq width _ _ (by simpa [Lower.Ty.holdsRef] using clsSlice.noRef)] at enc
    obtain ⟨parts, runOut⟩ := Ty.encode_run (q := ⟨elem, count, start, len, old, bytes⟩) enc fit
    have hOld : old = .agg parts.elems := runOut.oldEq
    have hBytes : bytes = parts.bLeft ++ parts.bMid ++ parts.bRight := runOut.bytesEq
    have hr :
      runIn width home.ty home.addr (some (start, len)) =
        some (home.addr + start * elem.size width, len * elem.size width) := by
      simp [runIn, hty, fit]
    have span :=
      argSpan_some (q :=
        ⟨homeIn q.invCtx.run q.invCtx.scope, .slice ex elem, .slice array start len, array, home,
          some (start, len), home.addr + start * elem.size width, len * elem.size width, ex⟩)
        ⟨hh, hr, w, rfl, rfl, rfl⟩
    refine
      ⟨.agg ((parts.elems.drop start).take len), by simp [State.passArg, Ty.isByRef, get, hOld], ?_⟩
    have hLen : ((parts.elems.drop start).take len).length = len := by
      simp only [List.length_take, List.length_drop, runOut.elemsLen]
      omega
    simp only [paramView, hLen, runOut.encMid, span, ParamView.mk.injEq, runOut.lenMid,
      beq_self_eq_true, Bool.true_and, and_true, Bool.and_eq_true, decide_eq_true_eq]
    have hMul := Nat.mul_le_mul_right (Ty.size width elem) fit
    have hReadPart :=
      readBytes_part (mem := q.invCtx.flatState.mem) (addr := home.addr) (pre := parts.bLeft)
        (part := parts.bMid) (post := parts.bRight) (by simpa only [hBytes] using read)
    rw [runOut.lenLeft, runOut.lenMid] at hReadPart
    exact
      ⟨holdsRun (q :=
          ⟨⟨q.invCtx, array, home, some (start, len), home.addr + start * elem.size width,
              len * elem.size width⟩,
            parts.bMid, ex⟩)
          ⟨inp.inv, hh, hr, hReadPart, runOut.lenMid, w⟩,
        mod_add_le
          (by
            rw [Nat.add_mul] at hMul
            simp only [Ty.size] at hMul ⊢
            omega)⟩
  | _ =>
    rw [hVal] at h
    simp only [ArgHolds] at h

/-- Words that show an argument's value as `ArgHolds` says represent the value the call passes
for it, and the span they pass is the one `argSpan` finds. -/
private theorem paramView_holds {width : Width} {q : ParamViewQuery width}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (classOk : ParamClass.ofTy width q.index q.ty = .ok q.cls)
    (h : ArgHolds width (homeIn q.invCtx.run q.invCtx.scope) q.cCall q.cls q.ty q.val q.words) :
    ∃ p,
      q.invCtx.state.passArg q.ty q.val = some p ∧
        paramView width q.invCtx.flatState.mem q.cls q.ty p q.words =
          ⟨true, argSpan width (homeIn q.invCtx.run q.invCtx.scope) q.ty q.val⟩ := by
  rcases ofTy_class classOk with ⟨hCls, hUnit⟩ | ⟨size, clsWord⟩ | ⟨hCls, s, clsWide⟩ |
    ⟨ex, target, clsRef⟩ | ⟨ex, elem, clsSlice⟩
  · rw [hCls, hUnit] at h ⊢
    obtain ⟨hVal, hWords⟩ := h
    rw [hVal, hWords]
    exact ⟨_, rfl, by simp [paramView, argSpan, Ty.isByRef]⟩
  · exact paramView_word clsWord h
  · exact paramView_wide hCls clsWide h
  · exact paramView_ref ⟨inv, h⟩ clsRef
  · exact paramView_slice ⟨inv, h⟩ clsSlice

/-- Words that show a call's arguments as `ArgsHold` says represent the values the call passes,
with the spans `argSpans` finds. -/
private theorem argsView_holds {width : Width} {invCtx : InvStateCtx width}
    (inv : Inv invCtx.run invCtx.scope invCtx.alloc invCtx.state invCtx.flatState) {cCall : Bool} :
    ∀ (classes : List ParamClass) (tys : List Ty) (vals : List Val) (ws : List Nat) (i : Nat),
      paramClasses width i tys = .ok classes →
        ArgsHold width (homeIn invCtx.run invCtx.scope) cCall classes tys vals ws →
        ∃ passed,
          invCtx.state.passArgs tys vals = some passed ∧
            argsView width invCtx.flatState.mem classes tys passed ws =
              ⟨true, argSpans width (homeIn invCtx.run invCtx.scope) tys vals⟩
  | [], [], [], ws, _, _, h => by
    cases h
    exact ⟨[], rfl, by simp only [argsView, argSpans]⟩
  | c :: cs, t :: ts, v :: vs, ws, i, classes, ⟨here, rest⟩ => by
    obtain ⟨c', cs', pc⟩ := paramClasses_cons_view classes
    obtain ⟨rfl, rfl⟩ := List.cons.inj pc.classesEq
    obtain ⟨p, hp, view⟩ :=
      paramView_holds (q := ⟨invCtx, i, cCall, c, t, v, ws.take c.wordCount⟩) inv pc.headOk here
    obtain ⟨ps, hps, views⟩ :=
      argsView_holds inv cs ts vs (ws.drop c.wordCount) (i + 1) pc.tailOk rest
    exact
      ⟨p :: ps, by simp only [State.passArgs, hp, hps], by
        simp only [argsView, view, views, argSpans, Bool.true_and]⟩
  | [], _ :: _, _, _, _, classes, _ | _ :: _, [], _, _, _, classes, _ => by
    simp [paramClasses, except_bind_ok, pure, Except.pure] at classes
  | [], [], _ :: _, _, _, _, h | _ :: _, _ :: _, [], _, _, _, h => by cases h

/-! ## Exclusive spans lie apart -/

/-- Spans of which every exclusive one shares no byte with another, as a pairwise relation, lie
apart as a call needs. -/
private theorem exclusiveApart_of_pairwise {spans : List Span}
    (h : spans.Pairwise fun s t => (s.exclusive || t.exclusive) = true → s.disjoint t = true) :
    exclusiveApart spans = true := by
  simp only [exclusiveApart, List.all_eq_true, List.mem_range, List.getD_eq_getElem?_getD]
  intro i hi j hj
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
  have p := List.pairwise_iff_getElem.1 h
  by_cases hx : (spans[i].exclusive || spans[j].exclusive) = true
  · rcases Nat.lt_trichotomy i j with lt | rfl | gt
    · simp [p i j hi hj lt hx]
    · simp
    · rw [Span.disjoint_comm]
      simp [p j i hj hi gt (by simpa [Bool.or_comm] using hx)]
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hx
    simp [hx]

/-- The spans `argSpans` finds are those of the borrow checker's spans that have a home. -/
public theorem argSpans_filterMap (width : Width) (homeOf : Path → Option PathHome) :
    ∀ (tys : List Ty) (vals : List Val),
      argSpans width homeOf tys vals =
        (Borrow.NoAlias.argSpans tys vals).filterMap fun p => spanIn width homeOf p.2 p.1
  | ty :: tys, v :: vs => by
    simp only [argSpans, Borrow.NoAlias.argSpans, argSpan, argSpans_filterMap width homeOf tys vs]
    by_cases hb : ty.isByRef
    · cases hs : Borrow.NoAlias.Span.ofVal v with
      | none => simp only [hb, ↓reduceIte, Option.bind_none, Option.toList_none, List.nil_append]
      | some s =>
        simp only [hb, ↓reduceIte, Option.bind_some, List.filterMap_cons]
        cases spanIn width homeOf ty.isExclusive s <;> rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.nil_append]
  | [], [] | [], _ :: _ | _ :: _, [] => by
    simp only [argSpans, Borrow.NoAlias.argSpans, List.filterMap_nil]

/-- Query for proving two argument spans disjoint. This is data. -/
private structure SpanApartQuery (width : Width) where
  /-- state invariant context -/
  invCtx : InvStateCtx width
  /-- first Core span -/
  spanA : Borrow.NoAlias.Span
  /-- second Core span -/
  spanB : Borrow.NoAlias.Span
  /-- exclusivity of the first span -/
  exA : Bool
  /-- exclusivity of the second span -/
  exB : Bool
  /-- resolved Flat span for `spanA` -/
  flatA : Span
  /-- resolved Flat span for `spanB` -/
  flatB : Span

/-- Hypotheses for `spanIn_apart`. This is proof-only evidence. -/
private structure SpanApartIn {width : Width} (q : SpanApartQuery width) : Prop where
  /-- state invariant holds -/
  inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState
  /-- `spanA` maps to `flatA` -/
  mapA : spanIn width (homeIn q.invCtx.run q.invCtx.scope) q.exA q.spanA = some q.flatA
  /-- `spanB` maps to `flatB` -/
  mapB : spanIn width (homeIn q.invCtx.run q.invCtx.scope) q.exB q.spanB = some q.flatB
  /-- borrow-checker non-overlap guarantee -/
  noOverlap : (!(q.exA || q.exB) || !q.spanA.overlaps q.spanB) = true
  /-- at least one span is exclusive -/
  exclusive : (q.exA || q.exB) = true

/-- Context for two resolved runs lying in distinct cells of `cellsOf`. This is data. -/
private structure SpanDiffCellsCtx (width : Width) where
  /-- span disjointness query -/
  query : SpanApartQuery width
  /-- resolved home of the first span -/
  homeA : PathHome
  /-- resolved home of the second span -/
  homeB : PathHome
  /-- starting byte address of the first run -/
  addrA : Nat
  /-- byte length of the first run -/
  lenA : Nat
  /-- starting byte address of the second run -/
  addrB : Nat
  /-- byte length of the second run -/
  lenB : Nat

/-- Hypotheses for `spanIn_apart_diff_cells`. This is proof-only evidence. -/
private structure SpanDiffCellsIn {width : Width} (d : SpanDiffCellsCtx width) : Prop where
  /-- outer disjointness hypotheses -/
  apartIn : SpanApartIn d.query
  /-- first path resolves to `d.homeA` -/
  homeAEq : homeIn d.query.invCtx.run d.query.invCtx.scope d.query.spanA.path = some d.homeA
  /-- second path resolves to `d.homeB` -/
  homeBEq : homeIn d.query.invCtx.run d.query.invCtx.scope d.query.spanB.path = some d.homeB
  /-- first run resolves to `(d.addrA, d.lenA)` -/
  runA : runIn width d.homeA.ty d.homeA.addr d.query.spanA.run = some (d.addrA, d.lenA)
  /-- second run resolves to `(d.addrB, d.lenB)` -/
  runB : runIn width d.homeB.ty d.homeB.addr d.query.spanB.run = some (d.addrB, d.lenB)
  /-- the two paths live in distinct root cells -/
  diffRoot : d.query.spanA.path.root ≠ d.query.spanB.path.root
  /-- first home writability satisfies exclusivity -/
  wrA : (!d.query.exA || d.homeA.writable) = true
  /-- second home writability satisfies exclusivity -/
  wrB : (!d.query.exB || d.homeB.writable) = true
  /-- first run is nonempty -/
  posA : 0 < d.lenA
  /-- second run is nonempty -/
  posB : 0 < d.lenB

/-- Named projection of `homeIn_cell`. This is proof-only evidence. -/
private structure HomeCellView {width : Width} (run : Run width) (scope : Scope) (path : Path)
    (home : PathHome) (cellTy : Ty) (base : Nat) : Prop where
  /-- root variable cell lives in memory at `base` with type `cellTy` -/
  cellAt : cellAt (cellsOf run scope) path.root = some ⟨cellTy, .mem base, home.writable⟩
  /-- path selector navigates from `(cellTy, base)` to `(home.addr, home.ty)` -/
  selAddr : selAddr width cellTy base path.sel = some (home.addr, home.ty)

/-- `homeIn_cell` exposes the root cell type, base address, and `HomeCellView`. -/
private theorem homeIn_cell_view {width : Width} {run : Run width} {scope : Scope} {path : Path}
    {home : PathHome} (h : homeIn run scope path = some home) :
    ∃ cellTy base, HomeCellView run scope path home cellTy base := by
  obtain ⟨cellTy, base, hPair⟩ := homeIn_cell h
  exact ⟨cellTy, base, hPair.1, hPair.2⟩

/-- Two resolved runs in distinct cells of `cellsOf` share no byte when at least one cell is
writable. -/
private theorem spanIn_apart_diff_cells {width : Width} {d : SpanDiffCellsCtx width}
    (inp : SpanDiffCellsIn d) : d.addrA + d.lenA ≤ d.addrB ∨ d.addrB + d.lenB ≤ d.addrA := by
  obtain ⟨tya, basa, viewA⟩ := homeIn_cell_view inp.homeAEq
  obtain ⟨tyb, basb, viewB⟩ := homeIn_cell_view inp.homeBEq
  obtain ⟨_, ia⟩ := cellAt_index viewA.cellAt
  obtain ⟨_, ib⟩ := cellAt_index viewB.cellAt
  have hSelA :=
    selAddr_within width d.query.spanA.path.sel tya basa d.homeA.addr d.homeA.ty viewA.selAddr
  have hSelB :=
    selAddr_within width d.query.spanB.path.sel tyb basb d.homeB.addr d.homeB.ty viewB.selAddr
  have hRunA := runIn_within inp.runA
  have hRunB := runIn_within inp.runB
  have hPosA := inp.posA
  have hPosB := inp.posB
  have wa := inp.wrA
  have wb := inp.wrB
  have ex := inp.apartIn.exclusive
  have hDiff := inp.diffRoot
  have hApart :=
    inp.apartIn.inv.apart
      ((cellsOf d.query.invCtx.run d.query.invCtx.scope).length - 1 - d.query.spanA.path.root)
      ((cellsOf d.query.invCtx.run d.query.invCtx.scope).length - 1 - d.query.spanB.path.root)
      (by omega) ⟨basa, tya.size width, d.homeA.writable⟩ ⟨basb, tyb.size width, d.homeB.writable⟩
      (by
        rw [ia]
        rfl)
      (by
        rw [ib]
        rfl)
      (by
        cases hEA : d.query.exA <;> cases hEB : d.query.exB <;>
          simp only [hEA, hEB, Bool.not_true, Bool.false_or] at wa wb ex ⊢ <;>
          first
          | contradiction
          | ( rw [Bool.or_eq_true]
              exact .inl wa)
          | ( rw [Bool.or_eq_true]
              exact .inr wb))
  simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hApart
  omega

/-- Two spans of a call's arguments, of which one is exclusive and which do not overlap in Core,
share no byte. -/
private theorem spanIn_apart {width : Width} {q : SpanApartQuery width} (inp : SpanApartIn q) :
    q.flatA.disjoint q.flatB = true := by
  obtain ⟨homeA, hA, ha⟩ := Option.bind_eq_some_iff.1 inp.mapA
  obtain ⟨homeB, hB, hb⟩ := Option.bind_eq_some_iff.1 inp.mapB
  split at ha <;> try cases ha
  split at hb <;> try cases hb
  next wa wb =>
    obtain ⟨pairA, ra, hFlatA⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨la, na⟩ := pairA
    obtain ⟨pairB, rb, hFlatB⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨lb, nb⟩ := pairB
    rw [← hFlatA, ← hFlatB]
    have fa : la + na ≤ 2 ^ width.bits :=
      (runAccess (q := ⟨q.invCtx, q.spanA.path, homeA, q.spanA.run, la, na⟩) inp.inv hA ra).fits
    have fb : lb + nb ≤ 2 ^ width.bits :=
      (runAccess (q := ⟨q.invCtx, q.spanB.path, homeB, q.spanB.run, lb, nb⟩) inp.inv hB rb).fits
    have no := inp.noOverlap
    have ex := inp.exclusive
    simp only [ex, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at no
    rcases Nat.eq_zero_or_pos na with rfl | pa
    · simp [Span.disjoint]
    rcases Nat.eq_zero_or_pos nb with rfl | pb
    · simp [Span.disjoint]
    simp only [Span.disjoint, Nat.mod_eq_of_lt (show la < 2 ^ width.bits by omega),
      Nat.mod_eq_of_lt (show lb < 2 ^ width.bits by omega), Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    by_cases same : q.spanA.path.root = q.spanB.path.root
    · obtain ⟨tya, basa, viewA⟩ := homeIn_cell_view hA
      obtain ⟨tyb, basb, viewB⟩ := homeIn_cell_view hB
      have ca := viewA.cellAt
      rw [same, viewB.cellAt] at ca
      obtain ⟨rfl, rfl, -⟩ := by
        simpa only [Option.some.injEq, Cell.mk.injEq, Place.mem.injEq] using ca
      simp only [Borrow.NoAlias.Span.overlaps, same, beq_self_eq_true, Bool.true_and] at no
      have hDisj :=
        SpanAt.apart (locA := ⟨q.spanA, la, na⟩) (locB := ⟨q.spanB, lb, nb⟩)
          ⟨⟨⟨_, _, viewA.selAddr, ra⟩⟩, ⟨⟨_, _, viewB.selAddr, rb⟩⟩, no⟩
      dsimp only at hDisj
      omega
    · have hDisj : la + na ≤ lb ∨ lb + nb ≤ la :=
        spanIn_apart_diff_cells (d := ⟨q, homeA, homeB, la, na, lb, nb⟩)
          ⟨inp, hA, hB, ra, rb, same, wa, wb, pa, pb⟩
      omega

/-- The borrow checker's guarantee at a call, as a pairwise relation of the arguments' spans. -/
private theorem apart_pairwise :
    ∀ {l : List (Borrow.NoAlias.Span × Bool)},
      Borrow.NoAlias.apart l = true →
        l.Pairwise fun p q => (!(p.2 || q.2) || !p.1.overlaps q.1) = true
  | [], _ => .nil
  | (s, e) :: rest, h => by
    simp only [Borrow.NoAlias.apart, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons (fun q hq => h.1 q hq) (apart_pairwise h.2)

/-- Query for locating the cell enclosing a `spanIn` result. This is data. -/
public structure SpanInQuery (width : Width) where
  /-- state invariant context -/
  invCtx : InvStateCtx width
  /-- exclusivity flag -/
  exclusive : Bool
  /-- Core borrow-checker span -/
  coreSpan : Borrow.NoAlias.Span
  /-- resolved Flat span -/
  flatSpan : Span

/-- Proof that a Flat span lies inside a cell of `cellsOf run scope`. This is proof-only
evidence. -/
public structure SpanInCell {width : Width} (run : Run width) (scope : Scope) (cell : Cell)
    (cellSpan span : Span) : Prop where
  /-- the cell belongs to `cellsOf` -/
  mem : cell ∈ cellsOf run scope
  /-- `cellSpan` is the Flat span of `cell` -/
  spanEq : cell.span width = some cellSpan
  /-- `span` starts at or after `cellSpan` -/
  loLe : cellSpan.addr ≤ span.addr
  /-- `span` ends at or before `cellSpan` -/
  hiLe : span.addr + span.len ≤ cellSpan.addr + cellSpan.len

/-- A span `spanIn` finds is exclusive as asked, and lies inside a cell when it has bytes. -/
public theorem spanIn_cell {width : Width} {q : SpanInQuery width}
    (inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState)
    (h :
      spanIn width (homeIn q.invCtx.run q.invCtx.scope) q.exclusive q.coreSpan = some q.flatSpan) :
    q.flatSpan.exclusive = q.exclusive ∧
      (0 < q.flatSpan.len →
        ∃ cell cellSpan, SpanInCell q.invCtx.run q.invCtx.scope cell cellSpan q.flatSpan) := by
  obtain ⟨home, hh, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> try cases h
  obtain ⟨pair, hr, hFlat⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨lo, len⟩ := pair
  have acc := runAccess (q := ⟨q.invCtx, q.coreSpan.path, home, q.coreSpan.run, lo, len⟩) inv hh hr
  obtain ⟨loc, cellIn⟩ := acc.inCell
  rw [← hFlat]
  refine ⟨rfl, fun pos => ⟨_, _, List.mem_of_getElem? cellIn.atIndex, rfl, ?_, ?_⟩⟩
  · have hFits : lo + len ≤ 2 ^ width.bits := acc.fits
    have hPos : 0 < len := pos
    show loc.base ≤ lo % 2 ^ width.bits
    rw [Nat.mod_eq_of_lt (by omega)]
    exact cellIn.loLe
  · have hFits : lo + len ≤ 2 ^ width.bits := acc.fits
    have hPos : 0 < len := pos
    show lo % 2 ^ width.bits + len ≤ loc.base + loc.cellTy.size width
    rw [Nat.mod_eq_of_lt (by omega)]
    exact cellIn.hiLe

/-- A call's arguments' words take as many words as their classes. -/
private theorem argsHold_length {width : Width} {homeOf : Path → Option PathHome} {cCall : Bool} :
    ∀ {classes : List ParamClass} {tys : List Ty} {vals : List Val} {ws : List Nat},
      ArgsHold width homeOf cCall classes tys vals ws → ws.length = (classes.map (·.wordCount)).sum
  | [], [], [], _, h => by
    cases h
    rfl
  | c :: _, _ :: _, _ :: _, ws, ⟨here, rest⟩ => by
    have hHere := argHolds_length (query := ⟨c, _, _, _⟩) here
    have hRest := argsHold_length rest
    simp at hHere hRest ⊢
    omega
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h =>
    by simp [ArgsHold] at h

/-- Invariant on a call's hidden result pointer words, empty when unused or else a single
writable buffer address below `2 ^ bits` disjoint from all cells in scope. Proof-only evidence. -/
@[expose]
public def HiddenWords {width : Width} (run : Run width) (scope : Scope) (mem : Memory)
    (cls : ResultClass) (hw : List Nat) : Prop :=
  match cls with
  | .hidden bytes =>
    ∃ h,
      hw = [h] ∧
        h + bytes ≤ 2 ^ width.bits ∧
        mem.writable h bytes = true ∧
        ∀ c ∈ cellsOf run scope, ∀ s, c.span width = some s → s.disjoint ⟨h, bytes, true⟩ = true
  | _ => hw = []

/-- Query for proving an argument span disjoint from a hidden result buffer. This is data. -/
private structure ArgHiddenQuery (width : Width) where
  /-- state invariant context -/
  invCtx : InvStateCtx width
  /-- parameter types -/
  tys : List Ty
  /-- argument values -/
  vals : List Val
  /-- hidden buffer base address -/
  addr : Nat
  /-- hidden buffer byte length -/
  bytes : Nat
  /-- argument span to check -/
  argSpan : Span

/-- Hypotheses for `argSpan_disjoint_hidden`. This is proof-only evidence. -/
private structure ArgHiddenIn {width : Width} (q : ArgHiddenQuery width) : Prop where
  /-- state invariant holds -/
  inv : Inv q.invCtx.run q.invCtx.scope q.invCtx.alloc q.invCtx.state q.invCtx.flatState
  /-- hidden buffer is disjoint from every cell -/
  apartCells :
    ∀ c ∈ cellsOf q.invCtx.run q.invCtx.scope,
      ∀ s, c.span width = some s → s.disjoint ⟨q.addr, q.bytes, true⟩ = true
  /-- `q.argSpan` is among the argument spans -/
  mem : q.argSpan ∈ argSpans width (homeIn q.invCtx.run q.invCtx.scope) q.tys q.vals

/-- Named projection of `HiddenWords` in the `.hidden bytes` case. This is proof-only evidence. -/
private structure HiddenBufferView {width : Width} (run : Run width) (scope : Scope) (mem : Memory)
    (bytes addr : Nat) (hw : List Nat) : Prop where
  /-- the hidden words list is `[addr]` -/
  wordsEq : hw = [addr]
  /-- the hidden buffer fits in the address space -/
  fits : addr + bytes ≤ 2 ^ width.bits
  /-- the hidden buffer is writable in memory -/
  writable : mem.writable addr bytes = true
  /-- the hidden buffer is disjoint from every cell -/
  apartCells :
    ∀ c ∈ cellsOf run scope, ∀ s, c.span width = some s → s.disjoint ⟨addr, bytes, true⟩ = true

/-- Every argument span lies apart from a hidden result buffer that shares no byte with any cell. -/
private theorem argSpan_disjoint_hidden {width : Width} {q : ArgHiddenQuery width}
    (inp : ArgHiddenIn q) : q.argSpan.disjoint ⟨q.addr, q.bytes, true⟩ = true := by
  have hMem := inp.mem
  rw [argSpans_filterMap] at hMem
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 hMem
  obtain ⟨-, inCell⟩ := spanIn_cell (q := ⟨q.invCtx, p.2, p.1, q.argSpan⟩) inp.inv hp
  rcases Nat.eq_zero_or_pos q.argSpan.len with zero | pos
  · simp [Span.disjoint, zero]
  obtain ⟨c, cs, cellOut⟩ := inCell pos
  have hDisj := inp.apartCells c cellOut.mem cs cellOut.spanEq
  have hLo : cs.addr ≤ q.argSpan.addr := cellOut.loLe
  have hHi : q.argSpan.addr + q.argSpan.len ≤ cs.addr + cs.len := cellOut.hiLe
  simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hDisj ⊢
  omega

/-- Call signature, ABI convention, Core arguments, and lowered argument words for
`callView_holds`. This is data. -/
public structure CallViewArgs where
  /-- whether the call uses the C calling convention -/
  cCall : Bool
  /-- Core call signature -/
  sig : Sig
  /-- ABI convention derived from `sig` -/
  conv : Convention
  /-- evaluated Core argument values -/
  vals : List Val
  /-- lowered parameter argument words -/
  words : List Nat
  /-- lowered hidden result buffer words -/
  hiddenWords : List Nat

/-- Proof obligations for `callView_holds`. This is proof-only evidence. -/
public structure CallViewHoldsReq {width : Width} (c : InvStateCtx width) (call : CallViewArgs) :
    Prop where
  /-- `Convention.ofSig` succeeds with `call.conv` -/
  convOk : Convention.ofSig width call.sig = .ok call.conv
  /-- parameter words represent `call.vals` under `call.conv` -/
  args :
    ArgsHold width (homeIn c.run c.scope) call.cCall call.conv.params call.sig.params call.vals
      call.words
  /-- hidden result words describe the hidden result buffer -/
  hidden : HiddenWords c.run c.scope c.flatState.mem call.conv.result call.hiddenWords
  /-- borrow checker confirms argument spans are apart -/
  sound : Borrow.NoAlias.apart (Borrow.NoAlias.argSpans call.sig.params call.vals) = true

/-- Words that show a call's arguments as `ArgsHold` says, after the words of a hidden result
pointer, are a call's input that represents the values the call passes, when the borrow checker's
guarantee holds at the call. -/
public theorem callView_holds {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) {call : CallViewArgs}
    (req : CallViewHoldsReq c call) :
    ∃ passed,
      c.state.passArgs call.sig.params call.vals = some passed ∧
        callView width call.sig call.conv passed (call.hiddenWords ++ call.words) c.flatState.mem =
          ⟨true,
            argSpans width (homeIn c.run c.scope) call.sig.params call.vals ++
              (hiddenSpan call.conv (call.hiddenWords ++ call.words)).toList⟩ := by
  obtain ⟨paramsOk, -⟩ := ofSig_parts req.convOk
  obtain ⟨passed, hp, view⟩ :=
    argsView_holds (invCtx := c) inv call.conv.params call.sig.params call.vals call.words 0
      paramsOk req.args
  have len := argsHold_length req.args
  have pairs :
    (argSpans width (homeIn c.run c.scope) call.sig.params call.vals).Pairwise fun s t =>
      (s.exclusive || t.exclusive) = true → s.disjoint t = true := by
    rw [argSpans_filterMap]
    refine (apart_pairwise req.sound).filterMap _ fun p q no S hS T hT ex => ?_
    have eS : S.exclusive = p.2 := (spanIn_cell (q := ⟨c, p.2, p.1, S⟩) inv hS).1
    have eT : T.exclusive = q.2 := (spanIn_cell (q := ⟨c, q.2, q.1, T⟩) inv hT).1
    exact
      spanIn_apart (q := ⟨c, p.1, q.1, p.2, q.2, S, T⟩)
        ⟨inv, hS, hT, no, by simpa [eS, eT] using ex⟩
  refine ⟨passed, hp, ?_⟩
  simp only [callView, CallView.mk.injEq]
  have hidden := req.hidden
  unfold HiddenWords at hidden
  cases hRes : call.conv.result with
  | hidden bytes =>
    rw [hRes] at hidden
    obtain ⟨h, hBuf⟩ := hidden
    have bv : HiddenBufferView c.run c.scope c.flatState.mem bytes h call.hiddenWords := by
      constructor <;> grind
    rw [bv.wordsEq]
    simp only [paramWords, hiddenSpan, hRes, List.singleton_append, List.drop_succ_cons,
      List.drop_zero, view, Option.toList_some, bv.writable, List.length_cons, Convention.argWords,
      len, Bool.and_true, beq_iff_eq, Bool.and_eq_true] at len ⊢
    refine
      ⟨⟨⟨by omega, trivial, by simpa using bv.fits⟩,
          exclusiveApart_of_pairwise
            (List.pairwise_append.2 ⟨pairs, by simp, fun S hS T hT _ => ?_⟩)⟩,
        trivial⟩
    simp only [List.mem_singleton] at hT
    subst hT
    exact
      argSpan_disjoint_hidden (q := ⟨c, call.sig.params, call.vals, h, bytes, S⟩)
        ⟨inv, bv.apartCells, hS⟩
  | _ =>
    rw [hRes] at hidden
    rw [hidden]
    simp [paramWords, hiddenSpan, hRes, view, Convention.argWords, len,
      exclusiveApart_of_pairwise pairs]

/-! ## Writing the final values back -/

/-- Memory `mem` with the bytes of memory `M` over every exclusive span, the later last. -/
@[expose]
public def copyBack (M : Memory) (spans : List Span) (mem : Memory) : Memory :=
  spans.foldl (fun m s => if s.exclusive then m.writeBytes s.addr (M.readBytes s.addr s.len) else m)
    mem

/-- Copying bytes back keeps the regions, gives `M`'s bytes over the exclusive spans and keeps
every other byte. -/
public theorem copyBack_bytes (M : Memory) :
    ∀ (spans : List Span) (mem : Memory),
      (copyBack M spans mem).regions = mem.regions ∧
        ∀ a,
          (copyBack M spans mem).bytes a =
            if ∃ s ∈ spans, s.exclusive = true ∧ s.contains a = true then M.bytes a else mem.bytes a
  | [], mem => by simp [copyBack]
  | s :: rest, mem => by
    obtain ⟨regions, bytes⟩ :=
      copyBack_bytes M rest
        (if s.exclusive then mem.writeBytes s.addr (M.readBytes s.addr s.len) else mem)
    refine
      ⟨by
        rw [copyBack, List.foldl_cons, ← copyBack, regions]
        split <;> rfl, fun a => ?_⟩
    rw [copyBack, List.foldl_cons, ← copyBack, bytes]
    by_cases inRest : ∃ t ∈ rest, t.exclusive = true ∧ t.contains a = true
    · simp [inRest]
    by_cases ex : s.exclusive <;>
      simp only [inRest, ex, ↓reduceIte, List.mem_cons, exists_eq_or_imp, or_false, true_and,
        Bool.false_eq_true, false_and]
    simp only [Memory.writeBytes, Memory.readBytes, Span.contains, Bool.and_eq_true,
      decide_eq_true_eq, List.length_map, List.length_range]
    split
    · next h =>
        simp [List.getD_eq_getElem?_getD, List.getElem?_range (show a - s.addr < s.len by omega),
          Nat.add_sub_cancel' h.1]
    · simp

/-- Bytes that end below `2 ^ bits` are written at their address taken modulo `2 ^ bits`. -/
private theorem writeBytes_mod {mem : Memory} {addr n bits : Nat} {bytes : List UInt8}
    (len : bytes.length = n) (fits : addr + n ≤ 2 ^ bits) :
    mem.writeBytes (addr % 2 ^ bits) bytes = mem.writeBytes addr bytes := by
  rcases Nat.eq_zero_or_pos n with zero | pos
  · simp [List.eq_nil_of_length_eq_zero (len.trans zero), writeBytes_nil]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- The parameters' types allow the call and the words show the arguments, for some classes.
Proof-only evidence. -/
public inductive ArgsOk (width : Width) (homeOf : Path → Option PathHome) (cCall : Bool)
    (tys : List Ty) (vals : List Val) : Prop where
  /-- parameter classes from `paramClasses` and words satisfying `ArgsHold` -/
  |
  mk {classes : List ParamClass} {ws : List Nat} {i : Nat}
    (classesOk : paramClasses width i tys = .ok classes)
    (holds : ArgsHold width homeOf cCall classes tys vals ws) : ArgsOk width homeOf cCall tys vals

/-- Query for one step of `copyBack` writing a span's bytes into memory. This is data. -/
private structure CopyBackWriteQuery (width : Width) where
  /-- run access query locating the span -/
  access : RunAccessQuery width
  /-- callee memory providing the updated bytes -/
  calleeMem : Memory
  /-- bytes read from callee memory -/
  bytes : List UInt8
  /-- remaining spans to copy back -/
  spans : List Span

/-- Hypotheses for `copyBack_write`. This is proof-only evidence. -/
private structure CopyBackWriteIn {width : Width} (q : CopyBackWriteQuery width) : Prop where
  /-- state invariant holds -/
  inv :
    Inv q.access.invCtx.run q.access.invCtx.scope q.access.invCtx.alloc q.access.invCtx.state
      q.access.invCtx.flatState
  /-- path resolves to `q.access.home` -/
  homeEq : homeIn q.access.invCtx.run q.access.invCtx.scope q.access.path = some q.access.home
  /-- run resolves to `(q.access.addr, q.access.len)` -/
  runEq :
    runIn width q.access.home.ty q.access.home.addr q.access.runRange =
      some (q.access.addr, q.access.len)
  /-- byte length matches the run length -/
  blen : q.bytes.length = q.access.len
  /-- callee memory holds `q.bytes` at the wrapped address -/
  readCallee : q.calleeMem.readBytes (q.access.addr % 2 ^ width.bits) q.bytes.length = q.bytes

/-- Folding one exclusive span into `copyBack` writes its bytes directly at the unwrapped address. -/
private theorem copyBack_write {width : Width} {q : CopyBackWriteQuery width}
    (inp : CopyBackWriteIn q) :
    copyBack q.calleeMem (⟨q.access.addr % 2 ^ width.bits, q.access.len, true⟩ :: q.spans)
        q.access.invCtx.flatState.mem =
      copyBack q.calleeMem q.spans
        (q.access.invCtx.flatState.mem.writeBytes q.access.addr q.bytes) := by
  rw [copyBack, List.foldl_cons, ← copyBack]
  dsimp only
  have hFits := (runAccess inp.inv inp.homeEq inp.runEq).fits
  rw [ite_eq_left rfl, ← inp.blen, inp.readCallee, writeBytes_mod inp.blen hFits]

/-- Context shared across recursive steps of `writeBack_inv`. This is data. -/
public structure WriteBackCtx (width : Width) where
  /-- run parameters -/
  run : Run width
  /-- lowering scope -/
  scope : Scope
  /-- allocator -/
  alloc : Alloc
  /-- callee memory after the call -/
  calleeMem : Memory
  /-- C calling convention flag -/
  cCall : Bool
  /-- trailing spans after the argument spans -/
  extra : List Span

/-- Step data for writing back one exclusive reference parameter. This is data. -/
private structure WriteBackRefStep (width : Width) where
  /-- shared write-back context -/
  writeCtx : WriteBackCtx width
  /-- target type of the reference -/
  target : Ty
  /-- referenced Core path -/
  path : Path
  /-- resolved home of `path` -/
  home : PathHome
  /-- final value returned for this parameter -/
  finalVal : Val
  /-- encoded bytes of `finalVal` -/
  bytes : List UInt8
  /-- Core state before writing this parameter -/
  st : State
  /-- Core state after writing this parameter -/
  stNext : State
  /-- Flat state before writing this parameter -/
  fst : Flat.State width.bits
  /-- remaining spans -/
  spans : List Span

/-- Hypotheses for a single exclusive reference write-back step. This is proof-only evidence. -/
private structure WriteBackRefIn {width : Width} (step : WriteBackRefStep width) : Prop where
  /-- state invariant before writing -/
  inv : Inv step.writeCtx.run step.writeCtx.scope step.writeCtx.alloc step.st step.fst
  /-- path resolves to `step.home` -/
  homeEq : homeIn step.writeCtx.run step.writeCtx.scope step.path = some step.home
  /-- home type matches `step.target` -/
  homeTy : step.home.ty = step.target
  /-- home is writable -/
  writable : step.home.writable = true
  /-- target type holds no reference -/
  noRef : Lower.Ty.holdsRef step.target = false
  /-- final value encodes to `step.bytes` -/
  encFinal : step.target.encode width step.finalVal = some step.bytes
  /-- callee memory holds `step.bytes` at the wrapped address -/
  readCallee :
    step.writeCtx.calleeMem.readBytes (step.home.addr % 2 ^ width.bits) step.bytes.length =
      step.bytes
  /-- Core wrote `step.finalVal` to `step.path` -/
  setPath : step.st.set step.path step.finalVal = some step.stNext

/-- Writing one exclusive reference final value advances `Inv` and consumes its span in
`copyBack`. -/
private theorem writeBack_ref_step {width : Width} {step : WriteBackRefStep width}
    (inp : WriteBackRefIn step) :
    Inv step.writeCtx.run step.writeCtx.scope step.writeCtx.alloc step.stNext
        { step.fst with mem := step.fst.mem.writeBytes step.home.addr step.bytes } ∧
      copyBack step.writeCtx.calleeMem
          (⟨step.home.addr % 2 ^ width.bits, step.target.size width, true⟩ :: step.spans)
          step.fst.mem =
        copyBack step.writeCtx.calleeMem step.spans
          (step.fst.mem.writeBytes step.home.addr step.bytes) := by
  have hHomeTy := inp.homeTy
  have hNoRef := inp.noRef
  have hEncF := inp.encFinal
  have hHomeEq := inp.homeEq
  have hWr := inp.writable
  cases hHome : step.home with
  | mk addr hty_f wr =>
    rw [hHome] at hHomeTy hHomeEq hWr
    dsimp only at hHomeTy hWr ⊢
    subst hWr
    subst hHomeTy
    obtain ⟨old, oldBytes, pv⟩ :=
      Inv.pathValue_view (ctx :=
        ⟨step.writeCtx.run, step.writeCtx.scope, step.writeCtx.alloc, step.st, step.fst⟩) inp.inv
        hHomeEq
    have get := pv.get
    have oldEnc := pv.enc
    simp only [Ty.encodeIn_eq width _ _ hNoRef] at oldEnc
    have lenNew := (Layout.roundTrip width _ _ _ hEncF).1
    have lenOld := (Layout.roundTrip width _ _ _ oldEnc).1
    obtain ⟨st₂, set₂, inv₂⟩ :=
      inp.inv.writePath (w := ⟨addr, old, step.finalVal, [], oldBytes, step.bytes, []⟩)
        ⟨hHomeEq, hNoRef, get, by simpa only [List.nil_append, List.append_nil] using oldEnc, by
          simpa only [List.nil_append, List.append_nil] using hEncF, by
          dsimp only
          omega⟩
    rw [inp.setPath] at set₂
    cases set₂
    have hr : runIn width step.target addr none = some (addr, step.target.size width) := by
      simp [runIn]
    have hReadC :
      step.writeCtx.calleeMem.readBytes (addr % 2 ^ width.bits) step.bytes.length = step.bytes := by
      simpa [hHome] using inp.readCallee
    have hCopy :=
      copyBack_write (q :=
        ⟨⟨⟨step.writeCtx.run, step.writeCtx.scope, step.writeCtx.alloc, step.st, step.fst⟩,
            step.path, ⟨addr, step.target, true⟩, none, addr, step.target.size width⟩,
          step.writeCtx.calleeMem, step.bytes, step.spans⟩)
        ⟨inp.inv, hHomeEq, hr, lenNew, hReadC⟩
    exact ⟨by simpa only [List.length_nil, Nat.add_zero] using inv₂, hCopy⟩

/-- Step data for writing back one exclusive slice parameter. This is data. -/
private structure WriteBackSliceStep (width : Width) where
  /-- shared write-back context -/
  writeCtx : WriteBackCtx width
  /-- slice element type -/
  elem : Ty
  /-- array element count -/
  count : Nat
  /-- slice start index -/
  start : Nat
  /-- slice element length -/
  len : Nat
  /-- backing array path -/
  array : Path
  /-- resolved home of `array` -/
  home : PathHome
  /-- new slice elements -/
  newElems : List Val
  /-- encoded bytes of `newElems` -/
  bytes : List UInt8
  /-- Core state before writing this parameter -/
  st : State
  /-- Core state after writing this parameter -/
  stNext : State
  /-- Flat state before writing this parameter -/
  fst : Flat.State width.bits
  /-- remaining spans -/
  spans : List Span

/-- Hypotheses for a single exclusive slice write-back step. This is proof-only evidence. -/
private structure WriteBackSliceIn {width : Width} (step : WriteBackSliceStep width) : Prop where
  /-- state invariant before writing -/
  inv : Inv step.writeCtx.run step.writeCtx.scope step.writeCtx.alloc step.st step.fst
  /-- array path resolves to `step.home` -/
  homeEq : homeIn step.writeCtx.run step.writeCtx.scope step.array = some step.home
  /-- home type is an array of `step.count` elements -/
  homeTy : step.home.ty = .arr step.elem step.count
  /-- slice fits inside the array -/
  fit : step.start + step.len ≤ step.count
  /-- home is writable -/
  writable : step.home.writable = true
  /-- element type holds no reference -/
  noRef : Lower.Ty.holdsRef step.elem = false
  /-- new elements encode to `step.bytes` -/
  encFinal :
    Ty.encode width (.arr step.elem step.newElems.length) (.agg step.newElems) = some step.bytes
  /-- callee memory holds `step.bytes` at the wrapped slice address -/
  readCallee :
    step.writeCtx.calleeMem.readBytes
        ((step.home.addr + step.start * step.elem.size width) % 2 ^ width.bits) step.bytes.length =
      step.bytes
  /-- Core wrote the slice back to `step.array` -/
  writeSlice :
    step.st.writeArg (Val.slice step.array step.start step.len) (.agg step.newElems) =
      some step.stNext

/-- Writing one exclusive slice final value advances `Inv` and consumes its span in `copyBack`. -/
private theorem writeBack_slice_step {width : Width} {step : WriteBackSliceStep width}
    (inp : WriteBackSliceIn step) :
    Inv step.writeCtx.run step.writeCtx.scope step.writeCtx.alloc step.stNext
        { step.fst with
          mem :=
            step.fst.mem.writeBytes (step.home.addr + step.start * step.elem.size width)
              step.bytes } ∧
      copyBack step.writeCtx.calleeMem
          (⟨(step.home.addr + step.start * step.elem.size width) % 2 ^ width.bits,
              step.len * step.elem.size width, true⟩ ::
            step.spans)
          step.fst.mem =
        copyBack step.writeCtx.calleeMem step.spans
          (step.fst.mem.writeBytes (step.home.addr + step.start * step.elem.size width)
            step.bytes) := by
  have hHomeTy := inp.homeTy
  have hHomeEq := inp.homeEq
  have hWr := inp.writable
  cases hHome : step.home with
  | mk addr hty_f wr =>
    rw [hHome] at hHomeTy hHomeEq hWr
    dsimp only at hHomeTy hWr ⊢
    subst hWr
    subst hHomeTy
    obtain ⟨old, oldBytes, pv⟩ :=
      Inv.pathValue_view (ctx :=
        ⟨step.writeCtx.run, step.writeCtx.scope, step.writeCtx.alloc, step.st, step.fst⟩) inp.inv
        hHomeEq
    have get := pv.get
    have oldEnc := pv.enc
    have noRefArr : Lower.Ty.holdsRef (.arr step.elem step.count) = false := by
      simpa [Lower.Ty.holdsRef] using inp.noRef
    simp only [Ty.encodeIn_eq width _ _ noRefArr] at oldEnc
    obtain ⟨parts, runOut⟩ :=
      Ty.encode_run (q := ⟨step.elem, step.count, step.start, step.len, old, oldBytes⟩) oldEnc
        inp.fit
    have hLenLeft : parts.bLeft.length = step.start * step.elem.size width := runOut.lenLeft
    have hLenMid : parts.bMid.length = step.len * step.elem.size width := runOut.lenMid
    rw [show old = .agg parts.elems from runOut.oldEq] at get oldEnc
    rw [show oldBytes = parts.bLeft ++ parts.bMid ++ parts.bRight from runOut.bytesEq] at oldEnc
    have set := inp.writeSlice
    simp only [State.writeArg, get] at set
    split at set <;> try cases set
    next
      newLen =>
      have lenNew : step.bytes.length = step.len * step.elem.size width := by
        simpa [Ty.size, Ty.shape, newLen] using (Layout.roundTrip width _ _ _ inp.encFinal).1
      obtain ⟨st₂, set₂, inv₂⟩ :=
        inp.inv.writePath (w :=
          ⟨addr, .agg parts.elems, _, parts.bLeft, parts.bMid, step.bytes, parts.bRight⟩)
          ⟨hHomeEq, noRefArr, get, oldEnc,
            runOut.replace step.newElems step.bytes newLen inp.encFinal,
            show step.bytes.length = parts.bMid.length by omega⟩
      rw [set] at set₂
      cases set₂
      have hr :
        runIn width (.arr step.elem step.count) addr (some (step.start, step.len)) =
          some (addr + step.start * step.elem.size width, step.len * step.elem.size width) := by
        simp [runIn, inp.fit]
      have hReadC :
        step.writeCtx.calleeMem.readBytes
            ((addr + step.start * step.elem.size width) % 2 ^ width.bits) step.bytes.length =
          step.bytes := by
        simpa [hHome] using inp.readCallee
      have hCopy :=
        copyBack_write (q :=
          ⟨⟨⟨step.writeCtx.run, step.writeCtx.scope, step.writeCtx.alloc, step.st, step.fst⟩,
              step.array, ⟨addr, .arr step.elem step.count, true⟩, some (step.start, step.len),
              addr + step.start * step.elem.size width, step.len * step.elem.size width⟩,
            step.writeCtx.calleeMem, step.bytes, step.spans⟩)
          ⟨inp.inv, hHomeEq, hr, lenNew, hReadC⟩
      rw [hLenLeft] at inv₂
      exact ⟨inv₂, hCopy⟩

/-- Context for one head-step of `writeBack_inv` on a reference or slice parameter. This is data. -/
private structure WriteBackHeadCtx (width : Width) where
  /-- write-back context -/
  writeCtx : WriteBackCtx width
  /-- head parameter type -/
  ty : Ty
  /-- remaining parameter types -/
  tys : List Ty
  /-- head argument value -/
  val : Val
  /-- remaining argument values -/
  vals : List Val
  /-- final values list -/
  finals : List Val
  /-- state before write-back -/
  st : State
  /-- state after write-back -/
  stAfter : State
  /-- Flat state before copy-back -/
  fst : Flat.State width.bits
  /-- head parameter class -/
  cls : ParamClass
  /-- head argument words -/
  headWords : List Nat

/-- Hypotheses for a head-step of `writeBack_inv`. This is proof-only evidence. -/
private structure WriteBackHeadIn {width : Width} (h : WriteBackHeadCtx width) : Prop where
  /-- state invariant before write-back -/
  inv : Inv h.writeCtx.run h.writeCtx.scope h.writeCtx.alloc h.st h.fst
  /-- head argument holds -/
  here :
    ArgHolds width (homeIn h.writeCtx.run h.writeCtx.scope) h.writeCtx.cCall h.cls h.ty h.val
      h.headWords
  /-- remaining arguments hold -/
  restOk : ArgsOk width (homeIn h.writeCtx.run h.writeCtx.scope) h.writeCtx.cCall h.tys h.vals
  /-- `finalsRepresent` holds for `h.ty :: h.tys` -/
  reps :
    finalsRepresent width h.writeCtx.calleeMem (h.ty :: h.tys)
        (argSpans width (homeIn h.writeCtx.run h.writeCtx.scope) (h.ty :: h.tys)
            (h.val :: h.vals) ++
          h.writeCtx.extra)
        h.finals =
      true
  /-- `State.writeBack` succeeds -/
  back : h.st.writeBack (h.ty :: h.tys) (h.val :: h.vals) h.finals = some h.stAfter
  /-- induction hypothesis on the tail `(h.tys, h.vals)` -/
  tailStep :
    ∀ {finals' : List Val} {st₁ : State} {F₁ : Flat.State width.bits},
      Inv h.writeCtx.run h.writeCtx.scope h.writeCtx.alloc st₁ F₁ →
        ArgsOk width (homeIn h.writeCtx.run h.writeCtx.scope) h.writeCtx.cCall h.tys h.vals →
        finalsRepresent width h.writeCtx.calleeMem h.tys
            (argSpans width (homeIn h.writeCtx.run h.writeCtx.scope) h.tys h.vals ++
              h.writeCtx.extra)
            finals' =
          true →
        st₁.writeBack h.tys h.vals finals' = some h.stAfter →
        Inv h.writeCtx.run h.writeCtx.scope h.writeCtx.alloc h.stAfter
          { F₁ with
            mem :=
              copyBack h.writeCtx.calleeMem
                (argSpans width (homeIn h.writeCtx.run h.writeCtx.scope) h.tys h.vals) F₁.mem }

/-- Reference-parameter head step for `writeBack_inv`. -/
private theorem writeBack_inv_ref {width : Width} {h : WriteBackHeadCtx width} {ex : Bool}
    {target : Ty} (inp : WriteBackHeadIn h) (clsRef : ParamClassRef h.ty h.cls ex target) :
    Inv h.writeCtx.run h.writeCtx.scope h.writeCtx.alloc h.stAfter
      { h.fst with
        mem :=
          copyBack h.writeCtx.calleeMem
            (argSpans width (homeIn h.writeCtx.run h.writeCtx.scope) (h.ty :: h.tys)
              (h.val :: h.vals))
            h.fst.mem } := by
  have here := inp.here
  have reps := inp.reps
  have back := inp.back
  rw [clsRef.clsEq, clsRef.tyEq] at here
  rw [clsRef.tyEq] at reps back ⊢
  cases hVal : h.val with
  | ref path =>
    rw [hVal] at here reps back
    obtain ⟨home, rv⟩ :=
      argHolds_ref_view (env :=
        ⟨width, homeIn h.writeCtx.run h.writeCtx.scope, h.writeCtx.cCall, h.headWords⟩) here
    have hh := rv.homeEq
    have hty := rv.tyEq
    have w := rv.writable
    have hr : runIn width home.ty home.addr none = some (home.addr, target.size width) := by
      simp [runIn, hty]
    have span :=
      argSpan_some (q :=
        ⟨homeIn h.writeCtx.run h.writeCtx.scope, .ref ex target, .ref path, path, home, none,
          home.addr, target.size width, ex⟩)
        ⟨hh, hr, w, rfl, rfl, rfl⟩
    dsimp only at span
    simp only [argSpans, span, Option.toList_some, List.cons_append, List.nil_append,
      finalsRepresent, State.writeBack, Ty.isExclusive] at reps back ⊢
    cases ex
    · simpa only [copyBack, List.foldl_cons, Bool.false_eq_true, ↓reduceIte] using
        inp.tailStep inp.inv inp.restOk reps back
    simp only [Bool.not_true, Bool.false_or] at w
    cases hFin : h.finals with
    | nil =>
      rw [hFin] at reps
      simp at reps
    | cons final finals' =>
      rw [hFin] at reps back
      simp only [↓reduceIte, Bool.and_eq_true] at reps back ⊢
      obtain ⟨enc, reps⟩ := reps
      split at enc <;> try cases enc
      next bytes encF =>
        simp only [beq_iff_eq] at enc
        split at back <;> try cases back
        next st₁ set =>
          simp only [State.writeArg] at set
          obtain ⟨inv₂, hCopy⟩ :=
            writeBack_ref_step (step :=
              ⟨h.writeCtx, target, path, home, final, bytes, h.st, st₁, h.fst,
                argSpans width (homeIn h.writeCtx.run h.writeCtx.scope) h.tys h.vals⟩)
              ⟨inp.inv, hh, hty, w, clsRef.noRef, encF, enc, set⟩
          rw [hCopy]
          exact inp.tailStep inv₂ inp.restOk reps back
  | _ =>
    rw [hVal] at here
    simp only [ArgHolds] at here

/-- Slice-parameter head step for `writeBack_inv`. -/
private theorem writeBack_inv_slice {width : Width} {h : WriteBackHeadCtx width} {ex : Bool}
    {elem : Ty} (inp : WriteBackHeadIn h) (clsSlice : ParamClassSlice h.ty h.cls ex elem) :
    Inv h.writeCtx.run h.writeCtx.scope h.writeCtx.alloc h.stAfter
      { h.fst with
        mem :=
          copyBack h.writeCtx.calleeMem
            (argSpans width (homeIn h.writeCtx.run h.writeCtx.scope) (h.ty :: h.tys)
              (h.val :: h.vals))
            h.fst.mem } := by
  have here := inp.here
  have reps := inp.reps
  have back := inp.back
  rw [clsSlice.clsEq, clsSlice.tyEq] at here
  rw [clsSlice.tyEq] at reps back ⊢
  cases hVal : h.val with
  | slice array start len =>
    rw [hVal] at here reps back
    obtain ⟨home, count, sv⟩ :=
      argHolds_slice_view (env :=
        ⟨width, homeIn h.writeCtx.run h.writeCtx.scope, h.writeCtx.cCall, h.headWords⟩) here
    have hh := sv.homeEq
    have hty := sv.tyEq
    have fit := sv.fit
    have w := sv.writable
    have hr :
      runIn width home.ty home.addr (some (start, len)) =
        some (home.addr + start * elem.size width, len * elem.size width) := by
      simp [runIn, hty, fit]
    have span :=
      argSpan_some (q :=
        ⟨homeIn h.writeCtx.run h.writeCtx.scope, .slice ex elem, .slice array start len, array,
          home, some (start, len), home.addr + start * elem.size width, len * elem.size width, ex⟩)
        ⟨hh, hr, w, rfl, rfl, rfl⟩
    dsimp only at span
    simp only [argSpans, span, Option.toList_some, List.cons_append, List.nil_append,
      finalsRepresent, State.writeBack, Ty.isExclusive] at reps back ⊢
    cases ex
    · simpa only [copyBack, List.foldl_cons, Bool.false_eq_true, ↓reduceIte] using
        inp.tailStep inp.inv inp.restOk reps back
    simp only [Bool.not_true, Bool.false_or] at w
    cases hFin : h.finals with
    | nil =>
      rw [hFin] at reps
      simp at reps
    | cons final finals' =>
      rw [hFin] at reps back
      cases final <;> simp only [↓reduceIte, Bool.and_eq_true, Bool.false_eq_true] at reps back ⊢
      rename_i new
      obtain ⟨enc, reps⟩ := reps
      split at enc <;> try cases enc
      next bytes encF =>
        simp only [beq_iff_eq] at enc
        split at back <;> try cases back
        next st₁
          set =>
          obtain ⟨inv₂, hCopy⟩ :=
            writeBack_slice_step (step :=
              ⟨h.writeCtx, elem, count, start, len, array, home, new, bytes, h.st, st₁, h.fst,
                argSpans width (homeIn h.writeCtx.run h.writeCtx.scope) h.tys h.vals⟩)
              ⟨inp.inv, hh, hty, fit, w, clsSlice.noRef, encF, enc, set⟩
          rw [hCopy]
          exact inp.tailStep inv₂ inp.restOk reps back
  | _ =>
    rw [hVal] at here
    simp only [ArgHolds] at here

/-- Writing the final values of a call's exclusive references and slices back to their places
keeps `Inv`, with memory that holds the bytes of the callee's memory over their spans. -/
public theorem writeBack_inv {width : Width} {ctx : WriteBackCtx width} :
    ∀ (tys : List Ty) (vals finals : List Val) {st st' : State} {F : Flat.State width.bits},
      Inv ctx.run ctx.scope ctx.alloc st F →
        ArgsOk width (homeIn ctx.run ctx.scope) ctx.cCall tys vals →
        finalsRepresent width ctx.calleeMem tys
            (argSpans width (homeIn ctx.run ctx.scope) tys vals ++ ctx.extra) finals =
          true →
        st.writeBack tys vals finals = some st' →
        Inv ctx.run ctx.scope ctx.alloc st'
          { F with
            mem :=
              copyBack ctx.calleeMem (argSpans width (homeIn ctx.run ctx.scope) tys vals) F.mem }
  | [], [], finals, st, st', F, inv, _, _, back => by
    cases finals with
    | nil =>
      simp only [State.writeBack, Option.some.injEq] at back
      subst back
      simpa only [argSpans, copyBack, List.foldl_nil] using inv
    | cons _ _ => simp only [State.writeBack, reduceCtorEq] at back
  | ty :: tys, v :: vs, finals, st, st', F, inv, .mk (ws := ws) classesEq holds, reps, back => by
    obtain ⟨c, cs, pc⟩ := paramClasses_cons_view classesEq
    have hClsCons := pc.classesEq
    have classOk := pc.headOk
    have csOk := pc.tailOk
    subst hClsCons
    obtain ⟨here, rest⟩ := holds
    have restOk : ArgsOk width (homeIn ctx.run ctx.scope) ctx.cCall tys vs := .mk csOk rest
    by_cases byRef : ty.isByRef = false
    · have exF : ty.isExclusive = false := by
        cases ty <;>
          first
          | rfl
          | cases byRef
      have repsTail :
        ∀ sp,
          finalsRepresent width ctx.calleeMem (ty :: tys) sp finals =
            finalsRepresent width ctx.calleeMem tys sp finals := by
        intro sp
        cases ty <;>
          first
          | rfl
          | cases byRef
      simp only [State.writeBack, exF, Bool.false_eq_true, ↓reduceIte, argSpans, argSpan, byRef,
        Option.toList_none, List.nil_append, repsTail] at reps back ⊢
      exact writeBack_inv tys vs finals inv restOk reps back
    have headIn :
      WriteBackHeadIn ⟨ctx, ty, tys, v, vs, finals, st, st', F, c, ws.take c.wordCount⟩ :=
      ⟨inv, here, restOk, reps, back, fun {finals' st₁ F₁} => writeBack_inv tys vs finals'⟩
    rcases ofTy_class classOk with ⟨-, rfl⟩ | ⟨_, clsWord⟩ | ⟨rfl, _, clsWide⟩ |
      ⟨ex, target, clsRef⟩ | ⟨ex, elem, clsSlice⟩
    · exact absurd rfl byRef
    · exact absurd clsWord.byVal byRef
    · exact absurd clsWide.byVal byRef
    · exact writeBack_inv_ref headIn clsRef
    · exact writeBack_inv_slice headIn clsSlice
  | [], _ :: _, _, _, _, _, _, _, _, back | _ :: _, [], _, _, _, _, _, _, _, back => by
    simp [State.writeBack] at back

end Millipede.Lower.Sim
