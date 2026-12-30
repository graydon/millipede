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

/-- A cell of type `Unit` holds `()`. -/
private theorem holds_unit {width : Width} {homeOf : Path → Option PathHome}
    {fst : Flat.State width.bits} :
    ∀ {cell : Cell} {val : Val},
      Holds width homeOf fst cell val → cell.ty = .unit → val = .unit := by
  intro cell val h unit
  unfold Holds at h
  split at h
  · exact h.2
  · obtain ⟨_, w, hw⟩ := h
    have hw1 := hw.1
    cases hVal : val <;> simp only [hVal, unit, wordOf, reduceCtorEq] at hw1
  · rw [unit] at h
    split at h <;>
      first
      | contradiction
      | cases h
  · obtain ⟨w, enc, -⟩ := h
    cases hVal : val <;> simp only [hVal, Ty.encodeIn, unit, reduceCtorEq] at enc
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

/-- Pre-state for lowering one call argument, relating Core and Flat states and giving the atom's
checked type and evaluated value. Proof-only evidence. -/
private structure ArgStart {width : Width} (c : InvStateCtx width) (atom : Atom) (ty : Ty)
    (val : Val) : Prop where
  /-- the states are related -/
  inv : Inv c.run c.scope c.alloc c.state c.flatState
  /-- the checker's context describes the scope -/
  agrees : ∃ checkCtx, Agrees c.scope checkCtx ∧ Check.atomTy checkCtx atom = .ok ty
  /-- the atom's value -/
  value : atom.eval width c.state.cells = some val

/-- The type `atomSrc` gives an argument is its checked type. -/
private theorem ArgStart.srcTy {width : Width} {c : InvStateCtx width} {atom : Atom} {ty : Ty}
    {val : Val} (start : ArgStart c atom ty val) :
    ∀ {code : Flat.Stmt} {src : Src} {ty' : Ty} {after : Alloc},
      atomSrc c.scope atom c.alloc = .ok ((code, src, ty'), after) → ty' = ty :=
  fun lowered =>
  let ⟨_, agrees, typed⟩ := start.agrees
  atomSrc_typed agrees ⟨atom, ty, c.alloc, _, _, _, _⟩ typed lowered

/-- Memory-backed arm of `atomOperand_holds`. -/
private theorem atomOperand_holds_mem {width : Width} {c : InvStateCtx width} {atom : Atom}
    {ty : Ty} {val : Val} (start : ArgStart c atom ty val) :
    ∀ {srcCode code : Flat.Stmt} {op : Flat.Operand} {mid after : Alloc} {slot offset : Nat}
      {fst₁ : Flat.State width.bits},
      Ty.isWord width ty = true →
        c.alloc.Grows mid →
        c.alloc.Grows after →
        AtomFound c.run c.scope c.alloc mid srcCode c.flatState fst₁ ty val (.mem slot offset) →
        (do
              let t ← freshSlot
              let load ← copy c.scope.width ty (.mem slot offset) (.slot t)
              pure (srcCode.seq load, Flat.Operand.slot t))
            mid =
          .ok ((code, op), after) →
        FreshPhase c.run.flat c.alloc after code c.flatState fun fst' =>
          (∀ n, op = .slot n → n < after.nextSlot) ∧
            ty.admits width val = true ∧
            ∃ w,
              wordOf width (homeIn c.run c.scope) ty val = some w ∧
                op.eval fst'.frame = BitVec.ofNat width.bits w := by
  intro srcCode code op mid after slot offset fst₁ isWord grows hGrows found rest
  obtain ⟨load, a₂, hBind₂⟩ := simBind_ok (freshSlot_bind_ok rest)
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind₂.2
  obtain ⟨hCode, hOp⟩ := Prod.mk.inj hPair
  have loadOk := hBind₂.1
  have grows₂ :=
    (grows_copy c.scope.width ty (.mem slot offset) (.slot mid.nextSlot)
        { mid with nextSlot := mid.nextSlot + 1 } load a₂ loadOk).slots
  dsimp only at grows₂
  rw [start.inv.scopeWidth] at loadOk
  obtain ⟨fst₂, cOut⟩ :=
    copy_stored_flat_view
      ⟨c.run.flat, homeIn c.run c.scope, { mid with nextSlot := mid.nextSlot + 1 }, a₂, ty, val,
        .mem slot offset, .slot mid.nextSlot, load, fst₁⟩
      (pre := { mid with nextSlot := mid.nextSlot + 1 })
      { grows := Nat.le_refl _, holds := found.holds,
        srcBelow := fun n h => Nat.lt_succ_of_lt (found.below n h),
        destBelow := by simp [destReads], fits := by simpa [destFits] using isWord, room := nofun,
        pairApart := ⟨nofun, nofun, nofun⟩, memApart := nofun }
      loadOk (by simp)
  obtain ⟨w, fresh, hHolds⟩ := cOut.stored
  obtain ⟨w', sv⟩ :=
    srcAt_word_view (env := ⟨homeIn c.run c.scope, fst₂, ty, val⟩) (op := .slot mid.nextSlot) hHolds
  refine
    ⟨fst₂, ?_,
      found.fresh.trans
        ((OnlyFresh.set grows.slots w).trans (fresh.mono (Nat.le_succ_of_le grows.slots))),
      hGrows, fun n h => ?_, sv.admits, w', sv.wordVal, ?_⟩
  · rw [← hCode]
    exact found.reach.seq cOut.reach
  · rw [← hOp] at h
    cases h
    rw [← hAfter]
    omega
  · rw [← hOp]
    exact sv.opWord

/-- The operand `atomOperand` gives a word-held atom holds the atom's word after its code as a
`FreshPhase`, and any slot it names was allocated before `after`. -/
private theorem atomOperand_holds {width : Width} {c : InvStateCtx width} {atom : Atom} {ty : Ty}
    {val : Val} (start : ArgStart c atom ty val) :
    ∀ {code : Flat.Stmt} {op : Flat.Operand} {after : Alloc},
      Ty.isWord width ty = true →
        atomOperand c.scope atom c.alloc = .ok ((code, op), after) →
        FreshPhase c.run.flat c.alloc after code c.flatState fun fst' =>
          (∀ n, op = .slot n → n < after.nextSlot) ∧
            ty.admits width val = true ∧
            ∃ w,
              wordOf width (homeIn c.run c.scope) ty val = some w ∧
                op.eval fst'.frame = BitVec.ofNat width.bits w := by
  intro code op after isWord lowered
  have hGrows := grows_atomOperand c.scope atom c.alloc (code, op) after lowered
  unfold atomOperand at lowered
  obtain ⟨srcRes, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨srcCode, src, ty'⟩ := srcRes
  obtain hTyEq : ty' = ty := start.srcTy hBind.1
  subst ty'
  obtain ⟨fst₁, found⟩ := atomSrc_found start.inv hBind.1 start.value
  have grows := simGrows_atomSrc hBind.1
  have rest := hBind.2
  cases src with
  | word op' =>
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 rest
    obtain ⟨hCode, hOp⟩ := Prod.mk.inj hPair
    obtain ⟨w, sv⟩ :=
      srcAt_word_view (env := ⟨homeIn c.run c.scope, fst₁, ty, val⟩) (op := op') found.holds
    refine ⟨fst₁, ?_, found.fresh, hGrows, fun n h => ?_, sv.admits, w, sv.wordVal, ?_⟩
    · rw [← hCode]
      exact found.reach
    · rw [← hOp] at h
      rw [← hAfter]
      exact found.below n (by simp [h, srcSlots])
    · rw [← hOp]
      exact sv.opWord
  | mem slot offset => exact atomOperand_holds_mem start isWord grows hGrows found rest
  | none
  | pair _
  | wide _ _ => cases rest

/-- `atomSrc` finds an atom in memory at the start of the bytes its slot points at. -/
private theorem atomSrc_mem_zero {scope : Scope} {a : Atom} {alloc : Alloc} :
    ∀ {code : Flat.Stmt} {slot offset : Nat} {ty : Ty} {after : Alloc},
      atomSrc scope a alloc = .ok ((code, .mem slot offset, ty), after) → offset = 0 := by
  intro code slot offset ty after h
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
      have hF := freshSlot_bind_ok h
      obtain ⟨hPair, _⟩ := M.pure_ok.1 hF
      exact (Src.mem.inj (Prod.mk.inj (Prod.mk.inj hPair).2).1).2.symm

/-- An argument of type `Unit` is `()`. -/
private theorem ArgStart.unit {width : Width} {c : InvStateCtx width} {atom : Atom} {ty : Ty}
    {val : Val} (start : ArgStart c atom ty val) : ty = .unit → val = .unit := by
  intro isUnit
  obtain ⟨checkCtx, agrees, typed⟩ := start.agrees
  have value := start.value
  cases hAtom : atom with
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
    cases hv : c.scope.vars[idx]? <;> cases hc : checkCtx.vars[idx]? <;>
      simp only [hv, hc, reduceCtorEq, List.getElem?_map, Option.map_none, Option.map_some,
        Option.some.injEq] at typed same
    rename_i var _
    refine holds_unit (start.inv.cells.2 idx _ val (cellsOf_var hv) value) ?_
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

/-- Sign-extending a 32-bit scalar argument word on a 64-bit target as a `FreshPhase`. -/
private theorem argWords_sext32_phase {width : Width} {run : Run width}
    {homeOf : Path → Option PathHome} {mid : Alloc} {fst : Flat.State width.bits} :
    ∀ {op : Flat.Operand} {ty : Ty} {val : Val} {bytes : List UInt8},
      width.bits = 64 →
        (ty = .scalar .i32 ∨ ty = .scalar .u32) →
        ty.encode width val = some bytes →
        bytes.length = 4 →
        (op.eval fst.frame).toNat % 2 ^ 32 = Layout.bytesToNat bytes →
        FreshPhase run.flat mid mid (sext32 mid.nextSlot op) fst fun fst' =>
          ArgHolds width homeOf true (.word 4) ty val [(fst'.frame.slots mid.nextSlot).toNat] := by
  intro op ty val bytes bits w32 enc blen opMod
  have hw64 : width = .w64 := by
    cases width
    subst bits
    rfl
  subst hw64
  exact
    (FreshPhase.of_sext32 (run := run) (a := mid) (b := mid) (dst := mid.nextSlot) (op := op) bits
          (Nat.le_refl _) (Alloc.Grows.refl _)).conseq
      fun _ _ slotEq =>
      ⟨bytes, enc, blen, by simp only [bits, and_true, w32, ↓reduceIte, slotEq, opMod]⟩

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

/-- A 64-bit word-held `i32`/`u32` scalar argument passed to a C callee is sign-extended. -/
private theorem argWords_word_scalar_w64_sext {width : Width} {c : InvStateCtx width} {atom : Atom}
    {s : Scalar} {num size : Nat} :
    ∀ {cCall : Bool} {srcCode code : Flat.Stmt} {op : Flat.Operand} {ops : List Flat.Operand}
      {mid after : Alloc} {fstMid : Flat.State width.bits},
      ArgStart c atom (.scalar s) (.scalar s num) →
        (Ty.scalar s).size width = size →
        num < s.size width →
        AtomFound c.run c.scope c.alloc mid srcCode c.flatState fstMid (.scalar s) (.scalar s num)
          (.word op) →
        c.alloc.nextSlot ≤ mid.nextSlot →
        op.eval fstMid.frame = BitVec.ofNat width.bits (s.word width num) →
        width.bits = 64 →
        cCall = true →
        (s = .i32 ∨ s = .u32) →
        (do
              let t ← freshSlot
              pure (Flat.Stmt.seq srcCode (sext32 t op), [Flat.Operand.slot t]))
            mid =
          .ok ((code, ops), after) →
        ∃ fst',
          ArgsWordsOut c.run c.alloc after code ops c.flatState fst'
            (ArgHolds width (homeIn c.run c.scope) cCall (.word size) (.scalar s)
              (.scalar s num)) := by
  intro cCall srcCode code op ops mid after fstMid start sizeEq numLt found growsSlots opWord bits
    hCCall w32 hRest
  have hF := freshSlot_bind_ok hRest
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hF
  obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
  have sBytes : s.bytes width = 4 := by rcases w32 with h | h <;> simp [h, Scalar.bytes]
  have hSize : size = 4 := by simpa [Ty.size, Ty.shape, sBytes] using sizeEq.symm
  have nLt : num < 2 ^ 32 := by rcases w32 with h | h <;> simpa [h, Scalar.size] using numLt
  have hOpMod :
    (op.eval fstMid.frame).toNat % 2 ^ 32 = Layout.bytesToNat (Memory.natBytes num 4) := by
    rw [opWord, BitVec.toNat_ofNat, bits, Layout.bytesToNat_natBytes,
      show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt nLt,
      Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
    exact word_mod32 bits w32 nLt
  obtain ⟨fst₂, out₂⟩ :=
    argWords_sext32_phase (run := c.run) (homeOf := homeIn c.run c.scope) (mid := mid) (fst :=
      fstMid) (op := op) (ty := .scalar s) (val := .scalar s num) (bytes := Memory.natBytes num 4)
      bits (w32.elim (fun h => .inl (congrArg Ty.scalar h)) (fun h => .inr (congrArg Ty.scalar h)))
      (by simp [Ty.encode, numLt, sBytes]) rfl hOpMod
  refine ⟨fst₂, ?_, found.fresh.trans (out₂.fresh.mono growsSlots), fun op' hMem n hSlot => ?_, ?_⟩
  · rw [← hCode]
    exact found.reach.seq out₂.reaches
  · rw [← hOps] at hMem
    simp only [List.mem_singleton] at hMem
    rw [hMem] at hSlot
    cases hSlot
    rw [← hAfter]
    exact Nat.lt_succ_self _
  · rw [hCCall, hSize, ← hOps]
    simpa only [List.map_cons, List.map_nil, Operand.eval_slot] using out₂.post

/-- A 64-bit word-held `i32` scalar argument passed to a Millipede callee is masked to 32 bits. -/
private theorem argWords_word_scalar_w64_i32 {width : Width} {c : InvStateCtx width}
    {num size : Nat} :
    ∀ {srcCode code : Flat.Stmt} {op : Flat.Operand} {ops : List Flat.Operand} {mid after : Alloc}
      {fstMid : Flat.State width.bits},
      (Ty.scalar .i32).size width = size →
        num < Scalar.i32.size width →
        AtomFound c.run c.scope c.alloc mid srcCode c.flatState fstMid (.scalar .i32)
          (.scalar .i32 num) (.word op) →
        c.alloc.nextSlot ≤ mid.nextSlot →
        op.eval fstMid.frame = BitVec.ofNat width.bits (Scalar.i32.word width num) →
        width.bits = 64 →
        (do
              let t ← freshSlot
              pure (Flat.Stmt.seq srcCode (.bin t .band op (.imm u32Mask)), [Flat.Operand.slot t]))
            mid =
          .ok ((code, ops), after) →
        ∃ fst',
          ArgsWordsOut c.run c.alloc after code ops c.flatState fst'
            (ArgHolds width (homeIn c.run c.scope) false (.word size) (.scalar .i32)
              (.scalar .i32 num)) := by
  intro srcCode code op ops mid after fstMid sizeEq numLt found growsSlots opWord bits hRest
  have hF := freshSlot_bind_ok hRest
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hF
  obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
  have nLt : num < 2 ^ 32 := by simpa [Scalar.size] using numLt
  obtain ⟨fst₂, out₂⟩ :=
    FreshPhase.of_bin (ctx := c.run.flat) (a := mid) (b := after) (dst := mid.nextSlot) (op :=
      .band) (lhs := op) (rhs := .imm u32Mask) (fst := fstMid) (Nat.le_refl _)
      (by
        rw [← hAfter]
        exact Alloc.Grows.bump _ 1)
      (post := fun s =>
      (s.frame.slots mid.nextSlot).toNat = Layout.bytesToNat (Memory.natBytes num 4))
      (by
        simp only [Frame.set_slots, ↓reduceIte, Flat.BinOp.eval, opWord, Layout.bytesToNat_natBytes,
          BitVec.toNat_and, BitVec.toNat_ofNat, bits, u32Mask]
        simp only [Flat.Operand.eval, BitVec.toNat_ofNat, bits]
        rw [Nat.mod_eq_of_lt (a := 2 ^ 32 - 1) (by decide), Nat.and_two_pow_sub_one_eq_mod,
          Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), word_mod32 bits (.inl rfl) nLt]
        simp [show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt nLt])
  refine ⟨fst₂, ?_, found.fresh.trans (out₂.fresh.mono growsSlots), fun op' hMem n hSlot => ?_, ?_⟩
  · rw [← hCode]
    exact found.reach.seq out₂.reaches
  · rw [← hOps] at hMem
    simp only [List.mem_singleton] at hMem
    rw [hMem] at hSlot
    cases hSlot
    rw [← hAfter]
    exact Nat.lt_succ_self _
  · rw [← hOps]
    refine
      ⟨Memory.natBytes num 4, by simp [Ty.encode, numLt, Scalar.bytes], by
        simpa [Ty.size, Ty.shape, Scalar.bytes] using sizeEq, ?_⟩
    simp [Operand.eval_slot, out₂.post]

/-- Passthrough helper for a word-held scalar argument that needs no widening or masking. -/
private theorem argWords_word_scalar_pass {width : Width} {c : InvStateCtx width} {s : Scalar}
    {num size : Nat} :
    ∀ {cCall : Bool} {srcCode code : Flat.Stmt} {op : Flat.Operand} {ops : List Flat.Operand}
      {mid after : Alloc} {fstMid : Flat.State width.bits},
      AtomFound c.run c.scope c.alloc mid srcCode c.flatState fstMid (.scalar s) (.scalar s num)
          (.word op) →
        srcCode = code →
        [op] = ops →
        mid = after →
        ArgHolds width (homeIn c.run c.scope) cCall (.word size) (.scalar s) (.scalar s num)
          [(op.eval fstMid.frame).toNat] →
        ∃ fst',
          ArgsWordsOut c.run c.alloc after code ops c.flatState fst'
            (ArgHolds width (homeIn c.run c.scope) cCall (.word size) (.scalar s)
              (.scalar s num)) := by
  intro cCall srcCode code op ops mid after fstMid found hCode hOps hAfter hHolds
  refine ⟨fstMid, ?_, found.fresh, fun op' hMem n hSlot => ?_, ?_⟩
  · rw [← hCode]
    exact found.reach
  · rw [← hOps] at hMem
    simp only [List.mem_singleton] at hMem
    rw [hMem] at hSlot
    rw [← hAfter]
    exact found.below n (by simp [hSlot, srcSlots])
  · rw [← hOps]
    simpa only [List.map_cons, List.map_nil] using hHolds

/-- A word-held scalar argument produces `ArgsWordsOut` on both 32-bit and 64-bit targets. -/
private theorem argWords_word_scalar {width : Width} {c : InvStateCtx width} {atom : Atom}
    {s : Scalar} {num size : Nat} :
    ∀ {cCall : Bool} {srcCode code : Flat.Stmt} {op : Flat.Operand} {ops : List Flat.Operand}
      {mid after : Alloc} {fstMid : Flat.State width.bits},
      ArgStart c atom (.scalar s) (.scalar s num) →
        (Ty.scalar s).size width = size →
        s.bytes width ≤ width.bytes →
        num < s.size width →
        AtomFound c.run c.scope c.alloc mid srcCode c.flatState fstMid (.scalar s) (.scalar s num)
          (.word op) →
        c.alloc.nextSlot ≤ mid.nextSlot →
        op.eval fstMid.frame = BitVec.ofNat width.bits (s.word width num) →
        (if c.scope.width.bits = 64 then
              if cCall && isWord32 (.scalar s) then do
                let t ← freshSlot
                pure (Flat.Stmt.seq srcCode (sext32 t op), [Flat.Operand.slot t])
              else
                if Ty.scalar s = Ty.scalar .i32 then do
                  let t ← freshSlot
                  pure
                      (Flat.Stmt.seq srcCode (.bin t .band op (.imm u32Mask)),
                        [Flat.Operand.slot t])
                else pure (srcCode, [op])
            else pure (srcCode, [op]))
            mid =
          .ok ((code, ops), after) →
        ∃ fst',
          ArgsWordsOut c.run c.alloc after code ops c.flatState fst'
            (ArgHolds width (homeIn c.run c.scope) cCall (.word size) (.scalar s)
              (.scalar s num)) := by
  intro cCall srcCode code op ops mid after fstMid start sizeEq hSmall numLt found growsSlots opWord
    hRest
  have hNumLtBytes : num < 256 ^ s.bytes width :=
    Nat.lt_of_lt_of_le numLt (Layout.scalar_size_le width s)
  rcases width.valid with bits | bits
  · have not64 : c.scope.width.bits ≠ 64 := by
      rw [start.inv.scopeWidth, bits]
      omega
    obtain ⟨⟨hCode, hOps⟩, hAfter⟩ := by
      simpa only [not64, ↓reduceIte, M.pure_ok, Prod.mk.injEq] using hRest
    have nLtW : num < 2 ^ width.bits := by
      have wb : width.bytes = 4 := by simp [Width.bytes, bits]
      rw [wb] at hSmall
      rw [bits]
      cases hSc : s <;> simp [hSc, Scalar.size, Scalar.bytes, bits] at hSmall numLt ⊢ <;> omega
    have sw : s.word width num = num := by cases s <;> simp [Scalar.word, bits]
    exact
      argWords_word_scalar_pass found hCode hOps hAfter
        ⟨Memory.natBytes num (s.bytes width), by simp [Ty.encode, numLt], by
          simpa [Ty.size, Ty.shape] using sizeEq, by
          simp [show width.bits ≠ 64 by omega, opWord, sw, Nat.mod_eq_of_lt nLtW,
            Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt hNumLtBytes]⟩
  · by_cases wc : cCall = true ∧ (s = .i32 ∨ s = .u32)
    · have isW : isWord32 (.scalar s) = true := by rcases wc.2 with h | h <;> simp [h, isWord32]
      simp only [start.inv.scopeWidth, bits, wc.1, isW, Bool.and_self, ↓reduceIte] at hRest
      exact
        argWords_word_scalar_w64_sext start sizeEq numLt found growsSlots opWord bits wc.1 wc.2
          hRest
    · have condF : (cCall && isWord32 (.scalar s)) = false :=
        isWord32_and_false (by simpa [Ty.scalar.injEq] using wc)
      by_cases i32 : s = .i32
      · subst i32
        have hCCallF : cCall = false := by
          cases hcc : cCall
          · rfl
          · exact absurd ⟨hcc, .inl rfl⟩ wc
        subst hCCallF
        simp only [start.inv.scopeWidth, bits, condF, Bool.false_eq_true, ↓reduceIte] at hRest
        exact argWords_word_scalar_w64_i32 sizeEq numLt found growsSlots opWord bits hRest
      · obtain ⟨⟨hCode, hOps⟩, hAfter⟩ := by
          simpa only [start.inv.scopeWidth, bits, condF, Bool.false_eq_true,
            show ¬(Ty.scalar s = .scalar .i32) by simpa using i32, ↓reduceIte, M.pure_ok,
            Prod.mk.injEq] using hRest
        have nLt64 : num < 2 ^ 64 := Nat.lt_of_lt_of_le numLt (Scalar.size_le_64 bits s)
        exact
          argWords_word_scalar_pass found hCode hOps hAfter
            ⟨Memory.natBytes num (s.bytes width), by simp [Ty.encode, numLt], by
              simpa [Ty.size, Ty.shape] using sizeEq, by
              simp [opWord, bits, Scalar.word_of_ne width i32, Nat.mod_eq_of_lt nLt64,
                Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt hNumLtBytes]
              exact fun hc hs => absurd ⟨hc, hs⟩ wc⟩

/-- Finalizes a memory-backed `.word size` argument when 64-bit C-call sign extension applies. -/
private theorem argWords_word_mem_finish_sext {width : Width} {c : InvStateCtx width} {ty : Ty}
    {val : Val} {size slot : Nat} :
    ∀ {srcCode readStmt code : Flat.Stmt} {ops : List Flat.Operand} {mid afterRead after : Alloc}
      {fstMid fstRead : Flat.State width.bits} {bytes : List UInt8},
      ParamClassWord width ty (.word size) size →
        AtomFound c.run c.scope c.alloc mid srcCode c.flatState fstMid ty val (.mem slot 0) →
        c.alloc.nextSlot ≤ mid.nextSlot →
        Ty.encode width ty val = some bytes →
        bytes.length = size →
        width.bits = 64 →
        (ty = .scalar .i32 ∨ ty = .scalar .u32) →
        fstRead.frame.slots mid.nextSlot = BitVec.ofNat width.bits (Layout.bytesToNat bytes) →
        mid.nextSlot < afterRead.nextSlot →
        Reaches c.run.flat readStmt fstMid fstRead →
        OnlyFresh mid fstMid fstRead →
        ((pure
                (Flat.Stmt.seq srcCode
                    (Flat.Stmt.seq readStmt (sext32 mid.nextSlot (.slot mid.nextSlot))),
                  [Flat.Operand.slot mid.nextSlot])) :
              M (Flat.Stmt × List Flat.Operand))
            afterRead =
          .ok ((code, ops), after) →
        ∃ fst',
          ArgsWordsOut c.run c.alloc after code ops c.flatState fst'
            (ArgHolds width (homeIn c.run c.scope) true (.word size) ty val) := by
  intro srcCode readStmt code ops mid afterRead after fstMid fstRead bytes clsWord found growsSlots
    enc len bits w32 slotEq nextLt hReachR hFreshR hRest
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hRest
  obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
  have hSize : size = 4 := by
    rcases w32 with h | h <;>
      simpa [h, Ty.size, Ty.shape, Scalar.bytes, bits] using clsWord.sizeEq.symm
  have lt32 : Layout.bytesToNat bytes < 2 ^ 32 := by
    simpa [len, hSize, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] using bytesToNat_lt bytes
  obtain ⟨fst₃, out₃⟩ :=
    argWords_sext32_phase (run := c.run) (homeOf := homeIn c.run c.scope) (mid := mid) (fst :=
      fstRead) (op := .slot mid.nextSlot) (ty := ty) (val := val) (bytes := bytes) bits w32 enc
      (by omega)
      (by
        simp [Operand.eval_slot, slotEq, bits,
          Nat.mod_eq_of_lt (show Layout.bytesToNat bytes < 2 ^ 64 by omega), Nat.mod_eq_of_lt lt32])
  refine
    ⟨fst₃, ?_, found.fresh.trans ((hFreshR.trans out₃.fresh).mono growsSlots),
      fun op hMem n hSlot => ?_, ?_⟩
  · rw [← hCode]
    exact found.reach.seq (Reaches.seq hReachR out₃.reaches)
  · rw [← hOps] at hMem
    simp only [List.mem_singleton] at hMem
    rw [hMem] at hSlot
    cases hSlot
    rw [← hAfter]
    exact nextLt
  · rw [hSize, ← hOps]
    simpa only [List.map_cons, List.map_nil, Operand.eval_slot] using out₃.post

/-- Finalizes a memory-backed `.word size` argument after `bytesToWord`, handling optional 64-bit
C-call sign extension via `argWords_sext32_phase`. -/
private theorem argWords_word_mem_finish {width : Width} {c : InvStateCtx width} {ty : Ty}
    {val : Val} {size slot : Nat} :
    ∀ {cCall : Bool} {srcCode readStmt code : Flat.Stmt} {ops : List Flat.Operand}
      {mid afterRead after : Alloc} {fstMid fstRead : Flat.State width.bits} {bytes : List UInt8},
      c.scope.width = width →
        ParamClassWord width ty (.word size) size →
        AtomFound c.run c.scope c.alloc mid srcCode c.flatState fstMid ty val (.mem slot 0) →
        c.alloc.nextSlot ≤ mid.nextSlot →
        Ty.encode width ty val = some bytes →
        bytes.length = size →
        fstMid.mem.readBytes (fstMid.frame.slots slot).toNat size = bytes →
        FreshPhaseRun c.run.flat mid afterRead readStmt
          (fun s =>
            afterRead.nextSlot = mid.nextSlot + 2 ∧
              s.frame.slots mid.nextSlot =
                BitVec.ofNat width.bits
                  (Layout.bytesToNat
                    (fstMid.mem.readBytes ((fstMid.frame.slots slot).toNat + 0) size)))
          fstMid fstRead →
        ((if c.scope.width.bits = 64 && cCall && isWord32 ty then
                pure
                  (Flat.Stmt.seq srcCode
                      (Flat.Stmt.seq readStmt (sext32 mid.nextSlot (.slot mid.nextSlot))),
                    [Flat.Operand.slot mid.nextSlot])
              else pure (Flat.Stmt.seq srcCode readStmt, [Flat.Operand.slot mid.nextSlot])) :
              M (Flat.Stmt × List Flat.Operand))
            afterRead =
          .ok ((code, ops), after) →
        ∃ fst',
          ArgsWordsOut c.run c.alloc after code ops c.flatState fst'
            (ArgHolds width (homeIn c.run c.scope) cCall (.word size) ty val) := by
  intro cCall srcCode readStmt code ops mid afterRead after fstMid fstRead bytes scopeW clsWord
    found growsSlots enc len readM rRead hRest
  have nextLt : mid.nextSlot < afterRead.nextSlot := by
    have := rRead.post.1
    omega
  have slotEq :
    fstRead.frame.slots mid.nextSlot = BitVec.ofNat width.bits (Layout.bytesToNat bytes) := by
    simpa only [Nat.add_zero, readM] using rRead.post.2
  by_cases hSext : width.bits = 64 ∧ cCall = true ∧ (ty = .scalar .i32 ∨ ty = .scalar .u32)
  · obtain ⟨bits, hCCall, w32⟩ := hSext
    subst hCCall
    have isW : isWord32 ty = true := by rcases w32 with h | h <;> simp [h, isWord32]
    exact
      argWords_word_mem_finish_sext clsWord found growsSlots enc len bits w32 slotEq nextLt
        rRead.reaches rRead.fresh
        (by simpa only [scopeW, bits, isW, decide_true, Bool.and_self, ↓reduceIte] using hRest)
  · have condF : (c.scope.width.bits = 64 && cCall && isWord32 ty) = false := by
      rw [scopeW]
      rcases width.valid with bits | bits
      · simp [bits]
      · simp only [bits, decide_true, Bool.true_and]
        exact isWord32_and_false fun h => hSext ⟨bits, h⟩
    obtain ⟨hPair, hAfter⟩ :=
      M.pure_ok.1 (by simpa only [condF, Bool.false_eq_true, ↓reduceIte] using hRest)
    obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
    have ltW : Layout.bytesToNat bytes < 2 ^ width.bits := by
      have wbBits : 8 * width.bytes = width.bits := by
        rcases width.valid with h | h <;> simp [Width.bytes, h]
      have hlt := bytesToNat_lt bytes
      rw [len, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at hlt
      exact
        Nat.lt_of_lt_of_le hlt
          (Nat.pow_le_pow_right (by omega)
            (by
              have := clsWord.small
              omega))
    refine
      ⟨fstRead, ?_, found.fresh.trans (rRead.fresh.mono growsSlots), fun op hMem n hSlot => ?_, ?_⟩
    · rw [← hCode]
      exact found.reach.seq rRead.reaches
    · rw [← hOps] at hMem
      simp only [List.mem_singleton] at hMem
      rw [hMem] at hSlot
      cases hSlot
      rw [← hAfter]
      exact nextLt
    · rw [← hOps]
      exact ⟨bytes, enc, len, by simp [hSext, slotEq, Nat.mod_eq_of_lt ltW]⟩

/-- A memory-backed single-word argument produces `ArgsWordsOut` via `FreshPhase.of_bytesToWord`. -/
private theorem argWords_word_mem {width : Width} {c : InvStateCtx width} {atom : Atom} {ty : Ty}
    {val : Val} {size slot : Nat} :
    ∀ {cCall : Bool} {srcCode code : Flat.Stmt} {ops : List Flat.Operand} {mid after : Alloc}
      {fstMid : Flat.State width.bits},
      ArgStart c atom ty val →
        ParamClassWord width ty (.word size) size →
        AtomFound c.run c.scope c.alloc mid srcCode c.flatState fstMid ty val (.mem slot 0) →
        c.alloc.nextSlot ≤ mid.nextSlot →
        (do
              let t ← freshSlot
              let read ← bytesToWord c.scope.width.bytes size slot 0 t
              if c.scope.width.bits = 64 && cCall && isWord32 ty then
                pure
                    (Flat.Stmt.seq srcCode (Flat.Stmt.seq read (sext32 t (.slot t))),
                      [Flat.Operand.slot t])
              else
                pure (Flat.Stmt.seq srcCode read, [Flat.Operand.slot t]))
            mid =
          .ok ((code, ops), after) →
        ∃ fst',
          ArgsWordsOut c.run c.alloc after code ops c.flatState fst'
            (ArgHolds width (homeIn c.run c.scope) cCall (.word size) ty val) := by
  intro cCall srcCode code ops mid after fstMid start clsWord found growsSlots rest
  obtain ⟨read, a₂, hBind₂⟩ := simBind_ok (freshSlot_bind_ok rest)
  obtain ⟨bytes, mv⟩ :=
    srcAt_mem_view (env := ⟨homeIn c.run c.scope, fstMid, ty, val⟩) (slot := slot) (off := 0)
      found.holds
  have enc := mv.encoded
  have fits := mv.fits
  have readable := mv.readable
  have readM := mv.readMem
  have len : bytes.length = size := by
    rw [← clsWord.sizeEq]
    exact Ty.encodeIn_length width _ ty val bytes enc
  rw [Ty.encodeIn_eq width _ ty clsWord.noRef] at enc
  simp only [len, Nat.add_zero] at fits readable readM
  have tBelow := found.below slot (by simp [srcSlots])
  have wb : width.bits / 8 = width.bytes := by
    rcases width.valid with h | h <;> simp [Width.bytes, h]
  have readOk' :
    bytesToWord (width.bits / 8) size slot 0 mid.nextSlot
        { mid with nextSlot := mid.nextSlot + 1 } =
      .ok (read, a₂) := by
    simpa [start.inv.scopeWidth, wb] using hBind₂.1
  obtain ⟨fst₂, rRead⟩ :=
    FreshPhase.of_bytesToWord (ctx := c.run.flat) (stF := fstMid) readOk'
      { bits := width.valid, srcBelow := Nat.lt_succ_of_lt tBelow,
        dstBelow := Nat.lt_succ_self mid.nextSlot, apart := by omega, small := clsWord.small,
        fits := by
          rcases Nat.eq_zero_or_pos size with zero | pos
          · have hLt := (fstMid.frame.slots slot).isLt
            omega
          · have hFit := fits pos
            omega
        readable }
  exact
    argWords_word_mem_finish start.inv.scopeWidth clsWord found growsSlots enc len readM rRead
      hBind₂.2

/-- A `.word size` argument produces `ArgsWordsOut`. -/
private theorem argWords_word {width : Width} {c : InvStateCtx width} {atom : Atom} {ty : Ty}
    {val : Val} {size : Nat} :
    ∀ {cCall : Bool} {cls : ParamClass} {code : Flat.Stmt} {ops : List Flat.Operand}
      {after : Alloc},
      ArgStart c atom ty val →
        argWords c.scope cCall cls atom c.alloc = .ok ((code, ops), after) →
        ParamClassWord width ty cls size →
        ∃ fst',
          ArgsWordsOut c.run c.alloc after code ops c.flatState fst'
            (ArgHolds width (homeIn c.run c.scope) cCall cls ty val) := by
  intro cCall cls code ops after start lowered clsWord
  rw [clsWord.clsEq] at lowered ⊢
  unfold argWords at lowered
  obtain ⟨srcRes, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨srcCode, src, ty'⟩ := srcRes
  obtain hTyEq : ty' = ty := start.srcTy hBind.1
  subst ty'
  obtain ⟨fst₁, found⟩ := atomSrc_found start.inv hBind.1 start.value
  have grows := simGrows_atomSrc hBind.1
  have rest := hBind.2
  cases src with
  | word
    op =>
    obtain ⟨w, sv⟩ :=
      srcAt_word_view (env := ⟨homeIn c.run c.scope, fst₁, ty, val⟩) (op := op) found.holds
    have admits := sv.admits
    have word := sv.wordVal
    cases hTyC : ty with
    | scalar s =>
      rw [hTyC] at admits word found clsWord
      cases hValC : val with
      | scalar s' n =>
        rw [hValC] at admits word found
        simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at admits
        obtain ⟨rfl, lt⟩ := admits
        simp only [wordOf] at word
        by_cases hle : s.bytes width ≤ width.bytes
        · simp only [hle, ↓reduceIte, Option.some.injEq] at word
          subst word
          exact
            argWords_word_scalar (by simpa [hTyC, hValC] using start) clsWord.sizeEq hle lt found
              grows.slots sv.opWord (by simpa only [hTyC] using rest)
        · simp only [hle, ↓reduceIte, reduceCtorEq] at word
      | _ =>
        rw [hValC] at word
        simp [wordOf] at word
    | ref _ _ =>
      have hByVal := clsWord.byVal
      simp [hTyC, Ty.isByRef] at hByVal
    | _ =>
      rw [hTyC] at word
      cases val <;> simp [wordOf] at word
  | mem t o =>
    obtain rfl : o = 0 := atomSrc_mem_zero hBind.1
    exact
      argWords_word_mem start ⟨rfl, clsWord.noRef, clsWord.sizeEq, clsWord.small, clsWord.byVal⟩
        found grows.slots rest
  | none
  | pair _
  | wide _ _ => cases rest

/-- An argument typed as a wide scalar evaluates to a valid scalar value of that type. -/
private theorem argWords_wide_val {width : Width} {c : InvStateCtx width} {atom : Atom} {ty : Ty}
    {val : Val} (start : ArgStart c atom ty val) :
    ∀ {s : Scalar}, ParamClassWide width ty s → ∃ n, val = .scalar s n ∧ n < s.size width := by
  intro s wide
  have hTyEq := wide.tyEq
  cases hAtom : atom with
  | unit =>
    obtain ⟨_, _, typed⟩ := start.agrees
    simp [hAtom, hTyEq, Check.atomTy] at typed
  | lit s' m =>
    obtain ⟨_, _, typed⟩ := start.agrees
    simp only [hAtom, hTyEq, Check.atomTy] at typed
    split at typed <;> simp at typed
    obtain ⟨rfl, rfl⟩ := typed
    have hVal := start.value
    simp [hAtom, Atom.eval] at hVal
    exact ⟨m, hVal.2.symm, hVal.1⟩
  | var idx =>
    obtain ⟨checkCtx, agrees, typed⟩ := start.agrees
    have same := congrArg (·[idx]?) agrees.vars
    simp only [hAtom, hTyEq, Check.atomTy, Check.Ctx.var, bind, Except.bind, pure,
      Except.pure] at typed
    cases hv : c.scope.vars[idx]? <;> cases hc : checkCtx.vars[idx]? <;>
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
        start.inv.cells.2 idx _ val (cellsOf_var hv) (by simpa [hAtom, Atom.eval] using start.value)
      cases hv_home : var.home with
      | none => simp [varCell, hv_home, hvty, Holds] at hholds
      | slot _ =>
        cases hVal : val with
        | scalar s'
          num =>
          simp [varCell, hv_home, hvty, hVal, Lower.Ty.isWide, wide.wide, Holds,
            Ty.admits] at hholds
          obtain ⟨rfl, nLt, -⟩ := hholds
          exact ⟨num, rfl, nLt.2⟩
        | _ => simp [varCell, hv_home, hvty, hVal, Lower.Ty.isWide, wide.wide, Holds] at hholds
      | frame _ =>
        cases hVal : val with
        | scalar s' num =>
          simp [varCell, hv_home, hvty, hVal, Holds] at hholds
          obtain ⟨bytes, enc, -⟩ := hholds
          rw [Ty.encodeIn_eq width _ (.scalar s) rfl] at enc
          simp only [Ty.encode, Option.ite_none_right_eq_some] at enc
          obtain ⟨⟨hSEq, nLt⟩, _⟩ := enc
          subst hSEq
          exact ⟨num, rfl, nLt⟩
        | _ =>
          simp [varCell, hv_home, hvty, hVal, Holds] at hholds
          obtain ⟨bytes, enc, -⟩ := hholds
          simp [Ty.encodeIn, Ty.encode] at enc

/-- A `.wide` argument produces `ArgsWordsOut` on 32-bit targets. -/
private theorem argWords_wide {width : Width} {c : InvStateCtx width} {atom : Atom} {ty : Ty}
    {val : Val} {s : Scalar} :
    ∀ {cCall : Bool} {cls : ParamClass} {code : Flat.Stmt} {ops : List Flat.Operand}
      {after : Alloc},
      ArgStart c atom ty val →
        argWords c.scope cCall cls atom c.alloc = .ok ((code, ops), after) →
        cls = .wide →
        ParamClassWide width ty s →
        ∃ fst',
          ArgsWordsOut c.run c.alloc after code ops c.flatState fst'
            (ArgHolds width (homeIn c.run c.scope) cCall cls ty val) := by
  intro cCall cls code ops after start lowered clsEq wide
  rw [clsEq] at lowered ⊢
  unfold argWords at lowered
  obtain ⟨wideRes, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨c₁, lo, hi⟩ := wideRes
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind.2
  obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
  obtain ⟨n, hvEq, nLt⟩ := argWords_wide_val start wide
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
  have valEq : atom.eval Width.w32 c.state.cells = some (Val.scalar s n) := by
    rw [← hvEq]
    exact start.value
  obtain ⟨fst₁, wOut⟩ :=
    atomWide_word_out (query := ⟨c, mid, atom, c₁, lo, hi, s, n⟩) start.inv hBind.1 valEq wide.wide
  have below := atomWide_below start.inv valEq hBind.1
  have hcut :
    Memory.natBytes n 8 = Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 := by
    rw [natBytes_mod 32 (.inl rfl) n 4 (Nat.le_refl 4), show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ←
      natBytes_add n 4 4]
  refine ⟨fst₁, ?_, wOut.fresh, fun op hMem n' hSlot => ?_, ?_⟩
  · rw [← hCode]
    exact wOut.reach
  · rw [← hOps] at hMem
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
private theorem argWords_ref {width : Width} {c : InvStateCtx width} {atom : Atom} {ty : Ty}
    {val : Val} :
    ∀ {cCall : Bool} {cls : ParamClass} {ex : Bool} {target : Ty} {code : Flat.Stmt}
      {ops : List Flat.Operand} {after : Alloc},
      ArgStart c atom ty val →
        argWords c.scope cCall cls atom c.alloc = .ok ((code, ops), after) →
        ParamClassRef ty cls ex target →
        ∃ fst',
          ArgsWordsOut c.run c.alloc after code ops c.flatState fst'
            (ArgHolds width (homeIn c.run c.scope) cCall cls ty val) := by
  intro cCall cls ex target code ops after start lowered clsRef
  rw [clsRef.clsEq] at lowered ⊢
  unfold argWords at lowered
  obtain ⟨opRes, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨c₁, op⟩ := opRes
  obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind.2
  obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
  obtain ⟨fst₁, opOut⟩ := atomOperand_holds start (by simp [clsRef.tyEq, Ty.isWord]) hBind.1
  obtain ⟨w, word, opWord⟩ := opOut.post.2.2
  refine ⟨fst₁, ?_, opOut.fresh, fun op' hMem n hSlot => ?_, ?_⟩
  · rw [← hCode]
    exact opOut.reaches
  · rw [← hOps] at hMem
    simp only [List.mem_singleton] at hMem
    rw [hMem] at hSlot
    rw [← hAfter]
    exact opOut.post.1 n hSlot
  · rw [clsRef.tyEq] at word ⊢
    rw [← hOps]
    cases hVal : val with
    | ref path =>
      rw [hVal] at word
      simp only [wordOf, refAddr] at word
      split at word <;> (try split at word) <;> cases word
      rename_i home hh cond
      exact ⟨home, hh, cond.1, cond.2, by simp [opWord]⟩
    | _ =>
      rw [hVal] at word
      simp only [wordOf, reduceCtorEq] at word

/-- A `.slice` argument produces `ArgsWordsOut`. -/
private theorem argWords_slice {width : Width} {c : InvStateCtx width} {atom : Atom} {ty : Ty}
    {val : Val} :
    ∀ {cCall : Bool} {cls : ParamClass} {ex : Bool} {elem : Ty} {code : Flat.Stmt}
      {ops : List Flat.Operand} {after : Alloc},
      ArgStart c atom ty val →
        argWords c.scope cCall cls atom c.alloc = .ok ((code, ops), after) →
        ParamClassSlice ty cls ex elem →
        ∃ fst',
          ArgsWordsOut c.run c.alloc after code ops c.flatState fst'
            (ArgHolds width (homeIn c.run c.scope) cCall cls ty val) := by
  intro cCall cls ex elem code ops after start lowered clsSlice
  rw [clsSlice.clsEq] at lowered ⊢
  unfold argWords at lowered
  obtain ⟨srcRes, mid, hBind⟩ := simBind_ok lowered
  obtain ⟨srcCode, src, ty'⟩ := srcRes
  obtain hTyEq : ty' = ty := start.srcTy hBind.1
  subst ty'
  obtain ⟨fst₁, found⟩ := atomSrc_found start.inv hBind.1 start.value
  have rest := hBind.2
  cases src with
  | pair f =>
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 rest
    obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
    have holds := found.holds
    rw [clsSlice.tyEq] at holds
    cases hVal : val with
    | slice array startIdx len =>
      rw [hVal] at holds
      simp only [SrcAt, Holds] at holds
      obtain ⟨home, count, hP⟩ := holds
      refine ⟨fst₁, ?_, found.fresh, fun op hMem n hSlot => ?_, ?_⟩
      · rw [← hCode]
        exact found.reach
      · rw [← hOps] at hMem
        rw [← hAfter]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
        rcases hMem with rfl | rfl <;> cases hSlot <;> exact found.below _ (by simp [srcSlots])
      · rw [clsSlice.tyEq, ← hOps]
        exact
          ⟨home, count, hP.1, hP.2.1, hP.2.2.1, hP.2.2.2.1, hP.2.2.2.2.1, by
            simp [hP.2.2.2.2.2.1, hP.2.2.2.2.2.2, Nat.mod_eq_of_lt hP.2.2.2.2.1]⟩
    | _ =>
      rw [hVal] at holds
      simp only [SrcAt, Holds] at holds
  | none
  | word _
  | mem _ _
  | wide _ _ => simp at rest

/-- The words `argWords` gives one argument show its value as `ArgHolds` says, after code that
changes only temporaries, and a slot they name was allocated. -/
private theorem argWords_holds {width : Width} {c : InvStateCtx width} {atom : Atom} {ty : Ty}
    {val : Val} :
    ∀ {cCall : Bool} {cls : ParamClass} {code : Flat.Stmt} {ops : List Flat.Operand} {after : Alloc}
      {i : Nat},
      ArgStart c atom ty val →
        argWords c.scope cCall cls atom c.alloc = .ok ((code, ops), after) →
        ParamClass.ofTy width i ty = .ok cls →
        ∃ fst',
          ArgsWordsOut c.run c.alloc after code ops c.flatState fst'
            (ArgHolds width (homeIn c.run c.scope) cCall cls ty val) := by
  intro cCall cls code ops after i start lowered classOk
  rcases ofTy_class classOk with ⟨hCls, hUnit⟩ | ⟨size, clsWord⟩ | ⟨hCls, s, clsWide⟩ |
    ⟨ex, target, clsRef⟩ | ⟨ex, elem, clsSlice⟩
  · rw [hCls] at lowered ⊢
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 lowered
    obtain ⟨hCode, hOps⟩ := Prod.mk.inj hPair
    refine ⟨c.flatState, ?_, OnlyFresh.refl _ _, fun op hMem => ?_, ⟨start.unit hUnit, ?_⟩⟩
    · rw [← hCode]
      exact Reaches.skip c.flatState
    · rw [← hOps] at hMem
      cases hMem
    · rw [← hOps]
      rfl
  · exact argWords_word start lowered clsWord
  · exact argWords_wide start lowered hCls clsWide
  · exact argWords_ref start lowered clsRef
  · exact argWords_slice start lowered clsSlice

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

/-- An argument's words are as many as its class takes. -/
private theorem argHolds_length {width : Width} {homeOf : Path → Option PathHome} {cCall : Bool} :
    ∀ {cls : ParamClass} {ty : Ty} {val : Val} {words : List Nat},
      ArgHolds width homeOf cCall cls ty val words → words.length = cls.wordCount := by
  intro cls ty val words h
  cases cls with
  | none => exact congrArg List.length h.2
  | word size =>
    obtain ⟨_, hP⟩ := h
    rw [hP.2.2]
    rfl
  | wide =>
    obtain ⟨_, hP⟩ := h
    rw [hP.2.2.2]
    rfl
  | ref =>
    cases ty <;> cases val <;> try exact False.elim h
    obtain ⟨_, hP⟩ := h
    rw [hP.2.2.2]
    rfl
  | slice =>
    cases ty <;> cases val <;> try exact False.elim h
    obtain ⟨_, _, hP⟩ := h
    rw [hP.2.2.2.2.2]
    rfl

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

/-- Unpacks one head-and-tail step of `Check.checkArgs`. -/
private theorem checkArgs_cons_view {ctx : Check.Ctx} {t : Ty} {ts : List Ty} {a : Atom}
    {as : List Atom} (checked : Check.checkArgs ctx (t :: ts) (a :: as) = .ok ()) :
    Check.atomTy ctx a = .ok t ∧ Check.checkArgs ctx ts as = .ok () := by
  simp only [Check.checkArgs, Check.expectAtom] at checked
  obtain ⟨_, hExpect, checkedRest⟩ := simExBind_ok checked
  obtain ⟨t', typed, same⟩ := simExBind_ok hExpect
  obtain rfl : t' = t := by
    cases hb : (t' == t) <;>
      simp only [hb, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, pure,
        Except.pure, reduceCtorEq] at same
    exact beq_iff_eq.1 hb
  exact ⟨typed, checkedRest⟩

/-- Unpacks one head-and-tail step of `List.mapM (Atom.eval width cells)`. -/
private theorem evalArgs_cons_view {width : Width} {cells : List Val} {a : Atom} {as : List Atom}
    {vals : List Val} (hVals : (a :: as).mapM (Atom.eval width cells) = some vals) :
    ∃ v vs,
      vals = v :: vs ∧
        (Atom.eval width cells a = some v ∧ as.mapM (Atom.eval width cells) = some vs) := by
  simp only [List.mapM_cons, bind, pure] at hVals
  cases hV : Atom.eval width cells a with
  | none => simp [hV] at hVals
  | some v =>
    cases hVs : as.mapM (Atom.eval width cells) with
    | none => simp [hV, hVs] at hVals
    | some vs =>
      simp only [hV, hVs, Option.bind_some, Option.some.injEq] at hVals
      exact ⟨v, vs, hVals.symm, rfl, rfl⟩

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
    have hValues := start.values
    cases tys with
    | nil =>
      simp only [List.mapM_nil, pure, Option.some.injEq] at hValues
      subst hValues
      exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, by simp, by simp [ArgsHold]⟩
    | cons _ _ => simp [paramClasses, except_bind_ok, pure, Except.pure] at classes
  | c :: cs, tys, a :: as, vals, alloc, after, fst, code, ops, start, lowered => by
    unfold argsWords at lowered
    obtain ⟨res₁, a₁, hBind₁⟩ := simBind_ok lowered
    obtain ⟨c₁, ws⟩ := res₁
    obtain ⟨res₂, a₂, hBind₂⟩ := simBind_ok hBind₁.2
    obtain ⟨c₂, wss⟩ := res₂
    obtain ⟨hPair, hAfter⟩ := M.pure_ok.1 hBind₂.2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
    subst hAfter
    obtain ⟨i, hClasses⟩ := start.classes
    obtain ⟨ctx, agrees, checked⟩ := start.checked
    cases tys with
    | nil => simp [paramClasses] at hClasses
    | cons t ts =>
      obtain ⟨c', cs', pc⟩ := paramClasses_cons_view hClasses
      obtain ⟨rfl, rfl⟩ := List.cons.inj pc.classesEq
      obtain ⟨typed, checkedRest⟩ := checkArgs_cons_view checked
      obtain ⟨v, vs, hVals⟩ := evalArgs_cons_view start.values
      obtain ⟨hValsEq, hEval⟩ := hVals
      subst hValsEq
      obtain ⟨fst₁, out₁⟩ :=
        argWords_holds (c := ⟨run, scope, alloc, st, fst⟩)
          ⟨start.inv, ⟨ctx, agrees, typed⟩, hEval.1⟩ hBind₁.1 pc.headOk
      have grows₁ := grows_argWords scope cCall c a alloc (c₁, ws) a₁ hBind₁.1
      obtain ⟨fst₂, out₂⟩ :=
        argsWords_holds
          ⟨(out₁.fresh.inv start.inv).realloc (start.inv.allocated.grow grows₁),
            ⟨ctx, agrees, checkedRest⟩, ⟨_, pc.tailOk⟩, hEval.2⟩
          hBind₂.1
      have grows₂ := grows_argsWords scope cCall cs as a₁ (c₂, wss) a₂ hBind₂.1
      have len : ws.length = c.wordCount := by simpa using argHolds_length out₁.holds
      exact
        ⟨fst₂, out₁.reach.seq out₂.reach, out₁.fresh.trans (out₂.fresh.mono grows₁.slots),
          fun op h n e =>
          (List.mem_append.1 h).elim
            (fun h => Nat.lt_of_lt_of_le (out₁.below op h n e) grows₂.slots) (out₂.below op · n e),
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
private structure EncodeRunOut (width : Width) (elem : Ty) (count start len : Nat) (old : Val)
    (bytes : List UInt8) (p : EncodeRunParts) : Prop where
  /-- the value is an aggregate of `p.elems` -/
  oldEq : old = .agg p.elems
  /-- `p.elems` has `count` elements -/
  elemsLen : p.elems.length = count
  /-- the slice elements encode to `p.bMid` -/
  encMid : Ty.encode width (.arr elem len) (.agg ((p.elems.drop start).take len)) = some p.bMid
  /-- the full bytes split into prefix, slice, and suffix -/
  bytesEq : bytes = p.bLeft ++ p.bMid ++ p.bRight
  /-- prefix byte length -/
  lenLeft : p.bLeft.length = start * elem.size width
  /-- slice byte length -/
  lenMid : p.bMid.length = len * elem.size width
  /-- replacing the slice elements replaces only `p.bMid` -/
  replace :
    ∀ new nb,
      new.length = len →
        Ty.encode width (.arr elem new.length) (.agg new) = some nb →
        Ty.encode width (.arr elem count)
            (.agg (p.elems.take start ++ new ++ p.elems.drop (start + len))) =
          some (p.bLeft ++ nb ++ p.bRight)

/-- An array's encoding is those of the elements before a run, of the run and of the elements
after it, and replacing the run's elements by as many others replaces the run's bytes. -/
private theorem Ty.encode_run {width : Width} {elem : Ty} {count start len : Nat} :
    ∀ {old : Val} {bytes : List UInt8},
      Ty.encode width (.arr elem count) old = some bytes →
        start + len ≤ count →
        ∃ p : EncodeRunParts, EncodeRunOut width elem count start len old bytes p := by
  intro old bytes enc fit
  obtain ⟨elems, hOld⟩ : ∃ elems, old = .agg elems := by
    cases hO : old <;> simp only [hO, Ty.encode, reduceCtorEq] at enc
    exact ⟨_, rfl⟩
  rw [hOld] at enc
  have hCount : elems.length = count := by
    simp only [Ty.encode] at enc
    split at enc <;>
      first
      | assumption
      | cases enc
  have split := List.take_append_drop start elems
  rw [← List.take_append_drop len (elems.drop start), List.drop_drop, ← List.append_assoc] at split
  simp only [Ty.encode, hCount, ↓reduceIte, Option.map_eq_some_iff] at enc
  obtain ⟨chunks, hMap, rfl⟩ := enc
  rw [← split, List.mapM_append, List.mapM_append] at hMap
  obtain ⟨vsAB, hAB, hRest⟩ := Option.bind_eq_some_iff.1 hMap
  obtain ⟨vsC, hC, hChunks⟩ := Option.bind_eq_some_iff.1 hRest
  obtain ⟨vsA, hA, hRestAB⟩ := Option.bind_eq_some_iff.1 hAB
  obtain ⟨vsB, hB, hABEq⟩ := Option.bind_eq_some_iff.1 hRestAB
  obtain rfl : vsA ++ vsB = vsAB := Option.some.inj hABEq
  obtain rfl : vsA ++ vsB ++ vsC = chunks := Option.some.inj hChunks
  have takeLen : (elems.take start).length = start := by
    simp
    omega
  have subLen : ((elems.drop start).take len).length = len := by
    simp
    omega
  have eA : Ty.encode width (.arr elem start) (.agg (elems.take start)) = some vsA.flatten := by
    simp [Ty.encode, takeLen, hA]
  have eB :
    Ty.encode width (.arr elem len) (.agg ((elems.drop start).take len)) = some vsB.flatten := by
    simp [Ty.encode, subLen, hB]
  have lenA := (Layout.roundTrip width _ _ _ eA).1
  have lenB := (Layout.roundTrip width _ _ _ eB).1
  simp only [Ty.size, Ty.shape] at lenA lenB
  refine
    ⟨⟨elems, vsA.flatten, vsB.flatten, vsC.flatten⟩, hOld, hCount, eB, by
      simp [List.flatten_append, List.append_assoc], lenA, lenB, fun new nb newLen encN => ?_⟩
  simp only [Ty.encode, ↓reduceIte, Option.map_eq_some_iff] at encN
  obtain ⟨vsN, hN, rfl⟩ := encN
  simp [Ty.encode, List.mapM_append, hA, hN, hC, List.flatten_append, List.append_assoc]
  omega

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

/-- Memory-access and enclosing-cell properties of a path run. This is proof-only evidence. -/
private structure RunAccessOut {width : Width} (run : Run width) (scope : Scope)
    (fst : Flat.State width.bits) (home : PathHome) (addr len : Nat) : Prop where
  /-- the run ends within the target address space -/
  fits : addr + len ≤ 2 ^ width.bits
  /-- the run is readable in Flat memory -/
  readable : fst.mem.readable addr len = true
  /-- when writable, the run is writable in Flat memory and allowed by `run.mayWrite` -/
  writable :
    home.writable = true →
      fst.mem.writable addr len = true ∧ ∀ a, addr ≤ a → a < addr + len → run.mayWrite a
  /-- an enclosing cell in `cellsOf` contains the run -/
  inCell :
    ∃ (root : MemRootData),
      (cellsOf run scope)[root.idx]? = some ⟨root.rootTy, .mem root.base, home.writable⟩ ∧
        root.base ≤ addr ∧ addr + len ≤ root.base + root.rootTy.size width

/-- A run of a place's bytes lies inside a cell, ends below `2 ^ bits` and is readable, and
writable where the run may write when the place may be written. -/
private theorem runAccess {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {path : Path} {home : PathHome} {runRange : Option (Nat × Nat)} {addr len : Nat},
      homeIn c.run c.scope path = some home →
        runIn width home.ty home.addr runRange = some (addr, len) →
        RunAccessOut c.run c.scope c.flatState home addr len := by
  intro path home runRange addr len h hr
  obtain ⟨ty₀, base, cellAndSel⟩ := homeIn_cell h
  have cell := (cellAt_index cellAndSel.1).2
  obtain ⟨lo₀, hi₀⟩ := selAddr_within width path.sel ty₀ base home.addr home.ty cellAndSel.2
  obtain ⟨lo₁, hi₁⟩ := runIn_within hr
  obtain ⟨fits, readable, writable⟩ :=
    inv.spans _ (List.mem_of_getElem? cell) ⟨base, ty₀.size width, home.writable⟩ rfl
  simp only at fits readable writable
  have within : addr - base + len ≤ ty₀.size width := by omega
  have r := readable_within readable within
  have wr := fun w => writable_within (writable w).1 within
  rw [show base + (addr - base) = addr by omega] at r wr
  exact
    ⟨by omega, r, fun w =>
      ⟨wr w, fun a _ _ =>
        (writable w).2 a
          (by
            simp only [Span.contains, Bool.and_eq_true, decide_eq_true_eq]
            omega)⟩,
      ⟨⟨_, ty₀, base⟩, cell, by
        dsimp only
        omega, by
        dsimp only
        omega⟩⟩

/-- Memory holds bytes read from a run of a place's bytes, at the run's first byte as a word
holds it, and they may be accessed as the place may. -/
private theorem holdsRun {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {path : Path} {home : PathHome} {runRange : Option (Nat × Nat)} {addr len : Nat}
      {bytes : List UInt8} {exclusive : Bool},
      homeIn c.run c.scope path = some home →
        runIn width home.ty home.addr runRange = some (addr, len) →
        c.flatState.mem.readBytes addr len = bytes →
        bytes.length = len →
        (!exclusive || home.writable) = true →
        holdsBytes c.flatState.mem (addr % 2 ^ width.bits) bytes exclusive = true := by
  intro path home runRange addr len bytes exclusive homeEq runEq read blen writable
  have acc := runAccess inv homeEq runEq
  rcases Nat.eq_zero_or_pos len with hZero | pos
  · have hNil := List.eq_nil_of_length_eq_zero (blen.trans hZero)
    simp [hNil, holdsBytes, Memory.readBytes, Memory.readable, Memory.writable]
  have hFits := acc.fits
  rw [Nat.mod_eq_of_lt (by omega)]
  simp only [holdsBytes, blen, read, beq_self_eq_true, Bool.true_and]
  cases hEx : exclusive
  · exact acc.readable
  · exact (acc.writable (by simpa [hEx] using writable)).1

/-- An address and a size that end at most at `2 ^ bits` end there with the address taken
modulo `2 ^ bits`. -/
private theorem mod_add_le {a size n : Nat} (h : a + size ≤ 2 ^ n) : a % 2 ^ n + size ≤ 2 ^ n := by
  rcases Nat.eq_zero_or_pos size with rfl | pos
  · exact Nat.le_of_lt (by simpa using Nat.mod_lt a (Nat.two_pow_pos n))
  · rw [Nat.mod_eq_of_lt (by omega)]
    exact h

/-- `argSpan` produces the Flat span of a by-reference argument whose path and run resolve. -/
private theorem argSpan_some {width : Width} {homeOf : Path → Option PathHome} {ty : Ty}
    {val : Val} :
    ∀ {path : Path} {home : PathHome} {runRange : Option (Nat × Nat)} {addr len : Nat}
      {exclusive : Bool},
      homeOf path = some home →
        runIn width home.ty home.addr runRange = some (addr, len) →
        (!exclusive || home.writable) = true →
        ty.isByRef = true →
        ty.isExclusive = exclusive →
        Borrow.NoAlias.Span.ofVal val = some ⟨path, runRange⟩ →
        argSpan width homeOf ty val = some ⟨addr % 2 ^ width.bits, len, exclusive⟩ := by
  intro path home runRange addr len exclusive homeEq runEq writable isRef exEq valSpan
  simp only [argSpan, isRef, exEq, valSpan, spanIn, homeEq, runEq, writable, ↓reduceIte,
    Option.bind_some, Option.map_some]

/-- A single-word value argument passes itself and satisfies `paramView`. -/
private theorem paramView_word {width : Width} {c : InvStateCtx width} {cCall : Bool}
    {cls : ParamClass} {ty : Ty} {val : Val} :
    ∀ {size : Nat} {words : List Nat},
      ParamClassWord width ty cls size →
        ArgHolds width (homeIn c.run c.scope) cCall cls ty val words →
        ∃ p,
          c.state.passArg ty val = some p ∧
            paramView width c.flatState.mem cls ty p words =
              ⟨true, argSpan width (homeIn c.run c.scope) ty val⟩ := by
  intro size words clsWord h
  rw [clsWord.clsEq] at h ⊢
  obtain ⟨bytes, wv⟩ := argHolds_word_view (env := ⟨width, homeIn c.run c.scope, cCall, words⟩) h
  dsimp only at wv
  have enc := wv.enc
  have len := wv.len
  rw [wv.wordsEq]
  refine ⟨val, by simp [State.passArg, clsWord.byVal], ?_⟩
  have lt := bytesToNat_lt bytes
  rw [len, show (256 : Nat) ^ size = 2 ^ (8 * size) by rw [Nat.pow_mul]] at lt
  have leBits : 8 * size ≤ width.bits := by
    have hSmall := clsWord.small
    have : 8 * width.bytes = width.bits := by
      rcases width.valid with h | h <;> simp [Width.bytes, h]
    omega
  by_cases hc : width.bits = 64 ∧ cCall ∧ (ty = .scalar .i32 ∨ ty = .scalar .u32)
  · have ⟨hBits, _, hTyCases⟩ := hc
    have sz4 : size = 4 := by
      rcases hTyCases with hTy | hTy <;>
        simpa [hTy, Ty.size, Ty.shape, Scalar.bytes, Width.bytes, hBits] using clsWord.sizeEq.symm
    rw [sz4] at lt ⊢
    simp [paramView, enc, hc, word_mod32 hBits (.inl rfl) (by omega), argSpan, clsWord.byVal]
  · simp [paramView, enc, hc, Nat.mod_eq_of_lt lt, argSpan, clsWord.byVal]

/-- A two-word wide scalar argument passes itself and satisfies `paramView`. -/
private theorem paramView_wide {width : Width} {c : InvStateCtx width} {cCall : Bool}
    {cls : ParamClass} {ty : Ty} {val : Val} :
    ∀ {s : Scalar} {words : List Nat},
      cls = .wide →
        ParamClassWide width ty s →
        ArgHolds width (homeIn c.run c.scope) cCall cls ty val words →
        ∃ p,
          c.state.passArg ty val = some p ∧
            paramView width c.flatState.mem cls ty p words =
              ⟨true, argSpan width (homeIn c.run c.scope) ty val⟩ := by
  intro s words clsEq clsWide h
  rw [clsEq] at h ⊢
  obtain ⟨bytes, wv⟩ := argHolds_wide_view (env := ⟨width, homeIn c.run c.scope, cCall, words⟩) h
  dsimp only at wv
  have enc := wv.enc
  have len := wv.len
  have lt8 := wv.lt8
  rw [wv.wordsEq]
  refine ⟨val, by simp [State.passArg, clsWide.byVal], ?_⟩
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

/-- A reference argument passes its target value and satisfies `paramView`. -/
private theorem paramView_ref {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {cCall : Bool} {cls : ParamClass} {ty : Ty} {val : Val} {words : List Nat} {ex : Bool}
      {target : Ty},
      ArgHolds width (homeIn c.run c.scope) cCall cls ty val words →
        ParamClassRef ty cls ex target →
        ∃ p,
          c.state.passArg ty val = some p ∧
            paramView width c.flatState.mem cls ty p words =
              ⟨true, argSpan width (homeIn c.run c.scope) ty val⟩ := by
  intro cCall cls ty val words ex target h clsRef
  rw [clsRef.clsEq, clsRef.tyEq] at h ⊢
  cases hVal : val with
  | ref path =>
    rw [hVal] at h
    obtain ⟨home, hh, hP⟩ := h
    have hty := hP.1
    have w := hP.2.1
    rw [hP.2.2]
    obtain ⟨old, bytes, pv⟩ := Inv.pathValue_view (ctx := c) inv hh
    have fits := pv.fits
    have enc := pv.enc
    have read := pv.read
    simp only [hty] at fits enc read
    rw [Ty.encodeIn_eq width _ _ clsRef.noRef] at enc
    have blen := (Layout.roundTrip width _ _ _ enc).1
    have hr : runIn width home.ty home.addr none = some (home.addr, target.size width) := by
      simp [runIn, hty]
    have span := argSpan_some (ty := .ref ex target) (val := .ref path) hh hr w rfl rfl rfl
    refine ⟨old, by simp [State.passArg, Ty.isByRef, pv.get], ?_⟩
    simp only [paramView, enc, span, ParamView.mk.injEq, blen, and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact
      ⟨holdsRun inv hh hr
          (by
            rw [← blen]
            exact read)
          blen w,
        mod_add_le fits⟩
  | _ =>
    rw [hVal] at h
    simp only [ArgHolds] at h

/-- A slice argument passes its element subrange and satisfies `paramView`. -/
private theorem paramView_slice {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {cCall : Bool} {cls : ParamClass} {ty : Ty} {val : Val} {words : List Nat} {ex : Bool}
      {elem : Ty},
      ArgHolds width (homeIn c.run c.scope) cCall cls ty val words →
        ParamClassSlice ty cls ex elem →
        ∃ p,
          c.state.passArg ty val = some p ∧
            paramView width c.flatState.mem cls ty p words =
              ⟨true, argSpan width (homeIn c.run c.scope) ty val⟩ := by
  intro cCall cls ty val words ex elem h clsSlice
  rw [clsSlice.clsEq, clsSlice.tyEq] at h ⊢
  cases hVal : val with
  | slice array start len =>
    rw [hVal] at h
    obtain ⟨home, count, hP⟩ := h
    have hh := hP.1
    have hty := hP.2.1
    have fit := hP.2.2.1
    have w := hP.2.2.2.1
    rw [hP.2.2.2.2.2]
    obtain ⟨old, bytes, pv⟩ := Inv.pathValue_view (ctx := c) inv hh
    have fits := pv.fits
    have enc := pv.enc
    have read := pv.read
    simp only [hty, Ty.size, Ty.shape] at fits enc read
    rw [Ty.encodeIn_eq width _ _ (by simpa [Lower.Ty.holdsRef] using clsSlice.noRef)] at enc
    obtain ⟨parts, runOut⟩ := Ty.encode_run enc fit
    have hBytes : bytes = parts.bLeft ++ parts.bMid ++ parts.bRight := runOut.bytesEq
    have hr :
      runIn width home.ty home.addr (some (start, len)) =
        some (home.addr + start * elem.size width, len * elem.size width) := by
      simp [runIn, hty, fit]
    have span :=
      argSpan_some (ty := .slice ex elem) (val := .slice array start len) hh hr w rfl rfl rfl
    refine
      ⟨.agg ((parts.elems.drop start).take len), by
        simp [State.passArg, Ty.isByRef, pv.get, runOut.oldEq], ?_⟩
    have hLen : ((parts.elems.drop start).take len).length = len := by
      simp only [List.length_take, List.length_drop, runOut.elemsLen]
      omega
    simp only [paramView, hLen, runOut.encMid, span, ParamView.mk.injEq, runOut.lenMid,
      beq_self_eq_true, Bool.true_and, and_true, Bool.and_eq_true, decide_eq_true_eq]
    have hMul := Nat.mul_le_mul_right (Ty.size width elem) fit
    have hReadPart :=
      readBytes_part (mem := c.flatState.mem) (addr := home.addr) (pre := parts.bLeft) (part :=
        parts.bMid) (post := parts.bRight) (by simpa only [hBytes] using read)
    rw [runOut.lenLeft, runOut.lenMid] at hReadPart
    exact
      ⟨holdsRun inv hh hr hReadPart runOut.lenMid w,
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
private theorem paramView_holds {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {index : Nat} {cCall : Bool} {cls : ParamClass} {ty : Ty} {val : Val} {words : List Nat},
      ParamClass.ofTy width index ty = .ok cls →
        ArgHolds width (homeIn c.run c.scope) cCall cls ty val words →
        ∃ p,
          c.state.passArg ty val = some p ∧
            paramView width c.flatState.mem cls ty p words =
              ⟨true, argSpan width (homeIn c.run c.scope) ty val⟩ := by
  intro index cCall cls ty val words classOk h
  rcases ofTy_class classOk with ⟨hCls, hUnit⟩ | ⟨size, clsWord⟩ | ⟨hCls, s, clsWide⟩ |
    ⟨ex, target, clsRef⟩ | ⟨ex, elem, clsSlice⟩
  · rw [hCls, hUnit] at h ⊢
    rw [h.1, h.2]
    exact ⟨_, rfl, by simp [paramView, argSpan, Ty.isByRef]⟩
  · exact paramView_word clsWord h
  · exact paramView_wide hCls clsWide h
  · exact paramView_ref inv h clsRef
  · exact paramView_slice inv h clsSlice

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
    obtain ⟨p, hp, view⟩ := paramView_holds inv pc.headOk here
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

/-- Two resolved runs in distinct cells of `cellsOf` share no byte when at least one cell is
writable. -/
private theorem spanIn_apart_diff_cells {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {spanA spanB : Borrow.NoAlias.Span} {exA exB : Bool} {homeA homeB : PathHome}
      {addrA lenA addrB lenB : Nat},
      homeIn c.run c.scope spanA.path = some homeA →
        homeIn c.run c.scope spanB.path = some homeB →
        runIn width homeA.ty homeA.addr spanA.run = some (addrA, lenA) →
        runIn width homeB.ty homeB.addr spanB.run = some (addrB, lenB) →
        spanA.path.root ≠ spanB.path.root →
        (!exA || homeA.writable) = true →
        (!exB || homeB.writable) = true →
        (exA || exB) = true →
        0 < lenA → 0 < lenB → addrA + lenA ≤ addrB ∨ addrB + lenB ≤ addrA := by
  intro spanA spanB exA exB homeA homeB addrA lenA addrB lenB homeAEq homeBEq runA runB hDiff wa wb
    ex hPosA hPosB
  obtain ⟨tya, basa, hCellA⟩ := homeIn_cell homeAEq
  obtain ⟨tyb, basb, hCellB⟩ := homeIn_cell homeBEq
  obtain ⟨_, ia⟩ := cellAt_index hCellA.1
  obtain ⟨_, ib⟩ := cellAt_index hCellB.1
  have hSelA := selAddr_within width spanA.path.sel tya basa homeA.addr homeA.ty hCellA.2
  have hSelB := selAddr_within width spanB.path.sel tyb basb homeB.addr homeB.ty hCellB.2
  have hRunA := runIn_within runA
  have hRunB := runIn_within runB
  have hApart :=
    inv.apart ((cellsOf c.run c.scope).length - 1 - spanA.path.root)
      ((cellsOf c.run c.scope).length - 1 - spanB.path.root) (by omega)
      ⟨basa, tya.size width, homeA.writable⟩ ⟨basb, tyb.size width, homeB.writable⟩
      (by
        rw [ia]
        rfl)
      (by
        rw [ib]
        rfl)
      (by
        cases hEA : exA <;> cases hEB : exB <;>
          simp only [hEA, hEB, Bool.not_true, Bool.false_or] at wa wb ex ⊢
        · contradiction
        · rw [Bool.or_eq_true]
          exact .inr wb
        · rw [Bool.or_eq_true]
          exact .inl wa
        · rw [Bool.or_eq_true]
          exact .inl wa)
  simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hApart
  omega

/-- Two spans of a call's arguments, of which one is exclusive and which do not overlap in Core,
share no byte. -/
private theorem spanIn_apart {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {spanA spanB : Borrow.NoAlias.Span} {exA exB : Bool} {flatA flatB : Span},
      spanIn width (homeIn c.run c.scope) exA spanA = some flatA →
        spanIn width (homeIn c.run c.scope) exB spanB = some flatB →
        (!(exA || exB) || !spanA.overlaps spanB) = true →
        (exA || exB) = true → flatA.disjoint flatB = true := by
  intro spanA spanB exA exB flatA flatB mapA mapB no ex
  obtain ⟨homeA, hA, ha⟩ := Option.bind_eq_some_iff.1 mapA
  obtain ⟨homeB, hB, hb⟩ := Option.bind_eq_some_iff.1 mapB
  split at ha <;> try cases ha
  split at hb <;> try cases hb
  next wa wb =>
    obtain ⟨pA, ra, hFlatA⟩ := Option.map_eq_some_iff.1 ha
    obtain ⟨la, na⟩ := pA
    obtain ⟨pB, rb, hFlatB⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨lb, nb⟩ := pB
    rw [← hFlatA, ← hFlatB]
    have fa := (runAccess inv hA ra).fits
    have fb := (runAccess inv hB rb).fits
    simp only [ex, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at no
    rcases Nat.eq_zero_or_pos na with rfl | pa
    · simp [Span.disjoint]
    rcases Nat.eq_zero_or_pos nb with rfl | pb
    · simp [Span.disjoint]
    simp only [Span.disjoint, Nat.mod_eq_of_lt (show la < 2 ^ width.bits by omega),
      Nat.mod_eq_of_lt (show lb < 2 ^ width.bits by omega), Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    by_cases same : spanA.path.root = spanB.path.root
    · obtain ⟨tya, basa, hCellA⟩ := homeIn_cell hA
      obtain ⟨tyb, basb, hCellB⟩ := homeIn_cell hB
      have cellA := hCellA.1
      rw [same, hCellB.1] at cellA
      obtain ⟨rfl, rfl, -⟩ := by
        simpa only [Option.some.injEq, Cell.mk.injEq, Place.mem.injEq] using cellA
      simp only [Borrow.NoAlias.Span.overlaps, same, beq_self_eq_true, Bool.true_and] at no
      have hDisj :=
        SpanAt.apart (locA := ⟨spanA, la, na⟩) (locB := ⟨spanB, lb, nb⟩)
          ⟨⟨⟨_, _, hCellA.2, ra⟩⟩, ⟨⟨_, _, hCellB.2, rb⟩⟩, no⟩
      dsimp only at hDisj
      omega
    · have hDisj := spanIn_apart_diff_cells inv hA hB ra rb same wa wb ex pa pb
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
  obtain ⟨p, hr, hFlat⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨lo, len⟩ := p
  have acc := runAccess inv hh hr
  obtain ⟨root, hCell, hBounds⟩ := acc.inCell
  rw [← hFlat]
  refine ⟨rfl, fun pos => ⟨_, _, List.mem_of_getElem? hCell, rfl, ?_, ?_⟩⟩
  · have hFits : lo + len ≤ 2 ^ width.bits := acc.fits
    have hPos : 0 < len := pos
    show root.base ≤ lo % 2 ^ width.bits
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hBounds.1
  · have hFits : lo + len ≤ 2 ^ width.bits := acc.fits
    have hPos : 0 < len := pos
    show lo % 2 ^ width.bits + len ≤ root.base + root.rootTy.size width
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hBounds.2

/-- A call's arguments' words take as many words as their classes. -/
private theorem argsHold_length {width : Width} {homeOf : Path → Option PathHome} {cCall : Bool} :
    ∀ {classes : List ParamClass} {tys : List Ty} {vals : List Val} {ws : List Nat},
      ArgsHold width homeOf cCall classes tys vals ws → ws.length = (classes.map (·.wordCount)).sum
  | [], [], [], _, h => by
    cases h
    rfl
  | c :: _, _ :: _, _ :: _, ws, ⟨here, rest⟩ => by
    have hHere := argHolds_length here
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

/-- Every argument span lies apart from a hidden result buffer that shares no byte with any cell. -/
private theorem argSpan_disjoint_hidden {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {tys : List Ty} {vals : List Val} {addr bytes : Nat} {sp : Span},
      (∀ cell ∈ cellsOf c.run c.scope,
          ∀ s, cell.span width = some s → s.disjoint ⟨addr, bytes, true⟩ = true) →
        sp ∈ argSpans width (homeIn c.run c.scope) tys vals →
        sp.disjoint ⟨addr, bytes, true⟩ = true := by
  intro tys vals addr bytes sp apartCells hMem
  rw [argSpans_filterMap] at hMem
  obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 hMem
  obtain ⟨-, inCell⟩ := spanIn_cell (q := ⟨c, p.2, p.1, sp⟩) inv hp
  rcases Nat.eq_zero_or_pos sp.len with zero | pos
  · simp [Span.disjoint, zero]
  obtain ⟨cell, cs, cellOut⟩ := inCell pos
  have hDisj := apartCells cell cellOut.mem cs cellOut.spanEq
  have hLo : cs.addr ≤ sp.addr := cellOut.loLe
  have hHi : sp.addr + sp.len ≤ cs.addr + cs.len := cellOut.hiLe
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
    exact spanIn_apart inv hS hT no (by simpa [eS, eT] using ex)
  refine ⟨passed, hp, ?_⟩
  simp only [callView, CallView.mk.injEq]
  have hidden := req.hidden
  unfold HiddenWords at hidden
  cases hRes : call.conv.result with
  | hidden bytes =>
    rw [hRes] at hidden
    obtain ⟨h, hWords, hBuf⟩ := hidden
    rw [hWords]
    simp only [paramWords, hiddenSpan, hRes, List.singleton_append, List.drop_succ_cons,
      List.drop_zero, view, Option.toList_some, hBuf.2.1, List.length_cons, Convention.argWords,
      len, Bool.and_true, beq_iff_eq, Bool.and_eq_true] at len ⊢
    refine
      ⟨⟨⟨by omega, trivial, by simpa using hBuf.1⟩,
          exclusiveApart_of_pairwise
            (List.pairwise_append.2 ⟨pairs, by simp, fun S hS T hT _ => ?_⟩)⟩,
        trivial⟩
    simp only [List.mem_singleton] at hT
    subst hT
    exact argSpan_disjoint_hidden inv hBuf.2.2 hS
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

/-- Folding one exclusive span into `copyBack` writes its bytes directly at the unwrapped address. -/
private theorem copyBack_write {width : Width} {c : InvStateCtx width}
    (inv : Inv c.run c.scope c.alloc c.state c.flatState) :
    ∀ {path : Path} {home : PathHome} {runRange : Option (Nat × Nat)} {addr len : Nat}
      {calleeMem : Memory} {bytes : List UInt8} {spans : List Span},
      homeIn c.run c.scope path = some home →
        runIn width home.ty home.addr runRange = some (addr, len) →
        bytes.length = len →
        calleeMem.readBytes (addr % 2 ^ width.bits) bytes.length = bytes →
        copyBack calleeMem (⟨addr % 2 ^ width.bits, len, true⟩ :: spans) c.flatState.mem =
          copyBack calleeMem spans (c.flatState.mem.writeBytes addr bytes) := by
  intro path home runRange addr len calleeMem bytes spans homeEq runEq blen readCallee
  rw [copyBack, List.foldl_cons, ← copyBack]
  dsimp only
  have hFits := (runAccess inv homeEq runEq).fits
  rw [ite_eq_left rfl, ← blen, readCallee, writeBytes_mod blen hFits]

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

/-- Writing one exclusive reference final value advances `Inv` and consumes its span in
`copyBack`. -/
private theorem writeBack_ref_step {width : Width} {ctx : WriteBackCtx width} {st stNext : State}
    {fst : Flat.State width.bits} :
    ∀ {target : Ty} {path : Path} {home : PathHome} {finalVal : Val} {bytes : List UInt8}
      {spans : List Span},
      Inv ctx.run ctx.scope ctx.alloc st fst →
        homeIn ctx.run ctx.scope path = some home →
        home.ty = target →
        home.writable = true →
        Lower.Ty.holdsRef target = false →
        target.encode width finalVal = some bytes →
        ctx.calleeMem.readBytes (home.addr % 2 ^ width.bits) bytes.length = bytes →
        st.set path finalVal = some stNext →
        Inv ctx.run ctx.scope ctx.alloc stNext
            { fst with mem := fst.mem.writeBytes home.addr bytes } ∧
          copyBack ctx.calleeMem (⟨home.addr % 2 ^ width.bits, target.size width, true⟩ :: spans)
              fst.mem =
            copyBack ctx.calleeMem spans (fst.mem.writeBytes home.addr bytes) := by
  intro target path home finalVal bytes spans inv hHomeEq hHomeTy hWr hNoRef hEncF readCallee
    setPath
  cases hHome : home with
  | mk addr hty_f wr =>
    rw [hHome] at hHomeTy hHomeEq hWr
    dsimp only at hHomeTy hWr ⊢
    subst hWr
    subst hty_f
    obtain ⟨old, oldBytes, pv⟩ :=
      Inv.pathValue_view (ctx := ⟨ctx.run, ctx.scope, ctx.alloc, st, fst⟩) inv hHomeEq
    have oldEnc := pv.enc
    simp only [Ty.encodeIn_eq width _ _ hNoRef] at oldEnc
    have lenNew := (Layout.roundTrip width _ _ _ hEncF).1
    have lenOld := (Layout.roundTrip width _ _ _ oldEnc).1
    obtain ⟨st₂, set₂, inv₂⟩ :=
      inv.writePath (w := ⟨addr, old, finalVal, [], oldBytes, bytes, []⟩)
        ⟨hHomeEq, hNoRef, pv.get, by simpa only [List.nil_append, List.append_nil] using oldEnc, by
          simpa only [List.nil_append, List.append_nil] using hEncF, by
          dsimp only
          omega⟩
    rw [setPath] at set₂
    cases set₂
    have hr : runIn width target addr none = some (addr, target.size width) := by simp [runIn]
    have hCopy :=
      copyBack_write (c := ⟨ctx.run, ctx.scope, ctx.alloc, st, fst⟩) (spans := spans) inv hHomeEq hr
        lenNew (by simpa [hHome] using readCallee)
    exact ⟨by simpa only [List.length_nil, Nat.add_zero] using inv₂, hCopy⟩

/-- Writing one exclusive slice final value advances `Inv` and consumes its span in `copyBack`. -/
private theorem writeBack_slice_step {width : Width} {ctx : WriteBackCtx width} {st stNext : State}
    {fst : Flat.State width.bits} :
    ∀ {elem : Ty} {count start len : Nat} {array : Path} {home : PathHome} {newElems : List Val}
      {bytes : List UInt8} {spans : List Span},
      Inv ctx.run ctx.scope ctx.alloc st fst →
        homeIn ctx.run ctx.scope array = some home →
        home.ty = .arr elem count →
        start + len ≤ count →
        home.writable = true →
        Lower.Ty.holdsRef elem = false →
        Ty.encode width (.arr elem newElems.length) (.agg newElems) = some bytes →
        ctx.calleeMem.readBytes ((home.addr + start * elem.size width) % 2 ^ width.bits)
            bytes.length =
          bytes →
        st.writeArg (Val.slice array start len) (.agg newElems) = some stNext →
        Inv ctx.run ctx.scope ctx.alloc stNext
            { fst with mem := fst.mem.writeBytes (home.addr + start * elem.size width) bytes } ∧
          copyBack ctx.calleeMem
              (⟨(home.addr + start * elem.size width) % 2 ^ width.bits, len * elem.size width,
                  true⟩ ::
                spans)
              fst.mem =
            copyBack ctx.calleeMem spans
              (fst.mem.writeBytes (home.addr + start * elem.size width) bytes) := by
  intro elem count start len array home newElems bytes spans inv hHomeEq hHomeTy fit hWr noRef
    encFinal readCallee writeSlice
  cases hHome : home with
  | mk addr hty_f wr =>
    rw [hHome] at hHomeTy hHomeEq hWr
    dsimp only at hHomeTy hWr ⊢
    subst hWr hHomeTy
    obtain ⟨old, oldBytes, pv⟩ :=
      Inv.pathValue_view (ctx := ⟨ctx.run, ctx.scope, ctx.alloc, st, fst⟩) inv hHomeEq
    have get := pv.get
    have oldEnc := pv.enc
    have noRefArr : Lower.Ty.holdsRef (.arr elem count) = false := by
      simpa [Lower.Ty.holdsRef] using noRef
    simp only [Ty.encodeIn_eq width _ _ noRefArr] at oldEnc
    obtain ⟨parts, runOut⟩ := Ty.encode_run oldEnc fit
    have hLenLeft := runOut.lenLeft
    have hLenMid := runOut.lenMid
    rw [show old = .agg parts.elems from runOut.oldEq] at get oldEnc
    rw [show oldBytes = parts.bLeft ++ parts.bMid ++ parts.bRight from runOut.bytesEq] at oldEnc
    simp only [State.writeArg, get] at writeSlice
    split at writeSlice <;> try cases writeSlice
    next
      newLen =>
      have lenNew : bytes.length = len * elem.size width := by
        simpa [Ty.size, Ty.shape, newLen] using (Layout.roundTrip width _ _ _ encFinal).1
      obtain ⟨st₂, set₂, inv₂⟩ :=
        inv.writePath (w :=
          ⟨addr, .agg parts.elems, _, parts.bLeft, parts.bMid, bytes, parts.bRight⟩)
          ⟨hHomeEq, noRefArr, get, oldEnc, runOut.replace newElems bytes newLen encFinal,
            show bytes.length = parts.bMid.length by omega⟩
      rw [writeSlice] at set₂
      cases set₂
      have hr :
        runIn width (.arr elem count) addr (some (start, len)) =
          some (addr + start * elem.size width, len * elem.size width) := by
        simp [runIn, fit]
      have hCopy :=
        copyBack_write (c := ⟨ctx.run, ctx.scope, ctx.alloc, st, fst⟩) (spans := spans) inv hHomeEq
          hr lenNew (by simpa [hHome] using readCallee)
      rw [hLenLeft] at inv₂
      exact ⟨inv₂, hCopy⟩

/-- Reference-parameter head step for `writeBack_inv`. -/
private theorem writeBack_inv_ref {width : Width} {ctx : WriteBackCtx width} {st stAfter : State}
    {fst : Flat.State width.bits} :
    ∀ {ty : Ty} {tys : List Ty} {val : Val} {vals finals : List Val} {cls : ParamClass}
      {headWords : List Nat} {ex : Bool} {target : Ty},
      Inv ctx.run ctx.scope ctx.alloc st fst →
        ArgHolds width (homeIn ctx.run ctx.scope) ctx.cCall cls ty val headWords →
        ArgsOk width (homeIn ctx.run ctx.scope) ctx.cCall tys vals →
        finalsRepresent width ctx.calleeMem (ty :: tys)
            (argSpans width (homeIn ctx.run ctx.scope) (ty :: tys) (val :: vals) ++ ctx.extra)
            finals =
          true →
        st.writeBack (ty :: tys) (val :: vals) finals = some stAfter →
        ParamClassRef ty cls ex target →
        (∀ {finals' : List Val} {st₁ : State} {F₁ : Flat.State width.bits},
          Inv ctx.run ctx.scope ctx.alloc st₁ F₁ →
            ArgsOk width (homeIn ctx.run ctx.scope) ctx.cCall tys vals →
            finalsRepresent width ctx.calleeMem tys
                (argSpans width (homeIn ctx.run ctx.scope) tys vals ++ ctx.extra) finals' =
              true →
            st₁.writeBack tys vals finals' = some stAfter →
            Inv ctx.run ctx.scope ctx.alloc stAfter
              { F₁ with
                mem :=
                  copyBack ctx.calleeMem (argSpans width (homeIn ctx.run ctx.scope) tys vals)
                    F₁.mem }) →
        Inv ctx.run ctx.scope ctx.alloc stAfter
          { fst with
            mem :=
              copyBack ctx.calleeMem
                (argSpans width (homeIn ctx.run ctx.scope) (ty :: tys) (val :: vals))
                fst.mem } := by
  intro ty tys val vals finals cls headWords ex target inv here restOk reps back clsRef tailStep
  rw [clsRef.clsEq, clsRef.tyEq] at here
  rw [clsRef.tyEq] at reps back ⊢
  cases hVal : val with
  | ref path =>
    rw [hVal] at here reps back
    obtain ⟨home, hh, hP⟩ := here
    have hty := hP.1
    have w := hP.2.1
    have hr : runIn width home.ty home.addr none = some (home.addr, target.size width) := by
      simp [runIn, hty]
    have span := argSpan_some (ty := .ref ex target) (val := .ref path) hh hr w rfl rfl rfl
    simp only [argSpans, span, Option.toList_some, List.cons_append, List.nil_append,
      finalsRepresent, State.writeBack, Ty.isExclusive] at reps back ⊢
    cases ex
    · simpa only [copyBack, List.foldl_cons, Bool.false_eq_true, ↓reduceIte] using
        tailStep inv restOk reps back
    simp only [Bool.not_true, Bool.false_or] at w
    cases hFin : finals with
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
          obtain ⟨inv₂, hCopy⟩ := writeBack_ref_step inv hh hty w clsRef.noRef encF enc set
          rw [hCopy]
          exact tailStep inv₂ restOk reps back
  | _ =>
    rw [hVal] at here
    simp only [ArgHolds] at here

/-- Slice-parameter head step for `writeBack_inv`. -/
private theorem writeBack_inv_slice {width : Width} {ctx : WriteBackCtx width} {st stAfter : State}
    {fst : Flat.State width.bits} :
    ∀ {ty : Ty} {tys : List Ty} {val : Val} {vals finals : List Val} {cls : ParamClass}
      {headWords : List Nat} {ex : Bool} {elem : Ty},
      Inv ctx.run ctx.scope ctx.alloc st fst →
        ArgHolds width (homeIn ctx.run ctx.scope) ctx.cCall cls ty val headWords →
        ArgsOk width (homeIn ctx.run ctx.scope) ctx.cCall tys vals →
        finalsRepresent width ctx.calleeMem (ty :: tys)
            (argSpans width (homeIn ctx.run ctx.scope) (ty :: tys) (val :: vals) ++ ctx.extra)
            finals =
          true →
        st.writeBack (ty :: tys) (val :: vals) finals = some stAfter →
        ParamClassSlice ty cls ex elem →
        (∀ {finals' : List Val} {st₁ : State} {F₁ : Flat.State width.bits},
          Inv ctx.run ctx.scope ctx.alloc st₁ F₁ →
            ArgsOk width (homeIn ctx.run ctx.scope) ctx.cCall tys vals →
            finalsRepresent width ctx.calleeMem tys
                (argSpans width (homeIn ctx.run ctx.scope) tys vals ++ ctx.extra) finals' =
              true →
            st₁.writeBack tys vals finals' = some stAfter →
            Inv ctx.run ctx.scope ctx.alloc stAfter
              { F₁ with
                mem :=
                  copyBack ctx.calleeMem (argSpans width (homeIn ctx.run ctx.scope) tys vals)
                    F₁.mem }) →
        Inv ctx.run ctx.scope ctx.alloc stAfter
          { fst with
            mem :=
              copyBack ctx.calleeMem
                (argSpans width (homeIn ctx.run ctx.scope) (ty :: tys) (val :: vals))
                fst.mem } := by
  intro ty tys val vals finals cls headWords ex elem inv here restOk reps back clsSlice tailStep
  rw [clsSlice.clsEq, clsSlice.tyEq] at here
  rw [clsSlice.tyEq] at reps back ⊢
  cases hVal : val with
  | slice array start len =>
    rw [hVal] at here reps back
    obtain ⟨home, count, hP⟩ := here
    have hh := hP.1
    have hty := hP.2.1
    have fit := hP.2.2.1
    have w := hP.2.2.2.1
    have hr :
      runIn width home.ty home.addr (some (start, len)) =
        some (home.addr + start * elem.size width, len * elem.size width) := by
      simp [runIn, hty, fit]
    have span :=
      argSpan_some (ty := .slice ex elem) (val := .slice array start len) hh hr w rfl rfl rfl
    simp only [argSpans, span, Option.toList_some, List.cons_append, List.nil_append,
      finalsRepresent, State.writeBack, Ty.isExclusive] at reps back ⊢
    cases ex
    · simpa only [copyBack, List.foldl_cons, Bool.false_eq_true, ↓reduceIte] using
        tailStep inv restOk reps back
    simp only [Bool.not_true, Bool.false_or] at w
    cases hFin : finals with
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
          obtain ⟨inv₂, hCopy⟩ := writeBack_slice_step inv hh hty fit w clsSlice.noRef encF enc set
          rw [hCopy]
          exact tailStep inv₂ restOk reps back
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
            finalsRepresent width ctx.calleeMem tys sp finals :=
        fun sp => by
        cases ty <;>
          first
          | rfl
          | cases byRef
      simp only [State.writeBack, exF, Bool.false_eq_true, ↓reduceIte, argSpans, argSpan, byRef,
        Option.toList_none, List.nil_append, repsTail] at reps back ⊢
      exact writeBack_inv tys vs finals inv restOk reps back
    rcases ofTy_class classOk with ⟨-, rfl⟩ | ⟨_, clsWord⟩ | ⟨rfl, _, clsWide⟩ |
      ⟨ex, target, clsRef⟩ | ⟨ex, elem, clsSlice⟩
    · exact absurd rfl byRef
    · exact absurd clsWord.byVal byRef
    · exact absurd clsWide.byVal byRef
    · exact
        writeBack_inv_ref inv here restOk reps back clsRef fun {finals' st₁ F₁} =>
          writeBack_inv tys vs finals'
    · exact
        writeBack_inv_slice inv here restOk reps back clsSlice fun {finals' st₁ F₁} =>
          writeBack_inv tys vs finals'
  | [], _ :: _, _, _, _, _, _, _, _, back | _ :: _, [], _, _, _, _, _, _, _, back => by
    simp [State.writeBack] at back

end Millipede.Lower.Sim
