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
@[expose] public def ArgHolds (width : Width) (homeOf : Path → Option PathHome) (cCall : Bool := false) :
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
        width.bytes < 8 ∧
        ws = [Layout.bytesToNat (bytes.take 4), Layout.bytesToNat (bytes.drop 4)]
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
@[expose] public def ArgsHold (width : Width) (homeOf : Path → Option PathHome) (cCall : Bool := false) :
    List ParamClass → List Ty → List Val → List Nat → Prop
  | [], [], [], ws => ws = []
  | c :: cs, t :: ts, v :: vs, ws =>
    ArgHolds width homeOf cCall c t v (ws.take c.wordCount) ∧
      ArgsHold width homeOf cCall cs ts vs (ws.drop c.wordCount)
  | _, _, _, _ => False

/-- A cell of type `Unit` holds `()`. -/
public theorem Holds.unit {width : Width} {homeOf : Path → Option PathHome} {fst : Flat.State width.bits}
    {cell : Cell} {v : Val} (h : Holds width homeOf fst cell v) (unit : cell.ty = .unit) :
    v = .unit := by
  unfold Holds at h; split at h
  · exact h.2
  · obtain ⟨-, w, hw, -⟩ := h; cases v <;> simp only [unit, wordOf, reduceCtorEq] at hw
  · rw [unit] at h;
    split at h <;>
      first
      | contradiction
      | cases h
  · obtain ⟨w, enc, -⟩ := h; cases v <;> simp only [Ty.encodeIn, unit, reduceCtorEq] at enc; rfl

/-- What the class of a parameter's type says of the type, on a target with 64-bit words. -/
public theorem ofTy_class {width : Width} {i : Nat} {ty : Ty} {cls : ParamClass}
    (h : ParamClass.ofTy width i ty = .ok cls) :
    (cls = .none ∧ ty = .unit) ∨
      (∃ size,
        cls = .word size ∧
          Lower.Ty.holdsRef ty = false ∧
            ty.size width = size ∧ size ≤ width.bytes ∧ Ty.isByRef ty = false) ∨
      (cls = .wide ∧
        ∃ s,
          ty = .scalar s ∧
            width.bytes < s.bytes width ∧
              s.bytes width = 8 ∧ Lower.Ty.holdsRef ty = false ∧ Ty.isByRef ty = false) ∨
      (∃ ex target, cls = .ref ∧ ty = .ref ex target ∧ Lower.Ty.holdsRef target = false) ∨
      (∃ ex elem, cls = .slice ∧ ty = .slice ex elem ∧ Lower.Ty.holdsRef elem = false) := by
  unfold ParamClass.ofTy at h; split at h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · rename_i s
    have sLe8 := (Scalar.bytes_le width s).2.2
    by_cases hle : s.bytes width ≤ width.bytes
    · simp only [hle, ↓reduceIte, Except.ok.injEq] at h
      cases h; exact .inr (.inl ⟨_, rfl, rfl, rfl, hle, rfl⟩)
    · simp only [hle, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h
      have hw48 : width.bytes = 4 ∧ s.bytes width = 8 := by
        have wb := (Scalar.bytes_le width s).1
        rcases wb with hw | hw <;> simp [hw] at hle sLe8 ⊢
        · cases s <;> simp [Scalar.bytes] at hle sLe8 ⊢ <;> omega
        · cases s <;> simp [Scalar.bytes] at hle sLe8 ⊢ <;> omega
      cases h; exact .inr (.inr (.inl ⟨rfl, s, rfl, by omega, hw48.2, rfl, rfl⟩))
  · split at h <;> cases h; exact .inr (.inr (.inr (.inl ⟨_, _, rfl, rfl, Bool.eq_false_iff.2 ‹_›⟩)))
  · split at h <;> cases h; exact .inr (.inr (.inr (.inr ⟨_, _, rfl, rfl, Bool.eq_false_iff.2 ‹_›⟩)))
  · split at h; · cases h
    dsimp only at h; split at h <;> cases h
    refine
      .inr
        (.inl
          ⟨_, rfl, Bool.eq_false_iff.2 ‹_›, rfl, by
            omega, ?_⟩)
    have hr : ∀ a b, ty ≠ .ref a b := by assumption
    have hs : ∀ a b, ty ≠ .slice a b := by assumption
    cases ty <;>
      first
      | rfl
      | exact absurd rfl (hr _ _)
      | exact absurd rfl (hs _ _)

/-- What the code of one argument starts from: the states are related, and the atom has the
checked type and a value. Proof-only evidence. -/
public structure ArgStart {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc) (st : State)
    (fst : Flat.State width.bits) (a : Atom) (ty : Ty) (v : Val) : Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst
  /-- the checker's context describes the scope -/
  agrees : ∃ ctx, Agrees scope ctx ∧ Check.atomTy ctx a = .ok ty
  /-- the atom's value -/
  value : a.eval width st.cells = some v

/-- The type `atomSrc` gives an argument is its checked type. -/
private theorem ArgStart.srcTy {width : Width} {run : Run width} {scope : Scope} {alloc mid : Alloc}
    {st : State} {fst : Flat.State width.bits} {a : Atom} {ty ty' : Ty} {v : Val} {code : Flat.Stmt}
    {src : Src} (start : ArgStart run scope alloc st fst a ty v)
    (lowered : atomSrc scope a alloc = .ok ((code, src, ty'), mid)) : ty' = ty :=
  let ⟨_, agrees, typed⟩ := start.agrees;
  atomSrc_typed agrees typed lowered

/-- The operand `atomOperand` gives a word-held atom holds the atom's word after its code, which
changes only temporaries, and a slot it names was allocated. -/
private theorem atomOperand_holds {width : Width} {run : Run width} {scope : Scope} {alloc after : Alloc}
    {st : State} {fst : Flat.State width.bits} {a : Atom} {ty : Ty} {v : Val} {code : Flat.Stmt}
    {op : Flat.Operand} (start : ArgStart run scope alloc st fst a ty v)
    (isWord : Ty.isWord width ty = true) (lowered : atomOperand scope a alloc = .ok ((code, op), after)) :
    ∃ fst',
      Reaches run.flat code fst fst' ∧
        OnlyFresh alloc fst fst' ∧
        (∀ n, op = .slot n → n < after.nextSlot) ∧
        ty.admits width v = true ∧
        ∃ w,
          wordOf width (homeIn run scope) ty v = some w ∧
            op.eval fst'.frame = BitVec.ofNat width.bits w := by
  simp only [atomOperand, M.bind_ok] at lowered
  obtain ⟨⟨srcCode, src, ty'⟩, mid, srcOk, rest⟩ := lowered; obtain rfl := start.srcTy srcOk
  obtain ⟨fst₁, found⟩ := atomSrc_found start.inv srcOk start.value
  have grows := grows_atomSrc _ _ _ _ _ srcOk
  cases src with
  | word op' =>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 rest; obtain ⟨admits, w, word, opWord⟩ := found.holds
    exact
      ⟨fst₁, found.reach, found.fresh, fun n h => found.below n (by simp [h, srcSlots]), admits, w,
        word, opWord⟩
  | mem t o =>
    simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at rest
    obtain ⟨t', a₁, ⟨rfl, rfl⟩, load, a₂, loadOk, ⟨rfl, rfl⟩, rfl⟩ := rest
    have grows₂ := (grows_copy _ _ _ _ _ _ _ loadOk).slots; rw [start.inv.scopeWidth] at loadOk
    obtain ⟨fst₂, reach, w, fresh, admits, w', word, slotEq⟩ :=
      copy_stored_flat (ctx := run.flat) (alloc := { mid with nextSlot := mid.nextSlot + 1 })
        (fst := fst₁) (dest := .slot mid.nextSlot)
        { grows := Nat.le_refl _, holds := found.holds,
          srcBelow := fun n h => Nat.lt_succ_of_lt (found.below n h),
          destBelow := by simp [destReads], fits := by simpa [destFits] using isWord, room := nofun,
          pairApart := ⟨nofun, nofun, nofun⟩, memApart := nofun }
        loadOk (by simp)
    exact
      ⟨fst₂, found.reach.seq reach,
        found.fresh.trans
          ((OnlyFresh.set grows.slots w).trans
            (fresh.mono
              (by
                have := grows.slots; simp; omega))),
        fun n h => by
        cases h; simp at grows₂; omega, admits, w', word, by simpa using slotEq⟩
  | none
  | pair _
  | wide _ _ => simp at rest

/-- `atomSrc` finds an atom in memory at the start of the bytes its slot points at. -/
private theorem atomSrc_mem_zero {scope : Scope} {a : Atom} {alloc mid : Alloc} {code : Flat.Stmt}
    {t o : Nat} {ty : Ty} (h : atomSrc scope a alloc = .ok ((code, .mem t o, ty), mid)) :
    o = 0 := by
  cases a with
  | unit => simp [atomSrc, M.pure_ok] at h
  | lit s n =>
    simp only [atomSrc] at h
    split at h <;> simp [M.bind_ok, M.pure_ok, freshSlot_ok] at h
  | var idx =>
    simp only [atomSrc, varSrc] at h
    cases hv : scope.vars[idx]? <;> simp only [hv, M.refuse_ok] at h
    rename_i var
    cases hh : var.home <;>
      simp only [hh, M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq, reduceCtorEq, false_and,
        and_false] at h
    · cases hty : var.ty <;>
        simp only [hty, M.pure_ok, Prod.mk.injEq, reduceCtorEq, false_and, and_false] at h
      all_goals (split at h <;> obtain ⟨⟨-, hx, -⟩, -⟩ := h <;> cases hx)
    · obtain ⟨_, _, _, ⟨_, hx, _⟩, _⟩ := h; cases hx; rfl

/-- An argument of type `Unit` is `()`. -/
public theorem ArgStart.unit {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {fst : Flat.State width.bits} {a : Atom} {v : Val}
    (start : ArgStart run scope alloc st fst a .unit v) : v = .unit := by
  obtain ⟨ctx, agrees, typed⟩ := start.agrees; have value := start.value
  cases a with
  | unit => simpa [Atom.eval] using value.symm
  | lit =>
    simp only [Check.atomTy] at typed; split at typed <;> simp at typed
  | var idx =>
    have same := congrArg (·[idx]?) agrees.vars
    simp only [Check.atomTy, Check.Ctx.var, bind, Except.bind, pure, Except.pure] at typed
    cases hv : scope.vars[idx]? <;> cases hc : ctx.vars[idx]? <;>
      simp only [hv, hc, reduceCtorEq, List.getElem?_map, Option.map_none, Option.map_some,
        Option.some.injEq] at typed same
    rename_i var _
    refine (start.inv.cells.2 idx _ v (cellsOf_var hv) value).unit ?_
    have hvar : var.ty = .unit := same.symm.trans (Except.ok.inj typed)
    cases hh : var.home <;> simp [varCell, hh, hvar, Lower.Ty.isWide]

private theorem word_mod32 {width : Width} (bits : width.bits = 64) {s : Scalar}
    (hs : s = .i32 ∨ s = .u32) {n : Nat} (hn : n < 2 ^ 32) :
    Scalar.word width s n % 2 ^ 32 = n := by
  rcases hs with rfl | rfl
  · simp only [Scalar.word, bits, ↓reduceIte, Nat.reducePow]; split <;> omega
  · rw [Scalar.word_of_ne width (by decide)]; exact Nat.mod_eq_of_lt hn

private theorem isWord32_and_false {cCall : Bool} {ty : Ty}
    (wc : ¬(cCall = true ∧ (ty = .scalar .i32 ∨ ty = .scalar .u32))) :
    (cCall && isWord32 ty) = false := by
  cases cCall; · rfl
  cases ty <;> simp only [isWord32, Bool.true_and] <;> try rfl
  case scalar s =>
    cases s <;>
      first
      | rfl
      | exact absurd ⟨rfl, .inl rfl⟩ wc
      | exact absurd ⟨rfl, .inr rfl⟩ wc

/-- Sign-extending a 32-bit scalar word operand produces a valid 64-bit C-call argument word. -/
private theorem argWords_sext32 {width : Width} {homeOf : Path → Option PathHome}
    {ctx : Flat.Ctx width.bits} {mid : Alloc} {fst : Flat.State width.bits} {op : Flat.Operand}
    {ty : Ty} {v : Val} {bytes : List UInt8} (bits : width.bits = 64)
    (w32 : ty = .scalar .i32 ∨ ty = .scalar .u32) (enc : ty.encode width v = some bytes)
    (blen : bytes.length = 4)
    (opMod : (op.eval fst.frame).toNat % 4294967296 = Layout.bytesToNat bytes) :
    ∃ fst',
      Reaches ctx (sext32 mid.nextSlot op) fst fst' ∧
        OnlyFresh mid fst fst' ∧
        ArgHolds width homeOf true (.word 4) ty v [(fst'.frame.slots mid.nextSlot).toNat] := by
  have hw64 : width = .w64 := by cases width; subst bits; rfl
  subst hw64
  obtain ⟨fst', reach, fresh, slotEq⟩ :=
    sext32_reaches (ctx := ctx) bits (alloc := mid) (Nat.le_refl _) op
  exact
    ⟨fst', reach, fresh, bytes, enc, blen, by
      simp only [bits, and_true, w32, ↓reduceIte, slotEq, opMod]⟩

/-- The words `argWords` gives one argument show its value as `ArgHolds` says, after code that
changes only temporaries, and a slot they name was allocated. -/
private theorem argWords_holds {width : Width} {run : Run width} {scope : Scope} {alloc after : Alloc}
    {st : State} {fst : Flat.State width.bits} {a : Atom} {ty : Ty} {v : Val} {i : Nat}
    {cCall : Bool} {cls : ParamClass} {code : Flat.Stmt} {ops : List Flat.Operand}
    (start : ArgStart run scope alloc st fst a ty v)
    (classOk : ParamClass.ofTy width i ty = .ok cls)
    (lowered : argWords scope cCall cls a alloc = .ok ((code, ops), after)) :
    ∃ fst',
      Reaches run.flat code fst fst' ∧
        OnlyFresh alloc fst fst' ∧
        (∀ op ∈ ops, ∀ n, op = .slot n → n < after.nextSlot) ∧
        ArgHolds width (homeIn run scope) cCall cls ty v
          (ops.map fun op => (op.eval fst'.frame).toNat) := by
  rcases ofTy_class classOk with ⟨rfl, rfl⟩ | ⟨size, rfl, noRef, sizeEq, small, notRef⟩ |
    ⟨rfl, s, rfl, wide, sBytes, _, _⟩ | ⟨ex, target, rfl, rfl, -⟩ | ⟨ex, elem, rfl, rfl, -⟩
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 lowered
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, by simp, start.unit, rfl⟩
  · simp only [argWords, M.bind_ok] at lowered
    obtain ⟨⟨srcCode, src, ty'⟩, mid, srcOk, rest⟩ := lowered; dsimp only at rest;
    obtain rfl := (start.srcTy srcOk).symm
    obtain ⟨fst₁, found⟩ := atomSrc_found start.inv srcOk start.value
    have grows := grows_atomSrc _ _ _ _ _ srcOk
    cases src with
    | word op =>
      obtain ⟨admits, w, word, opWord⟩ := found.holds
      cases ty with
      | scalar s =>
        cases v with
        | scalar s' n =>
          simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at admits
          obtain ⟨rfl, lt⟩ := admits
          simp only [wordOf] at word
          by_cases hle : s.bytes width ≤ width.bytes
          · simp only [hle, ↓reduceIte, Option.some.injEq] at word; obtain rfl := word
            rcases width.valid with bits | bits
            · have not64 : scope.width.bits ≠ 64 := by rw [start.inv.scopeWidth, bits]; omega
              have wNot64 : width.bits ≠ 64 := by omega
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by
                simpa only [not64, ↓reduceIte, M.pure_ok, Prod.mk.injEq] using rest
              have nLtW : n < 2 ^ width.bits := by
                have wb : width.bytes = 4 := by simp [Width.bytes, bits]
                rw [wb] at hle; rw [bits]
                cases s <;> simp [Scalar.size, Scalar.bytes, bits] at hle lt ⊢ <;> omega
              have sw : s.word width n = n := by cases s <;> simp [Scalar.word, bits]
              have := Layout.scalar_size_le width s
              refine
                ⟨fst₁, found.reach, found.fresh, fun op h n e =>
                  found.below n (by simp at h; subst h e; simp [srcSlots]),
                  Memory.natBytes n (s.bytes width), by simp [Ty.encode, lt], by
                  simpa [Ty.size, Ty.shape] using sizeEq, ?_⟩
              simp [wNot64, opWord, sw, Nat.mod_eq_of_lt nLtW, Layout.bytesToNat_natBytes,
                Nat.mod_eq_of_lt (by omega : n < 256 ^ s.bytes width)]
            · have pow : (2 : Nat) ^ width.bits = 2 ^ 64 := by rw [bits]
              by_cases wc : cCall = true ∧ (s = .i32 ∨ s = .u32)
              · obtain ⟨rfl, w32⟩ := wc
                have isW : isWord32 (.scalar s) = true := by rcases w32 with rfl | rfl <;> rfl
                obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := by
                  simpa only [start.inv.scopeWidth, bits, isW, Bool.and_self, ↓reduceIte, M.bind_ok,
                    freshSlot_ok, M.pure_ok, Prod.mk.injEq] using rest
                have sBytes : s.bytes width = 4 := by rcases w32 with rfl | rfl <;> simp [Scalar.bytes]
                obtain rfl : size = 4 := by simpa [Ty.size, Ty.shape, sBytes] using sizeEq.symm
                have nLt : n < 2 ^ 32 := by rcases w32 with rfl | rfl <;> simpa [Scalar.size] using lt
                obtain ⟨fst₂, reach₂, fresh₂, ah⟩ :=
                  argWords_sext32 (ty := .scalar s) (v := .scalar s n) (bytes := Memory.natBytes n 4)
                    bits
                    (w32.elim (fun h => .inl (congrArg Ty.scalar h))
                      (fun h => .inr (congrArg Ty.scalar h)))
                    (by simp [Ty.encode, lt, sBytes]) rfl
                    (by
                      rw [opWord, BitVec.toNat_ofNat, pow, Layout.bytesToNat_natBytes,
                        show (256 : Nat) ^ 4 = 4294967296 by decide, Nat.mod_eq_of_lt nLt,
                        Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64)]
                      exact word_mod32 bits w32 nLt)
                exact
                  ⟨fst₂, found.reach.seq reach₂, found.fresh.trans (fresh₂.mono grows.slots), by simp,
                    ah⟩
              · have condF : (cCall && isWord32 (.scalar s)) = false :=
                  isWord32_and_false (by simpa [Ty.scalar.injEq] using wc)
                by_cases i32 : s = .i32
                · subst i32
                  obtain rfl : cCall = false := by
                    cases cCall; rfl; exact absurd ⟨rfl, .inl rfl⟩ wc
                  obtain ⟨_, _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩ := by
                    simpa only [start.inv.scopeWidth, bits, ↓reduceIte] using rest
                  have nLt : n < 2 ^ 32 := by simpa [Scalar.size] using lt
                  refine
                    ⟨_, found.reach.seq (Reaches.bin _ _ _ _ _),
                      found.fresh.trans (OnlyFresh.set grows.slots _), by simp, Memory.natBytes n 4, by
                      simp [Ty.encode, lt, Scalar.bytes], by
                      simpa [Ty.size, Ty.shape, Scalar.bytes] using sizeEq, ?_⟩
                  simp only [List.map_cons, List.map_nil, Operand.eval_slot, Frame.set_slots,
                    ↓reduceIte, Operand.eval_imm, Flat.BinOp.eval, opWord, List.cons.injEq, and_true,
                    Layout.bytesToNat_natBytes, BitVec.toNat_and, BitVec.toNat_ofNat, pow, bits]
                  rw [show (4294967295 : Nat) = 2 ^ 32 - 1 from rfl,
                    Nat.mod_eq_of_lt (a := 2 ^ 32 - 1) (by decide), Nat.and_two_pow_sub_one_eq_mod,
                    Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), word_mod32 bits (.inl rfl) nLt]
                  simp [show (256 : Nat) ^ 4 = 2 ^ 32 by decide, Nat.mod_eq_of_lt nLt]
                · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by
                    simpa only [start.inv.scopeWidth, bits, condF, Bool.false_eq_true,
                      show ¬(Ty.scalar s = .scalar .i32) by simpa using i32, ↓reduceIte, M.pure_ok,
                      Prod.mk.injEq] using rest
                  have nLt64 : n < 2 ^ 64 := by
                    have := Scalar.size_le_64 bits s; omega
                  have := Layout.scalar_size_le width s
                  refine
                    ⟨fst₁, found.reach, found.fresh, fun op h n e =>
                      found.below n
                        (by
                          simp at h; subst h e; simp [srcSlots]),
                      Memory.natBytes n (s.bytes width), by simp [Ty.encode, lt], by
                      simpa [Ty.size, Ty.shape] using sizeEq, ?_⟩
                  simp [opWord, pow, Scalar.word_of_ne width i32, Nat.mod_eq_of_lt nLt64,
                    Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt (by omega : n < 256 ^ s.bytes width)]
                  exact fun _ hc hs => absurd ⟨hc, hs⟩ wc
          · simp only [hle, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at word
        | _ => simp [wordOf] at word
      | ref _ _ => simp [Ty.isByRef] at notRef
      | _ => cases v <;> simp [wordOf] at word
    | mem t o =>
      obtain rfl := atomSrc_mem_zero srcOk; simp only [M.bind_ok, freshSlot_ok] at rest
      obtain ⟨t', a₁, ⟨rfl, rfl⟩, read, a₂, readOk, rest⟩ := rest
      obtain ⟨bytes, enc, fits, readable, readM⟩ := found.holds
      have len : bytes.length = size := sizeEq ▸ Ty.encodeIn_length width _ ty v bytes enc
      rw [Ty.encodeIn_eq width _ ty noRef] at enc
      simp only [len, Nat.add_zero] at fits readable readM
      have tBelow := found.below t (by simp [srcSlots])
      have wb : width.bits / 8 = width.bytes := by
        rcases width.valid with h | h <;> simp [Width.bytes, h]
      have wbBits : 8 * width.bytes = width.bits := by
        rcases width.valid with h | h <;> simp [Width.bytes, h]
      have readOk' :
          bytesToWord (width.bits / 8) size t 0 mid.nextSlot { mid with nextSlot := mid.nextSlot + 1 } =
            .ok (read, a₂) := by
        simpa [start.inv.scopeWidth, wb] using readOk
      obtain ⟨fst₂, reach, fresh, next, slotEq⟩ :=
        bytesToWord_fresh (ctx := run.flat) readOk'
          { bits := width.valid,
            srcBelow := by dsimp; omega,
            dstBelow := by dsimp; omega, apart := by omega, small
            fits := by
              rcases Nat.eq_zero_or_pos size with zero | pos
              · have := (fst₁.frame.slots t).isLt; omega
              · have := fits pos; omega
            readable }
      rcases width.valid with bits | bits
      · have not64 : scope.width.bits ≠ 64 := by rw [start.inv.scopeWidth, bits]; omega
        have wNot64 : width.bits ≠ 64 := by omega
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by
          simpa only [decide_eq_false not64, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            M.pure_ok, Prod.mk.injEq] using rest
        have ltW : Layout.bytesToNat (fst₁.mem.readBytes (fst₁.frame.slots t).toNat size) < 2 ^ width.bits := by
          have hlt := bytesToNat_lt (fst₁.mem.readBytes (fst₁.frame.slots t).toNat size)
          rw [readBytes_length, show (256 : Nat) = 2 ^ 8 by decide, ← Nat.pow_mul] at hlt
          refine Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) ?_)
          rw [← wbBits]; omega
        refine
          ⟨fst₂, found.reach.seq reach, found.fresh.trans (fresh.mono grows.slots), by
            simp; omega, bytes, enc, len, ?_⟩
        rw [← readM]; simp [wNot64, slotEq, Nat.mod_eq_of_lt ltW]
      · have pow : (2 : Nat) ^ width.bits = 2 ^ 64 := by rw [bits]
        by_cases wc : cCall = true ∧ (ty = .scalar .i32 ∨ ty = .scalar .u32)
        · obtain ⟨rfl, w32⟩ := wc
          have isW : isWord32 ty = true := by rcases w32 with rfl | rfl <;> rfl
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by
            simpa only [start.inv.scopeWidth, bits, isW, Bool.and_self, ↓reduceIte, M.pure_ok,
              Prod.mk.injEq] using rest
          obtain rfl : size = 4 := by
            rcases w32 with rfl | rfl <;>
              simpa [Ty.size, Ty.shape, Scalar.bytes, bits] using sizeEq.symm
          have lt32 : Layout.bytesToNat bytes < 4294967296 := by
            simpa [len, show (256 : Nat) ^ 4 = 4294967296 by decide] using bytesToNat_lt bytes
          obtain ⟨fst₃, reach₃, fresh₃, ah⟩ :=
            argWords_sext32 (fst := fst₂) (op := .slot mid.nextSlot) bits w32 enc len
              (by
                simp [Operand.eval_slot, slotEq, pow, readM,
                  Nat.mod_eq_of_lt (by omega : Layout.bytesToNat bytes < 2 ^ 64),
                  Nat.mod_eq_of_lt lt32])
          exact
            ⟨fst₃, found.reach.seq (reach.seq reach₃),
              found.fresh.trans ((fresh.trans fresh₃).mono grows.slots), by
              simp; omega, ah⟩
        · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := by
            simpa only [start.inv.scopeWidth, bits, Bool.and_assoc, isWord32_and_false wc,
              Bool.and_false, Bool.false_eq_true, ↓reduceIte, M.pure_ok, Prod.mk.injEq] using rest
          refine
            ⟨fst₂, found.reach.seq reach, found.fresh.trans (fresh.mono grows.slots), by
              simp; omega, bytes, enc, len, ?_⟩
          rw [← readM]
          simp [wc, slotEq, pow,
            Nat.mod_eq_of_lt
              (bytesToNat_readBytes_lt _ _
                (Nat.le_trans small (by simp [Width.bytes, bits])))]
    | none
    | pair _
    | wide _ _ => simp at rest
  · simp only [argWords, M.bind_ok, M.pure_ok] at lowered
    obtain ⟨⟨c, lo, hi⟩, mid, wideOk, ⟨rfl, rfl⟩, rfl⟩ := lowered
    obtain ⟨n, hvEq, nLt⟩ : ∃ n, v = .scalar s n ∧ n < s.size width := by
      cases ha : a with
      | unit =>
        obtain ⟨_, _, typed⟩ := start.agrees
        simp [ha, Check.atomTy] at typed
      | lit s' m =>
        obtain ⟨_, _, typed⟩ := start.agrees
        simp only [ha, Check.atomTy] at typed
        split at typed <;> simp at typed
        obtain ⟨rfl, rfl⟩ := typed
        have val := start.value; simp [ha, Atom.eval] at val
        exact ⟨m, val.2.symm, val.1⟩
      | var idx =>
        obtain ⟨ctx, agrees, typed⟩ := start.agrees
        have same := congrArg (·[idx]?) agrees.vars
        simp only [ha, Check.atomTy, Check.Ctx.var, bind, Except.bind, pure, Except.pure] at typed
        cases hv : scope.vars[idx]? <;> cases hc : ctx.vars[idx]? <;>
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
            start.inv.cells.2 idx _ v (cellsOf_var hv) (by simpa [ha, Atom.eval] using start.value)
          cases hv_home : var.home with
          | none => simp [varCell, hv_home, hvty, Lower.Ty.isWide, wide, Holds] at hholds
          | slot _ =>
            cases v with
            | scalar s' val =>
              simp [varCell, hv_home, hvty, Lower.Ty.isWide, wide, Holds, Ty.admits] at hholds
              obtain ⟨rfl, nLt, -⟩ := hholds
              exact ⟨val, rfl, nLt.2⟩
            | _ => simp [varCell, hv_home, hvty, Lower.Ty.isWide, wide, Holds] at hholds
          | frame _ =>
            cases v with
            | scalar s' val =>
              simp [varCell, hv_home, hvty, Holds] at hholds
              obtain ⟨bytes, enc, -⟩ := hholds
              rw [Ty.encodeIn_eq width _ (.scalar s) rfl] at enc
              simp only [Ty.encode, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq,
                decide_eq_true_eq] at enc
              obtain ⟨⟨rfl, nLt⟩, -⟩ := enc
              exact ⟨val, rfl, nLt⟩
            | _ =>
              simp [varCell, hv_home, hvty, Holds] at hholds
              obtain ⟨bytes, enc, -⟩ := hholds
              simp [Ty.encodeIn, Ty.encode] at enc
    subst hvEq
    have hw32 : width = .w32 := by
      have h32 : width.bits = 32 := by
        rcases width.valid with h | h
        · exact h
        · have : width.bytes = 8 := by simp [Width.bytes, h]
          omega
      cases width; subst h32; rfl
    subst hw32
    have nLt64 : n < 2 ^ 64 := by
      cases s <;> simp [Scalar.bytes, Scalar.size, Width.bytes] at wide nLt ⊢ <;> omega
    have valEq : a.eval Width.w32 st.cells = some (Val.scalar s n) := start.value
    obtain ⟨fst₁, reach, fresh, loW, hiW⟩ := atomWide_word start.inv wideOk valEq wide
    have below := atomWide_below start.inv valEq wideOk
    have hcut :
        Memory.natBytes n 8 =
          Memory.natBytes (n % 2 ^ 32) 4 ++ Memory.natBytes (n / 2 ^ 32) 4 := by
      rw [natBytes_mod 32 (.inl rfl) n 4 (Nat.le_refl 4),
        show (2 : Nat) ^ 32 = 256 ^ 4 by decide, ← natBytes_add n 4 4]
    have wb4 : Width.w32.bytes = 4 := rfl
    refine ⟨fst₁, reach, fresh, fun op h n' e => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> exact below _ (by simp [e, operandSlots]),
      Memory.natBytes n 8, by simp [Ty.encode, sBytes, nLt],
      by simp [Memory.natBytes_length], by rw [wb4]; omega, ?_⟩
    have wbits : Width.w32.bits = 32 := rfl
    rw [hcut]
    simp [wbits, List.take_left', List.drop_left', Memory.natBytes_length, Layout.bytesToNat_natBytes,
      loW, hiW, show (256 : Nat) ^ 4 = 2 ^ 32 by decide,
      Nat.mod_eq_of_lt (show n % 2 ^ 32 < 2 ^ 32 by omega),
      Nat.mod_eq_of_lt (show n / 4294967296 < 4294967296 by omega)]
  · simp only [argWords, M.bind_ok, M.pure_ok] at lowered
    obtain ⟨⟨c, op⟩, mid, opOk, ⟨rfl, rfl⟩, rfl⟩ := lowered
    obtain ⟨fst₁, reach, fresh, below, -, w, word, opWord⟩ :=
      atomOperand_holds start (by simp [Ty.isWord]) opOk
    refine
      ⟨fst₁, reach, fresh, fun op' h n e => by
        simp at h; subst h; exact below n e, ?_⟩
    cases v <;> simp only [wordOf, refAddr, reduceCtorEq] at word
    split at word <;> (try split at word) <;> cases word
    rename_i home hh cond; exact ⟨home, hh, cond.1, cond.2, by simp [opWord]⟩
  · simp only [argWords, M.bind_ok] at lowered
    obtain ⟨⟨srcCode, src, ty'⟩, mid, srcOk, rest⟩ := lowered; dsimp only at rest;
    obtain rfl := (start.srcTy srcOk).symm
    obtain ⟨fst₁, found⟩ := atomSrc_found start.inv srcOk start.value
    cases src with
    | pair f =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 rest; have holds := found.holds
      cases v <;> simp only [SrcAt, Holds] at holds
      obtain ⟨home, count, hh, hty, fit, wr, small, s₁, s₂⟩ := holds
      exact
        ⟨fst₁, found.reach, found.fresh, fun op h n e => by
          simp at h;
          rcases h with rfl | rfl <;> cases e <;> exact found.below _ (by simp [srcSlots]), home,
          count, hh, hty, fit, wr, small, by simp [s₁, s₂, Nat.mod_eq_of_lt small]⟩
    | none
    | word _
    | mem _ _
    | wide _ _ => simp at rest

/-- An argument's words are as many as its class takes. -/
public theorem ArgHolds.length {width : Width} {homeOf : Path → Option PathHome} {cCall : Bool}
    {cls : ParamClass} {ty : Ty} {v : Val} {ws : List Nat}
    (h : ArgHolds width homeOf cCall cls ty v ws) : ws.length = cls.wordCount := by
  unfold ArgHolds at h; split at h
  · obtain ⟨-, rfl⟩ := h; rfl
  · obtain ⟨_, -, -, rfl⟩ := h; rfl
  · obtain ⟨_, -, -, -, rfl⟩ := h; rfl
  · obtain ⟨_, -, -, -, rfl⟩ := h; rfl
  · obtain ⟨_, -, _, -, -, -, -, rfl⟩ := h; rfl
  · cases h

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
public structure ArgsStart {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc) (st : State)
    (fst : Flat.State width.bits) (classes : List ParamClass) (tys : List Ty) (args : List Atom)
    (vals : List Val) : Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst
  /-- the arguments have the parameters' types -/
  checked : ∃ ctx, Agrees scope ctx ∧ Check.checkArgs ctx tys args = .ok ()
  /-- the classes are the parameters' -/
  classes : ∃ i, paramClasses width i tys = .ok classes
  /-- the arguments' values -/
  values : args.mapM (Atom.eval width st.cells) = some vals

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
          Reaches run.flat code fst fst' ∧
            OnlyFresh alloc fst fst' ∧
            (∀ op ∈ ops, ∀ n, op = .slot n → n < after.nextSlot) ∧
            ArgsHold width (homeIn run scope) cCall classes tys vals
              (ops.map fun op => (op.eval fst'.frame).toNat)
  | [], tys, [], vals, alloc, after, fst, code, ops, start, lowered => by
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 lowered
    obtain ⟨_, classes⟩ := start.classes; obtain ⟨_, -, checked⟩ := start.checked;
    have := start.values
    cases tys with
    | nil =>
      simp only [List.mapM_nil, pure, Option.some.injEq] at this; subst this;
      exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, by simp, by simp [ArgsHold]⟩
    | cons _ _ => simp [paramClasses, except_bind_ok, pure, Except.pure] at classes
  | c :: cs, tys, a :: as, vals, alloc, after, fst, code, ops, start, lowered => by
    simp only [argsWords, M.bind_ok, M.pure_ok] at lowered
    obtain ⟨⟨c₁, ws⟩, a₁, oneOk, ⟨c₂, wss⟩, a₂, restOk, ⟨rfl, rfl⟩, rfl⟩ := lowered
    obtain ⟨_, classes⟩ := start.classes; obtain ⟨ctx, agrees, checked⟩ := start.checked
    cases tys with
    | nil => simp [paramClasses] at classes
    | cons t
      ts =>
      obtain ⟨c', classOk, cs', csOk, rfl, rfl⟩ := by
        simpa only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq,
          List.cons.injEq] using classes
      obtain ⟨_, ⟨t', typed, same⟩, checkedRest⟩ := by
        simpa only [Check.checkArgs, Check.expectAtom, except_bind_ok] using checked
      obtain rfl : t' = t := by
        cases hb : (t' == t) <;>
          simp only [hb, Bool.false_eq_true, ↓reduceIte, throw, throwThe, MonadExceptOf.throw, pure,
            Except.pure, reduceCtorEq] at same
        exact beq_iff_eq.1 hb
      obtain ⟨v, value, vs, valuesRest, rfl⟩ := by
        simpa only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] using
          start.values
      obtain ⟨fst₁, reach₁, fresh₁, below₁, holds₁⟩ :=
        argWords_holds ⟨start.inv, ⟨ctx, agrees, typed⟩, value⟩ classOk oneOk
      have grows₁ := grows_argWords scope cCall c' a _ _ _ oneOk
      obtain ⟨fst₂, reach₂, fresh₂, below₂, holds₂⟩ :=
        argsWords_holds
          ⟨(fresh₁.inv start.inv).realloc (start.inv.allocated.grow grows₁),
            ⟨ctx, agrees, checkedRest⟩, ⟨_, csOk⟩, valuesRest⟩
          restOk
      have grows₂ := grows_argsWords _ _ _ _ _ _ _ restOk
      have len : ws.length = c'.wordCount := by simpa using holds₁.length
      exact
        ⟨fst₂, reach₁.seq reach₂, fresh₁.trans (fresh₂.mono grows₁.slots), fun op h n e =>
          (List.mem_append.1 h).elim (fun h => Nat.lt_of_lt_of_le (below₁ op h n e) grows₂.slots)
            (below₂ op · n e),
          by
          rw [List.map_append, List.take_append_of_le_length (by simp [len]),
            List.take_of_length_le (by simp [len]), fresh₂.operands below₁];
          exact holds₁, by
          rw [List.map_append, List.drop_append_of_le_length (by simp [len]),
            List.drop_of_length_le (by simp [len])];
          exact holds₂⟩
  | [], _, _ :: _, _, _, _, _, _, _, _, lowered | _ :: _, _, [], _, _, _, _, _, _, _, lowered => by
    simp [argsWords] at lowered

/-! ## What a call's words show -/

/-- An array's encoding is the encodings of three runs of its elements, one after another. -/
private theorem Ty.encode_arr_append (width : Width) (elem : Ty) (A B C : List Val) (bytes : List UInt8) :
    Ty.encode width (.arr elem (A ++ B ++ C).length) (.agg (A ++ B ++ C)) = some bytes ↔
      ∃ bA bB bC,
        Ty.encode width (.arr elem A.length) (.agg A) = some bA ∧
          Ty.encode width (.arr elem B.length) (.agg B) = some bB ∧
          Ty.encode width (.arr elem C.length) (.agg C) = some bC ∧ bytes = bA ++ bB ++ bC := by
  simp only [Ty.encode, List.length_append, List.mapM_append]
  cases List.mapM (Ty.encode width elem) A <;> cases List.mapM (Ty.encode width elem) B <;>
    cases List.mapM (Ty.encode width elem) C <;>
    simp [List.flatten_append, eq_comm]

/-- An array's encoding is those of the elements before a run, of the run and of the elements
after it, and replacing the run's elements by as many others replaces the run's bytes. -/
private theorem Ty.encode_run {width : Width} {elem : Ty} {count start len : Nat} {old : Val}
    {bytes : List UInt8} (enc : Ty.encode width (.arr elem count) old = some bytes)
    (fit : start + len ≤ count) :
    ∃ elems bA bB bC,
      old = .agg elems ∧
        elems.length = count ∧
        Ty.encode width (.arr elem len) (.agg ((elems.drop start).take len)) = some bB ∧
        bytes = bA ++ bB ++ bC ∧
        bA.length = start * elem.size width ∧
        bB.length = len * elem.size width ∧
        ∀ new nb,
          new.length = len →
            Ty.encode width (.arr elem new.length) (.agg new) = some nb →
            Ty.encode width (.arr elem count)
                (.agg (elems.take start ++ new ++ elems.drop (start + len))) =
              some (bA ++ nb ++ bC) := by
  obtain ⟨elems, rfl⟩ : ∃ elems, old = .agg elems := by
    cases old <;> simp only [Ty.encode, reduceCtorEq] at enc; exact ⟨_, rfl⟩
  obtain rfl : elems.length = count := by
    simp only [Ty.encode] at enc;
    split at enc <;>
      first
      | assumption
      | cases enc
  have split := List.take_append_drop start elems
  rw [← List.take_append_drop len (elems.drop start), List.drop_drop, ← List.append_assoc] at split
  rw [← split] at enc
  obtain ⟨bA, bB, bC, eA, eB, eC, rfl⟩ := (Ty.encode_arr_append width elem _ _ _ _).1 enc
  have takeLen : (elems.take start).length = start := by
    simp; omega
  have subLen : ((elems.drop start).take len).length = len := by
    simp; omega
  have lenA := (Layout.roundTrip width _ _ _ eA).1; have lenB := (Layout.roundTrip width _ _ _ eB).1
  simp only [takeLen, subLen, Ty.size, Ty.shape] at lenA lenB eB
  refine ⟨elems, bA, bB, bC, rfl, rfl, eB, rfl, lenA, lenB, fun new nb newLen encN => ?_⟩
  have := (Ty.encode_arr_append width elem _ new _ _).2 ⟨bA, nb, bC, eA, encN, eC, rfl⟩
  rwa [show (elems.take start ++ new ++ elems.drop (start + len)).length = elems.length by
      simp; omega] at
    this

/-- The bytes a reference or a slice passes, from the home of its path, when it may pass them:
its first byte, as a word holds it, its number of bytes, and whether it is exclusive. -/
public def spanIn (width : Width) (homeOf : Path → Option PathHome) (exclusive : Bool)
    (s : Borrow.NoAlias.Span) : Option Span :=
  (homeOf s.path).bind fun home =>
    if (!exclusive || home.writable) = true then
      (runIn width home.ty home.addr s.run).map fun r => ⟨r.1 % 2 ^ width.bits, r.2, exclusive⟩
    else none

/-- The span an argument of a parameter type passes, if it passes one. -/
private def argSpan (width : Width) (homeOf : Path → Option PathHome) (ty : Ty) (v : Val) : Option Span :=
  if ty.isByRef then (Borrow.NoAlias.Span.ofVal v).bind (spanIn width homeOf ty.isExclusive)
  else none

/-- The spans the arguments of a call pass, in parameter order. -/
public def argSpans (width : Width) (homeOf : Path → Option PathHome) : List Ty → List Val → List Span
  | ty :: tys, v :: vs => (argSpan width homeOf ty v).toList ++ argSpans width homeOf tys vs
  | _, _ => []

/-- A run of a place's bytes lies inside a cell, ends below `2 ^ bits` and is readable, and
writable where the run may write when the place may be written. -/
private theorem Inv.runAccess {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {path : Path} {home : PathHome}
    (h : homeIn run scope path = some home) {r : Option (Nat × Nat)} {lo len : Nat}
    (hr : runIn width home.ty home.addr r = some (lo, len)) :
    lo + len ≤ 2 ^ width.bits ∧
      fst.mem.readable lo len = true ∧
      (home.writable = true →
        fst.mem.writable lo len = true ∧ ∀ a, lo ≤ a → a < lo + len → run.mayWrite a) ∧
      ∃ (j : Nat) (ty₀ : Ty) (base : Nat),
        (cellsOf run scope)[j]? = some ⟨ty₀, .mem base, home.writable⟩ ∧
          base ≤ lo ∧ lo + len ≤ base + ty₀.size width := by
  obtain ⟨j, ty₀, base, cell, lo₀, hi₀⟩ := homeIn_within h
  obtain ⟨lo₁, hi₁⟩ := runIn_within hr
  obtain ⟨fits, readable, writable⟩ :=
    inv.spans _ (List.mem_of_getElem? cell) ⟨base, ty₀.size width, home.writable⟩ rfl
  simp only at fits readable writable
  have within : lo - base + len ≤ ty₀.size width := by omega
  have r := readable_within readable within
  have wr := fun w => writable_within (writable w).1 within
  rw [show base + (lo - base) = lo by omega] at r wr
  exact
    ⟨by omega, r, fun w =>
      ⟨wr w, fun a _ _ =>
        (writable w).2 a
          (by
            simp [Span.contains]; omega)⟩,
      j, ty₀, base, cell, by omega, by omega⟩

/-- Memory holds bytes read from a run of a place's bytes, at the run's first byte as a word
holds it, and they may be accessed as the place may. -/
private theorem Inv.holdsRun {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {path : Path} {home : PathHome}
    (h : homeIn run scope path = some home) {r : Option (Nat × Nat)} {lo len : Nat}
    (hr : runIn width home.ty home.addr r = some (lo, len)) {bytes : List UInt8}
    (read : fst.mem.readBytes lo len = bytes) (blen : bytes.length = len) {ex : Bool}
    (w : (!ex || home.writable) = true) :
    holdsBytes fst.mem (lo % 2 ^ width.bits) bytes ex = true := by
  obtain ⟨fits, readable, writable, -⟩ := inv.runAccess h hr
  rcases Nat.eq_zero_or_pos len with rfl | pos
  · obtain rfl := List.eq_nil_of_length_eq_zero blen
    simp [holdsBytes, Memory.readBytes, Memory.readable, Memory.writable]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp only [holdsBytes, blen, read, beq_self_eq_true, Bool.true_and]
  cases ex <;>
    first
    | exact readable
    | exact (writable (by simpa using w)).1

/-- An address and a size that end at most at `2 ^ bits` end there with the address taken
modulo `2 ^ bits`. -/
private theorem mod_add_le {a size n : Nat} (h : a + size ≤ 2 ^ n) : a % 2 ^ n + size ≤ 2 ^ n := by
  rcases Nat.eq_zero_or_pos size with rfl | pos
  · exact Nat.le_of_lt (by simpa using Nat.mod_lt a (Nat.two_pow_pos n))
  · rw [Nat.mod_eq_of_lt (by omega)]; exact h

private theorem argSpan_some {width : Width} {homeOf : Path → Option PathHome} (ty : Ty) (v : Val)
    {p : Path} {home : PathHome} {r : Option (Nat × Nat)} {addr len : Nat} {ex : Bool}
    (hh : homeOf p = some home) (hr : runIn width home.ty home.addr r = some (addr, len))
    (w : (!ex || home.writable) = true) (ref : ty.isByRef = true) (exEq : ty.isExclusive = ex)
    (sp : Borrow.NoAlias.Span.ofVal v = some ⟨p, r⟩) :
    argSpan width homeOf ty v = some ⟨addr % 2 ^ width.bits, len, ex⟩ := by
  simp only [argSpan, ref, exEq, sp, spanIn, hh, hr, w, ↓reduceIte, Option.bind_some,
    Option.map_some]

/-- Words that show an argument's value as `ArgHolds` says represent the value the call passes
for it, and the span they pass is the one `argSpan` finds. -/
private theorem paramView_holds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {i : Nat}
    {cCall : Bool} {cls : ParamClass} {ty : Ty} {v : Val} {ws : List Nat}
    (classOk : ParamClass.ofTy width i ty = .ok cls)
    (h : ArgHolds width (homeIn run scope) cCall cls ty v ws) :
    ∃ p,
      st.passArg ty v = some p ∧
        paramView width fst.mem cls ty p ws = ⟨true, argSpan width (homeIn run scope) ty v⟩ := by
  rcases ofTy_class classOk with ⟨rfl, rfl⟩ | ⟨size, rfl, noRef, sizeEq, small, byVal⟩ |
    ⟨rfl, s, rfl, wide, sBytes, noRef, byVal⟩ |
    ⟨ex, target, rfl, rfl, noRef⟩ | ⟨ex, elem, rfl, rfl, noRef⟩
  · obtain ⟨rfl, rfl⟩ := h; exact ⟨_, rfl, by simp [paramView, argSpan, Ty.isByRef]⟩
  · obtain ⟨bytes, enc, len, rfl⟩ := h; refine ⟨v, by simp [State.passArg, byVal], ?_⟩
    have lt := bytesToNat_lt bytes
    rw [len, show (256 : Nat) ^ size = 2 ^ (8 * size) by rw [Nat.pow_mul]] at lt
    have leBits : 8 * size ≤ width.bits := by
      have : 8 * width.bytes = width.bits := by
        rcases width.valid with h | h <;> simp [Width.bytes, h]
      omega
    have ltW : Layout.bytesToNat bytes < 2 ^ width.bits :=
      Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by omega) leBits)
    by_cases hc : width.bits = 64 ∧ cCall ∧ (ty = .scalar .i32 ∨ ty = .scalar .u32)
    · have sz4 : size = 4 := by
        rcases hc.2.2 with rfl | rfl <;>
          simpa [Ty.size, Ty.shape, Scalar.bytes, Width.bytes, hc.1] using sizeEq.symm
      rw [sz4] at lt ⊢
      simp [paramView, enc, hc, word_mod32 hc.1 (.inl rfl) (by omega), argSpan, byVal]
    · simp [paramView, enc, hc, Nat.mod_eq_of_lt lt, argSpan, byVal]
  · obtain ⟨bytes, enc, len, lt8, rfl⟩ := h
    refine ⟨v, by simp [State.passArg, byVal], ?_⟩
    have hw32 : width = .w32 := by
      have h32 : width.bits = 32 := by
        rcases width.valid with h | h
        · exact h
        · have : width.bytes = 8 := by simp [Width.bytes, h]
          omega
      cases width; subst h32; rfl
    subst hw32
    have ltLo : Layout.bytesToNat (bytes.take 4) < 2 ^ 32 := by
      have := bytesToNat_lt (bytes.take 4)
      have hlen : (bytes.take 4).length = 4 := by simp [len]
      rw [hlen, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] at this; exact this
    have ltHi : Layout.bytesToNat (bytes.drop 4) < 2 ^ 32 := by
      have := bytesToNat_lt (bytes.drop 4)
      have hlen : (bytes.drop 4).length = 4 := by simp [len]
      rw [hlen, show (256 : Nat) ^ 4 = 2 ^ 32 by decide] at this; exact this
    have wb4 : Width.w32.bytes = 4 := rfl
    simp [paramView, enc, argSpan, byVal, wb4, len, Nat.mod_eq_of_lt ltLo, Nat.mod_eq_of_lt ltHi]
  · cases v <;> simp only [ArgHolds] at h
    rename_i path; obtain ⟨home, hh, hty, w, rfl⟩ := h
    obtain ⟨fits, old, get, bytes, enc, read⟩ := inv.pathValue hh; simp only [hty] at fits enc read
    rw [Ty.encodeIn_eq width _ _ noRef] at enc; have blen := (Layout.roundTrip width _ _ _ enc).1
    have hr : runIn width home.ty home.addr none = some (home.addr, target.size width) := by
      simp [runIn, hty]
    have span := argSpan_some (.ref ex target) (.ref path) hh hr w rfl rfl rfl
    refine ⟨old, by simp [State.passArg, Ty.isByRef, get], ?_⟩
    simp only [paramView, enc, span, ParamView.mk.injEq, blen, and_true, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨inv.holdsRun hh hr (blen ▸ read) blen w, mod_add_le fits⟩
  · cases v <;> simp only [ArgHolds] at h
    rename_i array start len; obtain ⟨home, count, hh, hty, fit, w, small, rfl⟩ := h
    obtain ⟨fits, old, get, bytes, enc, read⟩ := inv.pathValue hh;
    simp only [hty, Ty.size, Ty.shape] at fits enc read
    rw [Ty.encodeIn_eq width _ _ (by simpa [Lower.Ty.holdsRef] using noRef)] at enc
    obtain ⟨elems, bA, bB, bC, rfl, count_eq, eB, rfl, lenA, lenB, -⟩ := Ty.encode_run enc fit
    have hr :
      runIn width home.ty home.addr (some (start, len)) =
        some (home.addr + start * elem.size width, len * elem.size width) := by
      simp [runIn, hty, fit]
    have span := argSpan_some (.slice ex elem) (.slice array start len) hh hr w rfl rfl rfl
    refine ⟨.agg ((elems.drop start).take len), by simp [State.passArg, Ty.isByRef, get], ?_⟩
    simp only [paramView,
      show ((elems.drop start).take len).length = len by
          simp; omega,
      eB, span, ParamView.mk.injEq, lenB, beq_self_eq_true, Bool.true_and, and_true,
      Bool.and_eq_true, decide_eq_true_eq]
    have := Nat.mul_le_mul_right (Ty.size width elem) fit
    refine
      ⟨inv.holdsRun hh hr ?_ lenB w,
        mod_add_le
          (by
            rw [Nat.add_mul] at this; simp only [Ty.size] at this ⊢; omega)⟩
    have :=
      readBytes_part (mem := fst.mem) (addr := home.addr) (pre := bA) (part := bB) (post := bC) read
    rwa [lenA, lenB] at this

/-- Words that show a call's arguments as `ArgsHold` says represent the values the call passes,
with the spans `argSpans` finds. -/
private theorem argsView_holds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {cCall : Bool} :
    ∀ (classes : List ParamClass) (tys : List Ty) (vals : List Val) (ws : List Nat) (i : Nat),
      paramClasses width i tys = .ok classes →
        ArgsHold width (homeIn run scope) cCall classes tys vals ws →
        ∃ passed,
          st.passArgs tys vals = some passed ∧
            argsView width fst.mem classes tys passed ws =
              ⟨true, argSpans width (homeIn run scope) tys vals⟩
  | [], [], [], ws, _, _, h => by
    cases h; exact ⟨[], rfl, by simp only [argsView, argSpans]⟩
  | c :: cs, t :: ts, v :: vs, ws, i, classes, ⟨here, rest⟩ => by
    obtain ⟨c', classOk, cs', csOk, rfl, rfl⟩ := by
      simpa only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq,
        List.cons.injEq] using classes
    obtain ⟨p, hp, view⟩ := paramView_holds inv classOk here;
    obtain ⟨ps, hps, views⟩ := argsView_holds inv _ ts vs _ _ csOk rest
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
  intro i hi j hj;
  simp only [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
  have p := List.pairwise_iff_getElem.1 h
  by_cases hx : (spans[i].exclusive || spans[j].exclusive) = true
  · rcases Nat.lt_trichotomy i j with lt | rfl | gt
    · simp [p i j hi hj lt hx]
    · simp
    · rw [Span.disjoint_comm]; simp [p j i hj hi gt (by simpa [Bool.or_comm] using hx)]
  · simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hx; simp [hx]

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
        simp only [hb, ↓reduceIte, Option.bind_some, List.filterMap_cons];
        cases spanIn width homeOf ty.isExclusive s <;> rfl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.nil_append]
  | [], [] | [], _ :: _ | _ :: _, [] => by
    simp only [argSpans, Borrow.NoAlias.argSpans, List.filterMap_nil]

/-- Two spans of a call's arguments, of which one is exclusive and which do not overlap in Core,
share no byte. -/
private theorem spanIn_apart {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {a b : Borrow.NoAlias.Span}
    {ea eb : Bool} {sa sb : Span} (ha : spanIn width (homeIn run scope) ea a = some sa)
    (hb : spanIn width (homeIn run scope) eb b = some sb)
    (no : (!(ea || eb) || !a.overlaps b) = true) (ex : (ea || eb) = true) :
    sa.disjoint sb = true := by
  obtain ⟨A, hA, ha⟩ := Option.bind_eq_some_iff.1 ha;
  obtain ⟨B, hB, hb⟩ := Option.bind_eq_some_iff.1 hb
  split at ha <;> try cases ha
  split at hb <;> try cases hb
  next wa wb =>
    obtain ⟨⟨la, na⟩, ra, rfl⟩ := Option.map_eq_some_iff.1 ha;
    obtain ⟨⟨lb, nb⟩, rb, rfl⟩ := Option.map_eq_some_iff.1 hb
    obtain ⟨fa, -⟩ := inv.runAccess hA ra; obtain ⟨fb, -⟩ := inv.runAccess hB rb
    simp only [ex, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at no
    rcases Nat.eq_zero_or_pos na with rfl | pa; · simp [Span.disjoint]
    rcases Nat.eq_zero_or_pos nb with rfl | pb; · simp [Span.disjoint]
    simp only [Span.disjoint, Nat.mod_eq_of_lt (show la < 2 ^ width.bits by omega),
      Nat.mod_eq_of_lt (show lb < 2 ^ width.bits by omega), Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq]
    obtain ⟨tya, basa, ca, sela⟩ := homeIn_cell hA; obtain ⟨tyb, basb, cb, selb⟩ := homeIn_cell hB
    by_cases same : a.path.root = b.path.root
    · rw [same, cb] at ca;
      obtain ⟨rfl, rfl, -⟩ := by
        simpa only [Option.some.injEq, Cell.mk.injEq, Place.mem.injEq] using ca
      simp only [Borrow.NoAlias.Span.overlaps, same, beq_self_eq_true, Bool.true_and] at no
      have := SpanAt.apart ⟨⟨_, _, sela, ra⟩⟩ ⟨⟨_, _, selb, rb⟩⟩ no; omega
    · obtain ⟨_, ia⟩ := cellAt_index ca; obtain ⟨_, ib⟩ := cellAt_index cb
      have := selAddr_within width _ _ _ _ _ sela; have := selAddr_within width _ _ _ _ _ selb
      have := runIn_within ra; have := runIn_within rb
      have :=
        inv.apart ((cellsOf run scope).length - 1 - a.path.root)
          ((cellsOf run scope).length - 1 - b.path.root) (by omega)
          ⟨basa, tya.size width, A.writable⟩ ⟨basb, tyb.size width, B.writable⟩
          (by
            rw [ia]; rfl)
          (by
            rw [ib]; rfl)
          (by
            cases ea <;> cases eb <;> simp only [Bool.not_true, Bool.false_or] at wa wb ex ⊢ <;>
              first
              | contradiction
              | (rw [Bool.or_eq_true]; exact .inl wa)
              | (rw [Bool.or_eq_true]; exact .inr wb))
      simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this; omega

/-- The borrow checker's guarantee at a call, as a pairwise relation of the arguments' spans. -/
private theorem apart_pairwise :
    ∀ {l : List (Borrow.NoAlias.Span × Bool)},
      Borrow.NoAlias.apart l = true →
        l.Pairwise fun p q => (!(p.2 || q.2) || !p.1.overlaps q.1) = true
  | [], _ => .nil
  | (s, e) :: rest, h => by
    simp only [Borrow.NoAlias.apart, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons (fun q hq => h.1 q hq) (apart_pairwise h.2)

/-- A span `spanIn` finds is exclusive as asked, and lies inside a cell when it has bytes. -/
public theorem spanIn_cell {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {st : State}
    {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {ex : Bool}
    {s : Borrow.NoAlias.Span} {S : Span} (h : spanIn width (homeIn run scope) ex s = some S) :
    S.exclusive = ex ∧
      (0 < S.len →
        ∃ c ∈ cellsOf run scope,
          ∃ cs, c.span width = some cs ∧ cs.addr ≤ S.addr ∧ S.addr + S.len ≤ cs.addr + cs.len) := by
  obtain ⟨home, hh, h⟩ := Option.bind_eq_some_iff.1 h
  split at h <;> try cases h
  obtain ⟨⟨lo, len⟩, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨fits, -, -, j, ty₀, base, cell, lo₀, hi₀⟩ := inv.runAccess hh hr
  refine ⟨rfl, fun pos => ⟨_, List.mem_of_getElem? cell, _, rfl, ?_⟩⟩
  simp only at pos ⊢; rw [Nat.mod_eq_of_lt (by omega)]; exact ⟨lo₀, hi₀⟩

/-- A call's arguments' words take as many words as their classes. -/
public theorem ArgsHold.length {width : Width} {homeOf : Path → Option PathHome} {cCall : Bool} :
    ∀ {classes : List ParamClass} {tys : List Ty} {vals : List Val} {ws : List Nat},
      ArgsHold width homeOf cCall classes tys vals ws → ws.length = (classes.map (·.wordCount)).sum
  | [], [], [], _, h => by
    cases h; rfl
  | c :: _, _ :: _, _ :: _, ws, ⟨here, rest⟩ => by
    have := here.length; have := rest.length; simp at *; omega
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h | _ :: _, [], _, _, h | _ :: _, _ :: _, [], _, h =>
    by simp [ArgsHold] at h

/-- The words of a call's hidden result pointer: none when the result does not go through one,
and else the address of a buffer of the result's bytes that ends below `2 ^ bits`, may be
written and shares no byte with a cell. Proof-only evidence. -/
@[expose] public def HiddenWords {width : Width} (run : Run width) (scope : Scope) (mem : Memory) (cls : ResultClass)
    (hw : List Nat) : Prop :=
  match cls with
  | .hidden bytes =>
    ∃ h,
      hw = [h] ∧
        h + bytes ≤ 2 ^ width.bits ∧
        mem.writable h bytes = true ∧
        ∀ c ∈ cellsOf run scope, ∀ s, c.span width = some s → s.disjoint ⟨h, bytes, true⟩ = true
  | _ => hw = []

/-- Words that show a call's arguments as `ArgsHold` says, after the words of a hidden result
pointer, are a call's input that represents the values the call passes, when the borrow checker's
guarantee holds at the call. -/
public theorem callView_holds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {cCall : Bool}
    {sig : Sig} {conv : Convention} {vals : List Val} {ws hw : List Nat}
    (convOk : Convention.ofSig width sig = .ok conv)
    (args : ArgsHold width (homeIn run scope) cCall conv.params sig.params vals ws)
    (hidden : HiddenWords run scope fst.mem conv.result hw)
    (sound : Borrow.NoAlias.apart (Borrow.NoAlias.argSpans sig.params vals) = true) :
    ∃ passed,
      st.passArgs sig.params vals = some passed ∧
        callView width sig conv passed (hw ++ ws) fst.mem =
          ⟨true,
            argSpans width (homeIn run scope) sig.params vals ++
              (hiddenSpan conv (hw ++ ws)).toList⟩ := by
  simp only [Convention.ofSig, except_bind_ok, pure, Except.pure, Except.ok.injEq] at convOk
  obtain ⟨params, paramsOk, result, -, rfl⟩ := convOk
  obtain ⟨passed, hp, view⟩ := argsView_holds inv _ _ _ _ _ paramsOk args; have len := args.length
  have pairs :
    (argSpans width (homeIn run scope) sig.params vals).Pairwise fun s t =>
      (s.exclusive || t.exclusive) = true → s.disjoint t = true := by
    rw [argSpans_filterMap]
    refine (apart_pairwise sound).filterMap _ fun p q no S hS T hT ex => ?_
    obtain ⟨eS, -⟩ := spanIn_cell inv hS; obtain ⟨eT, -⟩ := spanIn_cell inv hT
    exact
      spanIn_apart inv hS hT no
        (by
          rw [← eS, ← eT]; exact ex)
  refine ⟨passed, hp, ?_⟩; simp only [callView, CallView.mk.injEq]; unfold HiddenWords at hidden
  cases result with
  | hidden bytes =>
    obtain ⟨h, rfl, fits, writable, apartCells⟩ := hidden
    simp only [paramWords, hiddenSpan, List.singleton_append, List.drop_succ_cons, List.drop_zero,
      view, Option.toList_some, writable, List.length_cons, Convention.argWords, len, Bool.and_true,
      beq_iff_eq, Bool.and_eq_true] at len ⊢
    refine
      ⟨⟨⟨by omega, trivial, by simpa using fits⟩,
          exclusiveApart_of_pairwise
            (List.pairwise_append.2 ⟨pairs, by simp, fun S hS T hT _ => ?_⟩)⟩,
        trivial⟩
    simp only [List.mem_singleton] at hT; subst hT; rw [argSpans_filterMap] at hS
    obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 hS; obtain ⟨-, inCell⟩ := spanIn_cell inv hp
    rcases Nat.eq_zero_or_pos S.len with zero | pos; · simp [Span.disjoint, zero]
    obtain ⟨c, hc, cs, hcs, lo, hi⟩ := inCell pos; have := apartCells c hc cs hcs
    simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢; omega
  | _ =>
    subst hidden;
    simp [paramWords, hiddenSpan, view, Convention.argWords, len, exclusiveApart_of_pairwise pairs]

/-! ## Writing the final values back -/

/-- Memory `mem` with the bytes of memory `M` over every exclusive span, the later last. -/
@[expose] public def copyBack (M : Memory) (spans : List Span) (mem : Memory) : Memory :=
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
        rw [copyBack, List.foldl_cons, ← copyBack, regions]; split <;> rfl, fun a => ?_⟩
    rw [copyBack, List.foldl_cons, ← copyBack, bytes]
    by_cases inRest : ∃ t ∈ rest, t.exclusive = true ∧ t.contains a = true; · simp [inRest]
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
@[expose] public def ArgsOk (width : Width) (homeOf : Path → Option PathHome) (cCall : Bool) (tys : List Ty)
    (vals : List Val) : Prop :=
  ∃ classes ws i,
    paramClasses width i tys = .ok classes ∧ ArgsHold width homeOf cCall classes tys vals ws

private theorem copyBack_write {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {F : Flat.State width.bits} (inv : Inv run scope alloc st F) {M : Memory}
    {path : Path} {home : PathHome} {r : Option (Nat × Nat)} {addr len : Nat} {bytes : List UInt8}
    {spans : List Span} (hh : homeIn run scope path = some home)
    (hr : runIn width home.ty home.addr r = some (addr, len)) (blen : bytes.length = len)
    (enc : M.readBytes (addr % 2 ^ width.bits) bytes.length = bytes) :
    copyBack M (⟨addr % 2 ^ width.bits, len, true⟩ :: spans) F.mem =
      copyBack M spans (F.mem.writeBytes addr bytes) := by
  rw [copyBack, List.foldl_cons, ← copyBack]; dsimp only
  rw [ite_eq_left rfl, ← blen, enc, writeBytes_mod blen (inv.runAccess hh hr).1]

/-- Writing the final values of a call's exclusive references and slices back to their places
keeps `Inv`, with memory that holds the bytes of the callee's memory `M` over their spans. -/
public theorem writeBack_inv {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc} {M : Memory}
    {cCall : Bool} {extra : List Span} :
    ∀ (tys : List Ty) (vals finals : List Val) {st st' : State} {F : Flat.State width.bits},
      Inv run scope alloc st F →
        ArgsOk width (homeIn run scope) cCall tys vals →
        finalsRepresent width M tys (argSpans width (homeIn run scope) tys vals ++ extra) finals =
          true →
        st.writeBack tys vals finals = some st' →
        Inv run scope alloc st'
          { F with mem := copyBack M (argSpans width (homeIn run scope) tys vals) F.mem }
  | [], [], finals, st, st', F, inv, _, _, back => by
    cases finals with
    | nil =>
      simp only [State.writeBack, Option.some.injEq] at back; subst back;
      simpa only [argSpans, copyBack, List.foldl_nil] using inv
    | cons _ _ => simp only [State.writeBack, reduceCtorEq] at back
  | ty :: tys, v :: vs, finals, st, st', F, inv, ⟨_, ws, i, classes, holds⟩, reps, back => by
    obtain ⟨c, classOk, cs, csOk, rfl⟩ := by
      simpa only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq] using classes
    obtain ⟨here, rest⟩ := holds
    have restOk : ArgsOk width (homeIn run scope) cCall tys vs := ⟨_, _, _, csOk, rest⟩
    by_cases byRef : ty.isByRef = false
    · have exF : ty.isExclusive = false := by
        cases ty <;>
          first
          | rfl
          | cases byRef
      have repsTail :
        ∀ sp,
          finalsRepresent width M (ty :: tys) sp finals =
            finalsRepresent width M tys sp finals := by
        intro sp;
        cases ty <;>
          first
          | rfl
          | cases byRef
      simp only [State.writeBack, exF, Bool.false_eq_true, ↓reduceIte, argSpans, argSpan, byRef,
        Option.toList_none, List.nil_append, repsTail] at reps back ⊢
      exact writeBack_inv tys vs finals inv restOk reps back
    rcases ofTy_class classOk with ⟨-, rfl⟩ | ⟨-, -, -, -, -, byVal⟩ |
      ⟨rfl, _, rfl, _, _, _, byVal⟩ |
      ⟨ex, target, rfl, rfl, noRef⟩ | ⟨ex, elem, rfl, rfl, noRef⟩
    · exact absurd rfl byRef
    · exact absurd byVal byRef
    · exact absurd byVal byRef
    · cases v <;> simp only [ArgHolds] at here
      rename_i path; obtain ⟨⟨addr, hty_f, wr⟩, hh, hty, w, -⟩ := here; cases hty
      have hr : runIn width hty_f addr none = some (addr, hty_f.size width) := by simp [runIn]
      have span := argSpan_some (.ref ex hty_f) (.ref path) hh hr w rfl rfl rfl
      simp only [argSpans, span, Option.toList_some, List.cons_append, List.nil_append,
        finalsRepresent, State.writeBack, Ty.isExclusive] at reps back ⊢
      cases ex
      · simpa only [copyBack, List.foldl_cons, Bool.false_eq_true, ↓reduceIte] using
          writeBack_inv tys vs finals inv restOk reps back
      simp only [Bool.not_true, Bool.false_or] at w; subst w
      obtain _ | ⟨final, finals⟩ := finals
      · simp at reps
      simp only [↓reduceIte, Bool.and_eq_true] at reps back ⊢
      obtain ⟨enc, reps⟩ := reps; (split at enc <;> try cases enc);
      next bytes encF =>
        simp only [beq_iff_eq] at enc; (split at back <;> try cases back);
        next st₁ set =>
          simp only [State.writeArg] at set
          obtain ⟨-, old, get, _, oldEnc, -⟩ := inv.pathValue hh;
          simp only [Ty.encodeIn_eq width _ _ noRef] at oldEnc
          have lenNew := (Layout.roundTrip width _ _ _ encF).1;
          have lenOld := (Layout.roundTrip width _ _ _ oldEnc).1
          obtain ⟨st₂, set₂, inv₂⟩ :=
            inv.writePath hh noRef get (pre := []) (post := [])
              (by simpa only [List.nil_append, List.append_nil] using oldEnc)
              (by simpa only [List.nil_append, List.append_nil] using encF) (by omega)
          rw [set] at set₂; cases set₂; rw [copyBack_write inv hh hr lenNew enc]
          simpa only [List.length_nil, Nat.zero_mul, Nat.add_zero] using
            writeBack_inv tys vs finals inv₂ restOk reps back
    · cases v <;> simp only [ArgHolds] at here
      rename_i array start len; obtain ⟨⟨addr, hty_f, wr⟩, count, hh, hty, fit, w, -, -⟩ := here;
      cases hty
      have hr :
        runIn width (.arr elem count) addr (some (start, len)) =
          some (addr + start * elem.size width, len * elem.size width) := by
        simp [runIn, fit]
      have span := argSpan_some (.slice ex elem) (.slice array start len) hh hr w rfl rfl rfl
      simp only [argSpans, span, Option.toList_some, List.cons_append, List.nil_append,
        finalsRepresent, State.writeBack, Ty.isExclusive] at reps back ⊢
      cases ex
      · simpa only [copyBack, List.foldl_cons, Bool.false_eq_true, ↓reduceIte] using
          writeBack_inv tys vs finals inv restOk reps back
      simp only [Bool.not_true, Bool.false_or] at w; subst w
      obtain _ | ⟨final, finals⟩ := finals
      · simp at reps
      cases final <;> simp only [↓reduceIte, Bool.and_eq_true, Bool.false_eq_true] at reps back ⊢
      rename_i new; obtain ⟨enc, reps⟩ := reps; (split at enc <;> try cases enc);
      next bytes encF =>
        simp only [beq_iff_eq] at enc; (split at back <;> try cases back);
        next st₁ set =>
          obtain ⟨-, old, get, _, oldEnc, -⟩ := inv.pathValue hh
          have noRefArr : Lower.Ty.holdsRef (.arr elem count) = false := by
            simpa [Lower.Ty.holdsRef] using noRef
          simp only [Ty.encodeIn_eq width _ _ noRefArr] at oldEnc
          obtain ⟨elems, _, _, _, rfl, -, -, rfl, lenA, lenB, replace⟩ := Ty.encode_run oldEnc fit
          simp only [State.writeArg, get] at set; (split at set <;> try cases set);
          next
            newLen =>
            have lenNew : bytes.length = len * elem.size width := by
              simpa [Ty.size, Ty.shape, newLen] using (Layout.roundTrip width _ _ _ encF).1
            obtain ⟨st₂, set₂, inv₂⟩ :=
              inv.writePath hh noRefArr get oldEnc (replace _ _ newLen encF) (by omega)
            rw [set] at set₂; cases set₂; rw [copyBack_write inv hh hr lenNew enc]
            rw [lenA] at inv₂; exact writeBack_inv tys vs finals inv₂ restOk reps back
  | [], _ :: _, _, _, _, _, _, _, _, back | _ :: _, [], _, _, _, _, _, _, _, back => by
    simp [State.writeBack] at back

end Millipede.Lower.Sim
