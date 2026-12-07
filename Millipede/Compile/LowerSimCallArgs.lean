module

public import Millipede.Compile.LowerSimLayout
public import Millipede.Compile.LowerSimLet
import Millipede.Meta.ProofTactics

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

@[expose] public section

namespace Millipede.Lower.Sim

open Millipede.Core

/-- What the words `ws` of one argument of class `cls` show of the value `v` passed for a
parameter of type `ty`, where `homeOf` finds the homes of paths. Proof-only evidence. -/
def ArgHolds (width : Width) (homeOf : Path → Option PathHome) :
    ParamClass → Ty → Val → List Nat → Prop
  | .none, _, v, ws => v = .unit ∧ ws = []
  | .word size, ty, v, ws => ∃ bytes, ty.encode width v = some bytes ∧ bytes.length = size ∧
      ws = [Layout.bytesToNat bytes]
  | .ref, .ref ex target, .ref path, ws => ∃ home, homeOf path = some home ∧ home.ty = target ∧
      (!ex || home.writable) = true ∧ ws = [home.addr % 2 ^ width.bits]
  | .slice, .slice ex elem, .slice array start len, ws => ∃ home count, homeOf array = some home ∧
      home.ty = .arr elem count ∧ start + len ≤ count ∧ (!ex || home.writable) = true ∧
      len < 2 ^ width.bits ∧ ws = [(home.addr + start * elem.size width) % 2 ^ width.bits, len]
  | _, _, _, _ => False

/-- What the words of a call's arguments show of the values passed, parameter by parameter. -/
def ArgsHold (width : Width) (homeOf : Path → Option PathHome) :
    List ParamClass → List Ty → List Val → List Nat → Prop
  | [], [], [], ws => ws = []
  | c :: cs, t :: ts, v :: vs, ws => ArgHolds width homeOf c t v (ws.take c.wordCount) ∧
      ArgsHold width homeOf cs ts vs (ws.drop c.wordCount)
  | _, _, _, _ => False

/-- A cell of type `Unit` holds `()`. -/
theorem Holds.unit {width : Width} {homeOf : Path → Option PathHome} {fst : Flat.State width.bits}
    {cell : Cell} {v : Val} (h : Holds width homeOf fst cell v) (unit : cell.ty = .unit) :
    v = .unit := by
  unfold Holds at h
  split at h
  · exact h.2
  · simpa [unit, Ty.admits] using h.1
  · split at h <;> simp_all
  · obtain ⟨_, enc, -⟩ := h; rw [unit] at enc; cases v <;> simp_all [Ty.encodeIn]

/-- What the class of a parameter's type says of the type, on a target with 64-bit words. -/
theorem ofTy_class {width : Width} (bits : width.bits = 64) {i : Nat} {ty : Ty} {cls : ParamClass}
    (h : ParamClass.ofTy width i ty = .ok cls) :
    (cls = .none ∧ ty = .unit) ∨
    (∃ size, cls = .word size ∧ Lower.Ty.holdsRef ty = false ∧ ty.size width = size ∧
      size ≤ 8 ∧ Ty.isByRef ty = false) ∨
    (∃ ex target, cls = .ref ∧ ty = .ref ex target ∧ Lower.Ty.holdsRef target = false) ∨
    (∃ ex elem, cls = .slice ∧ ty = .slice ex elem ∧ Lower.Ty.holdsRef elem = false) := by
  have bytes8 : width.bytes = 8 := by simp [Width.bytes, bits]
  unfold ParamClass.ofTy at h
  split at h
  · cases h; exact .inl ⟨rfl, rfl⟩
  · cases h; rename_i s
    have small : s.bytes width ≤ 8 := by cases s <;> simp [Scalar.bytes, bytes8]
    simp only [show s.bytes width ≤ width.bytes by omega, ↓reduceIte]
    exact .inr (.inl ⟨_, rfl, rfl, rfl, small, rfl⟩)
  · split at h <;> cases h
    exact .inr (.inr (.inl ⟨_, _, rfl, rfl, Bool.eq_false_iff.2 ‹_›⟩))
  · split at h <;> cases h
    exact .inr (.inr (.inr ⟨_, _, rfl, rfl, Bool.eq_false_iff.2 ‹_›⟩))
  · split at h; · cases h
    dsimp only at h
    split at h <;> cases h
    refine .inr (.inl ⟨_, rfl, Bool.eq_false_iff.2 ‹_›, rfl, by omega, ?_⟩)
    rename_i t _ _ _ _ _ _; cases t <;> simp_all [Ty.isByRef]

/-- A convention gives the parameters the classes of their types and the result its class. -/
theorem ofSig_parts {width : Width} {sig : Sig} {conv : Convention}
    (h : Convention.ofSig width sig = .ok conv) :
    paramClasses width 0 sig.params = .ok conv.params ∧
      ResultClass.ofTy width sig.result = .ok conv.result := by
  simp only [Convention.ofSig, except_bind_ok, pure, Except.pure, Except.ok.injEq] at h
  obtain ⟨_, h₁, _, h₂, rfl⟩ := h; exact ⟨h₁, h₂⟩

/-- What the code of one argument starts from: the states are related, and the atom has the
checked type and a value. Proof-only evidence. -/
structure ArgStart {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
    (st : State) (fst : Flat.State width.bits) (a : Atom) (ty : Ty) (v : Val) : Prop where
  /-- the states are related -/
  inv : Inv run scope alloc st fst
  /-- the checker's context describes the scope -/
  agrees : ∃ ctx, Agrees scope ctx ∧ Check.atomTy ctx a = .ok ty
  /-- the atom's value -/
  value : a.eval width st.cells = some v

/-- The type `atomSrc` gives an argument is its checked type. -/
theorem ArgStart.srcTy {width : Width} {run : Run width} {scope : Scope} {alloc mid : Alloc}
    {st : State} {fst : Flat.State width.bits} {a : Atom} {ty ty' : Ty} {v : Val}
    {code : Flat.Stmt} {src : Src} (start : ArgStart run scope alloc st fst a ty v)
    (lowered : atomSrc scope a alloc = .ok ((code, src, ty'), mid)) : ty' = ty :=
  let ⟨_, agrees, typed⟩ := start.agrees; atomSrc_typed agrees typed lowered

/-- The operand `atomOperand` gives a word-held atom holds the atom's word after its code, which
changes only temporaries, and a slot it names was allocated. -/
theorem atomOperand_holds {width : Width} {run : Run width} {scope : Scope} {alloc after : Alloc}
    {st : State} {fst : Flat.State width.bits} {a : Atom} {ty : Ty} {v : Val}
    {code : Flat.Stmt} {op : Flat.Operand} (start : ArgStart run scope alloc st fst a ty v)
    (isWord : Ty.isWord ty = true)
    (lowered : atomOperand scope a alloc = .ok ((code, op), after)) :
    ∃ fst', Reaches run.flat code fst fst' ∧ OnlyFresh alloc fst fst' ∧
      (∀ n, op = .slot n → n < after.nextSlot) ∧ ty.admits width v = true ∧
      ∃ w, wordOf (homeIn run scope) ty v = some w ∧ op.eval fst'.frame = BitVec.ofNat width.bits w := by
  simp only [atomOperand, M.bind_ok] at lowered
  obtain ⟨⟨srcCode, src, ty'⟩, mid, srcOk, rest⟩ := lowered
  obtain rfl := start.srcTy srcOk
  obtain ⟨fst₁, found⟩ := atomSrc_found start.inv srcOk start.value
  have grows := grows_atomSrc _ _ _ _ _ srcOk
  cases src with
  | word op' =>
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 rest
    obtain ⟨admits, w, word, opWord⟩ := found.holds
    exact ⟨fst₁, found.reach, found.fresh, fun n h => found.below n (by simp [h, srcSlots]),
      admits, w, word, opWord⟩
  | mem t o =>
    simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at rest
    obtain ⟨t', a₁, ⟨rfl, rfl⟩, load, a₂, loadOk, ⟨rfl, rfl⟩, rfl⟩ := rest
    have grows₂ := (grows_copy _ _ _ _ _ _ _ loadOk).slots
    rw [start.inv.scopeWidth] at loadOk
    obtain ⟨fst₂, reach, w, fresh, holds⟩ := copy_stored (ctx := run.flat)
      (alloc := { mid with nextSlot := mid.nextSlot + 1 }) (fst := fst₁) (dest := .slot mid.nextSlot)
      { bits := start.inv.runOk.bits, grows := Nat.le_refl _, holds := found.holds
        srcBelow := fun n h => Nat.lt_succ_of_lt (found.below n h)
        destBelow := by simp [destReads], fits := by simpa [destFits] using isWord
        room := nofun, pairApart := nofun, memApart := nofun } loadOk
    obtain ⟨admits, w', word, slotEq⟩ := holds
    have := grows.slots
    refine ⟨fst₂, found.reach.seq reach, found.fresh.trans ((OnlyFresh.set grows.slots w).trans
      (fresh.mono (by simp; omega))), fun n h => by cases h; simp at grows₂; omega,
      admits, w', word, by simpa using slotEq⟩
  | none | pair _ => simp at rest

/-- `atomSrc` finds an atom in memory at the start of the bytes its slot points at. -/
theorem atomSrc_mem_zero {scope : Scope} {a : Atom} {alloc mid : Alloc} {code : Flat.Stmt}
    {t o : Nat} {ty : Ty} (h : atomSrc scope a alloc = .ok ((code, .mem t o, ty), mid)) : o = 0 := by
  cases a with
  | var idx =>
    simp only [atomSrc, varSrc] at h
    cases hv : scope.vars[idx]? with
    | none => simp [hv] at h
    | some var =>
      simp only [hv] at h
      cases hh : var.home <;> simp only [hh] at h
      · simp [M.pure_ok] at h
      · revert h; cases var.ty <;> simp [M.pure_ok]
      · simp only [M.bind_ok, freshSlot_ok, M.pure_ok, Prod.mk.injEq] at h
        obtain ⟨_, _, -, ⟨⟨-, h, -⟩, -⟩⟩ := h; cases h; rfl
  | _ => simp [atomSrc, M.pure_ok] at h

/-- An argument of type `Unit` is `()`. -/
theorem ArgStart.unit {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} {a : Atom} {v : Val}
    (start : ArgStart run scope alloc st fst a .unit v) : v = .unit := by
  obtain ⟨ctx, agrees, typed⟩ := start.agrees
  have value := start.value
  cases a with
  | unit => simpa [Atom.eval] using value.symm
  | lit => simp only [Check.atomTy] at typed; split at typed <;> simp at typed
  | var idx =>
    have same := congrArg (·[idx]?) agrees.vars
    simp only [Check.atomTy, Check.Ctx.var, bind, Except.bind, pure, Except.pure] at typed
    cases hc : ctx.vars[idx]? <;> cases hv : scope.vars[idx]? <;>
      simp only [hc, hv, List.getElem?_map, Option.map_some, Option.map_none, reduceCtorEq,
        Option.some.injEq, Except.ok.injEq] at typed same
    rename_i var
    refine (start.inv.cells.2 idx _ v (cellsOf_var hv) value).unit ?_
    have : var.ty = .unit := same ▸ typed
    rw [← this]; unfold varCell; split <;> (try split) <;> rfl

/-- The words `argWords` gives one argument show its value as `ArgHolds` says, after code that
changes only temporaries, and a slot they name was allocated. -/
theorem argWords_holds {width : Width} {run : Run width} {scope : Scope} {alloc after : Alloc}
    {st : State} {fst : Flat.State width.bits} {a : Atom} {ty : Ty} {v : Val} {i : Nat}
    {cls : ParamClass} {code : Flat.Stmt} {ops : List Flat.Operand}
    (start : ArgStart run scope alloc st fst a ty v) (classOk : ParamClass.ofTy width i ty = .ok cls)
    (lowered : argWords scope cls a alloc = .ok ((code, ops), after)) :
    ∃ fst', Reaches run.flat code fst fst' ∧ OnlyFresh alloc fst fst' ∧
      (∀ op ∈ ops, ∀ n, op = .slot n → n < after.nextSlot) ∧
      ArgHolds width (homeIn run scope) cls ty v (ops.map fun op => (op.eval fst'.frame).toNat) := by
  have bits := start.inv.runOk.bits
  have pow : (2 : Nat) ^ width.bits = 2 ^ 64 := by rw [bits]
  rcases ofTy_class bits classOk with ⟨rfl, rfl⟩ | ⟨size, rfl, noRef, sizeEq, small, notRef⟩ |
    ⟨ex, target, rfl, rfl, -⟩ | ⟨ex, elem, rfl, rfl, -⟩
  · -- `()` takes no word
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 lowered
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, by simp, start.unit, rfl⟩
  · -- a value of at most a word is its number, or the number of its bytes
    simp only [argWords, M.bind_ok] at lowered
    obtain ⟨⟨srcCode, src, ty'⟩, mid, srcOk, rest⟩ := lowered
    dsimp only at rest
    obtain rfl := (start.srcTy srcOk).symm
    obtain ⟨fst₁, found⟩ := atomSrc_found start.inv srcOk start.value
    have grows := grows_atomSrc _ _ _ _ _ srcOk
    cases src with
    | word op =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 rest
      obtain ⟨admits, w, word, opWord⟩ := found.holds
      refine ⟨fst₁, found.reach, found.fresh, fun op h n e => found.below n (by
        simp at h; subst h e; simp [srcSlots]), ?_⟩
      cases ty <;> cases v <;> simp only [wordOf, reduceCtorEq, Option.some.injEq] at word
      case ref.ref => simp [Ty.isByRef] at notRef
      rename_i s s' n; obtain rfl := word
      simp only [Ty.admits, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at admits
      obtain ⟨rfl, lt⟩ := admits
      have le := Layout.scalar_size_le width s
      refine ⟨Memory.natBytes n (s.bytes width), by simp [Ty.encode, lt],
        by simpa [Ty.size, Ty.shape] using sizeEq, ?_⟩
      simp [opWord, pow, Layout.bytesToNat_natBytes, Nat.mod_eq_of_lt (by omega : n < 256 ^ s.bytes width),
        Nat.mod_eq_of_lt (show n < 2 ^ 64 by have := Scalar.size_le_64 bits s; omega)]
    | mem t o =>
      obtain rfl := atomSrc_mem_zero srcOk
      simp only [M.bind_ok, freshSlot_ok, M.pure_ok] at rest
      obtain ⟨t', a₁, ⟨rfl, rfl⟩, load, a₂, loadOk, ⟨rfl, rfl⟩, rfl⟩ := rest
      obtain ⟨bytes, enc, fits, readable, read⟩ := found.holds
      rw [Ty.encodeIn_eq width _ ty noRef] at enc
      have len : bytes.length = size := by
        rw [← sizeEq, ← Ty.encodeIn_length width (homeIn run scope) ty v bytes
          (by rw [Ty.encodeIn_eq width _ ty noRef]; exact enc)]
      rw [len] at fits readable read
      simp only [Nat.add_zero] at read
      have tBelow := found.below t (by simp [srcSlots])
      obtain ⟨fst₂, reach, fresh, next, slotEq⟩ := bytesToWord_fresh (ctx := run.flat) loadOk
        { bits, srcBelow := by simp; omega, dstBelow := by simp, apart := by omega, small
          fits := by
            rcases Nat.eq_zero_or_pos size with zero | pos
            · have := (fst₁.frame.slots t).isLt; rw [pow] at this; omega
            · have := fits pos; omega
          readable }
      refine ⟨fst₂, found.reach.seq reach, found.fresh.trans (fresh.mono grows.slots),
        fun op h n e => by simp at h; subst h; cases e; omega, bytes, enc, len, ?_⟩
      · have lt := bytesToNat_lt bytes
        have : (256 : Nat) ^ bytes.length ≤ 2 ^ 64 := by
          rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        simp [slotEq, read, pow, Nat.mod_eq_of_lt (by omega : Layout.bytesToNat bytes < 2 ^ 64)]
    | none | pair _ => simp at rest
  · -- a reference is the address of its target's home
    simp only [argWords, M.bind_ok, M.pure_ok] at lowered
    obtain ⟨⟨c, op⟩, mid, opOk, ⟨rfl, rfl⟩, rfl⟩ := lowered
    obtain ⟨fst₁, reach, fresh, below, -, w, word, opWord⟩ := atomOperand_holds start rfl opOk
    refine ⟨fst₁, reach, fresh, fun op' h n e => by simp at h; subst h; exact below n e, ?_⟩
    cases v <;> simp only [wordOf, reduceCtorEq] at word
    rename_i path
    unfold refAddr at word
    split at word
    · next home hh =>
      split at word <;> cases word
      next cond => exact ⟨home, hh, cond.1, cond.2, by simp [opWord]⟩
    · cases word
  · -- a slice is the address of its first element and its length
    simp only [argWords, M.bind_ok] at lowered
    obtain ⟨⟨srcCode, src, ty'⟩, mid, srcOk, rest⟩ := lowered
    dsimp only at rest
    obtain rfl := (start.srcTy srcOk).symm
    obtain ⟨fst₁, found⟩ := atomSrc_found start.inv srcOk start.value
    cases src with
    | pair f =>
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 rest
      have holds := found.holds
      cases v <;> simp only [SrcAt, Holds] at holds
      rename_i array start len
      obtain ⟨home, count, hh, hty, fit, wr, small, s₁, s₂⟩ := holds
      refine ⟨fst₁, found.reach, found.fresh, fun op h n e => ?_, home, count, hh, hty, fit, wr,
        small, by simp [s₁, s₂, Nat.mod_eq_of_lt small]⟩
      simp at h; rcases h with rfl | rfl <;> cases e <;> exact found.below _ (by simp [srcSlots])
    | none | word _ | mem _ _ => simp at rest

/-- An argument's words are as many as its class takes. -/
theorem ArgHolds.length {width : Width} {homeOf : Path → Option PathHome} {cls : ParamClass}
    {ty : Ty} {v : Val} {ws : List Nat} (h : ArgHolds width homeOf cls ty v ws) :
    ws.length = cls.wordCount := by
  unfold ArgHolds at h
  split at h
  · simp [h.2, ParamClass.wordCount]
  · obtain ⟨_, _, _, rfl⟩ := h; rfl
  · obtain ⟨_, _, _, _, rfl⟩ := h; rfl
  · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := h; rfl
  · exact h.elim

/-- Operands whose slots a run leaves alone keep their words. -/
theorem OnlyFresh.operands {w : Nat} {alloc : Alloc} {fst fst' : Flat.State w}
    (fresh : OnlyFresh alloc fst fst') {ops : List Flat.Operand}
    (below : ∀ op ∈ ops, ∀ n, op = .slot n → n < alloc.nextSlot) :
    ops.map (fun op => (op.eval fst'.frame).toNat) = ops.map (fun op => (op.eval fst.frame).toNat) :=
  List.map_congr_left fun op mem => by
    cases op with
    | slot n => simp [fresh.slots n (below _ mem n rfl)]
    | imm _ => rfl

/-- What the code of a call's arguments starts from. Proof-only evidence. -/
structure ArgsStart {width : Width} (run : Run width) (scope : Scope) (alloc : Alloc)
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

/-- The words `argsWords` gives show the arguments' values as `ArgsHold` says, after code that
changes only temporaries, and a slot they name was allocated. -/
theorem argsWords_holds {width : Width} {run : Run width} {scope : Scope} {st : State} :
    ∀ {classes : List ParamClass} {tys : List Ty} {args : List Atom} {vals : List Val}
      {alloc after : Alloc} {fst : Flat.State width.bits} {code : Flat.Stmt}
      {ops : List Flat.Operand},
      ArgsStart run scope alloc st fst classes tys args vals →
      argsWords scope classes args alloc = .ok ((code, ops), after) →
      ∃ fst', Reaches run.flat code fst fst' ∧ OnlyFresh alloc fst fst' ∧
        (∀ op ∈ ops, ∀ n, op = .slot n → n < after.nextSlot) ∧
        ArgsHold width (homeIn run scope) classes tys vals
          (ops.map fun op => (op.eval fst'.frame).toNat)
  | [], tys, [], vals, alloc, after, fst, code, ops, start, lowered => by
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := M.pure_ok.1 lowered
    obtain ⟨i, classes⟩ := start.classes
    obtain ⟨_, -, checked⟩ := start.checked
    have := start.values
    cases tys <;> simp_all [paramClasses, Check.checkArgs, bind, Except.bind, pure, Except.pure]
    exact ⟨fst, Reaches.skip fst, OnlyFresh.refl _ _, by simp [ArgsHold]⟩
  | c :: cs, tys, a :: as, vals, alloc, after, fst, code, ops, start, lowered => by
    simp only [argsWords, M.bind_ok, M.pure_ok] at lowered
    obtain ⟨⟨c₁, ws⟩, a₁, oneOk, ⟨c₂, wss⟩, a₂, restOk, ⟨rfl, rfl⟩, rfl⟩ := lowered
    obtain ⟨i, classes⟩ := start.classes
    obtain ⟨ctx, agrees, checked⟩ := start.checked
    have values := start.values
    cases tys with
    | nil => simp [paramClasses] at classes
    | cons t ts =>
    simp only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq,
      List.cons.injEq] at classes
    obtain ⟨c', classOk, cs', csOk, rfl, rfl⟩ := classes
    simp only [Check.checkArgs, Check.expectAtom, except_bind_ok] at checked
    obtain ⟨_, ⟨t', typed, same⟩, checkedRest⟩ := checked
    have tEq : t' = t := by
      revert same; cases hb : (t' == t)
      · simp [throw, throwThe, MonadExceptOf.throw]
      · intro _; exact eq_of_beq hb
    subst tEq
    simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at values
    obtain ⟨v, value, vs, valuesRest, rfl⟩ := values
    obtain ⟨fst₁, reach₁, fresh₁, below₁, holds₁⟩ :=
      argWords_holds ⟨start.inv, ⟨ctx, agrees, typed⟩, value⟩ classOk oneOk
    have grows₁ : Alloc.Grows alloc a₁ := (by grows : Grows (argWords scope c' a)) _ _ _ oneOk
    obtain ⟨fst₂, reach₂, fresh₂, below₂, holds₂⟩ := argsWords_holds
      ⟨(fresh₁.inv start.inv).realloc (start.inv.allocated.grow grows₁), ⟨ctx, agrees, checkedRest⟩,
        ⟨_, csOk⟩, valuesRest⟩ restOk
    have grows₂ := grows_argsWords _ _ _ _ _ _ restOk
    have kept := fresh₂.operands below₁
    refine ⟨fst₂, reach₁.seq reach₂, fresh₁.trans (fresh₂.mono grows₁.slots),
      fun op h n e => ?_, ?_⟩
    · rcases List.mem_append.1 h with h | h
      · exact Nat.lt_of_lt_of_le (below₁ op h n e) grows₂.slots
      · exact below₂ op h n e
    · have len := holds₁.length
      simp only [List.length_map] at len
      refine ⟨?_, ?_⟩
      · rw [List.map_append, List.take_append_of_le_length (by simp [len]),
          List.take_of_length_le (by simp [len]), kept]; exact holds₁
      · rw [List.map_append, List.drop_append_of_le_length (by simp [len]),
          List.drop_of_length_le (by simp [len])]
        simpa using holds₂
  | [], _, _ :: _, _, _, _, _, _, _, _, lowered | _ :: _, _, [], _, _, _, _, _, _, _, lowered => by
    simp [argsWords] at lowered

/-! ## What a call's words show -/

/-- An array's encoding is the encodings of three runs of its elements, one after another. -/
theorem Ty.encode_arr_append (width : Width) (elem : Ty) (A B C : List Val) (bytes : List UInt8) :
    Ty.encode width (.arr elem (A ++ B ++ C).length) (.agg (A ++ B ++ C)) = some bytes ↔
      ∃ bA bB bC, Ty.encode width (.arr elem A.length) (.agg A) = some bA ∧
        Ty.encode width (.arr elem B.length) (.agg B) = some bB ∧
        Ty.encode width (.arr elem C.length) (.agg C) = some bC ∧ bytes = bA ++ bB ++ bC := by
  simp [Ty.encode, List.mapM_append, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, by simp⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, _, ⟨c, hc, rfl⟩, rfl⟩
    exact ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, by simp⟩

/-- The bytes a reference or a slice passes, from the home of its path, when it may pass them:
its first byte, as a word holds it, its number of bytes, and whether it is exclusive. -/
def spanIn (width : Width) (homeOf : Path → Option PathHome) (exclusive : Bool)
    (s : Borrow.NoAlias.Span) : Option Span :=
  (homeOf s.path).bind fun home =>
    if (!exclusive || home.writable) = true then
      (runIn width home.ty home.addr s.run).map fun r => ⟨r.1 % 2 ^ width.bits, r.2, exclusive⟩
    else none

/-- The span an argument of a parameter type passes, if it passes one. -/
def argSpan (width : Width) (homeOf : Path → Option PathHome) (ty : Ty) (v : Val) : Option Span :=
  if ty.isByRef then (Borrow.NoAlias.Span.ofVal v).bind (spanIn width homeOf ty.isExclusive)
  else none

/-- The spans the arguments of a call pass, in parameter order. -/
def argSpans (width : Width) (homeOf : Path → Option PathHome) : List Ty → List Val → List Span
  | ty :: tys, v :: vs => (argSpan width homeOf ty v).toList ++ argSpans width homeOf tys vs
  | _, _ => []

/-- A run of a place's bytes lies inside a cell, ends below `2 ^ bits` and is readable, and
writable where the run may write when the place may be written. -/
theorem Inv.runAccess {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {path : Path} {home : PathHome} (h : homeIn run scope path = some home)
    {r : Option (Nat × Nat)} {lo len : Nat} (hr : runIn width home.ty home.addr r = some (lo, len)) :
    lo + len ≤ 2 ^ width.bits ∧ fst.mem.readable lo len = true ∧
      (home.writable = true → fst.mem.writable lo len = true ∧
        ∀ a, lo ≤ a → a < lo + len → run.mayWrite a) ∧
      ∃ (j : Nat) (ty₀ : Ty) (base : Nat),
        (cellsOf run scope)[j]? = some ⟨ty₀, .mem base, home.writable⟩ ∧
        base ≤ lo ∧ lo + len ≤ base + ty₀.size width := by
  obtain ⟨j, ty₀, base, cell, lo₀, hi₀⟩ := homeIn_within inv h
  obtain ⟨lo₁, hi₁⟩ := runIn_within hr
  obtain ⟨fits, readable, writable⟩ :=
    inv.spans _ (List.mem_of_getElem? cell) ⟨base, ty₀.size width, home.writable⟩ rfl
  simp only at fits readable writable
  have within : lo - base + len ≤ ty₀.size width := by omega
  have shift : base + (lo - base) = lo := by omega
  have r := readable_within readable within
  rw [shift] at r
  refine ⟨by omega, r, fun w => ?_, j, ty₀, base, cell, by omega, by omega⟩
  have wr := writable_within (writable w).1 within
  rw [shift] at wr
  exact ⟨wr, fun a l h => (writable w).2 a (by simp [Span.contains]; omega)⟩

/-- Memory holds bytes read from a run of a place's bytes, at the run's first byte as a word
holds it, and they may be accessed as the place may. -/
theorem Inv.holdsRun {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {path : Path} {home : PathHome} (h : homeIn run scope path = some home)
    {r : Option (Nat × Nat)} {lo len : Nat} (hr : runIn width home.ty home.addr r = some (lo, len))
    {bytes : List UInt8} (read : fst.mem.readBytes lo len = bytes) (blen : bytes.length = len)
    {ex : Bool} (w : (!ex || home.writable) = true) :
    holdsBytes fst.mem (lo % 2 ^ width.bits) bytes ex = true := by
  obtain ⟨fits, readable, writable, -⟩ := inv.runAccess h hr
  rcases Nat.eq_zero_or_pos len with zero | pos
  · subst zero; obtain rfl := List.eq_nil_of_length_eq_zero blen
    simp [holdsBytes, Memory.readBytes, Memory.readable, Memory.writable]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp only [holdsBytes, blen, read, beq_self_eq_true, Bool.true_and]
  cases ex
  · exact readable
  · exact (writable (by simpa using w)).1

/-- An address and a size that end at most at `2 ^ bits` end there with the address taken
modulo `2 ^ bits`. -/
theorem mod_add_le {a size n : Nat} (h : a + size ≤ 2 ^ n) : a % 2 ^ n + size ≤ 2 ^ n := by
  rcases Nat.eq_zero_or_pos size with rfl | pos
  · exact Nat.le_of_lt (by simpa using Nat.mod_lt a (Nat.two_pow_pos n))
  · rw [Nat.mod_eq_of_lt (by omega)]; exact h

/-- Words that show an argument's value as `ArgHolds` says represent the value the call passes
for it, and the span they pass is the one `argSpan` finds. -/
theorem paramView_holds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {i : Nat}
    {cls : ParamClass} {ty : Ty} {v : Val} {ws : List Nat}
    (classOk : ParamClass.ofTy width i ty = .ok cls)
    (h : ArgHolds width (homeIn run scope) cls ty v ws) :
    ∃ p, st.passArg ty v = some p ∧
      paramView width fst.mem cls ty p ws = ⟨true, argSpan width (homeIn run scope) ty v⟩ := by
  have bits := inv.runOk.bits
  rcases ofTy_class bits classOk with ⟨rfl, rfl⟩ | ⟨size, rfl, noRef, sizeEq, small, byVal⟩ |
    ⟨ex, target, rfl, rfl, noRef⟩ | ⟨ex, elem, rfl, rfl, noRef⟩
  · obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, rfl, by simp [paramView, argSpan, Ty.isByRef]⟩
  · obtain ⟨bytes, enc, len, rfl⟩ := h
    refine ⟨v, by simp [State.passArg, byVal], ?_⟩
    have lt := bytesToNat_lt bytes
    rw [len, show (256 : Nat) ^ size = 2 ^ (8 * size) by rw [Nat.pow_mul]] at lt
    simp [paramView, enc, Nat.mod_eq_of_lt lt, argSpan, byVal]
  · cases v <;> simp only [ArgHolds] at h
    rename_i path
    obtain ⟨home, hh, hty, w, rfl⟩ := h
    obtain ⟨-, old, get, bytes, enc, read⟩ := inv.pathValue hh
    simp only at enc read
    rw [hty, Ty.encodeIn_eq width _ _ noRef] at enc
    have blen := (Layout.roundTrip width _ _ _ enc).1
    have hr : runIn width home.ty home.addr none = some (home.addr, target.size width) := by
      simp [runIn, hty]
    refine ⟨old, by simp [State.passArg, Ty.isByRef, get], ?_⟩
    simp only [paramView, enc, argSpan, Ty.isByRef, Ty.isExclusive, Borrow.NoAlias.Span.ofVal,
      Option.bind_some, spanIn, hh, w, ↓reduceIte, hr, Option.map_some, ParamView.mk.injEq, blen,
      and_true]
    rw [blen] at read
    have fits := (inv.pathValue hh).1
    rw [hty] at fits
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨inv.holdsRun hh hr read blen w, mod_add_le fits⟩
  · cases v <;> simp only [ArgHolds] at h
    rename_i array start len
    obtain ⟨home, count, hh, hty, fit, w, small, rfl⟩ := h
    obtain ⟨-, old, get, bytes, enc, read⟩ := inv.pathValue hh
    simp only at enc read
    rw [hty, Ty.encodeIn_eq width _ _ (by simpa [Lower.Ty.holdsRef] using noRef)] at enc
    cases old <;> simp only [Ty.encode, reduceCtorEq] at enc
    rename_i elems
    split at enc
    · next count_eq =>
      -- the slice's elements are a run of the array's
      have split := List.take_append_drop start elems
      rw [← List.take_append_drop len (elems.drop start), List.drop_drop, ← List.append_assoc]
        at split
      have enc' : Ty.encode width (.arr elem elems.length) (.agg elems) = some bytes := by
        simp only [Ty.encode, ↓reduceIte]; exact enc
      rw [← split] at enc'
      obtain ⟨bA, bB, bC, eA, eB, eC, rfl⟩ := (Ty.encode_arr_append width elem _ _ _ _).1 enc'
      have lenA := (Layout.roundTrip width _ _ _ eA).1
      have lenB := (Layout.roundTrip width _ _ _ eB).1
      have takeLen : (elems.take start).length = start := by simp; omega
      have subLen : ((elems.drop start).take len).length = len := by simp; omega
      simp only [takeLen, subLen, Ty.size, Ty.shape] at lenA lenB eB
      have hr : runIn width home.ty home.addr (some (start, len)) =
          some (home.addr + start * elem.size width, len * elem.size width) := by
        simp [runIn, hty, fit]
      refine ⟨.agg ((elems.drop start).take len), by simp [State.passArg, Ty.isByRef, get], ?_⟩
      simp only [paramView, subLen, eB, argSpan, Ty.isByRef, Ty.isExclusive,
        Borrow.NoAlias.Span.ofVal, Option.bind_some, spanIn, hh, w, ↓reduceIte, hr,
        Option.map_some, ParamView.mk.injEq, lenB, beq_self_eq_true, Bool.true_and, and_true]
      have fits := (inv.pathValue hh).1
      rw [hty] at fits
      simp only [Ty.size, Ty.shape] at fits
      have := Nat.mul_le_mul_right (Ty.size width elem) fit
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨inv.holdsRun hh hr ?_ lenB w, mod_add_le (by rw [Nat.add_mul] at this; simp only [Ty.size] at this ⊢; omega)⟩
      have := readBytes_part (mem := fst.mem) (addr := home.addr) (pre := bA) (part := bB)
        (post := bC) read
      rwa [lenA, lenB] at this
    · cases enc


/-- Words that show a call's arguments as `ArgsHold` says represent the values the call passes,
with the spans `argSpans` finds. -/
theorem argsView_holds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) :
    ∀ (classes : List ParamClass) (tys : List Ty) (vals : List Val) (ws : List Nat) (i : Nat),
      paramClasses width i tys = .ok classes →
      ArgsHold width (homeIn run scope) classes tys vals ws →
      ∃ passed, st.passArgs tys vals = some passed ∧
        argsView width fst.mem classes tys passed ws = ⟨true, argSpans width (homeIn run scope) tys vals⟩
  | [], [], [], ws, _, _, h => ⟨[], rfl, by simp_all [ArgsHold, argsView, argSpans]⟩
  | c :: cs, t :: ts, v :: vs, ws, i, classes, h => by
    simp only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq,
      List.cons.injEq] at classes
    obtain ⟨c', classOk, cs', csOk, rfl, rfl⟩ := classes
    obtain ⟨here, rest⟩ := h
    obtain ⟨p, hp, view⟩ := paramView_holds inv classOk here
    obtain ⟨ps, hps, views⟩ := argsView_holds inv _ ts vs _ _ csOk rest
    exact ⟨p :: ps, by simp [State.passArgs, hp, hps], by simp [argsView, view, views, argSpans]⟩
  | [], _ :: _, _, _, _, classes, _ => by
    simp only [paramClasses, except_bind_ok] at classes
    obtain ⟨_, _, _, _, h⟩ := classes; simp [pure, Except.pure] at h
  | _ :: _, [], _, _, _, classes, _ => by simp [paramClasses] at classes
  | [], [], _ :: _, _, _, _, h | _ :: _, _ :: _, [], _, _, _, h => by simp [ArgsHold] at h

/-! ## Exclusive spans lie apart -/

/-- Spans of which every exclusive one shares no byte with another, as a pairwise relation, lie
apart as a call needs. -/
theorem exclusiveApart_of_pairwise {spans : List Span}
    (h : spans.Pairwise fun s t => (s.exclusive || t.exclusive) = true → s.disjoint t = true) :
    exclusiveApart spans = true := by
  simp only [exclusiveApart, List.all_eq_true, List.mem_range]
  intro i hi j hj
  rcases Nat.lt_trichotomy i j with lt | rfl | gt
  · have := List.pairwise_iff_getElem.1 h i j hi hj lt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some]
    cases hx : (spans[i].exclusive || spans[j].exclusive) <;> simp_all
  · simp
  · have := List.pairwise_iff_getElem.1 h j i hj hi gt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj, Option.getD_some]
    rw [Span.disjoint_comm]
    cases hx : (spans[j].exclusive || spans[i].exclusive) <;> simp_all [Bool.or_comm]

/-- The spans `argSpans` finds are those of the borrow checker's spans that have a home. -/
theorem argSpans_filterMap (width : Width) (homeOf : Path → Option PathHome) :
    ∀ (tys : List Ty) (vals : List Val), argSpans width homeOf tys vals =
      (Borrow.NoAlias.argSpans tys vals).filterMap fun p => spanIn width homeOf p.2 p.1
  | ty :: tys, v :: vs => by
    simp only [argSpans, Borrow.NoAlias.argSpans, argSpan, argSpans_filterMap width homeOf tys vs]
    by_cases hb : ty.isByRef
    · cases Borrow.NoAlias.Span.ofVal v <;> simp only [hb, ↓reduceIte, Option.bind_none,
        Option.toList_none, List.nil_append, Option.bind_some, List.filterMap_cons]
      cases spanIn width homeOf ty.isExclusive _ <;> simp
    · simp [hb]
  | [], _ | _ :: _, [] => by simp [argSpans, Borrow.NoAlias.argSpans]

/-- Two spans of a call's arguments, of which one is exclusive and which do not overlap in Core,
share no byte. -/
theorem spanIn_apart {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {a b : Borrow.NoAlias.Span} {ea eb : Bool} {sa sb : Span}
    (ha : spanIn width (homeIn run scope) ea a = some sa)
    (hb : spanIn width (homeIn run scope) eb b = some sb)
    (no : (!(ea || eb) || !a.overlaps b) = true) (ex : (ea || eb) = true) :
    sa.disjoint sb = true := by
  simp only [spanIn, Option.bind_eq_some_iff] at ha hb
  obtain ⟨A, hA, ha⟩ := ha
  obtain ⟨B, hB, hb⟩ := hb
  split at ha <;> try cases ha
  split at hb <;> try cases hb
  next wa wb =>
  obtain ⟨⟨la, na⟩, ra, rfl⟩ := Option.map_eq_some_iff.1 ha
  obtain ⟨⟨lb, nb⟩, rb, rfl⟩ := Option.map_eq_some_iff.1 hb
  obtain ⟨fa, -⟩ := inv.runAccess hA ra
  obtain ⟨fb, -⟩ := inv.runAccess hB rb
  simp only [ex, Bool.not_true, Bool.false_or, Bool.not_eq_true'] at no
  rcases Nat.eq_zero_or_pos na with za | pa
  · simp [Span.disjoint, za]
  rcases Nat.eq_zero_or_pos nb with zb | pb
  · simp [Span.disjoint, zb]
  have pow := Nat.mod_eq_of_lt (show la < 2 ^ width.bits by omega)
  have pow' := Nat.mod_eq_of_lt (show lb < 2 ^ width.bits by omega)
  simp only [Span.disjoint, pow, pow', Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  obtain ⟨tya, basa, ca, sela⟩ := homeIn_cell hA
  obtain ⟨tyb, basb, cb, selb⟩ := homeIn_cell hB
  by_cases same : a.path.root = b.path.root
  · -- one cell: the paths do not overlap below it
    rw [same, cb] at ca
    simp only [Option.some.injEq, Cell.mk.injEq, Place.mem.injEq] at ca
    obtain ⟨rfl, rfl, -⟩ := ca
    simp only [Borrow.NoAlias.Span.overlaps, same, beq_self_eq_true, Bool.true_and] at no
    have := SpanAt.apart ⟨⟨_, _, sela, ra⟩⟩ ⟨⟨_, _, selb, rb⟩⟩ no
    omega
  · -- two cells, one of which may be written, share no byte
    obtain ⟨lta, ia⟩ := cellAt_index ca
    obtain ⟨ltb, ib⟩ := cellAt_index cb
    have := selAddr_within width _ _ _ _ _ sela
    have := selAddr_within width _ _ _ _ _ selb
    have := runIn_within ra
    have := runIn_within rb
    have := inv.apart ((cellsOf run scope).length - 1 - a.path.root)
      ((cellsOf run scope).length - 1 - b.path.root) (by omega) ⟨basa, tya.size width, A.writable⟩
      ⟨basb, tyb.size width, B.writable⟩ (by rw [ia]; rfl) (by rw [ib]; rfl)
      (by cases ea <;> cases eb <;> simp_all)
    simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    omega

/-- The borrow checker's guarantee at a call, as a pairwise relation of the arguments' spans. -/
theorem apart_pairwise : ∀ {l : List (Borrow.NoAlias.Span × Bool)}, Borrow.NoAlias.apart l = true →
    l.Pairwise fun p q => (!(p.2 || q.2) || !p.1.overlaps q.1) = true
  | [], _ => .nil
  | (s, e) :: rest, h => by
    simp only [Borrow.NoAlias.apart, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons (fun q hq => h.1 q hq) (apart_pairwise h.2)

/-- A span `spanIn` finds is exclusive as asked, and lies inside a cell when it has bytes. -/
theorem spanIn_cell {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst)
    {ex : Bool} {s : Borrow.NoAlias.Span} {S : Span}
    (h : spanIn width (homeIn run scope) ex s = some S) :
    S.exclusive = ex ∧ (0 < S.len → ∃ c ∈ cellsOf run scope, ∃ cs, c.span width = some cs ∧
      cs.addr ≤ S.addr ∧ S.addr + S.len ≤ cs.addr + cs.len) := by
  simp only [spanIn, Option.bind_eq_some_iff] at h
  obtain ⟨home, hh, h⟩ := h
  split at h <;> try cases h
  obtain ⟨⟨lo, len⟩, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨fits, -, -, j, ty₀, base, cell, lo₀, hi₀⟩ := inv.runAccess hh hr
  refine ⟨rfl, fun pos => ⟨_, List.mem_of_getElem? cell, _, rfl, ?_⟩⟩
  simp only at pos ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨lo₀, hi₀⟩

/-- A call's arguments' words take as many words as their classes. -/
theorem ArgsHold.length {width : Width} {homeOf : Path → Option PathHome} :
    ∀ {classes : List ParamClass} {tys : List Ty} {vals : List Val} {ws : List Nat},
      ArgsHold width homeOf classes tys vals ws → ws.length = (classes.map (·.wordCount)).sum
  | [], [], [], _, h => by simp_all [ArgsHold]
  | c :: _, _ :: _, _ :: _, ws, ⟨here, rest⟩ => by
    have := here.length; have := rest.length
    simp only [List.length_take, List.length_drop] at *
    simp only [List.map_cons, List.sum_cons]; omega
  | [], _ :: _, _, _, h | [], [], _ :: _, _, h | _ :: _, [], _, _, h
  | _ :: _, _ :: _, [], _, h => by simp [ArgsHold] at h

/-- The words of a call's hidden result pointer: none when the result does not go through one,
and else the address of a buffer of the result's bytes that ends below `2 ^ bits`, may be
written and shares no byte with a cell. Proof-only evidence. -/
def HiddenWords {width : Width} (run : Run width) (scope : Scope) (mem : Memory)
    (cls : ResultClass) (hw : List Nat) : Prop :=
  match cls with
  | .hidden bytes => ∃ h, hw = [h] ∧ h + bytes ≤ 2 ^ width.bits ∧ mem.writable h bytes = true ∧
      ∀ c ∈ cellsOf run scope, ∀ s, c.span width = some s → s.disjoint ⟨h, bytes, true⟩ = true
  | _ => hw = []

/-- Words that show a call's arguments as `ArgsHold` says, after the words of a hidden result
pointer, are a call's input that represents the values the call passes, when the borrow checker's
guarantee holds at the call. -/
theorem callView_holds {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {st : State} {fst : Flat.State width.bits} (inv : Inv run scope alloc st fst) {sig : Sig}
    {conv : Convention} {vals : List Val} {ws hw : List Nat}
    (convOk : Convention.ofSig width sig = .ok conv)
    (args : ArgsHold width (homeIn run scope) conv.params sig.params vals ws)
    (hidden : HiddenWords run scope fst.mem conv.result hw)
    (sound : Borrow.NoAlias.apart (Borrow.NoAlias.argSpans sig.params vals) = true) :
    ∃ passed, st.passArgs sig.params vals = some passed ∧
      callView width sig conv passed (hw ++ ws) fst.mem =
        ⟨true, argSpans width (homeIn run scope) sig.params vals ++
          (hiddenSpan conv (hw ++ ws)).toList⟩ := by
  simp only [Convention.ofSig, except_bind_ok, pure, Except.pure, Except.ok.injEq] at convOk
  obtain ⟨params, paramsOk, result, -, rfl⟩ := convOk
  obtain ⟨passed, hp, view⟩ := argsView_holds inv _ _ _ _ _ paramsOk args
  have len := args.length
  -- the spans of the arguments lie apart, and apart from the hidden buffer
  have pairs : (argSpans width (homeIn run scope) sig.params vals).Pairwise
      fun s t => (s.exclusive || t.exclusive) = true → s.disjoint t = true := by
    rw [argSpans_filterMap]
    refine (apart_pairwise sound).filterMap _ fun p q no S hS T hT ex => ?_
    obtain ⟨eS, -⟩ := spanIn_cell inv hS
    obtain ⟨eT, -⟩ := spanIn_cell inv hT
    exact spanIn_apart inv hS hT no (by rw [← eS, ← eT]; exact ex)
  refine ⟨passed, hp, ?_⟩
  simp only [callView, CallView.mk.injEq]
  unfold HiddenWords at hidden
  cases result with
  | hidden bytes =>
    obtain ⟨h, rfl, fits, writable, apartCells⟩ := hidden
    simp only [paramWords, hiddenSpan, List.singleton_append, List.drop_succ_cons, List.drop_zero,
      view, Option.toList_some, writable, List.length_cons, Convention.argWords, len,
      Bool.and_true, beq_iff_eq, Bool.and_eq_true] at len ⊢
    refine ⟨⟨⟨by omega, trivial, by simpa using fits⟩, exclusiveApart_of_pairwise
      (List.pairwise_append.2 ⟨pairs, by simp, fun S hS T hT _ => ?_⟩)⟩, trivial⟩
    simp only [List.mem_singleton] at hT; subst hT
    rw [argSpans_filterMap] at hS
    obtain ⟨p, -, hp⟩ := List.mem_filterMap.1 hS
    obtain ⟨-, inCell⟩ := spanIn_cell inv hp
    rcases Nat.eq_zero_or_pos S.len with zero | pos
    · simp [Span.disjoint, zero]
    obtain ⟨c, hc, cs, hcs, lo, hi⟩ := inCell pos
    have := apartCells c hc cs hcs
    simp only [Span.disjoint, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at this ⊢
    omega
  | _ =>
    subst hidden
    simp [paramWords, hiddenSpan, view, Convention.argWords, len,
      exclusiveApart_of_pairwise pairs]

/-! ## Writing the final values back -/

/-- Memory `mem` with the bytes of memory `M` over every exclusive span, the later last. -/
def copyBack (M : Memory) (spans : List Span) (mem : Memory) : Memory :=
  spans.foldl (fun m s => if s.exclusive then m.writeBytes s.addr (M.readBytes s.addr s.len) else m)
    mem

/-- Copying bytes back keeps the regions, gives `M`'s bytes over the exclusive spans and keeps
every other byte. -/
theorem copyBack_bytes (M : Memory) : ∀ (spans : List Span) (mem : Memory),
    (copyBack M spans mem).regions = mem.regions ∧ ∀ a, (copyBack M spans mem).bytes a =
      if ∃ s ∈ spans, s.exclusive = true ∧ s.contains a = true then M.bytes a else mem.bytes a
  | [], mem => by simp [copyBack]
  | s :: rest, mem => by
    obtain ⟨regions, bytes⟩ := copyBack_bytes M rest
      (if s.exclusive then mem.writeBytes s.addr (M.readBytes s.addr s.len) else mem)
    refine ⟨by rw [copyBack, List.foldl_cons, ← copyBack, regions]; split <;> rfl, fun a => ?_⟩
    rw [copyBack, List.foldl_cons, ← copyBack, bytes]
    by_cases inRest : ∃ t ∈ rest, t.exclusive = true ∧ t.contains a = true
    · simp only [inRest, ↓reduceIte, List.mem_cons, exists_eq_or_imp, or_true]
    · simp only [inRest, ↓reduceIte, List.mem_cons, exists_eq_or_imp, or_false]
      by_cases ex : s.exclusive <;> simp only [ex, ↓reduceIte, true_and, Bool.false_eq_true,
        false_and]
      split
      · next h =>
        simp only [Memory.writeBytes, Memory.readBytes, Span.contains, Bool.and_eq_true,
          decide_eq_true_eq] at h ⊢
        simp [h, List.getD_eq_getElem?_getD, List.getElem?_range (show a - s.addr < s.len by omega),
          Nat.add_sub_cancel' h.1]
      · next h =>
        simp only [Memory.writeBytes, Memory.readBytes, Span.contains, Bool.and_eq_true,
          decide_eq_true_eq, List.length_map, List.length_range] at h ⊢
        simp [h]

/-- Bytes that end below `2 ^ bits` are written at their address taken modulo `2 ^ bits`. -/
theorem writeBytes_mod {mem : Memory} {addr n bits : Nat} {bytes : List UInt8}
    (len : bytes.length = n) (fits : addr + n ≤ 2 ^ bits) :
    mem.writeBytes (addr % 2 ^ bits) bytes = mem.writeBytes addr bytes := by
  rcases Nat.eq_zero_or_pos n with zero | pos
  · simp [List.eq_nil_of_length_eq_zero (len.trans zero), writeBytes_nil]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-- The parameters' types allow the call and the words show the arguments, for some classes.
Proof-only evidence. -/
def ArgsOk (width : Width) (homeOf : Path → Option PathHome) (tys : List Ty) (vals : List Val) :
    Prop :=
  ∃ classes ws i, paramClasses width i tys = .ok classes ∧ ArgsHold width homeOf classes tys vals ws

/-- Writing the final values of a call's exclusive references and slices back to their places
keeps `Inv`, with memory that holds the bytes of the callee's memory `M` over their spans. -/
theorem writeBack_inv {width : Width} {run : Run width} {scope : Scope} {alloc : Alloc}
    {M : Memory} {extra : List Span} : ∀ (tys : List Ty) (vals finals : List Val) {st st' : State}
      {F : Flat.State width.bits}, Inv run scope alloc st F →
      ArgsOk width (homeIn run scope) tys vals →
      finalsRepresent width M tys (argSpans width (homeIn run scope) tys vals ++ extra) finals =
        true →
      st.writeBack tys vals finals = some st' →
      Inv run scope alloc st'
        { F with mem := copyBack M (argSpans width (homeIn run scope) tys vals) F.mem }
  | [], [], finals, st, st', F, inv, _, reps, back => by
    cases finals <;> simp_all [State.writeBack, finalsRepresent, argSpans, copyBack]
  | ty :: tys, v :: vs, finals, st, st', F, inv, ⟨_, ws, i, classes, holds⟩, reps, back => by
    simp only [paramClasses, except_bind_ok, pure, Except.pure, Except.ok.injEq] at classes
    obtain ⟨c, classOk, cs, csOk, rfl⟩ := classes
    obtain ⟨here, rest⟩ := holds
    have restOk : ArgsOk width (homeIn run scope) tys vs := ⟨_, _, _, csOk, rest⟩
    rcases ofTy_class inv.runOk.bits classOk with ⟨rfl, rfl⟩ | ⟨size, rfl, -, -, -, byVal⟩ |
      ⟨ex, target, rfl, rfl, noRef⟩ | ⟨ex, elem, rfl, rfl, noRef⟩
    · simp only [State.writeBack, Ty.isExclusive, finalsRepresent, argSpans, argSpan, Ty.isByRef,
        Bool.false_eq_true, ↓reduceIte, Option.toList_none, List.nil_append] at reps back ⊢
      exact writeBack_inv tys vs finals inv restOk reps back
    · have exF : ty.isExclusive = false := by cases ty <;> simp_all [Ty.isByRef, Ty.isExclusive]
      have repsTail : ∀ sp, finalsRepresent width M (ty :: tys) sp finals =
          finalsRepresent width M tys sp finals := by
        intro sp; cases ty <;> simp_all [finalsRepresent, Ty.isByRef]
      simp only [State.writeBack, exF, Bool.false_eq_true, ↓reduceIte, argSpans, argSpan, byVal,
        Option.toList_none, List.nil_append, repsTail] at reps back ⊢
      exact writeBack_inv tys vs finals inv restOk reps back
    · cases v <;> simp only [ArgHolds] at here
      rename_i path
      obtain ⟨home, hh, hty, w, -⟩ := here
      have hr : runIn width home.ty home.addr none = some (home.addr, target.size width) := by
        simp [runIn, hty]
      have span : argSpan width (homeIn run scope) (.ref ex target) (.ref path) =
          some ⟨home.addr % 2 ^ width.bits, target.size width, ex⟩ := by
        simp [argSpan, Ty.isByRef, Ty.isExclusive, Borrow.NoAlias.Span.ofVal, spanIn, hh, hr]
        cases ex <;> simp_all
      simp only [argSpans, span, Option.toList_some, List.cons_append, finalsRepresent,
        State.writeBack, Ty.isExclusive] at reps back ⊢
      cases ex
      · simp only [Bool.false_eq_true, ↓reduceIte] at reps back ⊢
        simpa [copyBack] using writeBack_inv tys vs finals inv restOk reps back
      obtain _ | ⟨final, finals⟩ := finals; · simp at reps
      simp only [↓reduceIte, Bool.and_eq_true] at reps back ⊢
      obtain ⟨enc, reps⟩ := reps
      split at enc <;> try cases enc
      next bytes encF =>
      simp only [beq_iff_eq] at enc
      split at back <;> try cases back
      rename_i st₁ set
      simp only [State.writeArg] at set
      obtain ⟨-, old, get, oldBytes, oldEnc, -⟩ := inv.pathValue hh
      simp only at oldEnc
      rw [hty, Ty.encodeIn_eq width _ _ noRef] at oldEnc
      have home' : homeIn run scope path = some ⟨home.addr, target, true⟩ := by
        rw [hh]; cases home; simp_all
      have lenNew := (Layout.roundTrip width _ _ _ encF).1
      have lenOld := (Layout.roundTrip width _ _ _ oldEnc).1
      obtain ⟨st₂, set₂, inv₂⟩ := inv.writePath home' noRef get (pre := []) (post := [])
        (by simpa using oldEnc) (by simpa using encF) (by omega)
      rw [set] at set₂; cases set₂
      rw [copyBack, List.foldl_cons, ← copyBack, if_pos rfl, ← lenNew, enc,
        writeBytes_mod rfl (lenNew ▸ (inv.runAccess hh hr).1)]
      simpa using writeBack_inv tys vs finals inv₂ restOk reps back
    · cases v <;> simp only [ArgHolds] at here
      rename_i array start len
      obtain ⟨home, count, hh, hty, fit, w, -, -⟩ := here
      have hr : runIn width home.ty home.addr (some (start, len)) =
          some (home.addr + start * elem.size width, len * elem.size width) := by
        simp [runIn, hty, fit]
      have span : argSpan width (homeIn run scope) (.slice ex elem) (.slice array start len) =
          some ⟨(home.addr + start * elem.size width) % 2 ^ width.bits,
            len * elem.size width, ex⟩ := by
        simp [argSpan, Ty.isByRef, Ty.isExclusive, Borrow.NoAlias.Span.ofVal, spanIn, hh, hr]
        cases ex <;> simp_all
      simp only [argSpans, span, Option.toList_some, List.cons_append, finalsRepresent,
        State.writeBack, Ty.isExclusive] at reps back ⊢
      cases ex
      · simp only [Bool.false_eq_true, ↓reduceIte] at reps back ⊢
        simpa [copyBack] using writeBack_inv tys vs finals inv restOk reps back
      obtain _ | ⟨final, finals⟩ := finals; · simp at reps
      cases final <;> simp only [↓reduceIte, Bool.and_eq_true, Bool.false_eq_true] at reps back ⊢
      rename_i new
      obtain ⟨enc, reps⟩ := reps
      split at enc <;> try cases enc
      next bytes encF =>
      simp only [beq_iff_eq] at enc
      split at back <;> try cases back
      rename_i st₁ set
      obtain ⟨-, old, get, oldBytes, oldEnc, -⟩ := inv.pathValue hh
      simp only at oldEnc
      have noRefArr : Lower.Ty.holdsRef (.arr elem count) = false := by
        simpa [Lower.Ty.holdsRef] using noRef
      rw [hty, Ty.encodeIn_eq width _ _ noRefArr] at oldEnc
      simp only [State.writeArg, get] at set
      cases old <;> simp only [reduceCtorEq] at set
      rename_i elems
      split at set <;> try cases set
      next newLen =>
      -- the array's bytes are its runs' bytes, and the slice's run is replaced
      have count_eq : elems.length = count := by
        simp only [Ty.encode] at oldEnc; split at oldEnc <;> simp_all
      have split := List.take_append_drop start elems
      rw [← List.take_append_drop len (elems.drop start), List.drop_drop, ← List.append_assoc]
        at split
      have enc' : Ty.encode width (.arr elem elems.length) (.agg elems) = some oldBytes := by
        rw [count_eq]; exact oldEnc
      rw [← split] at enc'
      obtain ⟨bA, bB, bC, eA, eB, eC, rfl⟩ := (Ty.encode_arr_append width elem _ _ _ _).1 enc'
      have takeLen : (elems.take start).length = start := by simp; omega
      have subLen : ((elems.drop start).take len).length = len := by simp; omega
      have newEnc := (Ty.encode_arr_append width elem (elems.take start) new
        (elems.drop (start + len)) _).2 ⟨bA, bytes, bC, eA, encF, eC, rfl⟩
      have newCount : (elems.take start ++ new ++ elems.drop (start + len)).length = count := by
        simp; omega
      rw [newCount] at newEnc
      rw [split, count_eq] at enc'
      have lenA := (Layout.roundTrip width _ _ _ eA).1
      have lenB := (Layout.roundTrip width _ _ _ eB).1
      have lenNew := (Layout.roundTrip width _ _ _ encF).1
      have arrSize : ∀ n, Ty.size width (.arr elem n) = n * elem.size width := fun _ => rfl
      simp only [takeLen, subLen, newLen, arrSize] at lenA lenB lenNew
      have home' : homeIn run scope array = some ⟨home.addr, .arr elem count, true⟩ := by
        rw [hh]; cases home; simp_all
      obtain ⟨st₂, set₂, inv₂⟩ := inv.writePath home' noRefArr get enc' newEnc (by omega)
      rw [set] at set₂; cases set₂
      rw [copyBack, List.foldl_cons, ← copyBack, if_pos rfl, ← lenNew, enc,
        writeBytes_mod rfl (lenNew ▸ (inv.runAccess hh hr).1)]
      rw [lenA] at inv₂
      simpa using writeBack_inv tys vs finals inv₂ restOk reps back
  | [], _ :: _, _, _, _, _, _, _, _, back | _ :: _, [], _, _, _, _, _, _, _, back => by
    simp [State.writeBack] at back

end Millipede.Lower.Sim
