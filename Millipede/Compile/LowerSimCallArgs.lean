module

public import Millipede.Compile.LowerSimLayout
public import Millipede.Compile.LowerSimLet
import Millipede.Meta.ProofTactics

/-!
# The argument words of a call

`argsWords` computes the words a call passes, and `argsWords_holds` shows what they are: for a
value its number or the number of its bytes, for a reference the address of the home of its
path, and for a slice the address of its first element and its length, as `ArgHolds` says.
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

end Millipede.Lower.Sim
